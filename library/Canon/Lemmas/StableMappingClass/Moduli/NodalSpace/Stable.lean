/-
The complex curves with nodes that stable curves present.
-/
import Canon.Lemmas.StableMappingClass.Moduli.NodalSpace.Presentation

/-!
# Stable complex curves with nodes

A compact complex curve with nodes and marked points is stable of genus `g` if it is connected, the
marked points are different smooth points, its arithmetic genus is `g`, and every component of the
normalisation has enough marked points and points over nodes.  These are exactly the curves that
stable curves of genus `g` present.

## Main definition

* `StableMappingClass.NodalSpace.IsStable`.

## Main result

* `StableMappingClass.NodalSpace.exists_isPresentation_iff`.
-/

open Filter Function Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.NodalSpace

variable {g n : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace Node S] {p : Fin n → S}

section Stable

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {ν : X → S} {ν' : X' → S}

/-- The complex curve with nodes `S` with the marked points `p` is **stable of genus** `g`, in terms
of its normalisation `ν : X → S`: it is connected, the marked points are different smooth points,
the arithmetic genus is `g`, and a component of genus `h` of the normalisation has at least
`3 - 2 h` points over marked points and nodes. -/
structure IsStable (g : ℕ) (p : Fin n → S) (ν : X → S) : Prop where
  connectedSpace : ConnectedSpace S
  injective : Injective p
  notMem_nodes : ∀ k, p k ∉ nodes S
  genus_eq : (∑ᶠ K : ConnectedComponents X, Surface.genus {x // ConnectedComponents.mk x = K}) +
    (nodes S).ncard + 1 = g + Nat.card (ConnectedComponents X)
  stable : ∀ x : X, 3 ≤ 2 * Surface.genus (connectedComponent x) +
    (ν ⁻¹' (range p ∪ nodes S) ∩ connectedComponent x).ncard

/-- Stability does not depend on the choice of the normalisation. -/
theorem IsStable.congr [Finite (ConnectedComponents X)] (h : IsStable g p ν) (e : X ≃ₜ X')
    (he : ∀ x, ν' (e x) = ν x) : IsStable g p ν' := by
  have hb : Bijective fun q : Σ _ : Unit, X => e q.2 :=
    ⟨fun _ _ h => Sigma.ext rfl (heq_of_eq (e.injective h)),
      fun y => ⟨⟨(), e.symm y⟩, e.apply_symm_apply y⟩⟩
  obtain ⟨h1, h2⟩ := Moduli.sum_genus_and_card_of_partition (fun _ : Unit => e.isOpenEmbedding) hb
  refine ⟨h.connectedSpace, h.injective, h.notMem_nodes, ?_, fun x => ?_⟩
  · rw [h1, h2]
    simpa using h.genus_eq
  · obtain ⟨x, rfl⟩ := e.surjective x
    have h3 := h.stable x
    rw [Moduli.genus_connectedComponent_apply (fun _ : Unit => e.isOpenEmbedding) hb () x,
      Moduli.connectedComponent_apply (fun _ : Unit => e.isOpenEmbedding) hb () x, inter_comm,
      ← image_inter_preimage, ncard_image_of_injective _ e.injective, inter_comm]
    simpa only [preimage_preimage, he] using h3

end Stable

/-- The points over the nodes are the branches. -/
theorem IsPresentation.mem_nodes_iff [T2Space S] {C : StableNodalCurve g n} {ν : C.carrier → S}
    (h : IsPresentation C p ν) {x : C.carrier} : ν x ∈ nodes S ↔ x ∈ C.branchSet := by
  rw [h.isNormalisation.mem_nodes_iff, Moduli.mem_branchSet_iff]
  constructor
  · rintro ⟨y, hne, hy⟩
    exact ⟨_, h.mem_nodePairs_iff.2 ⟨hne.symm, hy.symm⟩, Sym2.mem_mk_left _ _⟩
  · rintro ⟨_, hz, y, rfl⟩
    obtain ⟨hne, hy⟩ := h.mem_nodePairs_iff.1 hz
    exact ⟨y, hne.symm, hy.symm⟩

/-- **The curve that a stable curve presents is stable of the same genus.** -/
theorem IsPresentation.isStable [T2Space S] {C : StableNodalCurve g n} {ν : C.carrier → S}
    (h : IsPresentation C p ν) : IsStable g p ν := by
  have hmark : ∀ x k, ν x = p k ↔ x = C.mark k := fun x k => by
    rw [← h.mark, h.eq_iff, eq_comm, eq_comm (a := x)]
    exact ⟨Moduli.eq_of_toGlued_eq (Moduli.mark_notMem_branchSet C k), congrArg _⟩
  have hnodes : nodes S = range fun k => ν (C.node k).1 := by
    ext q
    constructor
    · intro hq
      obtain ⟨x, rfl⟩ := h.surjective q
      rcases h.mem_nodes_iff.1 hq with ⟨k, rfl⟩ | ⟨k, rfl⟩
      exacts [⟨k, rfl⟩, ⟨k, (h.mem_nodePairs_iff.1 ⟨k, rfl⟩).2⟩]
    · rintro ⟨k, rfl⟩
      exact h.mem_nodes_iff.2 (Or.inl ⟨k, rfl⟩)
  have hinj : Injective fun k => ν (C.node k).1 := fun k l hkl => by
    rcases Moduli.toGlued_eq_iff.1 ((h.eq_iff _ _).1 hkl) with h1 | h1
    · exact congrArg Prod.fst (C.injective_branch (a₁ := (k, false)) (a₂ := (l, false)) h1)
    · exact Moduli.nodePair_injective C ((Moduli.eq_of_mem_nodePairs h1 ⟨k, rfl⟩
        (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)).symm.trans (Moduli.eq_of_mem_nodePairs h1
          ⟨l, rfl⟩ (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)))
  refine ⟨?_, fun k l hkl => ?_, fun k hk => ?_, ?_, fun x => ?_⟩
  · have := C.connected
    exact Surjective.connectedSpace (f := Quot.lift ν fun x y hxy => (h.eq_iff x y).2
      (Quot.sound hxy)) (fun q => (h.surjective q).elim fun x hx => ⟨Quot.mk _ x, hx⟩)
        (continuous_quot_lift _ h.continuous)
  · exact C.injective_mark ((hmark _ _).1 ((h.mark k).trans hkl))
  · exact Moduli.mark_notMem_branchSet C k (h.mem_nodes_iff.1 (h.mark k ▸ hk))
  · rw [hnodes, ncard_range_of_injective hinj, Nat.card_fin]
    exact C.genus_eq
  · convert Moduli.three_le_genus_add_ncard C x using 4
    ext y
    exact or_congr (exists_congr fun k => by rw [eq_comm, hmark, eq_comm]) h.mem_nodes_iff

/-- **Every stable curve with nodes is presented by a stable curve**, on its normalisation. -/
theorem IsStable.exists_isPresentation [T2Space S] [CompactSpace S] {X : Type} [TopologicalSpace X]
    [ChartedSpace ℂ X] [RiemannSurface X] {ν : X → S} (h : IsStable g p ν)
    (hν : IsNormalisation ν) :
    ∃ (C : StableNodalCurve g n) (μ : C.carrier → S), IsPresentation C p μ := by
  have := hν.compactSpace
  have := h.connectedSpace
  have : Nonempty X := hν.surjective.nonempty
  have := hν.finite_nodes.to_subtype
  choose m hm using fun k => hν.surjective (p k)
  choose a b hab ha hb hfib using fun q : nodes S => hν.exists_pair q.2
  have hmem : ∀ q x, x ∈ s(a q, b q) ↔ ν x = q := fun q x => by
    rw [Sym2.mem_iff]
    exact ⟨Or.rec (fun h => h ▸ ha q) fun h => h ▸ hb q, hfib q x⟩
  -- the pairs of points over the nodes
  let P : Set (Sym2 X) := range fun q => s(a q, b q)
  have hP : ∀ {x y}, ν x = ν y ↔ x = y ∨ s(x, y) ∈ P := fun {x y} => by
    refine ⟨fun hxy => or_iff_not_imp_left.2 fun hne => ?_, ?_⟩
    · have hx : ν x ∈ nodes S := hν.mem_nodes_iff.2 ⟨y, Ne.symm hne, hxy.symm⟩
      exact ⟨⟨ν x, hx⟩, (Sym2.mem_and_mem_iff hne).1 ⟨(hmem _ _).2 rfl, (hmem _ _).2 hxy.symm⟩⟩
    · rintro (rfl | ⟨q, hq⟩)
      · rfl
      · have hq : s(a q, b q) = s(x, y) := hq
        rw [(hmem q x).1 (hq ▸ Sym2.mem_mk_left _ _), (hmem q y).1 (hq ▸ Sym2.mem_mk_right _ _)]
  have hPinj : Injective fun q => s(a q, b q) := fun q q' (hq : s(a q, b q) = s(a q', b q')) =>
    Subtype.ext (by rw [← ha q, (hmem q' _).1 (hq ▸ Sym2.mem_mk_left _ _)])
  have hPn : ν ⁻¹' nodes S = {x | ∃ z ∈ P, x ∈ z} := by
    ext x
    exact ⟨fun hx => ⟨_, ⟨⟨ν x, hx⟩, rfl⟩, (hmem _ _).2 rfl⟩, fun ⟨_, ⟨q, rfl⟩, hx⟩ =>
      mem_preimage.2 ((hmem q x).1 hx ▸ q.2)⟩
  have hpm : ν ⁻¹' range p = range m := by
    ext x
    refine ⟨fun ⟨k, hk⟩ => ⟨k, ?_⟩, fun ⟨k, hk⟩ => ⟨k, hk ▸ (hm k).symm⟩⟩
    by_contra hne
    exact h.notMem_nodes k (hk ▸ hν.mem_nodes_iff.2 ⟨m k, hne, (hm k).trans hk⟩)
  obtain ⟨C, e, he, hme⟩ := Moduli.exists_stableNodalCurve g P (finite_range _)
    (by
      rintro _ ⟨q, rfl⟩
      exact fun h => hab q (Sym2.mk_isDiag_iff.1 h))
    (by
      rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ x hx hx'
      rw [Subtype.ext (((hmem q x).1 hx).symm.trans ((hmem q' x).1 hx'))]) m
    (fun k l hkl => h.injective (by rw [← hm, hkl, hm]))
    (fun k z hz hkz => h.notMem_nodes k (hm k ▸ hPn.ge ⟨z, hz, hkz⟩))
    (fun F hF hFP x y => by
      have h1 : ∀ x y, ν x = ν y → F x = F y := fun x y hxy => by
        rcases hP.1 hxy with rfl | hz
        exacts [rfl, hFP _ hz _ (Sym2.mem_mk_left _ _) _ (Sym2.mem_mk_right _ _)]
      have h2 : ∀ x, F (surjInv hν.surjective (ν x)) = F x := fun x =>
        h1 _ _ (surjInv_eq hν.surjective _)
      have h3 : Continuous fun s => F (surjInv hν.surjective s) :=
        (hν.isClosedMap.isQuotientMap hν.continuous hν.surjective).continuous_iff.2
          (hF.congr fun x => (h2 x).symm)
      rw [← h2, PreconnectedSpace.constant inferInstance h3, h2])
    (by
      rw [ncard_range_of_injective hPinj]
      exact h.genus_eq)
    (fun x => by
      rw [← hPn, ← hpm]
      exact h.stable x)
  refine ⟨C, fun x => ν (e.toEquiv.symm x),
    hν.continuous.comp e.mdifferentiable_invFun.continuous,
    hν.surjective.comp e.toEquiv.symm.surjective, fun c hc x hx => ?_, fun x y => ?_, fun k => ?_⟩
  · exact ((hν.isAxialAt c hc _ hx).choose_spec.comp e.mdifferentiable_invFun
      e.toEquiv.symm.injective).analyticAt
  · rw [hP, Moduli.toGlued_eq_iff, ← he, e.toEquiv.symm.injective.eq_iff,
      ← (Sym2.map.injective e.toEquiv.injective).mem_set_image, Sym2.map_mk,
      e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply]
  · rw [hme, e.toEquiv.symm_apply_apply, hm]

/-- **The compact complex curves with nodes and marked points that stable curves of genus `g`
present are the stable ones of genus `g`.** -/
theorem exists_isPresentation_iff [T2Space S] [CompactSpace S] {X : Type} [TopologicalSpace X]
    [ChartedSpace ℂ X] [RiemannSurface X] {ν : X → S} (hν : IsNormalisation ν) :
    (∃ (C : StableNodalCurve g n) (μ : C.carrier → S), IsPresentation C p μ) ↔ IsStable g p ν := by
  refine ⟨fun ⟨C, μ, h⟩ => ?_, fun h => h.exists_isPresentation hν⟩
  have := C.compactSpace
  have := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  have : Finite (ConnectedComponents C.carrier) := finite_of_compact_of_discrete
  obtain ⟨e, he⟩ := h.isNormalisation.exists_biholomorph hν
  exact h.isStable.congr (Moduli.biholHomeomorph e) he

end StableMappingClass.NodalSpace
