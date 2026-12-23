import Canon.Lemmas.Checks.SurfaceCurves.CompactOriented
import Canon.Lemmas.Links3.Proofs.OpenClosed.SurfaceDatum
import Canon.Lemmas.OpenClosedTFT.Data.Generation
import Canon.Lemmas.OpenClosedTFT.Marked.DatumReverse
import Canon.Lemmas.OpenClosedTFT.Marked.GluingBoundary
import Canon.Lemmas.OpenClosedTFT.Marked.WordData
import Canon.Lemmas.MixedLemmas.Skein.BoundaryCircle
import Canon.Published3.OpenClosed.Surface
import Canon.Surface.Basic.Witnesses.TypeUnique

/-!
# The data of open-closed cobordisms

The proofs on open-closed field theories say that a cobordism, or a morphism of `2Cob^ext`, has a
combinatorial datum.  This file shows that it then has the official invariants of this datum, and
conversely.  The data count windows as the components of the free boundary without an end of an
interval, and genera by Euler characteristics; officially the windows are the components which are
circles.  The data run the boundary in the opposite direction.

## Main results

* `Published3.Links.SurfaceData.connected_eq`: the datum of a connected surface.
* `Published3.Links.SurfaceData.hasDatum_iff`: the datum of a marked surface by its windows and
  genera.
* `Published3.Links.SurfaceData.hasInvariants_iff`: the datum of a cobordism.
* `Published3.Links.SurfaceData.homHasInvariants_iff`: the datum of a morphism.
-/

open Set Function OpenClosedTFT
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.SurfaceData

/-- **Connected surfaces.** The datum of a connected surface is that of the official invariants. -/
theorem connected_eq (C : Type) {I : Type} [Finite C] [Finite I] (σ : Equiv.Perm I) (k g : ℕ) :
    surfaceDatumEquiv (SurfaceDatum.connected C σ k g) = OpenClosedInvariants.connected C σ k g :=
  rfl

section Surface

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- A compact connected oriented surface with `b` boundary circles has the Euler characteristic
`2 - 2 g - b`, for its genus `g`. -/
private theorem eulerCharacteristic_eq [ConnectedSpace S] (o : Manifold.Orientation (𝓡∂ 2) S) :
    AlgebraicTopology.eulerCharacteristic S = 2 - 2 * (Surface.borderedGenus S : ℤ) -
      Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S)) := by
  obtain ⟨g, hg⟩ := exists_genus_of_connected o
  obtain ⟨T⟩ := Checks.nonempty_compactOriented_iff.2
    ⟨inferInstance, inferInstance, inferInstance, ⟨o⟩, rfl, hg⟩
  have hset : {g' | ∃ k, Surface.IsOfType S g' k 0} = {g} := Set.ext fun g' =>
    ⟨fun ⟨_, h⟩ => (h.type_unique T.isOfType).1, by rintro rfl; exact ⟨_, T.isOfType⟩⟩
  rw [hg, Surface.borderedGenus, hset, csInf_singleton]

/-- A component of a compact oriented surface has the Euler characteristic `2 - 2 g - b`, for its
genus `g` and the number `b` of its boundary circles. -/
private theorem eulerCharacteristic_eq_component (o : Manifold.Orientation (𝓡∂ 2) S)
    (p : ConnectedComponents S) :
    AlgebraicTopology.eulerCharacteristic (ConnectedComponents.mk ⁻¹' {p} : Set S) =
      2 - 2 * (Surface.borderedGenus (ConnectedComponents.mk ⁻¹' {p} : Set S) : ℤ) -
        Nat.card {k : ConnectedComponents ((𝓡∂ 2).boundary S) //
          (continuous_subtype_val : Continuous (Subtype.val : (𝓡∂ 2).boundary S → S)
            ).connectedComponentsMap k = p} := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe p
  have e : (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} : Set S) =
      connectedComponent x := connectedComponents_preimage_singleton
  let U : TopologicalSpace.Opens S := ⟨_, e ▸ isOpen_connectedComponent⟩
  have hc : IsCompact (U : Set S) := e.symm.subst (motive := IsCompact)
    isClosed_connectedComponent.isCompact
  have hp : IsConnected (U : Set S) := e.symm.subst (motive := IsConnected)
    isConnected_connectedComponent
  have : CompactSpace U := isCompact_iff_compactSpace.1 hc
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 hp
  rw [← card_boundaryComponents_eq _ U rfl]
  exact eulerCharacteristic_eq (S := U) (o.restrictOpens U)

end Surface

/-- Two points of a subspace lie in one component of it. -/
private theorem mem_component_iff {X : Type*} [TopologicalSpace X] {F : Set X} (x y : F) :
    (y : X) ∈ connectedComponentIn F x ↔ ConnectedComponents.mk x = ConnectedComponents.mk y := by
  rw [connectedComponentIn_eq_image x.2, Subtype.val_injective.mem_set_image, eq_comm]
  exact ConnectedComponents.coe_eq_coe'.symm

/-- Arcs with the same ends are equal. -/
private theorem boundaryArcs_eq {F I : Type*} [TopologicalSpace F] {A B : BoundaryArcs F I}
    (hs : A.start = B.start) (hf : A.finish = B.finish) : A = B := by
  cases A
  cases B
  subst hs hf
  rfl

section Marked

variable {γ α : Type} (M : MarkedSurface γ α)

/-- The components of the boundary of a marked surface are circles. -/
private theorem nonempty_homeomorph_circle [Finite α] {x : M.carrier} (hx : x ∈ M.edge) :
    Nonempty (connectedComponentIn M.edge x ≃ₜ Circle) := by
  have hset : (𝓡∂ 2).boundary M.openings.Opened = M.openings.ofOpened ⁻¹' M.edge :=
    Set.ext fun z => M.toOpened_mem_boundary_iff z
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have : SecondCountableTopology M.openings.Opened :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) _
  have hx' : M.openings.toOpened x ∈ (𝓡∂ 2).boundary M.openings.Opened :=
    (M.toOpened_mem_boundary_iff x).2 hx
  have h := MixedLemmas.Skein.nonempty_homeomorph_circle_of_isCompact hx' ?_
  · rw [hset] at h
    exact h
  · have : CompactSpace ((𝓡∂ 2).boundary M.openings.Opened) :=
      isCompact_iff_compactSpace.1 (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isCompact
    rw [connectedComponentIn_eq_image hx']
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

/-- A component `p` of a marked surface whose boundary consists of `b` circles has the Euler
characteristic `2 - 2 g - b`, for its genus `g`. -/
private theorem eulerCharacteristic_component [Finite α] (p : ConnectedComponents M.carrier) :
    AlgebraicTopology.eulerCharacteristic (M.component p) =
      2 - 2 * (Surface.borderedGenus (M.component p) : ℤ) -
        Nat.card {k : ConnectedComponents M.edge // M.edgeComponent k = p} := by
  obtain ⟨o, -, -⟩ := M.exists_orientation_opened
  have hset : (𝓡∂ 2).boundary M.openings.Opened = M.openings.ofOpened ⁻¹' M.edge :=
    Set.ext fun z => M.toOpened_mem_boundary_iff z
  have h := eulerCharacteristic_eq_component (S := M.openings.Opened) o p
  rw [hset] at h
  exact h

/-- **The free boundary.** A component of the free boundary of a marked surface is a circle exactly
when it contains no end of an interval. -/
theorem nonempty_homeomorph_circle_iff [Finite γ] [Finite α] {A : BoundaryArcs M.free α}
    (hs : ∀ a, (A.start a : M.carrier) = M.intervalEnd a 0)
    (hf : ∀ a, (A.finish a : M.carrier) = M.intervalEnd a 1) (x : M.free) :
    Nonempty (connectedComponentIn M.free x ≃ₜ Circle) ↔
      ConnectedComponents.mk x ∉ range fun a => ConnectedComponents.mk (A.finish a) := by
  obtain ⟨A', hs', hf', Φ, hc, hi, hw⟩ := M.exists_freeArcs
  obtain rfl : A' = A := boundaryArcs_eq (funext fun a => Subtype.ext ((hs' a).trans (hs a).symm))
    (funext fun a => Subtype.ext ((hf' a).trans (hf a).symm))
  have hx : (x : M.carrier) ∈ M.edge := M.free_subset_edge x.2
  have hsub : connectedComponentIn M.free x ⊆ connectedComponentIn M.edge x :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn x.2)
      ((connectedComponentIn_subset _ _).trans M.free_subset_edge)
  have hmk : ∀ y (hy : y ∈ connectedComponentIn M.edge x),
      ConnectedComponents.mk (⟨y, connectedComponentIn_subset _ _ hy⟩ : M.edge) =
        ConnectedComponents.mk ⟨x, hx⟩ := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := (connectedComponentIn_eq_image hx).subset hy
    exact ConnectedComponents.coe_eq_coe'.2 hz
  constructor
  · rintro ⟨h⟩ ⟨a, ha⟩
    obtain ⟨k⟩ := nonempty_homeomorph_circle M hx
    have hsurj := Circle.surjective_of_continuous_of_injective
      (k.continuous.comp ((continuous_inclusion hsub).comp h.symm.continuous))
      (k.injective.comp ((inclusion_injective hsub).comp h.symm.injective))
    have ha' : M.intervalEnd a 1 ∈ connectedComponentIn M.edge x :=
      hsub (hf a ▸ (mem_component_iff _ _).2 ha.symm)
    have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    have hmid : M.intervalEnd a ⟨1 / 2, by norm_num, by norm_num⟩ ∈
        connectedComponentIn M.edge x := by
      rw [connectedComponentIn_eq ha']
      exact (isPreconnected_range (M.continuous_intervalEnd a)).subset_connectedComponentIn ⟨1, rfl⟩
        (range_subset_iff.2 fun s => M.intervalEnd_mem_edge a s) ⟨_, rfl⟩
    obtain ⟨z, hz⟩ := hsurj (k ⟨_, hmid⟩)
    have hz' : (h.symm z : M.carrier) = M.intervalEnd a ⟨1 / 2, by norm_num, by norm_num⟩ :=
      congrArg Subtype.val (k.injective hz)
    exact (M.mem_free_iff.1 (connectedComponentIn_subset _ _ (h.symm z).2)).2.2 a _
      (by constructor <;> norm_num) hz'.symm
  · intro h
    have hE : connectedComponentIn M.edge x ⊆ M.free := fun y hy => by
      have hΦ : Φ (.inr (.inr ⟨_, h⟩)) =
          ConnectedComponents.mk ⟨y, connectedComponentIn_subset _ _ hy⟩ :=
        (hw _).trans (hmk y hy).symm
      refine M.mem_free_iff.2 ⟨connectedComponentIn_subset _ _ hy, ?_, ?_⟩
      · rintro c z rfl
        exact absurd (Φ.injective (hΦ.trans (hc c z).symm)) (by simp)
      · rintro a s - rfl
        exact absurd (Φ.injective (hΦ.trans (hi a s).symm)) (by simp)
    rw [hsub.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx) hE)]
    exact nonempty_homeomorph_circle M hx

/-- The components of the free boundary of a marked surface, as subsets of the surface. -/
private theorem ncard_windows [Finite γ] [Finite α] {A : BoundaryArcs M.free α}
    (hs : ∀ a, (A.start a : M.carrier) = M.intervalEnd a 0)
    (hf : ∀ a, (A.finish a : M.carrier) = M.intervalEnd a 1) (p : M.carrier) :
    {C : Set M.carrier | ((∃ x ∈ M.free, C = connectedComponentIn M.free x) ∧
        Nonempty (C ≃ₜ Circle)) ∧ C ⊆ connectedComponent p}.ncard =
      Nat.card {w : A.Window // M.freeComponent w.1 = ConnectedComponents.mk p} := by
  let f : ConnectedComponents M.free → Set M.carrier := fun k =>
    Subtype.val '' (ConnectedComponents.mk ⁻¹' {k})
  have hfx : ∀ x : M.free, f (.mk x) = connectedComponentIn M.free x := fun x => by
    rw [connectedComponentIn_eq_image x.2, ← connectedComponents_preimage_singleton]
  have hinj : Injective f := fun k l h => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe k
    have h1 : (x : M.carrier) ∈ f l := h ▸ ⟨x, rfl, rfl⟩
    obtain ⟨y, hy, hyx⟩ := h1
    exact (congrArg _ (Subtype.ext hyx.symm)).trans hy
  have hset : {C : Set M.carrier | ((∃ x ∈ M.free, C = connectedComponentIn M.free x) ∧
        Nonempty (C ≃ₜ Circle)) ∧ C ⊆ connectedComponent p} =
      f '' {k | (k ∉ range fun a => ConnectedComponents.mk (A.finish a)) ∧
        M.freeComponent k = ConnectedComponents.mk p} := by
    ext C
    constructor
    · rintro ⟨⟨⟨x, hx, rfl⟩, hC⟩, hCp⟩
      exact ⟨ConnectedComponents.mk ⟨x, hx⟩,
        ⟨(nonempty_homeomorph_circle_iff M hs hf ⟨x, hx⟩).1 hC,
          ConnectedComponents.coe_eq_coe'.2 (hCp (mem_connectedComponentIn hx))⟩, hfx ⟨x, hx⟩⟩
    · rintro ⟨k, ⟨hk, hkp⟩, rfl⟩
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe k
      rw [hfx]
      exact ⟨⟨⟨x, x.2, rfl⟩, (nonempty_homeomorph_circle_iff M hs hf x).2 hk⟩,
        (isPreconnected_connectedComponentIn.subset_connectedComponent
          (mem_connectedComponentIn x.2)).trans (ConnectedComponents.coe_eq_coe.1 hkp).subset⟩
  rw [hset, ncard_image_of_injective _ hinj, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm

/-- **The datum of a marked surface.** A marked surface has the datum `d` exactly when an arc of the
free boundary joins the end of each interval to the beginning of its successor, and the components,
the numbers of circles of the free boundary and the genera are those of `d`. -/
theorem hasDatum_iff [Finite γ] [Finite α] (d : SurfaceDatum.{0, 0, 0} γ α) :
    M.HasDatum d ↔
      (∀ a, M.intervalEnd (d.succ a) 0 ∈ connectedComponentIn M.free (M.intervalEnd a 1)) ∧
        ∃ e : ConnectedComponents M.carrier ≃ d.Comp,
          (∀ c z, e (.mk (M.circleEnd c z)) = d.circ c) ∧
          (∀ a s, e (.mk (M.intervalEnd a s)) = d.intv a) ∧
          ∀ p, {C : Set M.carrier | ((∃ x ∈ M.free, C = connectedComponentIn M.free x) ∧
              Nonempty (C ≃ₜ Circle)) ∧ C ⊆ connectedComponent p}.ncard = d.windows (e (.mk p)) ∧
            Surface.borderedGenus (connectedComponent p) = d.genus (e (.mk p)) := by
  obtain ⟨A, hs, hf, -, circ, intv, hc, hi, -, hcard⟩ := M.exists_boundaryCount
  have key : ∀ e : ConnectedComponents M.carrier ≃ d.Comp,
      (∀ c z, e (.mk (M.circleEnd c z)) = d.circ c) →
      (∀ a s, e (.mk (M.intervalEnd a s)) = d.intv a) → A.succ = d.succ → ∀ p : M.carrier,
      Nat.card {w : A.Window // M.freeComponent w.1 = .mk p} = d.windows (e (.mk p)) →
      (AlgebraicTopology.eulerCharacteristic (M.component (.mk p)) = d.eulerChar (e (.mk p)) ↔
        Surface.borderedGenus (connectedComponent p) = d.genus (e (.mk p))) := by
    intro e hc' hi' hA p hp
    have h1 : circ ⁻¹' {.mk p} = d.circ ⁻¹' {e (.mk p)} := Set.ext fun c => by
      have z := Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1
      rw [mem_preimage, mem_singleton_iff, ← hc c z, mem_preimage, mem_singleton_iff, ← hc' c z,
        e.injective.eq_iff]
    have h2 : intv ⁻¹' {.mk p} = d.intv ⁻¹' {e (.mk p)} := Set.ext fun a => by
      rw [mem_preimage, mem_singleton_iff, ← hi a 0, mem_preimage, mem_singleton_iff, ← hi' a 0,
        e.injective.eq_iff]
    have h3 : M.component (.mk p) = connectedComponent p := connectedComponents_preimage_singleton
    rw [eulerCharacteristic_component, hcard, h1, h2, h3, hp, hA, SurfaceDatum.eulerChar,
      SurfaceDatum.boundaryCount]
    omega
  constructor
  · rintro ⟨e, A', hs', hf', hA, hc', hi', hp⟩
    obtain rfl : A' = A := boundaryArcs_eq (funext fun a => Subtype.ext ((hs' a).trans (hs a).symm))
      (funext fun a => Subtype.ext ((hf' a).trans (hf a).symm))
    have hc'' : ∀ c z, e.symm (.mk (M.circleEnd c z)) = d.circ c := fun c z => by simp [hc']
    have hi'' : ∀ a s, e.symm (.mk (M.intervalEnd a s)) = d.intv a := fun a s => by simp [hi']
    refine ⟨fun a => ?_, e.symm, hc'', hi'', fun p => ?_⟩
    · rw [← hA, ← hs, ← hf, mem_component_iff]
      exact A'.mk_finish_eq_mk_start_succ a
    · obtain ⟨h1, h2⟩ := hp (e.symm (.mk p))
      rw [e.apply_symm_apply] at h1 h2
      exact ⟨(ncard_windows M hs hf p).trans h1.symm, (key _ hc'' hi'' hA p h1.symm).1 h2⟩
  · rintro ⟨hn, e, hc', hi', hp⟩
    have hA : A.succ = d.succ := Equiv.ext fun a => (A.succ_eq_iff a _).2 <| by
      rw [← mem_component_iff, hs, hf]
      exact hn a
    refine ⟨e.symm, A, hs, hf, hA, fun c z => by simp [← hc' c z], fun a s => by simp [← hi' a s],
      fun q => ?_⟩
    obtain ⟨q, rfl⟩ := e.surjective q
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe q
    obtain ⟨h1, h2⟩ := hp p
    rw [ncard_windows M hs hf] at h1
    rw [e.symm_apply_apply]
    exact ⟨h1.symm, (key e hc' hi' hA p h1).2 h2⟩

end Marked

/-- The places of a kind of letters in a word with a first letter `a`. -/
private def consPlace {P : Fin 2 → Prop} {C : Type} (a : Fin 2) (l : List (Fin 2))
    (e : C ≃ {i : Fin l.length // P (l.get i)}) :
    PLift (P a) ⊕ C ≃ {i : Fin (a :: l).length // P ((a :: l).get i)} :=
  Equiv.ofBijective (Sum.elim (fun h => ⟨0, h.down⟩) fun c => ⟨(e c).1.succ, (e c).2⟩) <| by
    refine ⟨?_, ?_⟩
    · rintro (h | c) (h' | c') hc
      · exact congrArg Sum.inl (Subsingleton.elim h h')
      · exact absurd (congrArg Subtype.val hc) (Fin.succ_ne_zero _).symm
      · exact absurd (congrArg Subtype.val hc) (Fin.succ_ne_zero _)
      · exact congrArg Sum.inr (e.injective (Subtype.ext (Fin.succ_injective _
          (congrArg Subtype.val hc))))
    · rintro ⟨i, hi⟩
      induction i using Fin.cases with
      | zero => exact ⟨.inl ⟨hi⟩, rfl⟩
      | succ i =>
        refine ⟨.inr (e.symm ⟨i, hi⟩), Subtype.ext ?_⟩
        show (e (e.symm ⟨i, hi⟩)).1.succ = i.succ
        rw [e.apply_symm_apply]

/-- The places of the circles in a word. -/
def circlePlace : ∀ l : List (Fin 2), OpenClosedTFT.Circles l ≃ {i : Fin l.length // l.get i = 0}
  | [] => ⟨fun c => c.elim, fun i => i.1.elim0, fun c => c.elim, fun i => i.1.elim0⟩
  | a :: l => consPlace (P := (· = 0)) a l (circlePlace l)

/-- The places of the intervals in a word. -/
def intervalPlace : ∀ l : List (Fin 2),
    OpenClosedTFT.Intervals l ≃ {i : Fin l.length // l.get i = 1}
  | [] => ⟨fun c => c.elim, fun i => i.1.elim0, fun c => c.elim, fun i => i.1.elim0⟩
  | a :: l => consPlace (P := (· = 1)) a l (intervalPlace l)

/-- The circle at a place of a word. -/
private theorem circlePoint_circlePlace : ∀ (l : List (Fin 2)) (c : OpenClosedTFT.Circles l)
    (x : CompactOrientedCurve.circle.carrier),
    OpenClosed.circlePoint l (circlePlace l c).1 (circlePlace l c).2 x =
      (CurvePieces.ofSeq l).circle c x
  | 0 :: _, .inl _, _ => rfl
  | 0 :: l, .inr c, x => congrArg Sum.inr (circlePoint_circlePlace l c x)
  | 1 :: l, .inr c, x => congrArg Sum.inr (circlePoint_circlePlace l c x)

/-- The interval at a place of a word. -/
private theorem intervalPoint_intervalPlace : ∀ (l : List (Fin 2)) (a : OpenClosedTFT.Intervals l)
    (x : CompactOrientedCurve.interval.carrier),
    OpenClosed.intervalPoint l (intervalPlace l a).1 (intervalPlace l a).2 x =
      (CurvePieces.ofSeq l).interval a x
  | 1 :: _, .inl _, _ => rfl
  | 0 :: l, .inr a, x => congrArg Sum.inr (intervalPoint_intervalPlace l a x)
  | 1 :: l, .inr a, x => congrArg Sum.inr (intervalPoint_intervalPlace l a x)

/-- Reading and naming a datum backwards twice gives it back. -/
private theorem relabel_backwards {γ γ' α α' : Type} (d : SurfaceDatum.{0, 0, 0} γ α) (σ : γ ≃ γ')
    (τ : α ≃ α') : (d.backwards.relabel σ τ).backwards.relabel σ.symm τ.symm = d := by
  have h : τ.symm.permCongr (τ.permCongr d.succ.symm).symm = d.succ := by
    ext a
    simp [Equiv.permCongr_apply, Equiv.symm_apply_eq]
  have key : ∀ (e : SurfaceDatum.{0, 0, 0} γ α) (circ : γ → e.Comp) (intv : α → e.Comp)
      (succ : Equiv.Perm α) (hs : ∀ a, intv (succ a) = intv a), circ = e.circ → intv = e.intv →
      succ = e.succ → { e with circ := circ, intv := intv, succ := succ, intv_succ := hs } = e := by
    rintro e _ _ _ _ rfl rfl rfl
    rfl
  exact key d _ _ _ _ (funext fun c => congrArg d.circ (σ.symm_apply_apply c))
    (funext fun a => congrArg d.intv (τ.symm_apply_apply a)) h

variable {v w : OpenClosedWord}

/-- **The invariants of a datum.** The data of cobordisms between words are the official invariants.
They run the boundary in the opposite direction: the permutation of the intervals is inverted. -/
def invariants : SurfaceDatum.{0, 0, 0} (v.HomCircles w) (v.HomIntervals w) ≃
    OpenClosedInvariants (OpenClosed.Circles v ⊕ OpenClosed.Circles w)
      (OpenClosed.Intervals v ⊕ OpenClosed.Intervals w) where
  toFun d := surfaceDatumEquiv (d.backwards.relabel
    ((circlePlace v.seq).sumCongr (circlePlace w.seq))
    ((intervalPlace v.seq).sumCongr (intervalPlace w.seq)))
  invFun S := (surfaceDatumEquiv.symm S).backwards.relabel
    ((circlePlace v.seq).sumCongr (circlePlace w.seq)).symm
    ((intervalPlace v.seq).sumCongr (intervalPlace w.seq)).symm
  left_inv d := relabel_backwards d _ _
  right_inv S := congrArg surfaceDatumEquiv (relabel_backwards (surfaceDatumEquiv.symm S)
    ((circlePlace v.seq).sumCongr (circlePlace w.seq)).symm
    ((intervalPlace v.seq).sumCongr (intervalPlace w.seq)).symm)

/-- Lying in one component is symmetric. -/
private theorem mem_component_comm {X : Type*} [TopologicalSpace X] {F : Set X} {x y : X} :
    x ∈ connectedComponentIn F y ↔ y ∈ connectedComponentIn F x := by
  have key : ∀ {x y : X}, x ∈ connectedComponentIn F y → y ∈ connectedComponentIn F x := fun h =>
    connectedComponentIn_eq h ▸
      mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩)
  exact ⟨key, key⟩

/-- **The datum of a cobordism.** A cobordism between words has the datum `d` exactly when it has
the official invariants of `d`. -/
theorem hasInvariants_iff (W : OpenClosedBordism v.toCurve w.toCurve)
    (d : SurfaceDatum.{0, 0, 0} (v.HomCircles w) (v.HomIntervals w)) :
    OpenClosed.HasInvariants W (invariants d) ↔ (OpenClosedWord.wordSurface W).HasDatum d := by
  let M := OpenClosedWord.wordSurface W
  let σ := (circlePlace v.seq).sumCongr (circlePlace w.seq)
  let τ := (intervalPlace v.seq).sumCongr (intervalPlace w.seq)
  have hfree : M.free = W.freeBoundary := MarkedSurface.free_ofBordism W _ _
  have hc : ∀ c, range (OpenClosed.circleMap W (σ c)) = range (M.circleEnd c) := by
    rintro (c | c)
    · refine congrArg range (funext fun z => ?_)
      refine (congrArg W.inEnd (circlePoint_circlePlace _ c z)).trans ?_
      exact (MarkedSurface.circleEnd_ofBordism_inl W _ _ c z).symm
    · have h : M.circleEnd (.inr c) = OpenClosed.circleMap W (σ (.inr c)) ∘ circleFlip :=
        funext fun z => (MarkedSurface.circleEnd_ofBordism_inr W _ _ c z).trans
          (congrArg W.outEnd (circlePoint_circlePlace _ c (circleFlip z)).symm)
      exact (circleFlip.surjective.range_comp _).symm.trans (congrArg range h.symm)
  have hi : ∀ a s, OpenClosed.intervalMap W (τ a) s = M.intervalEnd a (unitInterval.symm s) := by
    rintro (a | a) s
    · refine (congrArg W.inEnd (intervalPoint_intervalPlace _ a (unitInterval.symm s))).trans ?_
      exact (MarkedSurface.intervalEnd_ofBordism_inl W _ _ a _).symm
    · refine (congrArg W.outEnd (intervalPoint_intervalPlace _ a s)).trans ?_
      refine Eq.trans (congrArg (fun t => W.outEnd ((CurvePieces.ofSeq w.seq).interval a t)) ?_)
        (MarkedSurface.intervalEnd_ofBordism_inr W (CurvePieces.ofSeq v.seq)
          (CurvePieces.ofSeq w.seq).reverse a (unitInterval.symm s)).symm
      exact Subtype.ext (by simp [BordismB.coe_intervalFlip])
  have hσ : ∀ c, (invariants d).circleComponent (σ c) = d.circ c := fun c =>
    congrArg d.circ (σ.symm_apply_apply c)
  have hτ : ∀ a, (invariants d).intervalComponent (τ a) = d.intv a := fun a =>
    congrArg d.intv (τ.symm_apply_apply a)
  have hn : ∀ a, (invariants d).next (τ (d.succ a)) = τ a := fun a => by
    show τ (d.succ.symm (τ.symm (τ (d.succ a)))) = τ a
    rw [τ.symm_apply_apply, d.succ.symm_apply_apply]
  rw [hasDatum_iff]
  refine and_congr ?_ (exists_congr fun e => and_congr ?_ (and_congr ?_ ?_))
  · refine (d.succ.trans τ).surjective.forall.trans (forall_congr' fun a => ?_)
    show OpenClosed.intervalMap W ((invariants d).next (τ (d.succ a))) 0 ∈
      connectedComponentIn W.freeBoundary (OpenClosed.intervalMap W (τ (d.succ a)) 1) ↔ _
    rw [hn, hi, hi, mem_component_comm, ← hfree, unitInterval.symm_zero, unitInterval.symm_one]
    exact Iff.rfl
  · refine σ.surjective.forall.trans (forall_congr' fun c => ?_)
    have h := forall_mem_range (f := OpenClosed.circleMap W (σ c))
      (p := fun y => e (.mk y) = d.circ c)
    rw [hc] at h
    rw [hσ]
    exact h.symm.trans forall_mem_range
  · refine τ.surjective.forall.trans (forall_congr' fun a => ?_)
    simp only [hτ, hi]
    exact (unitInterval.symm_involutive.surjective.forall
      (p := fun s => e (.mk (M.intervalEnd a s)) = d.intv a)).symm
  · rw [hfree]
    exact Iff.rfl

/-- **The datum of a morphism.** A morphism of `2Cob^ext` has the datum `d` exactly when it has the
official invariants of `d`. -/
theorem homHasInvariants_iff (f : v ⟶ w)
    (d : SurfaceDatum.{0, 0, 0} (v.HomCircles w) (v.HomIntervals w)) :
    OpenClosed.HomHasInvariants f (invariants d) ↔ OpenClosedWord.HasData f d :=
  exists_congr fun W => and_congr Iff.rfl (hasInvariants_iff W d)

end Published3.Links.SurfaceData
