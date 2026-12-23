/-
Filling systems of a connected surface.
-/
import Canon.Lemmas.FareySet.OfSurface
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.OrderedEnds
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.InteriorConnected
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.BaseTriangulation
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.CuspedCover
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.EndChords
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Proofs.Dictionary

/-!
# Filling systems of connected surfaces

The filling systems of a connected surface with ends are those of a group that acts on a cyclically
ordered set. Discs with at most two ends and annuli without ends have one filling system, as the
empty set.

## Main definitions

* `StatementNotions.OpenModuli.HasFareySet`: surfaces with one filling system or with a universal
  cover that has cusps.

## Main results

* `StatementNotions.OpenModuli.CappedSurface.hasFareySet`: connected capped surfaces.
* `StatementNotions.OpenModuli.HasFareySet.exists_orderIso`: their filling systems.
* `StatementNotions.OpenModuli.HasFareySet.exists_strip_mk_eq`: arcs can be moved off a cut system.
-/

open Set Function Topology FareySet Manifold OpenClosedTFT
open scoped ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

/-- Filling systems have at most as many arcs as an ideal triangulation. -/
theorem encard_translates_le {S E G C ι : Type*} [TopologicalSpace S] [TopologicalSpace E]
    [SimplyConnectedSpace E] [Group G] [CircularOrder C] [MulAction G C] [MulAction G E] {p : E → S}
    {cusp : C → Filter E} (T : IdealTriangulation G p cusp ι) {b : Set (Sym2 C)}
    (hb : IsFilling G b) :
    {o | ∃ x y, s(x, y) ∈ b ∧ o = translates G x y}.encard ≤ Nat.card ι := by
  have := T.isFareyAction
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨t, ht, htc⟩ := exists_subset_encard_eq (k := (Nat.card ι + 1 : ℕ))
    (Order.add_one_le_of_lt hlt)
  have : Finite t := finite_of_encard_eq_coe htc
  choose x y hxy ho using fun o : t => ht o.2
  have hor : ∀ o o' (g : G), s(g • x o, g • y o) = s(x o', y o') → o = o' := fun o o' g h => by
    have key : ∀ {o o'} (g : G), s(g • x o, g • y o) = s(x o', y o') → o'.1 ⊆ o.1 :=
      fun {o o'} g h s hs => by
        obtain ⟨g', rfl⟩ : s ∈ translates G (x o') (y o') := ho o' ▸ hs
        rw [ho o]
        refine ⟨g' * g, ?_⟩
        simpa [mul_smul] using (congrArg (Sym2.map fun c => g' • c) h).symm
    refine Subtype.ext ((key g⁻¹ ?_).antisymm (key g h))
    simpa using (congrArg (Sym2.map fun c => g⁻¹ • c) h).symm
  have hinj : Injective fun o => s(x o, y o) := fun o o' h => hor o o' 1 (by simpa using h)
  have h1 := T.card_le_of_compatible (finite_range fun o => s(x o, y o)).toFinset (by
    simp only [Finite.mem_toFinset, forall_mem_range, Sym2.mk_isDiag_iff]
    exact fun o => hb.ne _ _ (hxy o)) (by
    simp only [Finite.mem_toFinset, forall_mem_range]
    exact fun o o' g => hb.not_crosses _ (hxy o) _ (hb.smul_mem g _ _ (hxy o'))) (by
    simp only [Finite.mem_toFinset, forall_mem_range]
    exact fun o o' g h => by rw [hor o o' g h])
  rw [← ncard_eq_toFinset_card _ (finite_range _), ← image_univ, ncard_image_of_injective _ hinj,
    ncard_univ, Nat.card_coe_set_eq, ncard, htc] at h1
  exact (Nat.lt_succ_self _).not_ge h1

/-- The surface with the ends `c` has one filling system, or its filling systems are those of the
cusps of a universal cover, where the ends join neighbours. -/
def HasFareySet {S κ : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    (c : κ → Strip S) : Prop :=
  (∀ A, IsFillingSystem c A ↔ A = univ) ∨
    ∃ (G C E X W ι : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C)
      (_ : TopologicalSpace E) (_ : MulAction G E) (_ : SimplyConnectedSpace E)
      (_ : LocallyPathConnectedSpace E) (_ : TopologicalSpace X) (_ : MulAction G X)
      (_ : SimplyConnectedSpace X) (_ : LocallyPathConnectedSpace X) (_ : TopologicalSpace W)
      (P : Set W) (p : E → {x : W // x ∉ P}) (q : X → W) (e : E → X) (j : S → W)
      (cusp : C → Filter E) (k : X → C) (_ : IdealTriangulation G p cusp ι),
      IsCuspedCover (G := G) p q e j cusp k ∧ chords q j k (arcClasses c) = sides C

namespace HasFareySet

variable {S κ : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S]
  [SecondCountableTopology S] [IsManifold (𝓡∂ 2) ∞ S] {c : κ → Strip S} (h : HasFareySet c)

include h

/-- **The filling systems** are those of a group that acts on a cyclically ordered set. -/
theorem exists_orderIso (hcut : ∃ (n : ℕ) (κ : Fin n → Strip S), IsCutSystem κ) :
    ∃ (G C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C) (_ : IsFareyAction G C)
      (N : ℕ), (∀ x : C, IsFreePart G x) ∧ (∀ b : Set (Sym2 C), IsFilling G b →
        {o | ∃ x y, s(x, y) ∈ b ∧ o = translates G x y}.encard ≤ N) ∧
      Nonempty ({A // IsFillingSystem c A} ≃o {b : Set (Sym2 C) // IsFilling G b}) := by
  obtain h | ⟨G, C, E, X, W, ι, _, _, _, _, _, _, _, _, _, _, _, _, P, p, q, e, j, cusp, k, T, h,
    hc⟩ := h
  · let _ : Unique {A // IsFillingSystem c A} :=
      ⟨⟨univ, (h _).2 rfl⟩, fun A => Subtype.ext ((h _).1 A.2)⟩
    let _ : CircularOrder Empty := LinearOrder.toCircularOrder Empty
    have h2 : ∀ b : Set (Sym2 Empty), b = ∅ := fun b => eq_empty_of_isEmpty b
    let _ : Unique {b : Set (Sym2 Empty) // IsFilling (Equiv.Perm Empty) b} :=
      ⟨⟨∅, by constructor <;> simp⟩, fun b => Subtype.ext (h2 _)⟩
    exact ⟨Equiv.Perm Empty, Empty, inferInstance, inferInstance, inferInstance,
      ⟨fun _ => isEmptyElim, fun _ => isEmptyElim, fun _ _ _ _ => Subsingleton.elim _ _⟩, 0,
      isEmptyElim, fun b _ => by simp, ⟨.ofUnique _ _⟩⟩
  · obtain ⟨Φ, -⟩ := h.exists_orderIso T hc hcut
    exact ⟨G, C, inferInstance, inferInstance, inferInstance, T.isFareyAction, _, isFreePart T,
      fun b hb => encard_translates_le T hb, ⟨Φ⟩⟩

/-- **An arc of a filling system can be moved off the arcs of a smaller cut system.** -/
theorem exists_strip_mk_eq {ι : Type} [Finite ι] {l : ι → Strip S} (hl : IsCutSystem l)
    {A : Set (ArcClass ((𝓡∂ 2).boundary S))} (hA : IsFillingSystem c A) (hlA : arcClasses l ⊆ A)
    {a : ArcClass ((𝓡∂ 2).boundary S)} (ha : a ∈ A)
    (hal : a ∉ constantArcs ((𝓡∂ 2).boundary S) ∪ arcClasses c ∪ arcClasses l) :
    ∃ d : Strip S, (∀ i, Disjoint (range d.arc.1) (range (l i).arc.1)) ∧ .mk d.arc = a := by
  obtain h | ⟨G, C, E, X, W, ι, _, _, _, _, _, _, _, _, _, _, _, _, P, p, q, e, j, cusp, k, T, h,
    hc⟩ := h
  · exact (hal (((h _).1 (hl.isFillingSystem c)).ge (mem_univ a))).elim
  · exact h.exists_strip_mk_eq T hc hl hA hlA ha hal

end HasFareySet

namespace CappedSurface

variable {ι : Type} {M : CappedSurface ι}

/-- Every boundary circle of a capped surface has free points. -/
theorem nonempty_inter_free {y : M.carrier} (hy : y ∈ (𝓡∂ 2).boundary M.carrier) :
    (connectedComponentIn ((𝓡∂ 2).boundary M.carrier) y ∩ M.free).Nonempty := by
  by_cases hf : y ∈ M.free
  · exact ⟨y, mem_connectedComponentIn hy, hf⟩
  · obtain ⟨i, u, -, rfl⟩ : ∃ i, ∃ u ∈ Ioo (-1 : ℝ) 1, M.cap i (edgePoint u) = y := by
      by_contra! h
      exact hf ⟨hy, h⟩
    have h1 : IsPreconnected (range fun u => M.cap i (edgePoint u)) := isPreconnected_range
      ((M.isLocalDiffeomorph_cap i).contMDiff.continuous.comp continuous_edgePoint)
    refine ⟨M.cap i (edgePoint 1), h1.subset_connectedComponentIn ⟨u, rfl⟩ ?_ ⟨1, rfl⟩,
      M.edge_mem_free (by simp)⟩
    rintro _ ⟨v, rfl⟩
    rw [← mem_preimage, (M.isLocalDiffeomorph_cap i).preimage_boundary (by simp),
      HalfSpace.mem_boundary_iff]
    simp [edgePoint_val]

variable (M) in
/-- The complement of the free boundary is connected. -/
theorem connectedSpace_compl_free [ConnectedSpace M.carrier] :
    ConnectedSpace {x : M.carrier // x ∉ M.free} := by
  have hd := (𝓡∂ 2).dense_interior (M := M.carrier)
  refine isConnected_iff_connectedSpace.1 (IsConnected.subset_closure ⟨hd.nonempty,
    isPreconnected_interior (n := 2)⟩ (fun x hx hf => ?_) (hd.closure_eq ▸ subset_univ _))
  exact disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hx hf.1

/-- A connected capped surface that is neither a disc with at most two free arcs nor an annulus has a
universal cover with cusps. -/
theorem exists_cusps [Finite ι] [ConnectedSpace M.carrier]
    (hM : ((𝓡∂ 2).boundary M.carrier).Nonempty)
    (hex : ¬ (SimplyConnectedSpace M.carrier ∧ Nat.card (ConnectedComponents M.free) ≤ 2 ∨
      Surface.IsOfType M.carrier 0 2 0 ∧ M.free = (𝓡∂ 2).boundary M.carrier))
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {j : S → M.carrier} (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j)
    (hji : Injective j) (hjr : range j = M.opened) :
    ∃ (G C E X ι' : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C)
      (_ : TopologicalSpace E) (_ : MulAction G E) (_ : SimplyConnectedSpace E)
      (_ : TopologicalSpace X) (_ : MulAction G X) (_ : SimplyConnectedSpace X)
      (p : E → {x : M.carrier // x ∉ M.free}) (q : X → M.carrier) (e : E → X)
      (cusp : C → Filter E) (k : X → C) (_ : IdealTriangulation G p cusp ι'),
      IsCuspedCover (G := G) p q e j cusp k := by
  push Not at hex
  have := M.finite_connectedComponents_free
  obtain ⟨y, hy⟩ := hM
  have := M.connectedSpace_compl_free
  obtain ⟨n, ι', ⟨T₀⟩⟩ := exists_idealTriangulation_compl M.orientation M.isClosed_free
    (fun x hx => hx.1) ((M.nonempty_inter_free hy).mono inter_subset_right)
    (fun y hy => M.nonempty_inter_free hy) (fun h => hex.1 h) fun h => hex.2 h.1 h.2
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, T, -⟩ :=
    IdealTriangulation.exists_lift_of_surface T₀
  obtain ⟨X, _, _, _, q, e, k, h⟩ := M.exists_isCuspedCover T hj hji hjr
  exact ⟨G, C, E, X, ι', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, p, q, e, cusp, k, T, h⟩

/-- **A connected capped surface** has one filling system or a universal cover with cusps. -/
theorem hasFareySet [Finite ι] [ConnectedSpace M.carrier]
    (hM : ((𝓡∂ 2).boundary M.carrier).Nonempty) {S κ : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {j : C(S, M.carrier)}
    {c : κ → Strip S}
    (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j) (hji : Injective j) (hjr : range j = M.opened)
    (hjf : MapsTo j ((𝓡∂ 2).boundary S) M.free)
    (hc : ∀ i, ∃ A ∈ arcClasses c, ∃ r, ArcClass.map j hjf A = .mk (M.capArc i r))
    (hc' : ∀ A ∈ arcClasses c, ∃ i r, ArcClass.map j hjf A = .mk (M.capArc i r) ∨
      ArcClass.map j hjf A.reverse = .mk (M.capArc i r))
    (hcut : ∃ (n : ℕ) (κ : Fin n → Strip S), IsCutSystem κ) : HasFareySet c := by
  have := M.finite_connectedComponents_free
  by_cases hex : SimplyConnectedSpace M.carrier ∧ Nat.card (ConnectedComponents M.free) ≤ 2 ∨
      Surface.IsOfType M.carrier 0 2 0 ∧ M.free = (𝓡∂ 2).boundary M.carrier
  · exact .inl fun A => isFillingSystem_iff_eq_univ hj hji hjr hjf hc hcut hex
  · obtain ⟨G, C, E, X, ι', _, _, _, _, _, _, _, _, _, p, q, e, cusp, k, T, h⟩ :=
      exists_cusps hM hex hj hji hjr
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) M.carrier
    have : LocallyPathConnectedSpace X :=
      h.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph.locallyPathConnectedSpace
    exact .inr ⟨G, C, E, X, M.carrier, ι', inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, h.isOpenEmbedding.locallyPathConnectedSpace,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, M.free, p, q, e, j,
      cusp, k, T, h, chords_ends h T hc hc'⟩

end CappedSurface

end StatementNotions.OpenModuli
