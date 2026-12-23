import Canon.Lemmas.TangleGeneral.PlaneInterpolation
import Mathlib.Topology.Homotopy.Contractible

/-!
# A good cover of spaces of paths of planes

For a finite list of intervals of time with centres, the paths of planes that stay over each
interval in the ball around its centre form an open set.  When the intervals cover the times and
the set is nonempty it is contractible, by the pointwise path of `planeMix` to one of its
elements, and this remains true inside every set of paths that is kept by these pointwise paths,
such as the paths from the planes orthogonal to a vector to a given plane.  These sets are closed
under intersection and cover all paths, so they form a good cover.

## Main definitions

* `TangleGeneral.pathPiece l`: the paths in the balls of a list over its intervals.
* `TangleGeneral.pathsFromTo u B`: the paths from a plane orthogonal to `u` to `B`.
* `TangleGeneral.IsMixClosed`: sets of paths kept by pointwise paths of planes.

## Main results

* `TangleGeneral.pathPiece_append`: intersections of pieces are pieces.
* `TangleGeneral.exists_mem_pathPiece`: the pieces cover all paths.
* `TangleGeneral.contractibleSpace_pathPiece`: a nonempty piece is contractible.
* `TangleGeneral.isMixClosed_pathsFromTo`: the example of framing paths of slices.
-/

open Set unitInterval

noncomputable section

namespace TangleGeneral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {d : ℕ}

/-- The paths of planes that stay over each interval of a list in the ball around its centre. -/
def pathPiece (l : List ((I × I) × RealGrassmannian d E)) : Set C(I, RealGrassmannian d E) :=
  {γ | ∀ c ∈ l, MapsTo γ (Icc c.1.1 c.1.2) (planeBall c.2)}

/-- The intervals of a list cover the times. -/
def CoversTimes (l : List ((I × I) × RealGrassmannian d E)) : Prop :=
  ∀ t : I, ∃ c ∈ l, t ∈ Icc c.1.1 c.1.2

/-- Intersections of pieces are pieces. -/
theorem pathPiece_append (l l' : List ((I × I) × RealGrassmannian d E)) :
    pathPiece (l ++ l') = pathPiece l ∩ pathPiece l' := by
  ext γ
  simp only [pathPiece, List.mem_append, mem_ofPred_eq, mem_inter_iff, or_imp, forall_and]

/-- A longer list still covers the times. -/
theorem CoversTimes.append {l : List ((I × I) × RealGrassmannian d E)} (h : CoversTimes l)
    (l' : List ((I × I) × RealGrassmannian d E)) : CoversTimes (l ++ l') :=
  fun t => (h t).imp fun _ hc => ⟨List.mem_append_left _ hc.1, hc.2⟩

/-- Pieces are open. -/
theorem isOpen_pathPiece (l : List ((I × I) × RealGrassmannian d E)) : IsOpen (pathPiece l) := by
  induction l with
  | nil => simp [pathPiece]
  | cons c l ih =>
    have e : pathPiece (c :: l) =
        {γ : C(I, RealGrassmannian d E) | MapsTo γ (Icc c.1.1 c.1.2) (planeBall c.2)} ∩
          pathPiece l := by
      ext γ
      simp [pathPiece]
    rw [e]
    exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc (isOpen_planeBall _)).inter ih

/-- **The pieces cover all paths.** -/
theorem exists_mem_pathPiece (γ : C(I, RealGrassmannian d E)) :
    ∃ l, CoversTimes l ∧ γ ∈ pathPiece l := by
  obtain ⟨t, ht0, htm, ⟨N, hN⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun Q => γ ⁻¹' planeBall Q) (fun Q => (isOpen_planeBall Q).preimage γ.continuous)
    fun s _ => mem_iUnion.2 ⟨γ s, self_mem_planeBall _⟩
  choose Q hQ using ht
  refine ⟨(List.range (N + 1)).map fun i => ((t i, t (i + 1)), Q i), fun s => ?_, ?_⟩
  · have hex : ∃ i, s ≤ t (i + 1) := ⟨N, by rw [hN _ (Nat.le_succ N)]; exact le_one'⟩
    refine ⟨_, List.mem_map.2 ⟨Nat.find hex, List.mem_range.2 (Nat.lt_succ_of_le ?_), rfl⟩,
      ?_, Nat.find_spec hex⟩
    · exact Nat.find_le (by rw [hN _ (Nat.le_succ N)]; exact le_one')
    · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
      · rw [h0, ht0]
        exact nonneg'
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h0
        have hlt := not_le.1 (Nat.find_min hex (m := j) (by omega))
        rw [hj, add_comm]
        exact hlt.le
  · intro c hc
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
    exact hQ i

/-- A set of paths is closed under mixing when it contains, with two paths that are everywhere in
common balls, every stage of their pointwise path of planes. -/
def IsMixClosed (A : Set C(I, RealGrassmannian d E)) : Prop :=
  ∀ ⦃γ γ' δ : C(I, RealGrassmannian d E)⦄, γ ∈ A → γ' ∈ A → ∀ s : I,
    (∀ t, ∃ h, δ t = planeMix (⟨(γ t, γ' t), h⟩, s)) → δ ∈ A

/-- The paths from a plane orthogonal to a vector to a given plane. -/
def pathsFromTo (u : E) (B : RealGrassmannian d E) : Set C(I, RealGrassmannian d E) :=
  {γ | (γ 0).1 u = 0 ∧ γ 1 = B}

/-- **The paths from planes orthogonal to a vector to a given plane are closed under mixing.** -/
theorem isMixClosed_pathsFromTo (u : E) (B : RealGrassmannian d E) :
    IsMixClosed (pathsFromTo u B) := by
  intro γ γ' δ hγ hγ' s h
  obtain ⟨_, h0⟩ := h 0
  obtain ⟨_, h1⟩ := h 1
  refine ⟨?_, ?_⟩
  · rw [h0]
    exact planeMix_apply_eq_zero _ s hγ.1 hγ'.1
  · rw [h1, planeMix_of_eq _ (hγ'.2.trans hγ.2.symm)]
    exact hγ.2

/-- **A nonempty piece is contractible** inside every set closed under mixing. -/
theorem contractibleSpace_pathPiece {A : Set C(I, RealGrassmannian d E)} (hA : IsMixClosed A)
    {l : List ((I × I) × RealGrassmannian d E)} (hl : CoversTimes l)
    (hne : (A ∩ pathPiece l).Nonempty) : ContractibleSpace ↥(A ∩ pathPiece l) := by
  obtain ⟨γ₀, hγ₀⟩ := hne
  have hmix : ∀ (γ : ↥(A ∩ pathPiece l)) (t : I),
      ∃ Q, γ.1 t ∈ planeBall Q ∧ γ₀ t ∈ planeBall Q := fun γ t =>
    let ⟨c, hc, ht⟩ := hl t
    ⟨c.2, γ.2.2 c hc ht, hγ₀.2 c hc ht⟩
  let G : C((I × ↥(A ∩ pathPiece l)) × I, RealGrassmannian d E) :=
    planeMix.comp ⟨fun w => (⟨(w.1.2.1 w.2, γ₀ w.2), hmix w.1.2 w.2⟩, w.1.1),
      ((((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).eval
        continuous_snd).prodMk (γ₀.continuous.comp continuous_snd)).subtype_mk _).prodMk
          (continuous_fst.comp continuous_fst)⟩
  have hmem : ∀ w : I × ↥(A ∩ pathPiece l), G.curry w ∈ A ∩ pathPiece l := fun w =>
    ⟨hA w.2.2.1 hγ₀.1 w.1 fun t => ⟨hmix w.2 t, rfl⟩,
      fun c hc t ht => planeMix_mem_planeBall _ _ (w.2.2.2 c hc ht) (hγ₀.2 c hc ht)⟩
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨γ₀, hγ₀⟩, ⟨{
    toFun := fun w => ⟨G.curry w, hmem w⟩
    continuous_toFun := G.curry.continuous.subtype_mk _
    map_zero_left := fun γ => Subtype.ext (ContinuousMap.ext fun t => planeMix_zero _)
    map_one_left := fun γ => Subtype.ext (ContinuousMap.ext fun t => planeMix_one _) }⟩⟩

end TangleGeneral
