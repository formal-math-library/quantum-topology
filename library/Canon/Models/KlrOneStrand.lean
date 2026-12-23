import Canon.RepresentationTheory.Categorification.KLR.GradedInd.Grading
import Canon.RepresentationTheory.Categorification.KLR.Prelude

noncomputable section

open QuiverHecke

namespace KlrOneStrand

/-- The graph with one vertex and no edge. -/
abbrev G₁ : SimpleGraph (Fin 1) := ⊥

/-- The weight `ν₁ = 1·0`: one strand. -/
abbrev ν₁ : Fin 1 →₀ ℕ := Finsupp.single 0 1

/-- `|ν₁| = 1`. -/
theorem ν₁_degree : ν₁.degree = 1 := Finsupp.degree_single 0 1

/-- The one sequence of `Seq(ν₁)`: the strand labelled `0`. -/
abbrev s₁ : Fin ν₁.degree → Fin 1 := fun _ => 0

/-- `s₁ ∈ Seq(ν₁)`. -/
theorem s₁_mem_seq : s₁ ∈ KLR.seq ν₁.degree ν₁ := by
  show Finset.univ.val.map s₁ = Finsupp.toMultiset ν₁
  rw [Finsupp.toMultiset_single, Multiset.map_const', Finset.card_val, Finset.card_univ,
    Fintype.card_fin, ν₁_degree, one_nsmul, Multiset.replicate_one]

/-- Every sequence on one strand of a one-vertex graph is `s₁`. -/
theorem eq_s₁ (j : Fin ν₁.degree → Fin 1) : j = s₁ := funext fun _ => Subsingleton.elim _ _

/-- On one strand there are no crossings. -/
theorem degree_sub_one : ν₁.degree - 1 = 0 := by rw [ν₁_degree]

open scoped Classical in
/-- The evaluation `R → ℚ` on one strand: `1_j ↦ [j = s₁]`, `x_{a,j} ↦ [j = s₁]`. -/
def ev : G₁.KlrHull ℚ ν₁.degree →ₐ[ℚ] ℚ :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ fun
    | .idem j => if j = s₁ then 1 else 0
    | .dot _ j => if j = s₁ then 1 else 0
    | .cross c _ => (Fin.cast degree_sub_one c).elim0, by
    rintro a b (h' | ⟨h', -⟩)
    · cases h' with
      | idem ν ν' =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply]
        split_ifs <;> simp_all
      | dot a ν =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply]
        split_ifs <;> simp
      | dot_comm a b ν => simp only [map_mul, FreeAlgebra.lift_ι_apply]
      | cross c _ => exact (Fin.cast degree_sub_one c).elim0
      | quad c _ => exact (Fin.cast degree_sub_one c).elim0
      | far c _ _ _ => exact (Fin.cast degree_sub_one c).elim0
      | braid c _ _ _ => exact (Fin.cast degree_sub_one c).elim0
      | mixed c _ _ => exact (Fin.cast degree_sub_one c).elim0
    · exact h'.elim⟩

/-- `ev 1_j = 1`. -/
theorem ev_idem (j : Fin ν₁.degree → Fin 1) : ev (Hull.gen _ _ ∅ (.idem j)) = 1 := by
  rw [ev, Hull.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  exact if_pos (eq_s₁ j)

/-- `ev x_{a,j} = 1`. -/
theorem ev_dot (a : Fin ν₁.degree) (j : Fin ν₁.degree → Fin 1) :
    ev (Hull.gen _ _ ∅ (.dot a j)) = 1 := by
  rw [ev, Hull.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  exact if_pos (eq_s₁ j)

/-- `ev 1_ν₁ = 1`. -/
theorem ev_klrUnit : ev (G₁.klrUnit ℚ ν₁) = 1 := by
  rw [SimpleGraph.klrUnit_eq_sum, map_sum]
  have hS : (KLR.seq_finite ν₁.degree ν₁).toFinset = {s₁} := by
    ext j
    rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
    exact ⟨fun _ => eq_s₁ j, fun h => h ▸ s₁_mem_seq⟩
  rw [hS, Finset.sum_singleton]
  exact ev_idem s₁

/-- The dot `x_{0,s₁}` of the one strand. -/
abbrev dot₁ : G₁.KlrHull ℚ ν₁.degree :=
  Hull.gen _ _ ∅ (.dot ⟨0, by rw [ν₁_degree]; exact Nat.one_pos⟩ s₁)

/-- The dot has degree `2` (one vertex, `i · i = 2`). -/
theorem dot₁_mem : dot₁ ∈ G₁.klrGradedPart ℚ ν₁.degree 2 := by
  have h := SimpleGraph.gen_mem_klrGradedPart (G := G₁) (k := ℚ)
    (Gen.dot ⟨0, by rw [ν₁_degree]; exact Nat.one_pos⟩ s₁)
  rwa [SimpleGraph.klrDegree_dot] at h

end KlrOneStrand
