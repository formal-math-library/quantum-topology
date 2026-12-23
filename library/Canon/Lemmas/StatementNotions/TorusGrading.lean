/-
The isomorphism of Morton and Samuelson carries one grading onto the other.
-/
import Canon.Lemmas.Homfly.FramedSkein.DegreeGrading
import Canon.Lemmas.Homfly.FramedSkein.HomologyGrading

/-!
# The grading of the torus skein algebra

The homology class of a link on the torus is its pair of total degrees over the two circles, so an
element of the skein algebra is sorted by the two decompositions by degree.  The elliptic Hall
algebra is the sum of its graded pieces, hence an isomorphism which sends every generator `u_x` to
a multiple of `P_x` carries each graded piece onto the one of the same degree.

## Main results

* `StatementNotions.TorusGrading.exists_projection`: the projection to the links of one class.
* `StatementNotions.TorusGrading.map_gradedPiece_eq`: the isomorphism is graded.
-/

noncomputable section

namespace StatementNotions.TorusGrading

open Homfly Homfly.TorusAlgebra EllipticHall

variable {K : Type*} [Field K] {v s : Kˣ}

/-- For each class `n` a linear map keeps the elements of class `n` and kills those of any other
class. -/
theorem exists_projection (n : ℤ × ℤ) : ∃ π : TorusAlgebra v s →ₗ[K] TorusAlgebra v s,
    ∀ m, ∀ P ∈ TorusAlgebra.gradedPiece v s m, π P = if m = n then P else 0 := by
  obtain ⟨D, hD⟩ := FramedSkein.exists_degree_decomposition
    (o := Skein.thickenedOrientation Surface.torusOrientation) (a := (↑v⁻¹ : K))
    (z := (s : K) - ↑s⁻¹) (δ := ((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹))
    (p := fun q => q.1.1) (continuous_fst.comp continuous_fst)
  obtain ⟨D', hD'⟩ := FramedSkein.exists_degree_decomposition
    (o := Skein.thickenedOrientation Surface.torusOrientation) (a := (↑v⁻¹ : K))
    (z := (s : K) - ↑s⁻¹) (δ := ((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹))
    (p := fun q => q.1.2) (continuous_snd.comp continuous_fst)
  refine ⟨((Finsupp.lapply n.2).comp D').comp ((Finsupp.lapply n.1).comp D), fun m P hP => ?_⟩
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨k, b, hb, d, hd, rfl, rfl⟩ := hP
    have h₁ := hD k b hb (fun i => (d i).1) fun i => (hd i).1
    have h₂ := hD' k b hb (fun i => (d i).2) fun i => (hd i).2
    rw [← Prod.fst_sum] at h₁
    rw [← Prod.snd_sum] at h₂
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, h₁, Finsupp.lapply_apply,
      Finsupp.lapply_apply, Finsupp.single_apply]
    by_cases h : (∑ i, d i).1 = n.1
    · rw [if_pos h, h₂, Finsupp.single_apply]
      simp [Prod.ext_iff, h]
    · rw [if_neg h, map_zero, Finsupp.coe_zero, Pi.zero_apply,
        if_neg fun h' => h (congrArg Prod.fst h')]
  | zero => simp
  | add P Q _ _ hP hQ => rw [map_add, hP, hQ]; split_ifs <;> simp
  | smul c P _ hP => rw [map_smul, hP]; split_ifs <;> simp

/-- The elliptic Hall algebra is the sum of its graded pieces. -/
theorem iSup_gradedPiece : ⨆ n, DiagonalAlgebra.gradedPiece s n = ⊤ := by
  let π : FreeAlgebra K Index →ₐ[K] DiagonalAlgebra s :=
    RingQuot.mkAlgHom K (IsHallRelation (diagonalTerm s))
  let S : Submodule K (DiagonalAlgebra s) :=
    Submodule.span K (Set.range fun l : List Index => (l.map (DiagonalAlgebra.u s)).prod)
  have key : ∀ f, π f ∈ S := by
    intro f
    induction f using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨[], rfl⟩)
    | grade1 x => exact Submodule.subset_span ⟨[x], List.prod_singleton⟩
    | mul a b ha hb =>
      rw [map_mul]
      have h := Submodule.mul_mem_mul ha hb
      rw [Submodule.span_mul_span] at h
      refine Submodule.span_mono ?_ h
      rintro _ ⟨_, ⟨l, rfl⟩, _, ⟨l', rfl⟩, rfl⟩
      exact ⟨l ++ l', by simp⟩
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  refine top_unique fun e _ => ?_
  obtain ⟨f, rfl⟩ : ∃ f, π f = e := RingQuot.mkAlgHom_surjective K _ e
  refine Submodule.span_le.2 ?_ (key f)
  rintro _ ⟨l, rfl⟩
  exact Submodule.mem_iSup_of_mem _ (Submodule.subset_span ⟨l, rfl, rfl⟩)

/-- An algebra isomorphism which sends every generator `u_x` to a multiple of the element `P_x`
carries the elements of degree `n` onto those of homology class `n`. -/
theorem map_gradedPiece_eq (Φ : DiagonalAlgebra s ≃ₐ[K] TorusAlgebra v s)
    (hΦ : ∀ (x : ℤ × ℤ) (hx : x ≠ 0), ∃ (c : K) (P : TorusAlgebra v s),
      IsSlopePowerSum v s x P ∧ Φ (DiagonalAlgebra.u s ⟨x, hx⟩) = c • P) (n : ℤ × ℤ) :
    (DiagonalAlgebra.gradedPiece s n).map Φ.toLinearMap = TorusAlgebra.gradedPiece v s n := by
  have hprod : ∀ l : List Index, Φ (l.map (DiagonalAlgebra.u s)).prod ∈
      TorusAlgebra.gradedPiece v s (l.map fun x : Index => (x : ℤ × ℤ)).sum := by
    intro l
    induction l with
    | nil => simpa using one_mem_gradedPiece
    | cons x l ih =>
      obtain ⟨c, P, hP, h⟩ := hΦ x x.2
      have hx : Φ (DiagonalAlgebra.u s x) ∈ TorusAlgebra.gradedPiece v s x :=
        h ▸ Submodule.smul_mem _ c hP.mem_gradedPiece
      rw [List.map_cons, List.map_cons, List.prod_cons, map_mul]
      exact mul_mem_gradedPiece hx ih
  have hle : ∀ m, (DiagonalAlgebra.gradedPiece s m).map Φ.toLinearMap ≤
      TorusAlgebra.gradedPiece v s m := by
    intro m
    rw [Submodule.map_le_iff_le_comap, DiagonalAlgebra.gradedPiece, Submodule.span_le]
    rintro _ ⟨l, rfl, rfl⟩
    exact hprod l
  refine (hle n).antisymm fun P hP => ?_
  obtain ⟨π, hπ⟩ := exists_projection (v := v) (s := s) n
  have hker : ∀ e : DiagonalAlgebra s,
      π (Φ e) ∈ (DiagonalAlgebra.gradedPiece s n).map Φ.toLinearMap := by
    intro e
    have he : e ∈ ⨆ m, DiagonalAlgebra.gradedPiece s m := by rw [iSup_gradedPiece]; trivial
    induction he using Submodule.iSup_induction' with
    | mem m e he =>
      rw [hπ m (Φ e) (hle m ⟨e, he, rfl⟩)]
      split_ifs with h
      · exact ⟨e, h ▸ he, rfl⟩
      · exact zero_mem _
    | zero => simp
    | add e f _ _ he hf => rw [map_add, map_add]; exact add_mem he hf
  have := hker (Φ.symm P)
  rwa [AlgEquiv.apply_symm_apply, hπ n P hP, if_pos rfl] at this

end StatementNotions.TorusGrading

end
