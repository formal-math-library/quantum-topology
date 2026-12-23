import Canon.Models.OneStrandHHH

namespace ShiftedOneStrandHHH

open CategoryTheory CategoryTheory.Limits TriplyGraded OneStrandHHH TensorProduct

open scoped GradedBimodule

attribute [local instance] actModule hasZeroObject

/-- The complex with the bimodule `R_1` in homological degree `d` and zero elsewhere.
See more: Elias–Hogancamp, On the computation of torus link homology, §4.1, pdf p. 26.
-/
noncomputable abbrev singleR1At (d : ℤ) : CochainComplex (Bim 1) ℤ :=
  (CochainComplex.singleFunctor (Bim 1) d).obj reg

/-- The term of `singleR1At d` in a homological degree `j ≠ d` has a trivial underlying module.
See more: Elias–Hogancamp, On the computation of torus link homology, §4.1, pdf p. 26.
-/
theorem subsingleton_singleR1At_X {d j : ℤ} (hj : j ≠ d) :
    Subsingleton ((singleR1At d).X j).bimod :=
  subsingleton_of_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) d reg j hj)

/-- Each graded piece of each term of `singleR1At d` spans a finite-dimensional `ℚ`-space: in
degree `d` the pieces are those of `R_1 = ℚ[x]`, elsewhere the term is zero.
See more: Elias–Hogancamp, On the computation of torus link homology, §2.4, pdf p. 17.
-/
theorem finiteDimensional_span_singleR1At (d j e : ℤ) :
    FiniteDimensional ℚ
      (Submodule.span ℚ (((singleR1At d).X j).grading e : Set ((singleR1At d).X j).bimod)) := by
  by_cases hj : j = d
  · subst hj
    rw [show (singleR1At j).X j = reg from HomologicalComplex.single_obj_X_self _ _ _]
    have := finiteDimensional_grading e
    have : Module.Finite ℚ (LinearMap.range
        (toReg ∘ₗ (SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) e).subtype)) :=
      Module.Finite.range _
    refine Submodule.finiteDimensional_of_le (K := ℚ) (V := reg.bimod)
      (S₂ := LinearMap.range
        (toReg ∘ₗ (SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) e).subtype))
      (Submodule.span_le.2 ?_)
    intro m hm
    exact ⟨⟨show R1 from m, hm⟩, rfl⟩
  · have := subsingleton_singleR1At_X hj
    refine Submodule.finiteDimensional_of_le (S₂ := ⊥) (le_bot_iff.2 ?_)
    exact Subsingleton.elim _ _

/-- The graded pieces of every term of `singleR1At d` vanish in negative degree.
See more: Elias–Hogancamp, On the computation of torus link homology, §2.4, pdf p. 17.
-/
theorem grading_singleR1At_of_neg (d j e : ℤ) (he : e < 0) :
    ((singleR1At d).X j).grading e = ⊥ := by
  by_cases hj : j = d
  · subst hj
    rw [show (singleR1At j).X j = reg from HomologicalComplex.single_obj_X_self _ _ _]
    refine le_bot_iff.1 fun m hm => ?_
    have hm' : (show R1 from m) ∈ SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) e := hm
    rw [grading_of_neg he] at hm'
    exact (AddSubgroup.mem_bot).2
      ((Submodule.mem_bot (R := ℚ) (M := R1) (x := show R1 from m)).1 hm')
  · have := subsingleton_singleR1At_X hj
    exact le_bot_iff.1 fun m _ => (AddSubgroup.mem_bot).2 (Subsingleton.elim m 0)

/-- The graded piece of degree `0` of the term `R_1` of `singleR1At d` is not zero: it holds `1`.
See more: Elias–Hogancamp, On the computation of torus link homology, §2.4, pdf p. 17.
-/
theorem grading_singleR1At_zero_ne_bot (d : ℤ) : ((singleR1At d).X d).grading 0 ≠ ⊥ := by
  rw [show (singleR1At d).X d = reg from HomologicalComplex.single_obj_X_self _ _ _]
  intro h
  have h1 : (show reg.bimod from (1 : R1)) ∈ reg.grading 0 :=
    (SetLike.GradedOne.one_mem :
      (1 : R1) ∈ SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) 0)
  rw [h, AddSubgroup.mem_bot] at h1
  have h2 := gen_pow_ne_zero 0
  rw [pow_zero] at h2
  exact h2 h1

/-- The term of `HH(singleR1At d)` in a homological degree `j ≠ d` is zero.
See more: Elias–Hogancamp, On the computation of torus link homology, §4.1, pdf pp. 25–26.
-/
theorem isZero_HH_singleR1At_X (d : ℤ) {j : ℤ} (hj : j ≠ d) (k : ℕ) (e : ℤ) :
    IsZero ((HH 1 (singleR1At d) d d k e).X j) :=
  ShortComplex.isZero_homology_of_isZero_X₂ ((koszulGraded ((singleR1At d).X j) e).sc k)
    (isZero_koszulGraded_X_of_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) d reg j hj) e k)

/-- `singleR1` is also bounded below by `−1`. For use as a local instance.
See more: none printed; ours
-/
theorem isStrictlyGE_singleR1_neg_one : singleR1.IsStrictlyGE (-1) :=
  CochainComplex.isStrictlyGE_of_ge singleR1 (-1) 0 (by norm_num)

/-- `singleR1` is also bounded above by `1`. For use as a local instance.
See more: none printed; ours
-/
theorem isStrictlyLE_singleR1_one : singleR1.IsStrictlyLE 1 :=
  CochainComplex.isStrictlyLE_of_le singleR1 0 1 (by norm_num)

end ShiftedOneStrandHHH
