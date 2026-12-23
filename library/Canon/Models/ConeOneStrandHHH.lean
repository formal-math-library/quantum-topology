import Canon.Models.ShiftedOneStrandHHH
import Mathlib.Algebra.Homology.Double

namespace ConeOneStrandHHH

open CategoryTheory CategoryTheory.Limits TriplyGraded OneStrandHHH ShiftedOneStrandHHH
  TensorProduct

open scoped GradedBimodule

attribute [local instance] actModule hasZeroObject

/-- The shifted bimodule `R_1(2)`, with pieces `R_1(2)_j = R_{1, j+2}`.
See more: Elias–Hogancamp, On the computation of torus link homology, §2.4, pdf p. 17.
-/
noncomputable abbrev reg2 : Bim 1 := (GradedBimodule.shift 2).obj reg

/-- Multiplication by `x`, `R_1 → R_1(2)`: a bimodule map of degree `0`.
See more: none printed; ours.
-/
noncomputable def mulX : reg ⟶ reg2 where
  hom := ModuleCat.ofHom
    (LinearMap.lsmul (R1 ⊗[ℚ] R1ᵐᵒᵖ) reg.bimod (gen (0 : Fin 1) ⊗ₜ (1 : R1ᵐᵒᵖ)))
  map_mem {i m} hm := by
    have h := reg.isGrading.left_mem (gen_mem (0 : Fin 1)) hm
    rw [add_comm] at h
    exact h

/-- Multiplication by `x` on `R_1` is injective: `R_1 = ℚ[x]` has no zero divisors.
See more: Elias–Hogancamp, On the computation of torus link homology, §2.4, pdf p. 17.
-/
theorem mulX_injective : Function.Injective mulX.hom.hom := by
  intro m m' h
  change act (gen (0 : Fin 1) ⊗ₜ (1 : R1ᵐᵒᵖ)) * (show R1 from m) =
    act (gen (0 : Fin 1) ⊗ₜ (1 : R1ᵐᵒᵖ)) * (show R1 from m') at h
  rw [act_tmul, MulOpposite.unop_one, mul_one] at h
  have hx : (gen (0 : Fin 1) : R1) ≠ 0 := by
    have := gen_pow_ne_zero 1
    rwa [pow_one] at this
  change (show R1 from m) = show R1 from m'
  exact mul_left_cancel₀ hx h

/-- The cone of `x`: `R_1` in homological degree `0`, `R_1(2)` in degree `1`, the differential
multiplication by `x`, zero elsewhere.
See more: none printed; ours
-/
noncomputable abbrev cone : CochainComplex (Bim 1) ℤ :=
  HomologicalComplex.double mulX (show (ComplexShape.up ℤ).Rel 0 1 by simp)

/-- The cone is zero below homological degree `0`. A local instance.
See more: none printed; ours, serving the notion
-/
theorem cone_isStrictlyGE : cone.IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact HomologicalComplex.isZero_double_X _ _ i (by omega) (by omega)

/-- The cone is zero above homological degree `1`. A local instance.
See more: none printed; ours, serving the definition
-/
theorem cone_isStrictlyLE : cone.IsStrictlyLE 1 := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  exact HomologicalComplex.isZero_double_X _ _ i (by omega) (by omega)

attribute [local instance] cone_isStrictlyGE cone_isStrictlyLE

/-- The underlying map of an isomorphism of graded bimodules is injective.
See more: none printed; plumbing.
-/
theorem injective_of_iso {n : ℕ} {M N : Bim n} (e : M ≅ N) : Function.Injective e.hom.hom.hom := by
  intro x y h
  have h' := congrArg (fun f : M ⟶ M => f.hom.hom) e.hom_inv_id
  have hx : e.inv.hom.hom (e.hom.hom.hom x) = x := LinearMap.congr_fun h' x
  have hy : e.inv.hom.hom (e.hom.hom.hom y) = y := LinearMap.congr_fun h' y
  rw [← hx, ← hy, h]

/-- The differential `cone^0 → cone^1` has injective underlying map.
See more: Elias–Hogancamp, On the computation of torus link homology, §4.1, pdf p. 26.
-/
theorem cone_d_injective : Function.Injective (cone.d 0 1).hom.hom := by
  have h01 : (0 : ℤ) ≠ 1 := by simp
  have hr : (ComplexShape.up ℤ).Rel 0 1 := by simp
  rw [HomologicalComplex.double_d _ _ h01]
  have h1 := injective_of_iso (HomologicalComplex.doubleXIso₁ mulX hr h01).symm
  have h0 := injective_of_iso (HomologicalComplex.doubleXIso₀ mulX hr)
  exact h1.comp (mulX_injective.comp h0)

/-- A degree-`0` bimodule map with injective underlying map induces a mono on `HH^0` in every
internal degree.
See more: Elias–Hogancamp, On the computation of torus link homology, §4.1, pdf p. 25.
-/
theorem mono_homologyMap_zero {n : ℕ} {M N : Bim n} (g : M ⟶ N)
    (hg : Function.Injective g.hom.hom) (e : ℤ) :
    Mono (HomologicalComplex.homologyMap (koszulGradedMap g e) 0) := by
  have hf : Mono ((koszulGradedMap g e).f 0) := by
    rw [ModuleCat.mono_iff_injective]
    intro x y h
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    exact Module.Flat.lTensor_preserves_injective_linearMap
      (g.hom.hom.restrictScalars ℚ) hg h'
  have hK := (koszulGraded M e).isIso_pOpcycles 0 0 (CochainComplex.prev_nat_zero)
    ((koszulGraded M e).shape 0 0 (by simp))
  have hL := (koszulGraded N e).isIso_pOpcycles 0 0 (CochainComplex.prev_nat_zero)
    ((koszulGraded N e).shape 0 0 (by simp))
  have hop : Mono (HomologicalComplex.opcyclesMap (koszulGradedMap g e) 0) := by
    have h := HomologicalComplex.p_opcyclesMap (koszulGradedMap g e) 0
    have h2 : HomologicalComplex.opcyclesMap (koszulGradedMap g e) 0 =
        inv ((koszulGraded M e).pOpcycles 0) ≫ (koszulGradedMap g e).f 0 ≫
          (koszulGraded N e).pOpcycles 0 := by
      rw [← h, IsIso.inv_hom_id_assoc]
    rw [h2]
    infer_instance
  have hc : Mono (HomologicalComplex.homologyMap (koszulGradedMap g e) 0 ≫
      (koszulGraded N e).homologyι 0) := by
    rw [HomologicalComplex.homologyι_naturality]
    infer_instance
  exact mono_of_mono _ ((koszulGraded N e).homologyι 0)

/-- The chains `HH(cone)` are nonzero in Hochschild degree `0`, internal degree `0`, homological
degree `0`: the term `HH^0(R_1)_0 = ℚ`, of dimension `1`.
See more: Elias–Hogancamp, On the computation of torus link homology, §4.1, pdf pp. 25–26.
-/
theorem finrank_HH_cone_X_zero : Module.finrank ℚ ((HH 1 cone 0 1 0 0).X 0) = 1 := by
  change Module.finrank ℚ ((koszulGraded (cone.X 0) 0).homology 0) = 1
  rw [show cone.X 0 = reg from if_pos rfl]
  have h2 : Module.finrank ℚ ((koszulGraded reg 0).homology 0) =
      Module.finrank ℚ (koszulPiece reg 0 0) :=
    finrank_homology_eq _ (koszulGraded_reg_d 0 _ _) (koszulGraded_reg_d 0 _ _)
  rw [h2, finrank_koszulPiece_reg, finrank_grading]
  simp

/-- The term of the cone in homological degree `1` is `R_1(2)`.
See more: Elias–Hogancamp, On the computation of torus link homology, §4.1, pdf p. 26.
-/
theorem cone_X_one : cone.X 1 = reg2 :=
  (if_neg (show (1 : ℤ) ≠ 0 by simp)).trans (if_pos rfl)

/-- Each graded piece of each term of the cone spans a finite-dimensional `ℚ`-space.
See more: Elias–Hogancamp, On the computation of torus link homology, §2.4, pdf p. 17.
-/
theorem finiteDimensional_span_cone (j e : ℤ) :
    FiniteDimensional ℚ (Submodule.span ℚ ((cone.X j).grading e : Set (cone.X j).bimod)) := by
  by_cases h0 : j = 0
  · subst h0
    rw [show cone.X 0 = reg from if_pos rfl]
    have h := finiteDimensional_span_singleR1At 0 0 e
    rwa [show (singleR1At 0).X 0 = reg from HomologicalComplex.single_obj_X_self _ _ _] at h
  by_cases h1 : j = 1
  · subst h1
    rw [cone_X_one]
    have h := finiteDimensional_span_singleR1At 0 0 (e + 2)
    rwa [show (singleR1At 0).X 0 = reg from HomologicalComplex.single_obj_X_self _ _ _] at h
  · have := subsingleton_of_isZero (HomologicalComplex.isZero_double_X mulX
      (show (ComplexShape.up ℤ).Rel 0 1 by simp) j h0 h1)
    refine Submodule.finiteDimensional_of_le (S₂ := ⊥) (le_bot_iff.2 ?_)
    exact Subsingleton.elim _ _

/-- The graded pieces of every term of the cone vanish below degree `−2`.
See more: Elias–Hogancamp, On the computation of torus link homology, §2.4, pdf p. 17.
-/
theorem grading_cone_of_lt (j e : ℤ) (he : e < -2) : (cone.X j).grading e = ⊥ := by
  by_cases h0 : j = 0
  · subst h0
    rw [show cone.X 0 = reg from if_pos rfl]
    have h := grading_singleR1At_of_neg 0 0 e (by omega)
    rwa [show (singleR1At 0).X 0 = reg from HomologicalComplex.single_obj_X_self _ _ _] at h
  by_cases h1 : j = 1
  · subst h1
    rw [cone_X_one]
    have h := grading_singleR1At_of_neg 0 0 (e + 2) (by omega)
    rwa [show (singleR1At 0).X 0 = reg from HomologicalComplex.single_obj_X_self _ _ _] at h
  · have := subsingleton_of_isZero (HomologicalComplex.isZero_double_X mulX
      (show (ComplexShape.up ℤ).Rel 0 1 by simp) j h0 h1)
    exact le_bot_iff.1 fun m _ => (AddSubgroup.mem_bot).2 (Subsingleton.elim m 0)

end ConeOneStrandHHH
