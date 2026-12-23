import Canon.Other.Proofs.Category.Unitary.BraidingUniversal
import Canon.Other.Proofs.Category.ScalarEnd
import Canon.Other.Proofs.Lemmas.Category.Unitary.Realisation
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Inner products on spaces of morphisms of a unitary category

For an object `Y` whose endomorphisms are the scalars, the form `(f, g) ↦ f† g` on the morphisms
into `Y` is Hermitian and has no isotropic vectors, so it is definite: up to a sign it is an inner
product, and the braid groups act unitarily on the morphisms out of tensor powers.

## Main results

* `Canon.MonoidalUnitaryStructure.exists_orthonormal_parametrisation`.
* `Canon.UnitaryStructure.exists_isUnitaryHomRep`.
-/

open CategoryTheory MonoidalCategory ComplexConjugate

noncomputable section

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

namespace MonoidalUnitaryStructure

variable (U : MonoidalUnitaryStructure C) {W Y : C} [HasScalarEnd_o ℂ Y]

/-- The scalar of `f† g`. -/
def homForm (f g : W ⟶ Y) : ℂ := endScalar ℂ (U.dagger f ≫ g)

/-- The form of the dagger is additive in the second variable. -/
theorem homForm_add_right (f g h : W ⟶ Y) :
    U.homForm f (g + h) = U.homForm f g + U.homForm f h := by
  simp [homForm, Preadditive.comp_add]

/-- The form of the dagger is linear in the second variable. -/
theorem homForm_smul_right (z : ℂ) (f g : W ⟶ Y) :
    U.homForm f (z • g) = z * U.homForm f g := by
  simp [homForm, Linear.comp_smul]

/-- The form of the dagger is Hermitian. -/
theorem conj_homForm (f g : W ⟶ Y) : conj (U.homForm f g) = U.homForm g f := by
  have h := congrArg U.dagger (endScalar_smul_id (k := ℂ) (U.dagger f ≫ g))
  have h1 : U.dagger (𝟙 Y) = 𝟙 Y := by
    have := U.dagger_comp (U.dagger (𝟙 Y)) (𝟙 Y)
    rw [Category.comp_id, U.dagger_dagger, Category.comp_id] at this
    exact this.symm
  rw [U.dagger_smul, h1, U.dagger_comp, U.dagger_dagger] at h
  exact (endScalar_eq_iff.2 h.symm).symm

/-- The form of the dagger is additive in the first variable. -/
theorem homForm_add_left (f g h : W ⟶ Y) :
    U.homForm (f + g) h = U.homForm f h + U.homForm g h := by
  simp [homForm, U.dagger_add, Preadditive.add_comp]

/-- The form of the dagger is conjugate linear in the first variable. -/
theorem homForm_smul_left (z : ℂ) (f g : W ⟶ Y) :
    U.homForm (z • f) g = conj z * U.homForm f g := by
  simp [homForm, U.dagger_smul, Linear.smul_comp]

/-- The form of the dagger takes real values on the diagonal. -/
theorem homForm_self_im (f : W ⟶ Y) : (U.homForm f f).im = 0 :=
  Complex.conj_eq_iff_im.1 (U.conj_homForm f f)

/-- The form of the dagger has no isotropic vectors. -/
theorem eq_zero_of_homForm_self {f : W ⟶ Y} (h : (U.homForm f f).re = 0) : f = 0 := by
  refine U.eq_zero_of_dagger_comp_self f ?_
  rw [← endScalar_smul_id (k := ℂ) (U.dagger f ≫ f),
    show endScalar ℂ (U.dagger f ≫ f) = 0 from Complex.ext h (U.homForm_self_im f), zero_smul]

/-- The form of the dagger is definite: a Hermitian form without isotropic vectors is. -/
theorem exists_sign_homForm (W Y : C) [HasScalarEnd_o ℂ Y] :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ∀ f : W ⟶ Y, f ≠ 0 → 0 < c * (U.homForm f f).re := by
  by_cases hneg : ∀ f : W ⟶ Y, f ≠ 0 → (U.homForm f f).re < 0
  · exact ⟨-1, Or.inr rfl, fun f hf => by linarith [hneg f hf]⟩
  push Not at hneg
  obtain ⟨f, hf, hf0⟩ := hneg
  have hpos : 0 < (U.homForm f f).re :=
    lt_of_le_of_ne hf0 fun h => hf (U.eq_zero_of_homForm_self h.symm)
  refine ⟨1, Or.inl rfl, fun g hg => ?_⟩
  rw [one_mul]
  by_contra! hle
  have hgneg : (U.homForm g g).re < 0 :=
    lt_of_le_of_ne hle fun h => hg (U.eq_zero_of_homForm_self h)
  set a := (U.homForm f f).re
  set b := (U.homForm f g).re
  set e := (U.homForm g g).re
  -- a real zero of `t ↦ re (f + t g)† (f + t g)`
  have hq : ∀ t : ℝ, (U.homForm (f + (t : ℂ) • g) (f + (t : ℂ) • g)).re =
      a + 2 * t * b + t * t * e := fun t => by
    have hs : (U.homForm g f).re = b := by rw [← U.conj_homForm f g, Complex.conj_re]
    simp only [U.homForm_add_left, U.homForm_add_right, U.homForm_smul_left,
      U.homForm_smul_right, Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul, hs]
    ring
  have hd : 0 ≤ b ^ 2 - a * e := by nlinarith
  let t : ℝ := (-b - Real.sqrt (b ^ 2 - a * e)) / e
  have ht : a + 2 * t * b + t * t * e = 0 := by
    have hs := Real.sq_sqrt hd
    have he : e ≠ 0 := hgneg.ne
    simp only [t]
    field_simp
    linear_combination hs
  have h0 := U.eq_zero_of_homForm_self ((hq t).trans ht)
  have hfg : f = -((t : ℂ) • g) := eq_neg_of_add_eq_zero_left h0
  have : a = t * t * e := by
    simp only [a, hfg, ← neg_smul, U.homForm_smul_left, U.homForm_smul_right, map_neg,
      Complex.conj_ofReal, neg_mul, mul_neg, neg_neg, Complex.re_ofReal_mul]
    ring
  nlinarith [mul_self_nonneg t]

/-- Morphisms into an object with scalar endomorphisms have a parametrisation by a Euclidean
space that carries the inner product to a real multiple of the form of the dagger. -/
theorem exists_orthonormal_parametrisation (W Y : C) [HasScalarEnd_o ℂ Y]
    [Module.Finite ℂ (W ⟶ Y)] :
    ∃ (c : ℝ) (L : EuclideanSpace ℂ (Fin (Module.finrank ℂ (W ⟶ Y))) ≃ₗ[ℂ] (W ⟶ Y)), c ≠ 0 ∧
      ∀ x y, U.dagger (L x) ≫ L y = ((c : ℂ) * inner ℂ x y) • 𝟙 Y := by
  obtain ⟨c, hc, hpos⟩ := U.exists_sign_homForm W Y
  have hcc : (c : ℂ) * c = 1 := by rcases hc with rfl | rfl <;> simp
  let cd : InnerProductSpace.Core ℂ (W ⟶ Y) :=
    { inner := fun f g => (c : ℂ) * U.homForm f g
      conj_inner_symm := fun f g => by
        rw [map_mul, Complex.conj_ofReal, U.conj_homForm]
      re_inner_nonneg := fun f => by
        rcases eq_or_ne f 0 with rfl | hf
        · have h0 : U.homForm (0 : W ⟶ Y) 0 = 0 := by
            simpa using U.homForm_smul_right 0 (0 : W ⟶ Y) 0
          simp [h0]
        · rw [RCLike.re_to_complex, Complex.re_ofReal_mul]
          exact (hpos f hf).le
      add_left := fun f g h => by rw [U.homForm_add_left, mul_add]
      smul_left := fun f g z => by rw [U.homForm_smul_left]; ring
      definite := fun f h => by
        by_contra hf
        have := congrArg Complex.re h
        rw [Complex.re_ofReal_mul, Complex.zero_re] at this
        linarith [hpos f hf] }
  let iN : NormedAddCommGroup (W ⟶ Y) := cd.toNormedAddCommGroup
  let iI : InnerProductSpace ℂ (W ⟶ Y) := InnerProductSpace.ofCore cd.toCore
  let e := (stdOrthonormalBasis ℂ (W ⟶ Y)).repr.symm
  refine ⟨c, e.toLinearEquiv, by rcases hc with rfl | rfl <;> norm_num, fun x y => ?_⟩
  rw [← endScalar_smul_id (k := ℂ) (U.dagger _ ≫ _)]
  congr 1
  rw [← e.inner_map_map x y]
  exact (by rw [← mul_assoc, hcc, one_mul] :
    U.homForm (e x) (e y) = (c : ℂ) * ((c : ℂ) * U.homForm (e x) (e y)))

end MonoidalUnitaryStructure

namespace UnitaryStructure

variable [BraidedCategory C]

/-- In a unitary category the braid group acts unitarily on the morphisms from each tensor power
into an object with scalar endomorphisms. -/
theorem exists_isUnitaryHomRep (U : UnitaryStructure C) (X Y : C) (n : ℕ) [HasScalarEnd_o ℂ Y]
    [Module.Finite ℂ (tensorPow X n ⟶ Y)] :
    ∃ ρ : BraidGroup n →*
        (EuclideanSpace ℂ (Fin (Module.finrank ℂ (tensorPow X n ⟶ Y))) ≃ₗᵢ[ℂ]
          EuclideanSpace ℂ (Fin (Module.finrank ℂ (tensorPow X n ⟶ Y)))),
      IsUnitaryHomRep U X Y n ρ := by
  obtain ⟨c, L, hc, hL⟩ := U.toMonoidalUnitaryStructure.exists_orthonormal_parametrisation
    (tensorPow X n) Y
  have hY : (𝟙 Y) ≠ 0 := fun h => zero_ne_one <|
    ((endScalar_eq_iff (k := ℂ) (f := 𝟙 Y) (c := 0)).2 (h.trans (zero_smul ℂ _).symm)).symm.trans
      endScalar_id
  let T : BraidGroup n → _ →ₗ[ℂ] _ := fun b =>
    L.symm.toLinearMap ∘ₗ homBraidRep ℂ X n Y b ∘ₗ L.toLinearMap
  have hT : ∀ b x, L (T b x) = homBraidRep ℂ X n Y b (L x) := fun b x => L.apply_symm_apply _
  have hinner : ∀ b x y, inner ℂ (T b x) (T b y) = inner ℂ x y := fun b x y => by
    have h : ((c : ℂ) * inner ℂ (T b x) (T b y)) • 𝟙 Y = ((c : ℂ) * inner ℂ x y) • 𝟙 Y := by
      rw [← hL, ← hL, hT, hT, homBraidRep_apply, homBraidRep_apply, U.dagger_comp,
        U.dagger_inv _ (U.dagger_tensorPowBraidRep X n b), Category.assoc]
      exact congrArg (U.dagger (L x) ≫ ·) (Iso.hom_inv_id_assoc _ _)
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hc) (smul_left_injective ℂ hY h)
  have hmul : ∀ a b x, T (a * b) x = T a (T b x) := fun a b x => L.injective <| by
    rw [hT, hT, hT, map_mul]
    rfl
  have h1 : ∀ x, T 1 x = x := fun x => L.injective <| by
    rw [hT, map_one]
    rfl
  exact ⟨{
    toFun := fun b =>
      { LinearEquiv.ofBijective (T b)
          ⟨fun x y h => by simpa [← hmul, h1] using congrArg (T b⁻¹) h,
            fun x => ⟨T b⁻¹ x, by rw [← hmul, mul_inv_cancel, h1]⟩⟩ with
        norm_map' := fun x => by
          show ‖T b x‖ = ‖x‖
          rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), hinner] }
    map_one' := LinearIsometryEquiv.ext h1
    map_mul' := fun a b => LinearIsometryEquiv.ext (hmul a b) }, c, L, hc, hL, hT⟩

end UnitaryStructure

end Canon

end
