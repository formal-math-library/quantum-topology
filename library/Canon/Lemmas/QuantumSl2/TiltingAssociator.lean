/-
The associativity constraint of the quotient of the tilting modules of quantum `sl₂` by the
negligible morphisms at a cube root of unity.
-/
import Canon.Lemmas.QuantumSl2.TiltingEnd
import Canon.Lemmas.QuantumSl2.TiltingModular

/-!
# The associativity constraint at a cube root of unity

Let `q = s ^ 2` with `q ^ 2` a primitive cube root of unity, and let `V` be the fundamental
object of the quotient of the tilting modules of quantum `sl₂` by the negligible morphisms.
Then `V ⊗ V ≅ 𝟙`, so that `𝟙` and `V` form a group of order two.  Its associativity constraint
is measured by the two contractions `(V ⊗ V) ⊗ V ⟶ V` along a morphism `f : V ⊗ V ⟶ 𝟙`, of the
first two factors and, after the associator, of the last two: they differ by the sign
`-(q + q⁻¹)`, which does not depend on `f`.  For `q = e^{πi/3}` the sign is `-1`, the
non-trivial 3-cocycle of the group of order two.

* `QuantumSl2.VerlindeCat.isIso_cap_of_three`: the cap of `V` is an isomorphism.
* `QuantumSl2.VerlindeCat.cap_whiskerRight_of_three`,
  `QuantumSl2.VerlindeCat.whiskerRight_of_three`: the two contractions along the cap, and along
  any morphism, differ by `-(q + q⁻¹)`.
* `QuantumSl2.VerlindeCat.whiskerRight_of_eq_exp`: for `s = e^{πi/6}` they differ by `-1`.
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory

universe u

variable {k : Type u} [Field k]

namespace VerlindeCat

/-- When `q ^ 2 = s ^ 4` is a primitive cube root of unity, `q + q⁻¹` is a sign. -/
theorem sq_add_inv_sq_of_three (s : kˣ) (h : (s : k) ^ 8 + (s : k) ^ 4 + 1 = 0) :
    ((s : k) ^ 2 + ((s : k) ^ 2)⁻¹) ^ 2 = 1 := by
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  field_simp
  linear_combination h

/-- When `q ^ 2 = s ^ 4` is a primitive cube root of unity, the cap `V ⊗ V ⟶ 𝟙` of the
fundamental object is an isomorphism, with inverse `-(q + q⁻¹)` times the cup. -/
theorem isIso_cap_of_three (s : kˣ) (h : (s : k) ^ 8 + (s : k) ^ 4 + 1 = 0) : IsIso (cap s) := by
  set d : k := -((s : k) ^ 2 + ((s : k) ^ 2)⁻¹) with hd
  have hd2 : d * d = 1 := by
    rw [hd]
    linear_combination sq_add_inv_sq_of_three s h
  have h1 : cup s ≫ cap s = d • 𝟙 (𝟙_ (VerlindeCat s)) := by
    rw [cup_comp_cap, hd]
    congr 1
    rw [inv_pow]
    ring
  exact ⟨d • cup s, by
    rw [Linear.comp_smul, cap_comp_cup_of_three s h, smul_smul, hd2, one_smul], by
    rw [Linear.smul_comp, h1, smul_smul, hd2, one_smul]⟩

/-- When `q ^ 2 = s ^ 4` is a primitive cube root of unity, the two contractions
`(V ⊗ V) ⊗ V ⟶ V` along the cap of the fundamental object, of the first two factors and of the
last two, differ by the sign `-(q + q⁻¹)`. -/
theorem cap_whiskerRight_of_three (s : kˣ) (h : (s : k) ^ 8 + (s : k) ^ 4 + 1 = 0) :
    cap s ▷ fundamental s ≫ (λ_ (fundamental s)).hom =
      (-((s : k) ^ 2 + ((s : k) ^ 2)⁻¹)) •
        ((α_ (fundamental s) (fundamental s) (fundamental s)).hom ≫
          fundamental s ◁ cap s ≫ (ρ_ (fundamental s)).hom) := by
  set d : k := -((s : k) ^ 2 + ((s : k) ^ 2)⁻¹) with hd
  have hd2 : d * d = 1 := by
    rw [hd]
    linear_combination sq_add_inv_sq_of_three s h
  have h2 : cap s ≫ cup s = d • 𝟙 (fundamental s ⊗ fundamental s) :=
    cap_comp_cup_of_three s h
  let _ := exactPairing s
  have hz : fundamental s ◁ cup s ≫
      (α_ (fundamental s) (fundamental s) (fundamental s)).inv ≫ cap s ▷ fundamental s =
      (ρ_ (fundamental s)).hom ≫ (λ_ (fundamental s)).inv :=
    ExactPairing.coevaluation_evaluation (fundamental s) (fundamental s)
  have hA : fundamental s ◁ cup s ≫
      (α_ (fundamental s) (fundamental s) (fundamental s)).inv ≫
      cap s ▷ fundamental s ≫ (λ_ (fundamental s)).hom = (ρ_ (fundamental s)).hom := by
    have h3 := congrArg (· ≫ (λ_ (fundamental s)).hom) hz
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h3
  have h4 : fundamental s ◁ cap s ≫ fundamental s ◁ cup s =
      d • 𝟙 (fundamental s ⊗ (fundamental s ⊗ fundamental s)) := by
    rw [← MonoidalCategory.whiskerLeft_comp, h2, MonoidalLinear.whiskerLeft_smul,
      MonoidalCategory.whiskerLeft_id]
  calc cap s ▷ fundamental s ≫ (λ_ (fundamental s)).hom
      = (α_ (fundamental s) (fundamental s) (fundamental s)).hom ≫
          (d • (d • 𝟙 (fundamental s ⊗ (fundamental s ⊗ fundamental s)))) ≫
          (α_ (fundamental s) (fundamental s) (fundamental s)).inv ≫
          cap s ▷ fundamental s ≫ (λ_ (fundamental s)).hom := by
        rw [smul_smul, hd2, one_smul, Category.id_comp, Iso.hom_inv_id_assoc]
    _ = d • ((α_ (fundamental s) (fundamental s) (fundamental s)).hom ≫
          fundamental s ◁ cap s ≫ (ρ_ (fundamental s)).hom) := by
        rw [← h4, Linear.smul_comp, Linear.comp_smul, Category.assoc, hA]

/-- When `q ^ 2 = s ^ 4` is a primitive cube root of unity, the two contractions
`(V ⊗ V) ⊗ V ⟶ V` along any morphism `f : V ⊗ V ⟶ 𝟙`, of the first two factors and of the last
two, differ by the sign `-(q + q⁻¹)`: every such morphism is a multiple of the cap. -/
theorem whiskerRight_of_three (s : kˣ) (h : (s : k) ^ 8 + (s : k) ^ 4 + 1 = 0)
    (f : fundamental s ⊗ fundamental s ⟶ 𝟙_ (VerlindeCat s)) :
    f ▷ fundamental s ≫ (λ_ (fundamental s)).hom =
      (-((s : k) ^ 2 + ((s : k) ^ 2)⁻¹)) •
        ((α_ (fundamental s) (fundamental s) (fundamental s)).hom ≫
          fundamental s ◁ f ≫ (ρ_ (fundamental s)).hom) := by
  have := isIso_cap_of_three s h
  obtain ⟨c, hc⟩ := end_tensorUnit s (inv (cap s) ≫ f)
  have hf : f = c • cap s := by
    rw [← Category.comp_id (cap s), ← Linear.comp_smul, ← hc, IsIso.hom_inv_id_assoc]
  rw [hf, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, cap_whiskerRight_of_three s h,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_comm]

/-- For `s = e^{πi/6}`, so that `q = e^{πi/3}`, the equation of a primitive cube root of unity
holds for `q ^ 2` and `q + q⁻¹ = 1`. -/
theorem add_inv_of_eq_exp (s : ℂˣ) (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 12)) :
    (s : ℂ) ^ 8 + (s : ℂ) ^ 4 + 1 = 0 ∧ (s : ℂ) ^ 2 + ((s : ℂ) ^ 2)⁻¹ = 1 := by
  have h3 : (s : ℂ) ^ 3 = Complex.I := by
    rw [hs, ← Complex.exp_nat_mul]
    have e : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 12) = (Real.pi / 2 : ℝ) * Complex.I := by
      push_cast
      ring
    rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  have h6 : (s : ℂ) ^ 6 = -1 := by
    have e : (s : ℂ) ^ 6 = ((s : ℂ) ^ 3) ^ 2 := by ring
    rw [e, h3, Complex.I_sq]
  have h4 : (s : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)) := by
    rw [hs, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hω := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  rw [← h4] at hω
  have h1 : (s : ℂ) ^ 4 - 1 ≠ 0 := sub_ne_zero.mpr (hω.ne_one (by norm_num))
  have h12 : ((s : ℂ) ^ 4) ^ 3 = 1 := hω.pow_eq_one
  have h : (s : ℂ) ^ 8 + (s : ℂ) ^ 4 + 1 = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left h1
    linear_combination h12
  have hinv : ((s : ℂ) ^ 2)⁻¹ = -(s : ℂ) ^ 4 :=
    inv_eq_of_mul_eq_one_right (by linear_combination -h6)
  refine ⟨h, ?_⟩
  rw [hinv]
  linear_combination -h + (s : ℂ) ^ 2 * h6

/-- For `s = e^{πi/6}`, so that `q = e^{πi/3}`, the two contractions `(V ⊗ V) ⊗ V ⟶ V` along any
morphism `f : V ⊗ V ⟶ 𝟙` differ by the sign `-1`: the associativity constraint of the group
`{𝟙, V}` of order two is the non-trivial 3-cocycle. -/
theorem whiskerRight_of_eq_exp (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 12))
    (f : fundamental s ⊗ fundamental s ⟶ 𝟙_ (VerlindeCat s)) :
    f ▷ fundamental s ≫ (λ_ (fundamental s)).hom =
      -((α_ (fundamental s) (fundamental s) (fundamental s)).hom ≫
        fundamental s ◁ f ≫ (ρ_ (fundamental s)).hom) := by
  obtain ⟨h, hd⟩ := add_inv_of_eq_exp s hs
  rw [whiskerRight_of_three s h f, hd, neg_smul, one_smul]

end VerlindeCat

end QuantumSl2
