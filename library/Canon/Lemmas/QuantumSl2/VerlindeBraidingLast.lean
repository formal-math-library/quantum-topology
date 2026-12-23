/-
The braiding of the last simple object of the Verlinde category of quantum `sl₂` with itself.
-/
import Canon.Lemmas.QuantumSl2.TiltingComparison
import Canon.Lemmas.QuantumSl2.TiltingInvertible
import Canon.Lemmas.QuantumSl2.VerlindePositivity
import Canon.Lemmas.ReshetikhinTuraev.CutTrace

/-!
# The braiding of the last simple object with itself

Let `q ^ 2 = s ^ 4` be a primitive root of unity of order `ℓ = K + 2`. The last simple object
`X = V_K` of the Verlinde category at `q = s ^ 2` is invertible, `X ⊗ X ≅ 𝟙`, so that the
braiding of `X` with itself is a scalar. The trace of this braiding is the trace of the twist of
`X`, which gives the scalar: the twist `s ^ (K (K + 2))` of `X` times its dimension `[K + 1]`,
a sign. At `q = e^{πi/ℓ}`, with the square root `s = e^{πi/(2ℓ)}`, the scalar is `i ^ K`. Its
square `(-1) ^ K` is the factor between the two contractions `(X ⊗ X) ⊗ X ⟶ X` along a morphism
`X ⊗ X ⟶ 𝟙`, which measures the associativity constraint of the group `{𝟙, X}` of order two.

* `TensorCat.whiskerRight_comp_leftUnitor_of_braiding_eq_smul`: in a braided linear monoidal
  category, the two contractions along `f : X ⊗ X ⟶ 𝟙` differ by the square of the scalar of
  the braiding of `X` with itself.
* `QuantumSl2.VerlindeCat.braiding_weyl_last`: the braiding of `V_K` with itself.
* `QuantumSl2.VerlindeCat.braiding_weyl_last_of_eq_exp`: at `s = e^{πi/(2ℓ)}` it is `i ^ K`.
* `QuantumSl2.VerlindeCat.braiding_weyl_last_comp_self_eq_id_iff_of_eq_exp`: there its square is
  the identity exactly when `K` is even.
* `QuantumSl2.VerlindeCat.whiskerRight_weyl_last_of_eq_exp`: there the two contractions differ
  by the sign `(-1) ^ K`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u w

/-- In a braided linear monoidal category, let the braiding of an object `X` with itself be the
scalar `c`. Then the two contractions `(X ⊗ X) ⊗ X ⟶ X` along a morphism `f : X ⊗ X ⟶ 𝟙`, of the
first two factors and, after the associator, of the last two, differ by the factor `c ^ 2`. -/
theorem whiskerRight_comp_leftUnitor_of_braiding_eq_smul {k : Type w} [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [BraidedCategory C] {X : C} {c : k}
    (hc : (β_ X X).hom = c • 𝟙 (X ⊗ X)) (f : X ⊗ X ⟶ 𝟙_ C) :
    f ▷ X ≫ (λ_ X).hom = c ^ 2 • ((α_ X X X).hom ≫ X ◁ f ≫ (ρ_ X).hom) := by
  have hnat : f ▷ X ≫ (β_ (𝟙_ C) X).hom = (β_ (X ⊗ X) X).hom ≫ X ◁ f :=
    BraidedCategory.braiding_naturality_left f X
  have hhex : (β_ (X ⊗ X) X).hom = c ^ 2 • (α_ X X X).hom := by
    have h := BraidedCategory.hexagon_reverse X X X
    rw [hc, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
      MonoidalCategory.whiskerLeft_id, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      Linear.comp_smul, Category.id_comp, Category.comp_id, smul_smul, ← sq] at h
    have h2 : (β_ (X ⊗ X) X).hom =
        (α_ X X X).hom ≫ ((α_ X X X).inv ≫ (β_ (X ⊗ X) X).hom ≫ (α_ X X X).inv) ≫
          (α_ X X X).hom := by
      simp
    rw [h2, h, Linear.smul_comp, Linear.comp_smul, Iso.inv_hom_id, Category.comp_id]
  rw [braiding_tensorUnit_left, hhex, Linear.smul_comp] at hnat
  have h3 := congrArg (· ≫ (ρ_ X).hom) hnat
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Linear.smul_comp] at h3
  exact h3

end TensorCat

namespace QuantumSl2.VerlindeCat

open CategoryTheory MonoidalCategory TensorCat

universe u

variable {k : Type u} [Field k] {s : kˣ}

/-- When `q ^ 2 = s ^ 4` is a primitive root of unity of order `K + 2`, the braiding of the last
simple object `V_K` with itself is the scalar `s ^ (K (K + 2)) [K + 1]`: the twist of `V_K`
times its dimension. -/
theorem braiding_weyl_last {K : ℕ} (hs : IsPrimitiveRoot ((s : k) ^ 4) (K + 2))
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ K → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    (β_ (weyl s K h) (weyl s K h)).hom =
      ((s : k) ^ (K * (K + 2)) * QuantumGroup.qInt (s ^ 2) ((K : ℤ) + 1)) •
        𝟙 (weyl s K h ⊗ weyl s K h) := by
  have hℓ : 2 ≤ K + 2 := by omega
  obtain ⟨inst⟩ := nonempty_rightRigidCategory hℓ hs
  have he : Nonempty (weyl s K h ⊗ weyl s K h ≅ 𝟙_ (VerlindeCat s)) := by
    rw [weyl_eq_weylSeq hℓ hs (by omega : K < K + 2)]
    exact nonempty_weylSeq_tensor_self_iso_unit hℓ hs rfl
  obtain ⟨e⟩ := he
  obtain ⟨c, hc⟩ := end_tensorUnit s (e.inv ≫ (β_ (weyl s K h) (weyl s K h)).hom ≫ e.hom)
  have hβ : (β_ (weyl s K h) (weyl s K h)).hom = c • 𝟙 (weyl s K h ⊗ weyl s K h) := by
    have h1 : (β_ (weyl s K h) (weyl s K h)).hom =
        e.hom ≫ (e.inv ≫ (β_ (weyl s K h) (weyl s K h)).hom ≫ e.hom) ≫ e.inv := by
      simp
    rw [h1, hc, Linear.smul_comp, Linear.comp_smul, Category.id_comp, e.hom_inv_id]
  have hT := ReshetikhinTuraev.ribbonTrace_braiding_self (twist s) (isTwist_twist s)
    (weyl s K h)
  have hunit : ribbonDim (twist s) (weyl s K h ⊗ weyl s K h) = 𝟙 (𝟙_ (VerlindeCat s)) := by
    rw [ribbonDim_eq_of_iso (twist s) e]
    exact ribbonDim_unit (twist s) (isTwist_twist s).app_unit
  have hL : ribbonTrace (twist s) (β_ (weyl s K h) (weyl s K h)).hom =
      c • 𝟙 (𝟙_ (VerlindeCat s)) := by
    rw [hβ, ribbonTrace_smul]
    exact congrArg (c • ·) hunit
  have hR : ribbonTrace (twist s) ((twist s).hom.app (weyl s K h)) =
      ((s : k) ^ (K * (K + 2)) * QuantumGroup.qInt (s ^ 2) ((K : ℤ) + 1)) •
        𝟙 (𝟙_ (VerlindeCat s)) := by
    rw [twist_hom_app_weyl hℓ hs (by omega : K < K + 2) h, ribbonTrace_smul, mul_smul]
    exact congrArg (((s : k) ^ (K * (K + 2))) • ·)
      (ribbonDim_twist_weyl hℓ hs (by omega : K < K + 2) h)
  rw [hL, hR] at hT
  have hc' : c = (s : k) ^ (K * (K + 2)) * QuantumGroup.qInt (s ^ 2) ((K : ℤ) + 1) := by
    by_contra hne
    have h0 : (c - (s : k) ^ (K * (K + 2)) * QuantumGroup.qInt (s ^ 2) ((K : ℤ) + 1)) •
        𝟙 (𝟙_ (VerlindeCat s)) = 0 := by
      rw [sub_smul, hT, sub_self]
    exact id_tensorUnit_ne_zero s ((smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne))
  rw [hβ, hc']

/-- **The braiding of the last simple object at `q = e^{πi/ℓ}`.** For `s = e^{πi/(2ℓ)}` with
`ℓ = K + 2`, the braiding of the last simple object `V_K` with itself is the scalar `i ^ K`. -/
theorem braiding_weyl_last_of_eq_exp {K : ℕ} {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (4 * ((K : ℂ) + 2))))
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ K → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    (β_ (weyl s K h) (weyl s K h)).hom = Complex.I ^ K • 𝟙 (weyl s K h ⊗ weyl s K h) := by
  have hℓ : 2 ≤ K + 2 := by omega
  have hK0 : (K : ℂ) + 2 ≠ 0 := by
    have h0 : ((K + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact_mod_cast h0
  have hKR : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hs' : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (4 * ((K + 2 : ℕ) : ℂ))) := by
    rw [hs]
    push_cast
    rfl
  rw [braiding_weyl_last (isPrimitiveRoot_pow_four_of_eq_exp_four_mul hℓ hs') h]
  congr 1
  have h1 : (s : ℂ) ^ (K * (K + 2)) = Complex.I ^ K := by
    have h2 : (s : ℂ) ^ (K + 2) = Complex.I := by
      rw [hs, ← Complex.exp_nat_mul]
      have e : ((K + 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (4 * ((K : ℂ) + 2))) =
          (Real.pi / 2 : ℝ) * Complex.I := by
        push_cast
        field_simp
        ring
      rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      simp
    rw [pow_mul', h2]
  have hv : ((s ^ 2 : ℂˣ) : ℂ) = Complex.exp ((Real.pi / ((K : ℝ) + 2) : ℝ) * Complex.I) := by
    rw [Units.val_pow_eq_pow_val, hs, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    ring
  have hsin0 : 0 < Real.sin (Real.pi / ((K : ℝ) + 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hKR)
      (div_lt_self Real.pi_pos (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]))
  have h3 : QuantumGroup.qInt (s ^ 2) ((K : ℤ) + 1) = 1 := by
    rw [QuantumGroup.qInt_eq_sin_div_sin (s ^ 2) (Real.pi / ((K : ℝ) + 2)) hv hsin0.ne']
    have e : (((K : ℤ) + 1 : ℤ) : ℝ) * (Real.pi / ((K : ℝ) + 2)) =
        Real.pi - Real.pi / ((K : ℝ) + 2) := by
      push_cast
      field_simp
      ring
    rw [e, Real.sin_pi_sub, div_self hsin0.ne', Complex.ofReal_one]
  rw [h1, h3, mul_one]

/-- For `s = e^{πi/(2ℓ)}` with `ℓ = K + 2`, the braiding of the last simple object `V_K` with
itself squares to the identity exactly when `K` is even. -/
theorem braiding_weyl_last_comp_self_eq_id_iff_of_eq_exp {K : ℕ} {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (4 * ((K : ℂ) + 2))))
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ K → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    (β_ (weyl s K h) (weyl s K h)).hom ≫ (β_ (weyl s K h) (weyl s K h)).hom =
      𝟙 (weyl s K h ⊗ weyl s K h) ↔ Even K := by
  have hℓ : 2 ≤ K + 2 := by omega
  have hs' : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (4 * ((K + 2 : ℕ) : ℂ))) := by
    rw [hs]
    push_cast
    rfl
  have hω := isPrimitiveRoot_pow_four_of_eq_exp_four_mul hℓ hs'
  have he : Nonempty (weyl s K h ⊗ weyl s K h ≅ 𝟙_ (VerlindeCat s)) := by
    rw [weyl_eq_weylSeq hℓ hω (by omega : K < K + 2)]
    exact nonempty_weylSeq_tensor_self_iso_unit hℓ hω rfl
  obtain ⟨e⟩ := he
  have hne : 𝟙 (weyl s K h ⊗ weyl s K h) ≠ 0 := by
    intro h0
    apply id_tensorUnit_ne_zero s
    rw [← e.inv_hom_id, ← Category.id_comp e.hom, h0, Limits.zero_comp, Limits.comp_zero]
  have hI : Complex.I ^ K * Complex.I ^ K = (-1) ^ K := by
    rw [← mul_pow, Complex.I_mul_I]
  rw [braiding_weyl_last_of_eq_exp hs h, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    smul_smul, hI]
  constructor
  · intro heq
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rw [hodd.neg_one_pow] at heq
    have h2 : ((-1 : ℂ) - 1) • 𝟙 (weyl s K h ⊗ weyl s K h) = 0 := by
      rw [sub_smul, one_smul, heq, sub_self]
    exact hne ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  · intro hev
    rw [hev.neg_one_pow, one_smul]

/-- For `s = e^{πi/(2ℓ)}` with `ℓ = K + 2`, the two contractions `(V_K ⊗ V_K) ⊗ V_K ⟶ V_K` along
any morphism `f : V_K ⊗ V_K ⟶ 𝟙`, of the first two factors and, after the associator, of the
last two, differ by the sign `(-1) ^ K`. -/
theorem whiskerRight_weyl_last_of_eq_exp {K : ℕ} {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (4 * ((K : ℂ) + 2))))
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ K → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0)
    (f : weyl s K h ⊗ weyl s K h ⟶ 𝟙_ (VerlindeCat s)) :
    f ▷ weyl s K h ≫ (λ_ (weyl s K h)).hom =
      (-1 : ℂ) ^ K • ((α_ (weyl s K h) (weyl s K h) (weyl s K h)).hom ≫
        weyl s K h ◁ f ≫ (ρ_ (weyl s K h)).hom) := by
  rw [whiskerRight_comp_leftUnitor_of_braiding_eq_smul (braiding_weyl_last_of_eq_exp hs h) f,
    ← pow_mul, mul_comm, pow_mul, Complex.I_sq]

end QuantumSl2.VerlindeCat
