import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt

noncomputable section

open Matrix Complex

namespace NT.Witnesses.RepresentationTheory.Smooth.OrbitalIntegral.GLTwo

/-- `SL₂(ℝ)`. -/
abbrev SL2R := Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- The regular semisimple set of `SL₂(ℝ)`: `(tr g)² ≠ 4`, i.e. distinct eigenvalues. -/
def slRegular : Set SL2R := {g | (g 0 0 + g 1 1) ^ 2 ≠ 4}

theorem det_eq (g : SL2R) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.2
  rw [Matrix.det_fin_two] at h
  exact h

/-- The elliptic torus `SO(2) = {[[a, -b], [b, a]]}` of `SL₂(ℝ)`. -/
def rotationTorus : Subgroup SL2R where
  carrier := {g | g 1 1 = g 0 0 ∧ g 0 1 = -g 1 0}
  one_mem' := by simp
  mul_mem' := by
    rintro g h ⟨hg1, hg2⟩ ⟨hh1, hh2⟩
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    constructor
    · rw [hg1, hh1, hg2, hh2]; ring
    · rw [hg1, hh1, hg2, hh2]; ring
  inv_mem' := by
    rintro g ⟨hg1, hg2⟩
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_inv, adjugate_fin_two, of_apply,
      cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    simp [hg1, hg2]

/-- The split torus `{diag(x, x⁻¹)}` of `SL₂(ℝ)`. -/
def splitTorus : Subgroup SL2R where
  carrier := {g | g 0 1 = 0 ∧ g 1 0 = 0}
  one_mem' := by simp
  mul_mem' := by
    rintro g h ⟨hg1, hg2⟩ ⟨hh1, hh2⟩
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    constructor
    · rw [hg1, hh1]; ring
    · rw [hg2, hh2]; ring
  inv_mem' := by
    rintro g ⟨hg1, hg2⟩
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_inv, adjugate_fin_two, of_apply,
      cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    simp [hg1, hg2]

/-- On `SO(2)`: `a² + b² = 1`. -/
theorem rot_sq (t : rotationTorus) :
    (t : SL2R) 0 0 ^ 2 + (t : SL2R) 1 0 ^ 2 = 1 := by
  have h := det_eq t
  rw [t.2.1, t.2.2] at h
  linear_combination h

/-- On the split torus: `x · x⁻¹ = 1`. -/
theorem split_mul (t : splitTorus) : (t : SL2R) 0 0 * (t : SL2R) 1 1 = 1 := by
  have h := det_eq t
  rw [t.2.1, zero_mul, sub_zero] at h
  exact h

theorem continuous_entry {X : Type*} [TopologicalSpace X] {f : X → SL2R} (hf : Continuous f)
    (i j : Fin 2) : Continuous fun x => f x i j :=
  (continuous_apply j).comp (SpecialLinearGroup.continuous_apply f hf i)

theorem continuous_rot (i j : Fin 2) : Continuous fun t : rotationTorus => (t : SL2R) i j :=
  continuous_entry continuous_subtype_val i j

theorem continuous_split (i j : Fin 2) : Continuous fun t : splitTorus => (t : SL2R) i j :=
  continuous_entry continuous_subtype_val i j

/-- `χ₁(r_θ) = e^{iθ} = a + bi` on `SO(2)`. -/
def rotationChar : rotationTorus →ₜ* ℂˣ where
  toFun t := ⟨(t : SL2R) 0 0 + (t : SL2R) 1 0 * I, (t : SL2R) 0 0 - (t : SL2R) 1 0 * I,
    by
      have h : ((t : SL2R) 0 0 : ℂ) ^ 2 + ((t : SL2R) 1 0 : ℂ) ^ 2 = 1 := by
        exact_mod_cast rot_sq t
      linear_combination h - ((t : SL2R) 1 0 : ℂ) ^ 2 * I_sq,
    by
      have h : ((t : SL2R) 0 0 : ℂ) ^ 2 + ((t : SL2R) 1 0 : ℂ) ^ 2 = 1 := by
        exact_mod_cast rot_sq t
      linear_combination h - ((t : SL2R) 1 0 : ℂ) ^ 2 * I_sq⟩
  map_one' := by ext; simp
  map_mul' s t := by
    have hs := s.2
    have ht := t.2
    ext
    simp only [Subgroup.coe_mul, SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Units.val_mul]
    simp only [hs.1, hs.2]
    push_cast
    linear_combination (-(((s : SL2R) 1 0 : ℂ) * ((t : SL2R) 1 0 : ℂ))) * I_sq
  continuous_toFun := by
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · exact (continuous_ofReal.comp (continuous_rot 0 0)).add
        ((continuous_ofReal.comp (continuous_rot 1 0)).mul continuous_const)
    · exact (continuous_ofReal.comp (continuous_rot 0 0)).sub
        ((continuous_ofReal.comp (continuous_rot 1 0)).mul continuous_const)

theorem rotationChar_apply (t : rotationTorus) :
    ((rotationChar t : ℂˣ) : ℂ) = (t : SL2R) 0 0 + (t : SL2R) 1 0 * I := rfl

/-- `x ↦ x` on the split torus. -/
def splitChar : splitTorus →ₜ* ℂˣ where
  toFun t := ⟨(t : SL2R) 0 0, (t : SL2R) 1 1, by exact_mod_cast split_mul t,
    by rw [mul_comm]; exact_mod_cast split_mul t⟩
  map_one' := by ext; simp
  map_mul' s t := by
    have hs := s.2
    ext
    simp only [Subgroup.coe_mul, SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Units.val_mul]
    rw [hs.1]
    push_cast; ring
  continuous_toFun :=
    Units.continuous_iff.2 ⟨continuous_ofReal.comp (continuous_split 0 0),
      continuous_ofReal.comp (continuous_split 1 1)⟩

theorem splitChar_apply (t : splitTorus) : ((splitChar t : ℂˣ) : ℂ) = (t : SL2R) 0 0 := rfl

/-- `x ↦ |x|` on the split torus. -/
def absChar : splitTorus →ₜ* ℂˣ where
  toFun t := ⟨(|(t : SL2R) 0 0| : ℝ), (|(t : SL2R) 1 1| : ℝ),
    by rw [← ofReal_mul, ← abs_mul, split_mul t, abs_one, ofReal_one],
    by rw [← ofReal_mul, ← abs_mul, mul_comm, split_mul t, abs_one, ofReal_one]⟩
  map_one' := by ext; simp
  map_mul' s t := by
    have hs := s.2
    ext
    simp only [Subgroup.coe_mul, SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Units.val_mul]
    rw [hs.1, zero_mul, add_zero, abs_mul, ofReal_mul]
  continuous_toFun :=
    Units.continuous_iff.2 ⟨continuous_ofReal.comp (continuous_split 0 0).abs,
      continuous_ofReal.comp (continuous_split 1 1).abs⟩

theorem absChar_apply (t : splitTorus) :
    ((absChar t : ℂˣ) : ℂ) = (|(t : SL2R) 0 0| : ℝ) := rfl

theorem zpow_apply {A : Type*} [Monoid A] [TopologicalSpace A] (f : A →ₜ* ℂˣ) (m : ℤ)
    (a : A) : (f ^ m) a = f a ^ m :=
  map_zpow ({ toFun := fun f : A →ₜ* ℂˣ => f a, map_one' := rfl, map_mul' := fun _ _ => rfl } :
    (A →ₜ* ℂˣ) →* ℂˣ) f m

theorem inv_apply {A : Type*} [Monoid A] [TopologicalSpace A] (f : A →ₜ* ℂˣ) (a : A) :
    f⁻¹ a = (f a)⁻¹ := rfl

/-- The rotation `r_θ = [[cos θ, -sin θ], [sin θ, cos θ]] ∈ SO(2)`. -/
def rotation (θ : ℝ) : rotationTorus :=
  ⟨⟨!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ], by
    rw [det_fin_two_of]; linear_combination Real.cos_sq_add_sin_sq θ⟩, by
    constructor <;> rfl⟩

theorem rotationChar_rotation (θ : ℝ) :
    ((rotationChar (rotation θ) : ℂˣ) : ℂ) = exp (θ * I) := by
  rw [rotationChar_apply, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  rfl

/-- `χ_m = χ_{m'}` only for `m = m'`: evaluate at `r_θ`, `θ = π / (m - m')`. -/
theorem rotationChar_zpow_injective {m m' : ℤ} (h : rotationChar ^ m = rotationChar ^ m') :
    m = m' := by
  by_contra hne
  have hd : ((m - m' : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hne
  have h1 := congrArg (fun f => ((f (rotation (Real.pi / ((m - m' : ℤ) : ℝ))) : ℂˣ) : ℂ)) h
  simp only [zpow_apply, Units.val_zpow_eq_zpow_val, rotationChar_rotation] at h1
  rw [← exp_int_mul, ← exp_int_mul] at h1
  have h2 : exp (((m - m' : ℤ) : ℂ) * (↑(Real.pi / ((m - m' : ℤ) : ℝ)) * I)) = 1 := by
    rw [Int.cast_sub, sub_mul, exp_sub, h1, div_self (exp_ne_zero _)]
  have h3 : ((m - m' : ℤ) : ℂ) * (↑(Real.pi / ((m - m' : ℤ) : ℝ)) * I) = Real.pi * I := by
    have hd' : ((m - m' : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hd
    push_cast
    push_cast at hd'
    field_simp
  rw [h3, exp_pi_mul_I] at h2
  norm_num at h2

/-- `σ = ±1` for `D_k^±`. -/
def sgnOf (b : Bool) : ℤ := if b then 1 else -1

/-- The discrete-series character `Θ_k^±` of `SL₂(ℝ)`, `k = n + 2`, at `p = (n, ±)`. It is
written through the trace `τ` and the sign of the lower-left entry `c`. For hyperbolic `g`,
`|λ| = (|τ| + √(τ² - 4))/2`, `sgn λ = sgn τ` and `|λ - λ⁻¹| = √(τ² - 4)`. For elliptic `g`,
conjugate in `SL₂(ℝ)` to `r_θ`, `e^{iθ} = τ/2 + i sgn(c) √(1 - τ²/4)`. -/
def dsCharacter (p : ℕ × Bool) (g : SL2R) : ℂ :=
  if 4 < (g 0 0 + g 1 1) ^ 2 then
    ((SignType.sign (g 0 0 + g 1 1) : ℝ) ^ (p.1 + 2) *
      (((|g 0 0 + g 1 1| + √((g 0 0 + g 1 1) ^ 2 - 4)) / 2)⁻¹ ^ (p.1 + 1) /
        √((g 0 0 + g 1 1) ^ 2 - 4)) : ℝ)
  else if (g 0 0 + g 1 1) ^ 2 < 4 then
    -(sgnOf p.2 : ℂ) *
      ((((g 0 0 + g 1 1) / 2 : ℝ) : ℂ) +
        (((SignType.sign (g 1 0) : ℝ) * √(1 - (g 0 0 + g 1 1) ^ 2 / 4) : ℝ) : ℂ) * I) ^
          (sgnOf p.2 * (p.1 + 1 : ℕ)) /
      (2 * (((SignType.sign (g 1 0) : ℝ) * √(1 - (g 0 0 + g 1 1) ^ 2 / 4) : ℝ) : ℂ) * I)
  else 0

/-- `Δ_{T_G}(r_θ) = e^{iθ} - e^{-iθ} = 2i sin θ`. -/
def ellipticDenom (t : rotationTorus) : ℂ := 2 * ((t : SL2R) 1 0 : ℂ) * I

/-- `Δ_T(diag(x, x⁻¹)) = |x - x⁻¹|`. -/
def splitDenom (t : splitTorus) : ℂ := (|(t : SL2R) 0 0 - (t : SL2R) 1 1| : ℝ)

theorem dsCharacter_rot (p : ℕ × Bool) (t : rotationTorus) (ht : (t : SL2R) ∈ slRegular) :
    ellipticDenom t * dsCharacter p t =
      -(sgnOf p.2 : ℂ) * (((t : SL2R) 0 0 : ℂ) + ((t : SL2R) 1 0 : ℂ) * I) ^
        (sgnOf p.2 * (p.1 + 1 : ℕ)) := by
  have h11 : (t : SL2R) 1 1 = (t : SL2R) 0 0 := t.2.1
  have hsq := rot_sq t
  have hreg : ((t : SL2R) 0 0 + (t : SL2R) 1 1) ^ 2 ≠ 4 := ht
  rw [h11] at hreg
  have hb : (t : SL2R) 1 0 ≠ 0 := by
    intro hb
    apply hreg
    have h0 : (t : SL2R) 1 0 ^ 2 = 0 := by rw [hb]; ring
    linear_combination 4 * hsq - 4 * h0
  have hlt : ((t : SL2R) 0 0 + (t : SL2R) 0 0) ^ 2 < 4 := by
    have := pow_pos (abs_pos.2 hb) 2
    rw [sq_abs] at this
    nlinarith
  have h1 : 1 - ((t : SL2R) 0 0 + (t : SL2R) 0 0) ^ 2 / 4 = (t : SL2R) 1 0 ^ 2 := by
    linear_combination (-1 : ℝ) * hsq
  have h2 : ((t : SL2R) 0 0 + (t : SL2R) 0 0) / 2 = (t : SL2R) 0 0 := by ring
  have hI : (2 * ((t : SL2R) 1 0 : ℂ) * I) ≠ 0 := by
    have : ((t : SL2R) 1 0 : ℂ) ≠ 0 := by exact_mod_cast hb
    exact mul_ne_zero (mul_ne_zero two_ne_zero this) I_ne_zero
  rw [dsCharacter, h11, if_neg (not_lt.2 hlt.le), if_pos hlt, h1, h2, Real.sqrt_sq_eq_abs,
    sign_mul_abs, ellipticDenom]
  have hb' : ((t : SL2R) 1 0 : ℂ) ≠ 0 := by exact_mod_cast hb
  field_simp

/-- On the hyperbolic set of the split torus, `Δ_T Θ = sgn(λ)^k |λ|^{-(k-1)}`. -/
theorem real_identity (n : ℕ) {x y : ℝ} (hxy : x * y = 1) (hne : x ≠ y) :
    (SignType.sign (x + y) : ℝ) ^ (n + 2) * ((|x + y| + |x - y|) / 2)⁻¹ ^ (n + 1) =
      if 1 < |x| then x ^ (n + 2) * (|x|⁻¹) ^ (2 * n + 3) else x ^ (n + 2) * |x|⁻¹ := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hxy
  have hy : y = x⁻¹ := eq_inv_of_mul_eq_one_right hxy
  subst hy
  rcases lt_or_gt_of_ne hx0 with hx | hx
  · have hxi : x⁻¹ < 0 := inv_lt_zero.2 hx
    have hneg : -x * (-x)⁻¹ = 1 := mul_inv_cancel₀ (neg_ne_zero.2 hx0)
    rw [abs_of_neg hx, abs_of_neg (by linarith), sign_neg (by linarith), SignType.coe_neg_one]
    by_cases h1 : 1 < -x
    · have hlt : x < x⁻¹ := by nlinarith
      rw [if_pos h1, abs_of_neg (by linarith)]
      have : (-(x + x⁻¹) + -(x - x⁻¹)) / 2 = -x := by ring
      rw [this, show x ^ (n + 2) * (-x)⁻¹ ^ (2 * n + 3) =
        (-1) ^ (n + 2) * (-x * (-x)⁻¹) ^ (n + 2) * (-x)⁻¹ ^ (n + 1) by ring, hneg]
      ring
    · have hgt : x⁻¹ < x := by
        have hne' : -x ≠ 1 := fun h => hne (by rw [show x = -1 by linarith]; norm_num)
        have : -x < 1 := lt_of_le_of_ne (not_lt.1 h1) hne'
        nlinarith
      rw [if_neg h1, abs_of_pos (by linarith)]
      have : (-(x + x⁻¹) + (x - x⁻¹)) / 2 = -x⁻¹ := by ring
      rw [this, show x ^ (n + 2) * (-x)⁻¹ = -x ^ (n + 1) * (-x * (-x)⁻¹) by ring, hneg,
        mul_one, inv_neg, inv_inv, neg_pow x, ← mul_assoc, ← pow_add,
        Odd.neg_one_pow ⟨n + 1, by ring⟩]
      ring
  · have hxi : 0 < x⁻¹ := inv_pos.2 hx
    rw [abs_of_pos hx, abs_of_pos (by linarith), sign_pos (by linarith), SignType.coe_one]
    by_cases h1 : 1 < x
    · have hlt : x⁻¹ < x := by nlinarith
      rw [if_pos h1, abs_of_pos (by linarith)]
      have : (x + x⁻¹ + (x - x⁻¹)) / 2 = x := by ring
      rw [this, show x ^ (n + 2) * x⁻¹ ^ (2 * n + 3) =
        (x * x⁻¹) ^ (n + 2) * x⁻¹ ^ (n + 1) by ring, hxy]
    · have hgt : x < x⁻¹ := by
        have hne' : x ≠ 1 := fun h => hne (by rw [h]; norm_num)
        have : x < 1 := lt_of_le_of_ne (not_lt.1 h1) hne'
        nlinarith
      rw [if_neg h1, abs_of_neg (by linarith)]
      have : (x + x⁻¹ + -(x - x⁻¹)) / 2 = x⁻¹ := by ring
      rw [this, show x ^ (n + 2) * x⁻¹ = x ^ (n + 1) * (x * x⁻¹) by ring, hxy, inv_inv]
      ring

theorem dsCharacter_split (p : ℕ × Bool) (t : splitTorus) (ht : (t : SL2R) ∈ slRegular) :
    splitDenom t * dsCharacter p t =
      (((if 1 < |(t : SL2R) 0 0| then (t : SL2R) 0 0 ^ (p.1 + 2) * (|(t : SL2R) 0 0|⁻¹) ^
        (2 * p.1 + 3) else (t : SL2R) 0 0 ^ (p.1 + 2) * |(t : SL2R) 0 0|⁻¹) : ℝ) : ℂ) := by
  have hxy := split_mul t
  have hreg : ((t : SL2R) 0 0 + (t : SL2R) 1 1) ^ 2 ≠ 4 := ht
  have hd : ((t : SL2R) 0 0 + (t : SL2R) 1 1) ^ 2 - 4 = ((t : SL2R) 0 0 - (t : SL2R) 1 1) ^ 2 := by
    linear_combination 4 * hxy
  have hne : (t : SL2R) 0 0 ≠ (t : SL2R) 1 1 := by
    intro h; apply hreg; rw [← h] at hd ⊢; linarith
  have hpos : 0 < |(t : SL2R) 0 0 - (t : SL2R) 1 1| := abs_pos.2 (sub_ne_zero.2 hne)
  have hgt : 4 < ((t : SL2R) 0 0 + (t : SL2R) 1 1) ^ 2 := by
    have := pow_pos hpos 2
    rw [sq_abs] at this
    linarith
  rw [dsCharacter, if_pos hgt, hd, Real.sqrt_sq_eq_abs, ← real_identity p.1 hxy hne, splitDenom,
    ← ofReal_mul]
  congr 1
  field_simp

/-- The elliptic coefficients: `Δ_{T_G} Θ_k^± = ∓ χ_{±(k-1)}`. -/
def ellipticCoeff (p : ℕ × Bool) : (rotationTorus →ₜ* ℂˣ) →₀ ℤ :=
  Finsupp.single (rotationChar ^ (sgnOf p.2 * (p.1 + 1 : ℕ))) (-sgnOf p.2)

/-- `ψ_j`, `j ≥ 1`, on a chamber of `T_reg`, `big` meaning `|x| > 1`:
`x ↦ sgn(x)^{j+1} |x|^{-j} = x^{j+1} |x|^{-(2j+1)}` there, `x ↦ sgn(x)^{j+1} |x|^j = x^{j+1} |x|⁻¹`
on `|x| < 1`. -/
def chamberChar (big : Bool) (j : ℕ) : splitTorus →ₜ* ℂˣ :=
  if big then splitChar ^ (j + 1) * absChar⁻¹ ^ (2 * j + 1) else splitChar ^ (j + 1) * absChar⁻¹

open Classical in
/-- The descent of one elliptic exponential `χ_m = χ₁^m` on a chamber: `-sgn(m) ψ_{|m|}`. -/
def descendExp (big : Bool) (χ : rotationTorus →ₜ* ℂˣ) : (splitTorus →ₜ* ℂˣ) →₀ ℤ :=
  if h : ∃ m : ℤ, χ = rotationChar ^ m then
    Finsupp.single (chamberChar big h.choose.natAbs) (-h.choose.sign)
  else 0

/-- The descent of `ℤ`-combinations of elliptic exponentials on a chamber, by linearity. -/
def descendAt (big : Bool) (c : (rotationTorus →ₜ* ℂˣ) →₀ ℤ) : (splitTorus →ₜ* ℂˣ) →₀ ℤ :=
  c.sum fun χ n => n • descendExp big χ

/-- The chamber of `t = diag(x, x⁻¹)`: `|x| > 1`. -/
def chamber (t : splitTorus) : Bool := decide (1 < |(t : SL2R) 0 0|)

theorem descendExp_zpow (big : Bool) (m : ℤ) :
    descendExp big (rotationChar ^ m) = Finsupp.single (chamberChar big m.natAbs) (-m.sign) := by
  have h : ∃ m' : ℤ, rotationChar ^ m = rotationChar ^ m' := ⟨m, rfl⟩
  rw [descendExp, dif_pos h, ← rotationChar_zpow_injective h.choose_spec]

theorem descendAt_ellipticCoeff (big : Bool) (p : ℕ × Bool) :
    descendAt big (ellipticCoeff p) = Finsupp.single (chamberChar big (p.1 + 1)) 1 := by
  rw [descendAt, ellipticCoeff, Finsupp.sum_single_index (by rw [zero_smul]), descendExp_zpow,
    Finsupp.smul_single, smul_eq_mul]
  have hσ : sgnOf p.2 * sgnOf p.2 = 1 := by cases p.2 <;> rfl
  have ha : (sgnOf p.2 * ((p.1 + 1 : ℕ) : ℤ)).natAbs = p.1 + 1 := by
    have h1 : (sgnOf p.2).natAbs = 1 := by cases p.2 <;> rfl
    rw [Int.natAbs_mul, Int.natAbs_natCast, h1, one_mul]
  have hsg : (sgnOf p.2 * ((p.1 + 1 : ℕ) : ℤ)).sign = sgnOf p.2 := by
    rw [Int.sign_mul, Int.sign_natCast_of_ne_zero (Nat.succ_ne_zero _), mul_one]
    cases p.2 <;> rfl
  rw [ha, hsg, neg_mul_neg, hσ]

theorem abs_ne_one (t : splitTorus) (ht : (t : SL2R) ∈ slRegular) : |(t : SL2R) 0 0| ≠ 1 := by
  intro h
  have hreg : ((t : SL2R) 0 0 + (t : SL2R) 1 1) ^ 2 ≠ 4 := ht
  have hxy := split_mul t
  have h1 : (t : SL2R) 0 0 ^ 2 = 1 := by rw [← sq_abs, h, one_pow]
  apply hreg
  linear_combination (1 - (t : SL2R) 1 1 ^ 2) * h1 +
    ((t : SL2R) 0 0 * (t : SL2R) 1 1 + 3) * hxy

theorem isLocallyConstant_chamber :
    IsLocallyConstant fun t : {t : splitTorus // (t : SL2R) ∈ slRegular} => chamber t := by
  have hc : Continuous fun t : {t : splitTorus // (t : SL2R) ∈ slRegular} =>
      |(t.1 : SL2R) 0 0| := ((continuous_split 0 0).comp continuous_subtype_val).abs
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro b
  cases b
  · have : (fun t : {t : splitTorus // (t : SL2R) ∈ slRegular} => chamber t) ⁻¹' {false} =
        {t | |(t.1 : SL2R) 0 0| < 1} := by
      ext t
      simp only [chamber, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false_iff_not,
        not_lt, Set.mem_ofPred_eq]
      exact ⟨fun h => lt_of_le_of_ne h (abs_ne_one t.1 t.2), le_of_lt⟩
    rw [this]
    exact isOpen_lt hc continuous_const
  · have : (fun t : {t : splitTorus // (t : SL2R) ∈ slRegular} => chamber t) ⁻¹' {true} =
        {t | 1 < |(t.1 : SL2R) 0 0|} := by
      ext t
      simp [chamber]
    rw [this]
    exact isOpen_lt continuous_const hc

theorem chamberChar_apply (p : ℕ × Bool) (t : splitTorus) :
    ((chamberChar (chamber t) (p.1 + 1) t : ℂˣ) : ℂ) =
      (((if 1 < |(t : SL2R) 0 0| then (t : SL2R) 0 0 ^ (p.1 + 2) * (|(t : SL2R) 0 0|⁻¹) ^
        (2 * p.1 + 3) else (t : SL2R) 0 0 ^ (p.1 + 2) * |(t : SL2R) 0 0|⁻¹) : ℝ) : ℂ) := by
  by_cases h : 1 < |(t : SL2R) 0 0|
  · simp only [chamber, h, decide_true, chamberChar, if_true, ContinuousMonoidHom.mul_apply,
      ContinuousMonoidHom.pow_apply, inv_apply, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val, splitChar_apply, absChar_apply]
    push_cast
    ring
  · simp only [chamber, h, decide_false, chamberChar, Bool.false_eq_true, if_false,
      ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply, inv_apply, Units.val_mul,
      Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, splitChar_apply, absChar_apply]
    push_cast
    ring

end NT.Witnesses.RepresentationTheory.Smooth.OrbitalIntegral.GLTwo
