/-
Parabolic translations at a null vector and the lattice of two of them.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Horoball
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Parabolic translations

An isometry is a translation along `b` at the null vector `n` when its linear map is the
corresponding unipotent.  Two independent translations move every point of a level set of a
horoball near a given point, with an explicit bound, and large combinations move a point far:
these give the finitely many checks for the stabiliser of a cusp.

## Main results

* `LowDimensionalTopology.IsTranslation.zpow`, `LowDimensionalTopology.IsTranslation.cosh_dist`.
* `LowDimensionalTopology.exists_translate_dist_le`: the translates reach near the given point.
* `LowDimensionalTopology.gram_mul_sq_le`: large combinations are long.
-/

open Real Set Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord
open scoped RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology

variable {d : ℕ}

/-- The unipotent map at the null vector `n` along `b`. -/
def translate (n b z : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))) : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))
    :=
  z + lorentzProd z n • b - (lorentzProd z b + lorentzProd z n * lorentzProd b b / 2) • n

/-- The linear map of `g` is the unipotent at `n` along `b`. -/
def IsTranslation (n b : (ℝ × EuclideanSpace ℝ (Fin (d + 1))))
    (g : HalfSpaceModel d ≃ᵢ HalfSpaceModel d) : Prop := ∀ z, linearRep g z = translate n b z

theorem translate_translate {n b c : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))}
    (hn : lorentzProd n n = 0) (hb : lorentzProd b n = 0)
    (hc : lorentzProd c n = 0) (z : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))) :
    translate n b (translate n c z) = translate n (b + c) z := by
  simp only [translate, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hn, hb, hc, lorentzProd_comm n b, lorentzProd_comm c b]
  module

theorem translate_zero (n z : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))) : translate n 0 z = z := by
  simp [translate]

theorem isTranslation_one (n : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))) : IsTranslation n 0
    (1 : HalfSpaceModel d ≃ᵢ HalfSpaceModel d) := fun z => by
  rw [map_one, one_apply_eq_self, translate_zero]

theorem IsTranslation.mul {n b c : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))} (hn : lorentzProd n n = 0)
    (hb : lorentzProd b n = 0)
    (hc : lorentzProd c n = 0) {g h : HalfSpaceModel d ≃ᵢ HalfSpaceModel d}
    (hg : IsTranslation n b g)
    (hh : IsTranslation n c h) : IsTranslation n (b + c) (g * h) := fun z => by
  rw [map_mul, mul_apply_eq_comp, hh, hg, translate_translate hn hb hc]

theorem IsTranslation.inv {n b : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))} (hn : lorentzProd n n = 0)
    (hb : lorentzProd b n = 0)
    {g : HalfSpaceModel d ≃ᵢ HalfSpaceModel d} (hg : IsTranslation n b g) : IsTranslation n (-b) g⁻¹
    := fun z => by
  have h : linearRep g (translate n (-b) z) = z := by
    rw [hg, translate_translate hn hb (by simp [hb]), add_neg_cancel, translate_zero]
  conv_lhs => rw [← h, linearRep_inv_apply]

theorem IsTranslation.zpow {n b : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))} (hn : lorentzProd n n = 0)
    (hb : lorentzProd b n = 0)
    {g : HalfSpaceModel d ≃ᵢ HalfSpaceModel d} (hg : IsTranslation n b g) (k : ℤ) : IsTranslation n
    ((k : ℝ) • b) (g ^ k) := by
  induction k with
  | zero => simpa using isTranslation_one n
  | succ k ih =>
    rw [zpow_add_one, Int.cast_add, Int.cast_one, add_smul, one_smul]
    exact ih.mul hn (by simp [hb]) hb hg
  | pred k ih =>
    rw [zpow_sub_one, Int.cast_sub, Int.cast_one, sub_smul, one_smul, sub_eq_add_neg]
    exact ih.mul hn (by simp [hb]) (by simp [hb]) (hg.inv hn hb)

theorem IsTranslation.linearRep_null {n b : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))}
    (hn : lorentzProd n n = 0)
    (hb : lorentzProd b n = 0) {g : HalfSpaceModel d ≃ᵢ HalfSpaceModel d} (hg : IsTranslation n b g)
    : linearRep g n = n := by
  simp [hg n, translate, hn, lorentzProd_comm n b, hb]

theorem IsTranslation.level_eq {n b : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))}
    (hn : lorentzProd n n = 0) (hb : lorentzProd b n = 0)
    {g : HalfSpaceModel d ≃ᵢ HalfSpaceModel d} (hg : IsTranslation n b g) (x : HalfSpaceModel d) :
    level (g x) n = level x n := by
  conv_lhs => rw [← hg.linearRep_null hn hb, level_apply_linearRep]

/-- The displacement of a translation grows with the level. -/
theorem IsTranslation.cosh_dist {n b : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))}
    {g : HalfSpaceModel d ≃ᵢ HalfSpaceModel d} (hg : IsTranslation n b g) (x : HalfSpaceModel d) :
    cosh (dist (g x) x) = 1 - level x n ^ 2 * lorentzProd b b / 2 := by
  rw [← lorentzProd_hyperboloid, ← linearRep_hyperboloid, hg]
  have hx : lorentzProd (hyperboloid x) (hyperboloid x) = 1 := by
    rw [lorentzProd_hyperboloid, dist_self, cosh_zero]
  simp only [translate, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hx, lorentzProd_comm b, lorentzProd_comm n, level]
  ring

/-- Vectors orthogonal to a null vector are not timelike. -/
theorem lorentzProd_self_nonpos {n b : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))} (hn : IsFutureNull n)
    (hb : lorentzProd b n = 0) :
    lorentzProd b b ≤ 0 := by
  rw [lorentzProd_apply] at hb ⊢
  rw [real_inner_self_eq_norm_sq]
  have h : |b.1| * n.1 ≤ ‖b.2‖ * n.1 := by
    rw [← abs_of_pos hn.2, ← abs_mul, sub_eq_zero.1 hb, abs_of_pos hn.2]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hn.norm_eq]
  nlinarith [le_of_mul_le_mul_right h hn.2, abs_nonneg b.1, sq_abs b.1]

/-- The determinant of the products of two vectors. -/
def gram (b c : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))) : ℝ := lorentzProd b b * lorentzProd c c -
    lorentzProd b c ^ 2

theorem gram_comm (b c : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))) : gram b c = gram c b := by
  rw [gram, gram, lorentzProd_comm b c, mul_comm]

/-- Large combinations of two independent vectors are long. -/
theorem gram_mul_sq_le (b c : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))) (k l : ℝ) :
    gram b c * k ^ 2 ≤ -lorentzProd (k • b + l • c) (k • b + l • c) * -lorentzProd c c := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    lorentzProd_comm c b, gram]
  nlinarith [sq_nonneg (k * lorentzProd b c + l * lorentzProd c c)]

theorem lorentzProd_self_eq_zero_of_orthogonal {n b c z : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hn : IsFutureNull n) (hb : lorentzProd b n = 0) (hc : lorentzProd c n = 0)
    (hΔ : 0 < gram b c) (hzn : lorentzProd z n = 0) (hzb : lorentzProd z b = 0)
    (hzc : lorentzProd z c = 0) : lorentzProd z z = 0 := by
  set f := lorentzProd.flip n with hf
  have hf0 : f ≠ 0 := fun h => by
    have : lorentzProd ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) n = 0 := LinearMap.congr_fun h _
    simp [lorentzProd_apply, hn.2.ne'] at this
  have hdim : Module.finrank ℝ (LinearMap.ker f) = 3 := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero hf0
    simpa using this
  let v : Fin 4 → LinearMap.ker f := ![⟨n, hn.1⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨z, hzn⟩]
  have hdep : ¬ LinearIndependent ℝ v := fun h => by
    have := h.fintype_card_le_finrank
    rw [hdim] at this
    simp at this
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hdep
  have hsum : g 0 • n + g 1 • b + g 2 • c + g 3 • z = 0 := by
    simpa [v, Fin.sum_univ_four] using congrArg Subtype.val hg
  have eb := congrArg (fun w => lorentzProd w b) hsum
  have ec := congrArg (fun w => lorentzProd w c) hsum
  have ez := congrArg (fun w => lorentzProd w z) hsum
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, map_zero,
    LinearMap.zero_apply, lorentzProd_comm n b, lorentzProd_comm n c, lorentzProd_comm n z,
    lorentzProd_comm c b, lorentzProd_comm b z, lorentzProd_comm c z, hb, hc, hzn, hzb, hzc,
    mul_zero, add_zero, zero_add] at eb ec ez
  rcases mul_eq_zero.1 ez with h3 | h3
  · exfalso
    have h1 : g 1 = 0 := by
      have : g 1 * gram b c = 0 := by
        rw [gram]
        linear_combination lorentzProd c c * eb - lorentzProd b c * ec
      exact (mul_eq_zero.1 this).resolve_right hΔ.ne'
    have h2 : g 2 = 0 := by
      have : g 2 * gram b c = 0 := by
        rw [gram]
        linear_combination lorentzProd b b * ec - lorentzProd b c * eb
      exact (mul_eq_zero.1 this).resolve_right hΔ.ne'
    simp only [h1, h2, h3, zero_smul, add_zero] at hsum
    have h0 : g 0 = 0 := (smul_eq_zero.1 hsum).resolve_right fun h => hn.2.ne' (by simp [h])
    fin_cases i <;> simp_all
  · exact h3

/-- Two independent translations move a point of a horosphere near a given point. -/
theorem exists_translate_dist_le {n b c : ℝ × EuclideanSpace ℝ (Fin 3)} (hn : IsFutureNull n)
    (hb : lorentzProd b n = 0) (hc : lorentzProd c n = 0) (hΔ : 0 < gram b c)
    (o x : HalfSpaceModel 2) : ∃ k l : ℤ, ∀ g : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2,
      IsTranslation n ((k : ℝ) • b + (l : ℝ) • c) g →
        cosh (dist (g x) o) ≤ (level x n / level o n + level o n / level x n +
          level x n * level o n * (-lorentzProd b b + -lorentzProd c c) / 2) / 2 := by
  set X := hyperboloid x
  set O := hyperboloid o
  set a := level x n with ha
  set e := level o n with he
  have hapos : 0 < a := hn.level_pos x
  have hepos : 0 < e := hn.level_pos o
  set w := a⁻¹ • X - e⁻¹ • O with hw
  have haX : lorentzProd X n = a := rfl
  have heO : lorentzProd O n = e := rfl
  have hX : lorentzProd X X = 1 := by rw [lorentzProd_hyperboloid, dist_self, cosh_zero]
  have hO : lorentzProd O O = 1 := by rw [lorentzProd_hyperboloid, dist_self, cosh_zero]
  have hwn : lorentzProd w n = 0 := by
    simp only [hw, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      haX, heO]
    field_simp
    ring
  obtain ⟨β, γ, hβb, hβc⟩ : ∃ β γ : ℝ, β * lorentzProd b b + γ * lorentzProd b c = lorentzProd w b ∧
      β * lorentzProd b c + γ * lorentzProd c c = lorentzProd w c := by
    refine ⟨(lorentzProd w b * lorentzProd c c - lorentzProd w c * lorentzProd b c) / gram b c,
      (lorentzProd w c * lorentzProd b b - lorentzProd w b * lorentzProd b c) / gram b c, ?_, ?_⟩
    all_goals
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ.ne', gram]
      ring
  set z := w - β • b - γ • c with hz
  have hzz : lorentzProd z z = 0 := by
    refine lorentzProd_self_eq_zero_of_orthogonal hn hb hc hΔ ?_ ?_ ?_ <;>
      simp only [hz, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hwn, hb, hc, mul_zero, sub_zero, lorentzProd_comm c b]
    · linarith
    · linarith
  have hzw : lorentzProd w w = β ^ 2 * lorentzProd b b + 2 * (β * γ) * lorentzProd b c +
      γ ^ 2 * lorentzProd c c := by
    have : lorentzProd z z = lorentzProd w w -
        2 * (β * lorentzProd w b + γ * lorentzProd w c) + (β ^ 2 * lorentzProd b b +
          2 * (β * γ) * lorentzProd b c + γ ^ 2 * lorentzProd c c) := by
      simp only [hz, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        lorentzProd_comm b w, lorentzProd_comm c w, lorentzProd_comm c b]
      ring
    rw [hzz, ← hβb, ← hβc] at this
    linarith
  refine ⟨-round β, -round γ, fun g hg => ?_⟩
  set p : ℝ := β - round β
  set q : ℝ := γ - round γ
  rw [Int.cast_neg, Int.cast_neg] at hg
  set D := (-(round β : ℝ)) • b + (-(round γ : ℝ)) • c
  have hDn : lorentzProd D n = 0 := by simp [D, hb, hc]
  have hval : cosh (dist (g x) o) = (a / e + e / a - a * e * (p ^ 2 * lorentzProd b b +
      2 * (p * q) * lorentzProd b c + q ^ 2 * lorentzProd c c)) / 2 := by
    rw [← lorentzProd_hyperboloid, ← linearRep_hyperboloid, hg]
    have hXD : lorentzProd X D = a * lorentzProd w D + a / e * lorentzProd O D := by
      simp only [hw, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      field_simp
      ring
    have hXO : lorentzProd X O = (a / e + e / a - a * e * lorentzProd w w) / 2 := by
      simp only [hw, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hX, hO, lorentzProd_comm O X]
      field_simp
      ring
    have hwD : lorentzProd w D = -(round β : ℝ) * (β * lorentzProd b b + γ * lorentzProd b c) +
        -(round γ : ℝ) * (β * lorentzProd b c + γ * lorentzProd c c) := by
      simp only [D, map_add, map_smul, smul_eq_mul, hβb, hβc]
    have hDD : lorentzProd D D = (round β : ℝ) ^ 2 * lorentzProd b b +
        2 * ((round β : ℝ) * round γ) * lorentzProd b c + (round γ : ℝ) ^ 2 * lorentzProd c c := by
      simp only [D, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        lorentzProd_comm c b]
      ring
    simp only [translate, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [haX, lorentzProd_comm D O, lorentzProd_comm n O, heO, hXD, hXO, hzw, hwD, hDD]
    simp only [p, q]
    field_simp
    ring
  rw [hval]
  have hp : p ^ 2 ≤ 1 / 4 := by
    have := abs_sub_round β
    nlinarith [abs_le.1 this]
  have hq : q ^ 2 ≤ 1 / 4 := by
    have := abs_sub_round γ
    nlinarith [abs_le.1 this]
  have hbb := lorentzProd_self_nonpos hn hb
  have hcc := lorentzProd_self_nonpos hn hc
  have hsum : -(p ^ 2 * lorentzProd b b + 2 * (p * q) * lorentzProd b c +
      q ^ 2 * lorentzProd c c) ≤ (-lorentzProd b b + -lorentzProd c c) / 2 := by
    have h2 : -(2 * (p * q) * lorentzProd b c) ≤
        p ^ 2 * -lorentzProd b b + q ^ 2 * -lorentzProd c c := by
      have hid : -lorentzProd b b * (p ^ 2 * -lorentzProd b b + 2 * (p * q) * lorentzProd b c +
          q ^ 2 * -lorentzProd c c) =
          (p * -lorentzProd b b + q * lorentzProd b c) ^ 2 + q ^ 2 * gram b c := by
        rw [gram]
        ring
      have hA : 0 < -lorentzProd b b := by
        refine (neg_nonneg.2 hbb).lt_of_ne fun h => ?_
        rw [gram, neg_eq_zero.1 h.symm] at hΔ
        linarith [sq_nonneg (lorentzProd b c)]
      have hpos := (mul_nonneg_iff_of_pos_left hA).1 (hid ▸ add_nonneg (sq_nonneg _)
        (mul_nonneg (sq_nonneg q) hΔ.le))
      linarith
    linarith [mul_le_mul_of_nonneg_right hp (neg_nonneg.2 hbb),
      mul_le_mul_of_nonneg_right hq (neg_nonneg.2 hcc)]
  linarith [mul_le_mul_of_nonneg_left hsum (mul_pos hapos hepos).le]

end LowDimensionalTopology
