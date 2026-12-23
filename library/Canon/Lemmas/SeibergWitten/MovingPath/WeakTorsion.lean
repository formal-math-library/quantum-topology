/-
The part of the curvature across a moving field is bounded as a distribution.
-/
import Canon.Lemmas.SeibergWitten.LargeField.WeakTorsion
import Canon.Lemmas.SeibergWitten.MovingPath.PartLaplacian
import Canon.Lemmas.SeibergWitten.MovingPath.WeakBounds

/-!
# The part of the curvature across a moving field

Let `φ = α + β` be the spinor of a solution with the perturbation `r l v`, where the unit field `v`
and the length `l` change in time. The component of its curvature along a field orthogonal to `v` is
`r` times a product of `α` and `β`, so it may be as large as `√r`. But the Laplacian of `β` shows
that it is a bounded function plus derivatives of functions that are as small as `l - |φ|²`. The
estimates are local, so they are stated for families of solutions and for the points at which the
fields and the solutions are good.

## Main definitions

* `SeibergWitten.MovingPath.IsBoundedFamily`: families of solutions of the expected size.
* `SeibergWitten.MovingPath.IsFirstOrder`: spinors of first order whose products with the solutions
  are weakly bounded.

## Main results

* `SeibergWitten.MovingPath.IsBoundedFamily.isFirstOrder_covariantPath`: the derivatives of the
  solutions are such spinors.
* `SeibergWitten.MovingPath.exists_spinorVector_eq_sum`: the part of the curvature across the field.
-/

open Filter Manifold FurtherProofs.MonopoleKnot Set Topology SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

/-- The sizes that follow from the estimates at a point. -/
private theorem sizes_le {D κ ρ l φ β G : ℝ} (hκ : 0 ≤ κ) (hρ : 1 ≤ ρ) (hl : |l| ≤ D)
    (h1 : 0 ≤ l - φ ^ 2 + κ / ρ)
    (h2 : ρ * β ^ 2 ≤ κ * (l - φ ^ 2 + κ / ρ)) (h3 : G ^ 2 ≤ κ * ρ * (l - φ ^ 2 + κ / ρ)) :
    let m := l - φ ^ 2 + (κ + 1) / ρ
    let K := D + κ + 1
    1 / ρ ≤ m ∧ m ≤ K ∧ φ ≤ K ∧ |l - φ ^ 2| ≤ K * m ∧ β ≤ K * m ∧ β * G ≤ K * m := by
  intro m K
  have hD := (abs_nonneg _).trans hl
  have h4 : 0 < 1 / ρ := one_div_pos.2 (zero_lt_one.trans_le hρ)
  have h5 : 1 / ρ ≤ 1 := (div_le_one (by linarith)).2 hρ
  have h6 : κ / ρ = κ * (1 / ρ) := div_eq_mul_one_div κ ρ
  have hm : m = l - φ ^ 2 + κ / ρ + 1 / ρ := by
    simp only [m]
    ring
  set X := l - φ ^ 2 + κ / ρ with hX
  have h7 : κ / ρ ≤ κ := div_le_self hκ hρ
  have h8 := le_abs_self l
  have h9 : 0 < m := by linarith
  have h10 : 1 ≤ K := by simp only [K]; linarith
  have h11 : (κ + 1) * m ≤ K * m := mul_le_mul_of_nonneg_right (by simp only [K]; linarith) h9.le
  have h12 : κ * (1 / ρ) ≤ κ * m := mul_le_mul_of_nonneg_left (by linarith) hκ
  have h13 : 0 ≤ κ * m := mul_nonneg hκ h9.le
  have h15 : 0 ≤ κ / ρ := div_nonneg hκ (by linarith)
  refine ⟨by linarith, by simp only [K]; linarith [sq_nonneg φ], ?_, ?_, ?_, ?_⟩
  · refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    have h14 : K ≤ K ^ 2 := le_self_pow₀ h10 two_ne_zero
    simp only [K] at h14 ⊢
    linarith
  · rw [abs_le]
    constructor <;> linarith
  · refine (abs_le_of_sq_le_sq' (b := (κ + 1) * m) ?_ (by linarith) |>.2).trans h11
    have h14 : β ^ 2 ≤ κ * X * (1 / ρ) := by
      rw [mul_one_div, le_div_iff₀ (by linarith)]
      linarith
    calc β ^ 2 ≤ κ * X * (1 / ρ) := h14
      _ ≤ κ * m * m := by gcongr <;> linarith
      _ ≤ ((κ + 1) * m) ^ 2 := by
        nlinarith [mul_nonneg hκ (sq_nonneg m), mul_nonneg (mul_nonneg hκ hκ) (sq_nonneg m)]
  · refine (abs_le_of_sq_le_sq' (b := κ * X) ?_ (by positivity) |>.2).trans ?_
    · have h14 : β ^ 2 ≤ κ * X / ρ := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      calc (β * G) ^ 2 = β ^ 2 * G ^ 2 := mul_pow _ _ _
        _ ≤ κ * X / ρ * (κ * ρ * X) := mul_le_mul h14 h3 (sq_nonneg G) (by positivity)
        _ = (κ * X) ^ 2 := by field_simp
    · have h14 : κ * X ≤ κ * m := mul_le_mul_of_nonneg_left (by linarith) hκ
      linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

section Green

variable {l : ℝ → Y → ℝ} {v η : ℝ → Y → Fin 3 → ℝ} {r : ℝ} {z : ℝ → MonopoleFloer.Field Y} {t : ℝ}
  {y : Y}

variable (he u) in
/-- The terms of lower order in the Laplacian of `q φ n`. -/
def mulRemainder (q : ℝ → Y → ℍ[ℝ]) (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  q t y * laplacianRemainder he u 0 (fun t => (z t).1) (fun t => (z t).2) t y *
      imQ (direction he u y) +
    ∑ j, (unitPath he j (unitPath he j q) t y * (z t).2 y + (2 : ℝ) • (unitPath he j q t y *
      covariantPath he u (fun t => (z t).1) j (fun t => (z t).2) t y)) * imQ (direction he u y)

include hdir hn

/-- The Laplacian of `q φ n`. -/
theorem covariantLaplacian_mul_mul_eq {q : ℝ → Y → ℍ[ℝ]} (hq : IsSmoothFunctionFamily q)
    (h : IsPathAt he u l v r z t y) :
    covariantLaplacian he u (fun t => (z t).1)
      (fun t y => q t y * (z t).2 y * imQ (direction he u y)) t y =
        (r / 2) • (‖(z t).2 y‖ ^ 2 • (q t y * (z t).2 y * imQ (direction he u y)) -
          l t y • (q t y * (imQ (v t y) * (z t).2 y))) + mulRemainder he u q z t y := by
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := h.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := h.smooth.2
  rw [covariantLaplacian_mul_mul hdir hn ha hq hφ, covariantLaplacian_eq hdir hn h, mulRemainder]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc,
    imQ_mul_self_of_dotProduct_self (hn y), mul_neg, mul_one]
  module

/-- The identity of Green for `β` and `η φ n`, where `η` is orthogonal to `v`. -/
theorem inner_covariantLaplacian_betaField_sub (hv : IsSmoothFunctionFamily v)
    (hη : IsSmoothFunctionFamily η) (hv1 : v t y ⬝ᵥ v t y = 1) (hηv : η t y ⬝ᵥ v t y = 0)
    (h : IsPathAt he u l v r z t y) :
    let T := fun t y => imQ (η t y) * (z t).2 y * imQ (direction he u y)
    ⟪covariantLaplacian he u (fun t => (z t).1) (betaField he u v z) t y, T t y⟫ -
      ⟪betaField he u v z t y, covariantLaplacian he u (fun t => (z t).1) T t y⟫ =
      r * l t y * ⟪betaField he u v z t y, T t y⟫ +
        1 / 2 * ⟪laplacianRemainder he u 0 (fun t => (z t).1) (fun t => (z t).2) t y +
          mulRemainder he u (fun t y => imQ (v t y)) z t y, T t y⟫ -
        ⟪betaField he u v z t y, mulRemainder he u (fun t y => imQ (η t y)) z t y⟫ := by
  intro T
  have h2 : covariantLaplacian he u (fun t => (z t).1) (betaField he u v z) t y =
      (r / 2 * (‖(z t).2 y‖ ^ 2 + l t y)) • betaField he u v z t y +
        (1 / 2 : ℝ) • (laplacianRemainder he u 0 (fun t => (z t).1) (fun t => (z t).2) t y +
          mulRemainder he u (fun t y => imQ (v t y)) z t y) := by
    rw [covariantLaplacian_betaField_eq hdir hn hv hv1 h, mulRemainder, add_assoc (_ : ℍ[ℝ])]
  have h4 : ⟪betaField he u v z t y, imQ (η t y) * (imQ (v t y) * (z t).2 y)⟫ =
      ⟪betaField he u v z t y, T t y⟫ :=
    (inner_betaPart_of_dotProduct_eq_zero hv1 (hn y) hηv ((z t).2 y)).2
  rw [h2, covariantLaplacian_mul_mul_eq hdir hn (isSmoothFunctionFamily_imQ hη) h, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right, h4]
  ring

end Green

variable {ι : Type*} {G : ι → Set (ℝ × Y)} {D κ : ℝ} {r : ι → ℝ} {l : ι → ℝ → Y → ℝ}
  {v : ι → ℝ → Y → Fin 3 → ℝ} {z : ι → ℝ → MonopoleFloer.Field Y}

variable (he u D κ r l v z G) in
/-- On the sets `G i` the paths `z i` are solutions of the expected size for the fields `l i • v i`,
with common bounds. -/
structure IsBoundedFamily : Prop where
  one_le (i : ι) : 1 ≤ r i
  smooth_length (i : ι) : IsSmoothFunctionFamily (l i)
  smooth_direction (i : ι) : IsSmoothFunctionFamily (v i)
  smooth (i : ι) : MonopoleFloer.IsSmoothFamily (z i)
  isFieldAt (i : ι) (p : ℝ × Y) (hp : p ∈ G i) : IsFieldAt e D (l i) (v i) p.1 p.2
  isBoundedAt (i : ι) (p : ℝ × Y) (hp : p ∈ G i) :
    IsBoundedAt he u (l i) (v i) κ (r i) (z i) p.1 p.2

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
variable (κ r l z) in
/-- The difference of `|φ|²` from its bound `l + (κ + 1) / r`. -/
def fieldDefect (i : ι) (t : ℝ) (y : Y) : ℝ := defect (l i) (z i) t y + (κ + 1) / r i

/-- The sizes of the spinor, of its part `β` and of its products with the derivatives. -/
theorem IsBoundedFamily.exists_bounds (h : IsBoundedFamily he u G D κ r l v z) :
    ∃ K, 1 ≤ K ∧ ∀ i, ∀ p ∈ G i,
      let m := fieldDefect κ r l z i p.1 p.2
      let β := betaField he u (v i) (z i) p.1 p.2
      1 / r i ≤ m ∧ m ≤ K ∧ ‖(z i p.1).2 p.2‖ ≤ K ∧ |defect (l i) (z i) p.1 p.2| ≤ K * m ∧
        ‖β‖ ≤ K * m ∧
          ‖β‖ * gradientNorm he u (fun t => (z i t).1) (fun t => (z i t).2) p.1 p.2 ≤ K * m := by
  refine ⟨|D| + |κ| + 1, by linarith [abs_nonneg D, abs_nonneg κ], fun i p hp => ?_⟩
  have h0 := h.isBoundedAt i p hp
  have hκ : 0 ≤ κ := (sq_nonneg _).trans h0.gradientNorm_sq_betaField_le
  have h1 : |l i p.1 p.2| ≤ D :=
    (norm_le_derivSize 3 _ _ _).trans (h.isFieldAt i p hp).derivSize_length_le
  rw [abs_of_nonneg hκ, abs_of_nonneg ((abs_nonneg _).trans h1)]
  exact sizes_le hκ (h.one_le i) h1 h0.defect_nonneg h0.norm_sq_betaField_le h0.gradientNorm_sq_le

namespace IsBoundedFamily

theorem nonneg (h : IsBoundedFamily he u G D κ r l v z) (i : ι) (p : ℝ × Y) (hp : p ∈ G i) :
    0 ≤ fieldDefect κ r l z i p.1 p.2 := by
  obtain ⟨K, -, hK⟩ := h.exists_bounds
  exact (one_div_nonneg.2 (zero_le_one.trans (h.one_le i))).trans (hK i p hp).1

theorem isBoundedOn_length (h : IsBoundedFamily he u G D κ r l v z) : IsBoundedOn e G 3 l :=
  ⟨h.smooth_length, |D|, abs_nonneg D, fun i p hp =>
    (h.isFieldAt i p hp).derivSize_length_le.trans (le_abs_self D)⟩

theorem isBoundedOn_direction (h : IsBoundedFamily he u G D κ r l v z) :
    IsBoundedOn e G 3 fun i t y => imQ (v i t y) :=
  IsBoundedOn.clm he imQCLM (f := v) ⟨h.smooth_direction, |D|, abs_nonneg D, fun i p hp =>
    (h.isFieldAt i p hp).derivSize_direction_le.trans (le_abs_self D)⟩

include hdir hn in
/-- The products with imaginary multiples of `φ n`. -/
theorem isWeaklyBoundedOn_inner_of_re_eq_zero [CompactSpace Y]
    (h : IsBoundedFamily he u G D κ r l v z) {q : ι → ℝ → Y → ℍ[ℝ]} (hq : IsBoundedOn e G 1 q)
    (hq0 : ∀ i t y, (q i t y).re = 0) (j : Option (Fin 3)) :
    IsWeaklyBoundedOn e G (fieldDefect κ r l z) fun i t y =>
      ⟪covariantPath he u (fun t => (z i t).1) j (fun t => (z i t).2) t y,
        q i t y * (z i t).2 y * imQ (direction he u y)⟫ := by
  obtain ⟨K, hK1, hK⟩ := h.exists_bounds
  have hs : IsBoundedOn e G 1 fun i t y => l i t y * ⟪q i t y, imQ (v i t y)⟫ :=
    (h.isBoundedOn_length.mono (by simp)).bilin he (ContinuousLinearMap.mul ℝ ℝ)
      (hq.bilin he (innerSL ℝ) (h.isBoundedOn_direction.mono (by simp)))
  obtain ⟨S, hS0, hS⟩ := hs.exists_norm_pathDeriv_le
  obtain ⟨M, hM0, hM⟩ := hq.exists_norm_le
  obtain ⟨L, hL0, hL⟩ := (hq.unitPath he j).exists_norm_le
  have hφ (i : ι) : IsSmoothFunctionFamily fun t => (z i t).2 := (h.smooth i).2
  have hl (i : ι) : IsSmoothFunctionFamily fun t y => q i t y * (z i t).2 y :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hq.1 i) (hφ i)
  have hr (i : ι) : IsSmoothFunctionFamily fun t y => (z i t).2 y * imQ (direction he u y) :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hφ i)
      (LargeField.isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))
  have hi (i : ι) : IsSmoothFunctionFamily fun t y =>
      ⟪q i t y * (z i t).2 y, (z i t).2 y * imQ (direction he u y)⟫ :=
    isSmoothFunctionFamily_bilin (innerSL ℝ) (hl i) (hr i)
  have h1 : IsWeaklyBoundedOn e G (fieldDefect κ r l z) fun i => pathDeriv e j fun t y =>
      ⟪q i t y * (z i t).2 y, (z i t).2 y * imQ (direction he u y)⟫ -
        l i t y * ⟪q i t y, imQ (v i t y)⟫ := by
    refine .pathDeriv h.nonneg j (fun i => (hi i).sub (hs.1 i)) (C := M * K + 2 * (M * K * K))
      fun i p hp => ?_
    obtain ⟨-, -, h2, h3, h4, -⟩ := hK i p hp
    have hv1 := (h.isFieldAt i p hp).eventually_dotProduct_self.self_of_nhds
    have h7 : |⟪q i p.1 p.2, imQ (v i p.1 p.2)⟫| ≤ M := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_imQ hv1, mul_one]
      exact hM i p hp
    have h8 : |⟪q i p.1 p.2 * (z i p.1).2 p.2, betaPart (v i p.1 p.2) (direction he u p.2)
        ((z i p.1).2 p.2) * imQ (direction he u p.2)⟫| ≤
          M * K * (K * fieldDefect κ r l z i p.1 p.2) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_mul, norm_mul, norm_imQ (hn p.2), mul_one]
      exact mul_le_mul (mul_le_mul (hM i p hp) h2 (norm_nonneg _) hM0) h4 (norm_nonneg _)
        (by positivity)
    rw [mul_imQ_eq_add (hn p.2) (v i p.1 p.2), inner_add_right, real_inner_smul_right,
      inner_mul_mul_right, add_sub_right_comm, ← sub_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_two, abs_sub_comm]
    have h9 := mul_le_mul h3 h7 (abs_nonneg _) ((abs_nonneg _).trans h3)
    rw [defect] at h9
    linarith
  refine (h1.const_mul (-1 / 2)).of_abs_sub_le h.nonneg (S + L * K * K) fun i p hp => ?_
  rw [pathDeriv_sub (hi i) (hs.1 i),
    pathDeriv_inner (a := fun t => (z i t).1) hdir hn j (hl i) (hr i),
    covariantPath_mul (hq.1 i) (hφ i), covariantPath_mul_direction hdir hn j (hφ i)]
  dsimp only
  set X := covariantPath he u (fun t => (z i t).1) j (fun t => (z i t).2) p.1 p.2
  have h2 : star (q i p.1 p.2) = -q i p.1 p.2 := Quaternion.star_eq_neg.2 (hq0 i p.1 p.2)
  have h3 : ⟪X, q i p.1 p.2 * (z i p.1).2 p.2 * imQ (direction he u p.2)⟫ =
      -⟪q i p.1 p.2 * (z i p.1).2 p.2, X * imQ (direction he u p.2)⟫ := by
    rw [real_inner_comm, inner_mul_imQ]
  have h4 := abs_real_inner_le_norm (unitPath he j (q i) p.1 p.2 * (z i p.1).2 p.2)
    ((z i p.1).2 p.2 * imQ (direction he u p.2))
  rw [norm_mul, norm_mul, norm_imQ (hn p.2), mul_one] at h4
  have h5 : ‖unitPath he j (q i) p.1 p.2‖ * ‖(z i p.1).2 p.2‖ * ‖(z i p.1).2 p.2‖ ≤ L * K * K := by
    obtain ⟨-, -, h5, -⟩ := hK i p hp
    gcongr
    exact hL i p hp
  have h6 := hS i p hp j
  rw [Real.norm_eq_abs] at h6
  rw [inner_add_left, inner_mul_eq_inner_star_mul (q i p.1 p.2), h2, neg_mul, inner_neg_right,
    ← mul_assoc]
  rw [abs_le] at h4 h6 ⊢
  constructor <;> linarith

include hdir hn in
/-- **The products of the derivatives with the spinor** are weakly bounded. -/
theorem isWeaklyBoundedOn_inner_mul_direction [CompactSpace Y]
    (h : IsBoundedFamily he u G D κ r l v z) {q : ι → ℝ → Y → ℍ[ℝ]} (hq : IsBoundedOn e G 1 q)
    (j : Option (Fin 3)) : IsWeaklyBoundedOn e G (fieldDefect κ r l z) fun i t y =>
      ⟪covariantPath he u (fun t => (z i t).1) j (fun t => (z i t).2) t y,
        q i t y * (z i t).2 y * imQ (direction he u y)⟫ := by
  have hp (k : Option (Fin 3)) := h.isWeaklyBoundedOn_inner_of_re_eq_zero hdir hn
    (q := fun i t y => (if k = j then q i t y else 0) +
      ⟪q i t y, 1⟫ • -(pathUnit k * star (pathUnit j))) ?_ (fun i t y => ?_) k
  · refine (IsWeaklyBoundedOn.sum h.nonneg Finset.univ fun k _ => hp k).of_abs_sub_le h.nonneg 0
      fun i p hp => ?_
    have h1 : ∑ k, star (pathUnit k) *
        covariantPath he u (fun t => (z i t).1) k (fun t => (z i t).2) p.1 p.2 = 0 := by
      rw [Fintype.sum_option, (h.isBoundedAt i p hp).covariantPath_none]
      simp [pathUnit, star_imQ]
    have h2 := congrArg
      (fun x => ⟪x, star (pathUnit j) * (z i p.1).2 p.2 * imQ (direction he u p.2)⟫) h1
    simp only [sum_inner, inner_zero_left, inner_mul_eq_inner_star_mul, star_star] at h2
    simp only [add_mul, inner_add_right, Finset.sum_add_distrib, smul_mul_assoc, mul_assoc, neg_mul,
      inner_neg_right, real_inner_smul_right, ← Finset.mul_sum, Finset.sum_neg_distrib] at h2 ⊢
    rw [h2, Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
    simp
  · refine IsBoundedOn.add he ?_ ?_
    · split_ifs
      exacts [hq, .const he contMDiff_const]
    · exact hq.clm he (((innerSL ℝ).flip (1 : ℍ[ℝ])).smulRight _)
  · rw [Quaternion.re_add, Quaternion.re_smul, Quaternion.re_neg, re_pathUnit_mul_star]
    split_ifs <;> simp [Quaternion.inner_def]

end IsBoundedFamily

variable (he u κ r l z G) in
/-- The spinors `R i` are bounded by the spinors of the paths `z i` and their derivatives, and their
products with bounded multiples of the spinors are weakly bounded. -/
structure IsFirstOrder (R : ι → ℝ → Y → ℍ[ℝ]) : Prop where
  exists_norm_le : ∃ C, 0 ≤ C ∧ ∀ i, ∀ p ∈ G i, ‖R i p.1 p.2‖ ≤
    C * (‖(z i p.1).2 p.2‖ + gradientNorm he u (fun t => (z i t).1) (fun t => (z i t).2) p.1 p.2)
  inner_mul (q : ι → ℝ → Y → ℍ[ℝ]) (hq : IsBoundedOn e G 1 q) :
    IsWeaklyBoundedOn e G (fieldDefect κ r l z) fun i t y => ⟪R i t y, q i t y * (z i t).2 y⟫
  inner_mul_direction (q : ι → ℝ → Y → ℍ[ℝ]) (hq : IsBoundedOn e G 1 q) :
    IsWeaklyBoundedOn e G (fieldDefect κ r l z) fun i t y =>
      ⟪R i t y, q i t y * (z i t).2 y * imQ (direction he u y)⟫

namespace IsFirstOrder

variable {R S : ι → ℝ → Y → ℍ[ℝ]}

theorem add (hR : IsFirstOrder he u G κ r l z R) (hS : IsFirstOrder he u G κ r l z S) :
    IsFirstOrder he u G κ r l z fun i t y => R i t y + S i t y := by
  obtain ⟨C, hC, h1⟩ := hR.exists_norm_le
  obtain ⟨C', hC', h2⟩ := hS.exists_norm_le
  refine ⟨⟨C + C', add_nonneg hC hC', fun i p hp => ?_⟩, fun q hq => ?_, fun q hq => ?_⟩
  · rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h1 i p hp) (h2 i p hp))
  · simpa only [inner_add_left] using (hR.inner_mul q hq).add (hS.inner_mul q hq)
  · simpa only [inner_add_left] using
      (hR.inner_mul_direction q hq).add (hS.inner_mul_direction q hq)

theorem mul_left (hR : IsFirstOrder he u G κ r l z R) {p : ι → ℝ → Y → ℍ[ℝ]}
    (hp : IsBoundedOn e G 1 p) : IsFirstOrder he u G κ r l z fun i t y => p i t y * R i t y := by
  obtain ⟨C, hC, h1⟩ := hR.exists_norm_le
  obtain ⟨K, hK, h2⟩ := hp.exists_norm_le
  have h3 (q : ι → ℝ → Y → ℍ[ℝ]) (hq : IsBoundedOn e G 1 q) :
      IsBoundedOn e G 1 fun i t y => star (p i t y) * q i t y :=
    (hp.clm he starQuaternionCLM).bilin he (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hq
  refine ⟨⟨K * C, mul_nonneg hK hC, fun i x hx => ?_⟩, fun q hq => ?_, fun q hq => ?_⟩
  · rw [norm_mul, mul_assoc]
    exact mul_le_mul (h2 i x hx) (h1 i x hx) (norm_nonneg _) hK
  · simpa only [inner_mul_eq_inner_star_mul, mul_assoc] using hR.inner_mul _ (h3 q hq)
  · simpa only [inner_mul_eq_inner_star_mul, mul_assoc] using hR.inner_mul_direction _ (h3 q hq)

theorem const_smul [CompactSpace Y] (hR : IsFirstOrder he u G κ r l z R) (c : ℝ) :
    IsFirstOrder he u G κ r l z fun i t y => c • R i t y := by
  simpa only [Quaternion.coe_mul_eq_smul] using
    hR.mul_left (p := fun _ _ _ => (c : ℍ[ℝ])) (.const he contMDiff_const)

include hn in
theorem mul_direction (hR : IsFirstOrder he u G κ r l z R) :
    IsFirstOrder he u G κ r l z fun i t y => R i t y * imQ (direction he u y) := by
  refine ⟨?_, fun q hq => ?_, fun q hq => ?_⟩
  · simpa only [norm_mul, norm_imQ (hn _), mul_one] using hR.exists_norm_le
  · simpa [inner_mul_imQ] using (hR.inner_mul_direction q hq).const_mul (-1)
  · simpa only [inner_mul_imQ, mul_assoc, imQ_mul_self_of_dotProduct_self (hn _), mul_neg, mul_one,
      inner_neg_right, neg_neg] using hR.inner_mul q hq

end IsFirstOrder

namespace IsBoundedFamily

variable (h : IsBoundedFamily he u G D κ r l v z)

include h

/-- The products of `β` with spinors of first order are small. -/
theorem exists_abs_inner_betaField_le {R : ι → ℝ → Y → ℍ[ℝ]} (hR : IsFirstOrder he u G κ r l z R) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ p ∈ G i,
      |⟪betaField he u (v i) (z i) p.1 p.2, R i p.1 p.2⟫| ≤
        C * fieldDefect κ r l z i p.1 p.2 := by
  obtain ⟨C, hC, h1⟩ := hR.exists_norm_le
  obtain ⟨K, hK1, hK⟩ := h.exists_bounds
  have hK0 := zero_le_one.trans hK1
  refine ⟨C * (K * K + K), by positivity, fun i p hp => ?_⟩
  obtain ⟨-, -, h2, -, h3, h4⟩ := hK i p hp
  have h5 := mul_le_mul h3 h2 (norm_nonneg _) (mul_nonneg hK0 (h.nonneg i p hp))
  refine (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (h1 i p hp) (norm_nonneg _)).trans ?_)
  rw [mul_left_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [mul_add]
  linarith

include hn

/-- The bounded multiples of the spinor. -/
theorem isFirstOrder_mul_spinor {p : ι → ℝ → Y → ℍ[ℝ]} (hp : IsBoundedOn e G 0 p) :
    IsFirstOrder he u G κ r l z fun i t y => p i t y * (z i t).2 y := by
  obtain ⟨P, hP, h1⟩ := hp.exists_norm_le
  obtain ⟨K, hK1, hK⟩ := h.exists_bounds
  have h2 (q : ι → ℝ → Y → ℍ[ℝ]) (hq : IsBoundedOn e G 1 q) : ∃ C, ∀ i, ∀ x ∈ G i,
      ‖p i x.1 x.2 * (z i x.1).2 x.2‖ * ‖q i x.1 x.2 * (z i x.1).2 x.2‖ ≤ C := by
    obtain ⟨M, hM, h2⟩ := hq.exists_norm_le
    refine ⟨P * K * (M * K), fun i x hx => ?_⟩
    obtain ⟨-, -, h3, -⟩ := hK i x hx
    rw [norm_mul, norm_mul]
    gcongr
    exacts [h1 i x hx, h2 i x hx]
  refine ⟨⟨P, hP, fun i x hx => ?_⟩, fun q hq => ?_, fun q hq => ?_⟩
  · rw [norm_mul]
    exact mul_le_mul (h1 i x hx) (le_add_of_nonneg_right (gradientNorm_nonneg _ _)) (norm_nonneg _)
      hP
  · obtain ⟨C, hC⟩ := h2 q hq
    exact .of_abs_le h.nonneg C fun i x hx => (abs_real_inner_le_norm _ _).trans (hC i x hx)
  · obtain ⟨C, hC⟩ := h2 q hq
    refine .of_abs_le h.nonneg C fun i x hx => (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_mul _ (imQ _), norm_imQ (hn x.2), mul_one]
    exact hC i x hx

theorem isFirstOrder_sum [CompactSpace Y] {J : Type*} (s : Finset J) {R : J → ι → ℝ → Y → ℍ[ℝ]}
    (hR : ∀ j, IsFirstOrder he u G κ r l z (R j)) :
    IsFirstOrder he u G κ r l z fun i t y => ∑ j ∈ s, R j i t y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using h.isFirstOrder_mul_spinor hn (p := fun _ _ _ => 0) (.const he contMDiff_const)
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hR j).add ih

variable [CompactSpace Y]

include hdir

/-- **The derivatives of the spinor.** -/
theorem isFirstOrder_covariantPath (j : Option (Fin 3)) : IsFirstOrder he u G κ r l z fun i =>
    covariantPath he u (fun t => (z i t).1) j fun t => (z i t).2 := by
  refine ⟨⟨1, zero_le_one, fun i p hp => ?_⟩, fun q hq => ?_,
    fun q hq => h.isWeaklyBoundedOn_inner_mul_direction hdir hn hq j⟩
  · rw [one_mul]
    exact (norm_covariantPath_le j _ _).trans (le_add_of_nonneg_left (norm_nonneg _))
  obtain ⟨M, hM0, hM⟩ := hq.exists_norm_le
  obtain ⟨K, hK1, hK⟩ := h.exists_bounds
  have h1 := h.isWeaklyBoundedOn_inner_mul_direction hdir hn
    (hq.bilin he (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (h.isBoundedOn_direction.mono (by simp))) j
  refine (h1.const_mul (-1)).of_abs_sub_le h.nonneg (2 * (M * (K * K))) fun i p hp => ?_
  obtain ⟨-, h2, -, -, -, h3⟩ := hK i p hp
  have h4 : q i p.1 p.2 * (z i p.1).2 p.2 = (2 : ℝ) • (q i p.1 p.2 *
      betaField he u (v i) (z i) p.1 p.2) - q i p.1 p.2 * imQ (v i p.1 p.2) * (z i p.1).2 p.2 *
        imQ (direction he u p.2) := by
    rw [betaField, betaPart, mul_smul_comm, smul_smul, mul_add]
    norm_num [mul_assoc]
  have h5 := abs_real_inner_le_norm
    (covariantPath he u (fun t => (z i t).1) j (fun t => (z i t).2) p.1 p.2)
    (q i p.1 p.2 * betaField he u (v i) (z i) p.1 p.2)
  have h6 : ‖covariantPath he u (fun t => (z i t).1) j (fun t => (z i t).2) p.1 p.2‖ *
      ‖betaField he u (v i) (z i) p.1 p.2‖ ≤ K * K := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (norm_covariantPath_le j _ _) (norm_nonneg _)).trans
      (h3.trans (mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hK1)))
  rw [norm_mul, mul_left_comm] at h5
  simp only [ContinuousLinearMap.mul_apply']
  rw [h4, inner_sub_right, real_inner_smul_right, neg_one_mul, sub_neg_eq_add, sub_add_cancel,
    abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul (hM i p hp) h6 (by positivity) hM0))
    zero_le_two

/-- The terms of lower order in the Laplacian of the spinor. -/
theorem isFirstOrder_laplacianRemainder : IsFirstOrder he u G κ r l z fun i =>
    laplacianRemainder he u 0 (fun t => (z i t).1) fun t => (z i t).2 := by
  have hd := h.isFirstOrder_covariantPath hdir hn
  have h1 {f : Y → ℍ[ℝ]} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (k : ℕ) :
      IsBoundedOn e G k fun _ _ y => f y := .const he hf
  have h2 : imQ (0 : Fin 3 → ℝ) = 0 := map_zero imQCLM
  simp +unfoldPartialApp only [laplacianRemainder, Pi.zero_apply, h2, zero_mul, smul_zero, add_zero]
  refine h.isFirstOrder_sum hn _ fun k => IsFirstOrder.mul_left
    (((h.isFirstOrder_sum hn _ fun j => (hd (some j)).mul_left (h1 ?_ 1)).add
      (h.isFirstOrder_sum hn _ fun m => ?_)).add
        (h.isFirstOrder_mul_spinor hn (h1 (contMDiff_leftCurvature k) 0))) (h1 contMDiff_const 1)
  · exact contMDiff_unitDeriv _ contMDiff_const
  · simpa only [smul_mul_assoc, one_mul] using (hd (some m)).mul_left
      (h1 (f := fun y => structureFunction he (k + 1) (k + 2) m y • (1 : ℍ[ℝ]))
        ((contMDiff_structureFunction he (k + 1) (k + 2) m).smul contMDiff_const) 1)

theorem isFirstOrder_mulRemainder {q : ι → ℝ → Y → ℍ[ℝ]} (hq : IsBoundedOn e G 2 q) :
    IsFirstOrder he u G κ r l z fun i => mulRemainder he u (q i) (z i) :=
  (((h.isFirstOrder_laplacianRemainder hdir hn).mul_left (hq.mono one_le_two)).mul_direction hn).add
    (h.isFirstOrder_sum hn _ fun j => ((h.isFirstOrder_mul_spinor hn
      ((hq.unitPath he j).unitPath he j)).add
        (((h.isFirstOrder_covariantPath hdir hn j).mul_left (hq.unitPath he j)).const_smul
          2)).mul_direction hn)

/-- **The part of the curvature across the field** for a family of solutions. -/
theorem exists_spinorVector_eq_sum {η : ι → ℝ → Y → Fin 3 → ℝ} (hη : IsBoundedOn e G 2 η)
    (hηv : ∀ i, ∀ p ∈ G i, η i p.1 p.2 ⬝ᵥ v i p.1 p.2 = 0) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∃ (a : ℝ → Y → ℝ) (c : Option (Fin 3) → ℝ → Y → ℝ),
      IsSmoothFunctionFamily a ∧ (∀ j, IsSmoothFunctionFamily (c j)) ∧ ∀ p ∈ G i,
        |a p.1 p.2| ≤ C * fieldDefect κ r l z i p.1 p.2 ∧
        (∀ j, |c j p.1 p.2| ≤ C * fieldDefect κ r l z i p.1 p.2) ∧
        |r i * l i p.1 p.2 *
            (spinorVector (direction he u p.2) ((z i p.1).2 p.2) ⬝ᵥ η i p.1 p.2) -
          ∑ j, pathDeriv e j (pathDeriv e j a) p.1 p.2 - ∑ j, pathDeriv e j (c j) p.1 p.2| ≤ C := by
  have hQ : IsBoundedOn e G 2 fun i t y => imQ (η i t y) := hη.clm he imQCLM
  let T (i : ι) (t : ℝ) (y : Y) : ℍ[ℝ] := imQ (η i t y) * (z i t).2 y * imQ (direction he u y)
  have ha (i : ι) : IsSmoothFunctionFamily fun t => (z i t).1 := (h.smooth i).1
  have hφ (i : ι) : IsSmoothFunctionFamily fun t => (z i t).2 := (h.smooth i).2
  have hQφ (i : ι) : IsSmoothFunctionFamily fun t y => imQ (η i t y) * (z i t).2 y :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hQ.1 i) (hφ i)
  have hT (i : ι) : IsSmoothFunctionFamily (T i) :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hQφ i)
      (LargeField.isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))
  have hβ (i : ι) : IsSmoothFunctionFamily (betaField he u (v i) (z i)) :=
    isSmoothFunctionFamily_betaField hdir (h.smooth_direction i) (h.smooth i)
  have hd (j : Option (Fin 3)) : IsFirstOrder he u G κ r l z fun i =>
      covariantPath he u (fun t => (z i t).1) j (T i) := by
    have h1 := ((h.isFirstOrder_mul_spinor hn ((hQ.unitPath he j).mono (Nat.zero_le 1))).add
      ((h.isFirstOrder_covariantPath hdir hn j).mul_left (hQ.mono one_le_two))).mul_direction hn
    convert h1 using 4 with i t y
    rw [covariantPath_mul_direction hdir hn j (hQφ i), covariantPath_mul (hQ.1 i) (hφ i)]
  obtain ⟨K, hK1, hK⟩ := h.exists_bounds
  obtain ⟨C₁, hC₁, h1⟩ := h.exists_abs_inner_betaField_le
    ((h.isFirstOrder_mul_spinor hn (hQ.mono zero_le_two)).mul_direction hn)
  choose C₂ hC₂ h2 using fun j => h.exists_abs_inner_betaField_le (hd j)
  obtain ⟨C₃, hC₃, h3⟩ := h.exists_abs_inner_betaField_le (h.isFirstOrder_mulRemainder hdir hn hQ)
  obtain ⟨C₄, h4⟩ := ((h.isFirstOrder_laplacianRemainder hdir hn).add (h.isFirstOrder_mulRemainder
    hdir hn (h.isBoundedOn_direction.mono (by simp)))).inner_mul_direction _ (hQ.mono one_le_two)
  have hS : 0 ≤ ∑ j, C₂ j := Finset.sum_nonneg fun j _ => hC₂ j
  have hCK : 0 ≤ C₃ * K := mul_nonneg hC₃ (zero_le_one.trans hK1)
  refine ⟨2 * C₁ + 4 * ∑ j, C₂ j + |C₄| + 2 * (C₃ * K), by positivity, fun i => ?_⟩
  obtain ⟨w, hw, hw'⟩ := h4 i
  have hβT : IsSmoothFunctionFamily fun t y => ⟪betaField he u (v i) (z i) t y, T i t y⟫ :=
    isSmoothFunctionFamily_bilin (innerSL ℝ) (hβ i) (hT i)
  have hβT' (j : Option (Fin 3)) : IsSmoothFunctionFamily fun t y =>
      ⟪betaField he u (v i) (z i) t y, covariantPath he u (fun t => (z i t).1) j (T i) t y⟫ :=
    isSmoothFunctionFamily_bilin (innerSL ℝ) (hβ i)
      (isSmoothFunctionFamily_covariantPath hdir (ha i) j (hT i))
  refine ⟨_, _, hβT.const_smul (-2), fun j => ((hβT' j).const_smul 4).add (hw j), fun p hp => ?_⟩
  obtain ⟨h5, h6⟩ := hw' p hp
  have hm := h.nonneg i p hp
  have k1 := mul_nonneg hC₁ hm
  have k2 := mul_nonneg hS hm
  have k3 := mul_nonneg (abs_nonneg C₄) hm
  have k4 := mul_nonneg hCK hm
  simp only [smul_eq_mul]
  refine ⟨?_, fun j => ?_, ?_⟩
  · rw [abs_mul, abs_neg, abs_two]
    linarith [h1 i p hp]
  · have k5 := (h2 j i p hp).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => hC₂ j) (Finset.mem_univ j)) hm)
    have k6 := (h5 j).trans (mul_le_mul_of_nonneg_right (le_abs_self C₄) hm)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (zero_lt_four (α := ℝ))]
    linarith
  · have k5 := pathLaplacian_const_mul he hβT (-2) p.1 p.2
    have k6 (j : Option (Fin 3)) := congrFun (congrFun (pathDeriv_add (e := e)
      ((hβT' j).const_smul 4) (hw j) j) p.1) p.2
    simp only [smul_eq_mul, pathDeriv_const_mul _ (hβT' _)] at k6
    have hv1 := (h.isFieldAt i p hp).eventually_dotProduct_self.self_of_nhds
    have k7 : spinorVector (direction he u p.2) ((z i p.1).2 p.2) ⬝ᵥ η i p.1 p.2 =
        -2 * ⟪betaField he u (v i) (z i) p.1 p.2, T i p.1 p.2⟫ :=
      (inner_betaPart_of_dotProduct_eq_zero hv1 (hn p.2) (hηv i p hp) ((z i p.1).2 p.2)).1
    have k8 := pathLaplacian_inner_sub hdir hn (ha i) (hβ i) (hT i) p.1 p.2
    rw [inner_covariantLaplacian_betaField_sub hdir hn (h.smooth_direction i) (hη.1 i) hv1
      (hηv i p hp) (h.isBoundedAt i p hp).toIsPathAt] at k8
    have k9 := (h3 i p hp).trans (mul_le_mul_of_nonneg_left (hK i p hp).2.1 hC₃)
    rw [pathLaplacian] at k5
    simp only [k5, k6, k7, Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only at h6
    rw [abs_le] at h6 k9 ⊢
    constructor <;> linarith [le_abs_self C₄]

end IsBoundedFamily

include hdir hn in
/-- **The part of the curvature across the field** is a bounded function plus derivatives of
functions that are as small as `l - |φ|²`. -/
theorem exists_spinorVector_eq_sum [CompactSpace Y] (D κ : ℝ) : ∃ C, 0 < C ∧ ∀ r, C ≤ r →
    ∀ l v η z, IsSmoothFunctionFamily l → IsSmoothFunctionFamily v → IsSmoothFunctionFamily η →
    MonopoleFloer.IsSmoothFamily z → ∃ (a : ℝ → Y → ℝ) (c : Option (Fin 3) → ℝ → Y → ℝ),
      IsSmoothFunctionFamily a ∧ (∀ i, IsSmoothFunctionFamily (c i)) ∧ ∀ t y,
        IsFieldAt e D l v t y → IsBoundedAt he u l v κ r z t y → derivSize e 2 η t y ≤ D →
        (∀ᶠ p in 𝓝 (t, y), η p.1 p.2 ⬝ᵥ v p.1 p.2 = 0) →
          |a t y| ≤ C * (defect l z t y + C / r) ∧ (∀ i, |c i t y| ≤ C * (defect l z t y + C / r)) ∧
          |r * l t y * (spinorVector (direction he u y) ((z t).2 y) ⬝ᵥ η t y) -
            ∑ i, pathDeriv e i (pathDeriv e i a) t y - ∑ i, pathDeriv e i (c i) t y| ≤ C := by
  let ι := {x : ℝ × (ℝ → Y → ℝ) × (ℝ → Y → Fin 3 → ℝ) × (ℝ → Y → Fin 3 → ℝ) ×
    (ℝ → MonopoleFloer.Field Y) // 1 ≤ x.1 ∧ IsSmoothFunctionFamily x.2.1 ∧
      IsSmoothFunctionFamily x.2.2.1 ∧ IsSmoothFunctionFamily x.2.2.2.1 ∧
        MonopoleFloer.IsSmoothFamily x.2.2.2.2}
  let G (x : ι) : Set (ℝ × Y) := {p | IsFieldAt e D x.1.2.1 x.1.2.2.1 p.1 p.2 ∧
    IsBoundedAt he u x.1.2.1 x.1.2.2.1 κ x.1.1 x.1.2.2.2.2 p.1 p.2 ∧
      derivSize e 2 x.1.2.2.2.1 p.1 p.2 ≤ D ∧ x.1.2.2.2.1 p.1 p.2 ⬝ᵥ x.1.2.2.1 p.1 p.2 = 0}
  have h : IsBoundedFamily he u G D κ (fun x => x.1.1) (fun x => x.1.2.1) (fun x => x.1.2.2.1)
      fun x => x.1.2.2.2.2 :=
    ⟨fun x => x.2.1, fun x => x.2.2.1, fun x => x.2.2.2.1, fun x => x.2.2.2.2.2,
      fun x p hp => hp.1, fun x p hp => hp.2.1⟩
  obtain ⟨C, hC, h1⟩ := h.exists_spinorVector_eq_sum hdir hn (η := fun x => x.1.2.2.2.1)
    ⟨fun x => x.2.2.2.2.1, |D|, abs_nonneg D, fun x p hp => hp.2.2.1.trans (le_abs_self D)⟩
    fun x p hp => hp.2.2.2
  refine ⟨C + |κ| + 1, by positivity, fun r hr l v η z hl hv hη hz => ?_⟩
  have hr1 : 1 ≤ r := by linarith [abs_nonneg κ]
  obtain ⟨a, c, ha, hc, h2⟩ := h1 ⟨(r, l, v, η, z), hr1, hl, hv, hη, hz⟩
  refine ⟨a, c, ha, hc, fun t y h3 h4 h5 h6 => ?_⟩
  have hp : (t, y) ∈ G ⟨(r, l, v, η, z), hr1, hl, hv, hη, hz⟩ := ⟨h3, h4, h5, h6.self_of_nhds⟩
  obtain ⟨h7, h8, h9⟩ := h2 (t, y) hp
  have h10 : C * (defect l z t y + (κ + 1) / r) ≤
      (C + |κ| + 1) * (defect l z t y + (C + |κ| + 1) / r) := by
    have h11 : (κ + 1) / r ≤ (C + |κ| + 1) / r := by
      gcongr
      linarith [le_abs_self κ]
    exact mul_le_mul (by linarith [abs_nonneg κ]) (by linarith) (h.nonneg _ _ hp) (by positivity)
  exact ⟨h7.trans h10, fun i => (h8 i).trans h10, h9.trans (by linarith [abs_nonneg κ])⟩

end SeibergWitten.MovingPath
