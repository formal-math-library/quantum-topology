/-
Moves of the collar of a torus: periodic diffeomorphisms of three-space with bounded support in
the third coordinate.
-/
import Canon.Lemmas.IsotopyExtension.Ambient
import Canon.Lemmas.Manifold3.TunnelFilling.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Moves of a collar of the torus

A collar `T² × ℝ` of a torus is `ℝ³` modulo the translations by `2π` in the first two
coordinates.  A collar move is a diffeomorphism of `ℝ³` which commutes with these translations, is
the identity for `1/2 ≤ |x₂|` and preserves the plane `x₂ = 0` and both its sides.  Collar moves
are built from periodised small pushes `x ↦ x + η (x)`.

## Main results

* `Manifold3.TunnelFilling.exists_isCollarMove_push`: a small compactly supported push, repeated
  over the lattice, is a collar move.
* `Manifold3.TunnelFilling.Realises`: a germ at a point of the plane realised by a collar move
  which is the identity near given other points.
* `Manifold3.TunnelFilling.exists_forall_realises_of_norm_sub_id_lt`: germs with derivative near
  the identity are realised.
* `Manifold3.TunnelFilling.exists_isCollarMove_apply_eq`: small translations along the plane.
-/

open scoped ContDiff Topology NNReal
open Set Filter Function Metric

noncomputable section

namespace Manifold3.TunnelFilling

/-- The translation vector `(2π m, 2π n, 0)`. -/
def latticeVec (m n : ℤ) : E3 := WithLp.toLp 2 ![2 * Real.pi * m, 2 * Real.pi * n, 0]

/-- The first coordinate of a translation vector. -/
@[simp] theorem latticeVec_zero (m n : ℤ) : latticeVec m n 0 = 2 * Real.pi * m := rfl

/-- The second coordinate of a translation vector. -/
@[simp] theorem latticeVec_one (m n : ℤ) : latticeVec m n 1 = 2 * Real.pi * n := rfl

/-- The third coordinate of a translation vector. -/
@[simp] theorem latticeVec_two (m n : ℤ) : latticeVec m n 2 = 0 := rfl

/-- The translation vectors form a group. -/
theorem latticeVec_add (m n m' n' : ℤ) :
    latticeVec m n + latticeVec m' n' = latticeVec (m + m') (n + n') := by
  ext i
  fin_cases i <;> simp <;> ring

/-- The zero translation vector. -/
@[simp] theorem latticeVec_zero_zero : latticeVec 0 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- The point congruent to `q` modulo the translations whose first two coordinates are at most
`π` in absolute value. -/
def wrap (q : E3) : E3 :=
  q - latticeVec (round (q 0 / (2 * Real.pi))) (round (q 1 / (2 * Real.pi)))

/-- Wrapping keeps the third coordinate. -/
@[simp] theorem wrap_two (q : E3) : wrap q 2 = q 2 := by simp [wrap]

/-- A scaled distance to the nearest multiple of `2π` is at most the distance to any multiple. -/
theorem abs_sub_round_le (a : ℝ) (m : ℤ) :
    |a - 2 * Real.pi * round (a / (2 * Real.pi))| ≤ |a - 2 * Real.pi * m| := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have h : ∀ k : ℤ, |a - 2 * Real.pi * k| = 2 * Real.pi * |a / (2 * Real.pi) - k| := fun k => by
    rw [← abs_of_pos hπ, ← abs_mul, abs_of_pos hπ]
    congr 1
    field_simp
  rw [h, h]
  exact mul_le_mul_of_nonneg_left (round_le _ m) hπ.le

/-- The wrapped point is the shortest translate. -/
theorem norm_wrap_le (q : E3) (m n : ℤ) : ‖wrap q‖ ≤ ‖q - latticeVec m n‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  simp only [Real.norm_eq_abs]
  fin_cases i
  · simpa [wrap] using abs_sub_round_le (q 0) m
  · simpa [wrap] using abs_sub_round_le (q 1) n
  · simp [wrap]

/-- Wrapping is `1`-Lipschitz for the length. -/
theorem norm_wrap_le_add (q q' : E3) : ‖wrap q‖ ≤ ‖wrap q'‖ + ‖q - q'‖ := by
  refine (norm_wrap_le q (round (q' 0 / (2 * Real.pi))) (round (q' 1 / (2 * Real.pi)))).trans ?_
  rw [add_comm]
  refine le_of_eq_of_le ?_ (norm_add_le _ _)
  congr 1
  simp only [wrap]
  abel

/-- Wrapping is invariant under the translations. -/
theorem wrap_add_latticeVec (q : E3) (m n : ℤ) : wrap (q + latticeVec m n) = wrap q := by
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h : ∀ (a : ℝ) (k : ℤ), round ((a + 2 * Real.pi * k) / (2 * Real.pi)) =
      round (a / (2 * Real.pi)) + k := fun a k => by
    rw [← round_add_intCast]
    congr 1
    field_simp
  simp only [wrap, PiLp.add_apply, latticeVec_zero, latticeVec_one, h, ← latticeVec_add]
  abel

/-- A point is congruent to the origin exactly when its wrap vanishes. -/
theorem wrap_eq_zero_iff {q : E3} : wrap q = 0 ↔ ∃ m n, q = latticeVec m n := by
  constructor
  · intro h
    exact ⟨_, _, sub_eq_zero.1 h⟩
  · rintro ⟨m, n, rfl⟩
    exact norm_le_zero_iff.1 (le_of_le_of_eq (norm_wrap_le _ m n) (by simp))

/-- Where the wrapped point has length less than `π`, wrapping is a translation nearby. -/
theorem eventually_wrap_eq {q : E3} (hq : ‖wrap q‖ < Real.pi) :
    ∀ᶠ x in 𝓝 q, wrap x = x - (q - wrap q) := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hi : ∀ i : Fin 3, ∀ᶠ x in 𝓝 q, |(x - (q - wrap q)) i| < Real.pi := fun i =>
    ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by
      simpa using (PiLp.norm_apply_le (wrap q) i).trans_lt hq))
  have key : ∀ {a : ℝ} {k : ℤ}, |a - 2 * Real.pi * k| < Real.pi →
      round (a / (2 * Real.pi)) = k := fun {a k} h => by
    have h' : |a / (2 * Real.pi) - k| < 1 / 2 := by
      rw [show a / (2 * Real.pi) - (k : ℝ) = (a - 2 * Real.pi * k) / (2 * Real.pi) by field_simp,
        abs_div, abs_of_pos hπ, div_lt_iff₀ hπ]
      linarith
    have h1 : |a / (2 * Real.pi) - round (a / (2 * Real.pi))| ≤ |a / (2 * Real.pi) - k| :=
      round_le _ k
    have h2 : |((round (a / (2 * Real.pi)) - k : ℤ) : ℝ)| < 1 := by
      have h3 := abs_sub_le ((round (a / (2 * Real.pi)) : ℤ) : ℝ) (a / (2 * Real.pi)) (k : ℝ)
      have h4 := abs_sub_comm ((round (a / (2 * Real.pi)) : ℤ) : ℝ) (a / (2 * Real.pi))
      push_cast
      linarith
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h2
    omega
  filter_upwards [hi 0, hi 1] with x h0 h1
  simp only [wrap, sub_sub_cancel, PiLp.sub_apply, latticeVec_zero, latticeVec_one] at h0 h1 ⊢
  rw [key h0, key h1]

/-- A diffeomorphism of the collar `ℝ³` of a torus: it commutes with the translations, is the
identity for `1/2 ≤ |x₂|`, and preserves the plane `x₂ = 0` and its two sides. -/
structure IsCollarMove (D : E3 → E3) : Prop where
  /-- A collar move is smooth. -/
  contDiff : ContDiff ℝ ∞ D
  /-- A collar move has a smooth inverse. -/
  exists_inverse : ∃ D', ContDiff ℝ ∞ D' ∧ LeftInverse D' D ∧ RightInverse D' D
  /-- A collar move commutes with the translations. -/
  map_add : ∀ q m n, D (q + latticeVec m n) = D q + latticeVec m n
  /-- A collar move is the identity away from the torus. -/
  eq_self : ∀ q, 1 / 2 ≤ |q 2| → D q = q
  /-- A collar move preserves the inner side. -/
  nonneg_iff : ∀ q, 0 ≤ D q 2 ↔ 0 ≤ q 2
  /-- A collar move preserves the plane. -/
  eq_zero_iff : ∀ q, D q 2 = 0 ↔ q 2 = 0

namespace IsCollarMove

variable {D D₁ D₂ : E3 → E3}

/-- The identity is a collar move. -/
theorem id : IsCollarMove (id : E3 → E3) :=
  ⟨contDiff_id, ⟨_, contDiff_id, fun _ => rfl, fun _ => rfl⟩, fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- Collar moves compose. -/
theorem comp (h₁ : IsCollarMove D₁) (h₂ : IsCollarMove D₂) : IsCollarMove (D₁ ∘ D₂) := by
  obtain ⟨K₁, hK₁, l₁, r₁⟩ := h₁.exists_inverse
  obtain ⟨K₂, hK₂, l₂, r₂⟩ := h₂.exists_inverse
  refine ⟨h₁.contDiff.comp h₂.contDiff, ⟨K₂ ∘ K₁, hK₂.comp hK₁, l₁.comp l₂, r₁.comp r₂⟩,
    fun q m n => ?_, fun q hq => ?_, fun q => ?_, fun q => ?_⟩
  · simp only [comp_apply, h₂.map_add, h₁.map_add]
  · rw [comp_apply, h₂.eq_self q hq, h₁.eq_self q hq]
  · exact (h₁.nonneg_iff _).trans (h₂.nonneg_iff q)
  · exact (h₁.eq_zero_iff _).trans (h₂.eq_zero_iff q)

/-- A collar move is injective. -/
theorem injective (h : IsCollarMove D) : Injective D := by
  obtain ⟨K, -, l, -⟩ := h.exists_inverse
  exact l.injective

/-- A collar move has an inverse collar move. -/
theorem exists_symm (h : IsCollarMove D) :
    ∃ K, IsCollarMove K ∧ LeftInverse K D ∧ RightInverse K D := by
  obtain ⟨K, hK, l, r⟩ := h.exists_inverse
  refine ⟨K, ⟨hK, ⟨D, h.contDiff, r, l⟩, fun q m n => ?_, fun q hq => ?_, fun q => ?_,
    fun q => ?_⟩, l, r⟩
  · apply h.injective
    rw [h.map_add, r, r]
  · apply h.injective
    rw [r, h.eq_self q hq]
  · conv_rhs => rw [← r q]
    exact (h.nonneg_iff _).symm
  · conv_rhs => rw [← r q]
    exact (h.eq_zero_iff _).symm

end IsCollarMove

/-- A linear bound on the third coordinate of a map which vanishes on the plane there. -/
theorem abs_apply_two_le {η : E3 → E3} (hη : ContDiff ℝ ∞ η) {c : ℝ≥0}
    (hc : ∀ x, ‖fderiv ℝ η x‖₊ ≤ c) (h0 : ∀ x : E3, x 2 = 0 → η x 2 = 0) (x : E3) :
    |η x 2| ≤ c * |x 2| := by
  have hl := lipschitzWith_of_nnnorm_fderiv_le (hη.differentiable (by simp)) hc
  set x₀ : E3 := x - x 2 • EuclideanSpace.single 2 1
  have h := hl.dist_le_mul x x₀
  rw [dist_eq_norm, dist_eq_norm] at h
  have h1 : ‖x - x₀‖ = |x 2| := by simp [x₀, norm_smul]
  have h2 := (PiLp.norm_apply_le (η x - η x₀) 2).trans h
  have h3 : η x₀ 2 = 0 := h0 x₀ (by simp [x₀])
  rw [h1, PiLp.sub_apply, h3, sub_zero, Real.norm_eq_abs] at h2
  exact h2

/-- **Periodised pushes.**  A map supported in a small ball, with small derivative and tangent to
the plane on it, added to the identity around every translate of `p`, is a collar move. -/
theorem exists_isCollarMove_push {η : E3 → E3} (hη : ContDiff ℝ ∞ η) {c : ℝ≥0} (hc : c < 1)
    (hc' : ∀ x, ‖fderiv ℝ η x‖₊ ≤ c) (h0 : ∀ x : E3, x 2 = 0 → η x 2 = 0) {r : ℝ}
    (hr : r < 1 / 2) (hsupp : ∀ x, r ≤ ‖x‖ → η x = 0) {p : E3} (hp : p 2 = 0) :
    IsCollarMove fun q => q + η (wrap (q - p)) := by
  set u : E3 → E3 := fun q => η (wrap (q - p))
  have hπ : r < Real.pi := hr.trans (by linarith [Real.pi_gt_three])
  have hloc : ∀ q, (u =ᶠ[𝓝 q] fun x => η (x - (q - wrap (q - p)))) ∨ u =ᶠ[𝓝 q] fun _ => 0 := by
    intro q
    have hshift : Tendsto (fun x => x - p) (𝓝 q) (𝓝 (q - p)) :=
      (continuous_id.sub continuous_const).tendsto q
    rcases lt_or_ge ‖wrap (q - p)‖ Real.pi with h | h
    · left
      filter_upwards [hshift.eventually (eventually_wrap_eq h)] with x hx
      show η (wrap (x - p)) = _
      rw [hx]
      congr 1
      abel
    · right
      filter_upwards [ball_mem_nhds q (sub_pos.2 hπ)] with x hx
      refine hsupp _ ?_
      have h1 := norm_wrap_le_add (q - p) (x - p)
      rw [sub_sub_sub_cancel_right] at h1
      rw [mem_ball, dist_comm, dist_eq_norm] at hx
      linarith
  have hu : ContDiff ℝ ∞ u := contDiff_iff_contDiffAt.2 fun q => by
    rcases hloc q with h | h
    · exact (hη.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq h
    · exact contDiffAt_const.congr_of_eventuallyEq h
  have hu' : ∀ q, ‖fderiv ℝ u q‖₊ ≤ c := fun q => by
    rcases hloc q with h | h
    · rw [h.fderiv_eq, fderiv_comp_sub]
      exact hc' _
    · rw [h.fderiv_eq]
      simp
  obtain ⟨K, hK, l, rt⟩ :=
    IsotopyExtension.exists_contDiff_inverse_id_add (n := ∞) (by simp) hu hc hu'
  have hbound : ∀ q, |u q 2| ≤ c * |q 2| := fun q => by
    refine (abs_apply_two_le hη hc' h0 _).trans_eq ?_
    simp [hp]
  have hc1 : (c : ℝ) < 1 := by exact_mod_cast hc
  refine ⟨contDiff_id.add hu, ⟨K, hK, l, rt⟩, fun q m n => ?_, fun q hq => ?_, fun q => ?_,
    fun q => ?_⟩
  · have h : q + latticeVec m n - p = q - p + latticeVec m n := by abel
    simp only [h, wrap_add_latticeVec]
    abel
  · have h1 : 1 / 2 ≤ ‖wrap (q - p)‖ := by
      refine le_trans ?_ (PiLp.norm_apply_le (wrap (q - p)) 2)
      simpa [hp] using hq
    simp [hsupp _ (hr.le.trans h1)]
  · have hb := hbound q
    show 0 ≤ q 2 + u q 2 ↔ 0 ≤ q 2
    constructor <;> intro h
    · by_contra hq
      rw [not_le] at hq
      rw [abs_of_neg hq] at hb
      nlinarith [le_abs_self (u q 2)]
    · rw [abs_of_nonneg h] at hb
      nlinarith [neg_abs_le (u q 2)]
  · have hb := hbound q
    show q 2 + u q 2 = 0 ↔ q 2 = 0
    constructor <;> intro h
    · rw [show u q 2 = -q 2 by linarith, abs_neg] at hb
      exact abs_eq_zero.1 (le_antisymm (by nlinarith [abs_nonneg (q 2)]) (abs_nonneg _))
    · rw [h, abs_zero, mul_zero] at hb
      rw [h, zero_add]
      exact abs_eq_zero.1 (le_antisymm hb (abs_nonneg _))

/-- A radius below which the translates of a ball about `p` avoid a finite set of points not
congruent to `p`. -/
theorem exists_pos_forall_lt_norm_wrap (p : E3) (F : Finset E3)
    (hF : ∀ f ∈ F, wrap (f - p) ≠ 0) : ∃ r > 0, ∀ f ∈ F, r < ‖wrap (f - p)‖ := by
  have h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ f ∈ F, r < ‖wrap (f - p)‖ := by
    rw [Finset.eventually_all]
    exact fun f hf =>
      (eventually_lt_nhds (norm_pos_iff.2 (hF f hf))).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hr, hr0⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨r, hr0, hr⟩

/-- Near a point which is farther than `r` from all translates of `p`, a push about `p` of
radius `r` is the identity. -/
theorem eventually_push_eq_self {η : E3 → E3} {r : ℝ} (hsupp : ∀ x, r ≤ ‖x‖ → η x = 0)
    {p f : E3} (hf : r < ‖wrap (f - p)‖) : ∀ᶠ q in 𝓝 f, q + η (wrap (q - p)) = q := by
  filter_upwards [ball_mem_nhds f (sub_pos.2 hf)] with q hq
  rw [hsupp, add_zero]
  have h1 := norm_wrap_le_add (f - p) (q - p)
  rw [sub_sub_sub_cancel_right] at h1
  rw [mem_ball, dist_comm, dist_eq_norm] at hq
  linarith

/-- The germ `θ` at the point `p` is realised by a collar move which is the identity near the
points of `F`. -/
def Realises (p : E3) (F : Finset E3) (θ : E3 → E3) : Prop :=
  ∃ D, IsCollarMove D ∧ (∀ᶠ x in 𝓝 0, D (p + x) = p + θ x) ∧ ∀ f ∈ F, ∀ᶠ q in 𝓝 f, D q = q

/-- Realised germs compose, if the inner one is continuous and fixes the point. -/
theorem Realises.comp {p : E3} {F : Finset E3} {θ θ' : E3 → E3} (h : Realises p F θ)
    (h' : Realises p F θ') (ht : Tendsto θ' (𝓝 0) (𝓝 0)) : Realises p F (θ ∘ θ') := by
  obtain ⟨D, hD, hDp, hDF⟩ := h
  obtain ⟨D', hD', hDp', hDF'⟩ := h'
  refine ⟨D ∘ D', hD.comp hD', ?_, fun f hf => ?_⟩
  · filter_upwards [hDp', ht.eventually hDp] with x hx hx'
    simp only [comp_apply, hx, hx']
  · filter_upwards [hDF f hf, hDF' f hf] with q hq hq'
    simp only [comp_apply, hq', hq]

/-- Realisation depends on the germ alone. -/
theorem Realises.congr {p : E3} {F : Finset E3} {θ θ' : E3 → E3} (h : Realises p F θ)
    (he : θ =ᶠ[𝓝 0] θ') : Realises p F θ' := by
  obtain ⟨D, hD, hDp, hDF⟩ := h
  refine ⟨D, hD, ?_, hDF⟩
  filter_upwards [hDp, he] with x hx hx'
  rw [hx, hx']

/-- The identity germ is realised. -/
theorem Realises.id (p : E3) (F : Finset E3) : Realises p F _root_.id :=
  ⟨_root_.id, .id, Eventually.of_forall fun _ => rfl, fun _ _ => Eventually.of_forall fun _ => rfl⟩

/-- A bump of radius one with a bound on its derivative. -/
theorem exists_unitBump : ∃ (b : E3 → ℝ) (C : ℝ), 0 < C ∧ ContDiff ℝ ∞ b ∧
    (∀ x, ‖fderiv ℝ b x‖ ≤ C) ∧ (∀ x, |b x| ≤ 1) ∧ (∀ x, ‖x‖ ≤ 1 / 2 → b x = 1) ∧
    ∀ x, 1 ≤ ‖x‖ → b x = 0 := by
  let β : ContDiffBump (0 : E3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hd : Continuous fun x => fderiv ℝ (β : E3 → ℝ) x :=
    (β.contDiff (n := (⊤ : ℕ∞))).continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := (β.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous hd
  refine ⟨β, max C 1, by positivity, β.contDiff, fun x => (hC x).trans (le_max_left _ _),
    fun x => ?_, fun x hx => β.one_of_mem_closedBall (by simpa [β] using hx), fun x hx =>
      β.zero_of_le_dist (by simpa [β] using hx)⟩
  rw [abs_of_nonneg β.nonneg]
  exact β.le_one

/-- The derivative of a rescaled bump. -/
theorem norm_fderiv_rescale_le {b : E3 → ℝ} {C : ℝ} (hb : ContDiff ℝ ∞ b)
    (hC : ∀ x, ‖fderiv ℝ b x‖ ≤ C) {r : ℝ} (hr : 0 < r) (x : E3) :
    ‖fderiv ℝ (fun x => b (r⁻¹ • x)) x‖ ≤ C / r := by
  have h : HasFDerivAt (fun x : E3 => b (r⁻¹ • x))
      ((fderiv ℝ b (r⁻¹ • x)).comp (r⁻¹ • ContinuousLinearMap.id ℝ E3)) x :=
    ((hb.differentiable (by simp)) _).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul r⁻¹)
  rw [h.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hC _) (inv_pos.2 hr).le

/-- **Germs near the identity are realised.** -/
theorem exists_forall_realises_of_norm_sub_id_lt : ∃ c₀ > 0, ∀ (θ : E3 → E3) (U : Set E3),
    IsOpen U → (0 : E3) ∈ U → ContDiffOn ℝ ∞ θ U → θ 0 = 0 →
    (∀ x ∈ U, x 2 = 0 → θ x 2 = 0) → ‖fderiv ℝ θ 0 - ContinuousLinearMap.id ℝ E3‖ < c₀ →
    ∀ (p : E3) (F : Finset E3), p 2 = 0 → (∀ f ∈ F, wrap (f - p) ≠ 0) → Realises p F θ := by
  obtain ⟨b, C, hC0, hb, hbC, hb1, hbin, hbout⟩ := exists_unitBump
  refine ⟨1 / (3 * (1 + C)), by positivity, fun θ U hU hU0 hθ hθ0 hθp hθd p F hp hF => ?_⟩
  obtain ⟨r₁, hr₁, hr₁F⟩ := exists_pos_forall_lt_norm_wrap p F hF
  set ε : ℝ := 1 / (3 * (1 + C))
  have hcont : ContinuousAt (fun x => ‖fderiv ℝ θ x - ContinuousLinearMap.id ℝ E3‖) 0 :=
    (((hθ.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds hU0)).sub
      continuousAt_const).norm
  obtain ⟨r₂, hr₂, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (hU.mem_nhds hU0) (hcont.eventually (eventually_lt_nhds hθd)))
  set r : ℝ := min r₁ (min (r₂ / 2) (1 / 4))
  have hr : 0 < r := by positivity
  have hr2 : r < r₂ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hr4 : r < 1 / 2 :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have hsub : ∀ x : E3, ‖x‖ < r₂ →
      x ∈ U ∧ ‖fderiv ℝ θ x - ContinuousLinearMap.id ℝ E3‖ < ε :=
    fun x hx => hball (mem_ball_zero_iff.2 hx)
  set η : E3 → E3 := fun x => b (r⁻¹ • x) • (θ x - x) with hηdef
  have hsupp : ∀ x, r ≤ ‖x‖ → η x = 0 := fun x hx => by
    rw [hηdef]
    simp only
    rw [hbout, zero_smul]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), ← div_eq_inv_mul,
      one_le_div₀ hr]
    exact hx
  have hzero : ∀ x, r < ‖x‖ → η =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact hsupp y hy.le
  have hbs : ContDiff ℝ ∞ fun x : E3 => b (r⁻¹ • x) := hb.comp (contDiff_id.const_smul _)
  have hη : ContDiff ℝ ∞ η := contDiff_iff_contDiffAt.2 fun x => by
    rcases lt_or_ge r ‖x‖ with h | h
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero x h)
    · exact hbs.contDiffAt.smul
        ((hθ.contDiffAt (hU.mem_nhds (hsub x (h.trans_lt hr2)).1)).sub contDiffAt_id)
  have hη' : ∀ x, ‖fderiv ℝ η x‖ ≤ 1 / 3 := fun x => by
    rcases lt_or_ge r ‖x‖ with h | h
    · rw [(hzero x h).fderiv_eq]
      simp
    · have hxU := hsub x (h.trans_lt hr2)
      have hθx : HasFDerivAt (fun x => θ x - x)
          (fderiv ℝ θ x - ContinuousLinearMap.id ℝ E3) x :=
        (((hθ.contDiffAt (hU.mem_nhds hxU.1)).differentiableAt (by simp)).hasFDerivAt).sub
          (hasFDerivAt_id x)
      have hd : HasFDerivAt η (b (r⁻¹ • x) • (fderiv ℝ θ x - ContinuousLinearMap.id ℝ E3) +
          (fderiv ℝ (fun x => b (r⁻¹ • x)) x).smulRight (θ x - x)) x :=
        ((hbs.differentiable (by simp)) x).hasFDerivAt.smul hθx
      rw [hd.fderiv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs]
      have h1 : ‖θ x - x‖ ≤ ε * r := by
        have := (convex_ball (0 : E3) r₂).norm_image_sub_le_of_norm_fderiv_le
          (f := fun x => θ x - x) (C := ε)
          (fun y hy => ((hθ.contDiffAt (hU.mem_nhds (hsub y (mem_ball_zero_iff.1 hy)).1)
            ).differentiableAt (by simp)).sub differentiableAt_id)
          (fun y hy => by
            have hy' := hsub y (mem_ball_zero_iff.1 hy)
            have hd' : HasFDerivAt (fun x => θ x - x)
                (fderiv ℝ θ y - ContinuousLinearMap.id ℝ E3) y :=
              ((hθ.contDiffAt (hU.mem_nhds hy'.1)).differentiableAt (by simp)).hasFDerivAt.sub
                (hasFDerivAt_id y)
            rw [hd'.fderiv]
            exact hy'.2.le)
          (mem_ball_self hr₂) (mem_ball_zero_iff.2 (h.trans_lt hr2))
        rw [hθ0, sub_zero, sub_zero, sub_zero] at this
        exact this.trans (mul_le_mul_of_nonneg_left h (by positivity))
      have h2 : |b (r⁻¹ • x)| * ‖fderiv ℝ θ x - ContinuousLinearMap.id ℝ E3‖ ≤ 1 * ε :=
        mul_le_mul (hb1 _) hxU.2.le (norm_nonneg _) one_pos.le
      have h3 : ‖fderiv ℝ (fun x => b (r⁻¹ • x)) x‖ * ‖θ x - x‖ ≤ C / r * (ε * r) :=
        mul_le_mul (norm_fderiv_rescale_le hb hbC hr x) h1 (norm_nonneg _) (by positivity)
      have h4 : C / r * (ε * r) = C * ε := by field_simp
      have h5 : (1 + C) * ε = 1 / 3 := by simp only [ε]; field_simp
      nlinarith
  have h0 : ∀ x : E3, x 2 = 0 → η x 2 = 0 := fun x hx => by
    by_cases hxr : r ≤ ‖x‖
    · simp [hsupp x hxr]
    · simp [η, hθp x (hsub x ((not_le.1 hxr).trans hr2)).1 hx, hx]
  refine ⟨fun q => q + η (wrap (q - p)),
    exists_isCollarMove_push (c := 1 / 3) hη (by norm_num) (fun x => ?_) h0 hr4 hsupp hp, ?_,
    fun f hf => eventually_push_eq_self hsupp ((min_le_left _ _).trans_lt (hr₁F f hf))⟩
  · exact_mod_cast hη' x
  · filter_upwards [ball_mem_nhds (0 : E3) (half_pos hr)] with x hx
    rw [mem_ball_zero_iff] at hx
    have hw : wrap x = x := by
      have hx0 : ‖wrap (0 : E3)‖ < Real.pi := by
        rw [wrap_eq_zero_iff.2 ⟨0, 0, latticeVec_zero_zero.symm⟩]
        simp [Real.pi_pos]
      have := norm_wrap_le_add x 0
      rw [wrap_eq_zero_iff.2 ⟨0, 0, latticeVec_zero_zero.symm⟩, norm_zero, zero_add, sub_zero]
        at this
      have h1 : ∀ i : Fin 2, round (x i.castSucc / (2 * Real.pi)) = 0 := fun i => by
        rw [round_eq_zero_iff]
        have hi := (PiLp.norm_apply_le x i.castSucc).trans_lt hx
        rw [Real.norm_eq_abs, abs_lt] at hi
        have hπ := Real.pi_gt_three
        rw [mem_Ico]
        constructor
        · rw [le_div_iff₀ (by positivity)]; linarith
        · rw [div_lt_iff₀ (by positivity)]; linarith
      have a := h1 0
      have b := h1 1
      simp only [Fin.castSucc_zero, Fin.castSucc_one] at a b
      simp [wrap, a, b]
    have hb' : b (r⁻¹ • x) = 1 := hbin _ (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), ← div_eq_inv_mul,
        div_le_iff₀ hr]
      linarith)
    simp [η, hw, hb']

/-- **Small translations along the plane.**  Near a point of the plane, every point of the plane
is reached by a collar move which is the identity near given points not congruent to it. -/
theorem exists_isCollarMove_apply_eq {p : E3} (hp : p 2 = 0) {F : Finset E3}
    (hF : ∀ f ∈ F, wrap (f - p) ≠ 0) :
    ∀ᶠ p' in 𝓝 p, p' 2 = 0 →
      ∃ D, IsCollarMove D ∧ D p = p' ∧ ∀ f ∈ F, ∀ᶠ q in 𝓝 f, D q = q := by
  obtain ⟨b, C, hC0, hb, hbC, -, hbin, hbout⟩ := exists_unitBump
  obtain ⟨r₁, hr₁, hr₁F⟩ := exists_pos_forall_lt_norm_wrap p F hF
  set r : ℝ := min r₁ (1 / 4)
  have hr : 0 < r := by positivity
  filter_upwards [ball_mem_nhds p (show 0 < r / (3 * C) by positivity)] with p' hp' hp'2
  rw [mem_ball, dist_eq_norm] at hp'
  set η : E3 → E3 := fun x => b (r⁻¹ • x) • (p' - p) with hηdef
  have hsupp : ∀ x, r ≤ ‖x‖ → η x = 0 := fun x hx => by
    rw [hηdef]
    simp only
    rw [hbout, zero_smul]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), ← div_eq_inv_mul,
      one_le_div₀ hr]
    exact hx
  have hbs : ContDiff ℝ ∞ fun x : E3 => b (r⁻¹ • x) := hb.comp (contDiff_id.const_smul _)
  refine ⟨fun q => q + η (wrap (q - p)),
    exists_isCollarMove_push (c := 1 / 3) (hbs.smul contDiff_const) (by norm_num) (fun x => ?_)
      (fun x _ => by simp [hp, hp'2]) ((min_le_right _ _).trans_lt (by norm_num)) hsupp hp,
    ?_, fun f hf => eventually_push_eq_self hsupp ((min_le_left _ _).trans_lt (hr₁F f hf))⟩
  · have h : HasFDerivAt η ((fderiv ℝ (fun x => b (r⁻¹ • x)) x).smulRight (p' - p)) x :=
      ((hbs.differentiable (by simp)) x).hasFDerivAt.smul_const _
    have h2 : C / r * (r / (3 * C)) = 1 / 3 := by field_simp
    have h3 : ‖fderiv ℝ η x‖ ≤ 1 / 3 := by
      rw [h.fderiv, ContinuousLinearMap.norm_smulRight_apply, ← h2]
      exact mul_le_mul (norm_fderiv_rescale_le hb hbC hr x) hp'.le (norm_nonneg _) (by positivity)
    exact_mod_cast h3
  · simp [η, hbin, wrap_eq_zero_iff.2 ⟨0, 0, latticeVec_zero_zero.symm⟩]

end Manifold3.TunnelFilling
