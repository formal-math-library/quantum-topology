/-
The total framing under a change of a crossing.
-/
import Canon.Lemmas.Skein.CrossingFlipBands
import Canon.Lemmas.Skein.Framing
import Canon.Lemmas.Skein.CubeChart
import Canon.Lemmas.Skein.BallSign

/-!
# The framing integral under a change of a crossing

Let a family of bands `b` of `ℝ³` cross in a coordinate ball `φ`
(`Skein.IsCrossingAt`), and let `Ψ u` be the crossing flips of the ball.  As `u` goes from `1` to
`-1` the two pieces of bands of the crossing pass through each other, at `u = 0`.  If the two
pieces lie on different bands, the two edges of every band stay disjoint, and the framing integral
does not change.  If they lie on the same band, the edge `t = 1` of this band meets its edge
`t = -1` twice, and by the jump formula for the Gauss linking integral the framing integral
changes by `4π` times the sum of two signs, which depend only on the ball, on the speeds of the
two pieces and on their sides (`Skein.crossingJump`).

## Main definitions and results

* `Skein.crossingJump φ i₁ c₁ e₁ i₂ c₂ e₂`: the change of the total framing at a change of
  crossing.
* `Skein.IsCrossingAt.framingIntegral_flip`: the framing integral of the family with the
  crossing changed.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open KauffmanSphere (E3)
open Knot (coords3 coords3_injective coords3_apply)
open GaussLinking

/-- The Jacobian determinant of a map of `ℝ³` at the point with coordinates `P`, as the triple
product of the partial derivatives of its coordinate form. -/
def ballDet (φ : E3 → E3) (P : ℝ × ℝ × ℝ) : ℝ :=
  det3 (fderiv ℝ (cubeMap φ) P (1, 0, 0)) (fderiv ℝ (cubeMap φ) P (0, 1, 0))
    (fderiv ℝ (cubeMap φ) P (0, 0, 1))

/-- The Jacobian determinant of a coordinate ball of `ℝ³` does not vanish. -/
theorem IsCoordinateBall.ballDet_ne_zero {φ : E3 → E3} (hφ : IsCoordinateBall 𝓘(ℝ, E3) φ)
    (P : ℝ × ℝ × ℝ) : ballDet φ P ≠ 0 := by
  rw [ballDet, det3_fderiv_cubeMap hφ.contDiff]
  intro h0
  have hker := LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0
  exact hker (LinearMap.ker_eq_bot.2 (hφ.injective_fderiv _))

/-- The change of the total framing of a family of bands at a change of crossing in the
coordinate ball `φ`, where the pieces of the bands `i₁` and `i₂` cross with speeds `c₁`, `c₂` and
sides `e₁`, `e₂`: zero if the two bands are different, and otherwise the sum of the signs of the
two double points of the edges. -/
def crossingJump {n : ℕ} (φ : E3 → E3) (i₁ : Fin n) (c₁ e₁ : ℝ) (i₂ : Fin n) (c₂ e₂ : ℝ) : ℝ :=
  if i₁ = i₂ then
    Real.sign (c₁⁻¹ * c₂⁻¹ * ballDet φ (-e₂ / 4, e₁ / 4, 0)) +
      Real.sign (c₁⁻¹ * c₂⁻¹ * ballDet φ (e₂ / 4, -e₁ / 4, 0))
  else 0

/-- The triple product of multiples of three vectors. -/
theorem det3_smul_smul_sub (X Y Z : ℝ × ℝ × ℝ) (x y z z' : ℝ) :
    det3 (x • X) (y • Y) (z • Z - z' • Z) = x * y * (z - z') * det3 X Y Z := by
  simp only [det3, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The triple product of multiples of three vectors, the first two exchanged. -/
theorem det3_smul_smul_sub_swap (X Y Z : ℝ × ℝ × ℝ) (x y z z' : ℝ) :
    det3 (y • Y) (x • X) (z • Z - z' • Z) = x * y * (z' - z) * det3 X Y Z := by
  simp only [det3, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The hill is an even function. -/
theorem hill_neg' (x : ℝ) : hill (-x) = hill x := by
  simp [hill]

/-- A number of size `1` divided by `4` lies where the hill is positive. -/
theorem hill_div_four_pos {e : ℝ} (he : |e| = 1) : 0 < hill (e / 4) := by
  rw [hill_pos_iff, abs_div, he]
  norm_num

namespace IsCrossingAt

variable {n : ℕ} {b : Fin n → ℝ × ℝ → E3} {φ : E3 → E3} {i₁ i₂ : Fin n}
  {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} {Ψ : ℝ → E3 → E3}

/-- The piece of the upper band under the crossing flips, in coordinates. -/
theorem coords3_flip_over (h : IsCrossingAt b φ i₁ t₁ c₁ e₁ i₂ t₂ c₂ e₂)
    (hΨ : IsCrossingFlip φ Ψ) (u : ℝ) {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3)
    (hs : s ∈ Icc (-1 : ℝ) 1) (k : ℤ) :
    coords3 (Ψ u (b i₁ (t₁ + c₁ * t + k, e₁ * s))) = cubeMap φ (t, s / 4, u * hill t) := by
  rw [h.flip_over hΨ u ht hs k, crossingFlip_overStrip u (abs_le.2 hs), cubeMap, ofCoords3_apply]

/-- The piece of the lower band under the crossing flips, in coordinates. -/
theorem coords3_flip_under (h : IsCrossingAt b φ i₁ t₁ c₁ e₁ i₂ t₂ c₂ e₂)
    (hΨ : IsCrossingFlip φ Ψ) (u : ℝ) {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3)
    (hs : s ∈ Icc (-1 : ℝ) 1) (k : ℤ) :
    coords3 (Ψ u (b i₂ (t₂ + c₂ * t + k, e₂ * s))) = cubeMap φ (s / 4, t, -(u * hill t)) := by
  rw [h.flip_under hΨ u ht hs k, crossingFlip_underStrip u (abs_le.2 hs), cubeMap,
    ofCoords3_apply]

/-- The side of a piece on which an edge of the band lies. -/
theorem eq_of_eq_mul {e s a : ℝ} (he : |e| = 1) (h : a = e * s) : s = e * a := by
  have := mul_self_of_abs_eq_one he
  calc s = e * e * s := by rw [this, one_mul]
    _ = e * a := by rw [h]; ring

/-- A point of a band which lies in the ball, under the crossing flips. -/
theorem flip_apply_cases (h : IsCrossingAt b φ i₁ t₁ c₁ e₁ i₂ t₂ c₂ e₂)
    (hΨ : IsCrossingFlip φ Ψ) (u : ℝ) {i : Fin n} {τ σ : ℝ} (hσ : |σ| ≤ 1)
    (hmem : b i (τ, σ) ∈ φ '' standardBall) :
    (i = i₁ ∧ ∃ t ∈ Icc (-3 : ℝ) 3, ∃ s ∈ Icc (-1 : ℝ) 1, ∃ k : ℤ, τ = t₁ + c₁ * t + k ∧
        s = e₁ * σ ∧ Ψ u (b i (τ, σ)) = φ (crossingFlip u (overStrip (t, s)))) ∨
      (i = i₂ ∧ ∃ t ∈ Icc (-3 : ℝ) 3, ∃ s ∈ Icc (-1 : ℝ) 1, ∃ k : ℤ, τ = t₂ + c₂ * t + k ∧
        s = e₂ * σ ∧ Ψ u (b i (τ, σ)) = φ (crossingFlip u (underStrip (t, s)))) := by
  rcases h.cases hσ hmem with ⟨rfl, t, ht, s, hs, k, rfl, rfl⟩ | ⟨rfl, t, ht, s, hs, k, rfl, rfl⟩
  · exact Or.inl ⟨rfl, t, ht, s, hs, k, rfl, eq_of_eq_mul h.2.1.2 rfl, h.flip_over hΨ u ht hs k⟩
  · exact Or.inr ⟨rfl, t, ht, s, hs, k, rfl, eq_of_eq_mul h.2.2.1.2 rfl,
      h.flip_under hΨ u ht hs k⟩

/-- **The two edges of a band meet under the crossing flips only when the crossing is
pressed flat**, and then at two points: where the edge `t = 1` on the upper piece meets the
edge `t = -1` on the lower piece, and where the edge `t = 1` on the lower piece meets the edge
`t = -1` on the upper piece. -/
theorem flip_edge_eq (h : IsCrossingAt b φ i₁ t₁ c₁ e₁ i₂ t₂ c₂ e₂) (hΨ : IsCrossingFlip φ Ψ)
    {u : ℝ} (hu : |u| ≤ 1) {i : Fin n} {s t : ℝ}
    (heq : Ψ u (b i (s, 1)) = Ψ u (b i (t, -1))) :
    u = 0 ∧ i = i₁ ∧ i = i₂ ∧
      ((∃ k k' : ℤ, s = t₁ + c₁ * (-e₂ / 4) + k ∧ t = t₂ + c₂ * (e₁ / 4) + k') ∨
        (∃ k k' : ℤ, s = t₂ + c₂ * (-e₁ / 4) + k ∧ t = t₁ + c₁ * (e₂ / 4) + k')) := by
  have hb := h.1
  have he₁ := h.2.1.2
  have he₂ := h.2.2.1.2
  have hne : b i (s, 1) ≠ b i (t, -1) := fun e => by
    have := (hb.2.2.2.1 i i s 1 t (-1) (by norm_num) (by norm_num) e).2.1
    norm_num at this
  have key : ∀ P ∈ standardBall, ∀ Q ∈ standardBall,
      φ (crossingFlip u P) = φ (crossingFlip u Q) → crossingFlip u P = crossingFlip u Q :=
    fun P hP Q hQ e => hΨ.1.2.2 (crossingFlip_mem_standardBall hu hP)
      (crossingFlip_mem_standardBall hu hQ) e
  by_cases hx : b i (s, 1) ∈ φ '' standardBall
  · have hy : b i (t, -1) ∈ φ '' standardBall := by
      rw [← hΨ.mem_image_iff hu, ← heq, hΨ.mem_image_iff hu]
      exact hx
    rcases h.flip_apply_cases hΨ u (by norm_num) hx with ⟨hi, ta, hta, sa, hsa, k, hs, hσa, hA⟩ |
      ⟨hi, ta, hta, sa, hsa, k, hs, hσa, hA⟩ <;>
    rcases h.flip_apply_cases hΨ u (by norm_num) hy with
      ⟨hi', tb, htb, sb, hsb, k', ht, hσb, hB⟩ | ⟨hi', tb, htb, sb, hsb, k', ht, hσb, hB⟩
    · exfalso
      have e := key _ (overStrip_mem_standardBall ⟨hta, hsa⟩) _
        (overStrip_mem_standardBall ⟨htb, hsb⟩) (hA.symm.trans (heq.trans hB))
      rw [crossingFlip_overStrip u (abs_le.2 hsa), crossingFlip_overStrip u (abs_le.2 hsb)] at e
      have e1 := congrArg (fun v : E3 => v 1) e
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at e1
      have e2 : e₁ * 1 = e₁ * (-1) := by
        rw [← hσa, ← hσb]
        linarith
      have := ne_zero_of_abs_eq_one he₁
      have e3 : (1 : ℝ) = -1 := mul_left_cancel₀ this e2
      norm_num at e3
    · have e := key _ (overStrip_mem_standardBall ⟨hta, hsa⟩) _
        (underStrip_mem_standardBall ⟨htb, hsb⟩) (hA.symm.trans (heq.trans hB))
      rw [crossingFlip_overStrip u (abs_le.2 hsa), crossingFlip_underStrip u (abs_le.2 hsb)] at e
      have e0 := congrArg (fun v : E3 => v 0) e
      have e1 := congrArg (fun v : E3 => v 1) e
      have e2 := congrArg (fun v : E3 => v 2) e
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at e0 e1 e2
      have hta' : ta = -e₂ / 4 := by rw [e0, hσb]; ring
      have htb' : tb = e₁ / 4 := by rw [← e1, hσa]; ring
      have hh : 0 < hill ta := by
        rw [hta', show -e₂ / 4 = -(e₂ / 4) by ring, hill_neg']
        exact hill_div_four_pos he₂
      have hu0 : u = 0 := by
        have h0 : u * (hill ta + hill tb) = 0 := by linarith
        rcases mul_eq_zero.1 h0 with h0 | h0
        · exact h0
        · linarith [hill_nonneg tb]
      exact ⟨hu0, hi, hi', Or.inl ⟨k, k', by rw [hs, hta'], by rw [ht, htb']⟩⟩
    · have e := key _ (underStrip_mem_standardBall ⟨hta, hsa⟩) _
        (overStrip_mem_standardBall ⟨htb, hsb⟩) (hA.symm.trans (heq.trans hB))
      rw [crossingFlip_underStrip u (abs_le.2 hsa), crossingFlip_overStrip u (abs_le.2 hsb)] at e
      have e0 := congrArg (fun v : E3 => v 0) e
      have e1 := congrArg (fun v : E3 => v 1) e
      have e2 := congrArg (fun v : E3 => v 2) e
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at e0 e1 e2
      have hta' : ta = -e₁ / 4 := by rw [e1, hσb]; ring
      have htb' : tb = e₂ / 4 := by rw [← e0, hσa]; ring
      have hh : 0 < hill ta := by
        rw [hta', show -e₁ / 4 = -(e₁ / 4) by ring, hill_neg']
        exact hill_div_four_pos he₁
      have hu0 : u = 0 := by
        have h0 : u * (hill ta + hill tb) = 0 := by linarith
        rcases mul_eq_zero.1 h0 with h0 | h0
        · exact h0
        · linarith [hill_nonneg tb]
      exact ⟨hu0, hi', hi, Or.inr ⟨k, k', by rw [hs, hta'], by rw [ht, htb']⟩⟩
    · exfalso
      have e := key _ (underStrip_mem_standardBall ⟨hta, hsa⟩) _
        (underStrip_mem_standardBall ⟨htb, hsb⟩) (hA.symm.trans (heq.trans hB))
      rw [crossingFlip_underStrip u (abs_le.2 hsa), crossingFlip_underStrip u (abs_le.2 hsb)]
        at e
      have e1 := congrArg (fun v : E3 => v 0) e
      simp only [Matrix.cons_val_zero] at e1
      have e2 : e₂ * 1 = e₂ * (-1) := by
        rw [← hσa, ← hσb]
        linarith
      have := ne_zero_of_abs_eq_one he₂
      have e3 : (1 : ℝ) = -1 := mul_left_cancel₀ this e2
      norm_num at e3
  · have hy : b i (t, -1) ∉ φ '' standardBall := by
      rw [← hΨ.mem_image_iff hu, ← heq, hΨ.mem_image_iff hu]
      exact hx
    rw [hΨ.2.2.1 u _ hx, hΨ.2.2.1 u _ hy] at heq
    exact absurd heq hne

/-! ### Velocities at the double points -/

/-- The velocity of an edge on the piece of the upper band, pressed flat. -/
theorem hasDerivAt_flip_over (h : IsCrossingAt b φ i₁ t₁ c₁ e₁ i₂ t₂ c₂ e₂)
    (hΨ : IsCrossingFlip φ Ψ) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Ioo (-3 : ℝ) 3) (k : ℤ) :
    HasDerivAt (fun τ => coords3 (Ψ 0 (b i₁ (τ, e₁ * a))))
      (c₁⁻¹ • fderiv ℝ (cubeMap φ) (t, a / 4, 0) (1, 0, 0)) (t₁ + c₁ * t + k) := by
  have hc := h.2.1.1
  have hΦ : Differentiable ℝ (cubeMap φ) :=
    (contDiff_cubeMap hΨ.1.contDiff).differentiable (by simp)
  have hval : (t₁ + c₁ * t + k - t₁ - k) / c₁ = t := by
    field_simp
    ring
  have hev : (fun τ => coords3 (Ψ 0 (b i₁ (τ, e₁ * a)))) =ᶠ[nhds (t₁ + c₁ * t + k)]
      fun τ => cubeMap φ ((τ - t₁ - k) / c₁, a / 4, 0) := by
    have hcont : ContinuousAt (fun τ : ℝ => (τ - t₁ - k) / c₁) (t₁ + c₁ * t + k) := by fun_prop
    have hmem : ∀ᶠ τ in nhds (t₁ + c₁ * t + k), (τ - t₁ - k) / c₁ ∈ Ioo (-3 : ℝ) 3 :=
      hcont.eventually (by
        have h3 : ∀ᶠ y in nhds t, y ∈ Ioo (-3 : ℝ) 3 := isOpen_Ioo.mem_nhds ht
        simpa only [hval] using h3)
    filter_upwards [hmem] with τ hτ
    have e : τ = t₁ + c₁ * ((τ - t₁ - k) / c₁) + k := by
      field_simp
      ring
    have e2 := h.coords3_flip_over hΨ 0 (Ioo_subset_Icc_self hτ) ha k
    rw [zero_mul, ← e] at e2
    exact e2
  have hτ : HasDerivAt (fun τ : ℝ => (τ - t₁ - k) / c₁) c₁⁻¹ (t₁ + c₁ * t + k) := by
    simpa [div_eq_mul_inv] using
      (((hasDerivAt_id (t₁ + c₁ * t + k)).sub_const t₁).sub_const (k : ℝ)).div_const c₁
  have hP := hτ.prodMk ((hasDerivAt_const (t₁ + c₁ * t + k) (a / 4)).prodMk
    (hasDerivAt_const (t₁ + c₁ * t + k) (0 : ℝ)))
  have hpt : ((t, a / 4, (0 : ℝ)) : ℝ × ℝ × ℝ) = ((t₁ + c₁ * t + k - t₁ - k) / c₁, a / 4, 0) := by
    rw [hval]
  have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq (t₁ + c₁ * t + k)
    (hΦ (t, a / 4, 0)).hasFDerivAt hP hpt
  have hvalv : (c₁⁻¹, (0 : ℝ), (0 : ℝ)) = c₁⁻¹ • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by simp
  rw [hvalv, map_smul] at hcomp
  exact hcomp.congr_of_eventuallyEq hev

/-- The velocity of an edge on the piece of the lower band, pressed flat. -/
theorem hasDerivAt_flip_under (h : IsCrossingAt b φ i₁ t₁ c₁ e₁ i₂ t₂ c₂ e₂)
    (hΨ : IsCrossingFlip φ Ψ) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Ioo (-3 : ℝ) 3) (k : ℤ) :
    HasDerivAt (fun τ => coords3 (Ψ 0 (b i₂ (τ, e₂ * a))))
      (c₂⁻¹ • fderiv ℝ (cubeMap φ) (a / 4, t, 0) (0, 1, 0)) (t₂ + c₂ * t + k) := by
  have hc := h.2.2.1.1
  have hΦ : Differentiable ℝ (cubeMap φ) :=
    (contDiff_cubeMap hΨ.1.contDiff).differentiable (by simp)
  have hval : (t₂ + c₂ * t + k - t₂ - k) / c₂ = t := by
    field_simp
    ring
  have hev : (fun τ => coords3 (Ψ 0 (b i₂ (τ, e₂ * a)))) =ᶠ[nhds (t₂ + c₂ * t + k)]
      fun τ => cubeMap φ (a / 4, (τ - t₂ - k) / c₂, 0) := by
    have hcont : ContinuousAt (fun τ : ℝ => (τ - t₂ - k) / c₂) (t₂ + c₂ * t + k) := by fun_prop
    have hmem : ∀ᶠ τ in nhds (t₂ + c₂ * t + k), (τ - t₂ - k) / c₂ ∈ Ioo (-3 : ℝ) 3 :=
      hcont.eventually (by
        have h3 : ∀ᶠ y in nhds t, y ∈ Ioo (-3 : ℝ) 3 := isOpen_Ioo.mem_nhds ht
        simpa only [hval] using h3)
    filter_upwards [hmem] with τ hτ
    have e : τ = t₂ + c₂ * ((τ - t₂ - k) / c₂) + k := by
      field_simp
      ring
    have e2 := h.coords3_flip_under hΨ 0 (Ioo_subset_Icc_self hτ) ha k
    rw [zero_mul, neg_zero, ← e] at e2
    exact e2
  have hτ : HasDerivAt (fun τ : ℝ => (τ - t₂ - k) / c₂) c₂⁻¹ (t₂ + c₂ * t + k) := by
    simpa [div_eq_mul_inv] using
      (((hasDerivAt_id (t₂ + c₂ * t + k)).sub_const t₂).sub_const (k : ℝ)).div_const c₂
  have hP := (hasDerivAt_const (t₂ + c₂ * t + k) (a / 4)).prodMk
    (hτ.prodMk (hasDerivAt_const (t₂ + c₂ * t + k) (0 : ℝ)))
  have hpt : ((a / 4, t, (0 : ℝ)) : ℝ × ℝ × ℝ) = (a / 4, (t₂ + c₂ * t + k - t₂ - k) / c₂, 0) := by
    rw [hval]
  have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq (t₂ + c₂ * t + k)
    (hΦ (a / 4, t, 0)).hasFDerivAt hP hpt
  have hvalv : ((0 : ℝ), c₂⁻¹, (0 : ℝ)) = c₂⁻¹ • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by simp
  rw [hvalv, map_smul] at hcomp
  exact hcomp.congr_of_eventuallyEq hev

/-- The velocity, in the family of crossing flips, of a point of the piece of the upper
band. -/
theorem hasDerivAt_flip_over_param (h : IsCrossingAt b φ i₁ t₁ c₁ e₁ i₂ t₂ c₂ e₂)
    (hΨ : IsCrossingFlip φ Ψ) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Icc (-3 : ℝ) 3) (k : ℤ) :
    HasDerivAt (fun v => coords3 (Ψ v (b i₁ (t₁ + c₁ * t + k, e₁ * a))))
      (hill t • fderiv ℝ (cubeMap φ) (t, a / 4, 0) (0, 0, 1)) 0 := by
  have hΦ : Differentiable ℝ (cubeMap φ) :=
    (contDiff_cubeMap hΨ.1.contDiff).differentiable (by simp)
  have hfun : (fun v => coords3 (Ψ v (b i₁ (t₁ + c₁ * t + k, e₁ * a)))) =
      (cubeMap φ) ∘ fun v : ℝ => ((t, a / 4, v * hill t) : ℝ × ℝ × ℝ) :=
    funext fun v => h.coords3_flip_over hΨ v ht ha k
  have hv : HasDerivAt (fun v : ℝ => v * hill t) (hill t) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (hill t)
  have hP := (hasDerivAt_const (0 : ℝ) t).prodMk ((hasDerivAt_const (0 : ℝ) (a / 4)).prodMk hv)
  have hpt : ((t, a / 4, (0 : ℝ)) : ℝ × ℝ × ℝ) = (t, a / 4, 0 * hill t) := by simp
  have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hΦ (t, a / 4, 0)).hasFDerivAt hP hpt
  have hval : ((0 : ℝ), (0 : ℝ), hill t) = hill t • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by simp
  rw [hval, map_smul] at hcomp
  rw [hfun]
  exact hcomp

/-- The velocity, in the family of crossing flips, of a point of the piece of the lower
band. -/
theorem hasDerivAt_flip_under_param (h : IsCrossingAt b φ i₁ t₁ c₁ e₁ i₂ t₂ c₂ e₂)
    (hΨ : IsCrossingFlip φ Ψ) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Icc (-3 : ℝ) 3) (k : ℤ) :
    HasDerivAt (fun v => coords3 (Ψ v (b i₂ (t₂ + c₂ * t + k, e₂ * a))))
      ((-hill t) • fderiv ℝ (cubeMap φ) (a / 4, t, 0) (0, 0, 1)) 0 := by
  have hΦ : Differentiable ℝ (cubeMap φ) :=
    (contDiff_cubeMap hΨ.1.contDiff).differentiable (by simp)
  have hfun : (fun v => coords3 (Ψ v (b i₂ (t₂ + c₂ * t + k, e₂ * a)))) =
      (cubeMap φ) ∘ fun v : ℝ => ((a / 4, t, -(v * hill t)) : ℝ × ℝ × ℝ) :=
    funext fun v => h.coords3_flip_under hΨ v ht ha k
  have hv : HasDerivAt (fun v : ℝ => -(v * hill t)) (-hill t) 0 := by
    have h1 : HasDerivAt (fun v : ℝ => v * -hill t) (-hill t) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (-hill t)
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => by ring)
  have hP := (hasDerivAt_const (0 : ℝ) (a / 4)).prodMk ((hasDerivAt_const (0 : ℝ) t).prodMk hv)
  have hpt : ((a / 4, t, (0 : ℝ)) : ℝ × ℝ × ℝ) = (a / 4, t, -(0 * hill t)) := by simp
  have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hΦ (a / 4, t, 0)).hasFDerivAt hP hpt
  have hval : ((0 : ℝ), (0 : ℝ), -hill t) = (-hill t) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by simp
  rw [hval, map_smul] at hcomp
  rw [hfun]
  exact hcomp

/-! ### The jump of the framing integral -/

/-- The edges of the bands under the crossing flips are of class `C²` in both variables. -/
theorem contDiff_flip_edge (h : IsCrossingAt b φ i₁ t₁ c₁ e₁ i₂ t₂ c₂ e₂)
    (hΨ : IsCrossingFlip φ Ψ) (i : Fin n) (σ : ℝ) :
    ContDiff ℝ 2 fun p : ℝ × ℝ => coords3 (Ψ p.1 (b i (p.2, σ))) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => b i (p.2, σ) :=
    (h.1.contDiff i).comp (contDiff_snd.prodMk contDiff_const)
  exact (coords3.contDiff.comp (hΨ.2.1.comp (contDiff_fst.prodMk h1))).of_le ENat.LEInfty.out

/-- The edge of a band, in terms of the crossing flip with parameter `1`. -/
theorem edgeCurve_eq_flip_one (hΨ : IsCrossingFlip φ Ψ) (i : Fin n) (σ : ℝ) :
    edgeCurve b i σ = fun τ => coords3 (Ψ 1 (b i (τ, σ))) :=
  funext fun τ => by rw [hΨ.apply_one]; rfl

/-- **The framing integral of a band which does not cross itself in the ball does not change**
when the crossing is changed. -/
theorem gaussLinking_flip_of_not (h : IsCrossingAt b φ i₁ t₁ c₁ e₁ i₂ t₂ c₂ e₂)
    (hΨ : IsCrossingFlip φ Ψ) {i : Fin n} (hi : ¬(i = i₁ ∧ i = i₂)) :
    gaussLinking 1 (edgeCurve b i 1) (edgeCurve b i (-1)) -
      gaussLinking 1 (edgeCurve (fun j q => Ψ (-1) (b j q)) i 1)
        (edgeCurve (fun j q => Ψ (-1) (b j q)) i (-1)) = 0 := by
  have key := gaussLinking_jump_finset (T := 1) (a := -1) (b := 1) (x₀ := 0) (y₀ := 0)
    (c₁ := fun u τ => coords3 (Ψ u (b i (τ, 1))))
    (c₂ := fun u τ => coords3 (Ψ u (b i (τ, -1)))) one_pos (by norm_num) (by norm_num)
    (h.contDiff_flip_edge hΨ i 1) (h.contDiff_flip_edge hΨ i (-1))
    (fun u τ => by rw [h.1.2.1]) (fun u τ => by rw [h.1.2.1]) ∅ (by simp) (by simp)
    (fun u hu s t heq => absurd (h.flip_edge_eq hΨ (abs_le.2 hu) (coords3_injective heq)).2
      (fun hh => hi ⟨hh.1, hh.2.1⟩)) (by simp)
  rw [Finset.sum_empty, mul_zero] at key
  rw [edgeCurve_eq_flip_one hΨ i 1, edgeCurve_eq_flip_one hΨ i (-1)]
  exact key

/-- Multiplying by a positive number does not change the sign. -/
theorem sign_mul_pos_right (x : ℝ) {H : ℝ} (hH : 0 < H) : Real.sign (x * H) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, Real.sign_of_neg (mul_neg_of_neg_of_pos hx hH)]
  · simp
  · rw [Real.sign_of_pos hx, Real.sign_of_pos (mul_pos hx hH)]

/-- **The framing integral of a band which crosses itself in the ball** changes, when the
crossing is changed, by `4π` times the sum of the signs of the two double points of its
edges. -/
theorem gaussLinking_flip_of_eq {i : Fin n} (h : IsCrossingAt b φ i t₁ c₁ e₁ i t₂ c₂ e₂)
    (hΨ : IsCrossingFlip φ Ψ) :
    gaussLinking 1 (edgeCurve b i 1) (edgeCurve b i (-1)) -
      gaussLinking 1 (edgeCurve (fun j q => Ψ (-1) (b j q)) i 1)
        (edgeCurve (fun j q => Ψ (-1) (b j q)) i (-1)) =
      4 * Real.pi * (Real.sign (c₁⁻¹ * c₂⁻¹ * ballDet φ (-e₂ / 4, e₁ / 4, 0)) +
        Real.sign (c₁⁻¹ * c₂⁻¹ * ballDet φ (e₂ / 4, -e₁ / 4, 0))) := by
  have hb := h.1
  have hc₁ := h.2.1.1
  have he₁ := h.2.1.2
  have hc₂ := h.2.2.1.1
  have he₂ := h.2.2.1.2
  have hee₁ := mul_self_of_abs_eq_one he₁
  have hee₂ := mul_self_of_abs_eq_one he₂
  have hI₁ : e₁ ∈ Icc (-1 : ℝ) 1 := abs_le.1 he₁.le
  have hI₂ : e₂ ∈ Icc (-1 : ℝ) 1 := abs_le.1 he₂.le
  have hN₁ : -e₁ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hI₁.2], by linarith [hI₁.1]⟩
  have hN₂ : -e₂ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hI₂.2], by linarith [hI₂.1]⟩
  have hq₁ : e₁ / 4 ∈ Ioo (-3 : ℝ) 3 := ⟨by linarith [hI₁.1], by linarith [hI₁.2]⟩
  have hq₂ : e₂ / 4 ∈ Ioo (-3 : ℝ) 3 := ⟨by linarith [hI₂.1], by linarith [hI₂.2]⟩
  have hr₁ : -e₁ / 4 ∈ Ioo (-3 : ℝ) 3 := ⟨by linarith [hI₁.2], by linarith [hI₁.1]⟩
  have hr₂ : -e₂ / 4 ∈ Ioo (-3 : ℝ) 3 := ⟨by linarith [hI₂.2], by linarith [hI₂.1]⟩
  set sA : ℝ := t₁ + c₁ * (-e₂ / 4) with hsA
  set tA : ℝ := t₂ + c₂ * (e₁ / 4) with htA
  set sB : ℝ := t₂ + c₂ * (-e₁ / 4) with hsB
  set tB : ℝ := t₁ + c₁ * (e₂ / 4) with htB
  set m : ℤ := round (sA - sB) with hm
  set m' : ℤ := round (tA - tB) with hm'
  have hmle : |sA - (sB + m)| ≤ 1 / 2 := by
    have := abs_sub_round (sA - sB)
    rwa [sub_sub] at this
  have hmle' : |tA - (tB + m')| ≤ 1 / 2 := by
    have := abs_sub_round (tA - tB)
    rwa [sub_sub] at this
  -- the velocities at the first double point
  have dA1 : HasDerivAt (fun τ => coords3 (Ψ 0 (b i (τ, 1))))
      (c₁⁻¹ • fderiv ℝ (cubeMap φ) (-e₂ / 4, e₁ / 4, 0) (1, 0, 0)) sA := by
    have := h.hasDerivAt_flip_over hΨ hI₁ hr₂ 0
    rwa [hee₁, Int.cast_zero, add_zero] at this
  have dA2 : HasDerivAt (fun τ => coords3 (Ψ 0 (b i (τ, -1))))
      (c₂⁻¹ • fderiv ℝ (cubeMap φ) (-e₂ / 4, e₁ / 4, 0) (0, 1, 0)) tA := by
    have := h.hasDerivAt_flip_under hΨ hN₂ hq₁ 0
    rwa [mul_neg, hee₂, Int.cast_zero, add_zero] at this
  have dA3 : HasDerivAt (fun v => coords3 (Ψ v (b i (sA, 1))))
      (hill (-e₂ / 4) • fderiv ℝ (cubeMap φ) (-e₂ / 4, e₁ / 4, 0) (0, 0, 1)) 0 := by
    have := h.hasDerivAt_flip_over_param hΨ hI₁ (Ioo_subset_Icc_self hr₂) 0
    rwa [hee₁, Int.cast_zero, add_zero] at this
  have dA4 : HasDerivAt (fun v => coords3 (Ψ v (b i (tA, -1))))
      ((-hill (e₁ / 4)) • fderiv ℝ (cubeMap φ) (-e₂ / 4, e₁ / 4, 0) (0, 0, 1)) 0 := by
    have := h.hasDerivAt_flip_under_param hΨ hN₂ (Ioo_subset_Icc_self hq₁) 0
    rwa [mul_neg, hee₂, Int.cast_zero, add_zero] at this
  -- the velocities at the second double point
  have dB1 : HasDerivAt (fun τ => coords3 (Ψ 0 (b i (τ, 1))))
      (c₂⁻¹ • fderiv ℝ (cubeMap φ) (e₂ / 4, -e₁ / 4, 0) (0, 1, 0)) (sB + m) := by
    have := h.hasDerivAt_flip_under hΨ hI₂ hr₁ m
    rwa [hee₂] at this
  have dB2 : HasDerivAt (fun τ => coords3 (Ψ 0 (b i (τ, -1))))
      (c₁⁻¹ • fderiv ℝ (cubeMap φ) (e₂ / 4, -e₁ / 4, 0) (1, 0, 0)) (tB + m') := by
    have := h.hasDerivAt_flip_over hΨ hN₁ hq₂ m'
    rwa [mul_neg, hee₁] at this
  have dB3 : HasDerivAt (fun v => coords3 (Ψ v (b i (sB + m, 1))))
      ((-hill (-e₁ / 4)) • fderiv ℝ (cubeMap φ) (e₂ / 4, -e₁ / 4, 0) (0, 0, 1)) 0 := by
    have := h.hasDerivAt_flip_under_param hΨ hI₂ (Ioo_subset_Icc_self hr₁) m
    rwa [hee₂] at this
  have dB4 : HasDerivAt (fun v => coords3 (Ψ v (b i (tB + m', -1))))
      (hill (e₂ / 4) • fderiv ℝ (cubeMap φ) (e₂ / 4, -e₁ / 4, 0) (0, 0, 1)) 0 := by
    have := h.hasDerivAt_flip_over_param hΨ hN₁ (Ioo_subset_Icc_self hq₂) m'
    rwa [mul_neg, hee₁] at this
  have hH₁ : 0 < hill (e₁ / 4) := hill_div_four_pos he₁
  have hH₂ : 0 < hill (e₂ / 4) := hill_div_four_pos he₂
  have hn₁ : hill (-e₁ / 4) = hill (e₁ / 4) := by
    rw [show -e₁ / 4 = -(e₁ / 4) by ring, hill_neg']
  have hn₂ : hill (-e₂ / 4) = hill (e₂ / 4) := by
    rw [show -e₂ / 4 = -(e₂ / 4) by ring, hill_neg']
  have detA : det3 (deriv (fun τ => coords3 (Ψ 0 (b i (τ, 1)))) sA)
      (deriv (fun τ => coords3 (Ψ 0 (b i (τ, -1)))) tA)
      (deriv (fun v => coords3 (Ψ v (b i (sA, 1)))) 0 -
        deriv (fun v => coords3 (Ψ v (b i (tA, -1)))) 0) =
      c₁⁻¹ * c₂⁻¹ * ballDet φ (-e₂ / 4, e₁ / 4, 0) * (hill (e₁ / 4) + hill (e₂ / 4)) := by
    rw [dA1.deriv, dA2.deriv, dA3.deriv, dA4.deriv, det3_smul_smul_sub, hn₂, ballDet]
    ring
  have detB : det3 (deriv (fun τ => coords3 (Ψ 0 (b i (τ, 1)))) (sB + m))
      (deriv (fun τ => coords3 (Ψ 0 (b i (τ, -1)))) (tB + m'))
      (deriv (fun v => coords3 (Ψ v (b i (sB + m, 1)))) 0 -
        deriv (fun v => coords3 (Ψ v (b i (tB + m', -1)))) 0) =
      c₁⁻¹ * c₂⁻¹ * ballDet φ (e₂ / 4, -e₁ / 4, 0) * (hill (e₁ / 4) + hill (e₂ / 4)) := by
    rw [dB1.deriv, dB2.deriv, dB3.deriv, dB4.deriv, det3_smul_smul_sub_swap, hn₁, ballDet]
    ring
  have hHpos : 0 < hill (e₁ / 4) + hill (e₂ / 4) := add_pos hH₁ hH₂
  have hcc : c₁⁻¹ * c₂⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero hc₁) (inv_ne_zero hc₂)
  -- the two double points are different
  have hAB : ((sA, tA) : ℝ × ℝ) ≠ (sB + m, tB + m') := by
    intro hEq
    have hs : sA = sB + m := congrArg Prod.fst hEq
    have e1 := h.2.2.2.1 (-e₂ / 4) (Ioo_subset_Icc_self hr₂) e₁ hI₁
    have e2 := h.2.2.2.2.1 (-e₁ / 4) (Ioo_subset_Icc_self hr₁) e₂ hI₂
    rw [hee₁, ← hsA, hs, hb.apply_add_int] at e1
    rw [hee₂, ← hsB] at e2
    have e3 := hΨ.1.2.2 (overStrip_mem_standardBall ⟨Ioo_subset_Icc_self hr₂, hI₁⟩)
      (underStrip_mem_standardBall ⟨Ioo_subset_Icc_self hr₁, hI₂⟩) (e1.symm.trans e2)
    exact overStrip_ne_underStrip (p := (-e₂ / 4, e₁)) (q := (-e₁ / 4, e₂)) hI₁ e3
  have key := gaussLinking_jump_finset (T := 1) (a := -1) (b := 1)
    (x₀ := min sA (sB + m) - 1 / 4) (y₀ := min tA (tB + m') - 1 / 4)
    (c₁ := fun u τ => coords3 (Ψ u (b i (τ, 1))))
    (c₂ := fun u τ => coords3 (Ψ u (b i (τ, -1)))) one_pos (by norm_num) (by norm_num)
    (h.contDiff_flip_edge hΨ i 1) (h.contDiff_flip_edge hΨ i (-1))
    (fun u τ => by rw [hb.2.1]) (fun u τ => by rw [hb.2.1]) {(sA, tA), (sB + m, tB + m')}
    (by
      have a1 := abs_le.1 hmle
      have a2 := abs_le.1 hmle'
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · constructor
        · rcases le_total sA (sB + m) with hle | hle
          · rw [min_eq_left hle]
            constructor <;> linarith
          · rw [min_eq_right hle]
            constructor <;> linarith [a1.1, a1.2]
        · rcases le_total tA (tB + m') with hle | hle
          · rw [min_eq_left hle]
            constructor <;> linarith
          · rw [min_eq_right hle]
            constructor <;> linarith [a2.1, a2.2]
      · rw [Finset.mem_singleton.1 hp]
        constructor
        · rcases le_total sA (sB + m) with hle | hle
          · rw [min_eq_left hle]
            constructor <;> linarith [a1.1, a1.2]
          · rw [min_eq_right hle]
            constructor <;> linarith
        · rcases le_total tA (tB + m') with hle | hle
          · rw [min_eq_left hle]
            constructor <;> linarith [a2.1, a2.2]
          · rw [min_eq_right hle]
            constructor <;> linarith)
    (by
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · have x1 := h.coords3_flip_over hΨ 0 (Ioo_subset_Icc_self hr₂) hI₁ 0
        have x2 := h.coords3_flip_under hΨ 0 (Ioo_subset_Icc_self hq₁) hN₂ 0
        rw [hee₁, Int.cast_zero, add_zero, zero_mul] at x1
        rw [mul_neg, hee₂, Int.cast_zero, add_zero, zero_mul, neg_zero] at x2
        exact x1.trans x2.symm
      · rw [Finset.mem_singleton.1 hp]
        have x1 := h.coords3_flip_under hΨ 0 (Ioo_subset_Icc_self hr₁) hI₂ m
        have x2 := h.coords3_flip_over hΨ 0 (Ioo_subset_Icc_self hq₂) hN₁ m'
        rw [hee₂, zero_mul, neg_zero] at x1
        rw [mul_neg, hee₁, zero_mul] at x2
        exact x1.trans x2.symm)
    (by
      intro u hu s t heq
      obtain ⟨hu0, -, -, hcase⟩ := h.flip_edge_eq hΨ (abs_le.2 hu) (coords3_injective heq)
      refine ⟨hu0, ?_⟩
      rcases hcase with ⟨k, k', hs, ht⟩ | ⟨k, k', hs, ht⟩
      · exact ⟨(sA, tA), Finset.mem_insert_self _ _, ⟨k, by rw [hs, mul_one]⟩,
          ⟨k', by rw [ht, mul_one]⟩⟩
      · exact ⟨(sB + m, tB + m'), Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          ⟨k - m, by rw [hs]; push_cast; ring⟩, ⟨k' - m', by rw [ht]; push_cast; ring⟩⟩)
    (by
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · rw [detA]
        exact mul_ne_zero (mul_ne_zero hcc (hΨ.1.ballDet_ne_zero _)) hHpos.ne'
      · rw [Finset.mem_singleton.1 hp, detB]
        exact mul_ne_zero (mul_ne_zero hcc (hΨ.1.ballDet_ne_zero _)) hHpos.ne')
  rw [Finset.sum_pair hAB, detA, detB, sign_mul_pos_right _ hHpos, sign_mul_pos_right _ hHpos]
    at key
  rw [edgeCurve_eq_flip_one hΨ i 1, edgeCurve_eq_flip_one hΨ i (-1)]
  exact key

/-- **The framing integral under a change of crossing.**  Changing the crossing of a family of
bands in a coordinate ball changes its framing integral by `4π` times the jump of the
crossing. -/
theorem framingIntegral_flip (h : IsCrossingAt b φ i₁ t₁ c₁ e₁ i₂ t₂ c₂ e₂)
    (hΨ : IsCrossingFlip φ Ψ) :
    framingIntegral b - framingIntegral (fun j q => Ψ (-1) (b j q)) =
      4 * Real.pi * crossingJump φ i₁ c₁ e₁ i₂ c₂ e₂ := by
  unfold framingIntegral crossingJump
  rw [← Finset.sum_sub_distrib]
  by_cases hi : i₁ = i₂
  · subst hi
    rw [if_pos rfl]
    have hterm : ∀ i, gaussLinking 1 (edgeCurve b i 1) (edgeCurve b i (-1)) -
        gaussLinking 1 (edgeCurve (fun j q => Ψ (-1) (b j q)) i 1)
          (edgeCurve (fun j q => Ψ (-1) (b j q)) i (-1)) =
        if i = i₁ then 4 * Real.pi *
          (Real.sign (c₁⁻¹ * c₂⁻¹ * ballDet φ (-e₂ / 4, e₁ / 4, 0)) +
            Real.sign (c₁⁻¹ * c₂⁻¹ * ballDet φ (e₂ / 4, -e₁ / 4, 0))) else 0 := fun i => by
      by_cases hii : i = i₁
      · subst hii
        rw [if_pos rfl]
        exact h.gaussLinking_flip_of_eq hΨ
      · rw [if_neg hii]
        exact h.gaussLinking_flip_of_not hΨ (fun hh => hii hh.1)
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_ite_eq' Finset.univ i₁,
      if_pos (Finset.mem_univ _)]
  · rw [if_neg hi, mul_zero]
    exact Finset.sum_eq_zero fun i _ =>
      h.gaussLinking_flip_of_not hΨ (fun hh => hi (hh.1.symm.trans hh.2))

/-- **The total framing under a change of crossing.**  If a framed link of `ℝ³` is swept out
by a family of bands which crosses in a coordinate ball, and a second framed link is the first
with the crossing replaced by the crossing with the other strand on top, then the total framing
of the first exceeds that of the second by the jump of the crossing. -/
theorem framing_sub (h : IsCrossingAt b φ i₁ t₁ c₁ e₁ i₂ t₂ c₂ e₂) (hΨ : IsCrossingFlip φ Ψ)
    {L L' : FramedLink 𝓘(ℝ, E3) E3} (hL : (L : Set E3) = bandSet b)
    (hL' : (L' : Set E3) = (bandSet b \ φ '' standardBall) ∪
      φ '' (oppositeCrossingTangle ∩ standardBall)) :
    ((L.framing : ℤ) : ℝ) - L'.framing = crossingJump φ i₁ c₁ e₁ i₂ c₂ e₂ := by
  have e1 := L.framingIntegral_eq h.1 hL
  have e2 := L'.framingIntegral_eq (h.isBandFamily_flip hΨ) (hL'.trans (h.bandSet_flip hΨ).symm)
  have e3 := h.framingIntegral_flip hΨ
  rw [e1, e2] at e3
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  apply mul_left_cancel₀ hpi
  linarith

end IsCrossingAt

end Skein
