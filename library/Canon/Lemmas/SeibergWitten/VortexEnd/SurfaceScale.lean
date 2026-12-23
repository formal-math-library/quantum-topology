/-
The local scale of large perturbations along the field of a surface.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CoreSheets
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceStart
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeDifference
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeSize
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldSize
import Canon.Lemmas.SeibergWitten.VortexSurface.LocalScale
import Canon.Lemmas.SeibergWitten.ZeroLine.SectionBounds
import Canon.Lemmas.SeibergWitten.ZeroLine.VacuumPair

/-!
# The local scale of large perturbations

A large perturbation is a multiple `ρ ^ 2` of a field with lines of zeros. Off these lines its local
scale is comparable with `ρ`, and near them with the square root of the size of the field. The
spinor of an approximate solution is at most as large as this scale.

## Main results

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_localScale_le`: the local scale.
* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_norm_spinor_le`: the spinor.
-/

open Complex Filter Manifold MonopoleFloer Polynomial FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexEnd

/-- Numbers with comparable fourth powers are comparable. -/
private theorem le_mul_of_pow_four_le {a b K : ℝ} (hb : 0 ≤ b) (hK : 1 ≤ K)
    (h : a ^ 4 ≤ K * b ^ 4) : a ≤ K * b := by
  have hK0 := zero_le_one.trans hK
  refine le_of_pow_le_pow_left₀ four_ne_zero (by positivity) (h.trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hK four_ne_zero) (by positivity)

/-- The local scale of a perturbation near `b F`. -/
private theorem localScale_pow_four_bounds {Y : Type*} {w : ℝ → Y → Fin 3 → ℝ} {ρ b t : ℝ} {y : Y}
    {F : Fin 3 → ℝ} (hρ : 3 ≤ ρ) (h : ‖w t y - b • F‖ ≤ 1) :
    b ^ 2 * (F ⬝ᵥ F) ≤ 2 * localScale w (ρ ^ 2) t y ^ 4 ∧
      localScale w (ρ ^ 2) t y ^ 4 ≤ 2 * b ^ 2 * (F ⬝ᵥ F) + 2 * (ρ ^ 2) ^ (4 / 3 : ℝ) := by
  rw [localScale_pow_four (sq_nonneg ρ)]
  have h1 : 9 ≤ (ρ ^ 2) ^ (4 / 3 : ℝ) := by
    have h2 := Real.rpow_le_rpow_of_exponent_le (by nlinarith : 1 ≤ ρ ^ 2)
      (by norm_num : (1 : ℝ) ≤ 4 / 3)
    rw [Real.rpow_one] at h2
    nlinarith
  have h2 (i : Fin 3) : (w t y i - b * F i) ^ 2 ≤ 1 := by
    have h3 := (norm_le_pi_norm (w t y - b • F) i).trans h
    rw [Real.norm_eq_abs] at h3
    exact (sq_le_one_iff_abs_le_one _).2 h3
  simp only [dotProduct, Fin.sum_univ_three]
  constructor <;> linarith [h2 0, h2 1, h2 2, sq_nonneg (2 * w t y 0 - b * F 0),
    sq_nonneg (2 * w t y 1 - b * F 1), sq_nonneg (2 * w t y 2 - b * F 2),
    sq_nonneg (w t y 0 - 2 * (b * F 0)), sq_nonneg (w t y 1 - 2 * (b * F 1)),
    sq_nonneg (w t y 2 - 2 * (b * F 2))]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The length of a field near a line of zeros. -/
private theorem dotProduct_field_bounds {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D : Set (ℝ × ℂ)}
    {f : ℝ × ℂ → Y} {μ : ℂ} {c : ℝ → ℝ} {F : Y → Fin 3 → ℝ}
    (h : IsFlatLine he u v m n w D f μ c F) {p : ℝ × ℂ} (hp : p ∈ D) (hc : |deriv c p.1| ≤ ‖μ‖) :
    let a := |c p.1| + ‖μ‖ * ‖p.2‖
    a ^ 2 ≤ 2 * (F (f p) ⬝ᵥ F (f p)) ∧ F (f p) ⬝ᵥ F (f p) ≤ 9 * a ^ 2 := by
  have h1 : F (f p) ⬝ᵥ F (f p) = c p.1 ^ 2 + 4 * ‖acrossField c μ p‖ ^ 2 := by
    have h2 := h.isFlatRegion.dotProduct_line
    have h3 := h.isFlatRegion.dotProduct_plane
    have h4 := h.isFlatRegion.dotProduct_eq_zero
    have h4' : m ⬝ᵥ v = 0 := by rw [dotProduct_comm, h4]
    have h5 : (v ⨯₃ m) ⬝ᵥ (v ⨯₃ m) = 1 := by
      rw [cross_dot_cross, h2, h3, h4, h4']
      norm_num
    have h6 : (v ⨯₃ m) ⬝ᵥ v = 0 := by rw [dotProduct_comm, dot_self_cross]
    have h7 : (v ⨯₃ m) ⬝ᵥ m = 0 := by rw [dotProduct_comm, dot_cross_self]
    rw [h.field_apply p hp]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h2, h3, h4, h4',
      h5, h6, h7, dot_self_cross, dot_cross_self, smul_eq_mul]
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp
    ring
  have h2 : ‖I / 2 * (deriv c p.1 * p.2.re : ℝ)‖ ≤ ‖μ‖ * ‖p.2‖ / 2 := by
    rw [norm_mul, norm_div, norm_I, Complex.norm_ofNat, norm_real, norm_mul, Real.norm_eq_abs,
      Real.norm_eq_abs]
    linarith [mul_le_mul hc (abs_re_le_norm p.2) (abs_nonneg _) (norm_nonneg μ)]
  have h3 : ‖μ * conj p.2‖ = ‖μ‖ * ‖p.2‖ := by rw [norm_mul, norm_conj]
  have h4 := norm_sub_le_norm_add (μ * conj p.2) (I / 2 * (deriv c p.1 * p.2.re : ℝ))
  have h5 : ‖acrossField c μ p‖ ≤ _ := norm_add_le _ _
  change _ ≤ ‖acrossField c μ p‖ at h4
  rw [h3] at h4 h5
  have h6 : 0 ≤ ‖μ‖ * ‖p.2‖ := by positivity
  have h7 := abs_nonneg (c p.1)
  have h8 := pow_le_pow_left₀ h6 (by linarith : ‖μ‖ * ‖p.2‖ ≤ 2 * ‖acrossField c μ p‖) 2
  have h9 := pow_le_pow_left₀ (norm_nonneg (acrossField c μ p))
    (by linarith : _ ≤ 3 / 2 * (‖μ‖ * ‖p.2‖)) 2
  rw [h1, ← sq_abs (c p.1)]
  constructor
  · linarith [sq_nonneg (|c p.1| - ‖μ‖ * ‖p.2‖)]
  · linarith [mul_nonneg h7 h6, sq_nonneg |c p.1|]

/-- The spinor in a tube. -/
theorem IsNearTubeField.norm_spinor_le {T : LinearTube e} {κ ν ρ δ K : ℝ} {R : Set (ℝ × ℝ × ℂ)}
    {P : ℂ → ℂ[X]} {g : ℂ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {v b₀ : Y → Fin 3 → ℝ}
    (hT : T.IsAdapted he u v b₀) (h : IsNearTubeField he u T κ ν ρ δ K R P g A φ) (hκ : 0 < κ)
    (hρ : 0 ≤ ρ) {s : ℝ} {p : ℝ × ℂ} (hp : (s, p) ∈ R) (hpT : ‖p.2‖ < T.radius)
    (hP : (P ⟨s, p.1⟩).Monic) (hg : ∀ w, g ⟨s, p.1⟩ w - potential κ (P ⟨s, p.1⟩) w ≤ 1) :
    ‖φ s (T p)‖ ≤ √(2 * κ) * Real.exp 1 * ρ + δ := by
  obtain ⟨k, θ, -, -, -, -, h⟩ := h
  have h1 := (norm_sub_norm_le _ _).trans (h s p hp).2
  rw [hT.direction_eq p hpT] at h1
  have h2 : ‖spinorSMul ![-1, 0, 0] (exp (θ s (T p) * I)) (tubeSpinor κ ν k ρ P g s p)‖ =
      ‖tubeSpinor κ ν k ρ P g s p‖ := by
    rw [tubeSpinor, smul_orbitSpinor, spinorSMul_orbitSpinor, norm_orbitSpinor, norm_orbitSpinor,
      norm_mul, norm_exp_ofReal_mul_I, one_mul]
  rw [h2] at h1
  linarith [norm_tubeSpinor_le (k := k) hκ hρ (rfl : flatPoint ν ρ s p = (⟨s, p.1⟩, _)) hP (hg _)]

section Scale

variable {J : Type*} [Finite J] {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
  {ι : Type*} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}
  (h : N.HasSurface v μ T k m m' ν V Z a a' σ₀) (hN : N.IsSlow 1) {κ : ℝ} (hκ : 0 < κ)

include h hN hκ

/-- **The local scale** of a large perturbation along the field of a surface. -/
theorem StillSet.HasSurface.exists_localScale_le (hu0 : ∀ x, u x ≠ 0) : ∃ K ρ₀ : ℝ, 1 ≤ K ∧
    ∀ (ρ : ℝ) (w : ℝ → Y → Fin 3 → ℝ), ρ₀ ≤ ρ → N.IsPerturbation v μ κ ρ 1 0 w →
      (∀ t y, localScale w (ρ ^ 2) t y ≤ K * ρ) ∧
      (∀ t y, y ∈ N.core ∨ y ∉ interior N.carrier → ρ ≤ K * localScale w (ρ ^ 2) t y) ∧
      ∀ j t, ∀ p ∈ closure (N.chart j).region,
        let s := √(fieldSize (ρ ^ 2 * (N.chart j).length p.1) (ρ ^ 2 * (N.chart j).rate) p.2)
        let l := localScale w (ρ ^ 2) t ((N.chart j).toFun p)
        l ≤ K * s ∧ s ≤ K * l := by
  have hsub : N.carrier ⊆ N.domain := N.carrier_subset.trans (union_subset_union interior_subset
    (iUnion_mono fun j => image_mono subset_closure))
  -- the field on the core
  obtain ⟨c, M, hc, hM⟩ : ∃ c M, 0 < c ∧ ∀ y ∈ N.core,
      c ≤ N.field y ⬝ᵥ N.field y ∧ N.field y ⬝ᵥ N.field y ≤ M := by
    have h1 : ContinuousOn (fun y => N.field y ⬝ᵥ N.field y) N.core := fun y hy =>
      ((continuous_id.dotProduct continuous_id).continuousAt.comp
        (N.eventually_vacuum.self_of_nhdsSet y hy).1.continuousAt).continuousWithinAt
    obtain ⟨c, hc, h2⟩ := N.isCompact_core.exists_forall_le' h1 (a := 0) fun y hy => by
      obtain ⟨-, -, h3, h4⟩ := N.eventually_vacuum.self_of_nhdsSet y hy
      refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) fun h5 => ?_
      have h6 := imQ_mul_self_of_dotProduct_self (dotProduct_direction_self he u (hu0 y))
      have h7 : imQ (0 : Fin 3 → ℝ) = 0 := by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      rw [dotProduct_self_eq_zero.1 h5.symm, h7] at h4
      rcases mul_eq_zero.1 h4 with h4 | h4
      · rw [(mul_eq_zero.1 h4).resolve_left h3, zero_mul] at h6
        exact absurd h6 (by norm_num)
      · exact h3 (star_eq_zero.1 h4)
    obtain ⟨M, h3⟩ := N.isCompact_core.exists_bound_of_continuousOn h1
    exact ⟨c, M, hc, fun y hy => ⟨h2 y hy, (le_abs_self _).trans (h3 y hy)⟩⟩
  -- the field in the coordinates
  have hj {j : J} {p : ℝ × ℂ} (hp : p ∈ closure (N.chart j).region) :=
    dotProduct_field_bounds (N.chart j).isFlatLine ((N.chart j).closure_subset hp)
      (((hN j).1 p.1).trans_eq (one_mul _))
  have h1 (j : J) : ∃ M, ∀ p ∈ closure (N.chart j).region,
      N.field ((N.chart j).toFun p) ⬝ᵥ N.field ((N.chart j).toFun p) ≤ M := by
    have h2 := (N.chart j).isFlatLine.contDiff.continuous
    obtain ⟨M, h3⟩ := (N.chart j).isCompact_closure.exists_bound_of_continuousOn
      (f := fun p => 9 * (|(N.chart j).length p.1| + ‖(N.chart j).rate‖ * ‖p.2‖) ^ 2) (by fun_prop)
    exact ⟨M, fun p hp => (hj hp).2.trans ((le_abs_self _).trans (h3 p hp))⟩
  choose M' hM' using h1
  obtain ⟨c', hc', hμ⟩ := h.exists_pos
  obtain ⟨B, hB⟩ := h.isSteady_length.exists_norm_le []
  obtain ⟨M₀, ⟨h1, h2⟩, h3⟩ := (((eventually_ge_atTop M).and (eventually_ge_atTop (B ^ 2))).and
    (eventually_all.2 fun j => eventually_ge_atTop (M' j))).exists
  -- the perturbation
  have h4 {ρ : ℝ} {w : ℝ → Y → Fin 3 → ℝ} (hw : N.IsPerturbation v μ κ ρ 1 0 w) (t : ℝ) (y : Y) :
      ∃ F : Fin 3 → ℝ, ‖w t y - (2 * κ * ρ ^ 2) • F‖ ≤ 1 ∧ F ⬝ᵥ F ≤ M₀ ∧
        (y ∈ N.core ∨ y ∉ interior N.carrier → min c (c' ^ 2) ≤ F ⬝ᵥ F) := by
    by_cases hy : y ∈ interior N.carrier
    · refine ⟨N.field y, hw.norm_sub_field_le t y (hsub (interior_subset hy)), ?_⟩
      by_cases hyc : y ∈ N.core
      · exact ⟨(hM y hyc).2.trans h1, fun _ => (min_le_left _ _).trans (hM y hyc).1⟩
      · refine ⟨?_, fun h => absurd h (by tauto)⟩
        obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 ((hsub (interior_subset hy)).resolve_left hyc)
        exact (hM' j p hp).trans (h3 j)
    · have h5 : (μ t y • v t y) ⬝ᵥ (μ t y • v t y) = μ t y ^ 2 := by
        rw [smul_dotProduct, dotProduct_smul, h.dotProduct_self, smul_eq_mul, smul_eq_mul, mul_one,
          sq]
      refine ⟨μ t y • v t y, ?_, ?_, fun _ => ?_⟩
      · have h6 := hw.norm_sub_le t y hy
        rwa [Pi.zero_apply, sub_zero, mul_smul] at h6
      · rw [h5, ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hB t y) 2).trans h2
      · rw [h5]
        exact (min_le_right _ _).trans (pow_le_pow_left₀ hc'.le (hμ t y) 2)
  have hc₀ : 0 < min c (c' ^ 2) := lt_min hc (by positivity)
  set c₀ := min c (c' ^ 2)
  have h5 : ∀ᶠ K in atTop, ∀ j : J, 72 * κ ^ 2 + 2 / (‖(N.chart j).rate‖ ^ (2 / 3 : ℝ)) ^ 2 ≤ K ∧
      2 / κ ^ 2 + 2 * (‖(N.chart j).rate‖ ^ (2 / 3 : ℝ)) ^ 2 ≤ K :=
    eventually_all.2 fun j => (eventually_ge_atTop _).and (eventually_ge_atTop _)
  obtain ⟨K, ⟨⟨h5, h6⟩, h7⟩, hK⟩ := (((h5.and (eventually_ge_atTop (8 * κ ^ 2 * M₀ + 2))).and
    (eventually_ge_atTop (1 / (2 * κ ^ 2 * c₀)))).and (eventually_ge_atTop 1)).exists
  refine ⟨K, 3, hK, fun ρ w hρ hw => ?_⟩
  have hρ0 : 0 < ρ := three_pos.trans_le hρ
  have hl (t : ℝ) (y : Y) : 0 < localScale w (ρ ^ 2) t y := localScale_pos (by positivity)
  have hq : (ρ ^ 2) ^ (4 / 3 : ℝ) ≤ ρ ^ 4 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by nlinarith : 1 ≤ ρ ^ 2)
      (by norm_num : (4 / 3 : ℝ) ≤ 2)).trans_eq ?_
    rw [Real.rpow_two]
    ring
  refine ⟨fun t y => ?_, fun t y hy => ?_, fun j t p hp => ?_⟩
  · obtain ⟨F, h8, h9, -⟩ := h4 hw t y
    have h10 := (localScale_pow_four_bounds hρ h8).2
    refine le_mul_of_pow_four_le hρ0.le hK (h10.trans ?_)
    have h11 := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ 8 * κ ^ 2 * ρ ^ 4)
    have h12 := mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ ρ ^ 4)
    linarith
  · obtain ⟨F, h8, -, h9⟩ := h4 hw t y
    have h10 := (localScale_pow_four_bounds hρ h8).1
    refine le_mul_of_pow_four_le (hl t y).le hK ?_
    have h11 := mul_le_mul_of_nonneg_left (h9 hy) (by positivity : 0 ≤ (2 * κ * ρ ^ 2) ^ 2)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h7 (by positivity))
    rw [one_div, le_inv_mul_iff₀ (by positivity)]
    linarith
  · have h8 := (hw.norm_sub_field_le t _ (.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ hp⟩)))
    obtain ⟨h9, h10⟩ := localScale_pow_four_bounds hρ h8
    obtain ⟨h11, h12⟩ := hj hp
    obtain ⟨h13, h14⟩ := h5 j
    set l := localScale w (ρ ^ 2) t ((N.chart j).toFun p)
    set n := ‖(N.chart j).rate‖ ^ (2 / 3 : ℝ)
    set a := |(N.chart j).length p.1| + ‖(N.chart j).rate‖ * ‖p.2‖
    set F := N.field ((N.chart j).toFun p) ⬝ᵥ N.field ((N.chart j).toFun p)
    intro s l'
    have h15 : s ^ 4 = (ρ ^ 2 * a + (ρ ^ 2) ^ (2 / 3 : ℝ) * n) ^ 2 := by
      have h16 : ‖(ρ : ℂ) ^ 2 * (N.chart j).rate‖ = ρ ^ 2 * ‖(N.chart j).rate‖ := by
        rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hρ0.le]
      have h17 : fieldSize (ρ ^ 2 * (N.chart j).length p.1) (ρ ^ 2 * (N.chart j).rate) p.2 =
          ρ ^ 2 * a + (ρ ^ 2) ^ (2 / 3 : ℝ) * n := by
        rw [fieldSize, h16, Real.mul_rpow (by positivity) (norm_nonneg _), abs_mul,
          abs_of_pos (by positivity : 0 < ρ ^ 2)]
        ring
      rw [← h17, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt]
      rw [h17]
      positivity
    have h16 : (ρ ^ 2) ^ (4 / 3 : ℝ) = ((ρ ^ 2) ^ (2 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast ((ρ ^ 2) ^ (2 / 3 : ℝ)), ← Real.rpow_mul (by positivity)]
      norm_num
    have hn : 0 < n := Real.rpow_pos_of_pos (norm_pos_iff.2 (N.chart j).isFlatLine.rate_ne_zero) _
    have ha : 0 ≤ a := by positivity
    have h17 : (ρ ^ 2) ^ (4 / 3 : ℝ) ≤ l ^ 4 := by
      rw [localScale_pow_four (sq_nonneg ρ)]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    rw [h16] at h10 h17
    set r := (ρ ^ 2) ^ (2 / 3 : ℝ)
    have hr : 0 ≤ r := by positivity
    constructor
    · refine le_mul_of_pow_four_le (Real.sqrt_nonneg _) hK ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h13 (by positivity))
      rw [h15, add_mul]
      have h18 : (ρ ^ 2 * a) ^ 2 ≤ (ρ ^ 2 * a + r * n) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) 2
      have h19 : (r * n) ^ 2 ≤ (ρ ^ 2 * a + r * n) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (by positivity)) 2
      have h20 := mul_le_mul_of_nonneg_left h18 (by positivity : 0 ≤ 72 * κ ^ 2)
      have h21 := mul_le_mul_of_nonneg_left h19 (by positivity : 0 ≤ 2 / n ^ 2)
      have h22 : 2 / n ^ 2 * (r * n) ^ 2 = 2 * r ^ 2 := by field_simp
      have h23 := mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ 8 * κ ^ 2 * ρ ^ 4)
      linarith
    · refine le_mul_of_pow_four_le (hl t _).le hK ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h14 (by positivity))
      rw [h15, add_mul]
      have h18 := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ 1 / κ ^ 2)
      have h19 : 1 / κ ^ 2 * ((2 * κ * ρ ^ 2) ^ 2 * F) = 4 * ρ ^ 4 * F := by
        field_simp
        ring
      have h20 := mul_le_mul_of_nonneg_left h11 (by positivity : 0 ≤ 2 * ρ ^ 4)
      have h21 := mul_le_mul_of_nonneg_left h17 (by positivity : 0 ≤ 2 * n ^ 2)
      have h22 : 1 / κ ^ 2 * (2 * l ^ 4) = 2 / κ ^ 2 * l ^ 4 := by ring
      linarith [sq_nonneg (ρ ^ 2 * a - r * n)]

omit hN [Finite J] in
/-- The spinor of the start off the coordinates. -/
private theorem exists_norm_spinor_le_mul [CompactSpace Y] {f : ℂ → ℝ} (hf : IsProfile κ f)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {S l r ε ε' K : ℝ} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} (hl : 0 < l)
    (hr : ∀ i, 2 * r ≤ (T i).radius) (hσ : IsNormalSection he u v Ω σ P B) (hε' : ε' ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]), 1 ≤ ρ →
      IsSurfaceStart N v μ T k m m' ν κ ρ S l r 1 ε ε' K f σ P B a a' A φ →
      ∀ t y, y ∈ N.core ∨ y ∉ interior N.carrier → ‖φ t y‖ ≤ C * ρ := by
  obtain ⟨M, hM⟩ := N.isCompact_core.exists_bound_of_continuousOn (f := N.vacuum) fun y hy =>
    (N.eventually_vacuum.self_of_nhdsSet y hy).2.1.continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hσ.exists_norm_vortex_le (contMDiff_direction he u hu hu0)
    (fun y => dotProduct_direction_self he u (hu0 y)) h.isSteady_field.contMDiff
    h.isSteady_field.exists_norm_le h.dotProduct_self hκ hf
  obtain ⟨B', hB⟩ := h.isSteady_length.exists_norm_le []
  obtain ⟨S', hk⟩ := h.toIsSurfaceSection.exists_isSheets fun i =>
    (h.disjoint_domain i).mono_left subset_union_left
  have h1 : 0 ≤ √(2 * κ) * |M| := by positivity
  have h2 : 0 ≤ √|B'| * |C| := by positivity
  have h3 : 0 ≤ √(2 * κ) * Real.exp 1 := by positivity
  refine ⟨√(2 * κ) * |M| + √|B'| * |C| + √(2 * κ) * Real.exp 1 + 1, by positivity,
    fun ρ A φ hρ hA t y hy => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hsum {x D : ℝ} (hx : x ≤ D * ρ + 1) (hD : D ≤ √(2 * κ) * |M| + √|B'| * |C| +
      √(2 * κ) * Real.exp 1) :
      x ≤ (√(2 * κ) * |M| + √|B'| * |C| + √(2 * κ) * Real.exp 1 + 1) * ρ := by
    linarith [mul_le_mul_of_nonneg_right hD hρ0.le]
  by_cases hyc : y ∈ N.core
  · refine hsum (D := √(2 * κ) * |M|) ?_ (by linarith)
    have h4 := (norm_sub_norm_le _ _).trans (hA.norm_sub_vacuum_le t y hyc).2
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h4
    have h5 := mul_le_mul_of_nonneg_left ((hM y hyc).trans (le_abs_self M))
      (by positivity : 0 ≤ ρ * √(2 * κ))
    linarith
  have hyi := hy.resolve_left hyc
  by_cases hp : (t, y) ∈ simpleRegion T k m m' (S + l) r (1 / 2)
  · refine hsum (D := √|B'| * |C|) ?_ (by linarith)
    have h4 : ‖φ t y‖ - ‖√(μ t y) • vortexSpinor κ f ρ σ B t y‖ ≤ 1 :=
      (norm_sub_norm_le _ _).trans (hA.norm_sub_le (t, y) hp hyi).2
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h4
    have h5 : μ t y ≤ |B'| := (le_abs_self _).trans ((hB t y).trans (le_abs_self B'))
    have h6 := mul_le_mul (Real.sqrt_le_sqrt h5) ((hC ρ hρ t y).2.trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) hρ0.le)) (norm_nonneg _) (Real.sqrt_nonneg _)
    linarith
  refine hsum (D := √(2 * κ) * Real.exp 1) ?_ (by linarith)
  have hleft (i : ι) (hi : 1 < m i) (p : ℝ × ℂ) (hp : ‖p.2‖ < 2 / 3 * (T i).radius) (ht : t < -S) :
      ‖φ t (T i p)‖ ≤ √(2 * κ) * Real.exp 1 * ρ + 1 := by
    obtain ⟨g, hg, -, hgA⟩ := hA.exists_left i hi
    exact hgA.norm_spinor_le (h.isAdapted i t) hκ hρ0.le (s := t) ⟨ht, hp⟩
      (hp.trans_le (by linarith [(T i).radius_pos])) (monic_sheetPolynomial ρ (a i) _).1 fun w =>
        (le_abs_self _).trans ((hg.abs_sub_le hρ0.ne' (by simpa using lt_neg.1 ht) w).trans hε')
  have hright (i : ι) (hi : 1 < m' i) (p : ℝ × ℂ) (hp : ‖p.2‖ < 2 / 3 * (T i).radius) (ht : S < t) :
      ‖φ t (T i p)‖ ≤ √(2 * κ) * Real.exp 1 * ρ + 1 := by
    obtain ⟨g, hg, -, hgA⟩ := hA.exists_right i hi
    exact hgA.norm_spinor_le (h.isAdapted i t) hκ hρ0.le (s := t) ⟨ht, hp⟩
      (hp.trans_le (by linarith [(T i).radius_pos])) (monic_sheetPolynomial ρ (a' i) _).1 fun w =>
        (le_abs_self _).trans ((hg.abs_sub_le hρ0.ne' ht w).trans hε')
  by_contra! h4
  refine hp fun i => ⟨?_, ?_, ?_⟩
  · rintro hi ⟨p, hpi, rfl⟩
    have hpi : ‖p.2‖ < r := hpi
    have hpr : ‖p.2‖ < 2 / 3 * (T i).radius := by linarith [hr i, (T i).radius_pos]
    obtain ⟨hm, hm', -⟩ := (hk i).2.2 hi
    refine h4.not_ge ?_
    obtain ht | ht := lt_or_ge |t| (S + l)
    · exact (hA.isNearTubeField_core i hi).norm_spinor_le (h.isAdapted i t) hκ hρ0.le (s := t)
        ⟨ht, hpi.trans_le (by linarith [norm_nonneg p.2])⟩
        (hpr.trans_le (by linarith [(T i).radius_pos])) (monic_X_pow _) fun w => by simp
    · obtain ht | ht := le_abs.1 ht
      · exact hright i hm' p hpr (by linarith)
      · exact hleft i hm p hpr (by linarith)
  · rintro hi ht ⟨p, hpi, rfl⟩
    exact h4.not_ge (hleft i hi p (lt_of_lt_of_le hpi (by linarith [(T i).radius_pos]))
      (by linarith))
  · rintro hi ht ⟨p, hpi, rfl⟩
    exact h4.not_ge (hright i hi p (lt_of_lt_of_le hpi (by linarith [(T i).radius_pos]))
      (by linarith))

/-- **The spinor of the start** is at most as large as the local scale. -/
theorem StillSet.HasSurface.exists_norm_spinor_le [CompactSpace Y] {f : ℂ → ℝ} (hf : IsProfile κ f)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {S l r ε ε' K : ℝ} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} (hl : 0 < l)
    (hr : ∀ i, 2 * r ≤ (T i).radius) (hσ : IsNormalSection he u v Ω σ P B) (hε : ε ≤ 1)
    (hε' : ε' ≤ 1) :
    ∃ C ρ₀ : ℝ, ∀ (ρ : ℝ) (w : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
      N.IsPerturbation v μ κ ρ 1 0 w →
      IsSurfaceStart N v μ T k m m' ν κ ρ S l r 1 ε ε' K f σ P B a a' A φ →
      ∀ t y, ‖φ t y‖ ≤ C * localScale w (ρ ^ 2) t y := by
  obtain ⟨L, ρ₀, hL, hs⟩ := h.exists_localScale_le hN hκ hu0
  obtain ⟨C, hC, hφ⟩ := exists_norm_spinor_le_mul h hκ hf hu hu0 hl hr hσ hε'
    (S := S) (ε := ε) (K := K)
  obtain ⟨D, hD, hβ⟩ := exists_norm_sections_sq_le hκ
  have hD0 : 0 ≤ 2 * (√(2 * κ) + 1) * √D := by positivity
  refine ⟨(C + 2 * (√(2 * κ) + 1) * √D) * L, max ρ₀ 1, fun ρ w A φ hρ hw hA t y => ?_⟩
  obtain ⟨-, hs1, hs2⟩ := hs ρ w ((le_max_left _ _).trans hρ) hw
  have hρ1 := (le_max_right _ _).trans hρ
  have hl0 : 0 < localScale w (ρ ^ 2) t y := localScale_pos (by positivity)
  rw [mul_assoc, add_mul]
  by_cases hy : y ∈ N.core ∨ y ∉ interior N.carrier
  · refine (hφ ρ A φ hρ1 hA t y hy).trans ((mul_le_mul_of_nonneg_left (hs1 t y hy) hC).trans
      (le_add_of_nonneg_right (by positivity)))
  push Not at hy
  obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 ((N.carrier_subset (interior_subset hy.2)).resolve_left
    fun h => hy.1 (interior_subset h))
  obtain ⟨g, hg⟩ := hA.exists_isNearSlices j
  obtain ⟨x, z, h1, h2, h3⟩ := hg.exists_pair t p hp
  obtain ⟨h4, h5, -⟩ := hβ hg.rate_ne_zero (hg.isPotential p.1) p.2
  set α := profileSection (g p.1) p.2
  set β := betaSection (ρ ^ 2 * (N.chart j).rate) (g p.1) p.2
  set s := √(fieldSize (ρ ^ 2 * (N.chart j).length p.1) (ρ ^ 2 * (N.chart j).rate) p.2)
  have h6 : φ t ((N.chart j).toFun p) =
      partsSpinor (N.chart j).side (N.chart j).spin (N.chart j).turn (x 1) (z 1) := by
    have h7 := congrArg WithLp.snd h1
    simpa [flatPair, partsSpinor] using h7
  have h7 : ‖α‖ ≤ √D * s := by
    rw [← Real.sqrt_mul hD.le]
    exact Real.le_sqrt_of_sq_le h4
  have h8 : ‖β‖ ≤ √D * s := by
    rw [← Real.sqrt_mul hD.le]
    exact Real.le_sqrt_of_sq_le h5
  have h9 : ‖x 1 - √(2 * κ) * α‖ ≤ ‖β‖ := (PiLp.norm_apply_le _ 1).trans
    (h2.trans (mul_le_of_le_one_left (norm_nonneg _) hε))
  have h10 : ‖z 1 - √(2 * κ) * β‖ ≤ ‖β‖ := (PiLp.norm_apply_le _ 1).trans
    (h3.trans (mul_le_of_le_one_left (norm_nonneg _) hε))
  have h11 (c : ℂ) : ‖(√(2 * κ) : ℂ) * c‖ = √(2 * κ) * ‖c‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h12 := (norm_sub_norm_le _ _).trans h9
  have h13 := (norm_sub_norm_le _ _).trans h10
  rw [h11] at h12 h13
  have h14 := mul_le_mul_of_nonneg_left h7 (Real.sqrt_nonneg (2 * κ))
  have h15 := mul_le_mul_of_nonneg_left h8 (Real.sqrt_nonneg (2 * κ))
  have h16 := mul_le_mul_of_nonneg_left (hs2 j t p (subset_closure hp)).2 hD0
  rw [h6]
  refine (norm_partsSpinor_le hg.isFlatFrame _ _).trans ?_
  refine le_trans ?_ (h16.trans (le_add_of_nonneg_left (by positivity)))
  linarith

end Scale

end SeibergWitten.VortexEnd
