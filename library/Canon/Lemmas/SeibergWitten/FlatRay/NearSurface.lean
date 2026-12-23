/-
Positions of zeros and phases of solutions near a flat zero of the field.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.PhasesOfLines
import Canon.Lemmas.SeibergWitten.FlatRay.PositionsOfLines
import Canon.Lemmas.SeibergWitten.FlatRay.ZerosOfLines
import Canon.Lemmas.SeibergWitten.VortexPosition.TubeDistance

/-!
# Zeros near a surface close to a flat zero of the field

Let the zeros of solutions for large perturbations tend to a surface. Near a flat zero of the field
the surface is the product of the line with a ray. There the zeros are as near to the surface as
where they come in, up to a factor. If they come in near it for two solutions, these solutions
differ by a phase.

## Main results

* `SeibergWitten.MovingField.exists_isNearOver_zero`: positions near a zero of the field.
* `SeibergWitten.MovingField.exists_hasPhaseNear_of_isNearOver`: phases near a zero of the field.
-/

open Complex EmbeddedContact Filter Manifold Metric Set Topology
open SeibergWitten.MovingPath SeibergWitten.VortexPosition SeibergWitten.VortexSurface
open scoped ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingField

section Distance

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {v m : Fin 3 → ℝ} {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y}
  {N : ℕ} {κ : Y → EuclideanSpace ℝ (Fin N)}

omit [CompactSpace Y] in
/-- The product of the line with flat coordinates is immersed. -/
private theorem injective_boxDeriv (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hf : IsFlatRegion e v m D f) {p : ℂ × ℂ} (hp : (p.1.im, p.2) ∈ D) :
    Function.Injective (boxDeriv (fun p : ℂ × ℂ => (p.1.re, f (p.1.im, p.2))) p) := by
  let Λ : ℂ × ℂ →L[ℝ] ℝ × ℂ := (imCLM.comp (.fst ℝ ℂ ℂ)).prod (.snd ℝ ℂ ℂ)
  have h1 := mfderiv_comp p ((hf.contMDiffAt hp).mdifferentiableAt (by simp))
    (Λ.hasFDerivAt (x := p)).differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, Λ.fderiv] at h1
  obtain ⟨L, hL⟩ := hf.isInvertible_mfderiv (he := he) hp
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h2 : x.1.re = 0 := (congrArg (fun L : ℂ × ℂ →L[ℝ] ℝ => L x)
    (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).fderiv).symm.trans (congrArg Prod.fst hx)
  have h3 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f (p.1.im, p.2) (Λ x) = 0 :=
    (congrArg (fun L : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L x) h1).symm.trans
      (congrArg Prod.snd hx)
  rw [← hL] at h3
  have h4 : Λ x = 0 := L.map_eq_zero_iff.1 h3
  exact Prod.ext (Complex.ext h2 (show x.1.im = 0 from congrArg Prod.fst h4))
    (show x.2 = 0 from congrArg Prod.snd h4)

/-- **Distances in flat coordinates**: near points have near coordinates. -/
theorem exists_eq_of_dist_le (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hf : IsFlatRegion e v m D f)
    (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
      ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))
    {B : Set (ℝ × ℂ)} (hB : IsCompact B) (hBD : B ⊆ D) :
    ∃ M, 0 < M ∧ ∀ t, ∀ p ∈ B, ∀ q : ℝ × Y, let s := dist (t, κ (f p)) (q.1, κ q.2)
      s ≤ 1 / M → ∃ p' ∈ D, f p' = q.2 ∧ ‖p' - p‖ ≤ M * s := by
  let Φ (p : ℂ × ℂ) : ℝ × Y := (p.1.re, f (p.1.im, p.2))
  let ι (p : ℝ × ℂ) : ℂ × ℂ := (p.1 * I, p.2)
  have hι : Continuous ι := by fun_prop
  have h1 : ∃ M, 0 < M ∧ ∀ p ∈ B, ∀ q : ℝ × Y, let s := dist (0, κ (f p)) (q.1, κ q.2)
      s ≤ 1 / M → ∃ p' ∈ D, f p' = q.2 ∧ ‖p' - p‖ ≤ M * s := by
    refine hB.induction_on ⟨1, one_pos, by simp⟩ ?_ ?_ fun p hp => ?_
    · rintro S S' h ⟨M, hM, h1⟩
      exact ⟨M, hM, fun c hc => h1 c (h hc)⟩
    · have h2 {M M' : ℝ} (hM : 0 < M) (hM' : M ≤ M') {p : ℝ × ℂ} {q : ℝ × Y} {s : ℝ} (hs : 0 ≤ s)
          (h : s ≤ 1 / M → ∃ p' ∈ D, f p' = q.2 ∧ ‖p' - p‖ ≤ M * s) (hs' : s ≤ 1 / M') :
          ∃ p' ∈ D, f p' = q.2 ∧ ‖p' - p‖ ≤ M' * s := by
        obtain ⟨c', h2, h3, h4⟩ := h (hs'.trans (one_div_le_one_div_of_le hM hM'))
        exact ⟨c', h2, h3, h4.trans (mul_le_mul_of_nonneg_right hM' hs)⟩
      rintro S S' ⟨M, hM, h1⟩ ⟨M', hM', h1'⟩
      refine ⟨M + M', by positivity, fun c hc q => ?_⟩
      rcases hc with hc | hc
      · exact h2 hM (by linarith) dist_nonneg (h1 c hc q)
      · exact h2 hM' (by linarith) dist_nonneg (h1' c hc q)
    · have hpD : ((ι p).1.im, (ι p).2) ∈ D := by simpa [ι] using hBD hp
      have hΦ : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ (ι p) :=
        (reCLM.contDiff.comp contDiff_fst).contDiffAt.contMDiffAt.prodMk
          ((hf.contMDiffAt hpD).comp (ι p) ((imCLM.contDiff.comp contDiff_fst).prodMk
            contDiff_snd).contDiffAt.contMDiffAt)
      obtain ⟨M, hM, h1⟩ := exists_eventually_norm_sub_le hκ hΦ (injective_boxDeriv he hf hpD)
        (V := {p | (p.1.im, p.2) ∈ D}) ((hf.isOpen.preimage (by fun_prop)).mem_nhds hpD)
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (hι.continuousAt.eventually h1), M, hM,
        fun p hp q hs => ?_⟩
      obtain ⟨c, hc, rfl, h2⟩ := hp q (by simpa [Φ, ι] using hs)
      have h3 : ((Φ (ι p)).1, κ (Φ (ι p)).2) = (0, κ (f p)) := by simp [Φ, ι]
      rw [h3] at h2
      refine ⟨_, hc, rfl, (max_le ?_ (norm_snd_le (c - ι p))).trans h2⟩
      have h4 := (abs_im_le_norm (c - ι p).1).trans (norm_fst_le (c - ι p))
      simpa [ι] using h4
  obtain ⟨M, hM, h1⟩ := h1
  refine ⟨M, hM, fun t p hp q => ?_⟩
  have h2 := h1 p hp (q.1 - t, q.2)
  have h3 : dist (0, κ (f p)) (q.1 - t, κ q.2) = dist (t, κ (f p)) (q.1, κ q.2) := by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    congr 2
    ring
  rwa [h3] at h2

end Distance

/-- Zeros near the surface are near the ray. -/
private theorem norm_snd_le_of_isNearOver {Y : Type*} {N : ℕ} {κ : Y → EuclideanSpace ℝ (Fin N)}
    {f : ℝ × ℂ → Y} {S Z : Set (ℝ × Y)} {R M H l t : ℝ} {p : ℝ × ℂ}
    (h : ∀ t, ∀ p ∈ closedBall (0 : ℝ × ℂ) (R / 2), ∀ q : ℝ × Y,
      let s := dist (t, κ (f p)) (q.1, κ q.2)
      s ≤ 1 / M → ∃ p' ∈ ball 0 R, f p' = q.2 ∧ ‖p' - p‖ ≤ M * s)
    (hS : ∀ t, ∀ p ∈ ball (0 : ℝ × ℂ) R, 0 < p.1 → ((t, f p) ∈ S ↔ p.2 = 0)) (hM : 0 < M)
    (hl : 0 < l) (hlR : 4 * l ≤ R) (hH : H ≤ 1 / M) (hHl : M * H ≤ l / 4)
    (hZ : IsNearOver κ (f '' {p | l / 2 ≤ p.1 ∧ p.1 ≤ l ∧ ‖p.2‖ ≤ 2 * l}) H Z S)
    (h1 : l / 2 ≤ p.1) (h2 : p.1 ≤ l) (h3 : ‖p.2‖ < 2 * l) (hp : (t, f p) ∈ Z) :
    ‖p.2‖ ≤ M * H := by
  obtain ⟨q, hq, hqH⟩ := hZ _ hp ⟨p, ⟨h1, h2, h3.le⟩, rfl⟩
  obtain ⟨p', hp', hpq, h4⟩ := h t p (by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_of_nonneg (by linarith)]
    constructor <;> linarith) q (hqH.trans hH)
  replace h4 := h4.trans (mul_le_mul_of_nonneg_left hqH hM.le)
  have h5 := (neg_le_abs (p'.1 - p.1)).trans ((norm_fst_le (p' - p)).trans h4)
  have h6 := (hS q.1 p' hp' (by linarith)).1 (by rwa [hpq])
  have h7 := (norm_snd_le (p' - p)).trans h4
  rwa [Prod.snd_sub, h6, zero_sub, norm_neg] at h7

/-- The direction of a multiple of a field. -/
private theorem fieldDirection_eq_of_smul {Y : Type*} {W : ℝ → Y → Fin 3 → ℝ} {t : ℝ} {y : Y}
    {X : Fin 3 → ℝ} {c : ℝ} (hc : 0 < c) (h : W t y = c • X) :
    fieldDirection W t y = (√(X ⬝ᵥ X))⁻¹ • X := by
  rw [fieldDirection, h, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc.le, mul_inv, smul_smul, mul_right_comm,
    inv_mul_cancel₀ hc.ne', one_mul]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {f : ℝ × ℂ → Y} {R a c : ℝ}
  (hf : IsFlatRegion e v m (ball 0 R) f) (hR : 0 < R) (hi : InjOn f (ball 0 R))
  (hw : IsFlatFrame v n 1 (imQ m) w) (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ q ∈ ball 0 R, direction he u (f q) = n) (ha : 0 < a) (hc : 0 < c)
  {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {W : ℕ → ℝ → Y → Fin 3 → ℝ}
  (hW : ∀ i t, ∀ p ∈ ball 0 R, W i t (f p) = (r i * a) •
    ((c * p.1 ^ 3) • v + ((1 - 3 * c * p.1 ^ 2) * p.2.re) • m - p.2.im • (v ⨯₃ m)))

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
include hf ha hc hr hW in
/-- The direction of the field near its zero is the same for all perturbations. -/
private theorem exists_direction : ∃ d : ℝ → Y → Fin 3 → ℝ,
    (∀ t, ∀ p ∈ ball (0 : ℝ × ℂ) R, 0 < p.1 → d t (f p) ⬝ᵥ d t (f p) = 1 ∧ ∃ ρ : ℝ, 0 < ρ ∧
      (c * p.1 ^ 3) • v + ((1 - 3 * c * p.1 ^ 2) * p.2.re) • m - p.2.im • (v ⨯₃ m) =
        ρ • d t (f p)) ∧
    ∀ i, 0 < r i → ∀ t, ∀ p ∈ ball (0 : ℝ × ℂ) R, fieldDirection (W i) t (f p) = d t (f p) := by
  obtain ⟨i₀, hi₀⟩ := (hr.eventually_gt_atTop 0).exists
  refine ⟨fieldDirection (W i₀), fun t p hp hp0 => ?_, fun i hi t p hp => ?_⟩
  · rw [fieldDirection_eq_of_smul (mul_pos hi₀ ha) (hW i₀ t p hp)]
    set X := (c * p.1 ^ 3) • v + ((1 - 3 * c * p.1 ^ 2) * p.2.re) • m - p.2.im • (v ⨯₃ m)
    have h1 : v ⬝ᵥ X = c * p.1 ^ 3 := by
      simp [X, dotProduct_add, dotProduct_sub, dotProduct_smul, hf.dotProduct_line,
        hf.dotProduct_eq_zero, dot_self_cross]
    have h2 : 0 < √(X ⬝ᵥ X) := Real.sqrt_pos.2 (by
      simpa using Matrix.dotProduct_self_star_pos_iff.2 fun h : X = 0 => (by positivity :
        c * p.1 ^ 3 ≠ 0) (by rw [← h1, h, dotProduct_zero]))
    refine ⟨?_, _, h2, (smul_inv_smul₀ h2.ne' X).symm⟩
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt (Real.sqrt_pos.1 h2).le, inv_mul_cancel₀ (Real.sqrt_pos.1 h2).ne']
  · rw [fieldDirection_eq_of_smul (mul_pos hi₀ ha) (hW i₀ t p hp),
      fieldDirection_eq_of_smul (mul_pos hi ha) (hW i t p hp)]

variable {σ : ℝ → Y → ℍ[ℝ]} (hσ : ∀ η > 0, ∃ δ > 0, ∀ t, ∀ p ∈ ball (0 : ℝ × ℂ) R,
    η ≤ ‖p.2‖ ∨ p.1 ≤ -η → δ ≤ ‖σ t (f p)‖) {N : ℕ} {κ : Y → EuclideanSpace ℝ (Fin N)}
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))
  {S : Set (ℝ × Y)} (hS : ∀ t, ∀ p ∈ ball (0 : ℝ × ℂ) R, 0 < p.1 → ((t, f p) ∈ S ↔ p.2 = 0)) {E : ℝ}

include hf hR hi hw hu hn ha hc hr hW hσ hκ hS

/-- **Positions near a zero of the field**: the zeros of solutions are as near to the surface as
where they come in, up to a factor. -/
theorem exists_isNearOver_zero {z : ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : HasZeroLimitOver he u (f '' ball 0 R) E r W σ z) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ C : ℝ, ∀ A, IsCompact A → f 0 ∉ A → ∀ η > 0,
      ∃ H₀ > 0, ∀ᶠ i in atTop, ∀ H, 0 ≤ H → H ≤ H₀ →
        IsNearOver κ (f '' {p | l / 2 ≤ p.1 ∧ p.1 ≤ l ∧ ‖p.2‖ ≤ 2 * l}) H
          (zeroSet he u (W i) (z i)) S →
        IsNearOver κ (A ∩ f '' {p | |p.1| ≤ l / 2 ∧ ‖p.2‖ ≤ l}) (C * H + η / √(r i))
          (zeroSet he u (W i) (z i)) S := by
  obtain ⟨d, hd, hdW⟩ := exists_direction hf ha hc hr hW
  obtain ⟨l₁, hl₁, H₁⟩ := exists_norm_le_of_alphaField_eq_zero hf hR hi hw hu hn ha hc hr hW hσ hd
    hz
  obtain ⟨l₂, hl₂, H₂⟩ := exists_alphaField_ne_zero hf hR hi hw hu hn ha hc hr hW hσ hz
  have hB : closedBall (0 : ℝ × ℂ) (R / 2) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  obtain ⟨M, hM, hMd⟩ := exists_eq_of_dist_le he hf hκ (isCompact_closedBall _ _) hB
  obtain ⟨K, hK⟩ := ContDiffOn.exists_lipschitzOnWith (n := ∞) (f := fun p => κ (f p))
    (fun p hp => (contMDiffAt_iff_contDiffAt.1 ((hκ.1 _).comp p
      (hf.contMDiffAt (hB hp)))).contDiffWithinAt) (by simp) (convex_closedBall _ _)
    (isCompact_closedBall (0 : ℝ × ℂ) (R / 2))
  refine ⟨min (min l₁ l₂) (R / 4), by positivity, fun l hl hll => ⟨K * M, fun A hA h0 η hη => ?_⟩⟩
  obtain ⟨hll, hlR⟩ := le_min_iff.1 hll
  obtain ⟨ρ, hρ, hρA⟩ : ∃ ρ > 0, ∀ p, ‖p‖ < ρ → f p ∉ A := by
    obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1
      ((hf.contMDiffAt (mem_ball_self hR)).continuousAt.eventually_mem
        (hA.isClosed.isOpen_compl.mem_nhds h0))
    exact ⟨ρ, hρ, fun p hp => h (by rwa [dist_zero_right])⟩
  obtain ⟨δ, hδ, H₁⟩ := H₁ l hl (hll.trans (min_le_left _ _)) (η / (K + 1) * √(ρ ^ 3))
    (by positivity)
  refine ⟨min (1 / M) (min (δ / M) (l / (4 * M))), by positivity, ?_⟩
  filter_upwards [H₁, H₂ l hl (hll.trans (min_le_right _ _)) ρ hρ, hr.eventually_gt_atTop 0]
    with i H₁ H₂ hri H hH hHH hZ
  obtain ⟨hHM, hHδ, hHl⟩ : H ≤ 1 / M ∧ M * H ≤ δ ∧ M * H ≤ l / 4 := by
    obtain ⟨h1, h2, h3⟩ := by simpa only [le_min_iff] using hHH
    refine ⟨h1, ?_, ?_⟩
    · rwa [le_div_iff₀' hM] at h2
    · rw [le_div_iff₀ (by positivity)] at h3
      linarith
  rintro ⟨t, _⟩ hz ⟨hyA, p, ⟨hp1, hp2⟩, rfl⟩
  have h1 : ρ ≤ p.1 := by
    by_contra! h1
    refine H₂ t p (hp1.trans (by linarith)) hp2 ?_ hz
    by_contra! h2
    exact hρA p (max_lt (abs_lt.2 ⟨h2.2, h1⟩) h2.1) hyA
  have hp0 : 0 < p.1 := hρ.trans_le h1
  have hpl := (le_abs_self _).trans hp1
  have h2 (p : ℝ × ℂ) (h0 : 0 < p.1) (h1 : p.1 ≤ l) (h2 : ‖p.2‖ ≤ 2 * l) :
      p ∈ closedBall (0 : ℝ × ℂ) (R / 2) := by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_of_nonneg h0.le]
    constructor <;> linarith
  have h3 := H₁ (M * H) (by positivity) hHδ (fun t p h1 h3 h4 h5 => norm_snd_le_of_isNearOver hMd hS
    hM hl (by linarith) hHM hHl hZ h1 h3 h4 (by
      rwa [zeroSet, mem_ofPred_eq, alphaField, hdW i hri t p (hB (h2 p (by linarith) h3 h4.le))]))
    t p hp0 hpl (by linarith) (by
      rwa [zeroSet, mem_ofPred_eq, alphaField, hdW i hri t p (hB (h2 p hp0 (by linarith)
        (by linarith)))] at hz)
  refine ⟨(t, f (p.1, 0)), (hS t (p.1, 0) (hB (h2 _ hp0 (by linarith) (by simp; positivity)))
    hp0).2 rfl, ?_⟩
  have h4 := hK.dist_le_mul p (h2 p hp0 (by linarith) (by linarith)) (p.1, 0)
    (h2 _ hp0 (by linarith) (by simp; positivity))
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  refine h4.trans ?_
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_zero_right]
  have h5 : η / (K + 1) * √(ρ ^ 3) / √(r i * p.1 ^ 3) ≤ η / (K + 1) / √(r i) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← Real.sqrt_mul (by positivity),
      mul_comm (ρ ^ 3)]
    gcongr
  calc K * ‖p.2‖ ≤ K * (M * H + η / (K + 1) / √(r i)) := by
        gcongr
        exact h3.trans (add_le_add_right h5 _)
    _ = K * M * H + K / (K + 1) * (η / √(r i)) := by
        field_simp
    _ ≤ K * M * H + 1 * (η / √(r i)) := by
        gcongr
        exact (div_le_one (by positivity)).2 (by linarith)
    _ = K * M * H + η / √(r i) := by rw [one_mul]

/-- **Phases near a zero of the field**, for two solutions whose zeros come in near the surface. -/
theorem exists_hasPhaseNear_of_isNearOver {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ j, HasZeroLimitOver he u (f '' ball 0 R) E r W σ (z j)) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ →
      (∀ j, ∀ η > 0, ∀ᶠ i in atTop, IsNearOver κ (f '' {p | l / 2 ≤ p.1 ∧ p.1 ≤ l ∧ ‖p.2‖ ≤ 2 * l})
        (η / √(r i)) (zeroSet he u (W i) (z j i)) S) →
      ∃ K, ∀ δ X : ℝ, 0 < δ → 0 < X → ∀ᶠ i in atTop, ∀ t,
        ∀ y ∈ f '' {p | |p.1| ≤ l / 2 ∧ ‖p.2‖ ≤ l},
          HasPhaseNear he u K X δ (localScale (W i) (r i) t y) (z 0 i) (z 1 i) (t, y) := by
  obtain ⟨d, hd, hdW⟩ := exists_direction hf ha hc hr hW
  obtain ⟨l₁, hl₁, H₁⟩ := exists_hasPhaseNear_zero hf hR hi hw hu hn ha hc hr hW hσ hd hz
  have hB : closedBall (0 : ℝ × ℂ) (R / 2) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  obtain ⟨M, hM, hMd⟩ := exists_eq_of_dist_le he hf hκ (isCompact_closedBall _ _) hB
  refine ⟨min l₁ (R / 4), by positivity, fun l hl hll hZ => ?_⟩
  obtain ⟨hll, hlR⟩ := le_min_iff.1 hll
  obtain ⟨K, H₁⟩ := H₁ l hl hll
  refine ⟨K, fun δ X hδ hX => ?_⟩
  obtain ⟨η, hη, H₁⟩ := H₁ δ X hδ hX
  have h1 : Tendsto (fun i => η / M / √(r i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hr)
  filter_upwards [H₁, hZ 0 (η / M) (by positivity), hZ 1 (η / M) (by positivity),
    hr.eventually_gt_atTop 0, h1.eventually_le_const (by positivity : 0 < 1 / M),
    h1.eventually_le_const (by positivity : 0 < l / (4 * M))] with i H₁ hZ₀ hZ₁ hri h1 h2
  rintro t _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
  refine H₁ (fun j t p h3 h4 h5 h6 => ?_) t p hp1 hp2
  have h7 : IsNearOver κ (f '' {p | l / 2 ≤ p.1 ∧ p.1 ≤ l ∧ ‖p.2‖ ≤ 2 * l}) (η / M / √(r i))
      (zeroSet he u (W i) (z j i)) S := by
    fin_cases j
    exacts [hZ₀, hZ₁]
  refine (norm_snd_le_of_isNearOver (t := t) hMd hS hM hl (by linarith) h1 ?_ h7 h3 h4 h5
    ?_).trans_eq ?_
  · rw [le_div_iff₀ (by positivity)] at h2
    linarith
  · rwa [zeroSet, mem_ofPred_eq, alphaField, hdW i hri t p (mem_ball_zero_iff.2 (max_lt (by
      rw [Real.norm_of_nonneg (by linarith)]
      linarith) (by linarith)))]
  · field_simp

end SeibergWitten.MovingField
