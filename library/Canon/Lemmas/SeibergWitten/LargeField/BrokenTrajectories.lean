/-
Broken limits of the zeros of trajectories for large perturbations.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BrokenForms
import Canon.Lemmas.SeibergWitten.LargeField.CylinderEnds
import Canon.Lemmas.SeibergWitten.LargeField.WindingEnergy
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitAction

/-!
# Broken limits of trajectories

We consider solutions of the Seiberg-Witten equations on the product of the line with a contact
three-manifold, for perturbations that tend to infinity. If they are near closed orbits far up and
far down, then the mass of their zeros is bounded, and a subsequence of the zeros converges to a
broken holomorphic current.

## Main results

* `SeibergWitten.LargeField.exists_forall_integral_le`: the mass.
* `SeibergWitten.LargeField.exists_isBrokenLimit_of_isPath`: the limits.
-/

open EmbeddedContact Filter Manifold Manifold3 MeasureTheory FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
  (hb0 : ∀ y, FrameHodge.codifferential he (fun k x => b x k) y = 0)
  [MeasurableSpace Y] [BorelSpace Y] {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
  {z : ℕ → ℝ → MonopoleFloer.Field Y} (hz : ∀ n, IsPath he u v b (r n) (z n))
  (hB : ∀ n, ∃ B, ∀ t y, ‖(z n t).2 y‖ ≤ B ∧
    gradientNorm he u (fun t => (z n t).1) (fun t => (z n t).2) t y ≤ B)
  {D : ℝ} (hD : ∀ n s, ∫ t in s..(s + 1), ∫ y,
    (‖imQ fun k => deriv (fun s => (z n s).1 y k) t‖ ^ 2 +
      r n * ‖deriv (fun s => (z n s).2 y) t‖ ^ 2) ∂frameVolume e ≤ D * r n)
  {τ : ℕ → ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
  (hτ : ∀ n, IsWindingForm he u v (z n) (τ n))

include hdir hn hb hr hz hB hτ in
/-- The integrals of the curvature are bounded where the energy of the zeros is. -/
theorem exists_forall_abs_integral_le (hα : IsReebFrame o he α v) (Λ : ℝ) :
    ∃ K, ∀ᶠ n in atTop, ∀ s, |slabEnergy e α (τ n) s| ≤ Λ →
      |∫ t in s..(s + 1), ∫ y, (fun k => α y fun _ => e k y) ⬝ᵥ
        MonopoleFloer.starCurvature he u (z n t).1 y ∂frameVolume e| ≤
          K * √(K + ∫ t in (s - 1)..(s + 2), ∫ y,
            r n * (1 - ‖alphaPath he u v (z n) t y‖ ^ 2) ∂frameVolume e) := by
  obtain ⟨C, hC, h₁⟩ := exists_neg_le_integral (he := he) hdir hn hb hα.contMDiff
    hα.dotProduct_self
  obtain ⟨C', hC', h₂⟩ := exists_abs_slabEnergy_add_le (he := he) hdir hn hb hα
  have hπ := Real.pi_pos
  refine ⟨4 * Real.pi * (|Λ| + C') + C' + C + 1, ?_⟩
  filter_upwards [hr.eventually_ge_atTop C, hr.eventually_ge_atTop C'] with n h3 h4 s h
  obtain ⟨B, hB⟩ := hB n
  have h5 := h₁ (r n) h3 (z n) B (hz n) (fun t y => (hB t y).1) s
  have h6 := h₂ (r n) h4 (z n) B (hz n) (fun t y => (hB t y).1) (τ n) (hτ n) s
  set m := ∫ t in (s - 1)..(s + 2), ∫ y, r n * (1 - ‖alphaPath he u v (z n) t y‖ ^ 2)
    ∂frameVolume e
  set I := ∫ t in s..(s + 1), ∫ y, (fun k => α y fun _ => e k y) ⬝ᵥ
    MonopoleFloer.starCurvature he u (z n t).1 y ∂frameVolume e
  set K := 4 * Real.pi * (|Λ| + C') + C' + C + 1
  have h7 : 1 ≤ √(K + m) := Real.one_le_sqrt.2 (by
    have : 0 ≤ 4 * Real.pi * (|Λ| + C') := by positivity
    linarith)
  have h8 : √(C' + m) ≤ √(K + m) := Real.sqrt_le_sqrt (by
    have : 0 ≤ 4 * Real.pi * (|Λ| + C') := by positivity
    linarith)
  have h9 : (4 * Real.pi)⁻¹ * |I| ≤ |Λ| + C' * √(K + m) := by
    rw [← abs_of_pos (show 0 < (4 * Real.pi)⁻¹ by positivity), ← abs_mul]
    have h10 := abs_sub_abs_le_abs_sub ((4 * Real.pi)⁻¹ * I) (-slabEnergy e α (τ n) s)
    rw [abs_neg, sub_neg_eq_add, add_comm _ (slabEnergy e α (τ n) s)] at h10
    have h11 := mul_le_mul_of_nonneg_left h8 hC'.le
    linarith [h, le_abs_self Λ]
  rw [inv_mul_le_iff₀ (by positivity)] at h9
  refine h9.trans ?_
  have h10 : |Λ| ≤ |Λ| * √(K + m) := le_mul_of_one_le_right (abs_nonneg _) h7
  have h11 : 0 ≤ (C' + C + 1) * √(K + m) := by positivity
  calc 4 * Real.pi * (|Λ| + C' * √(K + m)) ≤
        4 * Real.pi * (|Λ| * √(K + m) + C' * √(K + m)) := by gcongr
    _ ≤ K * √(K + m) := by
        simp only [K]
        linarith

include hdir hn hb hb0 hr hz hB hD hτ

/-- The zeros are thick where their energy is bounded. -/
theorem isThickFormAt_of_abs_slabEnergy_le (hα : IsReebFrame o he α v) {a : ℕ → ℝ} {Λ : ℝ}
    (h : ∀ n, |slabEnergy e α (τ n) (a n)| ≤ Λ) (x : ℝ × Y) :
    IsThickFormAt (leftMul he v) (fun n => smallSet he u v (z n)) τ a x := by
  obtain ⟨K, hK⟩ := exists_forall_abs_integral_le hdir hn hb hr hz hB hτ hα Λ
  exact isThickFormAt_of_abs_integral_le hdir hn hb hb0 hr hz hB hD hτ hα
    (hK.mono fun n hn => hn (a n) (h n)) x

variable {c : ℕ → (ℂ → ℝ × Y) → ℤ}
  (hc : ∀ n, IsDiscCount (smallSet he u v (z n)) (c n) ∧
    IsCountingForm (smallSet he u v (z n)) (c n) (τ n)) {ι : Type*} [Fintype ι]
  {T : ι → LinearTube e} (hT : ∀ i, (T i).IsAdapted he u v b)
  (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
  (hα : IsReebFrame o he α v) {L : ℝ} (hnd : IsNondegenerateBelow α L) {p q : ι → ℕ}
  (hpL : ∑ i, p i * (T i).period < L) (hqL : ∑ i, q i * (T i).period < L) {Λ : ℝ}
  (hp : ∀ δ : ℝ, 0 < δ → (∀ i, δ < (T i).radius) → ∀ᶠ n in atTop, ∀ᶠ s in atTop,
    IsNearOrbits T p δ (alphaPath he u v (z n) s) ∧ |∫ y, (fun k => α y fun _ => e k y) ⬝ᵥ
      MonopoleFloer.starCurvature he u (z n s).1 y ∂frameVolume e| ≤ Λ)
  (hq : ∀ δ : ℝ, 0 < δ → (∀ i, δ < (T i).radius) → ∀ᶠ n in atTop, ∀ᶠ s in atBot,
    IsNearOrbits T q δ (alphaPath he u v (z n) s) ∧ |∫ y, (fun k => α y fun _ => e k y) ⬝ᵥ
      MonopoleFloer.starCurvature he u (z n s).1 y ∂frameVolume e| ≤ Λ)
include hc hT hd hα hnd hpL hqL hp hq

omit hnd in
/-- The orbit sets at the ends. -/
private theorem exists_ends : ∃ P Q : Set Y →₀ ℕ, ((∀ i, P (T i).orbit = p i) ∧
    (∀ i, Q (T i).orbit = q i) ∧ ∀ C ∈ P.support ∪ Q.support, ∃ i, C = (T i).orbit) ∧
    (action α P < L ∧ action α Q < L) ∧
    (IsOrbitSet α P ∧ ∃ b₀ : ℕ → ℝ, ∀ b : ℕ → ℝ, (∀ n, b₀ n ≤ b n) →
      (∀ x, IsThickFormAt (leftMul he v) (fun n => smallSet he u v (z n)) τ b x) ∧
        TendstoCurve α (leftMul he v) univ (fun n => smallSet he u v (z n)) c b
          (cylinderWeight P)) ∧
    (IsOrbitSet α Q ∧ ∃ b₀ : ℕ → ℝ, ∀ b : ℕ → ℝ, (∀ n, b n ≤ b₀ n) →
      (∀ x, IsThickFormAt (leftMul he v) (fun n => smallSet he u v (z n)) τ b x) ∧
        TendstoCurve α (leftMul he v) univ (fun n => smallSet he u v (z n)) c b
          (cylinderWeight Q)) := by
  obtain ⟨P, hP, hPp, hPT, b₁, hb₁⟩ := exists_forall_tendstoCurve hdir hn hb hr hz hB hD hτ hc hT hd
    hb0 hα 1 (p := p) (Λ := Λ) (by simpa using hp)
  obtain ⟨Q, hQ, hQq, hQT, b₀, hb₀⟩ := exists_forall_tendstoCurve hdir hn hb hr hz hB hD hτ hc hT hd
    hb0 hα (-1) (p := q) (Λ := Λ) fun δ hδ hδT => (hq δ hδ hδT).mono fun n hn => by
      simpa using tendsto_neg_atTop_atBot.eventually hn
  have hR (i : ι) (t : ℝ) : Manifold3.IsReebVector α (T i (t, 0)) (e 0 (T i (t, 0))) := by
    simpa [(hT i).field_eq (t, 0) (by simpa using (T i).radius_pos), Fin.sum_univ_three]
      using hα.isReebVector (T i (t, 0))
  have hL {p : ι → ℕ} (hp : ∑ i, p i * (T i).period < L) {P : Set Y →₀ ℕ}
      (hPp : ∀ i, P (T i).orbit = p i) (hPT : ∀ C ∈ P.support, ∃ i, C = (T i).orbit) :
      action α P < L := by
    rw [action_eq_sum_period (T := T) hα.isContactForm hd hR hPT]
    simpa only [hPp] using hp
  refine ⟨P, Q, ⟨hPp, hQq, fun C hC => (Finset.mem_union.1 hC).elim (hPT C) (hQT C)⟩,
    ⟨hL hpL hPp hPT, hL hqL hQq hQT⟩, ⟨hP, b₁, fun b hb => hb₁ b (by simpa using hb)⟩,
    hQ, fun n => -b₀ n, fun b hb => hb₀ b fun n => by simpa using le_neg_of_le_neg (hb n)⟩

/-- **The mass of trajectories** over intervals of length one is bounded. -/
theorem exists_forall_integral_le : ∃ E, ∀ᶠ n in atTop, ∀ s, ∫ t in s..(s + 1), ∫ y,
    r n * (1 - ‖alphaPath he u v (z n) t y‖ ^ 2) ∂frameVolume e ≤ E := by
  obtain ⟨P, Q, -, hL, hP, hQ⟩ :=
    exists_ends hdir hn hb hb0 hr hz hB hD hτ hc hT hd hα hpL hqL hp hq
  have h1 := eventually_slabEnergy_le_add hα.orientation hα.isContactForm
    (isTamedStructure_leftMul hα) (fun n => (hc n).1) (fun n => (hc n).2) hnd
    (fun φ a B hφ h => isThickFormAt_of_abs_slabEnergy_le hdir hn hb hb0
      (hr.comp hφ.tendsto_atTop) (fun n => hz (φ n)) (fun n => hB (φ n)) (fun n => hD (φ n))
      (fun n => hτ (φ n)) hα h) hL hP hQ (sub_pos.2 (max_lt hL.1 hL.2))
  obtain ⟨K, hK⟩ := exists_forall_abs_integral_le hdir hn hb hr hz hB hτ hα L
  obtain ⟨C, hC, h2⟩ := exists_integral_le_of_energy (he := he) hdir hn hα.contMDiff
    hα.dotProduct_self hb hα.codifferential_eq_zero hb0 (contMDiff_pi_space.2 hα.contMDiff_apply)
    hα.dotProduct_eq_one D K
  refine ⟨C, ?_⟩
  filter_upwards [h1, hK, hr.eventually_ge_atTop C] with n h3 h4 h5 s
  obtain ⟨B, hB⟩ := hB n
  refine (h2 (r n) h5 (z n) B (hz n) (fun t y => (hB t y).1) (hD n) s (h4 s (abs_le.2 ?_))
    s).trans ?_
  · have h6 := h3.2 s
    have h7 : 0 ≤ max (action α P) (action α Q) := action_nonneg.trans (le_max_left _ _)
    exact ⟨by linarith [h6.1], by linarith [h6.2]⟩
  · simp

/-- **Trajectories for large perturbations** have limits that are broken holomorphic currents. -/
theorem exists_isBrokenLimit_of_isPath :
    ∃ (φ : ℕ → ℕ) (k : ℕ) (a : ℕ → Fin k → ℝ) (𝒞 : Fin k → Set (ℝ × Y) →₀ ℕ)
      (ρ : Fin (k + 1) → Set Y →₀ ℕ), StrictMono φ ∧ (∀ i, ρ 0 (T i).orbit = q i) ∧
        (∀ i, ρ (Fin.last k) (T i).orbit = p i) ∧
        (∀ j, j = 0 ∨ j = Fin.last k → ∀ C ∈ (ρ j).support, ∃ i, C = (T i).orbit) ∧
        IsBrokenLimit α (leftMul he v) (fun n => smallSet he u v (z (φ n))) (c ∘ φ) a 𝒞 ρ ∧
          ∀ i, ∃ w, IsResolution α (leftMul he v) (ρ i.succ) (ρ i.castSucc) (𝒞 i) w := by
  obtain ⟨P, Q, ⟨hPp, hQq, hPQ⟩, hL, hP, hQ⟩ :=
    exists_ends hdir hn hb hb0 hr hz hB hD hτ hc hT hd hα hpL hqL hp hq
  obtain ⟨φ, k, a, 𝒞, ρ, hφ, rfl, rfl, h⟩ := exists_isBrokenLimit_of_isThickFormAt hα.orientation
    hα.isContactForm (isTamedStructure_leftMul hα) (fun n => (hc n).1) (fun n => (hc n).2) hnd
    (fun φ a B hφ h => isThickFormAt_of_abs_slabEnergy_le hdir hn hb hb0
      (hr.comp hφ.tendsto_atTop) (fun n => hz (φ n)) (fun n => hB (φ n)) (fun n => hD (φ n))
      (fun n => hτ (φ n)) hα h) hL hP hQ
  refine ⟨φ, k, a, 𝒞, ρ, hφ, hQq, hPp, ?_, h⟩
  rintro j (rfl | rfl) C hC
  exacts [hPQ C (Finset.mem_union_right _ hC), hPQ C (Finset.mem_union_left _ hC)]

end SeibergWitten.LargeField
