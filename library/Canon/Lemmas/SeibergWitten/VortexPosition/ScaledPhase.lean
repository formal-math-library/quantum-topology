/-
Phases between solutions of the Seiberg-Witten equations from phases near each point.
-/
import Canon.Lemmas.Manifold.PhaseDerivative
import Canon.Lemmas.SeibergWitten.VortexPosition.NearPhases
import Canon.Lemmas.SeibergWitten.VortexPosition.ScaledPartition

/-!
# Gluing phases on a moving scale

Two solutions of the Seiberg-Witten equations on the product of the line with a closed
three-manifold may be near each other near each point, up to a phase. Then they are near each other,
up to one phase. Lengths are measured in units of the local scale of a perturbation that may change
in time and have zeros.

## Main results

* `SeibergWitten.VortexPosition.exists_phase_of_hasPhaseNear`: one phase over a part of the
  manifold.
* `SeibergWitten.VortexPosition.exists_isNearWithin_of_hasPhaseNear`: one phase over all of it.
-/

open Manifold SeibergWitten.VortexSurface Set
open FurtherProofs.InstantonKnot (cylinderFrame)
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexPosition

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

theorem IsPhaseAt.mono {φ φ' : ℝ → Y → ℍ[ℝ]} {δ δ' ρ : ℝ} {z z' : ℝ → MonopoleFloer.Field Y}
    {g : ℝ × Y → ℂ} {p : ℝ × Y} (h : IsPhaseAt he u φ φ' δ ρ z z' g p) (hδ : δ ≤ δ') (hρ : 0 ≤ ρ) :
    IsPhaseAt he u φ φ' δ' ρ z z' g p :=
  ⟨h.contMDiffAt, h.norm_eq_one, h.norm_sub_le.trans hδ, fun k =>
    (h.norm_frameDeriv_sub_le k).trans (mul_le_mul_of_nonneg_right hδ hρ)⟩

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} [CompactSpace Y] [T2Space Y]

/-- **Gluing phases** over a part of the manifold: phases near each point over the set `B` make one
phase over its interior, if lengths are measured in units of the local scale. -/
theorem exists_phase_of_hasPhaseNear
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ X δ C : ℝ, 0 < δ ∧ ∀ {r : ℝ} {W : ℝ → Y → Fin 3 → ℝ} {z z' : ℝ → MonopoleFloer.Field Y}
      {B : Set Y}, C ≤ r →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => W p.1 p.2) →
      (∀ t y h, ‖VortexSurface.pathDeriv e W t y h‖ ≤ K * r * ‖h‖) →
      (∀ t, ∀ y ∈ B, HasPhaseNear he u K X δ (localScale W r t y) z z' (t, y)) →
        ∃ γ : ℝ × Y → ℂ, ∀ t, ∀ q ∈ interior B,
          ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ γ (t, q) ∧ ‖γ (t, q)‖ = 1 ∧
          ‖deriv (fun s => γ (s, q)) t‖ ≤ ε * localScale W r t q ∧
          let x := MonopoleFloer.gaugeField he u (fun q => γ (t, q)) (z t)
          ‖x.1 q - (z' t).1 q‖ ≤ ε * localScale W r t q ∧
            ‖x.2 q - (z' t).2 q‖ ≤ ε * localScale W r t q := by
  obtain ⟨C₁, N, hC₁, hpart⟩ := exists_partition_localScale he hK
  obtain ⟨X, C₂, hX, hC₂, hphase⟩ := exists_norm_sub_le_of_isPhaseAt hn hK
  set A := 3 + 3 * K * C₁
  have hA : 0 < A := by positivity
  set T := 2 * C₂ * K + 2 * (N * C₁ * C₂ + 1) + C₂
  have hT : 0 < T := by positivity
  set δ := min ε 1 / (2 * (A * T))
  have hδ : 0 < δ := by positivity
  have hδT (a : ℝ) (ha : a ≤ T) : A * δ * a ≤ min ε 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq ?_
    simp only [δ]
    field_simp
  have hCK : 0 ≤ C₂ * K := by positivity
  have hN : 0 ≤ N * C₁ * C₂ := by positivity
  refine ⟨C₁ + A * X, δ, C₁ + C₂ ^ 3, hδ, fun {r W z z' B} hr hW hWK h => ?_⟩
  have hr0 : 0 < r := (by positivity : 0 < C₁ + C₂ ^ 3).trans_le hr
  have hs (p : ℝ × Y) : 0 < localScale W r p.1 p.2 := localScale_pos hr0
  have hs2 (p : ℝ × Y) : C₂ ≤ localScale W r p.1 p.2 := le_of_pow_le_pow_left₀ three_ne_zero
    (hs p).le ((le_localScale_pow_three hr0.le).trans' (by linarith))
  obtain ⟨ι, χ, hχ, hχ1⟩ := hpart (by linarith [pow_pos hC₂ 3]) hW hWK
  -- the phases on the supports
  have hg i : ∃ g : ℝ × Y → ℂ, (∃ p ∈ tsupport (χ i), p.2 ∈ B) → ∀ p ∈ tsupport (χ i), ∀ q,
      IsWithin e (X / localScale W r p.1 p.2) p q → IsPhaseAt he u (fun t => (z t).2)
        (fun t => (z' t).2) (A * δ * localScale W r p.1 p.2) 1 z z' g q := by
    by_cases h1 : ∃ p ∈ tsupport (χ i), p.2 ∈ B
    · obtain ⟨p₀, hp₀, hB⟩ := h1
      obtain ⟨g, hg⟩ := (h p₀.1 p₀.2 hB).exists_phase
      refine ⟨g, fun _ p hp q hq => ?_⟩
      have h1 := (hχ i).2.2 p₀ hp₀ p hp
      obtain ⟨h2, h3⟩ := localScale_le_of_isWithin hr0 hK hC₁.le hW hWK h1
      refine (hg q ((h1.trans hq).mono ?_)).mono ?_ zero_le_one
      · rw [add_div]
        refine add_le_add_right ?_ _
        rw [div_le_div_iff₀ (hs p) (hs p₀)]
        linarith [mul_le_mul_of_nonneg_left h3 hX]
      · linarith [mul_le_mul_of_nonneg_left h3 hδ.le]
    · exact ⟨0, fun h2 => (h1 h2).elim⟩
  choose g hg using hg
  have hself (p : ℝ × Y) : IsWithin e (X / localScale W r p.1 p.2) p p := fun f _ _ => by
    rw [sub_self, abs_zero]
    exact div_nonneg hX (hs p).le
  obtain ⟨γ, hγ⟩ := exists_phaseOn_frameDeriv_sub_le (e := cylinderFrame e) (χ := χ) (g := g)
    (O := {p | p.2 ∈ interior B}) (isOpen_interior.preimage continuous_snd)
    (a := halfDifference z z') (B := fun p => C₁ * localScale W r p.1 p.2)
    (c := fun p => A * δ * localScale W r p.1 p.2) (η := C₂ * (A * δ))
    (by linarith [hδT C₂ (by linarith), min_le_right ε 1]) (fun i => (hχ i).1)
    (fun i => (hχ i).2.1) (fun p _ => hχ1 p) (fun i p hpB hp => by
      have h1 := hg i ⟨p, hp, interior_subset hpB⟩ p hp p (hself p)
      exact ⟨h1.contMDiffAt, h1.norm_eq_one, fun k =>
        (h1.norm_frameDeriv_sub_le k).trans_eq (mul_one _)⟩) fun i j p hpB hp =>
    hphase (hs2 p) (by positivity) (fun q hq =>
      ⟨hg i ⟨p, hp.1, interior_subset hpB⟩ p hp.1 q hq,
        hg j ⟨p, hp.2, interior_subset hpB⟩ p hp.2 q hq⟩)
      (h p.1 p.2 (interior_subset hpB)).exists_le_norm
  refine ⟨γ, fun t y hy => ?_⟩
  have hB := h t y (interior_subset hy)
  obtain ⟨h0, h1, ⟨i, hi, h2⟩, h3⟩ := hγ (t, y) hy
  have h4 : IsPhaseAt he u (fun t => (z t).2) (fun t => (z' t).2) (ε / 2 * localScale W r t y) 1
      z z' γ (t, y) := by
    refine ⟨h0, h1, ?_, fun k => (h3 k).trans ?_⟩
    · have h4 := norm_sub_le_norm_sub_add_norm_sub
        (spinorSMul (direction he u y) (γ (t, y)) ((z t).2 y))
        (spinorSMul (direction he u y) (g i (t, y)) ((z t).2 y)) ((z' t).2 y)
      rw [← Cylinder.spinorSMul_sub_left, Cylinder.norm_spinorSMul_eq
        (by simpa [dotProduct, Fin.sum_univ_three, sq] using hn y)] at h4
      have h5 := mul_le_mul h2 hB.norm_le (norm_nonneg _) ((norm_nonneg _).trans h2)
      have h6 := (hg i ⟨_, hi, interior_subset hy⟩ (t, y) hi _ (hself _)).norm_sub_le
      have h7 := mul_le_mul_of_nonneg_right ((hδT (2 * C₂ * K + 1) (by linarith)).trans
        (div_le_div_of_nonneg_right (min_le_left ε 1) zero_le_two)) (hs (t, y)).le
      linarith
    · have h4 := mul_le_mul_of_nonneg_right ((hδT (2 * (N * C₁ * C₂ + 1)) (by linarith)).trans
        (div_le_div_of_nonneg_right (min_le_left ε 1) zero_le_two)) (hs (t, y)).le
      linarith
  obtain ⟨h5, h6⟩ := h4.norm_gaugeField_fst_sub_le
  have h7 := h4.norm_sub_le
  have h8 := mul_pos hε (hs (t, y))
  exact ⟨h0, h1, by linarith, by linarith, h7.trans (by linarith)⟩

/-- **Gluing phases**: phases near each point make one phase, if lengths are measured in units of
the local scale. -/
theorem exists_isNearWithin_of_hasPhaseNear
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ X δ C : ℝ, 0 < δ ∧ ∀ {r : ℝ} {W : ℝ → Y → Fin 3 → ℝ} {z z' : ℝ → MonopoleFloer.Field Y},
      C ≤ r → ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => W p.1 p.2) →
      (∀ t y h, ‖VortexSurface.pathDeriv e W t y h‖ ≤ K * r * ‖h‖) →
      (∀ p, HasPhaseNear he u K X δ (localScale W r p.1 p.2) z z' p) →
        IsNearWithin he u (fun t y => ε * localScale W r t y) z z' := by
  obtain ⟨X, δ, C, hδ, h⟩ := exists_phase_of_hasPhaseNear (he := he) hn hK hε
  refine ⟨X, δ, C, hδ, fun hr hW hWK h1 => ?_⟩
  obtain ⟨γ, hγ⟩ := h (B := univ) hr hW hWK fun t y _ => h1 (t, y)
  simp only [interior_univ, mem_univ, true_implies] at hγ
  exact ⟨γ, fun p => (hγ p.1 p.2).1, fun t q => (hγ t q).2⟩

end SeibergWitten.VortexPosition
