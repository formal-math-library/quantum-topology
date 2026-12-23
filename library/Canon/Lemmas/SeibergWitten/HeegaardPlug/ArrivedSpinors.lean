/-
Spinors of monopoles near explicit pairs over a part of a three-manifold.
-/
import Canon.Lemmas.MonopoleFloer.Levels.StationaryValue
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PathMassive
import Canon.Lemmas.SeibergWitten.LargeField.BoundedPath
import Canon.Lemmas.SeibergWitten.VortexSurface.NearExplicit
import Canon.Lemmas.SeibergWitten.VortexSurface.NearSpinors
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyOver
import Canon.Lemmas.SeibergWitten.VortexSurface.PartPhase

/-!
# Monopoles near explicit pairs over a part

Over a part of a three-manifold a monopole for a large multiple of a one-form can be near an
explicit pair in the mean only, for example at the end of a path of monopoles. If other monopoles
are near the explicit pairs at all points, then the spinor of this monopole is near that of the
explicit pair at all points of the part, too.

## Main results

* `SeibergWitten.VortexSurface.exists_norm_snd_le_of_isStationary`: the size of the spinors of
  monopoles for large multiples of a one-form.
* `SeibergWitten.HeegaardPlug.ExactField.eventually_norm_snd_le`: the spinors of monopoles near
  explicit pairs over a part.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open FarTopology.InstantonClosed (l4Norm)
open FurtherProofs.MonopoleKnot (IsStationary SpinorPair)
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten

namespace VortexSurface

open private norm_spinorDeriv_le from Canon.Lemmas.SeibergWitten.HeegaardPlug.PathMassive

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {w : Y → Fin 3 → ℝ}

/-- **The size of monopoles** for large multiples `r w` of a one-form: the spinors have the size
`√r`, and their covariant derivatives have the size `r`. -/
theorem exists_norm_snd_le_of_isStationary
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) : ∃ K, 0 ≤ K ∧ ∀ r, 1 ≤ r →
      ∀ x : MonopoleFloer.Field Y, IsStationary he u (fun _ => (r • w, 0)) x → ∀ y,
        ‖x.2 y‖ ≤ K * √r ∧ ∀ k, ‖spinorDeriv he u (fun _ p => imQ (x.1 p)) (fun _ => x.2) 0 y
          (unit k)‖ ≤ K * √r ^ 2 := by
  obtain ⟨κ₁, hκ₁, h1⟩ := exists_norm_sq_spinor_le_sqrt (b := 0) hdir hn hw contMDiff_const
  obtain ⟨κ₂, hκ₂, h2⟩ := exists_gradientNorm_sq_le_add (b := 0) hdir hn hw contMDiff_const
  obtain ⟨W, hW, hwW⟩ := exists_norm_le_of_continuous (ι := Unit) fun _ =>
    imQCLM.continuous.comp hw.continuous
  obtain ⟨S, hS, h3⟩ := exists_norm_le_of_continuous fun i : Fin 3 =>
    (contMDiff_spinCoeff (he := he) i).continuous
  obtain ⟨D, hD, h4⟩ := exists_norm_le_of_continuous fun i : Fin 3 =>
    (contMDiff_baseConnection hdir i).continuous
  obtain ⟨a, ha⟩ : ∃ a, a = √(W + κ₁) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = √(κ₂ * (W ^ 2 + 1)) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := hb ▸ Real.sqrt_nonneg _
  refine ⟨a + 3 * (b + (S + D) * a), by positivity, fun r hr x hx y => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have hr1 : 1 ≤ √r := Real.one_le_sqrt.2 hr
  have hrr := Real.sq_sqrt hr0.le
  have hp : IsPath he u w 0 r fun _ => (x.1, (√r)⁻¹ • x.2) := isPath_of_isStationary hr0 <| by
    have h : LargeField.perturbation w 0 r = fun _ => (r • w, 0) :=
      funext fun _ => Prod.ext (funext₂ fun y k => sub_zero (r * w y k)) rfl
    rwa [h]
  obtain ⟨q, hq⟩ : ∃ q, q = (√r)⁻¹ • x.2 := ⟨_, rfl⟩
  rw [← hq] at hp
  have hxq : x.2 = √r • q := by rw [hq, smul_inv_smul₀ (by positivity)]
  have hqs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q := by
    rw [hq]
    exact ((√r)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hx.smooth.2
  have hwy : √(w y ⬝ᵥ w y) ≤ W := (norm_imQ_eq (w y)).symm.trans_le (hwW () y)
  have h5 : ‖q y‖ ≤ a := by
    obtain ⟨B, -, hB⟩ := exists_norm_le_of_continuous (ι := Unit) fun _ => hqs.continuous
    have h6 := h1 r hr _ B hp (fun _ => hB ()) 0 y
    have h7 := mul_le_of_le_one_right hκ₁.le
      (Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num : -(1 / 3) ≤ (0 : ℝ)))
    rw [ha]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have h6 : gradientNorm he u (fun _ => x.1) (fun _ => q) 0 y ≤ b * √r := by
    have h7 := h2 r hr _ hp y
    have h8 : w y ⬝ᵥ w y ≤ W ^ 2 := Real.sqrt_le_left hW |>.1 hwy
    have h9 : r ^ (1 / 3 : ℝ) ≤ r :=
      (Real.rpow_le_rpow_of_exponent_le hr (by norm_num)).trans_eq (Real.rpow_one r)
    rw [hb, ← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le (h7.trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hκ₂.le
    nlinarith
  have h7 : ‖x.2 y‖ ≤ a * √r := by
    rw [hxq, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
    gcongr
  have h8 : gradientNorm he u (fun _ => x.1) (fun _ => x.2) 0 y ≤ b * √r ^ 2 := by
    have h9 := gradientNorm_const_smul (he := he) (u := u) (a := fun _ => x.1)
      (f := fun _ => q) (hqs.comp contMDiff_snd) (√r) 0 y
    rw [hxq]
    refine h9.trans_le ?_
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  refine ⟨h7.trans ?_, fun k => ?_⟩
  · gcongr
    exact le_add_of_nonneg_right (by positivity)
  · have h9 := norm_spinorDeriv_le (A := x.1) (φ := x.2) (fun k => h3 k y) fun k => h4 k y
    have h10 := Finset.single_le_sum (f := fun k => ‖spinorDeriv he u (fun _ p => imQ (x.1 p))
      (fun _ => x.2) 0 y (unit k)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
    have h11 : (S + D) * ‖x.2 y‖ ≤ (S + D) * a * √r ^ 2 := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (h7.trans ?_) (by positivity)
      gcongr
      exact le_self_pow₀ hr1 two_ne_zero
    have h12 : 0 ≤ a * √r ^ 2 := by positivity
    refine h10.trans (h9.trans ?_)
    linarith

end VortexSurface

namespace HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y}

/-- **The spinors of monopoles near explicit pairs over a part.** The monopoles `x r` for the field
`G` are near the explicit pairs. Over an open set `O`, where the fields `G` and `G'` agree, let a
monopole for `G'` be near the explicit pair in the mean. Then its spinor is near that of the
explicit pair at all points of a closed set in `O`. -/
theorem ExactField.eventually_norm_snd_le {G G' : ExactField o} {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) {A φ : ℝ → Y → ℍ[ℝ]}
    {x : ℝ → MonopoleFloer.Field Y} (hx : IsNearExplicit G.isFrame (fun y => G.vector (m y) y)
      G.field A φ fun ρ => x (ρ ^ 2))
    (hs : ∀ᶠ r in atTop, IsStationary G.isFrame (fun y => G.vector (m y) y)
      (fun _ => (r • G.field, 0)) (x r)) {O B : Set Y}
    (h : IsSameOn G.isFrame G'.isFrame (fun y => G.vector (m y) y) (fun y => G'.vector (m y) y)
      G.field G'.field O) (hB : IsClosed B) (hBO : B ⊆ O) {τ δ : ℝ} (hτ : τ < 1 / 2) (hδ : 0 < δ) :
    ∀ᶠ r in atTop, ∀ {v n : Y → Fin 3 → ℝ} {V : Y → SpinorPair} {y : MonopoleFloer.Field Y},
      IsStationary G'.isFrame (fun y => G'.vector (m y) y) (fun _ => (r • G'.field, 0)) y →
      IsNearbyOver G.isFrame (fun y => G.vector (m y) y) v n τ √r (A √r) (φ √r) O V y →
      ∀ p ∈ B, ‖(V p).snd‖ ≤ δ * √r := by
  obtain ⟨K, τ₀, τ₁, hτ₀, hτ₁, hτ₁', hx⟩ := hx
  have hn (G : ExactField o) := ExactField.direction_eq (G := G) hm1
  have hK (G : ExactField o) := exists_norm_snd_le_of_isStationary (he := G.isFrame)
    (u := fun y => G.vector (m y) y) (by rwa [hn]) (by rwa [hn]) G.contMDiff
  obtain ⟨K₁, hK₁, h1⟩ := hK G
  obtain ⟨K₂, hK₂, h2⟩ := hK G'
  obtain ⟨C, hC⟩ := exists_norm_snd_sub_le G.isFrame (fun y => G.vector (m y) y) (by rwa [hn]) hB
    h.isOpen hBO (hK₁.trans (le_max_left _ K₂))
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = max τ τ₁ := ⟨_, rfl⟩
  have hσ1 : τ ≤ σ ∧ τ₁ ≤ σ := hσ ▸ ⟨le_max_left _ _, le_max_right _ _⟩
  have hσ2 : σ < 1 / 2 := hσ ▸ max_lt hτ (by linarith)
  filter_upwards [hs, Real.tendsto_sqrt_atTop.eventually hx, eventually_ge_atTop 1,
    Real.tendsto_sqrt_atTop.eventually ((tendsto_rpow_atTop
      (by linarith : 0 < 1 / 4 - σ / 2)).eventually_ge_atTop ((|C| + 1) / δ))] with
        r hs hx hr hrδ v n V y hy hV p hp
  obtain ⟨v₀, m₀, V₀, -, h3, h4⟩ := hx
  rw [Real.sq_sqrt (by positivity)] at h4
  have hr1 : 1 ≤ √r := Real.one_le_sqrt.2 hr
  have h5 {v n : Y → Fin 3 → ℝ} {V : Y → SpinorPair} {τ : ℝ} (hV : Continuous V) (hτ : τ ≤ σ)
      (h : IsSlowlySmall G.isFrame (fun y => G.vector (m y) y) (fun _ => v) (fun _ => n) τ √r
        (fun _ _ => 1) fun _ => V) : l4Norm G.frame V ≤ √r ^ (σ - 1 / 2) :=
    (windowFour_const G.isFrame hV 0).symm.trans_le ((h 0).1.trans
      (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)))
  have h6 := hC hr1 (hτ₀.le.trans (hτ₁.trans hσ1.2)) h4.contMDiff hV.contMDiff
    (h5 h4.contMDiff.continuous hσ1.2 h3) (h5 hV.contMDiff.continuous hσ1.1 hV.isSlowlySmall)
    (fun y _ => ⟨h4.form_eq y, h4.spinor_eq y⟩)
    (fun p hp => ⟨hV.form_eq p hp, hV.spinor_eq p hp⟩) (by
      rintro z (rfl | rfl)
      · refine ⟨hs.smooth.2, fun p _ => ?_⟩
        obtain ⟨h7, h8⟩ := h1 r hr _ hs p
        exact ⟨h7.trans (by gcongr; exact le_max_left _ _),
          fun k => (h8 k).trans (by gcongr; exact le_max_left _ _)⟩
      · refine ⟨hy.smooth.2, fun p hp => ?_⟩
        obtain ⟨h7, h8⟩ := h2 r hr _ hy p
        exact ⟨h7.trans (by gcongr; exact le_max_right _ _), fun k => by
          rw [spinorDeriv_eq_of_isSameOn h hp]
          exact (h8 k).trans (by gcongr; exact le_max_right _ _)⟩) p hp
  have h7 : ‖(V₀ p).snd‖ ≤ √r ^ (3 / 4 + σ / 2) :=
    (WithLp.norm_snd_le _ _).trans ((h4.norm_le p).trans
      (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)))
  have h8 : √r = √r ^ (1 / 4 - σ / 2) * √r ^ (3 / 4 + σ / 2) := by
    rw [← Real.rpow_add (by positivity)]
    norm_num
  have h9 : ‖(V p).snd‖ ≤ (|C| + 1) * √r ^ (3 / 4 + σ / 2) := by
    have h10 := norm_le_norm_add_norm_sub' (V p).snd (V₀ p).snd
    have h11 := mul_le_mul_of_nonneg_right (le_abs_self C)
      (by positivity : 0 ≤ √r ^ (3 / 4 + σ / 2))
    linarith
  refine h9.trans ?_
  rw [div_le_iff₀ hδ] at hrδ
  nth_rw 2 [h8]
  rw [← mul_assoc, mul_comm δ]
  gcongr

end HeegaardPlug

end SeibergWitten
