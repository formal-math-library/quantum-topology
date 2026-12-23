/-
The decay of monopoles of bounded energy along the ends of a datum.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndEnergy
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.ChangeField
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.Reference
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.Control

/-!
# Decay along the ends of a datum

The square of the curvature along an end is at most a multiple of the energy, so for a bound of
the energy on the ends every monopole of a datum, read in the coordinates of an end in the
turned frame, is close to the constant solution at a fixed depth and in the unitary gauge its
energy on pieces of length two falls off exponentially.  Constants and depth depend on the bound
and on the slice nets, strength and injectivity bound of the datum only, not on the datum itself,
the field or the monopole.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_decay_endChart`: the decay.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)

/-- The integrand of the energy on the ends is continuous. -/
theorem continuous_endEnergy {u : P.Field} (hu : IsEndField d.isFrame d.endField u)
    {f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ f) :
    Continuous fun x => ∑ j, ‖spinorDeriv d.isFrame u x (f x).2 (f x).1
        (fun l => (frameDeriv d.frame l f x).1) j‖ ^ 2
      + (‖(f x).1‖ ^ 2 - 4 * d.strength) ^ 2 / 8
      + 2 * d.strength * normalBetaSq (direction d.isFrame u x) (f x).1 := by
  have hdir := contMDiff_direction d.isFrame u hu.contMDiff hu.ne_zero
  have hψ : Continuous fun x => (f x).1 := continuous_fst.comp hf.continuous
  have hD := fun j => continuous_spinorDeriv_of_contMDiff hdir hf j
  have hI := Quaternion.continuous_imI.comp hψ
  have hJ := Quaternion.continuous_imJ.comp hψ
  have hK := Quaternion.continuous_imK.comp hψ
  have hn := hdir.continuous
  simp only [normalBetaSq, Function.comp_def] at *
  fun_prop

/-- It is not negative. -/
theorem endEnergy_nonneg {u : P.Field} (hu : IsEndField d.isFrame d.endField u)
    (f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)) (x : P.carrier) :
    0 ≤ ∑ j, ‖spinorDeriv d.isFrame u x (f x).2 (f x).1
        (fun l => (frameDeriv d.frame l f x).1) j‖ ^ 2
      + (‖(f x).1‖ ^ 2 - 4 * d.strength) ^ 2 / 8
      + 2 * d.strength * normalBetaSq (direction d.isFrame u x) (f x).1 := by
  have h := normalBetaSq_nonneg (n := direction d.isFrame u x)
    ((Fin.sum_univ_three fun k => direction d.isFrame u x k ^ 2).symm.trans
      (sum_sq_direction d.isFrame u (hu.ne_zero x))) (f x).1
  have := d.strength_pos.le
  positivity

/-- **Monopoles of bounded energy decay along the ends**, uniformly in the datum, the field and
the monopole. -/
theorem exists_decay_endChart {r : ℝ} (hr : 0 < r)
    {𝓛 : Fin P.numEnds → Set (Set (Fin 3 → ℝ))} (i : Fin P.numEnds) (h𝓛 : HasSliceNets (𝓛 i))
    (B₀ : ℝ) :
    ∃ δ θ B : ℝ, 0 < δ ∧ 0 < θ ∧ θ < 1 ∧ 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ E₀ : ℝ, ∃ D : ℝ,
      ∀ d : P.PreData b, d.IsControlled r 𝓛 B₀ → ∀ (u : P.Field) (f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)),
        IsEndField d.isFrame d.endField u →
        IsEndMonopole d.isFrame u (d.form u) d.reference f →
        (∀ x, 1 < d.exhaustion x →
          direction d.isFrame u x = direction d.isFrame d.endField x) →
        IntegrableOn (fun x => ∑ j, ‖spinorDeriv d.isFrame u x (f x).2 (f x).1
            (fun l => (frameDeriv d.frame l f x).1) j‖ ^ 2
          + (‖(f x).1‖ ^ 2 - 4 * d.strength) ^ 2 / 8
          + 2 * d.strength * normalBetaSq (direction d.isFrame u x) (f x).1)
          {x | 0 < d.exhaustion x} (frameVolume d.frame) →
        ∫ x in {x | 0 < d.exhaustion x}, (∑ j, ‖spinorDeriv d.isFrame u x (f x).2 (f x).1
            (fun l => (frameDeriv d.frame l f x).1) j‖ ^ 2
          + (‖(f x).1‖ ^ 2 - 4 * d.strength) ^ 2 / 8
          + 2 * d.strength * normalBetaSq (direction d.isFrame u x) (f x).1)
          ∂frameVolume d.frame ≤ E₀ →
        (∀ y : Fin 3 → ℝ, D ≤ y 2 →
          |alphaSq (flatReading d.isFrame d.endField f (d.endChart i y)).1 - 4 * d.strength| ≤ ε ∧
          pairing (unitaryField d.strength
              (fun z => (flatReading d.isFrame d.endField f (d.endChart i z)).1)
              (fun z => (flatReading d.isFrame d.endField f (d.endChart i z)).2) y)
            (unitaryField d.strength
              (fun z => (flatReading d.isFrame d.endField f (d.endChart i z)).1)
              (fun z => (flatReading d.isFrame d.endField f (d.endChart i z)).2) y) ≤
            (5 + 12 / r) * ε) ∧
        ∀ (k : ℕ) (t : ℝ), 1 ≤ k → D + 2 * k ≤ t →
          neckEnergy (d.endCoord i).symm (unitaryField d.strength
            (fun z => (flatReading d.isFrame d.endField f (d.endChart i z)).1)
            fun z => (flatReading d.isFrame d.endField f (d.endChart i z)).2) t (t + 2) ≤
              B * θ ^ k * ε := by
  obtain ⟨δ, θ, B, hδ, hθ, hθ1, hB, h⟩ :=
    exists_neckEnergy_le_of_end_of_sliceNets (I := 𝓡 3) (M := P.carrier) hr h𝓛
  refine ⟨δ, θ, B, hδ, hθ, hθ1, hB, fun ε hε hεδ E₀ => ?_⟩
  set N := ⌈B₀⌉₊
  obtain ⟨D, hD⟩ := h ε hε hεδ ((N + 1 : ℝ) ^ 2 * ((1 + (4 * r + 112) / (4 * r)) * E₀))
  refine ⟨D, fun d hd u f hu hf hdir hint hE => ?_⟩
  obtain rfl := hd.strength_eq
  set c := 1 + (4 * d.strength + 112) / (4 * d.strength)
  set U : Set P.carrier := {x | 1 < d.exhaustion x}
  have hUo : IsOpen U := isOpen_lt continuous_const d.contMDiff_exhaustion.continuous
  have hU0 : U ⊆ {x | 0 < d.exhaustion x} := fun x (hx : 1 < _) =>
    show 0 < d.exhaustion x from one_pos.trans hx
  have hU := d.isRotatedFlatRegion.mono hUo hU0
  have hN : ∀ y z : Fin 3 → ℝ, d.endChart i y = d.endChart i z →
      |(z - y) 0| * N ≤ 1 → |(z - y) 1| * N ≤ 1 → z = y := fun y z => hd.eq_of_endChart_eq_nat i
  set Φ := d.endChart i
  have hΦU : MapsTo Φ {y : Fin 3 → ℝ | 0 < y 2} U := d.mapsTo_endChart i
  have hO : IsOpen {y : Fin 3 → ℝ | 0 < y 2} := isOpen_lt continuous_const (continuous_apply 2)
  have hΦd : ∀ y : Fin 3 → ℝ, 0 < y 2 → ∀ k,
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Φ y (Pi.single k 1) =
        flatField d.isFrame d.endField k (Φ y) := fun y hy => d.mfderiv_endChart i hy
  have hne : P.numEnds ≠ 0 := (Fin.pos i).ne'
  have hηy := fun (y : Fin 3 → ℝ) (hy : 0 < y 2) => (hU.flatReading_reference
    d.isEndField.contMDiff d.isEndField.ne_zero hO (d.contMDiff_endChart i).contMDiffOn hΦU hΦd
    d.contMDiff_reference.contMDiffOn (fun x hx => d.reference_equation x (hU0 hx))
    d.strength_pos (fun x hx => d.reference_spinor x (hU0 hx)) hy).2
  have hη : ∀ x ∈ U, ∀ k, d.form d.endField x ![flatField d.isFrame d.endField (k + 1) x,
      flatField d.isFrame d.endField (k + 2) x] = d.strength * (Pi.single 0 1 : Fin 3 → ℝ) k := by
    intro x hx
    obtain ⟨j, y, hy, rfl⟩ := d.exists_endChart_eq hx
    exact (hU.flatReading_reference d.isEndField.contMDiff d.isEndField.ne_zero hO
      (d.contMDiff_endChart j).contMDiffOn (d.mapsTo_endChart j)
      (fun z hz => d.mfderiv_endChart j hz) d.contMDiff_reference.contMDiffOn
      (fun x hx => d.reference_equation x (hU0 hx)) d.strength_pos
      (fun x hx => d.reference_spinor x (hU0 hx)) hy).2
  set y₀ : Fin 3 → ℝ := Pi.single 2 1
  have hy₀ : 0 < y₀ 2 := by simp [y₀]
  set η₀ : (z : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) z [⋀^Fin 2]→L[ℝ] ℝ := fun _ =>
    (d.form d.endField (Φ y₀)).compContinuousLinearMap (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Φ y₀)
  have hη₀ : ∀ z k, η₀ z ![stdFrame (k + 1) z, stdFrame (k + 2) z] =
      d.strength * (Pi.single 0 1 : Fin 3 → ℝ) k := fun z k => by
    rw [← hηy y₀ hy₀ k]
    show (d.form d.endField (Φ y₀)) ((mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Φ y₀) ∘
      ![stdFrame (k + 1) z, stdFrame (k + 2) z]) = _
    congr 1
    funext l
    have hs : ∀ j, stdFrame j z = Pi.single j 1 := fun j => by
      simp [stdFrame, diagFrame]
      rfl
    fin_cases l <;> simp [hs, hΦd _ hy₀] <;> rfl
  have heq : ∀ x ∈ U, seibergWittenAt d.isFrame d.endField (d.form d.endField) x
      (f x, fun j => frameDeriv d.frame j f x) = 0 := fun x hx => by
    rw [← seibergWittenAt_congr_direction (eventually_of_mem (hUo.mem_nhds hx) hdir),
      ← d.form_eq hne u]
    exact hf.equation x
  refine And.imp (fun hclose y hy => ⟨(hclose y hy).1, (hclose y hy).2.2.2.1⟩) id
    (hD (d.endCoord i).symm (d.endCoord_symm_two i) _ (hd.endPeriods_mem i)
      (fun l => d.endPeriods_two i) (fun k hk => d.single_mem_endPeriods i hk)
      d.frame d.isFrame d.endField U hU d.isEndField.contMDiff
      d.isEndField.ne_zero Φ (d.contMDiff_endChart i).contMDiffOn hΦU hΦd
      (fun l hl y _ => d.endChart_add i hl y) (d.form d.endField) hη η₀ hη₀ f
      hf.contMDiff.contMDiffOn heq fun hm p q z z' hz hzz' => ?_)
  set G := fun x => ∑ j, ‖spinorDeriv d.isFrame u x (f x).2 (f x).1
      (fun l => (frameDeriv d.frame l f x).1) j‖ ^ 2
    + (‖(f x).1‖ ^ 2 - 4 * d.strength) ^ 2 / 8
    + 2 * d.strength * normalBetaSq (direction d.isFrame u x) (f x).1
  have hG0 : ∀ x, 0 ≤ G x := d.endEnergy_nonneg hu f
  have hc : 0 ≤ c := by
    have := d.strength_pos
    positivity
  have hbox : ∀ y ∈ Icc ![p, q, z] ![p + 1, q + 1, z'], 1 < y 2 := fun y hy =>
    hz.trans_le (hy.1 2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((setIntegral_mono_set hint (ae_of_all _ hG0) hU0.eventuallyLE).trans hE) hc) (by positivity))
  rw [← integral_const_mul]
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _)
      ((continuous_const.mul ((d.continuous_endEnergy hu hf.contMDiff).comp
        (d.contMDiff_endChart i).continuous)).integrableOn_Icc (a := ![p, q, z])
        (b := ![p + 1, q + 1, z'])) ?_)
    (hU.setIntegral_box_le hO (d.contMDiff_endChart i).contMDiffOn hΦU hΦd
      (fun y _ y' _ => hN y y') (fun y hy => one_pos.trans (hbox y hy))
      ((hint.mono_set hU0).const_mul c) fun x _ => mul_nonneg hc (hG0 x))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  have hy1 := hbox y hy
  have hx : Φ y ∈ U := hΦU (show (0 : ℝ) < y 2 by linarith)
  simp only [hU.alphaSq_sub_betaSq_flatReading f hx]
  have h1 := curvature_sq_le_energy d.strength_pos (n := direction d.isFrame d.endField (Φ y))
    ((Fin.sum_univ_three fun k => direction d.isFrame d.endField (Φ y) k ^ 2).symm.trans
      (sum_sq_direction d.isFrame d.endField (d.isEndField.ne_zero _))) (hm y hy1)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hc)
  rw [← hdir _ hx]
  exact add_le_add_left (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => sq_nonneg _)) _

end SeibergWitten.TorsionSide.TorusManifold.PreData
