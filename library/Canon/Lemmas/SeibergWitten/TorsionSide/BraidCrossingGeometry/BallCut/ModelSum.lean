/-
The sum model of a box, into a filling of its crossing circle.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.ModelSouth

/-!
# The model into the filling

Let `E` map the box less the crossing circle to a manifold in which the circle's tube is filled
along its parallel by the tube `c` of a core.  Composed with the model, and continued across the
southern meridian by the core, this is a local diffeomorphism of the box off the two poles, onto
the image of `E` and the core and one to one in one period of the angle.

## Main definitions

* `SeibergWitten.TorsionSide.BallCut.sumDomain`, `BallCut.sumMap`: the domain and the map.

## Main results

* `SeibergWitten.TorsionSide.BallCut.isLocalDiffeomorphAt_sumMap`,
  `SeibergWitten.TorsionSide.BallCut.injOn_sumMap`, `SeibergWitten.TorsionSide.BallCut.surjOn_sumMap`:
  it is such a map.
-/

open Set Filter Complex Kirby.CrossingCircle
open scoped ContDiff Topology Manifold

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

/-- The box off the poles, where the angle stays within two periods. -/
def sumDomain (R : ℝ) : Set (ℝ × ℂ) :=
  {p | 0 < poleDist (toBall p) ∧ |turnAngle R (modelLatitude p)| < 2 * Real.pi}

open Classical in
/-- The model into the filling, with the core along the southern meridian. -/
def sumMap {α : Type*} (E c : ℝ × ℂ → α) (e R s₁ : ℝ) (p : ℝ × ℂ) : α :=
  if p ∈ modelNorth then E (modelMap e R p) else c (-s₁ * turnAngle R (modelLatitude p), 0)

theorem contDiffAt_modelLatitude {p : ℝ × ℂ} (hp : 0 < poleDist (toBall p)) :
    ContDiffAt ℝ ∞ modelLatitude p := by
  have hb : ContDiffAt ℝ ∞ toBall p := contDiff_toBall.contDiffAt
  have hre : ContDiffAt ℝ ∞ (fun p => (toBall p).1.re) p := reCLM.contDiff.contDiffAt.comp p hb.fst
  have hd : ContDiffAt ℝ ∞ (fun p => poleDist (toBall p)) p :=
    ((hb.snd.norm_sq ℝ).add (hre.pow 2)).sqrt fun h => by simp [poleDist, h] at hp
  exact contDiff_spread.contDiffAt.comp p
    ((ContDiffAt.comp (g := axisGain) p contDiff_axisGain.contDiffAt (hre.div hd hp.ne')).prodMk
      ((imCLM.contDiff.contDiffAt.comp p hb.fst).div hd hp.ne'))

theorem modelNorth_subset_poleDist {p : ℝ × ℂ} (hp : p ∈ modelNorth) :
    0 < poleDist (toBall p) := by
  by_contra! h
  have h0 : poleDist (toBall p) = 0 := le_antisymm h (Real.sqrt_nonneg _)
  rw [poleDist, Real.sqrt_eq_zero (by positivity)] at h0
  have hre : (toBall p).1.re = 0 := by nlinarith [sq_nonneg ‖(toBall p).2‖]
  simp only [modelNorth, mem_ofPred_eq, hre] at hp
  linarith

theorem isOpen_sumDomain {R : ℝ} (hR : 0 < R) : IsOpen (sumDomain R) := by
  refine isOpen_iff_mem_nhds.2 fun p ⟨hp, hσ⟩ => ?_
  have hd : Continuous fun p => poleDist (toBall p) :=
    Real.continuous_sqrt.comp ((contDiff_toBall.continuous.snd.norm.pow 2).add
      ((reCLM.continuous.comp contDiff_toBall.continuous.fst).pow 2))
  filter_upwards [hd.continuousAt.eventually (Ioi_mem_nhds hp),
    (((contDiff_turnAngle hR).continuous.continuousAt.comp
      (contDiffAt_modelLatitude hp).continuousAt).abs).eventually (Iio_mem_nhds hσ)] with q h1 h2
  exact ⟨h1, h2⟩

/-- Off the north and the poles are the southern meridian. -/
theorem south_of_notMem_modelNorth {p : ℝ × ℂ} (hp : 0 < poleDist (toBall p))
    (hn : p ∉ modelNorth) : (toBall p).1.re < 0 ∧ southDirection p = 0 := by
  simp only [modelNorth, mem_ofPred_eq, not_lt] at hn
  have hc : (toBall p).1.re < 0 := by linarith
  refine ⟨hc, ?_⟩
  have hsq : poleDist (toBall p) ^ 2 ≤ (toBall p).1.re ^ 2 := by nlinarith
  rw [poleDist, Real.sq_sqrt (by positivity)] at hsq
  have hη : (toBall p).2 = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg (toBall p).2])
  simp [southDirection, latLong, flipNorth, hη]

variable {e R : ℝ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {E c : ℝ × ℂ → Y} {s₁ s₂ : ℤˣ}

theorem modelMap_notMem_crossingCircle (hR : 0 < R) {p : ℝ × ℂ} (hp : p ∈ modelNorth)
    (hσ : |turnAngle R (modelLatitude p)| < 2 * Real.pi)
    (hM : modelRatio e R (modelLatitude p) ≠ 0) : modelMap e R p ∉ crossingCircle := by
  rintro ⟨hu, hz⟩
  have hb : toBall (modelMap e R p) = aimPoint (turnAngle R (modelLatitude p))
      (modelRatio e R (modelLatitude p) • (gainMap (latLong (toBall p))).2) := by
    rw [← gainMap_latLong_fst hp]
    refine toBall_ofBall (norm_aimPoint _ _) (aimPoint_re_lt ?_)
    exact (gainMap_latLong_snd_ne_zero_or hR hp hσ).imp
      (smul_ne_zero (by rwa [gainMap_latLong_fst hp])) id
  have h9 : levelOf ((3 : ℝ) ^ 2) = 9 := by
    rw [show (3 : ℝ) ^ 2 = levelHeight 9 by rw [levelHeight_of_mem] <;> norm_num,
      levelOf_levelHeight (by norm_num)]
  have h0 : (toBall (modelMap e R p)).1 = 0 := by
    simp only [toBall, hu, hz, h9]
    norm_num
  rw [hb] at h0
  simp [aimPoint] at h0
  exact (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + _ by positivity)).ne' h0

/-- The hypotheses on the map and the core. -/
structure IsFilling (E c : ℝ × ℂ → Y) (s₁ s₂ : ℤˣ) : Prop where
  isLocalDiffeomorphAt : ∀ q ∉ crossingCircle,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ E q
  isLocalDiffeomorphAt_core : ∀ q, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ c q
  periodic : ∀ t w, c (t + 2 * Real.pi, w) = c (t, w)
  formula : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → E (tubeCoord (t, w)) =
    c (((s₁ : ℤ) : ℝ) * arg w, ‖w‖ • exp ((((s₂ : ℤ) : ℝ) * t : ℝ) * I))
  injOn : InjOn E crossingCircleᶜ
  apply_ne_core : ∀ q ∉ crossingCircle, ∀ t, E q ≠ c (t, 0)
  core_injective : ∀ t t', c (t, 0) = c (t', 0) → ∃ k : ℤ, t - t' = k * (2 * Real.pi)

/-- **The sum map is a local diffeomorphism off the poles.** -/
theorem isLocalDiffeomorphAt_sumMap (hE : IsFilling E c s₁ s₂) (hR : 0 < R)
    (hM : ∀ f, |turnAngle R f| < 2 * Real.pi →
      0 < modelRatio e R f ∧ ContDiffAt ℝ ∞ (modelRatio e R) f)
    {p : ℝ × ℂ} (hp : p ∈ sumDomain R) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (sumMap E c e R ((s₁ : ℤ) : ℝ)) p := by
  have hnhds := (isOpen_sumDomain hR).mem_nhds hp
  by_cases hn : p ∈ modelNorth
  · have hev : ∀ᶠ q in 𝓝 p, q ∈ modelNorth ∧ q ∈ sumDomain R :=
      Filter.inter_mem (isOpen_modelNorth.mem_nhds hn) hnhds
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (f := E ∘ modelMap e R) ?_ (hev.mono fun q hq => (if_pos hq.1).symm)
    refine IsLocalDiffeomorphAt.comp (J := 𝓘(ℝ, ℝ × ℂ)) (K := 𝓡 3) (P := Y) ?_
      (hE.isLocalDiffeomorphAt _ (modelMap_notMem_crossingCircle hR hn hp.2 (hM _ hp.2).1.ne'))
    refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective ?_
      ((contDiffAt_modelMap hR hn hp.2 (hM _ hp.2).2 (hM _ hp.2).1.ne').differentiableAt
        (by simp)).hasFDerivAt
      (bijective_fderiv_modelMap hR hn hp.2 (hM _ hp.2).2 (hM _ hp.2).1.ne')
    exact hev.mono fun q hq =>
      contDiffAt_modelMap hR hq.1 hq.2.2 (hM _ hq.2.2).2 (hM _ hq.2.2).1.ne'
  · obtain ⟨hc, h0⟩ := south_of_notMem_modelNorth hp.1 hn
    have hs : p ∈ modelSouth e R := ⟨hc, hp.2, by rw [h0, norm_zero, mul_zero]; exact (hM _ hp.2).1⟩
    have hev : ∀ᶠ q in 𝓝 p, q ∈ modelSouth e R ∧ q ∈ sumDomain R :=
      Filter.inter_mem ((isOpen_modelSouth hR fun f hf => (hM f hf).2.continuousAt).mem_nhds hs)
        hnhds
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (f := c ∘ southMap e R ((s₁ : ℤ) : ℝ) ((s₂ : ℤ) : ℝ)) ?_ (hev.mono fun q hq => ?_)
    · refine IsLocalDiffeomorphAt.comp (J := 𝓘(ℝ, ℝ × ℂ)) (K := 𝓡 3) (P := Y) ?_
        (hE.isLocalDiffeomorphAt_core _)
      refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective ?_
        ((contDiffAt_southMap hR hs _ _ (hM _ hp.2).2).differentiableAt (by simp)).hasFDerivAt
        (bijective_fderiv_southMap hR hs ?_ ?_ fun f hf => (hM f hf).2)
      · exact hev.mono fun q hq => contDiffAt_southMap hR hq.1 _ _ (hM _ hq.1.2.1).2
      · rcases Int.units_eq_one_or s₁ with h | h <;> simp [h]
      · rcases Int.units_eq_one_or s₂ with h | h <;> simp [h]
    · by_cases hq' : q ∈ modelNorth
      · rw [sumMap, if_pos hq', Function.comp_apply,
          apply_modelMap_eq_southMap hE.periodic hE.formula hq' hq.1]
      · rw [sumMap, if_neg hq', Function.comp_apply, southMap,
          (south_of_notMem_modelNorth hq.2.1 hq').2]
        simp [signConj]

/-- One period of the angle. -/
def onePeriod (R : ℝ) : Set (ℝ × ℂ) :=
  {p | 0 < poleDist (toBall p) ∧ turnAngle R (modelLatitude p) ∈ Ico (-Real.pi) Real.pi}

theorem abs_lt_of_mem_period {σ : ℝ} (hσ : σ ∈ Ico (-Real.pi) Real.pi) : |σ| < 2 * Real.pi :=
  abs_lt.2 ⟨by linarith [hσ.1, Real.pi_pos], by linarith [hσ.2, Real.pi_pos]⟩

/-- **The sum map is one to one in one period.** -/
theorem injOn_sumMap (hE : IsFilling E c s₁ s₂) (hR : 0 < R)
    (hM : ∀ f, |turnAngle R f| < 2 * Real.pi →
      0 < modelRatio e R f ∧ ContDiffAt ℝ ∞ (modelRatio e R) f) :
    InjOn (sumMap E c e R ((s₁ : ℤ) : ℝ)) (onePeriod R) := by
  rintro p ⟨hp, hσ⟩ q ⟨hq, hσ'⟩ h
  have hne : ∀ f, turnAngle R f ∈ Ico (-Real.pi) Real.pi → modelRatio e R f ≠ 0 := fun f hf =>
    (hM f (abs_lt_of_mem_period hf)).1.ne'
  have hoff : ∀ p ∈ modelNorth, turnAngle R (modelLatitude p) ∈ Ico (-Real.pi) Real.pi →
      modelMap e R p ∉ crossingCircle := fun p hp hσ =>
    modelMap_notMem_crossingCircle hR hp (abs_lt_of_mem_period hσ) (hne _ hσ)
  by_cases hn : p ∈ modelNorth <;> by_cases hn' : q ∈ modelNorth <;>
    simp only [sumMap, hn, hn', if_true, if_false] at h
  · exact injOn_modelMap hR hne ⟨hn, hσ⟩ ⟨hn', hσ'⟩ (hE.injOn (hoff p hn hσ) (hoff q hn' hσ') h)
  · exact absurd h (hE.apply_ne_core _ (hoff p hn hσ) _)
  · exact absurd h.symm (hE.apply_ne_core _ (hoff q hn' hσ') _)
  · obtain ⟨k, hk⟩ := hE.core_injective _ _ h
    obtain rfl : k = 0 := by
      have hpi := Real.pi_pos
      have hs : ((s₁ : ℤ) : ℝ) = 1 ∨ ((s₁ : ℤ) : ℝ) = -1 := by
        rcases Int.units_eq_one_or s₁ with h | h <;> simp [h]
      rcases le_or_gt k (-1) with hk1 | hk1
      · exfalso
        have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
        rcases hs with hs | hs <;> rw [hs] at hk <;> nlinarith [hσ.1, hσ.2, hσ'.1, hσ'.2]
      rcases le_or_gt 1 k with hk2 | hk2
      · exfalso
        have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk2
        rcases hs with hs | hs <;> rw [hs] at hk <;> nlinarith [hσ.1, hσ.2, hσ'.1, hσ'.2]
      omega
    rw [Int.cast_zero, zero_mul, sub_eq_zero,
      mul_right_inj' (neg_ne_zero.2 (Int.cast_ne_zero.2 s₁.ne_zero))] at hk
    obtain ⟨hcp, hdp⟩ := south_of_notMem_modelNorth hp hn
    obtain ⟨hcq, hdq⟩ := south_of_notMem_modelNorth hq hn'
    have hx : (latLong (flipNorth (toBall p))).1 = (latLong (flipNorth (toBall q))).1 := by
      have he := (bijective_turnAngle hR).1 hk
      rw [modelLatitude_of_neg hcp, modelLatitude_of_neg hcq] at he
      exact (bijective_spread (by norm_num) (by norm_num)).1 he
    have hv : latLong (flipNorth (toBall p)) = latLong (flipNorth (toBall q)) :=
      Prod.ext hx (hdp.trans hdq.symm)
    have hf := congrArg (ofBall ∘ flipNorth ∘ unLatLong) hv
    simpa [unLatLong_latLong (sq_norm_flipNorth p) (flipNorth_pos hcp),
      unLatLong_latLong (sq_norm_flipNorth q) (flipNorth_pos hcq), flipNorth_flipNorth,
      ofBall_toBall] using hf

/-- **The sum map covers the image and the core in one period.** -/
theorem surjOn_sumMap (hE : IsFilling E c s₁ s₂) (hR : 0 < R)
    (hM : ∀ f, |turnAngle R f| < 2 * Real.pi →
      0 < modelRatio e R f ∧ ContDiffAt ℝ ∞ (modelRatio e R) f) :
    SurjOn (sumMap E c e R ((s₁ : ℤ) : ℝ)) (onePeriod R)
      (E '' crossingCircleᶜ ∪ range fun t => c (t, 0)) := by
  rintro y (⟨t, ht, rfl⟩ | ⟨t, rfl⟩)
  · obtain ⟨p, ⟨hp, hσ⟩, rfl⟩ := surjOn_modelMap hR
      (fun f hf => (hM f (abs_lt_of_mem_period hf)).1.ne') ht
    exact ⟨p, ⟨modelNorth_subset_poleDist hp, hσ⟩, if_pos hp⟩
  · have hs : ((s₁ : ℤ) : ℝ) * ((s₁ : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or s₁ with h | h <;> simp [h]
    set σ := toIcoMod Real.two_pi_pos (-Real.pi) (-((s₁ : ℤ) : ℝ) * t) with hσdef
    have hσ : σ ∈ Ico (-Real.pi) Real.pi := by
      have := toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) (-((s₁ : ℤ) : ℝ) * t)
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at this
      exact this
    obtain ⟨f, hf⟩ := (bijective_turnAngle hR).2 σ
    obtain ⟨x, hx⟩ := (bijective_spread (g := 33 / 32) (by norm_num) (by norm_num)).2 f
    set v := flipNorth (unLatLong (x, 0)) with hv
    have hroot : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hre : v.1.re = -(√(1 + x ^ 2))⁻¹ := by simp [v, flipNorth, unLatLong, northShare]
    have hnorm : ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 = 1 := by
      have hp : (0 : ℝ) < 1 + x ^ 2 := by positivity
      simp only [v, flipNorth, norm_neg, Complex.norm_conj, unLatLong, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hp.le, northShare, norm_zero]
      rw [← Complex.normSq_eq_norm_sq, normSq_add_mul_I]
      field_simp
      ring
    have hb : toBall (ofBall v) = v :=
      toBall_ofBall hnorm (by rw [hre]; linarith [inv_pos.2 hroot])
    have hneg : (toBall (ofBall v)).1.re < 0 := by rw [hb, hre]; linarith [inv_pos.2 hroot]
    have hlat : modelLatitude (ofBall v) = f := by
      rw [modelLatitude_of_neg hneg, hb, hv, flipNorth_flipNorth, latLong_unLatLong]
      exact hx
    have hnot : ofBall v ∉ modelNorth := by
      simp only [modelNorth, mem_ofPred_eq, hb, not_lt]
      have h2 : v.2 = 0 := by simp [v, flipNorth, unLatLong]
      rw [poleDist, h2, hre]
      simp
    refine ⟨ofBall v, ⟨poleDist_pos hneg, by rw [hlat, hf]; exact hσ⟩, ?_⟩
    rw [sumMap, if_neg hnot, hlat, hf, hσdef]
    have hper : Function.Periodic (fun t => c (t, (0 : ℂ))) (2 * Real.pi) := fun t =>
      hE.periodic t 0
    obtain ⟨k, hk⟩ : ∃ k : ℤ, σ = -((s₁ : ℤ) : ℝ) * t - k * (2 * Real.pi) := by
      refine ⟨toIcoDiv Real.two_pi_pos (-Real.pi) (-((s₁ : ℤ) : ℝ) * t), ?_⟩
      rw [hσdef, toIcoMod, zsmul_eq_mul]
    rw [← hσdef, hk]
    show c (-((s₁ : ℤ) : ℝ) * (-((s₁ : ℤ) : ℝ) * t - k * (2 * Real.pi)), 0) = c (t, 0)
    rw [show -((s₁ : ℤ) : ℝ) * (-((s₁ : ℤ) : ℝ) * t - k * (2 * Real.pi)) =
      t + (((s₁ : ℤ) * k : ℤ) : ℝ) * (2 * Real.pi) by
        push_cast; linear_combination t * hs]
    exact hper.int_mul _ _

end SeibergWitten.TorsionSide.BallCut

end
