/-
The frames of the resolutions of two ends at a puncture.
-/
import Canon.Lemmas.Skein.FrameSign.BallFrame
import Canon.Lemmas.Skein.RogerYang.Classical.ArcReverse
import Canon.Lemmas.Skein.RogerYang.Classical.PunctureClosing

/-!
# The frames of the resolutions at a puncture

Inside a puncture ball the strands and the turning ribbons are standing ribbons, so the sign of
their frames depends on their ends alone.  On the axis the frames do not depend on the height.
Hence the new arc of a resolution has the sign of the first arc read backwards times the sign of
the second arc, on either side, and the closed band of a resolution has the sign of its arc.

## Main statements

* `Skein.RogerYang.IsPunctureBall.exists_mfderiv`: the differential of a puncture ball.
* `Skein.RogerYang.Classical.seg_rectFrame_resolutionArc`: the sign of a new arc.
* `Skein.RogerYang.Classical.bandLoop_resolutionStrip`: the sign of a closed band.
-/

open scoped Manifold ContDiff
open Set Function FundamentalGroup Skein.FrameSign
open Skein.RogerYang.Straighten

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {V : Set Sbar} {o : Manifold.Orientation (𝓡 2) Sbar} {v : Sbar}
  {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}

/-- The horizontal part of a point of a puncture ball does not depend on the height. -/
theorem IsPunctureBall.fst_eq (hB : IsPunctureBall o V v φ) (q : EuclideanSpace ℝ (Fin 3)) :
    (φ q).1 = (φ !₂[q 0, q 1, 0]).1 := by
  obtain ⟨-, ψ, h, -, -, hψ, -⟩ := hB
  simp [hψ]

/-- The axis of a puncture ball lies over the puncture. -/
theorem IsPunctureBall.fst_axis (hB : IsPunctureBall o V v φ) {q : EuclideanSpace ℝ (Fin 3)}
    (h0 : q 0 = 0) (h1 : q 1 = 0) : (φ q).1 = v := by
  obtain ⟨-, ψ, h, -, hψ0, hψ, -⟩ := hB
  simp [hψ, h0, h1, hψ0]

/-- **The differential of a puncture ball** is the product of the differential of the chart of
the surface and a positive factor of the heights. -/
theorem IsPunctureBall.exists_mfderiv (hB : IsPunctureBall o V v φ) :
    ∃ (P : ℝ × ℝ → (ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))) (r : ℝ → ℝ), (∀ z, 0 < r z) ∧
      ∀ (q w : EuclideanSpace ℝ (Fin 3)),
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) φ q w :
        EuclideanSpace ℝ (Fin 2) × ℝ) = (P (q 0, q 1) (w 0, w 1), r (q 2) * w 2) := by
  obtain ⟨hball, ψ, h, hmono, -, hψ, -⟩ := hB
  have hψs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ ψ := by
    have e : ψ = fun p : ℝ × ℝ => (φ !₂[p.1, p.2, 0]).1 := funext fun p => by simp [hψ]
    rw [e]
    exact contMDiff_fst.comp (hball.1.comp (f := fun p : ℝ × ℝ => !₂[p.1, p.2, 0])
      ((contDiff_piLp (p := 2)).2 fun k => by fin_cases k <;> simp <;> fun_prop).contMDiff)
  have hhd : Differentiable ℝ h := by
    have e : h = fun z : ℝ => (φ !₂[0, 0, z]).2 := funext fun z => by simp [hψ]
    have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ h := by
      rw [e]
      exact contMDiff_snd.comp (hball.1.comp (f := fun z : ℝ => !₂[0, 0, z])
        ((contDiff_piLp (p := 2)).2 fun k => by fin_cases k <;> simp <;> fun_prop).contMDiff)
    exact hs.contDiff.differentiable (by simp)
  let π₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))
  let π₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hφ : φ = fun q => (ψ (π₀ q), h (π₂ q)) := funext hψ
  have hval : ∀ (q w : EuclideanSpace ℝ (Fin 3)),
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) φ q w :
      EuclideanSpace ℝ (Fin 2) × ℝ) =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ψ (q 0, q 1) (w 0, w 1), deriv h (q 2) * w 2) := by
    intro q w
    have h1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 2) (ψ ∘ π₀) q :=
      (hψs.mdifferentiableAt (by simp)).comp q π₀.differentiableAt.mdifferentiableAt
    have h2 : HasFDerivAt (h ∘ π₂) (deriv h (π₂ q) • π₂) q :=
      (hhd _).hasDerivAt.comp_hasFDerivAt q π₂.hasFDerivAt
    rw [hφ]
    show (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun x => ((ψ ∘ π₀) x, (h ∘ π₂) x)) q w : EuclideanSpace ℝ (Fin 2) × ℝ) = _
    rw [mfderiv_prodMk h1 h2.differentiableAt.mdifferentiableAt,
      mfderiv_comp q (hψs.mdifferentiableAt (by simp))
        π₀.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, mfderiv_eq_fderiv, h2.fderiv,
      π₀.fderiv]
    rfl
  refine ⟨fun p => mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ψ p, deriv h, fun z => ?_, hval⟩
  refine (hmono.monotone.deriv_nonneg).lt_of_ne fun h0 => ?_
  have hz : ∀ w : EuclideanSpace ℝ (Fin 3),
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) φ !₂[0, 0, z] w :
        EuclideanSpace ℝ (Fin 2) × ℝ) = (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ψ (0, 0) (w 0, w 1), 0) :=
    fun w => (hval _ w).trans (by simp [← h0]; rfl)
  have key : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) φ !₂[0, 0, z]
      (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) × ℝ) = 0 := by
    refine (hz _).trans (Prod.ext ?_ rfl)
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ψ (0, 0))
      (by simp : ((!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) 0,
        (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) 1) = (0 : ℝ × ℝ))).trans (map_zero _)
  have e : (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) = 0 :=
    (hball.bijective_mfderiv _).1 (key.trans (map_zero _).symm)
  simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) e

namespace Classical

variable {τ : TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Sbar × ℝ) → Fin 3 → ℝ}

/-! ### Frames of bands read in other maps -/

/-- A part of the rectangle between two times. -/
theorem prod_subset_bandRect {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    Icc a b ×ˢ Icc (-1 : ℝ) 1 ⊆ bandRect :=
  prod_mono (Icc_subset_Icc ha hb) le_rfl

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The derivative of a rectangle on a part of it. -/
theorem mfderivWithin_part {B : ℝ × ℝ → Sbar × ℝ}
    (hB : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ B bandRect) {a b x : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) (hx : x ∈ Icc a b) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) B bandRect (x, 0) =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) B (Icc a b ×ˢ Icc (-1) 1) (x, 0) := by
  refine (mfderivWithin_subset (prod_subset_bandRect ha hb)
    (((uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc (by norm_num))) _
      (mk_zero_mem_rect hx)).uniqueMDiffWithinAt
    ((hB _ (prod_subset_bandRect ha hb (mk_zero_mem_rect hx))).mdifferentiableWithinAt
      (by simp))).symm

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The derivative of a rectangle that is a map into the domain of `φ` followed by `φ`. -/
theorem mfderivWithin_of_eqOn_comp (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ φ) {B : ℝ × ℝ → Sbar × ℝ}
    (hB : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ B bandRect) {a b x : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) (hx : x ∈ Icc a b) {P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hP : DifferentiableAt ℝ P (x, 0)) (he : EqOn B (φ ∘ P) (Icc a b ×ˢ Icc (-1) 1))
    (w : ℝ × ℝ) :
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) B bandRect (x, 0) w :
        EuclideanSpace ℝ (Fin 2) × ℝ) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) φ (P (x, 0))
        (fderiv ℝ P (x, 0) w) := by
  have hu := (((uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1))) _
    (mk_zero_mem_rect hx)).uniqueMDiffWithinAt
  rw [mfderivWithin_part hB ha hab hb hx,
    mfderivWithin_congr_of_mem he (mk_zero_mem_rect hx),
    mfderivWithin_eq_mfderiv hu ((hφ.mdifferentiableAt (by simp)).comp _ hP.mdifferentiableAt),
    mfderiv_comp _ (hφ.mdifferentiableAt (by simp)) hP.mdifferentiableAt, mfderiv_eq_fderiv]
  rfl

/-- A rectangle drawn in a chart has standing frames. -/
theorem rectFrame_of_eqOn_comp (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) τ)
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ φ)
    {B : ℝ × ℝ → Sbar × ℝ} (hB : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ B bandRect)
    {a b x : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hx : x ∈ Icc a b)
    {P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hP : DifferentiableAt ℝ P (x, 0))
    (he : EqOn B (φ ∘ P) (Icc a b ×ˢ Icc (-1) 1)) {s θ h : ℝ} (hs : 0 < s)
    (h1 : fderiv ℝ P (x, 0) (1, 0) = s • standingDir θ h)
    (h2 : fderiv ℝ P (x, 0) (0, 1) = !₂[0, 0, 1 / 4]) :
    rectFrame τ B (x, 0) = standingFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) τ φ 1 (P (x, 0), θ, h) := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) φ (P (x, 0))
  let A : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ := fun v => τ ⟨φ (P (x, 0)), L v⟩
  have e1 : A (s • standingDir θ h) = s • A (standingDir θ h) :=
    (congrArg (fun v => τ ⟨φ (P (x, 0)), v⟩) (L.map_smul s _)).trans (hτ.map_smul _ _ _)
  have h3 := flagFrame_smul_add (A (standingDir θ h)) (A !₂[0, 0, 1 / 4]) hs 0 one_pos
  rw [zero_smul, zero_add, one_smul] at h3
  rw [rectFrame, mfderivWithin_of_eqOn_comp hφ hB ha hab hb hx hP he,
    mfderivWithin_of_eqOn_comp hφ hB ha hab hb hx hP he, h1, h2, he (mk_zero_mem_rect hx)]
  refine Eq.trans ?_ h3
  exact congrArg (flagFrame · _) e1

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The derivative of a rectangle that is another one at affine times. -/
theorem mfderivWithin_of_eqOn_affine {A B : ℝ × ℝ → Sbar × ℝ}
    (hA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ A bandRect)
    (hB : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ B bandRect)
    {a b c w x : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hx : x ∈ Icc a b)
    (hm : ∀ y ∈ Icc a b, c + w * y ∈ Icc (0 : ℝ) 1)
    (he : ∀ q ∈ Icc a b ×ˢ Icc (-1 : ℝ) 1, B q = A (c + w * q.1, q.2)) (u : ℝ × ℝ) :
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) B bandRect (x, 0) u :
        EuclideanSpace ℝ (Fin 2) × ℝ) =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) A bandRect (c + w * x, 0)
        (w * u.1, u.2) := by
  let T : ℝ × ℝ → ℝ × ℝ := fun q => (c + w * q.1, q.2)
  have hT : HasFDerivAt T ((w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) (x, 0) :=
    ((hasFDerivAt_fst.const_mul w).const_add c).prodMk hasFDerivAt_snd
  have hu := (((uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1))) _
    (mk_zero_mem_rect hx))
  have hc : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (A ∘ T)
      (Icc a b ×ˢ Icc (-1) 1) (x, 0) =
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) A bandRect (T (x, 0))).comp
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) T (Icc a b ×ˢ Icc (-1) 1) (x, 0)) :=
    mfderivWithin_comp _ ((hA _ ⟨hm x hx, by norm_num, by norm_num⟩).mdifferentiableWithinAt
      (by simp)) hT.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
      (fun q hq => ⟨hm q.1 hq.1, hq.2⟩) hu.uniqueMDiffWithinAt
  rw [mfderivWithin_part hB ha hab hb hx,
    mfderivWithin_congr_of_mem (f := A ∘ T) he (mk_zero_mem_rect hx)]
  rw [mfderivWithin_eq_fderivWithin, hT.hasFDerivWithinAt.fderivWithin hu] at hc
  exact congrFun (congrArg DFunLike.coe hc) u

section Affine

variable {A B : ℝ × ℝ → Sbar × ℝ}
  (hA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ A bandRect)
  (hB : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ B bandRect)
  {a b c w x : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hx : x ∈ Icc a b)
  (hm : ∀ y ∈ Icc a b, c + w * y ∈ Icc (0 : ℝ) 1)
  (he : ∀ q ∈ Icc a b ×ˢ Icc (-1 : ℝ) 1, B q = A (c + w * q.1, q.2))
include hA hB ha hab hb hx hm he

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The velocity of a rectangle read at affine times. -/
theorem coreVelocity_of_eqOn_affine : coreVelocity B x = w • coreVelocity A (c + w * x) := by
  let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) A bandRect (c + w * x, 0)
  refine (mfderivWithin_of_eqOn_affine hA hB ha hab hb hx hm he (1, 0)).trans ?_
  change D (w * 1, 0) = w • D (1, 0)
  rw [← map_smul]
  congr 1
  ext <;> simp

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The slope of a rectangle read at affine times. -/
theorem endSlope_of_eqOn_affine : endSlope B x = w / |w| * endSlope A (c + w * x) := by
  rw [endSlope, endSlope, coreVelocity_of_eqOn_affine hA hB ha hab hb hx hm he, Prod.smul_fst,
    Prod.smul_snd, norm_smul, smul_eq_mul, Real.norm_eq_abs, mul_div_mul_comm]

/-- A rectangle read forwards has the same frames. -/
theorem rectFrame_of_eqOn_affine (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) τ) (hw : 0 < w) :
    rectFrame τ B (x, 0) = rectFrame τ A (c + w * x, 0) := by
  let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) A bandRect (c + w * x, 0)
  have e1 : D (w * 1, 0) = w • D (1, 0) := by rw [← map_smul]; congr 1; ext <;> simp
  have e2 : D (w * 0, 1) = D (0, 1) := by simp
  rw [rectFrame, rectFrame, mfderivWithin_of_eqOn_affine hA hB ha hab hb hx hm he,
    mfderivWithin_of_eqOn_affine hA hB ha hab hb hx hm he, he _ (mk_zero_mem_rect hx)]
  refine (congrArg₂ flagFrame (congrArg τ (congrArg (Bundle.TotalSpace.mk (A (c + w * x, 0))) e1))
    (congrArg τ (congrArg (Bundle.TotalSpace.mk (A (c + w * x, 0))) e2))).trans ?_
  refine (congrArg (flagFrame · _) (hτ.map_smul _ w (D (1, 0)))).trans ?_
  have h := flagFrame_smul_add (τ ⟨A (c + w * x, 0), D (1, 0)⟩)
    (τ ⟨A (c + w * x, 0), D (0, 1)⟩) hw 0 one_pos
  rw [zero_smul, zero_add, one_smul] at h
  exact h

/-- A rectangle read backwards has the frames turned by a half turn. -/
theorem rectFrame_of_eqOn_affine_neg (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) τ) (hw : w < 0)
    (himm : Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) A bandRect (c + w * x, 0))) :
    rectFrame τ B (x, 0) = rot (rectFrame τ A (c + w * x, 0)) 0 2 (by decide) Real.pi := by
  let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) A bandRect (c + w * x, 0)
  have hne : crossProduct (τ ⟨A (c + w * x, 0), D (1, 0)⟩)
      (τ ⟨A (c + w * x, 0), D (0, 1)⟩) ≠ 0 := by
    refine hτ.cross_ne_zero (LinearIndependent.pair_iff.2 fun s t hst => ?_)
    change s • D (1, 0) + t • D (0, 1) = 0 at hst
    rw [← map_smul, ← map_smul, ← map_add] at hst
    have e' : D ((s, t) : ℝ × ℝ) = 0 := by simpa using hst
    have e : ((s, t) : ℝ × ℝ) = 0 := himm (e'.trans (map_zero D).symm)
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  have e1 : D (w * 1, 0) = w • D (1, 0) := by rw [← map_smul]; congr 1; ext <;> simp
  have e2 : D (w * 0, 1) = D (0, 1) := by simp
  rw [rectFrame, rectFrame, mfderivWithin_of_eqOn_affine hA hB ha hab hb hx hm he,
    mfderivWithin_of_eqOn_affine hA hB ha hab hb hx hm he, he _ (mk_zero_mem_rect hx)]
  refine (congrArg₂ flagFrame (congrArg τ (congrArg (Bundle.TotalSpace.mk (A (c + w * x, 0))) e1))
    (congrArg τ (congrArg (Bundle.TotalSpace.mk (A (c + w * x, 0))) e2))).trans ?_
  refine (congrArg (flagFrame · _) (hτ.map_smul _ w (D (1, 0)))).trans ?_
  refine Eq.trans ?_ (flagFrame_neg_left hne)
  have h := flagFrame_smul_add (-τ ⟨A (c + w * x, 0), D (1, 0)⟩)
    (τ ⟨A (c + w * x, 0), D (0, 1)⟩) (neg_pos.2 hw) 0 one_pos
  rw [zero_smul, zero_add, one_smul, neg_smul_neg] at h
  exact h

end Affine

/-- The frames along the core of an immersed rectangle are continuous. -/
theorem continuousOn_rectFrame_core (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) τ)
    {B : ℝ × ℝ → Sbar × ℝ} (hB : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ B bandRect)
    (himm : ∀ q ∈ bandRect,
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) B bandRect q)) :
    ContinuousOn (fun t => rectFrame τ B (t, 0)) (Icc 0 1) := by
  have h : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (fun q : ℝ × ℝ × ℝ => B q.2)
      (univ ×ˢ bandRect) :=
    hB.comp (f := fun q : ℝ × ℝ × ℝ => q.2) contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2
  exact (continuousOn_rectFrame hτ (B := fun _ => B) h fun _ _ t ht =>
    himm _ (core_mem_bandRect ht)).comp (f := fun t : ℝ => ((t, 0) : ℝ × ℝ))
      (Continuous.continuousOn (by fun_prop)) fun t ht => ⟨ht, left_mem_Icc.2 zero_le_one⟩

/-! ### Strands and turning ribbons -/

/-- A rectangle running along a strand at constant speed has standing frames. -/
theorem rectFrame_strand (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) τ)
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ φ)
    {B : ℝ × ℝ → Sbar × ℝ} (hB : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ B bandRect)
    {a b x : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hx : x ∈ Icc a b) {e u w : ℝ}
    (he : ∀ q ∈ Icc a b ×ˢ Icc (-1 : ℝ) 1, B q = φ (strandPoint e (u + w * q.1, q.2)))
    {s θ : ℝ} (hs : 0 < s) (hc : -(e * w) = s * Real.cos θ) (hθ : Real.sin θ = 0) :
    rectFrame τ B (x, 0) =
      standingFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) τ φ 1 (strandPoint e (u + w * x, 0), θ, 0) := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_strandPoint e (u + w * x, 0)
  have hP := hL.comp (f := fun q : ℝ × ℝ => (u + w * q.1, q.2)) ((x, 0) : ℝ × ℝ)
    ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul w).const_add u).prodMk
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
  have hL1 : ∀ y, (L y).ofLp 1 = 0 := fun y => by
    have h1 := ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).hasFDerivAt
      |>.comp ((u + w * x, 0) : ℝ × ℝ) hL
    exact DFunLike.congr_fun (h1.unique (show HasFDerivAt (fun _ : ℝ × ℝ => (0 : ℝ)) 0 _ from
      hasFDerivAt_const 0 _)) y
  refine rectFrame_of_eqOn_comp hτ hφ hB ha hab hb hx
    (P := fun q => strandPoint e (u + w * q.1, q.2)) hP.differentiableAt (fun q hq => he q hq)
    (θ := θ) (h := 0) hs ?_ ?_
  · refine (DFunLike.congr_fun hP.fderiv _).trans ?_
    obtain ⟨h0, h2⟩ := hLv (w * 1, 0)
    ext k
    fin_cases k <;> simp [standingDir, hθ, hL1, ← hc] <;> simp_all
  · refine (DFunLike.congr_fun hP.fderiv _).trans ?_
    obtain ⟨h0, h2⟩ := hLv (w * 0, 1)
    ext k
    fin_cases k <;> simp [hL1] <;> simp_all

/-- The point, the angle and the slope of the velocity of the core of the turning ribbon run
through towards the positive side. -/
def resolutionData (e y : ℝ) : StandingSpace :=
  (resolutionPoint e (y, 0), Real.arctan (e * deriv hill y),
    deriv (fun x => 1 - 2 * Real.smoothTransition ((x + 1) / 2)) y /
      √(1 + (e * deriv hill y) ^ 2))

/-- The data of the turning ribbon are continuous. -/
theorem continuous_resolutionData (e : ℝ) : Continuous (resolutionData e) := by
  have h1 : Continuous (deriv hill) := contDiff_hill.continuous_deriv (by simp)
  have h2 : Continuous (deriv fun x : ℝ => 1 - 2 * Real.smoothTransition ((x + 1) / 2)) :=
    (contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (by fun_prop : ContDiff ℝ ∞ fun x : ℝ => (x + 1) / 2)))).continuous_deriv (by simp)
  have hk : Continuous fun y => e * deriv hill y := continuous_const.mul h1
  exact ((contDiff_resolutionPoint e).continuous.comp (by fun_prop)).prodMk
    ((Real.continuous_arctan.comp hk).prodMk
      (h2.div (continuous_const.add (hk.pow 2)).sqrt fun y => by positivity))

/-- Beyond the distance `1` the data of the turning ribbon are horizontal and straight. -/
theorem resolutionData_of_one_lt (e : ℝ) {y : ℝ} (hy : 1 < |y|) :
    resolutionData e y = (resolutionPoint e (y, 0), 0, 0) := by
  have h1 : deriv hill y = 0 := by
    refine (Filter.EventuallyEq.deriv_eq (f := fun _ : ℝ => (0 : ℝ)) ?_).trans (deriv_const _ _)
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with x hx
    exact hill_eq_zero_iff.2 hx.le
  have h2 : deriv (fun x : ℝ => 1 - 2 * Real.smoothTransition ((x + 1) / 2)) y = 0 := by
    rcases lt_abs.1 hy with h | h
    · refine (Filter.EventuallyEq.deriv_eq (f := fun _ : ℝ => (-1 : ℝ)) ?_).trans
        (deriv_const _ _)
      filter_upwards [lt_mem_nhds h] with x hx
      rw [Real.smoothTransition.one_of_one_le (by linarith)]
      norm_num
    · refine (Filter.EventuallyEq.deriv_eq (f := fun _ : ℝ => (1 : ℝ)) ?_).trans
        (deriv_const _ _)
      filter_upwards [gt_mem_nhds (show y < -1 by linarith)] with x hx
      rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
      norm_num
  simp [resolutionData, h1, h2]

/-- The derivative of the turning ribbon. -/
theorem fderiv_resolutionPoint_apply (e : ℝ) (p w : ℝ × ℝ) :
    fderiv ℝ (resolutionPoint e) p w = !₂[w.1, e * deriv hill p.1 * w.1,
      deriv (fun x => 1 - 2 * Real.smoothTransition ((x + 1) / 2)) p.1 * w.1 + w.2 / 4] := by
  have h := ((contDiff_resolutionPoint e).differentiable (by simp) p).hasFDerivAt
  have hproj : ∀ k : Fin 3, HasFDerivAt (fun q => resolutionPoint e q k)
      ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
        (fderiv ℝ (resolutionPoint e) p)) p := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp p h
  have hfst : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have e0 := (hproj 0).unique (show HasFDerivAt (fun q : ℝ × ℝ => q.1) _ p from hfst)
  have e1 := (hproj 1).unique (show HasFDerivAt (fun q : ℝ × ℝ => e * hill q.1) _ p from
    (((contDiff_hill.differentiable (by simp) p.1).hasDerivAt).comp_hasFDerivAt p hfst).const_mul e)
  have hs : HasDerivAt (fun x : ℝ => 1 - 2 * Real.smoothTransition ((x + 1) / 2))
      (deriv (fun x : ℝ => 1 - 2 * Real.smoothTransition ((x + 1) / 2)) p.1) p.1 :=
    ((contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (by fun_prop : ContDiff ℝ ∞ fun x : ℝ => (x + 1) / 2)))).differentiable
        (show (∞ : WithTop ℕ∞) ≠ 0 by simp) p.1).hasDerivAt
  have e2 := (hproj 2).unique (show HasFDerivAt (fun q : ℝ × ℝ =>
      1 - 2 * Real.smoothTransition ((q.1 + 1) / 2) + q.2 * (4 : ℝ)⁻¹) _ p from
    (hs.comp_hasFDerivAt p hfst).add
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.mul_const (4 : ℝ)⁻¹))
  ext k
  fin_cases k
  · exact (DFunLike.congr_fun e0 w).trans (by simp)
  · exact (DFunLike.congr_fun e1 w).trans (by simp; ring)
  · exact (DFunLike.congr_fun e2 w).trans (by simp; ring)

/-- A rectangle running along the turning ribbon towards the positive side. -/
theorem rectFrame_resolution (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) τ)
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ φ)
    {B : ℝ × ℝ → Sbar × ℝ} (hB : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ B bandRect)
    {a b x : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hx : x ∈ Icc a b) {e u w : ℝ}
    (he : ∀ q ∈ Icc a b ×ˢ Icc (-1 : ℝ) 1, B q = φ (resolutionPoint e (u + w * q.1, q.2))) :
    (0 < w → rectFrame τ B (x, 0) =
      standingFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) τ φ 1 (resolutionData e (u + w * x))) ∧
    (w < 0 → rectFrame τ B (x, 0) =
      standingFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) τ φ 1 (standingFlip (resolutionData e (u + w * x)))) := by
  set P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => resolutionPoint e (u + w * q.1, q.2)
  set y := u + w * x
  set k := e * deriv hill y
  set m := deriv (fun x : ℝ => 1 - 2 * Real.smoothTransition ((x + 1) / 2)) y
  have hr : 0 < √(1 + k ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hT : HasFDerivAt (fun q : ℝ × ℝ => (u + w * q.1, q.2))
      ((w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (x, 0) :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul w).const_add u).prodMk
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hP := (((contDiff_resolutionPoint e).differentiable (by simp) (y, 0)).hasFDerivAt).comp
    (f := fun q : ℝ × ℝ => (u + w * q.1, q.2)) ((x, 0) : ℝ × ℝ) hT
  have hd : ∀ v : ℝ × ℝ, fderiv ℝ P (x, 0) v =
      !₂[w * v.1, k * (w * v.1), m * (w * v.1) + v.2 / 4] := fun v => by
    refine (DFunLike.congr_fun hP.fderiv v).trans ?_
    simp only [ContinuousLinearMap.comp_apply, fderiv_resolutionPoint_apply,
      ContinuousLinearMap.prod_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, k, m]
  have h2 : fderiv ℝ P (x, 0) (0, 1) = !₂[0, 0, 1 / 4] := by
    rw [hd]
    simp
  constructor <;> intro hw
  · refine rectFrame_of_eqOn_comp hτ hφ hB ha hab hb hx (P := P) hP.differentiableAt
      (fun q hq => he q hq) (s := w * √(1 + k ^ 2)) (θ := Real.arctan k) (h := m / √(1 + k ^ 2))
      (mul_pos hw hr) ?_ h2
    rw [hd]
    ext i
    fin_cases i <;> simp [standingDir, Real.cos_arctan, Real.sin_arctan] <;> field_simp
  · refine rectFrame_of_eqOn_comp hτ hφ hB ha hab hb hx (P := P) hP.differentiableAt
      (fun q hq => he q hq) (s := -w * √(1 + k ^ 2)) (θ := Real.arctan k + Real.pi)
      (h := -(m / √(1 + k ^ 2))) (mul_pos (neg_pos.2 hw) hr) ?_ h2
    rw [hd]
    ext i
    fin_cases i <;>
      simp [standingDir, Real.cos_arctan, Real.sin_arctan] <;> field_simp

/-! ### The signs -/

section Sign

variable {j N : Sbar → EuclideanSpace ℝ (Fin 3)}
  (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
  (hB : IsPunctureBall o V v φ)
include hτ hB

omit hτ in
/-- On the axis the horizontal frames do not depend on the height. -/
theorem standingFrame_axis {q q' : EuclideanSpace ℝ (Fin 3)} (hq : q 0 = 0 ∧ q 1 = 0)
    (hq' : q' 0 = 0 ∧ q' 1 = 0) (θ : ℝ) :
    standingFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) φ 1 (q, θ, 0) =
      standingFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) φ 1 (q', θ, 0) := by
  obtain ⟨P, r, hr, hD⟩ := hB.exists_mfderiv
  let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Fin 3 → ℝ := immersionDeriv (𝓡 2) j v
  suffices h : ∀ p : EuclideanSpace ℝ (Fin 3), p 0 = 0 ∧ p 1 = 0 →
      standingFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) φ 1 (p, θ, 0) =
        flagFrame (A (P (0, 0) (Real.cos θ, Real.sin θ))) (WithLp.ofLp (N v)) by
    rw [h q hq, h q' hq']
  intro p hp
  have key : ∀ w : EuclideanSpace ℝ (Fin 3), thickenedParallelization (𝓡 2) j N
      ⟨φ p, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) φ p w⟩ =
        A (P (0, 0) (w 0, w 1)) + (r (p 2) * w 2) • WithLp.ofLp (N v) := fun w => by
    have e := hD p w
    rw [hp.1, hp.2] at e
    refine (congrArg (fun u => thickenedParallelization (𝓡 2) j N ⟨φ p, u⟩) e).trans ?_
    show immersionDeriv (𝓡 2) j (φ p).1 _ + _ • WithLp.ofLp (N (φ p).1) = _
    rw [hB.fst_axis hp.1 hp.2]
    rfl
  refine (congrArg₂ flagFrame (key (standingDir θ 0)) (key !₂[0, 0, 1 / 4])).trans ?_
  simp only [standingDir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, mul_zero, zero_smul, add_zero, Prod.mk_zero_zero,
    map_zero, zero_add]
  have h := flagFrame_smul_add (A (P 0 (Real.cos θ, Real.sin θ))) (WithLp.ofLp (N v))
    one_pos 0 (mul_pos (hr (p 2)) (by norm_num : (0 : ℝ) < 1 / 4))
  rw [zero_smul, zero_add, one_smul] at h
  exact h

/-- The signs of the horizontal data on the axis do not depend on the height. -/
theorem standingSign_axis {q q' : EuclideanSpace ℝ (Fin 3)} (hq : q 0 = 0 ∧ q 1 = 0)
    (hq' : q' 0 = 0 ∧ q' 1 = 0) (θ : ℝ) :
    standingSign ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) φ 1 (q, θ, 0) =
      standingSign ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) φ 1 (q', θ, 0) := by
  have hinj := fun q => (hB.1.bijective_mfderiv q).1
  have h1 := seg_standingFrame hτ hB.1.1 hinj one_ne_zero
    (c := fun s : ℝ => (((1 - s) • q + s • q', θ, 0) : StandingSpace)) (a := 0) (b := 1)
    (by fun_prop)
  have h2 := seg_standingFrame hτ hB.1.1 hinj one_ne_zero
    (c := fun _ : ℝ => ((q, θ, 0) : StandingSpace)) (a := 0) (b := 1) (by fun_prop)
  rw [Int.units_mul_self] at h2
  have hfun : (fun s : ℝ => standingFrame ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (thickenedParallelization (𝓡 2) j N) φ 1 ((1 - s) • q + s • q', θ, 0)) =
      fun _ => standingFrame ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (thickenedParallelization (𝓡 2) j N) φ 1 (q, θ, 0) :=
    funext fun s => standingFrame_axis hB (by simp [hq.1, hq.2, hq'.1, hq'.2]) hq θ
  rw [hfun, h2] at h1
  simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at h1
  exact (Int.units_inv_eq_self _).symm.trans (inv_eq_of_mul_eq_one_right h1.symm)

/-- **The sign of a new arc.**  The frames of the new arc have the sign of the first arc read
backwards times the sign of the second arc. -/
theorem seg_rectFrame_resolutionArc {lam e : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) (1 / 4))
    {A₁ A₂ : ℝ × ℝ → Sbar × ℝ}
    (h₁ : IsLinkParam V Fin.elim0 fun _ : Fin 1 => A₁)
    (h₂ : IsLinkParam V Fin.elim0 fun _ : Fin 1 => A₂)
    (hR : IsLinkParam V Fin.elim0 fun _ : Fin 1 => resolutionArc φ lam e A₁ A₂)
    (hu : IsStrandEnd φ 1 lam A₁) (hl : IsStrandEnd φ (-1) lam A₂) :
    seg (fun t => rectFrame (thickenedParallelization (𝓡 2) j N)
        (resolutionArc φ lam e A₁ A₂) (t, 0)) 0 1 =
      halfTurnSign (rectFrame (thickenedParallelization (𝓡 2) j N) A₁ (0, 0)) *
        halfTurnSign (rectFrame (thickenedParallelization (𝓡 2) j N) A₁ (1, 0)) *
        seg (fun t => rectFrame (thickenedParallelization (𝓡 2) j N) A₁ (t, 0)) 0 1 *
        seg (fun t => rectFrame (thickenedParallelization (𝓡 2) j N) A₂ (t, 0)) 0 1 := by
  obtain ⟨-, -, hs₁, hi₁, -⟩ := id h₁
  obtain ⟨-, -, hs₂, hi₂, -⟩ := id h₂
  obtain ⟨-, -, hsR, hiR, -⟩ := id hR
  have hφ := hB.1.1
  have hinj := fun q => (hB.1.bijective_mfderiv q).1
  set τ := thickenedParallelization (𝓡 2) j N
  set R := resolutionArc φ lam e A₁ A₂
  set sgn₀ := standingSign ((𝓡 2).prod 𝓘(ℝ, ℝ)) τ φ 1
  set c := 5 / 2 / lam
  have hc : 0 < c := div_pos (by norm_num) hlam.1
  have hcl : c * lam = 5 / 2 := div_mul_cancel₀ _ hlam.1.ne'
  set p₁ := (1 - lam) / 2
  set p₂ := (1 + lam) / 2
  have hp₁ : 0 < p₁ := by simp only [p₁]; linarith [hlam.2]
  have hp₁₂ : p₁ < p₂ := by simp only [p₁, p₂]; linarith [hlam.1]
  have hp₂ : p₂ < 1 := by simp only [p₂]; linarith [hlam.2]
  have hl1 : lam ≤ 1 := by linarith [hlam.2]
  have hmemI : ∀ {t}, t ∈ Icc (0 : ℝ) lam → t ∈ Icc (0 : ℝ) 1 := fun ht =>
    ⟨ht.1, ht.2.trans hl1⟩
  set qL := strandPoint 1 (5 / 2, 0)
  set qR := strandPoint (-1) (5 / 2, 0)
  set F₁ := fun t => rectFrame τ A₁ (t, 0)
  set F₂ := fun t => rectFrame τ A₂ (t, 0)
  set FR := fun t => rectFrame τ R (t, 0)
  have hF₁ : ContinuousOn F₁ (Icc 0 1) := continuousOn_rectFrame_core hτ (hs₁ 0) (hi₁ 0)
  have hF₂ : ContinuousOn F₂ (Icc 0 1) := continuousOn_rectFrame_core hτ (hs₂ 0) (hi₂ 0)
  have hFR : ContinuousOn FR (Icc 0 1) := continuousOn_rectFrame_core hτ (hsR 0) (hiR 0)
  set G := fun t => rot (F₁ t) 0 2 (by decide) Real.pi
  have hG : ContinuousOn G (Icc 0 1) := hF₁.mul continuousOn_const
  -- the three parts of the new arc
  have hL : EqOn FR (fun t => G (1 + -2 * t)) (Icc 0 p₁) := fun x hx => by
    refine rectFrame_of_eqOn_affine_neg (hs₁ 0) (hsR 0) le_rfl hp₁ (by linarith) hx
      (fun y hy => ?_) (fun q hq => ?_) hτ (by norm_num) (hi₁ 0 _ (core_mem_bandRect ?_))
    · simp only [p₁] at hy
      constructor <;> linarith [hy.1, hy.2, hlam.1]
    · refine (hu.resolutionArc_left hlam ⟨⟨hq.1.1, by linarith [hq.1.2]⟩, hq.2⟩ ?_).trans ?_
      · simp only [p₁] at hq
        linarith [hq.1.2, hlam.1]
      · ring_nf
    · simp only [p₁] at hx
      constructor <;> linarith [hx.1, hx.2, hlam.1]
  have hM : EqOn FR
      (fun t => standingFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) τ φ 1 (resolutionData e (-c + 2 * c * t)))
      (Icc p₁ p₂) := fun x hx => by
    refine (rectFrame_resolution hτ hφ (hsR 0) hp₁.le hp₁₂ hp₂.le hx fun q hq => ?_).1
      (by linarith)
    refine (resolutionArc_middle (abs_le.2 ?_)).trans ?_
    · simp only [p₁, p₂] at hq
      constructor <;> linarith [hq.1.1, hq.1.2]
    · congr 3
      ring
  have hR' : EqOn FR (fun t => F₂ (-1 + 2 * t)) (Icc p₂ 1) := fun x hx => by
    refine rectFrame_of_eqOn_affine (hs₂ 0) (hsR 0) (by linarith) hp₂ le_rfl hx
      (fun y hy => ?_) (fun q hq => ?_) hτ two_pos
    · simp only [p₂] at hy
      constructor <;> linarith [hy.1, hy.2, hlam.1]
    · refine (hl.resolutionArc_right hlam ⟨⟨by linarith [hq.1.1], hq.1.2⟩, hq.2⟩ ?_).trans ?_
      · simp only [p₂] at hq
        linarith [hq.1.1, hlam.1]
      · ring_nf
  -- the strands
  have hA₁ : EqOn G (fun t => standingFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) τ φ 1
      (strandPoint 1 (c * t, 0), 0, 0)) (Icc 0 lam) := fun x hx => by
    have h := rectFrame_strand hτ hφ (hs₁ 0) le_rfl hlam.1 hl1 hx (e := 1) (u := 0) (w := c)
      (fun q hq => (hu q ⟨hmemI hq.1, hq.2⟩ hq.1.2).trans (by rw [zero_add]))
      (θ := Real.pi) hc (by simp) Real.sin_pi
    simp only [G, F₁, h, ← standingFrame_flip hτ hinj one_ne_zero]
    simp only [standingFlip, neg_zero, zero_add, ← two_mul]
    simpa using standingFrame_turn (J := (𝓡 2).prod 𝓘(ℝ, ℝ)) (τ := τ) (φ := φ) (e := 1)
      (strandPoint 1 (c * x, 0)) 0 0
  have hA₂ : EqOn F₂ (fun t => standingFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) τ φ 1
      (strandPoint (-1) (c * t, 0), 0, 0)) (Icc 0 lam) := fun x hx => by
    have h := rectFrame_strand hτ hφ (hs₂ 0) le_rfl hlam.1 hl1 hx (e := -1) (u := 0) (w := c)
      (fun q hq => (hl q ⟨hmemI hq.1, hq.2⟩ hq.1.2).trans (by rw [zero_add]))
      (θ := 0) hc (by simp) Real.sin_zero
    simp only [F₂, h, zero_add]
  -- their signs
  have hstr : ∀ d : ℝ, Continuous fun t : ℝ => ((strandPoint d (c * t, 0), 0, 0) : StandingSpace) :=
    fun d => ((contDiff_strandPoint d).continuous.comp (by fun_prop)).prodMk continuous_const
  have hI : uIcc (0 : ℝ) lam = Icc 0 lam := uIcc_of_le hlam.1.le
  have s₁ : seg G 0 lam = sgn₀ (strandPoint 1 (0, 0), 0, 0) * sgn₀ (qL, 0, 0) := by
    rw [seg, segValue_congr fun t ht => hA₁ (hI ▸ ht), ← seg,
      seg_standingFrame hτ hφ hinj one_ne_zero (hstr 1).continuousOn, mul_zero, hcl]
  have s₂ : seg F₂ 0 lam = sgn₀ (strandPoint (-1) (0, 0), 0, 0) * sgn₀ (qR, 0, 0) := by
    rw [seg, segValue_congr fun t ht => hA₂ (hI ▸ ht), ← seg,
      seg_standingFrame hτ hφ hinj one_ne_zero (hstr (-1)).continuousOn, mul_zero, hcl]
  have e₁ : -c + 2 * c * p₁ = -(5 / 2) := by rw [← hcl]; simp only [p₁]; ring
  have e₂ : -c + 2 * c * p₂ = 5 / 2 := by rw [← hcl]; simp only [p₂]; ring
  have sM : seg FR p₁ p₂ = sgn₀ (qL, 0, 0) * sgn₀ (qR, 0, 0) := by
    rw [seg, segValue_congr fun t ht => hM (uIcc_of_le hp₁₂.le ▸ ht), ← seg,
      seg_standingFrame hτ hφ hinj one_ne_zero (c := fun t => resolutionData e (-c + 2 * c * t))
        ((continuous_resolutionData e).comp (by fun_prop)).continuousOn, e₁, e₂,
      resolutionData_of_one_lt e (by norm_num), resolutionData_of_one_lt e (by norm_num),
      resolutionPoint_of_le e (by norm_num), resolutionPoint_of_ge e (by norm_num), neg_neg]
  have hax : sgn₀ (strandPoint 1 (0, 0), 0, 0) = sgn₀ (strandPoint (-1) (0, 0), 0, 0) :=
    standingSign_axis hτ hB (by simp) (by simp) 0
  -- splitting
  have h01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have mul₃ : ∀ {F : ℝ → Frame}, ContinuousOn F (Icc 0 1) → ∀ {a b d : ℝ}, a ∈ Icc (0 : ℝ) 1 →
      b ∈ Icc (0 : ℝ) 1 → d ∈ Icc (0 : ℝ) 1 → seg F a d = seg F a b * seg F b d :=
    fun hF a b d ha hb hd => (segValue_mul_segValue ordConnected_Icc hF ha hb hd).symm
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have ml : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam.1.le, hl1⟩
  have mp₁ : p₁ ∈ Icc (0 : ℝ) 1 := ⟨hp₁.le, by linarith⟩
  have mp₂ : p₂ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hp₂.le⟩
  have hG1 : seg G 0 1 = seg F₁ 0 1 * halfTurnSign (F₁ 0) * halfTurnSign (F₁ 1) :=
    seg_rot_right (h01.symm ▸ hF₁) 0 2 _ Real.pi
  have hleft : seg FR 0 p₁ = seg G lam 1 := by
    rw [seg, segValue_congr fun t ht => hL (uIcc_of_le hp₁.le ▸ ht),
      ← seg_symm G lam 1]
    refine (segValue_comp (φ := spin) (η := spider) ordConnected_Icc hG
      (θ := fun t => 1 + -2 * t) (by fun_prop) fun t ht => ?_).trans ?_
    · rw [uIcc_of_le hp₁.le] at ht
      simp only [p₁] at ht
      constructor <;> linarith [ht.1, ht.2, hlam.1]
    · simp only [seg, p₁]
      congr 1 <;> ring
  have hright : seg FR p₂ 1 = seg F₂ lam 1 := by
    rw [seg, segValue_congr fun t ht => hR' (uIcc_of_le hp₂.le ▸ ht)]
    refine (segValue_comp (φ := spin) (η := spider) ordConnected_Icc hF₂
      (θ := fun t => -1 + 2 * t) (by fun_prop) fun t ht => ?_).trans ?_
    · rw [uIcc_of_le hp₂.le] at ht
      simp only [p₂] at ht
      constructor <;> linarith [ht.1, ht.2, hlam.1]
    · simp only [seg, p₂]
      congr 1 <;> ring
  have g₁ : seg G lam 1 = seg G 0 lam * seg G 0 1 := by
    rw [mul₃ hG m0 ml m1, ← mul_assoc, Int.units_mul_self, one_mul]
  have g₂ : seg F₂ lam 1 = seg F₂ 0 lam * seg F₂ 0 1 := by
    rw [mul₃ hF₂ m0 ml m1, ← mul_assoc, Int.units_mul_self, one_mul]
  rw [mul₃ hFR m0 mp₁ m1, mul₃ hFR mp₁ mp₂ m1, hleft, hright, sM, g₁, g₂, s₁, s₂, hG1, hax]
  generalize sgn₀ (strandPoint (-1) (0, 0), 0, 0) = x₀
  generalize sgn₀ (qL, 0, 0) = x₁
  generalize sgn₀ (qR, 0, 0) = x₂
  generalize seg F₁ 0 1 = x₃
  generalize seg F₂ 0 1 = x₄
  generalize halfTurnSign (F₁ 0) = x₅
  generalize halfTurnSign (F₁ 1) = x₆
  calc x₀ * x₁ * (x₃ * x₅ * x₆) * (x₁ * x₂ * (x₀ * x₂ * x₄))
      = x₅ * x₆ * x₃ * x₄ * ((x₀ * x₀) * (x₁ * x₁) * (x₂ * x₂)) := by ac_rfl
    _ = x₅ * x₆ * x₃ * x₄ := by simp only [Int.units_mul_self, mul_one]

/-- **The sign of a closed band.**  The loop of frames of the closed band has the sign of the
frames of its arc. -/
theorem bandLoop_resolutionStrip {lam e : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) (1 / 4))
    {A β : ℝ × ℝ → Sbar × ℝ} (hA : IsLinkParam V Fin.elim0 fun _ : Fin 1 => A)
    (hβ : IsLinkParam V (fun _ : Fin 1 => β) Fin.elim0)
    (hu : IsStrandEnd φ 1 lam A) (hl : IsStrandEnd φ (-1) lam (A ∘ endFlip true))
    (hEq : EqOn β (resolutionStrip φ lam e A) (univ ×ˢ Icc (-1) 1)) :
    bandLoop ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) β =
      seg (fun t => rectFrame (thickenedParallelization (𝓡 2) j N) A (t, 0)) 0 1 := by
  obtain ⟨-, -, hsA, hiA, -⟩ := id hA
  obtain ⟨⟨hsb, -, himb, -⟩, -⟩ := id hβ
  have hφ := hB.1.1
  have hinj := fun q => (hB.1.bijective_mfderiv q).1
  set τ := thickenedParallelization (𝓡 2) j N
  set sgn₀ := standingSign ((𝓡 2).prod 𝓘(ℝ, ℝ)) τ φ 1
  set c := 5 / 2 / lam
  have hc : 0 < c := div_pos (by norm_num) hlam.1
  have hcl : c * lam = 5 / 2 := div_mul_cancel₀ _ hlam.1.ne'
  have hl2 : lam < 1 - lam := by linarith [hlam.2]
  have hl1 : lam ≤ 1 := by linarith [hlam.1]
  have hl0 : 0 ≤ 1 - lam := by linarith [hlam.1]
  have hsβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ β bandRect := (hsb 0).contMDiffOn
  have hdβ : ∀ q ∈ bandRect, mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) β bandRect q =
      mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) β q := fun q hq =>
    mfderivWithin_eq_mfderiv (KRel.uniqueMDiffOn_bandRect q hq)
      ((hsb 0).mdifferentiableAt (by simp))
  have hiβ : ∀ q ∈ bandRect,
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) β bandRect q) := fun q hq => by
    rw [hdβ q hq]
    exact himb 0 q.1 q.2 (abs_le.2 hq.2)
  set FA := fun t => rectFrame τ A (t, 0)
  set Fβ := fun t => rectFrame τ β (t, 0)
  have hFA : ContinuousOn FA (Icc 0 1) := continuousOn_rectFrame_core hτ (hsA 0) (hiA 0)
  have hFβ : ContinuousOn Fβ (Icc 0 1) := continuousOn_rectFrame_core hτ hsβ hiβ
  have hloop : bandLoop ((𝓡 2).prod 𝓘(ℝ, ℝ)) τ β = seg Fβ 0 1 :=
    segValue_congr fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      simp only [Fβ, bandFrame, rectFrame, hdβ _ (core_mem_bandRect ht)]
  -- the frames of the two bands
  set d := fun y => standingFlip (resolutionData e y)
  have hB₀ : EqOn Fβ (fun t => standingFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) τ φ 1 (d (0 + -c * t)))
      (Icc 0 lam) := fun x hx => by
    refine (rectFrame_resolution hτ hφ hsβ le_rfl hlam.1 hl1 hx fun q hq => ?_).2
      (neg_neg_of_pos hc)
    refine (hEq ⟨mem_univ _, hq.2⟩).trans ((resolutionStrip_middle hlam.2 (k := 0) ?_ q.2).trans ?_)
    · rw [Int.cast_zero, sub_zero, abs_of_nonneg hq.1.1]
      exact hq.1.2
    · congr 3
      push_cast
      ring
  have hB₁ : EqOn Fβ (fun t => standingFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) τ φ 1 (d (c + -c * t)))
      (Icc (1 - lam) 1) := fun x hx => by
    refine (rectFrame_resolution hτ hφ hsβ hl0 (by linarith [hlam.1]) le_rfl hx fun q hq => ?_).2
      (neg_neg_of_pos hc)
    refine (hEq ⟨mem_univ _, hq.2⟩).trans ((resolutionStrip_middle hlam.2 (k := 1) ?_ q.2).trans ?_)
    · rw [Int.cast_one, abs_le]
      constructor <;> linarith [hq.1.1, hq.1.2, hlam.1]
    · congr 3
      push_cast
      ring
  have hBA : EqOn Fβ FA (Icc lam (1 - lam)) := fun x hx => by
    have h := rectFrame_of_eqOn_affine (hsA 0) hsβ hlam.1.le hl2 (by linarith [hlam.1]) hx
      (c := 0) (w := 1) (fun y hy => ⟨by linarith [hy.1, hlam.1], by linarith [hy.2, hlam.1]⟩)
      (fun q hq => (hEq ⟨mem_univ _, hq.2⟩).trans
        ((hu.resolutionStrip_side hl hlam (k := 0) ?_ hq.2).trans (by simp))) hτ one_pos
    · simpa using h
    · rw [Int.cast_zero, sub_zero]
      constructor <;> linarith [hq.1.1, hq.1.2, hlam.1]
  have hA₀ : EqOn FA (fun t => standingFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) τ φ 1
      (strandPoint 1 (c * t, 0), Real.pi, 0)) (Icc 0 lam) := fun x hx => by
    have h := rectFrame_strand hτ hφ (hsA 0) le_rfl hlam.1 hl1 hx (e := 1) (u := 0) (w := c)
      (fun q hq => (hu q ⟨⟨hq.1.1, hq.1.2.trans hl1⟩, hq.2⟩ hq.1.2).trans (by rw [zero_add]))
      (θ := Real.pi) hc (by simp) Real.sin_pi
    simp only [FA, h, zero_add]
  have hA₁ : EqOn FA (fun t => standingFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) τ φ 1
      (strandPoint (-1) (c + -c * t, 0), Real.pi, 0)) (Icc (1 - lam) 1) := fun x hx => by
    refine rectFrame_strand hτ hφ (hsA 0) hl0 (by linarith [hlam.1]) le_rfl hx
      (fun q hq => ?_) hc (by simp) Real.sin_pi
    have h := hl (1 - q.1, q.2)
      ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1, hl0]⟩, hq.2⟩ (by linarith [hq.1.1])
    simp only [comp_apply, endFlip, sub_sub_cancel] at h
    refine h.trans ?_
    congr 3
    ring
  -- their signs
  have hd : Continuous d :=
    ((continuous_resolutionData e).fst.prodMk
      (((continuous_resolutionData e).snd.fst.add continuous_const).prodMk
        (continuous_resolutionData e).snd.snd.neg))
  have hdend : ∀ {y : ℝ}, 1 < |y| → d y = (resolutionPoint e (y, 0), Real.pi, 0) := fun hy => by
    simp [d, resolutionData_of_one_lt e hy, standingFlip]
  set qL := strandPoint 1 (5 / 2, 0)
  set qR := strandPoint (-1) (5 / 2, 0)
  have eL : sgn₀ (d (-(5 / 2))) = sgn₀ (qL, Real.pi, 0) := by
    rw [hdend (by norm_num), resolutionPoint_of_le e (by norm_num), neg_neg]
  have eR : sgn₀ (d (5 / 2)) = sgn₀ (qR, Real.pi, 0) := by
    rw [hdend (by norm_num), resolutionPoint_of_ge e (by norm_num)]
  have u₀ : uIcc (0 : ℝ) lam = Icc 0 lam := uIcc_of_le hlam.1.le
  have u₁ : uIcc (1 - lam) 1 = Icc (1 - lam) 1 := uIcc_of_le (by linarith [hlam.1])
  have b₀ : seg Fβ 0 lam = sgn₀ (d 0) * sgn₀ (qL, Real.pi, 0) := by
    rw [seg, segValue_congr fun t ht => hB₀ (u₀ ▸ ht), ← seg,
      seg_standingFrame hτ hφ hinj one_ne_zero (c := fun t => d (0 + -c * t))
        (hd.comp (by fun_prop : Continuous fun t : ℝ => 0 + -c * t)).continuousOn, ← eL]
    simp only [sgn₀, mul_zero, add_zero, neg_mul, hcl, zero_add]
  have b₁ : seg Fβ (1 - lam) 1 = sgn₀ (qR, Real.pi, 0) * sgn₀ (d 0) := by
    rw [seg, segValue_congr fun t ht => hB₁ (u₁ ▸ ht), ← seg,
      seg_standingFrame hτ hφ hinj one_ne_zero (c := fun t => d (c + -c * t))
        (hd.comp (by fun_prop : Continuous fun t : ℝ => c + -c * t)).continuousOn, ← eR]
    simp only [sgn₀, mul_one, add_neg_cancel, ← hcl]
    congr 3
    ring
  have hstr : ∀ (z : ℝ) (f : ℝ → ℝ), Continuous f →
      Continuous fun t : ℝ => ((strandPoint z (f t, 0), Real.pi, 0) : StandingSpace) :=
    fun z f hf => ((contDiff_strandPoint z).continuous.comp (hf.prodMk continuous_const)).prodMk
      continuous_const
  have a₀ : seg FA 0 lam = sgn₀ (strandPoint 1 (0, 0), Real.pi, 0) * sgn₀ (qL, Real.pi, 0) := by
    rw [seg, segValue_congr fun t ht => hA₀ (u₀ ▸ ht), ← seg,
      seg_standingFrame hτ hφ hinj one_ne_zero (hstr 1 _ (by fun_prop)).continuousOn, mul_zero,
      hcl]
  have a₁ : seg FA (1 - lam) 1 =
      sgn₀ (qR, Real.pi, 0) * sgn₀ (strandPoint (-1) (0, 0), Real.pi, 0) := by
    rw [seg, segValue_congr fun t ht => hA₁ (u₁ ▸ ht), ← seg,
      seg_standingFrame hτ hφ hinj one_ne_zero (hstr (-1) _ (by fun_prop)).continuousOn,
      show c + -c * (1 - lam) = 5 / 2 by rw [← hcl]; ring, show c + -c * 1 = 0 by ring]
  have hmid : seg Fβ lam (1 - lam) = seg FA lam (1 - lam) :=
    segValue_congr fun t ht => hBA (uIcc_of_le hl2.le ▸ ht)
  have mul₃ : ∀ {F : ℝ → Frame}, ContinuousOn F (Icc 0 1) →
      seg F 0 1 = seg F 0 lam * (seg F lam (1 - lam) * seg F (1 - lam) 1) := fun hF => by
    rw [seg, seg, seg, seg,
      segValue_mul_segValue ordConnected_Icc hF ⟨hlam.1.le, hl1⟩ ⟨hl0, by linarith [hlam.1]⟩
        (right_mem_Icc.2 zero_le_one),
      segValue_mul_segValue ordConnected_Icc hF (left_mem_Icc.2 zero_le_one) ⟨hlam.1.le, hl1⟩
        (right_mem_Icc.2 zero_le_one)]
  have hax : sgn₀ (strandPoint 1 (0, 0), Real.pi, 0) =
      sgn₀ (strandPoint (-1) (0, 0), Real.pi, 0) :=
    standingSign_axis hτ hB (by simp) (by simp) Real.pi
  rw [hloop, mul₃ hFβ, mul₃ hFA, b₀, b₁, hmid, a₀, a₁, hax]
  generalize sgn₀ (strandPoint (-1) (0, 0), Real.pi, 0) = x₀
  generalize sgn₀ (qL, Real.pi, 0) = x₁
  generalize sgn₀ (qR, Real.pi, 0) = x₂
  generalize sgn₀ (d 0) = x₃
  generalize seg FA lam (1 - lam) = x₄
  calc x₃ * x₁ * (x₄ * (x₂ * x₃)) = x₁ * x₄ * x₂ * (x₃ * x₃) := by ac_rfl
    _ = x₁ * x₄ * x₂ * (x₀ * x₀) := by simp only [Int.units_mul_self]
    _ = x₀ * x₁ * (x₄ * (x₂ * x₀)) := by ac_rfl

end Sign

end Classical

end Skein.RogerYang

end
