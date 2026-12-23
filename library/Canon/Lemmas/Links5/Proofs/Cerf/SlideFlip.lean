/-
The chart about the band of a handle slide read in the other direction.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.SlideChart

/-!
# Slide charts read in the other direction

The chart about the band of a handle slide may be reflected along the sides of the band at which the
band is attached.

## Main definitions

* `Links5.Cerf.flipBand`: the reflection.

## Main results

* `Links5.Cerf.IsSlideChart.flip`: the reflected chart is a slide chart.
-/

open Set Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Links5.Cerf

/-- The reflection of the box along the sides at which the band is attached. -/
def flipBand (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (q.1, q.2.1, 1 - q.2.2)

theorem flipBand_flipBand (q : ℝ × ℝ × ℝ) : flipBand (flipBand q) = q := by simp [flipBand]

theorem flipBand_mem {δ : ℝ} {q : ℝ × ℝ × ℝ} (hq : q ∈ squareBox (1 / 2) δ) :
    flipBand q ∈ squareBox (1 / 2) δ :=
  ⟨hq.1, hq.2.1, ⟨by simp only [flipBand]; linarith [hq.2.2.2], by
    simp only [flipBand]
    linarith [hq.2.2.1]⟩⟩

/-- The derivative of the reflection. -/
def flipVec : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (-(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

theorem flipVec_flipVec (v : ℝ × ℝ × ℝ) : flipVec (flipVec v) = v := by simp [flipVec]

theorem hasFDerivAt_flipBand (q : ℝ × ℝ × ℝ) : HasFDerivAt flipBand flipVec q :=
  hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp q hasFDerivAt_snd).prodMk
    ((hasFDerivAt_snd.comp q hasFDerivAt_snd).const_sub 1))

theorem contDiff_flipBand : ContDiff ℝ ∞ flipBand := by
  unfold flipBand
  fun_prop

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] {h : M → ℝ}
  {m : ℕ} {T : Fin m → ℝ × ℂ → M} {i j : Fin m} {V : ℝ × ℂ → M} {β : ℝ × ℝ × ℝ → M} {δ : ℝ}

/-- The derivative of the reflected chart. -/
theorem mfderiv_comp_flipBand (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) ∞ β (squareBox (1 / 2) δ))
    {q : ℝ × ℝ × ℝ} (hq : q ∈ squareBox (1 / 2) δ) (v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) (fun q => β (flipBand q)) q v : EuclideanSpace ℝ (Fin 4)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (flipBand q) (flipVec v) := by
  have hO : squareBox (1 / 2) δ ∈ nhds (flipBand q) :=
    (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds (flipBand_mem hq)
  have h1 := ((hβ.contMDiffAt hO).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
    (hasFDerivAt_flipBand q).hasMFDerivAt
  rw [show (fun q => β (flipBand q)) = β ∘ flipBand from rfl, h1.mfderiv]
  rfl

/-- **The reflected chart is a slide chart.** -/
theorem IsSlideChart.flip (hS : IsSlideChart h T i j V β δ) :
    IsSlideChart h T i j V (fun q => β (flipBand q)) δ where
  pos := hS.pos
  lt_half := hS.lt_half
  contMDiffOn := hS.contMDiffOn.comp contDiff_flipBand.contMDiff.contMDiffOn fun _ => flipBand_mem
  injOn q hq q' hq' e := by
    rw [← flipBand_flipBand q, hS.injOn (flipBand_mem hq) (flipBand_mem hq') e, flipBand_flipBand]
  mfderiv_injective q hq v w e := by
    have := hS.mfderiv_injective _ (flipBand_mem hq) ((mfderiv_comp_flipBand hS.contMDiffOn hq
      v).symm.trans (e.trans (mfderiv_comp_flipBand hS.contMDiffOn hq w)))
    exact (flipVec_flipVec v).symm.trans ((congrArg flipVec this).trans (flipVec_flipVec w))
  level q hq := hS.level _ (flipBand_mem hq)
  left q hq := hS.left _ (flipBand_mem hq)
  right q hq := hS.right _ (flipBand_mem hq)
  eq_left q hq := hS.eq_left _ (flipBand_mem hq)
  eq_right q hq := hS.eq_right _ (flipBand_mem hq)
  ne_core q hq := hS.ne_core _ (flipBand_mem hq)
  core t := by
    refine (hS.core t).imp_right (Or.imp_left ?_)
    rintro ⟨x, hx, e⟩
    exact ⟨(x.1, 1 - x.2), ⟨⟨hx.1.1, sub_nonneg.2 hx.2.2⟩, hx.2.1, sub_le_self _ hx.1.2⟩, by
      simpa [flipBand] using e⟩
  exists_left s := by
    refine (hS.exists_left s).imp_right ?_
    rintro ⟨τ, hτ, e⟩
    exact ⟨1 - τ, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, by simpa [flipBand] using e⟩
  exists_right s := by
    refine (hS.exists_right s).imp_right ?_
    rintro ⟨τ, hτ, e⟩
    exact ⟨1 - τ, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, by simpa [flipBand] using e⟩
  ne_side t τ hτ := hS.ne_side t (1 - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  framed t x hx e := by
    obtain ⟨v, hv, h⟩ := hS.framed t (x.1, 1 - x.2) (flipBand_mem hx) e
    refine ⟨flipVec v, hv, ?_⟩
    rw [mfderiv_comp_flipBand hS.contMDiffOn hx, flipVec_flipVec]
    exact h
  framed_left t s e hne := hS.framed_left t s e fun x hx e' =>
    hne (x.1, 1 - x.2) ⟨⟨hx.1.1, sub_nonneg.2 hx.2.2⟩, hx.2.1, sub_le_self _ hx.1.2⟩
      (by simpa [flipBand] using e')
  framed_right t s e hne := hS.framed_right t s e fun x hx e' =>
    hne (x.1, 1 - x.2) ⟨⟨hx.1.1, sub_nonneg.2 hx.2.2⟩, hx.2.1, sub_le_self _ hx.1.2⟩
      (by simpa [flipBand] using e')

end Links5.Cerf
