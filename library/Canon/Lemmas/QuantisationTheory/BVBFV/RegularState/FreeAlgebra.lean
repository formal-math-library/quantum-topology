/-
Smooth functions and one-forms times free forms.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.BlowupPull
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.FreeForm
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.OneForm

/-!
# Smooth functions and one-forms times free forms

A free form stays free when it is multiplied by a function or a one-form smooth on the compactified
configurations, since these do not change along a point that is integrated out.

## Main results

* `QuantisationTheory.BVBFV.lastPointIntegral_eq_apply`: linear maps pass the integral over a point.
* `QuantisationTheory.BVBFV.IsFreeForm.smul_pullback`: products with smooth functions.
* `QuantisationTheory.BVBFV.IsFreeForm.oneWedge_pullback`: products with smooth one-forms.
-/

open Function Manifold MeasureTheory Set
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m r D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 n) N}

/-- Linear maps pass the integral over the last point if they do so for almost every point. -/
theorem lastPointIntegral_eq_apply_of_ae {l r' : ℕ}
    {γ : (Fin (m + 1) → N) → PowerVector n (m + 1) [⋀^Fin (r + n)]→L[ℝ] ℝ} (hγ : IsLogForm γ)
    {γ' : (Fin (l + 1) → N) → PowerVector n (l + 1) [⋀^Fin (r' + n)]→L[ℝ] ℝ} {y : Fin m → N}
    (hy : Injective y) {y' : Fin l → N}
    (A : (PowerVector n m [⋀^Fin r]→L[ℝ] ℝ) →L[ℝ] PowerVector n l [⋀^Fin r']→L[ℝ] ℝ)
    (h : ∀ c, ∀ᵐ u : EuclideanSpace ℝ (Fin n), u ∈ (extChartAt (𝓡 n) c).target →
      lastPointDensity oN γ' y' ((extChartAt (𝓡 n) c).symm u) =
        A (lastPointDensity oN γ y ((extChartAt (𝓡 n) c).symm u))) :
    lastPointIntegral oN γ' y' = A (lastPointIntegral oN γ y) := by
  have hfin := (Manifold.chartPartition (𝓡 n) N).1.locallyFinite.finite_nonempty_of_compact
  have hsub : ∀ (k p : ℕ) (δ : (Fin (k + 1) → N) → PowerVector n (k + 1) [⋀^Fin (p + n)]→L[ℝ] ℝ)
      (x : Fin k → N), lastPointIntegral oN δ x = ∑ c ∈ hfin.toFinset, chartIntegral (𝓡 n) volume
        (lastPointDensity oN δ x) c ((Manifold.chartPartition (𝓡 n) N).1 c) := fun k p δ x =>
    finsum_eq_sum_of_support_subset _ fun c hc => by
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      refine Set.nonempty_iff_ne_empty.2 fun h0 => hc ?_
      exact chartIntegral_eq_zero (𝓡 n) volume _ c _ fun x =>
        Or.inl (notMem_support.1 (h0 ▸ notMem_empty x))
  rw [hsub, hsub, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [chartIntegral, chartIntegral,
    ← A.integral_comp_comm (integrableOn_lastPointDensity oN hγ hy c)]
  refine setIntegral_congr_ae (measurableSet_extChartAt_target (𝓡 n) c) ?_
  filter_upwards [h c] with u hu hc
  rw [hu hc, map_smul]

/-- **Linear maps pass the integral over the last point.** -/
theorem lastPointIntegral_eq_apply {r' : ℕ}
    {γ : (Fin (m + 1) → N) → PowerVector n (m + 1) [⋀^Fin (r + n)]→L[ℝ] ℝ} (hγ : IsLogForm γ)
    {γ' : (Fin (m + 1) → N) → PowerVector n (m + 1) [⋀^Fin (r' + n)]→L[ℝ] ℝ} {y : Fin m → N}
    (hy : Injective y)
    (A : (PowerVector n m [⋀^Fin r]→L[ℝ] ℝ) →L[ℝ] PowerVector n m [⋀^Fin r']→L[ℝ] ℝ)
    (h : ∀ x, x ∉ range y → lastSlot ((γ' (Fin.snoc y x)).compContinuousLinearMap
        (appendLast m (EuclideanSpace ℝ (Fin n)))) =
      A (lastSlot ((γ (Fin.snoc y x)).compContinuousLinearMap
        (appendLast m (EuclideanSpace ℝ (Fin n)))))) :
    lastPointIntegral oN γ' y = A (lastPointIntegral oN γ y) :=
  lastPointIntegral_eq_apply_of_ae hγ hy A fun c => .of_forall fun u _ => by
    by_cases hx : (extChartAt (𝓡 n) c).symm u ∈ range y
    · rw [lastPointDensity, lastPointDensity, if_pos hx, if_pos hx, map_zero]
    · rw [lastPointDensity, lastPointDensity, if_neg hx, if_neg hx, h _ hx, map_smul]

variable {ε : N → EuclideanSpace ℝ (Fin D)}

/-- **Forms that are smooth on the compactified configurations in one embedding are free.** -/
theorem isFreeForm_blowupPull (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Injective ε) (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    {Θ : BlowupSpace D m → BlowupSpace D m [⋀^Fin r]→L[ℝ] ℝ} (hΘ : ContDiff ℝ ∞ Θ) :
    IsFreeForm oN (blowupPull (n := n) ε Θ) :=
  .smooth (isSmoothOnCompactification_blowupPull h₁ h₂ h₃ hΘ)

/-- **Smooth functions times free forms are free.** -/
theorem IsFreeForm.smul_pullback (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Topology.IsEmbedding ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    {κ : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ} (hκ : IsFreeForm oN κ)
    {g : BlowupSpace D m → ℝ} (hg : ContDiff ℝ ∞ g) :
    IsFreeForm oN fun y => g (blowupMap (ε ∘ y)) • κ y := by
  induction hκ with
  | smooth h =>
    obtain ⟨Θ, hΘ, he⟩ := h D ε h₁ h₂ h₃
    exact .congr (fun y hy => ContinuousAlternatingMap.ext fun w =>
      congrArg (g (blowupMap (ε ∘ y)) * ·) (he y hy w))
        (isFreeForm_blowupPull h₁ h₂.injective h₃ (hg.smul hΘ))
  | add _ _ ih ih' =>
    refine .congr (fun y hy => ?_) ((ih hg).add (ih' hg))
    exact smul_add _ _ _
  | @integral m r κ h ih =>
    refine .congr (fun y hy => ?_)
      (.integral (ih (hg.comp (forgetPoints (Fin.castSucc (n := m))).contDiff)))
    refine (lastPointIntegral_eq_apply h.isLogForm hy
      (g (blowupMap (ε ∘ y)) • ContinuousLinearMap.id ℝ _) fun x hx => ?_).symm
    have hz : forgetPoints Fin.castSucc (blowupMap (ε ∘ (Fin.snoc y x : Fin (m + 1) → N))) =
        blowupMap (ε ∘ y) := (forgetPoints_blowupMap (Fin.castSucc_injective m) _).trans
      (congrArg blowupMap (funext fun i => by simp))
    simp only [comp_apply, hz]
    exact ContinuousAlternatingMap.ext fun v => by simp [lastSlot_apply]
  | congr he _ ih =>
    exact .congr (fun y hy => congrArg (g (blowupMap (ε ∘ y)) • ·) (he y hy)) (ih hg)

/-- A form with its degree written differently. -/
def recastForm {a b : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : a = b)
    (α : E [⋀^Fin a]→L[ℝ] ℝ) : E [⋀^Fin b]→L[ℝ] ℝ :=
  h ▸ α

theorem recastForm_apply {a b : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : a = b) (α : E [⋀^Fin a]→L[ℝ] ℝ) (v : Fin b → E) :
    recastForm h α v = α (v ∘ Fin.cast h) := by
  subst h
  rfl

/-- Free forms stay free when the degree is written differently. -/
theorem IsFreeForm.recast {a b : ℕ} (h : a = b)
    {κ : (Fin m → N) → PowerVector n m [⋀^Fin a]→L[ℝ] ℝ} (hκ : IsFreeForm oN κ) :
    IsFreeForm oN fun y => recastForm h (κ y) := by
  subst h
  exact hκ

/-- **One-forms in front pass the contraction with a frame.** -/
theorem lastSlot_oneWedge {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (ℓ : X →L[ℝ] ℝ)
    (ξ : (X × EuclideanSpace ℝ (Fin n)) [⋀^Fin (r + n)]→L[ℝ] ℝ) :
    lastSlot (recastForm (by omega : r + n + 1 = r + 1 + n)
      (oneWedge (ℓ.comp (ContinuousLinearMap.fst ℝ X _)) ξ)) = oneWedge ℓ (lastSlot ξ) := by
  ext v
  rw [lastSlot_apply, recastForm_apply, oneWedge_apply, oneWedge_apply,
    ← (finCongr (by omega : r + 1 + n = r + n + 1)).sum_comp, Fin.sum_univ_add]
  refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
    (Finset.sum_eq_zero fun k _ => ?_)).trans (add_zero _)
  · rw [lastSlot_apply]
    refine congrArg₂ (· * ·) (by simp)
      (congrArg₂ (· * ·) (by simp) (congrArg ξ (funext fun a => ?_)))
    induction a using Fin.addCases with
    | left b =>
      have h : Fin.cast (by omega) ((finCongr (by omega : r + 1 + n = r + n + 1)
          (Fin.castAdd n j)).succAbove (Fin.castAdd n b)) = Fin.castAdd n (j.succAbove b) := by
        ext
        simp only [Fin.succAbove, Fin.lt_def]
        split_ifs <;> simp_all
        omega
      simp only [Fin.removeNth, comp_apply, h, Fin.append_left]
    | right k =>
      have h : Fin.cast (by omega) ((finCongr (by omega : r + 1 + n = r + n + 1)
          (Fin.castAdd n j)).succAbove (Fin.natAdd r k)) = Fin.natAdd (r + 1) k := by
        ext
        have := j.2
        simp only [Fin.succAbove, Fin.lt_def]
        split_ifs <;> simp_all <;> omega
      simp only [Fin.removeNth, comp_apply, h, Fin.append_right]
  · simp [lastFrame]

/-- **One-forms in front pass the integral over the last point** if they do not see this point. -/
theorem lastPointIntegral_oneWedge
    {κ : (Fin (m + 1) → N) → PowerVector n (m + 1) [⋀^Fin (r + n)]→L[ℝ] ℝ} (hκ : IsLogForm κ)
    {L : (Fin (m + 1) → N) → PowerVector n (m + 1) →L[ℝ] ℝ} {y : Fin m → N} (hy : Injective y)
    {ℓ : PowerVector n m →L[ℝ] ℝ} (hL : ∀ x, x ∉ range y → L (Fin.snoc y x) =
      ℓ.comp (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc)) :
    lastPointIntegral oN (fun y' => recastForm (by omega : r + n + 1 = r + 1 + n)
        (oneWedge (L y') (κ y'))) y = oneWedge ℓ (lastPointIntegral oN κ y) := by
  refine lastPointIntegral_eq_apply hκ hy
    ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ _ ℝ).comp
      (ContinuousLinearMap.smulRightL ℝ _ _ ℓ)) fun x hx => ?_
  have hr : ∀ {a b : ℕ} (h : a = b) (α : PowerVector n (m + 1) [⋀^Fin a]→L[ℝ] ℝ),
      (recastForm h α).compContinuousLinearMap (appendLast m (EuclideanSpace ℝ (Fin n))) =
        recastForm h (α.compContinuousLinearMap (appendLast m (EuclideanSpace ℝ (Fin n)))) := by
    rintro a _ rfl α
    rfl
  have hℓ : (L (Fin.snoc y x)).comp (appendLast m (EuclideanSpace ℝ (Fin n))) =
      ℓ.comp (ContinuousLinearMap.fst ℝ _ (EuclideanSpace ℝ (Fin n))) := by
    rw [hL x hx]
    refine ContinuousLinearMap.ext fun v => congrArg ℓ (funext fun i => ?_)
    simp [appendLast_apply]
  rw [hr, oneWedge_compContinuousLinearMap, hℓ]
  exact lastSlot_oneWedge _ _

/-- **Smooth one-forms times free forms are free.** -/
theorem IsFreeForm.oneWedge_pullback (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Topology.IsEmbedding ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    {κ : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ} (hκ : IsFreeForm oN κ)
    {θ : BlowupSpace D m → BlowupSpace D m →L[ℝ] ℝ} (hθ : ContDiff ℝ ∞ θ) :
    IsFreeForm oN fun y => oneWedge ((θ (blowupMap (ε ∘ y))).comp (blowupTangent ε y)) (κ y) := by
  induction hκ with
  | @smooth m r κ h =>
    obtain ⟨Θ, hΘ, he⟩ := h D ε h₁ h₂ h₃
    refine .congr (fun y hy => ?_) (isFreeForm_blowupPull h₁ h₂.injective h₃
      (contDiff_oneWedge.comp (hθ.prodMk hΘ)))
    rw [show κ y = blowupPull ε Θ y from ContinuousAlternatingMap.ext fun w => he y hy w]
    exact (oneWedge_compContinuousLinearMap _ _ _).symm
  | add _ _ ih ih' =>
    refine .congr (fun y hy => ?_) ((ih hθ).add (ih' hθ))
    exact oneWedge_add_right _ _ _
  | @integral m r κ h ih =>
    have hθ' : ContDiff ℝ ∞ fun z : BlowupSpace D (m + 1) =>
        (θ (forgetPoints Fin.castSucc z)).comp (forgetPoints Fin.castSucc) :=
      (hθ.comp (forgetPoints (Fin.castSucc (n := m))).contDiff).clm_comp contDiff_const
    refine .congr (fun y hy => (lastPointIntegral_oneWedge h.isLogForm
      (L := fun y => ((θ (forgetPoints Fin.castSucc (blowupMap (ε ∘ y)))).comp
        (forgetPoints Fin.castSucc)).comp (blowupTangent ε y))
      (ℓ := (θ (blowupMap (ε ∘ y))).comp (blowupTangent ε y)) hy fun x hx => ?_).symm)
      (.integral ((ih hθ').recast (by omega : r + n + 1 = r + 1 + n)))
    have hc : (Fin.snoc y x : Fin (m + 1) → N) ∘ Fin.castSucc = y := funext fun i => by simp
    rw [ContinuousLinearMap.comp_assoc, forgetPoints_comp_blowupTangent (Fin.castSucc_injective m)
      (h₂.injective.comp (Fin.snoc_injective_iff.2 ⟨hy, hx⟩)),
      forgetPoints_blowupMap (Fin.castSucc_injective m), Function.comp_assoc, hc]
    rfl
  | congr he _ ih =>
    exact .congr (fun y hy => congrArg _ (he y hy)) (ih hθ)

end QuantisationTheory.BVBFV

end
