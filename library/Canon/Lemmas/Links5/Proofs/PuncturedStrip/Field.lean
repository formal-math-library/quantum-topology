/-
Cauchy-Riemann operators of coefficient fields on the punctured strip.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEnds
import Canon.Lemmas.Links5.Proofs.PuncturedStrip.Spaces

/-!
# Operators of fields on the punctured strip

Good unknowns of the punctured strip are good right-hand sides that are real on the edges.  They
are sections of class `W^{1,p}`, and an operator of two smooth fields with bounded derivatives at
all ends carries them to good right-hand sides.

## Main definitions

* `Links5.IsStripSection`: the good unknowns.
* `Links5.fieldOperator`: the operator of two fields.
* `Links5.IsStripField`: smooth fields with bounded derivatives at the ends.

## Main results

* `Links5.IsStripSection.exists_section`: good unknowns are sections of class `W^{1,p}`.
* `Links5.IsStripField.isStripTarget`: the operator preserves decay.
-/

open Set Filter MeasureTheory FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured (moveTime puncturedStrip scale)
open FloerAnalysis.Transverse (endMap endMap_apply endMap_endMap endMap_mem_strip)
open FarFloer.ContactIndependence FarFloer.Signs
open scoped ContDiff Real Topology ENNReal NNReal Pointwise

noncomputable section

namespace Links5

variable {C : Finset ℝ} {c : ℝ} {d : ℕ} {w : ℝ × ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The good unknowns:** good right-hand sides that are real on the edges. -/
structure IsStripSection (C : Finset ℝ) (u : ℝ × ℝ → Fin d → ℂ) : Prop extends
    IsStripTarget C u where
  edge : ∀ x, x.1 = 0 ∨ x.1 = 1 → u x ∈ CR.realSubspace d

/-- The inverse coordinate of a puncture is the point with the side coordinate there. -/
theorem holoMap_cornerInv (c : ℝ) {y : ℝ × ℝ} (hy : y ∈ strip) (hτ : y.2 < 0) :
    holoMap (cornerInv c) y = puncturePoint c (holoMap sideCoordinate y) := by
  have h := Punctured.cornerInv_sub c c (Complex.equivRealProdCLM.symm y)
  rw [sub_self] at h
  rw [puncturePoint, (sideCoordinate_spec hy hτ).2.2.1, holoMap, holoMap, h]
  simp [moveTime, Complex.equivRealProdCLM_apply]

/-- **Good unknowns are sections** of class `W^{1,p}`. -/
theorem IsStripSection.exists_section (hC : IsSpaced C) (hp' : p ≠ ⊤) {u : ℝ × ℝ → Fin d → ℂ}
    (hu : IsStripSection C u) : ∃ ξ : Punctured.PuncturedSections d hC p, Punctured.rep ξ = u := by
  have hback : Tendsto (fun s : ℝ => s - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) tendsto_id
  obtain ⟨s, h₁, h₂, h₃, hsm, hs⟩ := ((eventually_decay (hu.endLimit 1)).and
    ((eventually_decay (hu.endLimit (-1))).and (((Finset.eventually_all C).2 fun c hc =>
      eventually_decay (hu.endLimit_puncture c hc)).and (((Finset.eventually_all C).2 fun c _ =>
        hback.eventually (eventually_contDiffOn_puncture hu.contDiffOn c)).and
          (eventually_gt_atTop 0))))).exists
  have hle : ∀ t : ℝ, s * Real.exp (-(t / s)) ≤ 4 * s * Real.exp (-(1 / s) * t) := fun t => by
    rw [show -(1 / s) * t = -(t / s) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  obtain ⟨K, hK, h⟩ := Punctured.exists_hasPuncturedDecay_of_ends hC
    (hu.contDiffOn.of_le (by exact_mod_cast le_top)) (fun x _ hx => hu.edge x hx)
    (δ := 1 / s) (R₀ := s) (K₀ := 4 * s) (by positivity) (fun x hx ht => by
      rcases le_abs.1 ht with h | h
      · exact (h₁ x hx.1 (by simpa using h)).imp (·.trans (hle _)) (·.trans (hle _))
      · exact (h₂ x hx.1 (by simpa using h)).imp (·.trans (hle _)) (·.trans (hle _)))
    fun c hc y hy hys => by
      have hy0 : y.2 < 0 := by linarith
      obtain ⟨hq, hqy, -, a, ha, hd⟩ := sideCoordinate_spec hy hy0
      set q := holoMap sideCoordinate y
      obtain ⟨b₀, b₁⟩ := h₃ c hc q hq (by simp; linarith)
      have hexp : Real.exp (-(|q.2| / s)) ≤ Real.exp (1 / s * y.2) := by
        refine Real.exp_le_exp.2 ?_
        rw [abs_of_neg (by linarith), neg_div, neg_neg, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right hqy hs.le
      refine ⟨?_, ?_⟩
      · rw [holoMap_cornerInv c hy hy0]
        exact b₀.trans (mul_le_mul (by linarith) hexp (Real.exp_nonneg _) (by positivity))
      · have hopen : IsOpen {z : ℝ × ℝ | z.2 < 0} := isOpen_lt continuous_snd continuous_const
        have hev : (fun w => u (holoMap (cornerInv c) w)) =ᶠ[𝓝[strip] y]
            (u ∘ puncturePoint c) ∘ holoMap sideCoordinate :=
          mem_of_superset (inter_mem_nhdsWithin _ (hopen.mem_nhds hy0)) fun z hz =>
            congrArg u (holoMap_cornerInv c hz.1 hz.2)
        have hqs : s - 1 < ((-1 : ℤˣ) : ℤ) * q.2 := by simp; linarith
        have hdv : DifferentiableWithinAt ℝ (u ∘ puncturePoint c) strip q :=
          (differentiableWithinAt_inter ((isOpen_end (-1) (s - 1)).mem_nhds hqs)).1
            ((hsm c hc q ⟨hq, hqs⟩).differentiableWithinAt (by simp))
        have hcomp : HasFDerivWithinAt ((u ∘ puncturePoint c) ∘ holoMap sideCoordinate)
            ((fderivWithin ℝ (u ∘ puncturePoint c) strip q).comp (planeMul a)) strip y :=
          (hasFDerivWithinAt_inter (hopen.mem_nhds hy0)).1
            (hdv.hasFDerivWithinAt.comp y hd.hasFDerivWithinAt
              fun z hz => (sideCoordinate_spec hz.1 hz.2).1)
        rw [hev.fderivWithin_eq (congrArg u (holoMap_cornerInv c hy hy0)),
          hcomp.fderivWithin (TR.uniqueDiffOn_strip y hy)]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        refine (mul_le_mul b₁ ((Punctured.norm_planeMul_le a).trans (by linarith : 2 * ‖a‖ ≤ 4))
          (norm_nonneg _) (by positivity)).trans ?_
        rw [mul_comm, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
  obtain ⟨ξ, hξ⟩ := Punctured.exists_section_of_decay (hC := hC) (p := p) hp' hK (by positivity) h
  refine ⟨ξ, funext fun x => ?_⟩
  by_cases hx : x ∈ puncturedStrip C
  · exact hξ hx
  · rw [Punctured.rep_of_notMem ξ hx, hu.zero x hx]

/-! ### The operator of two fields -/

variable {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The operator `ξ ↦ w (∂ξ/∂s + A ∂ξ/∂t + B ξ)` of two fields, zero off the punctured strip. -/
def fieldOperator (C : Finset ℝ) (w : ℝ × ℝ → ℝ) (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (ξ : ℝ × ℝ → Fin d → ℂ) : ℝ × ℝ → Fin d → ℂ :=
  (puncturedStrip C).indicator fun x => w x • (fderivWithin ℝ ξ strip x (1, 0) +
    A x (fderivWithin ℝ ξ strip x (0, 1)) + B x (ξ x))

/-- Smooth coefficient fields on the punctured strip: the first squares to minus one and is
uniformly totally real on the edges, and near the ends they have bounded derivatives of all orders
in the coordinates of those ends. -/
structure IsStripField (C : Finset ℝ) (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  contDiffOn_lead : ContDiffOn ℝ ∞ A (puncturedStrip C)
  contDiffOn_zero : ContDiffOn ℝ ∞ B (puncturedStrip C)
  sq : ∀ x ∈ puncturedStrip C, ∀ v, A x (A x v) = -v
  injective : ∃ k : ℝ, ∀ x ∈ puncturedStrip C, x.1 = 0 ∨ x.1 = 1 → ∀ v,
    ‖v‖ ≤ k * (‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d (A x v)‖)
  stripBounds : ∀ σ : ℤˣ, ∃ T, HasBoundedDerivs (A ∘ endMap σ) T ∧
    HasBoundedDerivs (B ∘ endMap σ) T
  punctureBounds : ∀ c ∈ C, ∃ T, HasBoundedDerivs ((A ∘ puncturePoint c) ∘ endMap (-1)) T ∧
    HasBoundedDerivs (cornerField (A ∘ moveTime (-c)) (B ∘ moveTime (-c)) ∘ endMap (-1)) T

/-- The punctured strip is a neighbourhood of its points in the strip. -/
theorem fderivWithin_puncturedStrip {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × ℝ → F) {x : ℝ × ℝ} (hx : x ∈ puncturedStrip C) :
    fderivWithin ℝ f (puncturedStrip C) x = fderivWithin ℝ f strip x := by
  refine fderivWithin_congr_set ?_
  filter_upwards [eventually_nhdsWithin_iff.1 (Punctured.puncturedStrip_mem_nhdsWithin hx)]
    with y hy
  exact propext ⟨fun h => h.1, hy⟩

/-- A map smooth on the punctured strip is differentiable within the strip at its points. -/
theorem differentiableWithinAt_of_punctured {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} (hf : ContDiffOn ℝ ∞ f (puncturedStrip C)) {x : ℝ × ℝ}
    (hx : x ∈ puncturedStrip C) : DifferentiableWithinAt ℝ f strip x :=
  ((hf x hx).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
    (Punctured.puncturedStrip_mem_nhdsWithin hx)

/-- Derivatives within the strip of a translated map. -/
theorem fderivWithin_comp_moveTime {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × ℝ → F) (τ : ℝ) (x : ℝ × ℝ) :
    fderivWithin ℝ (f ∘ moveTime τ) strip x = fderivWithin ℝ f strip (moveTime τ x) := by
  have hs : ((0 : ℝ), -τ) +ᵥ strip = strip := by
    ext y
    rw [mem_vadd_set_iff_neg_vadd_mem]
    simp [strip]
  have h := fderivWithin_comp_add_right (𝕜 := ℝ) (f := f) (s := strip) (x := x) ((0 : ℝ), -τ)
  rw [hs] at h
  rw [moveTime_eq_add]
  exact h

/-- **The operator preserves decay.** -/
theorem IsStripField.isStripTarget (h : IsStripField C A B) (hw : IsStripScale C w)
    {u : ℝ × ℝ → Fin d → ℂ} (hu : IsStripTarget C u) :
    IsStripTarget C (fieldOperator C w A B u) := by
  have hder : ∀ {g : ℝ × ℝ → Fin d → ℂ} {σ : ℤˣ}, EndLimit g (fun _ => 0) σ → ∀ v : ℝ × ℝ,
      EndLimit (fun p => fderivWithin ℝ g strip p v) (fun _ => 0) σ := fun hg v =>
    (hg.fderivWithin_apply v).congr_limit fun s _ => by simp
  have hadd : ∀ {g g' : ℝ × ℝ → Fin d → ℂ} {σ : ℤˣ}, EndLimit g (fun _ => 0) σ →
      EndLimit g' (fun _ => 0) σ → EndLimit (fun p => g p + g' p) (fun _ => 0) σ := fun hg hg' =>
    (hg.add hg').congr_limit fun _ _ => (add_zero 0).symm
  refine ⟨fun x hx => indicator_of_notMem hx _, ?_, fun σ => ?_, fun c hc => ?_⟩
  · have hD : ∀ v, ContDiffOn ℝ ∞ (fun x => fderivWithin ℝ u strip x v) (puncturedStrip C) :=
      fun v => ((hu.contDiffOn.fderivWithin (Punctured.uniqueDiffOn_puncturedStrip C)
        le_rfl).clm_apply contDiffOn_const).congr
          fun x hx => by rw [fderivWithin_puncturedStrip u hx]
    exact (hw.contDiffOn.smul (((hD (1, 0)).add (h.contDiffOn_lead.clm_apply (hD (0, 1)))).add
      (h.contDiffOn_zero.clm_apply hu.contDiffOn))).congr fun x hx => indicator_of_mem hx _
  · obtain ⟨T, hA, hB⟩ := h.stripBounds σ
    obtain ⟨a, ha⟩ : ∃ a : ℝ, ∀ c ∈ C, |c| < a := by
      refine ⟨1 + ∑ c ∈ C, |c|, fun c hc => ?_⟩
      linarith [Finset.single_le_sum (f := fun c : ℝ => |c|) (fun _ _ => abs_nonneg _) hc]
    refine ((hw.endLimit σ).smul (hadd (hadd (hder (hu.endLimit σ) (1, 0))
      ((hder (hu.endLimit σ) (0, 1)).clm_apply hA)) ((hu.endLimit σ).clm_apply hB))).congr
        (T₀ := a) fun x hx ht => indicator_of_mem (mem_puncturedStrip_iff.2 ⟨hx, fun c hc =>
          ⟨moveTime_mem_strip.2 hx, fun h0 => ?_⟩⟩) _
    have h1 : x.2 = c := by
      have := congrArg Prod.snd (mem_singleton_iff.1 h0)
      simp only [moveTime, Prod.snd_zero] at this
      linarith
    have h2 : ((σ : ℤ) : ℝ) * x.2 ≤ |x.2| := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
    have h3 := ha c hc
    rw [h1] at h2 ht
    linarith
  · obtain ⟨T, hA, hB⟩ := h.punctureBounds c hc
    obtain ⟨l, hl⟩ := hw.factor c hc
    obtain ⟨S, hS, hS0⟩ := ((eventually_puncturePoint_mem C c).and (eventually_gt_atTop 0)).exists
    have huc := hu.endLimit_puncture c hc
    set Y : ℝ × ℝ → Fin d → ℂ := fun q => fderivWithin ℝ (u ∘ puncturePoint c) strip q (1, 0) +
      A (puncturePoint c q) (fderivWithin ℝ (u ∘ puncturePoint c) strip q (0, 1)) +
        cornerField (A ∘ moveTime (-c)) (B ∘ moveTime (-c)) q (u (puncturePoint c q))
    have hY : EndLimit Y (fun _ => 0) (-1) :=
      hadd (hadd (hder huc (1, 0)) ((hder huc (0, 1)).clm_apply hA)) (huc.clm_apply hB)
    have hre := hl.comp_contDiff (Φ := fun z : ℂ => z.re) Complex.reCLM.contDiff
    have him := hl.comp_contDiff (Φ := fun z : ℂ => -z.im) Complex.imCLM.contDiff.neg
    refine (hadd (hre.smul hY) (him.smul (hY.clm_apply hA))).congr (T₀ := S) fun q hq ht => ?_
    have hqS : q.2 ≤ -S := by simp at ht; linarith
    have hτ : q.2 < 0 := by linarith
    have hx := hS q hq hqS
    have hd : DifferentiableWithinAt ℝ (u ∘ moveTime (-c)) strip (cornerPoint q) :=
      (show DifferentiableWithinAt ℝ u strip (moveTime (-c) (cornerPoint q)) from
        differentiableWithinAt_of_punctured hu.contDiffOn hx).comp _
          ((contDiff_moveTime (-c) (n := 1)).differentiable_one _).differentiableWithinAt
            fun z hz => moveTime_mem_strip.2 hz
    have key : Punctured.cornerFactor (A (puncturePoint c q)) (cornerDerivative q)
        (fderivWithin ℝ u strip (puncturePoint c q) (1, 0) + A (puncturePoint c q)
          (fderivWithin ℝ u strip (puncturePoint c q) (0, 1)) +
            B (puncturePoint c q) (u (puncturePoint c q))) = Y q := by
      have h := cornerEquation (A := A ∘ moveTime (-c)) (B := B ∘ moveTime (-c)) hq hτ hd
        (h.sq _ hx)
      rwa [fderivWithin_comp_moveTime] at h
    rw [Function.comp_apply, fieldOperator, indicator_of_mem hx, ← key, neg_smul,
      ← sub_eq_add_neg, ← Punctured.cornerFactor_apply, Function.comp_apply,
      Punctured.cornerFactor_cornerFactor (h.sq _ hx), div_mul_cancel₀ _
        (cornerDerivative_ne_zero hτ)]
    simp [Punctured.cornerFactor_apply]

end Links5

end
