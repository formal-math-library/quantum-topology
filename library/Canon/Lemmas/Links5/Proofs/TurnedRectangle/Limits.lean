/-
Right-hand sides and unknowns of a rectangle under the turn.
-/
import Canon.Lemmas.Links5.Proofs.RegularRectangle.RectangleField
import Canon.Lemmas.Links5.Proofs.TurnedRectangle.Ends

/-!
# Right-hand sides and unknowns under the turn

A function with limits at the four ends of the rectangle of the dual height has them, read at the
turned points, at the ends of the rectangle.  So the turned unknowns of a rectangle are unknowns
again, and the factor of right-hand sides has an inverse with limits.

## Main results

* `Links5.mem_rectangleTargets_iff_endPoint`: the right-hand sides in the coordinates of the ends.
* `Links5.endLimit_comp_turnPoint`: limits at the ends.
* `Links5.exists_endLimit_inv_turnFactor`: the inverse of the factor of right-hand sides.
* `Links5.turnSection_mem`: **the turned unknowns**.
-/

open Set Complex FloerTheory.RectangleSigns
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding rectangleStrip
open FloerAnalysis.Orientation (EndLimit)
open FloerAnalysis.Punctured (puncturedStrip moveTime)
open FloerAnalysis.StripTurn (turn turn_turn turn_apply turn_mem_strip_iff)
open FarFloer.Signs (turn_fst turn_snd endLimit_inv_halfPlanePoint cornerDerivative_ne_zero)
open FarFloer.ContactIndependence (halfPlanePoint cornerDerivative scaleBy triangleWeight)
open Published5 (rectangleStrip rectangleTargets rectangleSections)
open scoped Real ContDiff ComplexConjugate

noncomputable section

namespace Links5

variable {d : ℕ} {k h : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The half turn of the strip exchanges its ends. -/
theorem endLimit_comp_turn {f : ℝ × ℝ → F} {l : ℝ → F} {σ : ℤˣ} (hf : EndLimit f l σ) :
    EndLimit (f ∘ turn) (fun s => l (1 - s)) (-σ) := by
  have := EndLimit.comp_near (η := -1) (σ := -σ) (f := f) (l := l) (by simpa using hf)
    (EndLimit.const 0 (-σ)) (v := (1, 0)) (fun s hs => by
      constructor <;> simp <;> linarith [hs.1, hs.2]) (T₀ := 0) (Φ := turn)
    fun p hp _ => ⟨by simp [turn_apply, Prod.ext_iff]; ring, turn_mem_strip_iff.2 hp⟩
  exact this.congr_limit fun s _ => by simp; ring_nf

/-- **The right-hand sides** in the coordinates of the four ends. -/
theorem mem_rectangleTargets_iff_endPoint {f : ℝ × ℝ → Fin d → ℂ} :
    f ∈ rectangleTargets d h ↔ (∀ p ∉ rectangleStrip h, f p = 0) ∧
      ContDiffOn ℝ ∞ f (rectangleStrip h) ∧
        ∀ j, EndLimit (f ∘ endPoint h j) (fun _ => 0) (-1) := by
  rw [mem_rectangleTargets_iff, rectangleStrip_eq_puncturedStrip]
  constructor
  · rintro ⟨h0, hs, he, hp⟩
    refine ⟨h0, hs, fun j => ?_⟩
    fin_cases j
    exacts [he (-1), hp 0 (by simp), hp h (by simp), endLimit_comp_turn (he 1)]
  · rintro ⟨h0, hs, he⟩
    refine ⟨h0, hs, fun σ => ?_, fun c hc => ?_⟩
    · rcases Int.units_eq_one_or σ with rfl | rfl
      · have := endLimit_comp_turn (he 3)
        simpa [Function.comp_def, endPoint, turn_turn] using this
      · exact he 0
    · rcases Finset.mem_insert.1 hc with rfl | hc
      · exact he 1
      · exact Finset.mem_singleton.1 hc ▸ he 2

/-- **Limits at the ends.**  A function with a limit at an end of the rectangle of the dual height
has it, read at the turned points, at the end before. -/
theorem endLimit_comp_turnPoint (hk : 0 < k) {f : ℝ × ℝ → F} {l : ℝ → F} {j : Fin 4}
    (hf : EndLimit (f ∘ endPoint (dualHeight k) (j + 1)) l (-1)) :
    EndLimit ((f ∘ turnPoint k) ∘ endPoint k j) l (-1) := by
  obtain ⟨α, β, T, -, -, h⟩ := exists_turnPoint_endPoint hk j
  exact (endLimit_comp_affineCoordinate hf α β).congr (T₀ := T) fun q hq ht =>
    congrArg f (h q hq (by simpa using neg_le_neg ht)).1

/-- The turn is smooth on the rectangle. -/
theorem contDiffOn_turnPoint (k : ℝ) : ContDiffOn ℝ ∞ (turnPoint k) (rectangleStrip k) := by
  obtain ⟨O, g, -, hO, hg, he⟩ := exists_extension_turnStrip k
  rw [rectangleStrip_eq_puncturedStrip]
  exact (hg.mono hO).congr fun p hp => (he hp).symm

/-- The turn carries the rectangle to that of the dual height. -/
theorem mapsTo_turnPoint (hk : 0 < k) :
    MapsTo (turnPoint k) (rectangleStrip k) (rectangleStrip (dualHeight k)) := by
  rw [rectangleStrip_eq_puncturedStrip, rectangleStrip_eq_puncturedStrip]
  exact mapsTo_turnStrip_puncturedStrip hk

/-- At each end the scale is of the order of the derivative of the coordinate. -/
theorem exists_endLimit_scale (hh : 0 < h) (j : Fin 4) : ∃ l l' : ℝ → ℂ,
    EndLimit (fun q => (rectangleScale h (endPoint h j q) : ℂ) / endFactor j q) l (-1) ∧
      EndLimit (fun q => endFactor j q / (rectangleScale h (endPoint h j q) : ℂ)) l' (-1) := by
  have hw := isStripScale_rectangleScale hh
  have hcast : ContDiff ℝ ∞ fun a : ℝ => (a : ℂ) := ofRealCLM.contDiff
  have hneg : ContDiff ℝ ∞ fun a : ℝ => (a : ℂ) / -1 := hcast.div_const _
  have hneg' : ContDiff ℝ ∞ fun a : ℝ => -1 * (a : ℂ) := contDiff_const.mul hcast
  fin_cases j
  · refine ⟨_, _, ((hw.endLimit (-1)).comp_contDiff hcast).congr (T₀ := 0) fun q _ _ => ?_,
      ((hw.endLimit_inv (-1)).comp_contDiff hcast).congr (T₀ := 0) fun q _ _ => ?_⟩ <;>
      simp [endPoint, endFactor]
  · obtain ⟨l, hl⟩ := hw.factor 0 (by simp)
    obtain ⟨l', hl'⟩ := hw.factor_inv 0 (by simp)
    exact ⟨l, l', hl, hl'⟩
  · obtain ⟨l, hl⟩ := hw.factor h (by simp)
    obtain ⟨l', hl'⟩ := hw.factor_inv h (by simp)
    exact ⟨l, l', hl, hl'⟩
  · refine ⟨_, _, ((endLimit_comp_turn (hw.endLimit 1)).comp_contDiff hneg).congr (T₀ := 0)
      fun q _ _ => ?_, ((endLimit_comp_turn (hw.endLimit_inv 1)).comp_contDiff hneg').congr
        (T₀ := 0) fun q _ _ => ?_⟩ <;> simp [endPoint, endFactor, div_eq_mul_inv]

/-- The scale of the operators on the rectangle is the product of two weights. -/
theorem rectangleScale_eq (h : ℝ) (p : ℝ × ℝ) :
    rectangleScale h p = triangleWeight (p - (0, h)) * triangleWeight p := by
  rw [rectangleScale, moveTime_eq_add, sub_eq_add_neg, Prod.neg_mk, neg_zero]

/-- The derivative of the coordinate at an end is not zero. -/
theorem endFactor_ne_zero {q : ℝ × ℝ} (hq : q.2 < 0) (j : Fin 4) : endFactor j q ≠ 0 := by
  fin_cases j
  exacts [one_ne_zero, cornerDerivative_ne_zero hq, cornerDerivative_ne_zero hq,
    neg_ne_zero.2 one_ne_zero]

/-- The derivative of an affine map of the half plane, in the coordinates of the strip, and its
inverse tend to one far down. -/
theorem endLimit_affineFactor (c : ℝ) :
    EndLimit (fun q => 1 + (c : ℂ) * (halfPlanePoint q)⁻¹) (fun _ => (1 : ℂ)) (-1) ∧
      EndLimit (fun q => (1 + (c : ℂ) * (halfPlanePoint q)⁻¹)⁻¹) (fun _ => (1 : ℂ)) (-1) := by
  have hN : EndLimit (fun q => 1 + (c : ℂ) * (halfPlanePoint q)⁻¹) (fun _ => (1 : ℂ)) (-1) :=
    (endLimit_inv_halfPlanePoint.comp_contDiff (Φ := fun z : ℂ => 1 + c * z)
      (by fun_prop)).congr_limit fun _ _ => by simp
  exact ⟨hN, (hN.comp (Φ := fun a : ℝ × ℂ => a.2⁻¹) (V := {a | a.2 ≠ 0})
    (isOpen_ne_fun continuous_snd continuous_const) (fun a ha =>
      (contDiffAt_snd.inv ha.2).contDiffWithinAt) fun _ _ => one_ne_zero).congr_limit
        fun _ _ => by simp⟩

/-- **The inverse of the factor of right-hand sides** has limits at the ends. -/
theorem exists_endLimit_inv_turnFactor (hk : 0 < k) (j : Fin 4) :
    ∃ l, EndLimit ((fun p => (turnFactor k p)⁻¹) ∘ endPoint k j) l (-1) := by
  obtain ⟨α, β, T, -, hT0, h⟩ := exists_turnPoint_endPoint hk j
  obtain ⟨-, m, -, hm⟩ := exists_endLimit_scale hk j
  obtain ⟨m', -, hm', -⟩ := exists_endLimit_scale (dualHeight_pos hk) (j + 1)
  refine ⟨_, (((hm.prodMk (endLimit_comp_affineCoordinate hm' α β)).prodMk
    (endLimit_affineFactor (β / α)).1).comp_contDiff (Φ := fun a : (ℂ × ℂ) × ℂ =>
      conj (a.1.1 * a.1.2 * a.2)) (conjCLE.contDiff.comp ((contDiff_fst.fst.mul
        contDiff_fst.snd).mul contDiff_snd))).congr (T₀ := T) fun q hq ht => ?_⟩
  obtain ⟨h1, h2⟩ := h q hq (by simpa using neg_le_neg ht)
  have hq0 : q.2 < 0 := by simp at ht; linarith
  rw [Function.comp_apply, turnFactor, h1, eq_div_of_mul_eq (endFactor_ne_zero hq0 j) h2,
    ← conj_ofReal, ← map_mul, ← map_inv₀]
  refine congrArg conj ?_
  push_cast
  simp only [mul_inv, inv_div, div_mul_eq_div_div, div_inv_eq_mul, Function.comp_apply]
  ring

/-- The derivative of the turn is smooth. -/
theorem contDiffOn_turnDeriv (k : ℝ) :
    ContDiffOn ℝ ∞ (fun p => turnDeriv k (equivRealProdCLM.symm p)) (rectangleStrip k) := by
  rw [rectangleStrip_eq_puncturedStrip]
  refine ContDiffOn.congr (f := fun p => (cornerExp k (equivRealProdCLM.symm p) - 1)⁻¹)
    (ContDiffOn.inv ?_ fun p hp => sub_ne_zero.2 (cornerExp_ne_one_of_mem hp (by simp)))
    fun p hp => turnDeriv_eq_inv (cornerExp_ne_one_of_mem hp (by simp))
  exact (((by unfold cornerExp; fun_prop : ContDiff ℂ ∞ (cornerExp k)).restrict_scalars
    ℝ).comp equivRealProdCLM.symm.contDiff).contDiffOn.sub contDiffOn_const

/-- The factor of right-hand sides is smooth. -/
theorem contDiffOn_turnFactor (hk : 0 < k) : ContDiffOn ℝ ∞ (turnFactor k) (rectangleStrip k) := by
  have hs := contDiffOn_turnPoint k
  have hm := mapsTo_turnPoint hk
  have hd := contDiffOn_turnDeriv k
  have hw := isStripScale_rectangleScale hk
  have hw' := isStripScale_rectangleScale (dualHeight_pos hk)
  rw [rectangleStrip_eq_puncturedStrip] at hs hm hd ⊢
  rw [rectangleStrip_eq_puncturedStrip] at hm
  refine ((ofRealCLM.contDiff.comp_contDiffOn ((hw.contDiffOn.div (hw'.contDiffOn.comp hs hm)
    fun p hp => (hw'.pos _ (hm hp)).ne'))).mul (conjCLE.contDiff.comp_contDiffOn hd)).congr
      fun p _ => ?_
  rfl

/-- The action of numbers through a structure is smooth. -/
theorem contDiff_scaleBy : ContDiff ℝ ∞ fun a : (ℂ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) ×
    (Fin d → ℂ) => scaleBy a.1.1 a.1.2 a.2 := by
  have h1 : ContDiff ℝ ∞ fun a : ℂ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => scaleBy a.1 a.2 :=
    ((reCLM.contDiff.comp contDiff_fst).smul contDiff_const).add
      ((imCLM.contDiff.comp contDiff_fst).smul contDiff_snd)
  exact (h1.comp contDiff_fst).clm_apply contDiff_snd

/-- **Turned unknowns** are unknowns. -/
theorem turnSection_mem (hk : 0 < k) {ξ : ℝ × ℝ → Fin d → ℂ}
    (hξ : ξ ∈ rectangleSections d (dualHeight k)) : turnSection k ξ ∈ rectangleSections d k := by
  obtain ⟨ht, hr⟩ := hξ
  have ht' := mem_rectangleTargets_iff_endPoint.1 ht
  refine ⟨mem_rectangleTargets_iff_endPoint.2 ⟨fun p hp => indicator_of_notMem hp _, ?_,
    fun j => ?_⟩, fun t => ?_⟩
  · exact (ht'.2.1.comp (contDiffOn_turnPoint k) (mapsTo_turnPoint hk)).congr fun p hp => by
      rw [turnSection, indicator_of_mem hp]
  · obtain ⟨T, -, hT⟩ := exists_endPoint_mem k j
    refine (endLimit_comp_turnPoint hk (ht'.2.2 (j + 1))).congr (T₀ := T) fun q hq ht => ?_
    refine indicator_of_mem ?_ _
    rw [rectangleStrip_eq_puncturedStrip]
    exact hT q hq (by simpa using neg_le_neg ht)
  · have hedge : ∀ p : ℝ × ℝ, (p ∈ rectangleStrip k → (turnPoint k p).1 = 0 ∨
        (turnPoint k p).1 = 1) → turnSection k ξ p ∈ realVectors d := fun p hp => by
      by_cases h : p ∈ rectangleStrip k
      · rw [turnSection, indicator_of_mem h, Function.comp_apply,
          ← Prod.mk.eta (p := turnPoint k p)]
        rcases hp h with e | e <;> rw [e]
        exacts [(hr _).1, (hr _).2]
      · rw [turnSection, indicator_of_notMem h]
        exact fun _ => rfl
    obtain ⟨h1, h0⟩ := turnStrip_edges (t := t) hk
    refine ⟨hedge _ fun h => ?_, hedge _ fun _ => Or.inl h1.1⟩
    have hne := h.2
    rw [rectangleStrip_eq_puncturedStrip] at h
    obtain ⟨ha, hb, hc⟩ := h0 h
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact Or.inl (ha ht).1
    · exact absurd (Or.inl rfl) hne
    · rcases lt_trichotomy t k with hk' | rfl | hk'
      exacts [Or.inl (hb ht hk').1, absurd (Or.inr rfl) hne, Or.inr (hc hk')]

end Links5

end
