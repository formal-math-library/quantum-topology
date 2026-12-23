/-
Products and translates of maps of the strip that break.
-/
import Canon.Lemmas.Published5.BrokenStrips
import Canon.Published5.RectangleEnds

/-!
# Breaking products and breaking translates

Products of maps of the strip break when the factors do, and convergent maps that are moved up
further and further break into a constant map and their limit.

## Main results

* `Published5.IsBroken.mul`: products.
* `Published5.isBroken_of_tendsto`: translates of convergent maps.
-/

open Metric Set Filter
open HeegaardFloer hiding stripPoint
open FloerAnalysis FloerAnalysis.StripPath
open scoped Topology

namespace Published5

variable {X : Type*} [TopologicalSpace X] {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {r : ℕ → ℝ}
  {f g : C(closedBall (0 : ℂ) 1, X)}

/-- The convergence in the coordinates of the disk. -/
theorem IsBroken.breaksInto (h : IsBroken u r f g) : BreaksInto u r f g := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun U hU => ?_⟩
  rw [show diskExtension f Complex.I = f topPoint from StripDisc.diskExtension_apply topPoint.2]
    at hU
  obtain ⟨R, hR⟩ := h.2.2.2 U hU
  refine ⟨R, hR.mono fun n hn s hs t ht => ?_⟩
  have := hn t ht ⟨s, hs⟩
  rwa [← diskExtension_stripPoint_eq] at this

/-- Products break into the products of the limits. -/
theorem IsBroken.mul [Mul X] [ContinuousMul X] {u' : ℕ → C(closedBall (0 : ℂ) 1, X)}
    {f' g' : C(closedBall (0 : ℂ) 1, X)} (h : IsBroken u r f g) (h' : IsBroken u' r f' g') :
    IsBroken (fun n => u n * u' n) r (f * f') (g * g') := by
  have hl : ∀ c : ℂ, LocallyCompactSpace ↥{z : closedBall (0 : ℂ) 1 | (z : ℂ) ≠ c} := fun c =>
    (isOpen_ne_fun continuous_subtype_val continuous_const).locallyCompactSpace
  have := hl Complex.I
  have := hl (-Complex.I)
  refine ⟨h.1, h.2.1.mul h'.2.1, h.2.2.1.mul h'.2.2.1, fun U hU => ?_⟩
  obtain ⟨V, hV, V', hV', hVU⟩ := mem_nhds_prod_iff.1
    (continuous_mul.continuousAt (x := (f topPoint, f' topPoint)) hU)
  obtain ⟨R, hR⟩ := h.2.2.2 V hV
  obtain ⟨R', hR'⟩ := h'.2.2.2 V' hV'
  refine ⟨max R R', (hR.and hR').mono fun n hn t ht s => ?_⟩
  exact hVU (mk_mem_prod
    (hn.1 t ⟨(le_max_left _ _).trans ht.1, ht.2.trans (by linarith [le_max_left R R'])⟩ s)
    (hn.2 t ⟨(le_max_right _ _).trans ht.1, ht.2.trans (by linarith [le_max_right R R'])⟩ s))

/-- Convergent maps, moved up further and further, break into a constant map and the limit. -/
theorem isBroken_of_tendsto (hu : Tendsto u atTop (𝓝 f)) (hr : Tendsto r atTop atTop) :
    IsBroken (fun n => translate (-r n) (u n)) r (ContinuousMap.const _ (f bottomPoint)) f := by
  have key : ∀ U ∈ 𝓝 (f bottomPoint), ∃ R, ∀ᶠ n in atTop, u n bottomPoint ∈ U ∧
      ∀ t ≤ R, ∀ s, stripArc (u n) t s ∈ U := fun U hU => by
    have hc := (ContinuousEval.continuous_eval (F := C(closedBall (0 : ℂ) 1, X))).continuousAt
      (x := (f, bottomPoint)) hU
    obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 hc
    obtain ⟨R, hR⟩ := exists_forall_mem_bottom hW
    exact ⟨R, (hu.eventually hV).mono fun n hn => ⟨hVW (mk_mem_prod hn (mem_of_mem_nhds hW)),
      fun t ht s => hVW (mk_mem_prod hn (hR (t, s) ht))⟩⟩
  refine ⟨hr, ?_, ?_, fun U hU => ?_⟩
  · refine ContinuousMap.tendsto_nhds_compactOpen.2 fun K hK U hU hKU => ?_
    rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
    · exact Eventually.of_forall fun _ => mapsTo_empty _ _
    obtain ⟨R, hR⟩ := exists_below (hK.image continuous_subtype_val)
      (by rintro ⟨z, -, hz⟩; exact z.2 (congrArg Subtype.val hz))
    obtain ⟨R', hR'⟩ := key U (hU.mem_nhds (hKU hz₀))
    filter_upwards [hR', hr.eventually_ge_atTop (R - R')] with n h1 h2 z hz
    change translate (-r n) (u n) z ∈ U
    rcases hR z (mem_image_of_mem _ hz) with h | ⟨t, ht, s, h⟩
    · rw [h, (translate_bottom_top _ _).1]
      exact h1.1
    · rw [h]
      have := DFunLike.congr_fun (stripArc_translate (-r n) t (u n)) s
      exact (show translate (-r n) (u n) (stripPoint (t, s)) = _ from this) ▸
        h1.2 _ (by linarith) s
  · have h1 : ∀ n, translate (r n) (translate (-r n) (u n)) = u n := fun n => by
      have := translate_neg_translate (-r n) (u n)
      rwa [neg_neg] at this
    simp only [h1]
    exact ((ContinuousMap.continuous_restrict _).tendsto f).comp hu
  · obtain ⟨R, hR⟩ := key U hU
    refine ⟨-R, hR.mono fun n hn t ht s => ?_⟩
    rw [stripArc_translate]
    exact hn.2 _ (by linarith [ht.2]) s

end Published5
