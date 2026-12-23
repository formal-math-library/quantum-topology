/-
Groups of cells of a cut carried into the cut along the double.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.DoubleBandDisc
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PurgedStage

/-!
# Groups in the cut along the double

Off the cells between the copies the cut along the double of a surface is the cut along the
surface. The gaps of the surface are parallel, and in one component of the bundle, exactly when
they are so as gaps of the double. So a group of cells of the cut along the surface goes to one of
the cut along the double with the same facts about the bundle, apart from the cells between the
copies.

## Main definitions

* `Pattern.IsDouble.dartMap`: the darts of the cut along the surface in the cut along the double.

## Main results

* `Pattern.IsDouble.isPartMap_dartMap`, `dartMap_mem_productDarts_iff`.
* `Pattern.IsDouble.bundleSetoid_outerGap_iff`, `isParallelGap_outerGap_iff`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsDouble

open Equiv Finset

variable {C : PatternedComplex} {P Q : C.Pattern} (h : Q.IsDouble P)
include h

/-- A gap outside the copies from the other side. -/
theorem flipGap_outerGap (x : Place P.count) :
    Q.flipGap (h.outerGap x) = h.outerGap (P.flipGap x) := by
  refine Place.ext_val rfl ?_
  simp only [flipGap, reverseGap, outerGap, h.count]
  omega

/-- A gap outside the copies from the glued region. -/
theorem glueGap_outerGap (x : Place P.count) :
    Q.glueGap (h.outerGap x) = h.outerGap (P.glueGap x) := by
  refine Place.ext_val rfl ?_
  simp only [glueGap, reverseGap, outerGap, h.count]
  omega

/-- A gap outside the copies is a strip exactly when the gap of the surface is. -/
theorem isStrip_outerGap_iff (x : Place P.count) : Q.IsStrip (h.outerGap x) ↔ P.IsStrip x := by
  constructor
  · exact h.isStrip_of_outerGap
  · rintro ⟨p, q, hp, hq, hd, hv⟩
    refine ⟨h.upper p, h.lower q, (h.place_upper p).trans (congrArg _ hp),
      (h.gapBefore_lower q).trans (congrArg _ hq), ?_⟩
    rw [h.arc_lower, h.arc_upper]
    simp only [lower, upper]
    exact ⟨hd, by omega⟩

/-- Across a strip outside the copies. -/
theorem stripMate_outerGap {x : Place P.count} (hx : P.IsStrip x) :
    Q.stripMate (h.outerGap x) = h.outerGap (P.stripMate x) := by
  obtain ⟨p, q, -, hq, -, -⟩ := hx
  rw [stripMate_eq ((h.gapBefore_lower q).trans (congrArg _ hq)), stripMate_eq hq, h.arc_lower,
    h.place_upper]

/-- The cell of a gap outside the copies is that of the gap. -/
theorem gapChainSetoid_outerGap {x : Place P.count} {v : Place Q.count}
    (hv : Q.gapChainSetoid (h.outerGap x) v) :
    ∃ y, h.outerGap y = v ∧ P.gapChainSetoid x y := by
  let T : Place Q.count → Prop := fun v => ∃ y, h.outerGap y = v ∧ P.gapChainSetoid x y
  have hflip : ∀ v, T v → T (Q.flipGap v) := by
    rintro _ ⟨y, rfl, hy⟩
    exact ⟨_, (h.flipGap_outerGap y).symm, hy.trans _ _ _ (.rel _ _ (.inl rfl))⟩
  have hmate : ∀ v, Q.IsStrip v → T v → T (Q.stripMate v) := by
    rintro _ hs ⟨y, rfl, hy⟩
    have hs' := (h.isStrip_outerGap_iff y).1 hs
    exact ⟨_, (h.stripMate_outerGap hs').symm, hy.trans _ _ _ (.rel _ _ (.inr ⟨hs', rfl⟩))⟩
  suffices key : ∀ u v, Q.gapChainSetoid u v → (T u ↔ T v) from
    (key _ _ hv).1 ⟨x, rfl, .refl x⟩
  intro u v huv
  induction huv with
  | rel u v huv =>
    rcases huv with rfl | ⟨hs, rfl⟩
    · exact ⟨hflip u, fun hv => Q.flipGap_flipGap u ▸ hflip _ hv⟩
    · exact ⟨hmate u hs, fun hv => hs.stripMate.2 ▸ hmate _ hs.stripMate.1 hv⟩
  | refl u => exact Iff.rfl
  | symm u v _ ih => exact ih.symm
  | trans u v w _ _ ih ih' => exact ih.trans ih'

/-- **A gap is parallel exactly when it is so in the double.** -/
theorem isParallelGap_outerGap_iff (x : Place P.count) :
    Q.IsParallelGap (h.outerGap x) ↔ P.IsParallelGap x := by
  refine ⟨fun hx y hy => ?_, fun hx v hv => ?_⟩
  · suffices key : ∀ a b, P.gapChainSetoid a b →
        Q.gapChainSetoid (h.outerGap a) (h.outerGap b) from
      (h.isStrip_outerGap_iff y).1 (hx _ (key _ _ hy))
    intro a b hab
    induction hab with
    | rel a b hab =>
      rcases hab with rfl | ⟨hs, rfl⟩
      · exact .rel _ _ (.inl (h.flipGap_outerGap a).symm)
      · exact .rel _ _ (.inr ⟨(h.isStrip_outerGap_iff a).2 hs, (h.stripMate_outerGap hs).symm⟩)
    | refl a => exact .refl _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans _ _ _ ih'
  · obtain ⟨y, rfl, hy⟩ := h.gapChainSetoid_outerGap hv
    exact (h.isStrip_outerGap_iff y).2 (hx y hy)

/-- **Gaps are in one component of the bundle exactly when they are so in the double.** -/
theorem bundleSetoid_outerGap_iff (x y : Place P.count) :
    Q.bundleSetoid (h.outerGap x) (h.outerGap y) ↔ P.bundleSetoid x y := by
  constructor
  · intro hxy
    let T : Place Q.count → Prop := fun v => ∃ z, h.outerGap z = v ∧ P.bundleSetoid x z
    have hfwd : ∀ u v, Q.IsBundleStep u v → T u → T v := by
      rintro _ v ⟨hu, hv, hstep⟩ ⟨z, rfl, hz⟩
      have hp := (h.isParallelGap_outerGap_iff z).1 hu
      have next : ∀ z', v = h.outerGap z' →
          (z' = P.flipGap z ∨ z' = P.stripMate z ∨ (C.kind z.1 = .glued ∧ z' = P.glueGap z)) →
          T v := fun z' e hs => ⟨z', e.symm, hz.trans _ _ _
        (.rel _ _ ⟨hp, (h.isParallelGap_outerGap_iff z').1 (e ▸ hv), hs⟩)⟩
      rcases hstep with rfl | rfl | ⟨hk, rfl⟩
      · exact next _ (h.flipGap_outerGap z) (.inl rfl)
      · exact next _ (h.stripMate_outerGap hp.isStrip) (.inr (.inl rfl))
      · exact next _ (h.glueGap_outerGap z) (.inr (.inr ⟨hk, rfl⟩))
    have hsymm : ∀ u v, Q.IsBundleStep u v → Q.IsBundleStep v u := by
      rintro u _ ⟨hu, hv, rfl | rfl | ⟨hk, rfl⟩⟩
      · exact ⟨hv, hu, .inl (Q.flipGap_flipGap u).symm⟩
      · exact ⟨hv, hu, .inr (.inl hu.isStrip.stripMate.2.symm)⟩
      · exact ⟨hv, hu, .inr (.inr ⟨by rw [fst_glueGap, C.kind_glue, hk],
          (Q.glueGap_glueGap u).symm⟩)⟩
    suffices key : ∀ u v, Q.bundleSetoid u v → (T u ↔ T v) by
      obtain ⟨z, hz, hxz⟩ := (key _ _ hxy).1 ⟨x, rfl, .refl x⟩
      exact h.outerGap_injective hz ▸ hxz
    intro u v huv
    induction huv with
    | rel u v huv => exact ⟨hfwd u v huv, hfwd v u (hsymm u v huv)⟩
    | refl u => exact Iff.rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih ih' => exact ih.trans ih'
  · intro hxy
    induction hxy with
    | rel a b hab =>
      obtain ⟨ha, hb, hstep⟩ := hab
      refine .rel _ _ ⟨(h.isParallelGap_outerGap_iff a).2 ha,
        (h.isParallelGap_outerGap_iff b).2 hb, ?_⟩
      rcases hstep with rfl | rfl | ⟨hk, rfl⟩
      · exact .inl (h.flipGap_outerGap a).symm
      · exact .inr (.inl (h.stripMate_outerGap ha.isStrip).symm)
      · exact .inr (.inr ⟨hk, (h.glueGap_outerGap a).symm⟩)
    | refl a => exact .refl _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- A dart of the cut along the surface in the cut along the double. -/
noncomputable def dartMap (d : Fin (C.cut P).size) : Fin (C.cut Q).size :=
  cutEquiv Q (h.doubleDart ((cutEquiv P).symm d))

/-- The map of a named dart. -/
theorem dartMap_cutEquiv (u : P.CutDart) :
    h.dartMap (cutEquiv P u) = cutEquiv Q (h.doubleDart u) := by
  rw [dartMap, Equiv.symm_apply_apply]

/-- **The cut along the surface lies in the cut along the double.** -/
theorem isPartMap_dartMap : IsPartMap h.dartMap := by
  refine ⟨fun a b e => (cutEquiv P).symm.injective (h.doubleDart_injective
    ((cutEquiv Q).injective e)), fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_⟩
  all_goals obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  · simp [dartMap, h.cutFlip_doubleDart, h.cutNext_doubleDart]
  · simp [dartMap, h.cutFlip_doubleDart]
  · simp [dartMap, h.cutGlue_doubleDart]
  · simp [dartMap, h.cutKind_doubleDart]
  · simp [dartMap, h.cutMark_doubleDart]

/-- The darts of the cut along the surface are not between the copies. -/
theorem dartMap_notMem_innerDarts (d : Fin (C.cut P).size) : h.dartMap d ∉ h.innerDarts := by
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rw [h.dartMap_cutEquiv]
  exact (h.exists_doubleDart_iff _).1 ⟨u, rfl⟩

/-- The gap of a dart follows the map. -/
theorem dartGap_doubleDart (u : P.CutDart) :
    Q.dartGap (h.doubleDart u) = h.outerGap (P.dartGap u) := by
  rcases u with x | p | p
  · rfl
  all_goals
    show (Q.arc (h.lower p)).place = _
    rw [h.arc_lower, h.place_upper]
    rfl

/-- **A dart is in the bundle exactly when its image is in the bundle of the double.** -/
theorem dartMap_mem_productDarts_iff (d : Fin (C.cut P).size) :
    h.dartMap d ∈ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps) ↔
      d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := by
  refine (h.isPartMap_dartMap.mem_productDarts_iff (fun x => ?_) d).symm
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective x
  rw [h.dartMap_cutEquiv]
  simp only [mem_bundleVerticals, parallelGaps, mem_filter, mem_univ, true_and,
    EmbeddingLike.apply_eq_iff_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, (h.isParallelGap_outerGap_iff x).2 hx, rfl⟩
  · rintro ⟨v, hv, e⟩
    rcases u with x | p | p <;> simp only [doubleDart] at e
    · injection e with e
      exact ⟨x, (h.isParallelGap_outerGap_iff x).1 (e ▸ hv), rfl⟩
    all_goals simp at e

end NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsDouble
