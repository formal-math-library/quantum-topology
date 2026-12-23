/-
Classes of the bundle at inward gaps are leaves.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.GapDiscs
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Gaps.Sheets
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Frontier
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.SurfaceSplit
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Unglue
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeProduct

/-!
# Classes of inward gaps are leaves

Where the surgery at a component of inward gaps costs more, its two sheets are a disc or a sphere
and can be told apart. On them a class of the parallelity bundle in the component is a connected
set of faces, seen once on each sheet, and the rest is connected: through the mirror and through
the gaps without strip. So the base of the class is a disc, and its frontier meets the lakes at
two corners at most. With few marks inside, the class is a leaf of the purge.

## Main results

* `Pattern.baseEuler_eq_one_of_isInwardGap`: the base is a disc with at most two corners.
* `Pattern.verticalMarks_lt_of_isInwardGap`: its marks with the frontier unglued.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles FlagSurface Relation Finset

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {x₀ : Place P.count}

/-- The steps of the bundle go both ways. -/
private theorem IsBundleStep.reverse {u v : Place P.count} (h : P.IsBundleStep u v) :
    P.IsBundleStep v u := by
  obtain ⟨hu, hv, rfl | rfl | ⟨hk, rfl⟩⟩ := h
  · exact ⟨hv, hu, .inl (P.flipGap_flipGap u).symm⟩
  · exact ⟨hv, hu, .inr (.inl hu.isStrip.stripMate.2.symm)⟩
  · exact ⟨hv, hu, .inr (.inr ⟨(C.kind_glue u.1).trans hk, (P.glueGap_glueGap u).symm⟩)⟩

variable (hs : P.IsCoorientation s) (hx₀ : P.IsInwardGap s x₀)
include hs hx₀

/-- A class of the bundle at an inward gap is inside the component. -/
private theorem inwardSetoid_of_bundleSetoid {u v : Place P.count} (h : P.bundleSetoid u v) :
    P.inwardSetoid s x₀ u ↔ P.inwardSetoid s x₀ v := by
  have step : ∀ {u v}, P.IsBundleStep u v → P.inwardSetoid s x₀ u → P.inwardSetoid s x₀ v := by
    rintro u v ⟨hu, -, h⟩ hin
    refine Setoid.trans' _ hin (EqvGen.rel _ _ ⟨(IsInwardGap.of_inwardSetoid hs hin).1 hx₀, ?_⟩)
    rcases h with h | h | h
    exacts [.inl h, .inr (.inr ⟨hu.isStrip, h⟩), .inr (.inl h)]
  change EqvGen P.IsBundleStep u v at h
  induction h with
  | rel u v h => exact ⟨step h, step h.reverse⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

variable (hp : P.IsParallelGap x₀) (hA : IsArcSystem P.arc) (hconn : P.IsConnected)
  (hK : 2 * ((lakeSegmentCount hs hx₀ : ℤ) - lakeStripCount hs hx₀) +
    markedSegmentCount hs hx₀ < 4 * gapEuler hs hx₀)
  (hfix : ∃ x : P.InwardGaps s x₀, ¬ P.IsStrip x.1)
include hp hA hconn hK hfix

variable {rel : Setoid (P.InwardGaps s x₀ × Bool)}
  {fl : P.InwardGaps s x₀ → Bool → P.InwardGaps s x₀ × Bool}

omit hp hA hconn hK hfix in
/-- A class is joined on each sheet, by steps along the flips, the strips and the gluing within
it. -/
private theorem rel_of_bundleSetoid
    (relFlip : ∀ y l, rel (fl y l) (fl (gapFlip hs hx₀ y) l))
    (relMate : ∀ y l, P.IsStrip y.1 → rel (fl y l) (fl (gapMate hs hx₀ y) l))
    (relGlue : ∀ y l, C.kind y.1.1 = .glued →
      (P.bundleSetoid x₀ (gapGlue hs hx₀ y).1 ∧ l = true ↔ P.bundleSetoid x₀ y.1 ∧ l = true) →
      rel (fl y l) (fl (gapGlue hs hx₀ y) l)) :
    ∀ y : P.InwardGaps s x₀, P.bundleSetoid x₀ y.1 → ∀ l,
      rel (fl ⟨x₀, Setoid.refl' _ _⟩ l) (fl y l) := by
  let X := P.InwardGaps s x₀
  let X₀ : X := ⟨x₀, Setoid.refl' _ _⟩
  have hstep : ∀ {y z : Place P.count}, P.bundleSetoid x₀ y → P.IsBundleStep y z →
      P.bundleSetoid x₀ z := fun h h' => Setoid.trans' _ h (EqvGen.rel _ _ h')
  have hin : ∀ {y : Place P.count}, P.bundleSetoid x₀ y → P.inwardSetoid s x₀ y := fun h =>
    (inwardSetoid_of_bundleSetoid hs hx₀ h).1 (Setoid.refl' _ _)
  let G : Place P.count → Prop := fun u =>
    ∃ hu, ∀ l, rel (fl X₀ l) (fl (⟨u, hu⟩ : X) l)
  have step : ∀ u v, P.IsBundleStep u v → P.bundleSetoid x₀ u → G u → G v := by
    rintro u v h hcu ⟨hu, hG⟩
    have hv := hin (hstep hcu h)
    refine ⟨hv, fun l => Setoid.trans' _ (hG l) ?_⟩
    obtain ⟨hpu, hpv, rfl | rfl | ⟨hk, rfl⟩⟩ := h
    · exact relFlip ⟨u, hu⟩ l
    · rw [show (⟨P.stripMate u, hv⟩ : X) = gapMate hs hx₀ ⟨u, hu⟩ from
        Subtype.ext (coe_gapMate hs hx₀ (x := ⟨u, hu⟩) hpu.isStrip).symm]
      exact relMate ⟨u, hu⟩ l hpu.isStrip
    · have e : (⟨P.glueGap u, hv⟩ : X) = gapGlue hs hx₀ ⟨u, hu⟩ :=
        Subtype.ext (coe_gapGlue hs hx₀ (x := ⟨u, hu⟩) hk).symm
      rw [e]
      refine relGlue ⟨u, hu⟩ l hk ?_
      rw [← e]
      exact and_congr_left fun _ => iff_of_true (hstep hcu
        ⟨hpu, hpv, .inr (.inr ⟨hk, rfl⟩)⟩) hcu
  have key : ∀ u v, P.bundleSetoid u v → P.bundleSetoid x₀ u → (G u ↔ G v) := by
    intro u v h
    change EqvGen P.IsBundleStep u v at h
    induction h with
    | rel u v h => exact fun hcu => ⟨step u v h hcu, step v u h.reverse (hstep hcu h)⟩
    | refl => exact fun _ => Iff.rfl
    | symm u v h ih => exact fun hcv => (ih (Setoid.trans' _ hcv (Setoid.symm' _ h))).symm
    | trans u v w h _ ih ih' => exact fun hcu => (ih hcu).trans (ih' (Setoid.trans' _ hcu h))
  intro y hy l
  obtain ⟨_, hG⟩ := (key x₀ y.1 hy (Setoid.refl' _ _)).1 ⟨X₀.2, fun _ => Setoid.refl' _ _⟩
  exact hG l

omit hp hA hconn hK hfix in
/-- A gap that is not parallel lies in a cell through both sheets. -/
private theorem rel_of_not_isParallelGap
    (relFlip : ∀ y l, rel (fl y l) (fl (gapFlip hs hx₀ y) l))
    (relMate : ∀ y l, P.IsStrip y.1 → rel (fl y l) (fl (gapMate hs hx₀ y) l))
    (relEnd : ∀ y, ¬ P.IsStrip y.1 → rel (fl y true) (fl y false)) :
    ∀ y : P.InwardGaps s x₀, ¬ P.IsParallelGap y.1 → rel (fl y true) (fl y false) := by
  let X := P.InwardGaps s x₀
  intro y hy
  obtain ⟨w, hw, hst⟩ : ∃ w, P.gapChainSetoid y.1 w ∧ ¬ P.IsStrip w := by
    by_contra! h
    exact hy h
  let R : Place P.count → Prop := fun u => ∃ hu, ∀ l, rel (fl y l) (fl (⟨u, hu⟩ : X) l)
  have h₁ : ∀ u, R u → R (P.flipGap u) := fun u ⟨hu, h⟩ =>
    ⟨(gapFlip hs hx₀ ⟨u, hu⟩).2, fun l => Setoid.trans' _ (h l) (relFlip ⟨u, hu⟩ l)⟩
  have h₂ : ∀ u, P.IsStrip u → R u → R (P.stripMate u) := fun u hu' ⟨hu, h⟩ => by
    have e := coe_gapMate hs hx₀ (x := ⟨u, hu⟩) hu'
    refine ⟨e ▸ (gapMate hs hx₀ ⟨u, hu⟩).2, fun l => Setoid.trans' _ (h l) ?_⟩
    rw [show (⟨P.stripMate u, _⟩ : X) = gapMate hs hx₀ ⟨u, hu⟩ from Subtype.ext e.symm]
    exact relMate ⟨u, hu⟩ l hu'
  have key : ∀ u v, P.gapChainSetoid u v → (R u ↔ R v) := by
    intro u v h
    induction h with
    | rel u v h =>
      rcases h with rfl | ⟨hu, rfl⟩
      · exact ⟨h₁ u, fun h => P.flipGap_flipGap u ▸ h₁ _ h⟩
      · exact ⟨h₂ u hu, fun h => hu.stripMate.2 ▸ h₂ _ hu.stripMate.1 h⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨hw', h⟩ := (key _ _ hw).1 ⟨y.2, fun _ => Setoid.refl' _ _⟩
  refine Setoid.trans' _ (h true) (Setoid.trans' _ ?_ (Setoid.symm' _ (h false)))
  exact relEnd (⟨w, hw'⟩ : X) hst

omit hA hconn hK hfix in
/-- Off a class on the upper sheet the rest is connected. -/
private theorem rel_of_not_mem
    (hflipC : ∀ y, P.bundleSetoid x₀ (gapFlip hs hx₀ y).1 ↔ P.bundleSetoid x₀ y.1)
    (hmateC : ∀ y, P.bundleSetoid x₀ (gapMate hs hx₀ y).1 ↔ P.bundleSetoid x₀ y.1)
    (relFlip : ∀ y l, rel (fl y l) (fl (gapFlip hs hx₀ y) l))
    (relMate : ∀ y l, P.IsStrip y.1 → rel (fl y l) (fl (gapMate hs hx₀ y) l))
    (relGlue : ∀ y l, C.kind y.1.1 = .glued →
      (P.bundleSetoid x₀ (gapGlue hs hx₀ y).1 ∧ l = true ↔ P.bundleSetoid x₀ y.1 ∧ l = true) →
      rel (fl y l) (fl (gapGlue hs hx₀ y) l))
    (relEnd : ∀ y, ¬ P.IsStrip y.1 → rel (fl y true) (fl y false)) :
    ∀ y l, ¬ (P.bundleSetoid x₀ y.1 ∧ l = true) →
      rel (fl ⟨x₀, Setoid.refl' _ _⟩ false) (fl y l) := by
  let X := P.InwardGaps s x₀
  let X₀ : X := ⟨x₀, Setoid.refl' _ _⟩
  let inC : X → Prop := fun y => P.bundleSetoid x₀ y.1
  have hclass := rel_of_bundleSetoid hs hx₀ relFlip relMate relGlue
  have hboth := rel_of_not_isParallelGap hs hx₀ relFlip relMate relEnd
  have hstep : ∀ {y z : Place P.count}, P.bundleSetoid x₀ y → P.IsBundleStep y z →
      P.bundleSetoid x₀ z := fun h h' => Setoid.trans' _ h (EqvGen.rel _ _ h')
  have hpar : ∀ {y : Place P.count}, P.bundleSetoid x₀ y → P.IsParallelGap y := fun {y} h => by
    rcases bundleSetoid_eq_or h with rfl | h'
    exacts [hp, h'.2]
  let Good : X → Prop := fun y => ∀ l, ¬ (inC y ∧ l = true) → rel (fl X₀ false) (fl y l)
  suffices ∀ y, Good y from this
  have hflip : ∀ y, Good y → Good (gapFlip hs hx₀ y) := fun y h l hl =>
    Setoid.trans' _ (h l (by simpa [inC, hflipC] using hl)) (relFlip y l)
  have hmate : ∀ y, Good y → Good (gapMate hs hx₀ y) := fun y h => by
    by_cases hst : P.IsStrip y.1
    · exact fun l hl => Setoid.trans' _ (h l (by simpa [inC, hmateC] using hl))
        (relMate y l hst)
    · rwa [gapMate_of_not hs hx₀ hst]
  have hglue : ∀ y, Good y → Good (gapGlue hs hx₀ y) := fun y h => by
    by_cases hk : C.kind y.1.1 = .glued
    swap
    · rwa [gapGlue_of_not hs hx₀ hk]
    intro l hl
    by_cases hz : inC (gapGlue hs hx₀ y)
    · rw [Bool.eq_false_iff.2 fun e => hl ⟨hz, e⟩]
      exact hclass _ hz false
    have hlow : rel (fl X₀ false) (fl (gapGlue hs hx₀ y) false) :=
      Setoid.trans' _ (h false (by simp)) (relGlue y false hk (by simp))
    cases l
    · exact hlow
    by_cases hy : inC y
    · refine Setoid.trans' _ hlow (Setoid.symm' _ (hboth _ fun hz' => hz ?_))
      show P.bundleSetoid x₀ _
      rw [coe_gapGlue hs hx₀ hk] at hz' ⊢
      exact hstep hy ⟨hpar hy, hz', .inr (.inr ⟨hk, rfl⟩)⟩
    · exact Setoid.trans' _ (h true (by simp [hy]))
        (relGlue y true hk (iff_of_false (fun e => hz e.1) fun e => hy e.1))
  have hiff : ∀ (r : Perm X), (∀ y, r (r y) = y) → (∀ y, Good y → Good (r y)) →
      ∀ y, Setoid.ker Good y (r y) := fun r hr h y => propext ⟨h y, fun e => hr y ▸ h _ e⟩
  intro y
  refine (iff_of_eq ((flagSetoid_le (hiff _ (gapFlip hs hx₀).symm_apply_apply hflip)
    (hiff _ (gapMate hs hx₀).symm_apply_apply hmate)
    (hiff _ (gapGlue hs hx₀).symm_apply_apply hglue)) (flagSetoid_gaps hs hx₀ X₀ y))).1 ?_
  intro l hl
  have hx : inC X₀ := Setoid.refl' _ _
  rw [Bool.eq_false_iff.2 fun e => hl ⟨hx, e⟩]

omit hs hx₀ hA hconn hK hfix in
/-- The flip, the mate and the gluing inside the bundle keep a class of the bundle. -/
private theorem bundleSetoid_mateIn_and_glueIn (y : Place P.count) (h : P.bundleSetoid x₀ y) :
    P.bundleSetoid x₀ (P.flipGap y) ∧ P.bundleSetoid x₀ (P.mateIn y) ∧
      P.bundleSetoid x₀ (P.glueIn y) := by
  have hy : P.IsParallelGap y := by
    rcases bundleSetoid_eq_or h with rfl | h'
    exacts [hp, h'.2]
  have hstep : ∀ {z : Place P.count}, P.IsBundleStep y z → P.bundleSetoid x₀ z := fun h' =>
    Setoid.trans' _ h (EqvGen.rel _ _ h')
  refine ⟨hstep ⟨hy, hy.flipGap, .inl rfl⟩, ?_, ?_⟩
  · rw [mateIn, if_pos hy]
    exact hstep ⟨hy, hy.stripMate, .inr (.inl rfl)⟩
  · by_cases hg : P.IsParallelGap y ∧ C.kind y.1 = .glued ∧ P.IsParallelGap (P.glueGap y)
    · rw [glueIn, if_pos hg]
      exact hstep ⟨hg.1, hg.2.2, .inr (.inr ⟨hg.2.1, rfl⟩)⟩
    · rwa [glueIn, if_neg hg]

omit hA hconn hK hfix in
open scoped Classical in
/-- The flags of a class on the upper sheet, with the gluing cut at its rim, are those of the base
of the class. -/
private theorem baseEuler_eq_of_sheet {H : Set (P.InwardGaps s x₀ × Bool)}
    {cut : Perm (P.InwardGaps s x₀ × Bool)}
    (hmemH : ∀ y l, fl y l ∈ H ↔ P.bundleSetoid x₀ y.1 ∧ l = true)
    {σ : P.InwardGaps s x₀ → Bool} (hfl : fl = fun y l => (y, xor l (σ y)))
    (hH : ∀ φ ∈ H, fl φ.1 true = φ) (hin' : ∀ φ ∈ H, P.bundleSetoid x₀ φ.1.1)
    (hr₁ : ∀ y l, sheetTurn hs hx₀ (fl y l) = fl (gapFlip hs hx₀ y) l)
    (hr₀ : ∀ y l, P.IsStrip y.1 → sheetEnd hs hx₀ (fl y l) = fl (gapMate hs hx₀ y) l)
    (hr₂ : ∀ y l, C.kind y.1.1 = .glued →
      sheetGlue hs hx₀ (fl y l) = fl (gapGlue hs hx₀ y) l)
    (hcin : ∀ φ, (sheetGlue hs hx₀ φ ∈ H ↔ φ ∈ H) → cut φ = sheetGlue hs hx₀ φ)
    (hcout : ∀ φ, ¬(sheetGlue hs hx₀ φ ∈ H ↔ φ ∈ H) → cut φ = φ)
    (hH₀ : ∀ φ, sheetEnd hs hx₀ φ ∈ H ↔ φ ∈ H) (hH₁ : ∀ φ, sheetTurn hs hx₀ φ ∈ H ↔ φ ∈ H)
    (hH₂ : ∀ φ, cut φ ∈ H ↔ φ ∈ H)
    (hone : FlagSurface.eulerChar ((sheetEnd hs hx₀).subtypePerm hH₀)
      ((sheetTurn hs hx₀).subtypePerm hH₁) (cut.subtypePerm hH₂) = 1) :
    P.baseEuler (univ.filter fun y => P.bundleSetoid x₀ y) = 1 := by
  subst hfl
  set fl := fun (y : P.InwardGaps s x₀) l => (y, xor l (σ y))
  set c : Finset (Place P.count) := univ.filter fun y => P.bundleSetoid x₀ y with hcdef
  let X := P.InwardGaps s x₀
  let inC : X → Prop := fun y => P.bundleSetoid x₀ y.1
  have hpar : ∀ {y : Place P.count}, P.bundleSetoid x₀ y → P.IsParallelGap y := fun {y} h => by
    rcases bundleSetoid_eq_or h with rfl | h'
    exacts [hp, h'.2]
  have hstep : ∀ {y z : Place P.count}, P.bundleSetoid x₀ y → P.IsBundleStep y z →
      P.bundleSetoid x₀ z := fun h h' => Setoid.trans' _ h (EqvGen.rel _ _ h')
  have hin : ∀ {y : Place P.count}, P.bundleSetoid x₀ y → P.inwardSetoid s x₀ y := fun h =>
    (inwardSetoid_of_bundleSetoid hs hx₀ h).1 (Setoid.refl' _ _)
  let K : Set (Place P.count) := {y | y ∈ c}
  have hmemK : ∀ y, y ∈ K ↔ P.bundleSetoid x₀ y := fun y => by simp [K, hcdef]
  let F : Perm (Place P.count) := Function.Involutive.toPerm _ P.flipGap_flipGap
  let M : Perm (Place P.count) := Function.Involutive.toPerm _ P.mateIn_mateIn
  let G : Perm (Place P.count) := Function.Involutive.toPerm _ P.glueIn_glueIn
  have hK' : ∀ (f : Perm (Place P.count)), (∀ y, f (f y) = y) →
      (∀ y, P.bundleSetoid x₀ y → P.bundleSetoid x₀ (f y)) → ∀ y, f y ∈ K ↔ y ∈ K :=
    fun f hf h y => by
      rw [hmemK, hmemK]
      exact ⟨fun e => hf y ▸ h _ e, h y⟩
  have hFK := hK' F P.flipGap_flipGap fun y h =>
    (bundleSetoid_mateIn_and_glueIn hp y h).1
  have hMK := hK' M P.mateIn_mateIn fun y h => (bundleSetoid_mateIn_and_glueIn hp y h).2.1
  have hGK := hK' G P.glueIn_glueIn fun y h => (bundleSetoid_mateIn_and_glueIn hp y h).2.2
  let e : K ≃ H :=
    { toFun := fun y => ⟨fl ⟨y.1, hin ((hmemK _).1 y.2)⟩ true,
        (hmemH _ _).2 ⟨(hmemK _).1 y.2, rfl⟩⟩
      invFun := fun φ => ⟨φ.1.1.1, (hmemK _).2 (hin' φ.1 φ.2)⟩
      left_inv := fun y => rfl
      right_inv := fun φ => Subtype.ext (hH φ.1 φ.2) }
  have hF : ∀ y, e (F.subtypePerm hFK y) = (sheetTurn hs hx₀).subtypePerm hH₁ (e y) :=
    fun y => Subtype.ext (hr₁ (⟨y.1, hin ((hmemK _).1 y.2)⟩ : X) true).symm
  have hM : ∀ y, e (M.subtypePerm hMK y) = (sheetEnd hs hx₀).subtypePerm hH₀ (e y) :=
    fun y => by
      have hy := hpar ((hmemK _).1 y.2)
      refine Subtype.ext (Eq.trans ?_ (hr₀ _ true hy.isStrip).symm)
      refine congrArg (fl · true) (Subtype.ext ?_)
      rw [coe_gapMate hs hx₀ (x := (⟨y.1, _⟩ : X)) hy.isStrip]
      show P.mateIn y.1 = _
      rw [mateIn, if_pos hy]
  have hG : ∀ y, e (G.subtypePerm hGK y) = cut.subtypePerm hH₂ (e y) := fun y => by
    have hy := (hmemK _).1 y.2
    let Y : X := ⟨y.1, hin hy⟩
    have hYH : fl Y true ∈ H := (hmemH _ _).2 ⟨hy, rfl⟩
    refine Subtype.ext ?_
    show fl (⟨P.glueIn y.1, _⟩ : X) true = cut (fl Y true)
    by_cases hk : C.kind y.1.1 = .glued
    swap
    · have hfixed : sheetGlue hs hx₀ (fl Y true) = fl Y true :=
        (sheetGlue_eq_self_iff hs hx₀).2 (gapGlue_of_not hs hx₀ hk)
      rw [hcin _ (by rw [hfixed]), hfixed]
      exact congrArg (fl · true) (Subtype.ext
        (show P.glueIn y.1 = y.1 by rw [glueIn, if_neg fun h => hk h.2.1]))
    by_cases hg : P.IsParallelGap (P.glueGap y.1)
    · have hz : inC (gapGlue hs hx₀ Y) := by
        show P.bundleSetoid x₀ _
        rw [coe_gapGlue hs hx₀ hk]
        exact hstep hy ⟨hpar hy, hg, .inr (.inr ⟨hk, rfl⟩)⟩
      rw [hcin _ (by rw [hr₂ Y true hk]; exact iff_of_true ((hmemH _ _).2 ⟨hz, rfl⟩) hYH),
        hr₂ Y true hk]
      refine congrArg (fl · true) (Subtype.ext ?_)
      rw [coe_gapGlue hs hx₀ hk]
      show P.glueIn y.1 = _
      rw [glueIn, if_pos ⟨hpar hy, hk, hg⟩]
    · have hz : ¬ inC (gapGlue hs hx₀ Y) := fun h => hg (by
        have := hpar h
        rwa [coe_gapGlue hs hx₀ hk] at this)
      rw [hcout _ fun e => hz ((hmemH _ _).1 ((hr₂ Y true hk) ▸ e.2 hYH)).1]
      exact congrArg (fl · true) (Subtype.ext
        (show P.glueIn y.1 = y.1 by rw [glueIn, if_neg fun h => hg h.2.2]))
  rw [FlagSurface.eulerChar, ← numCircles_congr e hF hG, ← numCircles_congr e hM hG,
    ← numCircles_congr e hM hF, Contraction.numCircles_comm (M.subtypePerm hMK)
      (F.subtypePerm hFK)] at hone
  simp only [numCircles, FlagMove.circleSetoid_subtypePerm] at hone
  exact hone

omit hp hA hconn hK hfix in
open scoped Classical in
/-- The corners of a class are at most the flags of its upper sheet at the rim beside a lake. -/
private theorem card_corners_le {σ : P.InwardGaps s x₀ → Bool}
    {H : Set (P.InwardGaps s x₀ × Bool)}
    (hmemH : ∀ y l, (y, xor l (σ y)) ∈ H ↔ P.bundleSetoid x₀ y.1 ∧ l = true)
    (hr₁ : ∀ y l, sheetTurn hs hx₀ (y, xor l (σ y)) =
      (gapFlip hs hx₀ y, xor l (σ (gapFlip hs hx₀ y))))
    (hr₂ : ∀ y l, C.kind y.1.1 = .glued → sheetGlue hs hx₀ (y, xor l (σ y)) =
      (gapGlue hs hx₀ y, xor l (σ (gapGlue hs hx₀ y)))) :
    (univ.filter fun y => P.bundleSetoid x₀ y ∧ C.kind y.1 = .glued ∧
      ¬ P.bundleSetoid x₀ (P.glueGap y) ∧ C.kind (P.flipGap y).1 ≠ .glued).card ≤
      Nat.card {φ // φ ∈ H ∧ sheetGlue hs hx₀ φ ∉ H ∧ ∃ ψ, sheetGlue hs hx₀ ψ = ψ ∧
        circleSetoid (sheetTurn hs hx₀) (sheetGlue hs hx₀) φ ψ} := by
  have hin : ∀ {y : Place P.count}, P.bundleSetoid x₀ y → P.inwardSetoid s x₀ y := fun h =>
    (inwardSetoid_of_bundleSetoid hs hx₀ h).1 (Setoid.refl' _ _)
  let X := P.InwardGaps s x₀
  let fl : X → Bool → X × Bool := fun y l => (y, xor l (σ y))
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (fun y => ⟨fl ⟨y.1, hin y.2.1⟩ true, ?_, ?_,
    sheetTurn hs hx₀ (fl ⟨y.1, hin y.2.1⟩ true), ?_, circleSetoid_left _ _ _⟩) ?_
  · exact (hmemH _ _).2 ⟨y.2.1, rfl⟩
  · rw [hr₂ _ true y.2.2.1, hmemH]
    intro h
    refine y.2.2.2.1 ?_
    have := h.1
    rwa [coe_gapGlue hs hx₀ (x := (⟨y.1, hin y.2.1⟩ : X)) y.2.2.1] at this
  · rw [hr₁]
    exact (sheetGlue_eq_self_iff hs hx₀).2 (gapGlue_of_not hs hx₀ y.2.2.2.2)
  · exact fun y z e => Subtype.ext (congrArg
      (fun u : {φ // _} => (u.1.1 : X).1) e)

omit hA hconn hK hfix in
/-- The flip and the mate of the gaps keep a class of the bundle. -/
private theorem bundleSetoid_gap (y : P.InwardGaps s x₀) :
    (P.bundleSetoid x₀ (gapFlip hs hx₀ y).1 ↔ P.bundleSetoid x₀ y.1) ∧
      (P.bundleSetoid x₀ (gapMate hs hx₀ y).1 ↔ P.bundleSetoid x₀ y.1) := by
  have h1 : ∀ y : P.InwardGaps s x₀, P.bundleSetoid x₀ y.1 →
      P.bundleSetoid x₀ (gapFlip hs hx₀ y).1 ∧ P.bundleSetoid x₀ (gapMate hs hx₀ y).1 := by
    intro y h
    obtain ⟨hf, hm, -⟩ := bundleSetoid_mateIn_and_glueIn hp y.1 h
    have hy : P.IsParallelGap y.1 := by
      rcases bundleSetoid_eq_or h with e | h'
      exacts [e ▸ hp, h'.2]
    rw [mateIn, if_pos hy] at hm
    exact ⟨hf, by rwa [coe_gapMate hs hx₀ hy.isStrip]⟩
  exact ⟨⟨fun h => (gapFlip hs hx₀).symm_apply_apply y ▸ (h1 _ h).1, fun h => (h1 y h).1⟩,
    fun h => (gapMate hs hx₀).symm_apply_apply y ▸ (h1 _ h).2, fun h => (h1 y h).2⟩

omit hp hfix in
open scoped Classical in
/-- The sheets are a sphere, or a disc with a side at a lake outside a set over strips. -/
private theorem eulerChar_sheets_cases {H : Set (P.InwardGaps s x₀ × Bool)}
    {σ : P.InwardGaps s x₀ → Bool} (hH : ∀ y l, (y, xor l (σ y)) ∈ H → P.IsStrip y.1) :
    2 ≤ FlagSurface.eulerChar (sheetEnd hs hx₀) (sheetTurn hs hx₀) (sheetGlue hs hx₀) ∨
      1 ≤ FlagSurface.eulerChar (sheetEnd hs hx₀) (sheetTurn hs hx₀) (sheetGlue hs hx₀) ∧
        ∃ z, sheetGlue hs hx₀ z = z ∧ z ∉ H := by
  have hlake := lakeSegmentCount_le_of_lt hs hx₀ hA hconn hK
  have hL := two_mul_lakeSegmentCount_eq hs hx₀
  have hχ := two_mul_eulerChar_sheets hs hx₀ hA
  by_cases h0 : lakeSegmentCount hs hx₀ ≤ lakeStripCount hs hx₀
  · exact .inl (by omega)
  · refine .inr ⟨by omega, ?_⟩
    obtain ⟨⟨y, hy, hy'⟩⟩ := (Nat.card_ne_zero.1 (show Nat.card {x //
      gapGlue hs hx₀ x = x ∧ gapMate hs hx₀ x = x} ≠ 0 by omega)).1
    exact ⟨(y, xor true (σ y)), (sheetGlue_eq_self_iff hs hx₀).2 hy,
      fun e => (gapMate_eq_self_iff hs hx₀ hA y).1 hy' (hH y true e)⟩

open scoped Classical in
/-- **The base of a class of inward gaps is a disc**, and its frontier meets the lakes in two
corners at most. -/
theorem baseEuler_eq_one_of_isInwardGap :
    P.baseEuler (univ.filter fun y => P.bundleSetoid x₀ y) = 1 ∧
      (univ.filter fun y => P.bundleSetoid x₀ y ∧ C.kind y.1 = .glued ∧
        ¬ P.bundleSetoid x₀ (P.glueGap y) ∧ C.kind (P.flipGap y).1 ≠ .glued).card ≤ 2 := by
  set c : Finset (Place P.count) := univ.filter fun y => P.bundleSetoid x₀ y with hcdef
  have hlake := lakeSegmentCount_le_of_lt hs hx₀ hA hconn hK
  have hL := two_mul_lakeSegmentCount_eq hs hx₀
  have hchi : 1 ≤ gapEuler hs hx₀ := by omega
  obtain ⟨σ, hσa, hσb, hσc⟩ := exists_sheet hs hx₀ hA hchi hlake hfix
  let X := P.InwardGaps s x₀
  let fl : X → Bool → X × Bool := fun y l => (y, xor l (σ y))
  have hflr : ∀ φ : X × Bool, fl φ.1 (xor φ.2 (σ φ.1)) = φ := fun φ => by simp [fl]
  let inC : X → Prop := fun y => P.bundleSetoid x₀ y.1
  have hpar : ∀ {y : Place P.count}, P.bundleSetoid x₀ y → P.IsParallelGap y := fun {y} h => by
    rcases bundleSetoid_eq_or h with rfl | h'
    exacts [hp, h'.2]
  have hstep : ∀ {y z : Place P.count}, P.bundleSetoid x₀ y → P.IsBundleStep y z →
      P.bundleSetoid x₀ z := fun h h' => Setoid.trans' _ h (EqvGen.rel _ _ h')
  have hin : ∀ {y : Place P.count}, P.bundleSetoid x₀ y → P.inwardSetoid s x₀ y := fun h =>
    (inwardSetoid_of_bundleSetoid hs hx₀ h).1 (Setoid.refl' _ _)
  have hflipC : ∀ y, inC (gapFlip hs hx₀ y) ↔ inC y := fun y =>
    (bundleSetoid_gap hs hx₀ hp y).1
  have hmateC : ∀ y, inC (gapMate hs hx₀ y) ↔ inC y := fun y => (bundleSetoid_gap hs hx₀ hp y).2
  -- the set and its rest
  let H : Set (X × Bool) := {φ | inC φ.1 ∧ xor φ.2 (σ φ.1) = true}
  have hmemH : ∀ y l, fl y l ∈ H ↔ inC y ∧ l = true := fun y l => by
    cases l <;> cases hy : σ y <;> simp [H, fl, hy]
  have hr₁ : ∀ y l, sheetTurn hs hx₀ (fl y l) = fl (gapFlip hs hx₀ y) l := fun y l => by
    simp [fl, sheetTurn_apply, hσa]
  have hr₀ : ∀ y l, P.IsStrip y.1 → sheetEnd hs hx₀ (fl y l) = fl (gapMate hs hx₀ y) l :=
    fun y l h => by simp [fl, sheetEnd_apply, hσb y h]
  have hr₀' : ∀ y l, ¬ P.IsStrip y.1 → sheetEnd hs hx₀ (fl y l) = fl y (!l) := fun y l h => by
    simp [fl, sheetEnd_apply, gapMate_of_not hs hx₀ h]
  have hr₂ : ∀ y l, C.kind y.1.1 = .glued →
      sheetGlue hs hx₀ (fl y l) = fl (gapGlue hs hx₀ y) l := fun y l h => by
    rw [sheetGlue_of_ne hs hx₀ (φ := fl y l) fun e => (gapGlue_eq_self_iff hs hx₀ y).1 e h]
    simp [fl, hσc y h]
  have hH₁ : ∀ φ, sheetTurn hs hx₀ φ ∈ H ↔ φ ∈ H := fun φ => by
    rw [← hflr φ, hr₁, hmemH, hmemH, hflipC]
  have hH₀ : ∀ φ, sheetEnd hs hx₀ φ ∈ H ↔ φ ∈ H := fun φ => by
    rw [← hflr φ]
    by_cases h : P.IsStrip φ.1.1
    · rw [hr₀ _ _ h, hmemH, hmemH, hmateC]
    · rw [hr₀' _ _ h, hmemH, hmemH]
      exact iff_of_false (fun e => h (hpar e.1).isStrip) fun e => h (hpar e.1).isStrip
  have hS := isBorderedSurface_sheets hs hx₀ hA
  let g : X × Bool → X × Bool := fun φ =>
    if sheetGlue hs hx₀ φ ∈ H ↔ φ ∈ H then sheetGlue hs hx₀ φ else φ
  have hg : Function.Involutive g := fun φ => by
    by_cases h : sheetGlue hs hx₀ φ ∈ H ↔ φ ∈ H
    · have h' : sheetGlue hs hx₀ (sheetGlue hs hx₀ φ) ∈ H ↔ sheetGlue hs hx₀ φ ∈ H := by
        rw [hS.invol₂]
        exact h.symm
      simp only [g, if_pos h, if_pos h', hS.invol₂]
    · simp only [g, if_neg h]
  let cut : Perm (X × Bool) := hg.toPerm g
  have hcin : ∀ φ, (sheetGlue hs hx₀ φ ∈ H ↔ φ ∈ H) → cut φ = sheetGlue hs hx₀ φ :=
    fun φ h => if_pos h
  have hcout : ∀ φ, ¬(sheetGlue hs hx₀ φ ∈ H ↔ φ ∈ H) → cut φ = φ := fun φ h => if_neg h
  have hH₂ : ∀ φ, cut φ ∈ H ↔ φ ∈ H := fun φ => by
    by_cases h : sheetGlue hs hx₀ φ ∈ H ↔ φ ∈ H
    · rw [hcin φ h, h]
    · rw [hcout φ h]
  let rel := flagSetoid (sheetEnd hs hx₀) (sheetTurn hs hx₀) cut
  have relFlip : ∀ y l, rel (fl y l) (fl (gapFlip hs hx₀ y) l) := fun y l =>
    hr₁ y l ▸ flagSetoid_apply₁ _ _ _ (fl y l)
  have relMate : ∀ y l, P.IsStrip y.1 → rel (fl y l) (fl (gapMate hs hx₀ y) l) := fun y l h =>
    hr₀ y l h ▸ flagSetoid_apply₀ _ _ _ (fl y l)
  have relGlue : ∀ y l, C.kind y.1.1 = .glued → (fl (gapGlue hs hx₀ y) l ∈ H ↔ fl y l ∈ H) →
      rel (fl y l) (fl (gapGlue hs hx₀ y) l) := fun y l hk h => by
    have h' := flagSetoid_apply₂ (sheetEnd hs hx₀) (sheetTurn hs hx₀) cut (fl y l)
    rwa [hcin _ (by rwa [hr₂ y l hk]), hr₂ y l hk] at h'
  -- the class is connected on each sheet, and the rest is connected
  let X₀ : X := ⟨x₀, Setoid.refl' _ _⟩
  have hclass : ∀ y, inC y → ∀ l, rel (fl X₀ l) (fl y l) :=
    rel_of_bundleSetoid hs hx₀ relFlip relMate
      fun y l hk h => relGlue y l hk (by rwa [hmemH, hmemH])
  have hGood : ∀ y l, fl y l ∉ H → rel (fl X₀ false) (fl y l) := fun y l hl =>
    rel_of_not_mem hs hx₀ hp hflipC hmateC relFlip relMate
      (fun y l hk h => relGlue y l hk (by rwa [hmemH, hmemH]))
      (fun y hy => hr₀' y true hy ▸ flagSetoid_apply₀ _ _ _ _) y l (by rwa [hmemH] at hl)
  have hjoin : ∀ φ ψ, (φ ∈ H ↔ ψ ∈ H) → rel φ ψ := by
    intro φ ψ hiff
    rw [← hflr φ, ← hflr ψ] at hiff ⊢
    by_cases h : fl φ.1 (xor φ.2 (σ φ.1)) ∈ H
    · obtain ⟨hy, hl⟩ := (hmemH _ _).1 h
      obtain ⟨hy', hl'⟩ := (hmemH _ _).1 (hiff.1 h)
      rw [hl, hl']
      exact Setoid.trans' _ (Setoid.symm' _ (hclass _ hy true)) (hclass _ hy' true)
    · exact Setoid.trans' _ (Setoid.symm' _ (hGood _ _ h)) (hGood _ _ (mt hiff.2 h))
  have hχ' := eulerChar_sheets_cases hs hx₀ hA hconn hK (H := H) (σ := σ)
    fun y l e => (hpar ((hmemH y l).1 e).1).isStrip
  have hX₀ : inC X₀ := Setoid.refl' _ _
  obtain ⟨hone, htwo⟩ := hS.eulerChar_split (isConnected_sheets hs hx₀ hconn) hH₀ hH₁ hH₂
    hcin hcout ((hmemH X₀ true).2 ⟨hX₀, rfl⟩) (y₀ := fl X₀ false) (by simp [hmemH]) hjoin hχ'
  constructor
  · exact baseEuler_eq_of_sheet hs hx₀ hp hmemH (σ := σ) rfl
      (fun φ h => (congrArg (fl φ.1) h.2.symm).trans (hflr φ)) (fun φ h => h.1)
      hr₁ hr₀ hr₂ hcin hcout hH₀ hH₁ hH₂ hone
  · exact (card_corners_le hs hx₀ hmemH hr₁ hr₂).trans htwo

open scoped Classical in
/-- **A class of inward gaps has fewer than eight marks with the frontier unglued.** -/
theorem verticalMarks_lt_of_isInwardGap (hsteady : C.HasSteadyBridges)
    (hseam : ∀ d, C.mark d = true → C.kind d = .lake)
    (hV : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps)) :
    ((C.cut P).unglue hV.isUngluable_frontier).verticalMarks
      (P.bundleVerticals (univ.filter fun y => P.bundleSetoid x₀ y)) < 8 := by
  have hcorn := (baseEuler_eq_one_of_isInwardGap hs hx₀ hp hA hconn hK hfix).2
  set c : Finset (Place P.count) := univ.filter fun y => P.bundleSetoid x₀ y with hcdef
  have hmemc : ∀ {y}, y ∈ c ↔ P.bundleSetoid x₀ y := fun {y} => by simp [hcdef]
  have hpar : ∀ {y : Place P.count}, P.bundleSetoid x₀ y → P.IsParallelGap y := fun {y} h => by
    rcases bundleSetoid_eq_or h with rfl | h'
    exacts [hp, h'.2]
  have hW := hV.isUngluable_frontier
  set W := (C.cut P).frontier (P.bundleVerticals P.parallelGaps) with hWdef
  set corners : Finset (Place P.count) := univ.filter fun y => P.bundleSetoid x₀ y ∧
    C.kind y.1 = .glued ∧ ¬ P.bundleSetoid x₀ (P.glueGap y) ∧
      C.kind (P.flipGap y).1 ≠ .glued with hcorners
  let marked : Finset (Place P.count) :=
    univ.filter fun y => P.bundleSetoid x₀ y ∧ C.kind y.1 ≠ .glued ∧ C.mark y.1 = true
  let f : Place P.count → Fin (C.cut P).size := fun y => cutEquiv P (.seg y)
  have hkind : ∀ y, (C.cut P).kind (f y) = C.kind y.1 := fun y => by rw [cut_kind, cutKind]
  have hmark : ∀ y, (C.cut P).mark (f y) = C.mark y.1 := fun y => by rw [cut_mark, cutMark]
  have hflip : ∀ y, (C.cut P).flip (f y) = f (P.flipGap y) := fun y => by rw [cut_flip_seg]
  have hflipc : ∀ {y}, P.bundleSetoid x₀ y → P.bundleSetoid x₀ (P.flipGap y) := fun h =>
    Setoid.trans' _ h (EqvGen.rel _ _ ⟨hpar h, (hpar h).flipGap, .inl rfl⟩)
  have hcorner : ∀ y, P.bundleSetoid x₀ y → f y ∈ W → C.kind (P.flipGap y).1 = .lake →
      y ∈ corners := by
    intro y hy hyW hk'
    obtain ⟨hk, hne⟩ := mem_frontier.1 hyW
    rw [hkind] at hk
    refine mem_filter.2 ⟨mem_univ _, hy, hk, fun hg => hne (iff_of_true ?_ ?_),
      fun e => RegionKind.noConfusion (hk'.symm.trans e)⟩
    · exact mem_productDarts_iff.2 (.inl (mem_bundleVerticals.2
        ⟨_, mem_parallelGaps.2 (hpar hy), rfl⟩))
    · refine mem_productDarts_iff.2 (.inl (mem_bundleVerticals.2
        ⟨_, mem_parallelGaps.2 (hpar hg), ?_⟩))
      rw [cut_glue, cutGlue, if_pos hk]
      rfl
  have hsub : (P.bundleVerticals c).filter (fun d =>
      ((C.cut P).unglue hW).kind d = .lake ∧ ((C.cut P).unglue hW).mark d = true) ⊆
      (marked ∪ corners).image f ∪ corners.image fun y => f (P.flipGap y) := by
    intro d hd
    obtain ⟨hd, hlake, hm⟩ := mem_filter.1 hd
    obtain ⟨y, hyc, rfl⟩ := mem_bundleVerticals.1 hd
    have hy := hmemc.1 hyc
    change ((C.cut P).unglue hW).mark (f y) = true at hm
    change ((C.cut P).unglue hW).kind (f y) = .lake at hlake
    rw [mark_unglue, hW.isUnglueMarked_iff (hsteady.cut P), hflip] at hm
    rcases hm with h | ⟨h, hk⟩ | ⟨h, hk⟩
    · rw [hmark] at h
      exact mem_union_left _ (mem_image.2 ⟨y, mem_union_left _ (mem_filter.2
        ⟨mem_univ _, hy, by simp [hseam _ h], h⟩), rfl⟩)
    · rw [hkind] at hk
      exact mem_union_left _ (mem_image.2 ⟨y, mem_union_right _ (hcorner y hy h hk), rfl⟩)
    · rw [hkind] at hk
      exact mem_union_right _ (mem_image.2 ⟨P.flipGap y, hcorner _ (hflipc hy) h
        (by rwa [P.flipGap_flipGap]), by rw [P.flipGap_flipGap]⟩)
  have hmarked : marked.card ≤ 2 := by
    by_cases hne : marked.Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.1 hne]
    obtain ⟨y₁, hy₁⟩ := hne
    have hin : ∀ {y}, P.bundleSetoid x₀ y → P.inwardSetoid s x₀ y := fun h =>
      (inwardSetoid_of_bundleSetoid hs hx₀ h).1 (Setoid.refl' _ _)
    have hm : ∀ {y}, y ∈ marked → P.bundleSetoid x₀ y ∧ C.kind y.1 ≠ .glued ∧ C.mark y.1 = true :=
      fun hy => (mem_filter.1 hy).2
    have hfixed : ∀ {y} (hy : y ∈ marked), gapGlue hs hx₀ ⟨y, hin (hm hy).1⟩ = ⟨y, hin (hm hy).1⟩ :=
      fun hy => gapGlue_of_not hs hx₀ (hm hy).2.1
    have hle := (isBorderedSurface_sheets hs hx₀ hA).eulerChar_le_one
      (isConnected_sheets hs hx₀ hconn)
      (φ₀ := ((⟨y₁, hin (hm hy₁).1⟩ : P.InwardGaps s x₀), true))
      ((sheetGlue_eq_self_iff hs hx₀).2 (hfixed hy₁))
    have hχ := two_mul_eulerChar_sheets hs hx₀ hA
    have hL := two_mul_lakeSegmentCount_eq hs hx₀
    have hone : markedSegmentCount hs hx₀ ≤ 1 := by omega
    rw [markedSegmentCount, Finite.card_le_one_iff_subsingleton] at hone
    have hsame : ∀ {y z} (hy : y ∈ marked) (hz : z ∈ marked), circleSetoid (gapFlip hs hx₀)
        (gapGlue hs hx₀) ⟨y, hin (hm hy).1⟩ ⟨z, hin (hm hz).1⟩ := fun hy hz =>
      (Quotient.exact (hone.elim
        (Quotient.mk _ ⟨_, _, Setoid.refl' _ _, hfixed hy, (hm hy).2.2⟩)
        (Quotient.mk _ ⟨_, _, Setoid.refl' _ _, hfixed hz, (hm hz).2.2⟩)) :)
    obtain ⟨y₂, -, huniq⟩ := existsUnique_other_fixed
      (fun x => (gapFlip hs hx₀).symm_apply_apply x) (gapFlip_ne hs hx₀)
      (fun x => (gapGlue hs hx₀).symm_apply_apply x) (hfixed hy₁)
    refine le_trans (card_le_card (t := {y₁, y₂.1}) fun z hz => ?_) card_le_two
    by_cases e : z = y₁
    · simp [e]
    · refine mem_insert_of_mem (mem_singleton.2 (congrArg Subtype.val (huniq ⟨z, hin (hm hz).1⟩
        ⟨fun h => e (congrArg Subtype.val h), hfixed hz, hsame hy₁ hz⟩)))
  calc _ ≤ _ := card_le_card hsub
    _ ≤ (marked.card + corners.card) + corners.card := (card_union_le _ _).trans
      (Nat.add_le_add (card_image_le.trans (card_union_le _ _)) card_image_le)
    _ < 8 := by omega

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
