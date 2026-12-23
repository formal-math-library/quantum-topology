/-
Fewer allowed pairs for the data at the two ends of a four-manifold.
-/
import Canon.Lemmas.MonopoleFloer.Signs.FixedMetric

/-!
# Fewer allowed pairs at two ends

The data at the two ends of a four-manifold may allow fewer pairs.  The fields with given limits
stay the same, and so do the signs of the limits.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.restrict`: the four-manifold between the
  data with fewer allowed pairs.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.near_restrict`,
  `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.withLimits_restrict`: the fields.
* `FurtherProofs.MonopoleKnot.SliceDatum.Change.IsLimitSign.of_subset`: the signs.
-/

open MeasureTheory MonopoleFloer Set
open scoped ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SliceDatum

section Classes

variable {D : SliceDatum} {A : Set (MonopoleFloer.Field D.Slice)}
  {hA : ∀ g x, g ∈ gaugeGroup D.Slice → x ∈ A → gaugeField D.isLocalFrameOn D.field g x ∈ A}
  (h : D.allowed ⊆ A)
include h

/-- The monopoles of `D` are monopoles of the datum with more allowed pairs. -/
def Monopole.allow (x : D.Monopole) : (D.allow A hA).Monopole :=
  ⟨x.1, x.2.toIsMonopole, h x.2.mem_allowed⟩

/-- The classes of `D` are classes of the datum with more allowed pairs. -/
def CriticalClass.allow (g : D.CriticalClass) : (D.allow A hA).CriticalClass :=
  ⟨g.1, g.2.imp fun _ hx => ⟨h hx.1, hx.2⟩⟩

end Classes

namespace Change

variable {D : SliceDatum} {A : Set (MonopoleFloer.Field D.Slice)}

/-- The perturbation `c` with the allowed pairs `A`. -/
abbrev allow (c : D.Change) (A : Set (MonopoleFloer.Field D.Slice))
    (hA : ∀ g x, g ∈ gaugeGroup D.Slice → x ∈ A → gaugeField D.isLocalFrameOn D.field g x ∈ A) :
    D.Change :=
  { c with
    allowed := A
    gaugeField_mem := hA }

variable {c : D.Change}
  {hA : ∀ g x, g ∈ gaugeGroup D.Slice → x ∈ A → gaugeField D.isLocalFrameOn D.field g x ∈ A}
  (h : c.allowed ⊆ A) {hc : c.datum.IsRegular} {hr : (c.allow A hA).datum.IsRegular}
  {d : c.datum.OrientationData}

variable (hc hr) in
theorem toLimit_allow (s : c.datum.Label) :
    (c.allow A hA).toLimit hr.hasRegularLines (s.allow h) = c.toLimit hc.hasRegularLines s := by
  obtain s | s := s <;> rfl

/-- **The signs of limits** do not depend on the allowed pairs. -/
theorem IsLimitSign.of_subset {ρ : D.Limit → D.Limit →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    {e : (c.allow A hA).datum.Label → ℤ}
    (he : (c.allow A hA).IsLimitSign hr.hasRegularLines ρ (hr.counted d).normalSigns.line e) :
    c.IsLimitSign hc.hasRegularLines ρ (hc.counted d).normalSigns.line fun s => e (s.allow h) where
  mul_self s := he.mul_self _
  smul g s := by
    refine Eq.trans (congrArg e ?_) (he.smul g (s.allow h))
    obtain s | s := s <;> rfl
  eq_one β := he.eq_one β
  isMultiple s t := by
    have h1 := he.isMultiple (s.allow h) (t.allow h)
    rw [toLimit_allow h hc hr, toLimit_allow h hc hr, Label.term_allow, Label.term_allow,
      CountedDatum.line_normalSigns] at h1
    rw [CountedDatum.line_normalSigns]
    exact hc.officialSigns_allow hr h d s t ▸ h1

end Change

end SliceDatum

namespace SpincBundle.Continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {D D' : SliceDatum} {c : D.Change} {c' : D'.Change} {hc : c.datum.IsRegular}
  {hc' : c'.datum.IsRegular} {A : Set (MonopoleFloer.Field D.Slice)}
  {A' : Set (MonopoleFloer.Field D'.Slice)}
  {hA : ∀ g x, g ∈ gaugeGroup D.Slice → x ∈ A → gaugeField D.isLocalFrameOn D.field g x ∈ A}
  {hA' : ∀ g x, g ∈ gaugeGroup D'.Slice → x ∈ A' → gaugeField D'.isLocalFrameOn D'.field g x ∈ A'}
  {hr : (c.allow A hA).datum.IsRegular} {hr' : (c'.allow A' hA').datum.IsRegular}
  {d : c.datum.OrientationData} {d' : c'.datum.OrientationData}

/-- The four-manifold between the data with fewer allowed pairs. -/
def restrict (W : S.Continuation (hr.counted d) (hr'.counted d')) :
    S.Continuation (hc.counted d) (hc'.counted d') :=
  W.change ⟨c.perturbation, c.isTame, c.allowed, c.gaugeField_mem⟩
    ⟨c'.perturbation, c'.isTame, c'.allowed, c'.gaugeField_mem⟩

variable {W : S.Continuation (hr.counted d) (hr'.counted d')} (h : c.allowed ⊆ A)
  (h' : c'.allowed ⊆ A')

include h h' in
theorem isCylindrical_restrict {P : S.Family Unit} (hP : P.IsCylindrical W) :
    P.IsCylindrical (W.restrict (hc := hc) (hc' := hc')) where
  posDef := hP.posDef
  hasEnds :=
    ⟨hP.hasEnds.isAdapted.imp fun _ hR => Sum.rec (fun _ => hR (.inl ())) fun _ => hR (.inr ()),
      fun {_ a _} hv => hP.hasEnds.isConstantFarOut
        (a := limits (N := hr.counted d) (N' := hr'.counted d')
          (SliceDatum.CriticalClass.allow (D := c.datum) h (a (.inl ())))
          (SliceDatum.CriticalClass.allow (D := c'.datum) h' (a (.inr ())))) <|
        Sum.rec (fun _ => hv (.inl ())) fun _ => hv (.inr ())⟩
  isPerturbation_or_disjoint := hP.isPerturbation_or_disjoint

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

theorem near_restrict (x : (hc.counted d).Monopole) (y : (hc'.counted d').Monopole) :
    W.restrict.near (monopoles x y) =
      W.near (monopoles (N := hr.counted d) (N' := hr'.counted d') (x.allow h) (y.allow h')) :=
  Set.ext fun _ => exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ⟨fun h => Sum.rec (fun _ => h (.inl ())) fun _ => h (.inr ()),
      fun h => Sum.rec (fun _ => h (.inl ())) fun _ => h (.inr ())⟩

theorem withLimits_restrict (g : (hc.counted d).CriticalClass)
    (g' : (hc'.counted d').CriticalClass) : withLimits W.restrict.toEnd (limits g g') =
      withLimits W.toEnd
        (limits (N := hr.counted d) (N' := hr'.counted d') (g.allow h) (g'.allow h')) :=
  Set.ext fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun h => Sum.rec (fun _ => h (.inl ())) fun _ => h (.inr ()),
        fun h => Sum.rec (fun _ => h (.inl ())) fun _ => h (.inr ())⟩

end SpincBundle.Continuation

end FurtherProofs.MonopoleKnot
