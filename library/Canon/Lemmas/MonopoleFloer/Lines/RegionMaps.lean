/-
Maps between labelled data that count the solutions in a region.
-/
import Canon.Lemmas.MonopoleFloer.Lines.StillFamilies
import Canon.Lemmas.MonopoleFloer.Signs.ComplexSign
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.ClockEntries
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Limits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.RegularRegion

/-!
# Maps that count solutions in a region

A path of perturbations of a slice leads from the perturbation of one labelled datum to that of
another one. The solutions for this path on the still cylinder are counted with complex signs, in a
region only. We give names to the properties of such a path and of its count.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum.HasFallingLabels`: labels fall along chains
  of trajectories.
* `FurtherProofs.MonopoleKnot.DataPath.linePerturbation`: the perturbations of a line of data.
* `FurtherProofs.MonopoleKnot.DataPath.mixedPath`: a homotopy of paths of perturbations.
* `FurtherProofs.MonopoleKnot.DataPath.IsCountMap`: the count in a region.
* `FurtherProofs.MonopoleKnot.DataPath.IsRegionMap`: no solution lies on the border of the region.
* `FurtherProofs.MonopoleKnot.DataPath.KeepsRegion`: the same for chains; labels do not rise.
* `FurtherProofs.MonopoleKnot.DataPath.KeepsPairs`: the solutions keep the allowed pairs.
-/

open Filter MonopoleFloer Relation Set
open FurtherProofs.AdmissibleFloer (mapOfMatrix)
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Labels up to `l` fall along chains of trajectories. -/
def SliceDatum.LabelledDatum.HasFallingLabels {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {a : ℝ} (X : D.LabelledDatum lab a)
    (l : GradedLabel A) : Prop :=
  ∀ {m : GradedLabel A} {g g' : X.toChange.datum.CriticalClass} {k k' : ℤ}, m ≤ l →
    (∃ y ∈ lab m, g.IsRepresentedBy y) → ReflTransGen X.counted.IsLower (g, k) (g', k') →
      ∃ m' ≤ m, (∃ y ∈ lab m', g'.IsRepresentedBy y) ∧
        X.degree g' + m'.degree = X.degree g + m.degree - (k - k')

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}

/-- The perturbations of a line with the one-forms `w t`: the perturbation `q` long before the time
`-S`, and `q'` long after the time `S`.  The one-forms `θ t` act, too. -/
def linePerturbation (w θ : ℝ → Y → Fin 3 → ℝ) (S : ℝ)
    (q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y) (t : ℝ) (x : MonopoleFloer.Field Y) :
    MonopoleFloer.Field Y :=
  (w t + θ t, 0) + (Real.smoothTransition (-t - S) • (q x - (w (-S), 0)) +
    Real.smoothTransition (t - S) • (q' x - (w S, 0)))

/-- The combination of two paths of perturbations with the weights `1 - u` and `u`, and the
one-forms `ζ t`. -/
def mixedPath (p p' : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y) (u : ℝ)
    (ζ : ℝ → Y → Fin 3 → ℝ) (t : ℝ) (x : MonopoleFloer.Field Y) : MonopoleFloer.Field Y :=
  (1 - u) • p t x + u • p' t x + (ζ t, 0)

/-- **Count maps.**  The map `f` counts the solutions on the still cylinder for the perturbations
`p t` of the slice in the region `b < 0`, with complex signs. -/
def IsCountMap (X X' : (P.datum s).LabelledDatum lab a)
    (p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y) (b : (ℝ → MonopoleFloer.Field Y) → ℝ)
    (f : (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X'.toChange.datum.CriticalClass →₀ ℤ)) :
    Prop :=
  letI : MeasurableSpace Y := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  ∃ (r r' : ℝ) (W : (P.still s).Continuation X.counted X'.counted) (F : (P.still s).Family Unit)
    (hF : F.IsCylindrical W) (η : ℤˣ), HasTimes W r r' ∧ W.IsComplexSign η ∧
      IsEquationOf F () p ∧
      (∀ x, (F.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} 0) ∧
      f = η • mapOfMatrix (W.clockEntries hF (fun _ => ())
        fun v => b ((P.datum s).pathEquiv.symm v).2)

/-- **Region maps.**  The map `f` counts the solutions in the region `b < 0`, and no solution lies
on its border. -/
def IsRegionMap (X X' : (P.datum s).LabelledDatum lab a)
    (p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y) (b : (ℝ → MonopoleFloer.Field Y) → ℝ)
    (f : (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X'.toChange.datum.CriticalClass →₀ ℤ)) :
    Prop :=
  letI : MeasurableSpace Y := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  ∃ (r r' : ℝ) (W : (P.still s).Continuation X.counted X'.counted) (F : (P.still s).Family Unit)
    (hF : W.IsRegion F fun v => b ((P.datum s).pathEquiv.symm v).2) (η : ℤˣ), HasTimes W r r' ∧
      W.IsComplexSign η ∧ IsEquationOf F () p ∧
      f = η • mapOfMatrix (W.clockEntries hF.isRegularOver.hasRegularEnds.toIsCylindrical
        (fun _ => ()) fun v => b ((P.datum s).pathEquiv.symm v).2)

section

variable {X X' : (P.datum s).LabelledDatum lab a}
  {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {b b' : (ℝ → MonopoleFloer.Field Y) → ℝ}
  {f : (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X'.toChange.datum.CriticalClass →₀ ℤ)}

/-- The numbers of solutions in a region depend on the region only. -/
theorem IsCountMap.congr (hf : IsCountMap X X' p b f) (h : ∀ z, b z < 0 ↔ b' z < 0) :
    IsCountMap X X' p b' f := by
  obtain ⟨r, r', W, F, hF, η, hW, hη, hp, hr, rfl⟩ := hf
  exact ⟨r, r', W, F, hF, η, hW, hη, hp, hr, congrArg (fun M => η • mapOfMatrix M) <|
    funext₂ fun _ _ => congrArg (fun S => InstantonKnot.Problem.number _ S _) <|
      Set.ext fun _ => and_congr_right fun _ => h _⟩

/-- Region maps are count maps. -/
theorem IsRegionMap.isCountMap (hf : IsRegionMap X X' p b f) : IsCountMap X X' p b f := by
  obtain ⟨r, r', W, F, hF, η, hW, hη, hp, rfl⟩ := hf
  exact ⟨r, r', W, F, _, η, hW, hη, hp, fun x z hz L hL hLf hi => hF.isRegularOver.isRegularTo x z
    ⟨hz.1, hz.2, by simp⟩ L hL hLf (hi.trans zero_le_one), rfl⟩

end

/-- The monopoles for the perturbations `p t` keep the region `b ≤ 0` and the labels up to `l`:
labels do not rise along them, and those which lead from `l` to `l` are not on the border of the
region.  Chains of trajectories may lead from the pair `x₀` to the monopole, and from it to the pair
`y₀`. -/
def KeepsRegion (X X' : (P.datum s).LabelledDatum lab a) (l : GradedLabel A)
    (p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y) (b : (ℝ → MonopoleFloer.Field Y) → ℝ) :
    Prop :=
  ∀ {z : ℝ → MonopoleFloer.Field Y} {x y x₀ y₀ : MonopoleFloer.Field Y} {m m' : GradedLabel A}
    {k k' : ℤ},
    IsFlowOn (P.datum s).isLocalFrameOn (P.datum s).field p univ z →
    TendsToField (P.datum s).frame atBot z x → TendsToField (P.datum s).frame atTop z y →
    IsStationary (P.datum s).isLocalFrameOn (P.datum s).field X.perturbation x →
    IsStationary (P.datum s).isLocalFrameOn (P.datum s).field X'.perturbation y →
    IsStationary (P.datum s).isLocalFrameOn (P.datum s).field X.perturbation x₀ →
    IsStationary (P.datum s).isLocalFrameOn (P.datum s).field X'.perturbation y₀ →
    X.toChange.datum.functional x ≤ X.toChange.datum.functional x₀ →
    X'.toChange.datum.functional y₀ ≤ X'.toChange.datum.functional y →
    X.toChange.datum.HasDegree x₀ k → X'.toChange.datum.HasDegree y₀ k' → k' ≤ k + 1 →
    m ≤ l → x₀ ∈ lab m → b z ≤ 0 → m' ≤ m → x ∈ lab m' →
      ∃ m'' ≤ m', y ∈ lab m'' ∧ (m'' = l → b z < 0)

/-- The equations for the perturbations `p t` keep the allowed pairs. -/
def KeepsPairs (X X' : (P.datum s).LabelledDatum lab a)
    (p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y) : Prop :=
  letI : MeasurableSpace Y := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  ∀ {W : (P.still s).Continuation X.counted X'.counted} {r r' : ℝ}, HasTimes W r r' →
    ∀ {F : (P.still s).Family Unit}, IsEquationOf F () p → F.KeepsAllowed W

end DataPath

end FurtherProofs.MonopoleKnot
