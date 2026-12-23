/-
Signs of the linearised equations along trajectories of the blow-up, without weights.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Gauge
import Canon.Lemmas.MonopoleFloer.Opposite.DecayingPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.EndSigns

/-!
# Signs at critical points

The operators of critical points of the blow-up are limits of operators over the cylinder, like
those of monopoles.  So the linearised equation along a trajectory has signs.  Here it acts on the
paths which decay at both ends, and no weight is needed.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.Point`: critical points.
* `FurtherProofs.MonopoleKnot.SliceDatum.pointTerm`: the term of order zero of a point.
* `FurtherProofs.MonopoleKnot.SliceDatum.PointLabel`: limits of operators over the cylinder.
* `FurtherProofs.MonopoleKnot.SliceDatum.decayingSpaces`: decaying paths as square integrable
  sections over the cylinder.
* `FurtherProofs.MonopoleKnot.SliceDatum.HasLineSign`: the sign of a border.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsPointLine`: signs in normal form.
-/

open scoped Manifold ContDiff BoundedContinuousFunction Topology
open Set Filter Manifold MeasureTheory MonopoleFloer UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (weightExponent)
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable (D : SliceDatum)

/-- The critical points of the blow-up. -/
abbrev Point : Type :=
  {c : BlownUp D.Slice // IsCriticalPoint D.isLocalFrameOn D.field D.perturbation c}

/-- The bounded operator `β` is the part of order zero of the operator of the point `c`. -/
def IsPointTerm (c : BlownUp D.Slice) (β : D.ZeroTerm) : Prop :=
  ∀ v : FrameFields D.isLocalFrameOn SpinorPair, ∃ w : FrameFields D.isLocalFrameOn SpinorPair,
    ⇑w = extendedSection (extendedHessian D.isLocalFrameOn D.field D.perturbation c
      (extendedSection.symm ⇑v)) ∧
    β (D.sectionEquiv v) = ((D.sectionEquiv w - D.isParallelSymbol_slicePairSymbol.operator
      (D.sectionEquiv v) : SmoothSection D.pairs) : Completion (SmoothSection D.pairs))

open Classical in
/-- The part of order zero of the operator of the point `c`. -/
def pointTerm (c : BlownUp D.Slice) : D.ZeroTerm :=
  if h : ∃ β, D.IsPointTerm c β then h.choose else 0

/-- The limits of the operators along trajectories: critical points and complex linear operators. -/
abbrev PointLabel : Type := D.Point ⊕ D.ComplexTerm

variable {D}

/-- The term of order zero of a limit. -/
def PointLabel.term : D.PointLabel → D.ZeroTerm
  | .inl c => D.pointTerm c.1
  | .inr β => β.1

instance : SMul D.turns D.Point where
  smul g c := ⟨c.1.gauge (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ),
    (CriticalClass.IsRepresentedBy.gauge D.contMDiff_field D.field_ne_zero D.isTame
      (coe_mem_gaugeGroup g) ⟨c.2, rfl⟩).choose⟩

/-- Gauge transforms of critical points. -/
theorem Point.coe_smul (g : D.turns) (c : D.Point) :
    (g • c).1 = c.1.gauge (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ) := rfl

instance : MulAction D.turns D.Point where
  one_smul c := by
    have h := gaugeField_one (he := D.isLocalFrameOn) (u := D.field) (c.1.form, c.1.spinor)
    exact Subtype.ext (BlownUp.ext (congrArg Prod.fst h) rfl (congrArg Prod.snd h))
  mul_smul g h c := by
    refine Subtype.ext (Eq.trans ?_ (gauge_gauge_point D.field_ne_zero (coe_mem_gaugeGroup g)
      (coe_mem_gaugeGroup h) c.1).symm)
    exact congrArg (fun k : D.Slice → ℂ => c.1.gauge (e := D.frame) D.isLocalFrameOn D.field k)
      (funext fun y => mul_comm (g.1 y : ℂ) (h.1 y))

/-- Paths which decay exponentially at both ends are square integrable. -/
theorem isSquareSpace_decayingPaths : IsSquareSpace (pathsCongr D.sectionEquiv
    (slowSections D.isLocalFrameOn 0 ∘ₗ Submodule.inclusion
      (inf_le_left : decayingPaths D.Slice ≤ slowPaths D.Slice 0))) fun _ => 0 := by
  have h := isSquareSpace_slowSections (D := D) one_pos (hasRates_weightExponent 1 0)
  refine ⟨fun v w hvw => Submodule.inclusion_injective _ (h.injective hvw),
    fun v => h.continuous (Submodule.inclusion _ v), fun v => ?_, fun {θ} hθ hs v => ?_⟩
  · have h1 := h.memLp (Submodule.inclusion inf_le_left v)
    have h2 := (h.memLp ⟨_, v.2.2⟩).comp_measurePreserving (Measure.measurePreserving_neg volume)
    have h3 (t : ℝ) (ht : 0 ≤ t) : weightExponent 1 0 t = 0 := by
      simp [weightExponent, Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 ht)]
    have h4 (t : ℝ) : pathsCongr D.sectionEquiv (slowSections D.isLocalFrameOn 0) ⟨_, v.2.2⟩ (-t) =
        pathsCongr D.sectionEquiv (slowSections D.isLocalFrameOn 0)
          (Submodule.inclusion inf_le_left v) t :=
      congrArg D.sectionEquiv (FrameFields.ext'
        (congrArg (fun t => extendedSection (v.1 t)) (neg_neg t)))
    refine (h1.add h2).of_le_mul (c := 1) ?_ (.of_forall fun t => ?_)
    · simp only [Real.exp_zero, one_smul]
      exact (h.continuous (Submodule.inclusion inf_le_left v)).aestronglyMeasurable
    · simp only [Real.exp_zero, one_smul, one_mul, Pi.add_apply, Function.comp_apply, h4,
        ← add_smul, norm_smul]
      refine le_mul_of_one_le_left (norm_nonneg _) (le_trans ?_ (le_abs_self _))
      rcases le_total 0 t with ht | ht
      · simpa [h3 t ht] using (Real.exp_pos _).le
      · simpa [h3 (-t) (neg_nonneg.2 ht)] using (Real.exp_pos _).le
  · obtain ⟨u, hu⟩ := h.exists_eq_smul hθ hs v
    obtain ⟨w, hw⟩ := h.exists_eq_smul (hθ.comp contDiff_neg)
      (hs.comp_homeomorph (Homeomorph.neg ℝ)) v
    refine ⟨⟨u, u.2, ?_⟩, hu⟩
    have h1 : (fun t => u.1 (-t)) = w.1 := funext fun t => by
      have h2 := D.sectionEquiv.injective ((congrFun hu (-t)).trans (congrFun hw t).symm)
      exact extendedSection.injective (congrArg DFunLike.coe h2)
    exact (congrArg (· ∈ slowPaths D.Slice 0) h1).mpr w.2

variable (D) in
/-- The paths which decay exponentially at both ends as square integrable sections over the
cylinder. -/
def decayingSpaces : WeakSpaces (decayingPaths D.Slice) D.pairs.cylinder.jets
    (Lp SlicePair 2 D.metric.cylinder.volume) :=
  isSquareSpace_decayingPaths.weakSpaces contDiff_const

/-- The border `β` of the linearised equation along the path `γ` has the sign `s` for the signs `σ`
of operators over the cylinder. -/
def HasLineSign (σ : BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume))
    (γ : ℝ → BlownUp D.Slice) (β : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)) (s : ℤ) :
    Prop :=
  ∃ b : ℝ →ᵇ D.ZeroTerm, (∀ t, D.IsPointTerm (γ t) (b t)) ∧
    D.decayingSpaces.HasSign (D.pairs.evolution slicePairSymbol b) (σ.carried D.pairJets D.pairLp)
      β s

variable (D) in
/-- The signs `ρ` of the operators over the cylinder are in normal form: they multiply if the
cylinder is cut, gauge transformations of the slice keep them, and they are the complex signs at
complex linear limits. -/
abbrev IsPointLine (ρ : D.PointLabel → D.PointLabel →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)) : Prop :=
  IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
    (fun s t : D.PointLabel => D.lines (-1) (by norm_num) s.term t.term) D.jetTurns D.lpTurns
    (range .inr) (fun _ _ => complexSigns D.jetsI D.lpI) ρ

end FurtherProofs.MonopoleKnot.SliceDatum
