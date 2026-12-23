/-
The homotopy classes of the trajectories of monopole Floer theory.
-/
import Canon.Lemmas.Supplements.Monopole.PathClasses.LinePath
import Canon.Lemmas.Supplements.Monopole.PathClasses.Space

/-!
# The homotopy class of a trajectory

A trajectory from `a` to `b` is a path from `a` to `b` in the space of blown-up configurations
modulo gauge.  Its homotopy class relative to the ends does not change under translations in time
and gauge transformations.

## Main definitions

* `Supplements.Monopole.trajectoryPath`: the path.
* `Supplements.Monopole.trajectoryClass`: its homotopy class.
* `Supplements.Monopole.IsInClass hu0 z γ`: a path of configurations lies in a class.

## Main results

* `Supplements.Monopole.trajectoryPath_sigmoid`: the points of the path.
* `Supplements.Monopole.isInClass_iff`: each trajectory lies in one class.
* `Supplements.Monopole.trajectoryClass_eq_of_mem_unparametrisedOrbit`: the class only
  depends on the unparametrised trajectory.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer

noncomputable section

namespace Supplements.Monopole

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} (hu0 : ∀ x, u x ≠ 0)
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} {a b : CriticalClass he u q}
  {γ γ' : ℝ → BlownUp Y}

attribute [local instance] configurationTopology

/-- The gauge orbits of the points of a trajectory. -/
private def orbits (hγ : IsTrajectory he u q a b γ) (t : ℝ) : OrbitSpace he hu0 :=
  Quotient.mk _ ⟨γ t, hγ.2.1 t⟩

/-- They depend continuously on the time. -/
private theorem continuous_orbits (hγ : IsTrajectory he u q a b γ) :
    Continuous (orbits hu0 hγ) :=
  continuous_quotient_mk'.comp
    (continuous_of_isSmoothTangentPath he (γ := fun t => ⟨γ t, hγ.2.1 t⟩) hγ.1)

omit [CompactSpace Y] in
/-- They converge to the points of the ends. -/
private theorem tendsto_orbits (hγ : IsTrajectory he u q a b γ) {l : Filter ℝ}
    [l.IsCountablyGenerated] {x : CriticalClass he u q}
    (h : ∃ c, x.IsRepresentedBy he u q c ∧ TendsToPoint e l γ c) :
    Tendsto (orbits hu0 hγ) l (𝓝 (classPoint hu0 x)) := by
  obtain ⟨c, hc, h⟩ := h
  rw [classPoint_eq hu0 hc]
  exact (continuous_quotient_mk'.tendsto _).comp
    (tendsto_of_tendsToPoint (γ := fun t => ⟨γ t, hγ.2.1 t⟩) h)

/-- The **path of a trajectory** in the space of configurations modulo gauge. -/
def trajectoryPath (hγ : IsTrajectory he u q a b γ) : Path (classPoint hu0 a) (classPoint hu0 b) :=
  linePath (continuous_orbits hu0 hγ) (tendsto_orbits hu0 hγ hγ.2.2.2.1)
    (tendsto_orbits hu0 hγ hγ.2.2.2.2)

/-- The path runs through the gauge orbits of the points of the trajectory. -/
theorem trajectoryPath_sigmoid (hγ : IsTrajectory he u q a b γ) (t : ℝ) :
    trajectoryPath hu0 hγ (unitInterval.sigmoid t) = Quotient.mk _ ⟨γ t, hγ.2.1 t⟩ :=
  linePath_sigmoid _ _ _ t

/-- The **homotopy class of a trajectory** relative to its ends. -/
def trajectoryClass (hγ : IsTrajectory he u q a b γ) :
    Path.Homotopic.Quotient (classPoint hu0 a) (classPoint hu0 b) :=
  .mk (trajectoryPath hu0 hγ)

/-- A path `γ` of configurations *lies in the homotopy class* `z` if a path in `z` runs through the
gauge orbits of its points, once the line is carried to the unit interval. -/
def IsInClass {x y : OrbitSpace he hu0} (z : Path.Homotopic.Quotient x y) (γ : ℝ → BlownUp Y) :
    Prop :=
  ∃ p : Path x y, .mk p = z ∧ ∀ t h, p (unitInterval.sigmoid t) = Quotient.mk _ ⟨γ t, h⟩

/-- **Each trajectory lies in one class.** -/
theorem isInClass_iff {z : Path.Homotopic.Quotient (classPoint hu0 a) (classPoint hu0 b)}
    (hγ : IsTrajectory he u q a b γ) : IsInClass hu0 z γ ↔ trajectoryClass hu0 hγ = z :=
  ⟨fun ⟨_, h, hp⟩ => (congrArg Path.Homotopic.Quotient.mk
      (eq_linePath _ _ _ fun t => hp t (hγ.2.1 t))).symm.trans h,
    fun h => ⟨_, h, fun t _ => trajectoryPath_sigmoid hu0 hγ t⟩⟩

/-- **The class of a trajectory** does not change under translations in time and gauge
transformations. -/
theorem trajectoryClass_eq_of_mem_unparametrisedOrbit (hγ : IsTrajectory he u q a b γ)
    (hγ' : IsTrajectory he u q a b γ') (h : γ' ∈ unparametrisedOrbit he u γ) :
    trajectoryClass hu0 hγ' = trajectoryClass hu0 hγ := by
  obtain ⟨s, g, hg, h⟩ := h
  have h1 : orbits hu0 hγ' = fun t => orbits hu0 hγ (t + s) :=
    funext fun t => (Quotient.sound (s := orbitSetoid he hu0) ⟨g, hg, congrFun h t⟩).symm
  refine (Path.Homotopic.Quotient.eq.2 ?_).symm
  rw [eq_linePath (h1 ▸ continuous_orbits hu0 hγ') (h1 ▸ tendsto_orbits hu0 hγ' hγ'.2.2.2.1)
    (h1 ▸ tendsto_orbits hu0 hγ' hγ'.2.2.2.2) fun t =>
      (trajectoryPath_sigmoid hu0 hγ' t).trans (congrFun h1 t)]
  exact homotopic_linePath_add (continuous_orbits hu0 hγ) (tendsto_orbits hu0 hγ hγ.2.2.2.1)
    (tendsto_orbits hu0 hγ hγ.2.2.2.2) _ _ _

end Supplements.Monopole
