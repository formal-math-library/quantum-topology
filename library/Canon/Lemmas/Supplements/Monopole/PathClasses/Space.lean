/-
The topology of the space of blown-up configurations modulo gauge.
-/
import Canon.Lemmas.Supplements.Monopole.OrbitSpace
import Canon.Lemmas.SeibergWitten.Compactness.FrameFamily
import Canon.MonopoleFloer.Count
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# The topology of the space of blown-up configurations

The configurations `(a, r, φ)` carry the topology given by uniform convergence of all derivatives,
and the space `B^σ(Y, s)` of their gauge orbits the quotient topology.  The classes of critical
points are points of it, and smooth paths of configurations are continuous.

## Main definitions

* `Supplements.Monopole.configurationTopology e`: the topology on the configurations.
* `Supplements.Monopole.classPoint`: the gauge orbit of a class of critical points.

## Main results

* `Supplements.Monopole.tendsto_of_tendsToPoint`: limits of paths are limits in the topology.
* `Supplements.Monopole.continuous_of_isSmoothTangentPath`: smooth paths are continuous.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter MonopoleFloer

noncomputable section

namespace Supplements.Monopole

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- Smooth families are continuous with all their derivatives, uniformly on the manifold. -/
private theorem tendsSmoothly_nhds [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → Y → V}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ fun p : ℝ × Y => f p.1 p.2) (t : ℝ) :
    TendsSmoothly e (𝓝 t) f (f t) := by
  have h (w : List (Fin 3)) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞
      fun p : ℝ × Y => iteratedFrameDeriv e w (f p.1) p.2 := by
    induction w with
    | nil => exact hf
    | cons i w ih =>
      exact SeibergWitten.contMDiff_frameDeriv_family he i
        (F := fun t => iteratedFrameDeriv e w (f t)) ih
  refine fun w ε hε => ?_
  let F : C(ℝ × Y, V) := ⟨_, (h w).continuous⟩
  filter_upwards [Metric.tendstoUniformly_iff.1
    (ContinuousMap.tendsto_iff_tendstoUniformly.1 (F.curry.continuous.tendsto t)) ε hε] with s hs y
  rw [← dist_eq_norm, dist_comm]
  exact hs y

variable [MeasurableSpace Y] [BorelSpace Y]

variable (e) in
/-- The topology on the configurations `(a, r, φ)`: a set is open if each path that tends to one of
its points, with all derivatives along the manifold, stays in it in the end. -/
abbrev configurationTopology : TopologicalSpace {c : BlownUp Y // IsConfiguration e c} where
  IsOpen U := ∀ c ∈ U, ∀ γ : ℝ → {c : BlownUp Y // IsConfiguration e c},
    TendsToPoint e atTop (fun t => (γ t).1) c.1 → ∀ᶠ t in atTop, γ t ∈ U
  isOpen_univ _ _ _ _ := .of_forall fun _ => mem_univ _
  isOpen_inter _ _ hU hV c hc γ h := (hU c hc.1 γ h).and (hV c hc.2 γ h)
  isOpen_sUnion _ hS c := fun ⟨U, hU, hc⟩ γ h => (hS U hU c hc γ h).mono fun _ ht => ⟨U, hU, ht⟩

attribute [local instance] configurationTopology

/-- **Limits of paths** of configurations are limits in the topology. -/
theorem tendsto_of_tendsToPoint {l : Filter ℝ} [l.IsCountablyGenerated]
    {γ : ℝ → {c : BlownUp Y // IsConfiguration e c}} {c : {c : BlownUp Y // IsConfiguration e c}}
    (h : TendsToPoint e l (fun t => (γ t).1) c.1) : Tendsto γ l (𝓝 c) := by
  refine tendsto_of_seq_tendsto fun s hs => tendsto_nhds.2 fun U hU hc => ?_
  have h1 : Tendsto (fun t : ℝ => s ⌊t⌋₊) atTop l := hs.comp tendsto_nat_floor_atTop
  have h2 := hU c hc (fun t => γ (s ⌊t⌋₊)) ⟨fun w ε hε => h1.eventually (h.1 w ε hε),
    h.2.1.comp h1, fun w ε hε => h1.eventually (h.2.2 w ε hε)⟩
  simpa using tendsto_natCast_atTop_atTop.eventually h2

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he in
/-- **Smooth paths** of configurations are continuous. -/
theorem continuous_of_isSmoothTangentPath [CompactSpace Y]
    {γ : ℝ → {c : BlownUp Y // IsConfiguration e c}}
    (hγ : IsSmoothTangentPath (coordinates fun t => (γ t).1)) : Continuous γ :=
  continuous_iff_continuousAt.2 fun t => tendsto_of_tendsToPoint
    ⟨tendsSmoothly_nhds he hγ.1.1 t, hγ.2.continuous.tendsto t, tendsSmoothly_nhds he hγ.1.2 t⟩

variable {he} {u : (x : Y) → TangentSpace (𝓡 3) x} (hu0 : ∀ x, u x ≠ 0)
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- The point of the space of gauge orbits given by a class of critical points. -/
def classPoint (a : CriticalClass he u q) : OrbitSpace he hu0 :=
  Quot.lift (fun c : {c : BlownUp Y // IsCriticalPoint he u q c} => Quotient.mk _ ⟨c.1, c.2.1⟩)
    (fun _ _ h => Quotient.sound h) a

/-- The point of a class is the gauge orbit of each of its representatives. -/
theorem classPoint_eq {a : CriticalClass he u q} {c : BlownUp Y} (h : a.IsRepresentedBy he u q c) :
    classPoint hu0 a = Quotient.mk _ ⟨c, h.1.1⟩ := by
  obtain ⟨_, rfl⟩ := h
  rfl

end Supplements.Monopole
