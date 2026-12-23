import Canon.Lemmas.Manifold.QuotientManifold
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Covering.AddCircle

/-!
# The flat torus

The torus `ℝᵈ / ℤᵈ` as a smooth manifold modelled on Euclidean space `ℝᵈ`, with the manifold
structure pushed forward along the covering projection `ℝᵈ → ℝᵈ / ℤᵈ`.  Its preferred charts are
local sections of the projection, so the changes of coordinates are translations and everything
on the torus can be computed on `ℝᵈ`: tangent spaces, differential forms, the exterior derivative,
the flat metric and the standard orientation.

## Main definitions

* `Manifold.FlatTorus d`: the torus, a copy of Mathlib's `UnitAddTorus (Fin d)`, compact and
  Hausdorff, a second countable topological group with its Borel measurable structure, with
  instances `ChartedSpace (EuclideanSpace ℝ (Fin d))` and `IsManifold (𝓡 d) n`.
* `Manifold.FlatTorus.proj`: the covering projection `ℝᵈ → ℝᵈ / ℤᵈ`; `Manifold.FlatTorus.lift`:
  the section with values in `[0, 1)ᵈ`.
* `Manifold.FlatTorus.pullback η`: the pull-back to `ℝᵈ` of a differential form `η` on the torus.
* `Manifold.FlatTorus.metric d`, `Manifold.FlatTorus.orientation d`: the flat Riemannian metric
  and the standard orientation.

## Main results

* `Manifold.FlatTorus.isLocalDiffeomorph_proj`: the projection is a local diffeomorphism.
* `Manifold.FlatTorus.tangentCoordChange_eq_id`, `Manifold.FlatTorus.mfderiv_proj`: the changes of
  coordinates of tangent vectors, and the differential of the projection, are the identity.
* `Manifold.FlatTorus.continuous_tangentBundle_snd`: a tangent vector, read in `ℝᵈ`, depends
  continuously on the point of the tangent bundle.
* `Manifold.FlatTorus.isSmoothForm_iff`: a form on the torus is smooth if and only if its
  pull-back is a smooth map on `ℝᵈ`.
* `Manifold.FlatTorus.pullback_extDeriv`: the exterior derivative commutes with the pull-back.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The torus `ℝᵈ / ℤᵈ`: Mathlib's `UnitAddTorus (Fin d)`, the product of `d` copies of the
circle `ℝ / ℤ`, as a type of its own carrying the manifold structure of the quotient. -/
def FlatTorus (d : ℕ) : Type := UnitAddTorus (Fin d)

namespace FlatTorus

variable {d : ℕ}

instance : TopologicalSpace (FlatTorus d) :=
  inferInstanceAs (TopologicalSpace (UnitAddTorus (Fin d)))

instance : AddCommGroup (FlatTorus d) :=
  inferInstanceAs (AddCommGroup (UnitAddTorus (Fin d)))

instance : CompactSpace (FlatTorus d) :=
  inferInstanceAs (CompactSpace (UnitAddTorus (Fin d)))

instance : T2Space (FlatTorus d) :=
  inferInstanceAs (T2Space (UnitAddTorus (Fin d)))

instance : MeasurableSpace (FlatTorus d) :=
  inferInstanceAs (MeasurableSpace (UnitAddTorus (Fin d)))

instance : BorelSpace (FlatTorus d) :=
  inferInstanceAs (BorelSpace (UnitAddTorus (Fin d)))

instance : IsTopologicalAddGroup (FlatTorus d) :=
  inferInstanceAs (IsTopologicalAddGroup (UnitAddTorus (Fin d)))

instance : SecondCountableTopology (FlatTorus d) :=
  inferInstanceAs (SecondCountableTopology (UnitAddTorus (Fin d)))

/-- The covering projection `ℝᵈ → ℝᵈ / ℤᵈ`, reducing every coordinate modulo one. -/
def proj (x : EuclideanSpace ℝ (Fin d)) : FlatTorus d := fun i => (x i : AddCircle (1 : ℝ))

/-- A section of the covering projection: the representative with all coordinates in `[0, 1)`. -/
def lift (q : FlatTorus d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => (AddCircle.equivIco (1 : ℝ) 0 (q i) : ℝ)

/-- The section `lift` is a right inverse of the covering projection. -/
theorem proj_lift (q : FlatTorus d) : proj (lift q) = q := by
  funext i
  exact AddCircle.coe_equivIco

/-- The covering projection is additive. -/
theorem proj_add (x y : EuclideanSpace ℝ (Fin d)) : proj (x + y) = proj x + proj y := by
  funext i
  change (((x + y) i : ℝ) : AddCircle (1 : ℝ)) =
    (x i : AddCircle (1 : ℝ)) + (y i : AddCircle (1 : ℝ))
  simp

/-- The covering projection sends the origin to the neutral element of the torus. -/
theorem proj_zero : proj (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  funext i
  change (((0 : EuclideanSpace ℝ (Fin d)) i : ℝ) : AddCircle (1 : ℝ)) = 0
  simp

/-- Two points of `ℝᵈ` have the same image in the torus exactly when all their coordinates
differ by integers. -/
theorem proj_eq_proj_iff {x y : EuclideanSpace ℝ (Fin d)} :
    proj x = proj y ↔ ∀ i, ∃ n : ℤ, y i - x i = n := by
  have key : ∀ i, (x i : AddCircle (1 : ℝ)) = (y i : AddCircle (1 : ℝ)) ↔
      ∃ n : ℤ, y i - x i = n := by
    intro i
    rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    simp [eq_comm]
  constructor
  · intro h i
    exact (key i).1 (congrFun h i)
  · intro h
    funext i
    exact (key i).2 (h i)

/-- The covering projection is a local homeomorphism. -/
theorem isLocalHomeomorph_proj :
    IsLocalHomeomorph (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) := by
  have h1 : IsLocalHomeomorph
      (fun x : Fin d → ℝ => (fun i => (x i : AddCircle (1 : ℝ)) : UnitAddTorus (Fin d))) := by
    intro x
    choose e he1 he2 using fun i : Fin d => AddCircle.isLocalHomeomorph_coe (1 : ℝ) (x i)
    refine ⟨OpenPartialHomeomorph.pi e, ?_, ?_⟩
    · simp only [OpenPartialHomeomorph.pi, PartialEquiv.pi_source, mem_univ_pi]
      exact he1
    · funext y i
      exact congrFun (he2 i) (y i)
  exact h1.comp (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isLocalHomeomorph

/-- The charts of the torus: the local sections of the covering projection. -/
instance : ChartedSpace (EuclideanSpace ℝ (Fin d)) (FlatTorus d) :=
  isLocalHomeomorph_proj.chartedSpaceOfRightInverse proj_lift

/-- Two points of `ℝᵈ` with the same image in the torus are exchanged by a translation which
commutes with the projection. -/
theorem exists_translation {x y : EuclideanSpace ℝ (Fin d)} (h : proj x = proj y) :
    ∀ z : EuclideanSpace ℝ (Fin d), proj (z + (y - x)) = proj z := by
  intro z
  have h0 : proj (y - x) = (0 : FlatTorus d) := by
    have := proj_add x (y - x)
    rw [add_sub_cancel, ← h] at this
    exact (add_eq_left.mp this.symm)
  rw [proj_add, h0, add_zero]

/-- Translating a point of `ℝᵈ` by a vector of the standard basis does not change its image in
the torus. -/
theorem proj_add_single_one (z : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    proj (z + EuclideanSpace.single j (1 : ℝ)) = proj z := by
  refine (proj_eq_proj_iff.2 fun i => ?_).symm
  by_cases hij : i = j
  · exact ⟨1, by subst hij; simp⟩
  · exact ⟨0, by simp [hij]⟩

/-- The points of a fibre of the covering projection are exchanged by translations. -/
theorem exists_deck (n : WithTop ℕ∞) (x y : EuclideanSpace ℝ (Fin d)) (h : proj x = proj y) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ContMDiffAt (𝓡 d) (𝓡 d) n φ x ∧ φ x = y ∧ ∀ᶠ z in 𝓝 x, proj (φ z) = proj z :=
  ⟨fun z => z + (y - x), (contDiff_id.add contDiff_const).contMDiff.contMDiffAt, by simp,
    Eventually.of_forall (exists_translation h)⟩

/-- The torus is a manifold of every class of differentiability: its changes of coordinates are
translations. -/
instance (n : WithTop ℕ∞) : IsManifold (𝓡 d) n (FlatTorus d) :=
  isLocalHomeomorph_proj.isManifold_chartedSpaceOfRightInverse proj_lift (exists_deck n)

/-- The covering projection is smooth. -/
theorem contMDiff_proj (n : WithTop ℕ∞) :
    ContMDiff (𝓡 d) (𝓡 d) n (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) :=
  isLocalHomeomorph_proj.contMDiff_of_chartedSpaceOfRightInverse proj_lift rfl (exists_deck n)

/-- The covering projection is a local diffeomorphism. -/
theorem isLocalDiffeomorph_proj (n : WithTop ℕ∞) :
    IsLocalDiffeomorph (𝓡 d) (𝓡 d) n (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) :=
  isLocalHomeomorph_proj.isLocalDiffeomorph_of_chartedSpaceOfRightInverse proj_lift rfl
    (exists_deck n)

/-- The covering projection is surjective. -/
theorem proj_surjective : Function.Surjective (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) :=
  fun q => ⟨lift q, proj_lift q⟩

/-- The covering projection is continuous. -/
theorem continuous_proj : Continuous (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) :=
  isLocalHomeomorph_proj.continuous

/-- The covering projection is an open map. -/
theorem isOpenMap_proj : IsOpenMap (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) :=
  isLocalHomeomorph_proj.isOpenMap

/-- The covering projection is a quotient map: a map out of the torus is continuous as soon as
its composite with the projection is. -/
theorem isQuotientMap_proj :
    IsQuotientMap (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) :=
  isOpenMap_proj.isQuotientMap continuous_proj proj_surjective

/-- The preferred chart of the torus at `q` is the local section of the covering projection
through the representative `lift q`. -/
theorem chartAt_eq (q : FlatTorus d) :
    chartAt (EuclideanSpace ℝ (Fin d)) q =
      (isLocalHomeomorph_proj.localInverseAt (lift q)).trans
        (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin d))) :=
  rfl

/-- The inverse of every preferred chart of the torus is the covering projection. -/
theorem extChartAt_symm_apply (q : FlatTorus d) (z : EuclideanSpace ℝ (Fin d)) :
    (extChartAt (𝓡 d) q).symm z = proj z := by
  simp only [extChartAt, chartAt_eq, mfld_simps]
  rw [isLocalHomeomorph_proj.localInverseAt_symm]

/-- The covering projection undoes every preferred chart of the torus. -/
theorem proj_extChartAt (q : FlatTorus d) {q' : FlatTorus d}
    (h : q' ∈ (extChartAt (𝓡 d) q).source) : proj (extChartAt (𝓡 d) q q') = q' := by
  rw [← extChartAt_symm_apply q]
  exact (extChartAt (𝓡 d) q).left_inv h

/-- Near a point `w₀` whose image lies in the domain of the preferred chart at `q`, that chart
composed with the covering projection is a translation. -/
theorem eventually_extChartAt_proj (q : FlatTorus d) {w₀ : EuclideanSpace ℝ (Fin d)}
    (h : proj w₀ ∈ (extChartAt (𝓡 d) q).source) :
    ∀ᶠ w in 𝓝 w₀, extChartAt (𝓡 d) q (proj w) = w + (extChartAt (𝓡 d) q (proj w₀) - w₀) := by
  have hs : proj w₀ ∈ (isLocalHomeomorph_proj.localInverseAt (lift q)).source := by
    simpa only [extChartAt, chartAt_eq, mfld_simps] using h
  have hc : ∀ z : FlatTorus d,
      extChartAt (𝓡 d) q z = isLocalHomeomorph_proj.localInverseAt (lift q) z := by
    intro z
    simp only [extChartAt, chartAt_eq, mfld_simps]
  have key := isLocalHomeomorph_proj.localInverseAt_comp_eventuallyEq (x := w₀)
    (y := isLocalHomeomorph_proj.localInverseAt (lift q) (proj w₀))
    (φ := fun w => w + (isLocalHomeomorph_proj.localInverseAt (lift q) (proj w₀) - w₀))
    (continuous_id.add continuous_const).continuousAt (by simp)
    (Eventually.of_forall (exists_translation
      (isLocalHomeomorph_proj.apply_localInverseAt_of_mem hs).symm))
    ((isLocalHomeomorph_proj.localInverseAt (lift q)).map_source hs)
  filter_upwards [key] with w hw
  rw [hc, hc, hw]

/-- The changes of coordinates between the preferred charts of the torus are translations, so
their derivatives are the identity. -/
theorem tangentCoordChange_eq_id {x y z : FlatTorus d} (hx : z ∈ (extChartAt (𝓡 d) x).source)
    (hy : z ∈ (extChartAt (𝓡 d) y).source) :
    tangentCoordChange (𝓡 d) x y z = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  rw [tangentCoordChange_def]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have hp : proj (extChartAt (𝓡 d) x z) = z := proj_extChartAt x hx
  have hev : (extChartAt (𝓡 d) y ∘ (extChartAt (𝓡 d) x).symm) =ᶠ[𝓝 (extChartAt (𝓡 d) x z)]
      fun w => w + (extChartAt (𝓡 d) y (proj (extChartAt (𝓡 d) x z)) - extChartAt (𝓡 d) x z) := by
    filter_upwards [eventually_extChartAt_proj y (w₀ := extChartAt (𝓡 d) x z)
      (by rw [hp]; exact hy)] with w hw
    rw [Function.comp_apply, extChartAt_symm_apply, hw]
  rw [hev.fderiv_eq]
  simp

/-- The derivative of the change of coordinates between two preferred charts of the torus is
the identity. -/
theorem fderiv_chart_transition {x y z : FlatTorus d}
    (hx : z ∈ (chartAt (EuclideanSpace ℝ (Fin d)) x).source)
    (hy : z ∈ (chartAt (EuclideanSpace ℝ (Fin d)) y).source) :
    fderiv ℝ (chartAt (EuclideanSpace ℝ (Fin d)) y ∘ (chartAt (EuclideanSpace ℝ (Fin d)) x).symm)
        (chartAt (EuclideanSpace ℝ (Fin d)) x z) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  have h := tangentCoordChange_eq_id (x := x) (y := y) (z := z) (by simpa using hx)
    (by simpa using hy)
  rw [tangentCoordChange_def] at h
  simpa only [mfld_simps, fderivWithin_univ] using h

/-- In the preferred charts the covering projection is a translation near every point, so its
differential is the identity of `ℝᵈ`: the tangent spaces of the torus are those of `ℝᵈ`. -/
theorem mfderiv_proj (z : EuclideanSpace ℝ (Fin d)) :
    mfderiv (𝓡 d) (𝓡 d) (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) z =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  have hz : proj z ∈ (extChartAt (𝓡 d) (proj z)).source := mem_extChartAt_source (proj z)
  have hd : MDifferentiableAt (𝓡 d) (𝓡 d) (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) z :=
    (contMDiff_proj 1 z).mdifferentiableAt one_ne_zero
  have h1 : mfderiv (𝓡 d) (𝓡 d) (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) z =
      fderivWithin ℝ (extChartAt (𝓡 d) (proj z) ∘ proj) (range (𝓡 d)) z := hd.mfderiv
  have hev : (extChartAt (𝓡 d) (proj z) ∘ proj) =ᶠ[𝓝 z]
      fun w => w + (extChartAt (𝓡 d) (proj z) (proj z) - z) := by
    filter_upwards [eventually_extChartAt_proj (proj z) (w₀ := z) hz] with w hw
    rw [Function.comp_apply, hw]
  have h2 : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) =>
      w + (extChartAt (𝓡 d) (proj z) (proj z) - z)) z =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    simp
  rw [h1, modelWithCornersSelf_coe, range_id, fderivWithin_univ, hev.fderiv_eq]
  exact h2

/-- The fibre coordinate of the tangent bundle of the torus is continuous: a tangent vector, read
as a vector of `ℝᵈ`, depends continuously on the point of the tangent bundle. -/
theorem continuous_tangentBundle_snd :
    Continuous (fun p : TangentBundle (𝓡 d) (FlatTorus d) => (p.2 : EuclideanSpace ℝ (Fin d))) := by
  refine continuous_iff_continuousAt.mpr fun p₀ => ?_
  have hsrc : p₀ ∈ (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) p₀.1).source :=
    (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) p₀.1).mem_source.mpr
      (FiberBundle.mem_baseSet_trivializationAt' p₀.1)
  have hnhds := (trivializationAt (EuclideanSpace ℝ (Fin d))
    (TangentSpace (𝓡 d)) p₀.1).open_source.mem_nhds hsrc
  have hcont : ContinuousAt (fun p : TangentBundle (𝓡 d) (FlatTorus d) =>
      (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) p₀.1 p).2) p₀ :=
    continuous_snd.continuousAt.comp
      ((trivializationAt (EuclideanSpace ℝ (Fin d))
        (TangentSpace (𝓡 d)) p₀.1).continuousOn.continuousAt hnhds)
  refine hcont.congr ?_
  filter_upwards [hnhds] with p hp
  have hb : p.1 ∈ (extChartAt (𝓡 d) p₀.1).source := by
    have := (trivializationAt (EuclideanSpace ℝ (Fin d))
      (TangentSpace (𝓡 d)) p₀.1).mem_source.mp hp
    simpa using this
  have h := tangentCoordChange_eq_id (x := p.1) (y := p₀.1) (z := p.1)
    (mem_extChartAt_source p.1) hb
  exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) => L p.2) h

section Forms

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- The pull-back to `ℝᵈ` of a differential form on the torus along the covering projection, a
periodic form on `ℝᵈ`.  The differential of the projection being the identity (`mfderiv_proj`),
its value at `z` is the value of the form at the image of `z`. -/
def pullback (η : (q : FlatTorus d) → TangentSpace (𝓡 d) q [⋀^Fin k]→L[ℝ] V) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] V :=
  fun z => η (proj z)

/-- The value of the pull-back at `z` is the value of the form at the image of `z`. -/
theorem pullback_apply (η : (q : FlatTorus d) → TangentSpace (𝓡 d) q [⋀^Fin k]→L[ℝ] V)
    (z : EuclideanSpace ℝ (Fin d)) : pullback η z = η (proj z) :=
  rfl

/-- The pull-back of the zero form is zero. -/
theorem pullback_zero :
    pullback (0 : (q : FlatTorus d) → TangentSpace (𝓡 d) q [⋀^Fin k]→L[ℝ] V) = 0 :=
  rfl

/-- The pull-back of forms is additive. -/
theorem pullback_add (η η' : (q : FlatTorus d) → TangentSpace (𝓡 d) q [⋀^Fin k]→L[ℝ] V) :
    pullback (η + η') = pullback η + pullback η' :=
  rfl

/-- The pull-back of forms commutes with subtraction. -/
theorem pullback_sub (η η' : (q : FlatTorus d) → TangentSpace (𝓡 d) q [⋀^Fin k]→L[ℝ] V) :
    pullback (η - η') = pullback η - pullback η' :=
  rfl

/-- The pull-back of forms commutes with multiplication by real numbers. -/
theorem pullback_smul (c : ℝ) (η : (q : FlatTorus d) → TangentSpace (𝓡 d) q [⋀^Fin k]→L[ℝ] V) :
    pullback (c • η) = c • pullback η :=
  rfl

/-- The pull-back of a form on the torus is periodic: it takes the same value at two points
with the same image in the torus. -/
theorem pullback_eq_of_proj_eq (η : (q : FlatTorus d) → TangentSpace (𝓡 d) q [⋀^Fin k]→L[ℝ] V)
    {x y : EuclideanSpace ℝ (Fin d)} (h : proj x = proj y) : pullback η x = pullback η y := by
  have key : ∀ q q' : FlatTorus d, q = q' →
      (η q : EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] V) = η q' := by
    rintro q _ rfl
    rfl
  exact key _ _ h

/-- The pull-back of a form on the torus is invariant under the translations which commute with
the projection. -/
theorem pullback_add_of_proj_eq (η : (q : FlatTorus d) → TangentSpace (𝓡 d) q [⋀^Fin k]→L[ℝ] V)
    {x y : EuclideanSpace ℝ (Fin d)} (h : proj x = proj y) (z : EuclideanSpace ℝ (Fin d)) :
    pullback η (z + (y - x)) = pullback η z := by
  rw [pullback, exists_translation h z]
  rfl

/-- A form on the torus is determined by its pull-back. -/
theorem pullback_injective : Function.Injective
    (pullback : ((q : FlatTorus d) → TangentSpace (𝓡 d) q [⋀^Fin k]→L[ℝ] V) → _) := by
  intro η η' h
  funext q
  obtain ⟨z, rfl⟩ := proj_surjective q
  exact congrFun h z

/-- In the preferred chart at any point, a form on the torus reads as its pull-back to `ℝᵈ`. -/
theorem formInChart_eq_pullback (x₀ : FlatTorus d)
    (η : (q : FlatTorus d) → TangentSpace (𝓡 d) q [⋀^Fin k]→L[ℝ] V)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ (extChartAt (𝓡 d) x₀).target) :
    formInChartB (𝓡 d) x₀ η z = pullback η z := by
  have key : ∀ q : FlatTorus d, q = proj z → q ∈ (extChartAt (𝓡 d) x₀).source →
      (η q).compContinuousLinearMap (tangentCoordChange (𝓡 d) x₀ q q) = η (proj z) := by
    rintro q rfl hq
    rw [tangentCoordChange_eq_id hq (mem_extChartAt_source _)]
    ext v
    rfl
  exact key _ (extChartAt_symm_apply x₀ z) ((extChartAt (𝓡 d) x₀).map_target hz)

/-- A form on the torus is smooth if and only if its pull-back to `ℝᵈ` is a smooth map. -/
theorem isSmoothForm_iff (η : (q : FlatTorus d) → TangentSpace (𝓡 d) q [⋀^Fin k]→L[ℝ] V) :
    IsSmoothForm (𝓡 d) η ↔ ContDiff ℝ ∞ (pullback η) := by
  constructor
  · intro h
    rw [contDiff_iff_contDiffAt]
    intro z
    have hmem : extChartAt (𝓡 d) (proj z) (proj z) ∈ (extChartAt (𝓡 d) (proj z)).target :=
      mem_extChartAt_target (proj z)
    have hnhds : (extChartAt (𝓡 d) (proj z)).target ∈ 𝓝 (extChartAt (𝓡 d) (proj z) (proj z)) :=
      extChartAt_target_mem_nhds (proj z)
    have h1 : ContDiffAt ℝ ∞ (pullback η) (extChartAt (𝓡 d) (proj z) (proj z)) := by
      refine ((h (proj z)).contDiffAt hnhds).congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with w hw
      exact (formInChart_eq_pullback (proj z) η hw).symm
    have hp : proj z = proj (extChartAt (𝓡 d) (proj z) (proj z)) :=
      (proj_extChartAt (proj z) (mem_extChartAt_source (proj z))).symm
    have h2 : pullback η = fun w => pullback η (w + (extChartAt (𝓡 d) (proj z) (proj z) - z)) := by
      funext w
      exact (pullback_add_of_proj_eq η hp w).symm
    have h3 : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin d) =>
        w + (extChartAt (𝓡 d) (proj z) (proj z) - z)) z :=
      (contDiff_id.add contDiff_const).contDiffAt
    have h4 : ContDiffAt ℝ ∞ (pullback η) (z + (extChartAt (𝓡 d) (proj z) (proj z) - z)) := by
      simpa using h1
    have h5 := h4.comp z h3
    rw [h2]
    exact h5
  · intro h x₀
    exact h.contDiffOn.congr fun z hz => formInChart_eq_pullback x₀ η hz

/-- The exterior derivative commutes with the pull-back to `ℝᵈ`: the pull-back of `dη` is the
exterior derivative, in the sense of Mathlib, of the pull-back of `η`. -/
theorem pullback_extDeriv (η : (q : FlatTorus d) → TangentSpace (𝓡 d) q [⋀^Fin k]→L[ℝ] V) :
    pullback (Manifold.extDeriv (𝓡 d) η) = _root_.extDeriv (pullback η) := by
  funext z
  have hnhds : (extChartAt (𝓡 d) (proj z)).target ∈ 𝓝 (extChartAt (𝓡 d) (proj z) (proj z)) :=
    extChartAt_target_mem_nhds (proj z)
  have hev : formInChartB (𝓡 d) (proj z) η =ᶠ[𝓝 (extChartAt (𝓡 d) (proj z) (proj z))]
      pullback η := by
    filter_upwards [hnhds] with w hw
    exact formInChart_eq_pullback (proj z) η hw
  have hp : proj z = proj (extChartAt (𝓡 d) (proj z) (proj z)) :=
    (proj_extChartAt (proj z) (mem_extChartAt_source (proj z))).symm
  have h2 : pullback η = fun w => pullback η (w + (extChartAt (𝓡 d) (proj z) (proj z) - z)) := by
    funext w
    exact (pullback_add_of_proj_eq η hp w).symm
  have h3 : _root_.extDeriv (pullback η) z =
      _root_.extDeriv (pullback η) (extChartAt (𝓡 d) (proj z) (proj z)) := by
    conv_lhs => rw [h2]
    rw [_root_.extDeriv, _root_.extDeriv, fderiv_comp_add_right]
    simp
  rw [h3, ← hev.extDeriv_eq]
  change extDerivWithin (formInChartB (𝓡 d) (proj z) η) (range (𝓡 d)) _ = _
  rw [modelWithCornersSelf_coe, range_id, extDerivWithin_univ]

/-- The exterior derivative of the torus commutes with the pull-back to `ℝᵈ`, where `ℝᵈ` is
viewed as a manifold over itself. -/
theorem pullback_extDeriv_self (η : (q : FlatTorus d) → TangentSpace (𝓡 d) q [⋀^Fin k]→L[ℝ] V) :
    pullback (Manifold.extDeriv (𝓡 d) η) = Manifold.extDeriv (𝓡 d) (pullback η) := by
  rw [pullback_extDeriv]
  exact (extDeriv_self (E := EuclideanSpace ℝ (Fin d)) (V := V) (k := k) _).symm

end Forms

section Metric

open Bundle

/-- The Euclidean inner product of `ℝᵈ`, as a continuous bilinear form. -/
def innerForm (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin d))).inner 0

/-- The value of the Euclidean inner product form. -/
theorem innerForm_apply (v w : EuclideanSpace ℝ (Fin d)) : innerForm d v w = inner ℝ v w :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The flat Riemannian metric of the torus: on every tangent space, which is `ℝᵈ`, it is the
Euclidean inner product.  The covering projection is a local isometry from `ℝᵈ`. -/
def metric (d : ℕ) : ContMDiffRiemannianMetric (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun q : FlatTorus d => TangentSpace (𝓡 d) q) where
  inner _ := innerForm d
  symm _ := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin d))).symm 0
  pos _ := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin d))).pos 0
  isVonNBounded _ := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin d))).isVonNBounded 0
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    refine (contMDiffAt_const (c := innerForm d)).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (EuclideanSpace ℝ (Fin d)) x).open_source.mem_nhds
      (mem_chart_source _ x)] with y hy
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, hy,
      fderiv_chart_transition hy (mem_chart_source _ y)]
    rfl

/-- The standard orientation of the torus: every tangent space, which is `ℝᵈ`, carries the
orientation of the standard basis, so that the covering projection from `ℝᵈ` with its standard
orientation preserves orientation. -/
def orientation (d : ℕ) : Orientation (𝓡 d) (FlatTorus d) where
  toFun _ := (Orientation.euclidean d).toFun 0
  locally_const x₀ := by
    filter_upwards [(extChartAt_source_mem_nhds (I := 𝓡 d) x₀)] with x hx
    refine ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)), fun v => ?_, ?_⟩
    · rw [tangentCoordChange_eq_id (mem_extChartAt_source x) hx]
      rfl
    · exact DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ)
        (M := EuclideanSpace ℝ (Fin d)) (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))))) _

/-- The flat metric is the Euclidean inner product on every tangent space. -/
theorem metric_inner (q : FlatTorus d) (v w : EuclideanSpace ℝ (Fin d)) :
    (metric d).inner q v w = inner ℝ v w :=
  rfl

/-- The standard orientation of the torus is, on every tangent space, the standard orientation
of `ℝᵈ`. -/
theorem orientation_toFun (q : FlatTorus d) (z : EuclideanSpace ℝ (Fin d)) :
    (orientation d).toFun q = (Orientation.euclidean d).toFun z :=
  rfl

end Metric

end FlatTorus

end Manifold
