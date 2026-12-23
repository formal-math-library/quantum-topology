/-
The three-torus as a polarised manifold.
-/
import Canon.FieldTheory.BVBFV.PolarisedManifold
import Canon.Lemmas.Manifold.TorusDeRham
import Canon.Lemmas.Manifold.OverHalfSpaceT2
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Manifold.Orientation.ModelChange
import Canon.Manifold.OrientedBoundary
import Canon.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.TorusFrameHalfSpace

/-!
# The three-torus with empty boundary

The flat torus of dimension three, charted over the half space, is a polarised manifold with empty
boundary.  Its class of `dx₀` in the first relative cohomology is not zero, as `dx₀` is the
derivative of no function.

## Main definitions

* `QuantisationTheory.BVBFV.TwoVertexThree.torus`: the polarised manifold.

## Main results

* `QuantisationTheory.BVBFV.TwoVertexThree.exists_classA_one_ne_zero`: a class of degree one.

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.TwoVertexThree

open _root_.BVBFV Manifold

/-- The flat three-torus over the half space. -/
abbrev Space : Type :=
  OverHalfSpace 3 (FlatTorus 3)

/-- The empty surface. -/
abbrev emptySurfaceChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 2)) PEmpty.{1} :=
  ChartedSpace.empty _ _

attribute [local instance] emptySurfaceChartedSpace

/-- The empty surface is smooth. -/
theorem isManifold_emptySurface : IsManifold (𝓡 2) ∞ PEmpty.{1} :=
  isManifold_of_contDiffOn _ _ _ (fun _ _ he _ => he.elim)

/-- The identity from the flat torus. -/
abbrev toSpace : FlatTorus 3 ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ Space :=
  OverHalfSpace.diffeomorph 3 (FlatTorus 3) ∞

attribute [local instance] isManifold_emptySurface

/-- The empty surface is the oriented boundary of the torus. -/
theorem isBoundary_empty :
    (Orientation.ofIsEmpty : Manifold.Orientation (𝓡 2) PEmpty.{1}).IsBoundary
      (PEmpty.elim : PEmpty.{1} → Space)
      (OverHalfSpace.orientation 3 (FlatTorus.orientation 3)) := by
  refine ⟨fun x => x.elim, ?_, ?_, fun x => x.elim, by simp, fun x => x.elim⟩
  · exact Topology.IsEmbedding.of_subsingleton _
  · rw [range_eq_empty, ModelWithCorners.Boundaryless.boundary_eq_empty]

/-- The three-torus, with nothing to polarise. -/
def torus : PolarisedManifold 2 where
  M := Space
  compactM := toSpace.toHomeomorph.compactSpace
  orientation := OverHalfSpace.orientation 3 (FlatTorus.orientation 3)
  N := PEmpty.{1}
  boundaryOrientation := Orientation.ofIsEmpty
  incl := PEmpty.elim
  smooth_incl := fun x => x.elim
  isBoundary := isBoundary_empty
  aPart := Set.univ
  isClopen_aPart := isClopen_univ

instance : IsEmpty torus.N :=
  inferInstanceAs (IsEmpty PEmpty)

/-- The identity from the flat torus, into the polarised manifold. -/
def toTorus : FlatTorus 3 → torus.M :=
  toSpace

/-- The identity back. -/
def ofTorus : torus.M → FlatTorus 3 :=
  toSpace.symm

theorem contMDiff_toTorus : ContMDiff (𝓡 3) (𝓡∂ (2 + 1)) ∞ toTorus :=
  toSpace.contMDiff

theorem contMDiff_ofTorus : ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) ∞ ofTorus :=
  toSpace.symm.contMDiff

/-- The first coordinate form on the torus. -/
def angleForm : (x : torus.M) → TangentSpace (𝓡∂ (2 + 1)) x [⋀^Fin 1]→L[ℝ] ℝ :=
  pullback (𝓡∂ (2 + 1)) (𝓡 3) ofTorus (FlatTorus.constForm (Pi.single 0 (1 : ℝ)))

/-- The first coordinate form is closed. -/
theorem extDeriv_angleForm : extDeriv (𝓡∂ (2 + 1)) angleForm = 0 := by
  rw [angleForm, Manifold.extDeriv_pullback (FlatTorus.isSmoothForm_constForm _) contMDiff_ofTorus,
    FlatTorus.extDeriv_constForm, pullback_zero]

/-- The first coordinate form is the derivative of no function. -/
theorem angleForm_ne_extDeriv
    (ζ : (x : torus.M) → TangentSpace (𝓡∂ (2 + 1)) x [⋀^Fin 0]→L[ℝ] ℝ)
    (hζ : IsSmoothForm (𝓡∂ (2 + 1)) ζ) : extDeriv (𝓡∂ (2 + 1)) ζ ≠ angleForm := by
  intro h
  have hback : pullback (𝓡 3) (𝓡∂ (2 + 1)) toTorus angleForm =
      FlatTorus.constForm (Pi.single 0 (1 : ℝ)) := by
    funext q
    ext v
    rw [pullback_apply]
    have hd : ∀ u : TangentSpace (𝓡 3) q,
        mfderiv (𝓡∂ (2 + 1)) (𝓡 3) ofTorus (toTorus q) (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) toTorus q u) =
          u := fun u => by
      have hc := mfderiv_comp (I := 𝓡 3) (I' := 𝓡∂ (2 + 1)) (I'' := 𝓡 3) q
        ((contMDiff_ofTorus _).mdifferentiableAt (by simp))
        ((contMDiff_toTorus q).mdifferentiableAt (by simp))
      rw [show ofTorus ∘ toTorus = id from funext toSpace.symm_apply_apply] at hc
      exact (DFunLike.congr_fun hc u).symm.trans (by rw [mfderiv_id]; rfl)
    show (FlatTorus.constForm (Pi.single 0 (1 : ℝ)) (ofTorus (toTorus q)) :
      EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ) (fun i => mfderiv (𝓡∂ (2 + 1)) (𝓡 3) ofTorus
        (toTorus q) (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) toTorus q (v i))) = _
    exact congrArg (FlatTorus.constForm (Pi.single 0 (1 : ℝ)) q) (funext fun i => hd (v i))
  have h' : extDeriv (𝓡 3) (pullback (𝓡 3) (𝓡∂ (2 + 1)) toTorus ζ) =
      FlatTorus.constForm (Pi.single 0 (1 : ℝ)) := by
    rw [Manifold.extDeriv_pullback hζ contMDiff_toTorus, h, hback]
  set ξ := pullback (𝓡 3) (𝓡∂ (2 + 1)) toTorus ζ with hξ
  have hξs : IsSmoothForm (𝓡 3) ξ := hζ.pullback contMDiff_toTorus
  have hf : ξ = fun q : FlatTorus 3 => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace (𝓡 3) q) (Fin 0) (ξ q ![]) := by
    funext q
    ext v
    exact congrArg (ξ q) (Subsingleton.elim v ![])
  have hfsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun q : FlatTorus 3 => ξ q ![] :=
    (isSmoothForm_constOfIsEmpty_iff _).mp (hf ▸ hξs)
  have hL : (∑ i : Fin 3, (EuclideanSpace.proj i).smulRight ((Pi.single 0 1 : Fin 3 → ℝ) i) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) = 0 := by
    refine FlatTorus.eq_zero_of_forall_eq_extDeriv hfsm fun q v => ?_
    rw [← hf]
    exact (congrArg (fun w : TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] ℝ => w ![v])
      (congrFun h' q).symm)
  have h1 := congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
    T (EuclideanSpace.single 0 (1 : ℝ))) hL
  simp [Pi.single_apply, Fin.sum_univ_three] at h1

/-- **A class of degree one is not zero.** -/
theorem exists_classA_one_ne_zero : ∃ α : torus.closedA 1, torus.classA 1 α ≠ 0 := by
  have hmem : angleForm ∈ relativeForms (𝓡∂ (2 + 1)) torus.M (𝓡 2) torus.incl torus.aPart 1 :=
    ⟨(FlatTorus.isSmoothForm_constForm _).pullback contMDiff_ofTorus, fun y => isEmptyElim y⟩
  refine ⟨⟨⟨angleForm, hmem⟩, LinearMap.mem_ker.2 extDeriv_angleForm⟩, fun h => ?_⟩
  obtain ⟨ζ, hζ⟩ := Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 h)
  exact angleForm_ne_extDeriv ζ.1 ζ.2.1 hζ

end QuantisationTheory.BVBFV.TwoVertexThree

end
