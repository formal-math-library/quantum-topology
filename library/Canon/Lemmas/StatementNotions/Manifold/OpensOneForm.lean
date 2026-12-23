/-
One-forms with given coefficients on open subsets of Euclidean space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.SmoothField
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# One-forms on open subsets of Euclidean space

The exterior derivative of the one-form `∑ a_i dx_i` on an open subset of `ℝⁿ`, evaluated on vector
fields, is that of its coefficients.

## Main definition

* `StatementNotions.oneForm`

## Main results

* `StatementNotions.dOneForm`: the exterior derivative.
* `StatementNotions.mfderiv_eq_of_val`: the derivative of a map to an open subset.
-/

open Manifold TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions

section Opens

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {U : Opens E}

/-- The derivative of the restriction of a function to an open set. -/
theorem hasMFDerivAt_restrict {f : E → F} {x : U} (hf : DifferentiableAt ℝ f x.1) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, F) (fun y : U => f y) x (fderiv ℝ f x.1) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E) x (ContinuousLinearMap.id ℝ E) :=
    mfderiv_opens_subtype_val (I := 𝓘(ℝ, E)) U x ▸
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero).hasMFDerivAt
  exact hf.hasFDerivAt.hasMFDerivAt.comp x h1

/-- The derivative of the restriction of a real function to an open set. -/
theorem mvfderiv_restrict {f : E → ℝ} {x : U} (hf : DifferentiableAt ℝ f x.1) :
    mvfderiv 𝓘(ℝ, E) (fun y : U => f y) x = fderiv ℝ f x.1 := by
  unfold mvfderiv
  rw [(hasMFDerivAt_restrict hf).mfderiv]
  rfl

/-- The derivative of a map to an open set. -/
theorem mfderiv_eq_of_val {G H N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] {I : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N]
    {V : Opens F} {f : N → V} {x : N} (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) {L : G →L[ℝ] F}
    (h : HasMFDerivAt I 𝓘(ℝ, F) (fun y => (f y).1) x L) : mfderiv I 𝓘(ℝ, F) f x = L := by
  have h2 := mfderiv_comp x ((contMDiff_subtype_val (n := 1)).mdifferentiableAt
    (I := 𝓘(ℝ, F)) one_ne_zero) hf
  rw [mfderiv_opens_subtype_val] at h2
  exact h2.symm.trans h.mfderiv

end Opens

section Form

variable {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin n))}

/-- The one-form `dx_i`. -/
def dx (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

/-- The one-form `∑ a_i dx_i`. -/
def oneForm (a : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (p : U) : TangentSpace (𝓡 n) p →L[ℝ] ℝ :=
  ∑ i, a i p • dx i

theorem oneForm_apply (a : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (p : U)
    (v : EuclideanSpace ℝ (Fin n)) : oneForm a p v = ∑ i, a i p * dx i v := by
  change (∑ i, a i p • dx i) v = _
  simp

/-- The coordinates are smooth. -/
theorem contMDiff_dx (i : Fin n) : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ fun p : U => dx i p.1 :=
  (dx i).contDiff.comp_contMDiff contMDiff_subtype_val

/-- The derivative of a coordinate along a field. -/
theorem frameDeriv_dx (i : Fin n) {ι : Type*} (X : ι → Π p : U, TangentSpace (𝓡 n) p) (j : ι) :
    frameDeriv X j (fun p : U => dx i p.1) = fun p => dx i (X j p) := funext fun p =>
  congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => T (X j p))
    ((hasMFDerivAt_restrict (f := dx i) (dx i).differentiableAt).mfderiv.trans (dx i).fderiv)

variable {X Y : Π p : U, TangentSpace (𝓡 n) p}
  (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun p => (⟨p, X p⟩ : TangentBundle (𝓡 n) U))
  (hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun p => (⟨p, Y p⟩ : TangentBundle (𝓡 n) U))
include hX

/-- The coordinates of a smooth field are smooth. -/
theorem contMDiff_dx_field (i : Fin n) : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ fun p => dx i (X p) :=
  frameDeriv_dx i (fun _ : Unit => X) () ▸ contMDiff_frameDeriv (e := fun _ : Unit => X)
    (i := ()) hX (contMDiff_dx i)

omit hX in
/-- A vector field with smooth coordinates is smooth. -/
theorem contMDiff_field (h : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ fun p => dx i (X p)) :
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun p => (⟨p, X p⟩ : TangentBundle (𝓡 n) U) := fun p =>
  FurtherTheory.Faithful.contMDiffAt_field_of_forms (α := fun i _ => dx i)
    (fun i _ hZ => contMDiff_dx_field hZ i) (fun i => h i p)
      fun (_ : EuclideanSpace ℝ (Fin n)) hv => PiLp.ext hv

/-- A one-form with smooth coefficients is smooth. -/
theorem contMDiff_oneForm {a : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ fun p => oneForm a p (X p) := by
  have h : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ fun p : U => a i p := fun i p =>
    contMDiffAt_subtype_iff.2 ((ha i).contDiffAt (U.isOpen.mem_nhds p.2)).contMDiffAt
  exact (contMDiff_finsetSum fun i _ => (h i).mul (contMDiff_dx_field hX i)).congr fun p =>
    oneForm_apply a p (X p)

include hY

/-- The coordinates of the bracket of two fields. -/
theorem dx_mlieBracket (i : Fin n) (p : U) : dx i (VectorField.mlieBracket (𝓡 n) X Y p) =
    (id (mfderiv (𝓡 n) 𝓘(ℝ) (fun q => dx i (Y q)) p (X p)) : ℝ) -
      (id (mfderiv (𝓡 n) 𝓘(ℝ) (fun q => dx i (X q)) p (Y p)) : ℝ) := by
  have h1 := mfderiv_mlieBracket_apply (X := ![X, Y]) (fun k => by fin_cases k <;> assumption) 0 1
    (contMDiff_dx i) p
  rw [frameDeriv_dx, frameDeriv_dx] at h1
  exact (congrFun (frameDeriv_dx i (fun _ : Unit => VectorField.mlieBracket (𝓡 n) X Y) ())
    p).symm.trans h1

/-- **The exterior derivative of a one-form** with smooth coefficients. -/
theorem dOneForm {a : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (p : U) : (id (mfderiv (𝓡 n) 𝓘(ℝ) (fun q => oneForm a q (Y q)) p (X p)) : ℝ) -
        (id (mfderiv (𝓡 n) 𝓘(ℝ) (fun q => oneForm a q (X q)) p (Y p)) : ℝ) -
          oneForm a p (VectorField.mlieBracket (𝓡 n) X Y p) =
      ∑ i, (fderiv ℝ (a i) p.1 (X p) * dx i (Y p) - fderiv ℝ (a i) p.1 (Y p) * dx i (X p)) := by
  let D (Z : Π p : U, TangentSpace (𝓡 n) p) (f : U → ℝ) (q : U) : ℝ := mfderiv (𝓡 n) 𝓘(ℝ) f q (Z q)
  have hD : ∀ {V W : Π p : U, TangentSpace (𝓡 n) p},
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun p => (⟨p, V p⟩ : TangentBundle (𝓡 n) U)) →
        D W (fun q => oneForm a q (V q)) p = ∑ i, (a i p.1 * D W (fun q => dx i (V q)) p +
          dx i (V p) * fderiv ℝ (a i) p.1 (W p)) := fun {V W} hV => by
    have h1 := HasMFDerivAt.sum (t := Finset.univ) (f := fun i (q : U) => a i q * dx i (V q))
      fun i _ => (hasMFDerivAt_restrict (((ha i).contDiffAt
        (U.isOpen.mem_nhds p.2)).differentiableAt (by simp))).mul
          ((contMDiff_dx_field hV i).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := h1.congr_of_eventuallyEq (f₁ := fun q => oneForm a q (V q)) (.of_forall fun q =>
      (oneForm_apply a q (V q)).trans
        (Finset.sum_apply q Finset.univ fun i (q : U) => a i q * dx i (V q)).symm)
    let T (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      mfderiv (𝓡 n) 𝓘(ℝ) (fun q => dx i (V q)) p
    let L (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      a i p.1 • T i + dx i (V p) • fderiv ℝ (a i) p.1
    exact (congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => T (W p)) h2.mfderiv).trans
      (sum_apply (f := L) Finset.univ (W p))
  refine (congrArg₂ (· - ·) (congrArg₂ (· - ·) (hD hY) (hD hX)) (oneForm_apply a p _)).trans ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dx_mlieBracket hX hY]
  change _ - (a i p.1 * (D X (fun q => dx i (Y q)) p - D Y (fun q => dx i (X q)) p)) = _
  ring

end Form

end StatementNotions

end
