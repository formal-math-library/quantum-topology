import Canon.Other.Proofs.Manifold.Casson.ReciprocalSurgery
import Canon.Other.Proofs.Manifold.ChernSimons
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Positive parametrisations from oriented tubes

An oriented tube, read in the angle along its core and the two coordinates of the disc, is a
positive parametrisation on each window of angles of length `2π`.

## Main definitions

* `Canon.tubeAngleParam`, `Canon.angleWindow`

## Main results

* `Canon.IsOrientedTube.isPositiveParametrisation`
-/

noncomputable section

open Module Set Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

/-- The window of angles of length `2π` starting at `a`. -/
def angleWindow (a : ℝ) : Set (Fin 3 → ℝ) := {t | t 0 ∈ Ioo a (a + 2 * Real.pi)}

/-- The point `(exp (i t₀), t₁ + i t₂)` of the solid torus. -/
def angleTorus (t : Fin 3 → ℝ) : Circle × ℂ := (Circle.exp (t 0), ⟨t 1, t 2⟩)

/-- A tube in the angle along the core and the coordinates of the disc. -/
def tubeAngleParam {X : Type*} (τ : Circle × ℂ → X) (t : Fin 3 → ℝ) : X := τ (angleTorus t)

theorem isOpen_angleWindow (a : ℝ) : IsOpen (angleWindow a) :=
  isOpen_Ioo.preimage (continuous_apply 0)

theorem contMDiff_angleTorus :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ angleTorus := by
  refine (contMDiff_circleExp.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contMDiff).prodMk ?_
  have : (fun t : Fin 3 → ℝ => (⟨t 1, t 2⟩ : ℂ)) =
      fun t => ((t 1 : ℝ) : ℂ) + (t 2 : ℝ) * Complex.I := funext fun t => by
    apply Complex.ext <;> simp
  show ContMDiff _ _ _ fun t : Fin 3 → ℝ => (⟨t 1, t 2⟩ : ℂ)
  rw [this]
  exact (((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 1)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 2)).mul contDiff_const))).contMDiff

theorem injOn_angleTorus (a : ℝ) : InjOn angleTorus (angleWindow a) := by
  intro s hs t ht e
  obtain ⟨e0, e1⟩ := Prod.ext_iff.1 e
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e0
  have hm0 : m = 0 := by
    have h := Real.pi_pos
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      nlinarith [hs.1, ht.2]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith [hs.2, ht.1]
  funext k
  fin_cases k
  · simpa [hm0] using hm
  · exact congrArg Complex.re e1
  · exact congrArg Complex.im e1

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {K : Set M} {τ : Circle × ℂ → M}

/-- An oriented tube is a positive parametrisation on each window of angles. -/
theorem IsOrientedTube.isPositiveParametrisation (hτ : IsOrientedTube o K τ) (a : ℝ) :
    IsPositiveParametrisation o (angleWindow a) (tubeAngleParam τ) := by
  refine ⟨isOpen_angleWindow a, fun s hs t ht e =>
    injOn_angleTorus a hs ht (hτ.isOpenEmbedding.injective e),
    (hτ.isLocalDiffeomorph.contMDiff.comp contMDiff_angleTorus).contMDiffOn, fun t _ => ?_⟩
  set L := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hL : solidTorusCoord ∘ L = angleTorus := rfl
  obtain ⟨h, hf⟩ := hτ.orientation (L t)
  refine ⟨h, ?_⟩
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (τ ∘ solidTorusCoord) := by
    have e : τ ∘ solidTorusCoord = (τ ∘ angleTorus) ∘ EuclideanSpace.equiv (Fin 3) ℝ := by
      rw [← hL]
      funext v
      simp [L]
    rw [e]
    exact (hτ.isLocalDiffeomorph.contMDiff.comp contMDiff_angleTorus).comp
      (EuclideanSpace.equiv (Fin 3) ℝ).contDiff.contMDiff
  have hm := ((hs.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    (L : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasMFDerivAt).mfderiv
  show IsPositiveFrame (o.orient (τ (solidTorusCoord (L t)))) _
  refine Eq.mpr (congrArg (IsPositiveFrame _) (funext fun k => ?_)) hf
  refine (congrArg (fun D : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
    D (coordinateVector (Fin.cast h k))) hm).trans ?_
  exact congrArg (differential (𝓡 3) (𝓡 3) (τ ∘ solidTorusCoord) (L t))
    (by simp [L, PiLp.toLp_single, EuclideanSpace.single] : L (coordinateVector (Fin.cast h k)) =
      EuclideanSpace.single (Fin.cast h k) 1)

end Canon

end
