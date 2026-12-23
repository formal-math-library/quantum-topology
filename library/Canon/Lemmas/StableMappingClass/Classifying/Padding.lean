/-
Linear maps between the products of Euclidean spaces with a line that pad by zeros.
-/
import Canon.Bordism.Higher.Stable
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Padding by zeros

Families of embeddings lie in some `ℝ^n × ℝ`; they are compared in `ℝ^∞ × ℝ`.  This file has the
linear maps between different `ℝ^n × ℝ` that keep or pad coordinates, and a criterion for a
differential to be injective.

## Main definitions

* `StableMappingClass.Classifying.padTo`: the map between different `ℝ^n × ℝ`.
* `StableMappingClass.Classifying.toInfinity`: padding into `ℝ^∞ × ℝ`.

## Main results

* `StableMappingClass.Classifying.injective_mfderiv_of_eventuallyEq_comp`: the criterion.
-/

open Function Filter Topology HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Classifying

variable {n m k : ℕ}

/-- The linear map `ℝ^n × ℝ → ℝ^m × ℝ` keeping the coordinates they share, zero on the others. -/
def padTo (n m : ℕ) : (Fin n → ℝ) × ℝ →L[ℝ] (Fin m → ℝ) × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (fun i : Fin m => extendZero n x.1 (i : ℕ), x.2)
      map_add' := fun x y => Prod.ext (funext fun i => by
        by_cases h : (i : ℕ) < n <;> simp [extendZero, h]) rfl
      map_smul' := fun c x => Prod.ext (funext fun i => by
        by_cases h : (i : ℕ) < n <;> simp [extendZero, h]) rfl }

/-- The image of a point in `ℝ^∞ × ℝ`. -/
def toInfinity (x : (Fin n → ℝ) × ℝ) : (ℕ → ℝ) × ℝ :=
  (extendZero n x.1, x.2)

/-- The value of the padding. -/
theorem padTo_apply (x : (Fin n → ℝ) × ℝ) :
    padTo n m x = (fun i : Fin m => extendZero n x.1 (i : ℕ), x.2) :=
  rfl

/-- Padding keeps the image in `ℝ^∞ × ℝ`. -/
theorem toInfinity_padTo (h : n ≤ m) (x : (Fin n → ℝ) × ℝ) :
    toInfinity (padTo n m x) = toInfinity x := by
  refine Prod.ext (funext fun i => ?_) rfl
  simp only [toInfinity, padTo_apply, extendZero]
  split_ifs <;> first | rfl | omega

/-- The embedding in `ℝ^∞ × ℝ` is injective. -/
theorem toInfinity_injective : Injective (toInfinity (n := n)) := fun _ _ h => by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  exact Prod.ext (extendZero_injective n h₁) h₂

/-- The embedding in `ℝ^∞ × ℝ` is continuous. -/
theorem continuous_toInfinity : Continuous (toInfinity (n := n)) := by
  refine (continuous_pi fun i => ?_).prodMk continuous_snd
  by_cases h : i < n
  · simp only [extendZero, h, dite_true]
    exact (continuous_apply _).comp continuous_fst
  · simp only [extendZero, h, dite_false]
    exact continuous_const

/-- Padding is injective. -/
theorem padTo_injective (h : n ≤ m) : Injective (padTo n m) := fun x y e =>
  toInfinity_injective (by rw [← toInfinity_padTo h x, e, toInfinity_padTo h])

/-- Cutting down after padding gives back the point. -/
theorem padTo_padTo_self (h : n ≤ m) (x : (Fin n → ℝ) × ℝ) : padTo m n (padTo n m x) = x := by
  refine toInfinity_injective (Prod.ext (funext fun i => ?_) rfl)
  simp only [toInfinity, padTo_apply, extendZero]
  split_ifs <;> first | rfl | omega

/-- Padding or cutting down a point gives the point with the same image in `ℝ^∞ × ℝ`. -/
theorem padTo_eq_of_toInfinity_eq {x : (Fin n → ℝ) × ℝ} {y : (Fin m → ℝ) × ℝ}
    (h : toInfinity x = toInfinity y) : padTo n m x = y :=
  Prod.ext (funext fun i => (congrFun (congrArg Prod.fst h) i).trans (dif_pos i.isLt))
    (congrArg Prod.snd h :)

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ B H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A differential is injective when a map differentiable at the value recovers near the point a
map with injective differential. -/
theorem injective_mfderiv_of_eventuallyEq_comp {Φ : M → V} {β : M → W} {Ψ : V → W} {p : M}
    (hΦ : MDifferentiableAt I 𝓘(ℝ, V) Φ p) (hΨ : DifferentiableAt ℝ Ψ (Φ p))
    (hcomp : ∀ᶠ q in 𝓝 p, Ψ (Φ q) = β q) (hβ : Injective (mfderiv I 𝓘(ℝ, W) β p)) :
    Injective (mfderiv I 𝓘(ℝ, V) Φ p) := by
  have e : mfderiv I 𝓘(ℝ, W) β p =
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) Ψ (Φ p)).comp (mfderiv I 𝓘(ℝ, V) Φ p) := by
    rw [← mfderiv_comp p hΨ.mdifferentiableAt hΦ]
    exact (Filter.EventuallyEq.mfderiv_eq hcomp).symm
  intro u v h
  refine hβ ?_
  rw [e]
  exact congrArg (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) Ψ (Φ p)) h

end StableMappingClass.Classifying
