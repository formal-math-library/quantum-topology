/-
Symplectic frames from a Lagrangian subspace, a left inverse and a symmetric map.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Polarised frames

In a space with a nondegenerate alternating form `B` let `D` parametrise a Lagrangian subspace and
let `W` be a left inverse of `D`. Every symmetric linear map `S` then gives a complementary
Lagrangian subspace `N (ℂⁿ)` such that `(a, b) ↦ D a + N b` carries `∑ dpᵢ ∧ dqᵢ` to `B`, and `N`
is given by a formula in `B`, `D`, `W` and `S`. So these data give the coordinates of all
polarisations at once, holomorphically.

## Main definitions

* `FarTopology.SkeinFloer.dotForm`, `FarTopology.SkeinFloer.stdForm`: the pairing of `ℂⁿ` and the
  form `∑ dpᵢ ∧ dqᵢ` of `ℂⁿ × ℂⁿ`.
* `FarTopology.SkeinFloer.polarisationFrame`: the map `N`.

## Main results

* `FarTopology.SkeinFloer.form_polarisedFrame`: the frame is symplectic.
* `FarTopology.SkeinFloer.injective_polarisedFrame`: it is a frame.
* `FarTopology.SkeinFloer.analyticAt_polarisationFrame`: it is holomorphic in the data.
-/

open scoped ContDiff

noncomputable section

namespace FarTopology.SkeinFloer

variable {n : ℕ}

/-- The pairing `a ↦ (b ↦ ∑ aᵢ bᵢ)` of `ℂⁿ`. -/
def dotForm (n : ℕ) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) →L[ℂ] ℂ :=
  ∑ i, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).smulRight
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i)

/-- The value of the pairing. -/
theorem dotForm_apply (a b : Fin n → ℂ) : dotForm n a b = a ⬝ᵥ b := by
  simp [dotForm, dotProduct]

/-- The form `∑ dpᵢ ∧ dqᵢ` on `ℂⁿ × ℂⁿ`, as a map to the dual. -/
def stdFormMap (n : ℕ) :
    (Fin n → ℂ) × (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) × (Fin n → ℂ) →L[ℂ] ℂ :=
  let T : (Fin n → ℂ) × (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) × (Fin n → ℂ) →L[ℂ] ℂ :=
    (((dotForm n).comp (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin n → ℂ))).flip).comp
      (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ))
  T.flip - T

/-- The value of the standard form. -/
theorem stdFormMap_apply (a b : (Fin n → ℂ) × (Fin n → ℂ)) :
    stdFormMap n a b = a.2 ⬝ᵥ b.1 - b.2 ⬝ᵥ a.1 := by
  simp [stdFormMap, dotForm_apply]

/-- The standard form is nondegenerate. -/
theorem bijective_stdFormMap (n : ℕ) : Function.Bijective (stdFormMap n) := by
  have hinj : Function.Injective (stdFormMap n) := (injective_iff_map_eq_zero _).2 fun a ha => by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have h := congrArg (fun φ : _ →L[ℂ] ℂ => φ ((0 : Fin n → ℂ), Pi.single i 1)) ha
      simpa [stdFormMap_apply, single_dotProduct] using h
    · have h := congrArg (fun φ : _ →L[ℂ] ℂ => φ (Pi.single i 1, (0 : Fin n → ℂ))) ha
      simpa [stdFormMap_apply, dotProduct_single] using h
  refine ⟨hinj, ?_⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (stdFormMap n).toLinearMap) ?_).1 hinj
  rw [← LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap
    (𝕜 := ℂ) (E := (Fin n → ℂ) × (Fin n → ℂ)) (F' := ℂ))]
  exact Subspace.dual_finrank_eq.symm

/-- The form `∑ dpᵢ ∧ dqᵢ` as an identification of `ℂⁿ × ℂⁿ` with its dual. -/
def stdForm (n : ℕ) :
    ((Fin n → ℂ) × (Fin n → ℂ)) ≃L[ℂ] ((Fin n → ℂ) × (Fin n → ℂ) →L[ℂ] ℂ) :=
  (LinearEquiv.ofBijective (stdFormMap n).toLinearMap
    (bijective_stdFormMap n)).toContinuousLinearEquiv

/-- The value of the identification. -/
@[simp]
theorem stdForm_apply (a b : (Fin n → ℂ) × (Fin n → ℂ)) :
    stdForm n a b = a.2 ⬝ᵥ b.1 - b.2 ⬝ᵥ a.1 :=
  stdFormMap_apply a b

/-- The standard form is alternating. -/
theorem stdForm_skew (a b : (Fin n → ℂ) × (Fin n → ℂ)) : stdForm n a b = -stdForm n b a := by
  simp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The vectors which pair with `z` as `a` does with `W z`. -/
def dualFrame (B : X →L[ℂ] X →L[ℂ] ℂ) (W : X →L[ℂ] Fin n → ℂ) : (Fin n → ℂ) →L[ℂ] X :=
  (ContinuousLinearMap.inverse B).comp
    (((ContinuousLinearMap.compL ℂ X (Fin n → ℂ) ℂ).flip W).comp (dotForm n))

/-- The complement of the range of `D` attached to the symmetric map `S`. -/
def polarisationFrame (B : X →L[ℂ] X →L[ℂ] ℂ) (D : (Fin n → ℂ) →L[ℂ] X)
    (W : X →L[ℂ] Fin n → ℂ) (S : (Fin n → ℂ) →L[ℂ] Fin n → ℂ) : (Fin n → ℂ) →L[ℂ] X :=
  dualFrame B W + D.comp (S - (1 / 2 : ℂ) • W.comp (dualFrame B W))

variable {B : X →L[ℂ] X →L[ℂ] ℂ} {D : (Fin n → ℂ) →L[ℂ] X} {W : X →L[ℂ] Fin n → ℂ}
  {S : (Fin n → ℂ) →L[ℂ] Fin n → ℂ}

/-- The defining property of the dual frame. -/
theorem form_dualFrame (hB : B.IsInvertible) (a : Fin n → ℂ) (z : X) :
    B (dualFrame B W a) z = a ⬝ᵥ W z := by
  obtain ⟨e, rfl⟩ := hB
  simp [dualFrame, dotForm_apply]

/-- The polarisation pairs with the range of `D` as the standard pairing. -/
theorem form_polarisationFrame_left (hB : B.IsInvertible) (hDD : ∀ a b, B (D a) (D b) = 0)
    (hWD : ∀ a, W (D a) = a) (a b : Fin n → ℂ) :
    B (polarisationFrame B D W S a) (D b) = a ⬝ᵥ b := by
  simp [polarisationFrame, form_dualFrame hB, hDD, hWD]

/-- The polarisation is isotropic. -/
theorem form_polarisationFrame_self (hB : B.IsInvertible) (hskew : ∀ u v, B u v = -B v u)
    (hDD : ∀ a b, B (D a) (D b) = 0) (hWD : ∀ a, W (D a) = a)
    (hS : ∀ a b, S a ⬝ᵥ b = a ⬝ᵥ S b) (a b : Fin n → ℂ) :
    B (polarisationFrame B D W S a) (polarisationFrame B D W S b) = 0 := by
  have hK : a ⬝ᵥ W (dualFrame B W b) = -(b ⬝ᵥ W (dualFrame B W a)) := by
    rw [← form_dualFrame hB, ← form_dualFrame hB, hskew]
  have hDN : ∀ c d, B (D c) (dualFrame B W d) = -(d ⬝ᵥ c) := fun c d => by
    rw [hskew, form_dualFrame hB, hWD]
  simp only [polarisationFrame, _root_.add_apply, ContinuousLinearMap.comp_apply,
    map_add, hDD, hDN, _root_.sub_apply, _root_.smul_apply]
  rw [form_dualFrame hB, form_dualFrame hB, hWD]
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hs := hS a b
  rw [dotProduct_comm (S a) b] at hs
  linear_combination -hs + (1 / 2 : ℂ) * hK

/-- **The frame is symplectic.** -/
theorem form_polarisedFrame (hB : B.IsInvertible) (hskew : ∀ u v, B u v = -B v u)
    (hDD : ∀ a b, B (D a) (D b) = 0) (hWD : ∀ a, W (D a) = a)
    (hS : ∀ a b, S a ⬝ᵥ b = a ⬝ᵥ S b) (u v : (Fin n → ℂ) × (Fin n → ℂ)) :
    B (D u.1 + polarisationFrame B D W S u.2) (D v.1 + polarisationFrame B D W S v.2) =
      stdForm n u v := by
  simp only [map_add, _root_.add_apply, hDD,
    form_polarisationFrame_self hB hskew hDD hWD hS, form_polarisationFrame_left hB hDD hWD]
  rw [hskew (D u.1) (polarisationFrame B D W S v.2), form_polarisationFrame_left hB hDD hWD,
    stdForm_apply]
  ring

/-- **The frame is a frame.** -/
theorem injective_polarisedFrame (hB : B.IsInvertible) (hskew : ∀ u v, B u v = -B v u)
    (hDD : ∀ a b, B (D a) (D b) = 0) (hWD : ∀ a, W (D a) = a)
    (hS : ∀ a b, S a ⬝ᵥ b = a ⬝ᵥ S b) :
    Function.Injective fun u : (Fin n → ℂ) × (Fin n → ℂ) =>
      D u.1 + polarisationFrame B D W S u.2 := fun u v h => (stdForm n).injective (by
  ext w <;>
    simp only [← form_polarisedFrame hB hskew hDD hWD hS, show D u.1 + polarisationFrame B D W S u.2
      = D v.1 + polarisationFrame B D W S v.2 from h, ContinuousLinearMap.comp_apply])

/-- Composites of holomorphic families of linear maps are holomorphic. -/
theorem analyticAt_clmComp {Y E F G : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {f : Y → F →L[ℂ] G} {g : Y → E →L[ℂ] F} {y : Y}
    (hf : AnalyticAt ℂ f y) (hg : AnalyticAt ℂ g y) :
    AnalyticAt ℂ (fun z => (f z).comp (g z)) y :=
  ((ContinuousLinearMap.compL ℂ E F G).analyticAt_bilinear _).comp₂ hf hg

/-- **The frame is holomorphic in the data.** -/
theorem analyticAt_polarisationFrame [CompleteSpace X] {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] {B : Y → X →L[ℂ] X →L[ℂ] ℂ} {D : Y → (Fin n → ℂ) →L[ℂ] X}
    {W : Y → X →L[ℂ] Fin n → ℂ} {S : Y → (Fin n → ℂ) →L[ℂ] Fin n → ℂ} {y : Y}
    (hB : AnalyticAt ℂ B y) (hD : AnalyticAt ℂ D y) (hW : AnalyticAt ℂ W y)
    (hS : AnalyticAt ℂ S y) (hinv : (B y).IsInvertible) :
    AnalyticAt ℂ (fun z => polarisationFrame (B z) (D z) (W z) (S z)) y := by
  obtain ⟨e, he⟩ := hinv
  have hBi : AnalyticAt ℂ (fun z => ContinuousLinearMap.inverse (B z)) y :=
    ((contDiffAt_map_inverse (n := ω) e).analyticAt).comp_of_eq hB he.symm
  have hflip : AnalyticAt ℂ (fun A : X →L[ℂ] Fin n → ℂ =>
      (ContinuousLinearMap.compL ℂ X (Fin n → ℂ) ℂ).flip A) (W y) :=
    ContinuousLinearMap.analyticAt _ _
  have hWd : AnalyticAt ℂ (fun z =>
      ((ContinuousLinearMap.compL ℂ X (Fin n → ℂ) ℂ).flip (W z)).comp (dotForm n)) y :=
    analyticAt_clmComp (hflip.comp hW)
      analyticAt_const
  have hN : AnalyticAt ℂ (fun z => dualFrame (B z) (W z)) y := analyticAt_clmComp hBi hWd
  exact hN.add (analyticAt_clmComp hD
    (hS.sub ((analyticAt_const (v := (1 / 2 : ℂ))).smul (analyticAt_clmComp hW hN))))

end FarTopology.SkeinFloer
