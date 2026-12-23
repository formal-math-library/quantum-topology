import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.RingTheory.Derivation.Basic

/-!
# The left-invariant frame of the Heisenberg group

The Heisenberg group is `ℝ³` with a frame of vector fields `X = ∂/∂x`, `Y = ∂/∂y + x ∂/∂z` and
`Z = ∂/∂z` invariant under translations of the group on one side.  The derivatives along them are
derivations of the algebra of smooth functions, with `[X, Y] = Z` and `Z` central.

## Main definitions

* `Manifold.Nilmanifold.alongField`: the derivation of the algebra of smooth functions on a normed
  space given by a smooth vector field.
* `Manifold.Nilmanifold.derivX`, `Manifold.Nilmanifold.derivY`, `Manifold.Nilmanifold.derivZ`: the
  derivatives along the frame.

## Main results

* `Manifold.Nilmanifold.alongField_alongField_sub`: the commutator of two such derivations is the
  derivative along the bracket of the fields.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold.Nilmanifold

section Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivation of the algebra of smooth functions on a normed space given by the derivative
along a smooth vector field `ξ`. -/
def alongField (ξ : E → E) (hξ : ContDiff ℝ ∞ ξ) :
    Derivation ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ :=
  Derivation.mk'
    { toFun := fun f => ⟨fun p => fderiv ℝ f p (ξ p),
        ((f.contMDiff.contDiff.fderiv_right (m := ∞) (by norm_cast)).clm_apply hξ).contMDiff⟩
      map_add' := fun f g => by
        ext p
        have hf := f.contMDiff.contDiff.differentiable (by simp) p
        have hg := g.contMDiff.contDiff.differentiable (by simp) p
        change fderiv ℝ (f + g : E → ℝ) p (ξ p) = _
        rw [fderiv_add hf hg]
        rfl
      map_smul' := fun c f => by
        ext p
        have hf := f.contMDiff.contDiff.differentiable (by simp) p
        change fderiv ℝ (c • f : E → ℝ) p (ξ p) = _
        rw [fderiv_const_smul hf]
        rfl }
    fun f g => by
      ext p
      have hf := f.contMDiff.contDiff.differentiable (by simp) p
      have hg := g.contMDiff.contDiff.differentiable (by simp) p
      change fderiv ℝ (f * g : E → ℝ) p (ξ p) = _
      rw [fderiv_mul hf hg]
      rfl

/-- The value at a point of the derivative of a smooth function along a field. -/
theorem alongField_apply {ξ : E → E} (hξ : ContDiff ℝ ∞ ξ) (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (p : E) :
    alongField ξ hξ f p = fderiv ℝ f p (ξ p) :=
  rfl

/-- The commutator of the derivatives along two fields is the derivative along their bracket. -/
theorem alongField_alongField_sub {ξ η : E → E} (hξ : ContDiff ℝ ∞ ξ) (hη : ContDiff ℝ ∞ η)
    (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (p : E) :
    alongField ξ hξ (alongField η hη f) p - alongField η hη (alongField ξ hξ f) p =
      fderiv ℝ f p (fderiv ℝ η p (ξ p) - fderiv ℝ ξ p (η p)) := by
  have hf : ContDiff ℝ ∞ f := f.contMDiff.contDiff
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := ∞) (by norm_cast)).differentiable (by simp) p
  have hsymm : IsSymmSndFDerivAt ℝ f p := (hf.of_le (WithTop.coe_le_coe.2 le_top :
    ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞)).contDiffAt.isSymmSndFDerivAt (by simp)
  have key : ∀ {α β : E → E} (hβ : ContDiff ℝ ∞ β) (hα : ContDiff ℝ ∞ α),
      alongField α hα (alongField β hβ f) p =
        fderiv ℝ (fderiv ℝ f) p (α p) (β p) + fderiv ℝ f p (fderiv ℝ β p (α p)) := by
    intro α β hβ hα
    have h : HasFDerivAt (fun q => fderiv ℝ f q (β q)) _ p :=
      hf'.hasFDerivAt.clm_apply (hβ.differentiable (by simp) p).hasFDerivAt
    change fderiv ℝ (fun q => fderiv ℝ f q (β q)) p (α p) = _
    rw [h.fderiv]
    simp [add_comm]
  rw [key, key, hsymm.eq, map_sub]
  ring

/-- Let `ψ` be a map that carries a field to itself.  Then the derivative along the field commutes
with the composition with `ψ`. -/
theorem alongField_apply_of_comp_eq {ξ : E → E} (hξ : ContDiff ℝ ∞ ξ) {ψ : E → E} {p : E}
    (hψ : DifferentiableAt ℝ ψ p) (hψξ : fderiv ℝ ψ p (ξ p) = ξ (ψ p))
    {f g : C^∞⟮𝓘(ℝ, E), E; ℝ⟯} (h : ∀ q, f (ψ q) = g q) :
    alongField ξ hξ f (ψ p) = alongField ξ hξ g p := by
  have hf := f.contMDiff.contDiff.differentiable (by simp) (ψ p)
  have h1 : fderiv ℝ (f ∘ ψ) p = fderiv ℝ g p := by
    congr 1
    exact funext h
  rw [alongField_apply, alongField_apply, ← h1, fderiv_comp p hf hψ, ← hψξ]
  rfl

end Field

/-- Euclidean space of dimension three. -/
private abbrev V : Type := EuclideanSpace ℝ (Fin 3)

/-- The left translation by `(a, b, c)` in the Heisenberg group, which is `ℝ³` with the product
`(a, b, c) (x, y, z) = (a + x, b + y, c + z + a y)`. -/
def translate (a b c : ℝ) (p : V) : V := !₂[p 0 + a, p 1 + b, p 2 + c + a * p 1]

/-- The differential of a left translation. -/
def translateDeriv (a : ℝ) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V +
    a • (EuclideanSpace.proj 1 : V →L[ℝ] ℝ).smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

/-- A left translation is an affine map. -/
theorem translate_eq (a b c : ℝ) (p : V) :
    translate a b c p = translateDeriv a p + !₂[a, b, c] := by
  ext i
  fin_cases i <;> simp [translate, translateDeriv, add_assoc, add_comm, add_left_comm]

/-- The differential of a left translation. -/
theorem hasFDerivAt_translate (a b c : ℝ) (p : V) :
    HasFDerivAt (translate a b c) (translateDeriv a) p := by
  rw [funext (translate_eq a b c)]
  exact (translateDeriv a).hasFDerivAt.add_const _

/-- The field `X = ∂/∂x` on `ℝ³`. -/
def fieldX : V → V := fun _ => EuclideanSpace.single 0 1

/-- The field `Y = ∂/∂y + x ∂/∂z` on `ℝ³`. -/
def fieldY : V → V := fun p => EuclideanSpace.single 1 1 + p 0 • EuclideanSpace.single 2 1

/-- The field `Z = ∂/∂z` on `ℝ³`. -/
def fieldZ : V → V := fun _ => EuclideanSpace.single 2 1

/-- The field `X` is smooth. -/
theorem contDiff_fieldX : ContDiff ℝ ∞ fieldX := contDiff_const

/-- The field `Y` is smooth. -/
theorem contDiff_fieldY : ContDiff ℝ ∞ fieldY :=
  contDiff_const.add ((EuclideanSpace.proj 0 : V →L[ℝ] ℝ).contDiff.smul contDiff_const)

/-- The field `Z` is smooth. -/
theorem contDiff_fieldZ : ContDiff ℝ ∞ fieldZ := contDiff_const

/-- The differential of the field `Y`. -/
theorem fderiv_fieldY (p v : V) : fderiv ℝ fieldY p v = v 0 • EuclideanSpace.single 2 1 := by
  have h : HasFDerivAt fieldY ((EuclideanSpace.proj 0 : V →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) p :=
    (((EuclideanSpace.proj 0 : V →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).hasFDerivAt (x := p)).const_add
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  rw [h.fderiv]
  rfl

/-- The derivative of smooth functions on `ℝ³` along `X`. -/
def derivX : Derivation ℝ C^∞⟮𝓘(ℝ, V), V; ℝ⟯ C^∞⟮𝓘(ℝ, V), V; ℝ⟯ :=
  alongField fieldX contDiff_fieldX

/-- The derivative of smooth functions on `ℝ³` along `Y`. -/
def derivY : Derivation ℝ C^∞⟮𝓘(ℝ, V), V; ℝ⟯ C^∞⟮𝓘(ℝ, V), V; ℝ⟯ :=
  alongField fieldY contDiff_fieldY

/-- The derivative of smooth functions on `ℝ³` along `Z`. -/
def derivZ : Derivation ℝ C^∞⟮𝓘(ℝ, V), V; ℝ⟯ C^∞⟮𝓘(ℝ, V), V; ℝ⟯ :=
  alongField fieldZ contDiff_fieldZ

/-- The bracket of `X` and `Y` is `Z`. -/
theorem derivX_derivY (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) :
    derivX (derivY f) = derivY (derivX f) + derivZ f := by
  ext p
  have h := alongField_alongField_sub contDiff_fieldX contDiff_fieldY f p
  have hX : fderiv ℝ fieldX p = 0 := fderiv_const_apply _
  rw [fderiv_fieldY, hX] at h
  have h1 : fderiv ℝ f p (fieldX p 0 • EuclideanSpace.single 2 1 - (0 : V →L[ℝ] V) (fieldY p)) =
      derivZ f p := by
    simp [derivZ, alongField_apply, fieldX, fieldZ]
  exact sub_eq_iff_eq_add'.1 (h.trans h1)

/-- The fields `X` and `Z` commute. -/
theorem derivX_derivZ (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) : derivX (derivZ f) = derivZ (derivX f) := by
  ext p
  have h := alongField_alongField_sub contDiff_fieldX contDiff_fieldZ f p
  have hX : fderiv ℝ fieldX p = 0 := fderiv_const_apply _
  have hZ : fderiv ℝ fieldZ p = 0 := fderiv_const_apply _
  rw [hX, hZ] at h
  exact sub_eq_zero.1 (h.trans (by simp))

/-- The fields `Y` and `Z` commute. -/
theorem derivY_derivZ (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) : derivY (derivZ f) = derivZ (derivY f) := by
  ext p
  have h := alongField_alongField_sub contDiff_fieldY contDiff_fieldZ f p
  have hZ : fderiv ℝ fieldZ p = 0 := fderiv_const_apply _
  rw [fderiv_fieldY, hZ] at h
  exact sub_eq_zero.1 (h.trans (by simp [fieldZ]))

end Manifold.Nilmanifold
