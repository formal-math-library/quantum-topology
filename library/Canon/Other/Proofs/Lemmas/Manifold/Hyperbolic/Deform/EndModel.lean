import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.BentCusp
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CuspData
import Canon.Other.Proofs.Manifold.Hyperbolic.Deformation

/-!
# The ends of deformed structures

Near a cusp with translations `1` and `τ₀` a deformed structure is developed by shearing the
horizontal plane, so that `τ₀` becomes `τ`, and bending by `u`: this is equivariant for two
isometries of complex lengths `u` and `u * τ` along one axis, or for translations when `u = 0`.
A family of deformed structures has these ends.

## Main results

* `Canon.DeformedEnd.endModel_translationMatrix`
* `Canon.DeformedEnd.IsDeformationFamily`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Canon.DeformedEnd

open UpperHalfSpace3 LatticeCusp

/-- The real-linear map that fixes `1` and takes `τ₀` to `τ`. -/
def shearBase (τ₀ τ z : ℂ) : ℂ := (z.re : ℂ) + ((z.im / τ₀.im : ℝ) : ℂ) * (τ - τ₀.re)

/-- The shear of hyperbolic space along horizontal planes. -/
def shearPoint (τ₀ τ : ℂ) (p : UpperHalfSpace3) : UpperHalfSpace3 :=
  ⟨shearBase τ₀ τ p.base, p.height, p.height_pos⟩

/-- The developing map of the deformed cusp with parameters `u` and `τ`. -/
def endModel (τ₀ τ u : ℂ) (p : UpperHalfSpace3) : UpperHalfSpace3 := bend u (shearPoint τ₀ τ p)

/-- The shear fixes `1` and takes `τ₀` to `τ`. -/
theorem shearBase_add {τ₀ : ℂ} (h₀ : τ₀.im ≠ 0) (τ z : ℂ) (a b : ℤ) :
    shearBase τ₀ τ (z + (a + b * τ₀)) = shearBase τ₀ τ z + (a + b * τ) := by
  have hq : (z + (a + b * τ₀)).im / τ₀.im = z.im / τ₀.im + b := by
    simp
    field_simp
  rw [shearBase, shearBase, hq]
  simp
  ring

/-- Translations of the lattice act on the model by the bent translations. -/
theorem endModel_translationMatrix {τ₀ : ℂ} (h₀ : τ₀.im ≠ 0) (τ u : ℂ) (a b : ℤ)
    (p : UpperHalfSpace3) :
    endModel τ₀ τ u (translationMatrix (a + b * τ₀) • p) =
      bendIso u (a + b * τ) (endModel τ₀ τ u p) :=
  bend_add u _ _ _ (by simp [shearPoint, shearBase_add h₀])
    (translationMatrix_smul_height p _)

/-- Without bending and shearing the model is the identity. -/
theorem endModel_self_zero {τ₀ : ℂ} (h₀ : τ₀.im ≠ 0) (p : UpperHalfSpace3) :
    endModel τ₀ τ₀ 0 p = p := by
  ext1
  · apply Complex.ext <;> simp [endModel, bend, shearPoint, shearBase, bendBase_zero, h₀]
  · simp [endModel, bend, shearPoint]

/-- A continuous family of deformations of the complete structure, parametrised by the complex
lengths `u` of the meridians and starting at it, which is developed high in the cusp `i` by the
model of parameters `T u i` and `u i`, moved by `k u i`. -/
structure IsDeformationFamily {ι : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
    (g : ι → SL(2, ℂ)) (τ : ι → ℂ) (H : ι → ℝ) (U : Set (ι → ℂ))
    (F : (ι → ℂ) → HyperbolicDevelopingPair Γ) (k : (ι → ℂ) → ι → SL(2, ℂ))
    (T : (ι → ℂ) → ι → ℂ) : Prop where
  isOpen : IsOpen U
  zero_mem : (0 : ι → ℂ) ∈ U
  developingMap_zero : (F 0).developingMap = id
  continuousOn : ContinuousOn (fun x : (ι → ℂ) × UpperHalfSpace3 => (F x.1).developingMap x.2)
    (U ×ˢ univ)
  continuousOn_conjugator : ∀ i a b, ContinuousOn (fun u => k u i a b) U
  continuousOn_modulus : ContinuousOn T U
  modulus_zero : T 0 = τ
  modulus_im_ne_zero : ∀ u ∈ U, ∀ i, (T u i).im ≠ 0
  developingMap_eq : ∀ u ∈ U, ∀ (i : ι) (p : UpperHalfSpace3), H i < p.height →
    (F u).developingMap (g i • p) = k u i • endModel (τ i) (T u i) (u i) p

end Canon.DeformedEnd

end
