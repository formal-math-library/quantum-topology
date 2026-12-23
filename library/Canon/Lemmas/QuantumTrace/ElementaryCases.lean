/-
The Elementary Cases of the quantum trace, for a map given by its splitting over the faces.
-/
import Canon.Lemmas.QuantumTrace.CornerArcClass
import Canon.Lemmas.QuantumTrace.FaceSplit
import Canon.Lemmas.QuantumTrace.ModelTriangle
import Canon.Lemmas.Skein.JointTransverse
import Canon.Lemmas.QuantumTrace.TrianglePresentation
import Canon.Lemmas.Skein.VerticalArcEmbedding
import Canon.QuantumTrace.Trace

/-!
# The Elementary Cases for a map defined through the faces

The quantum trace of a triangulated surface is built from the triangle: the class of a stated
tangle is cut along the edges into a tensor, over the faces, of classes of stated tangles of
the triangle, and to each factor one applies the trace of the triangle, which sends Lê's
generators (the corner arcs) to the monomials of Bonahon and Wong.  This file checks that a map
`T` obtained in this way takes the values of the Elementary Cases
(`Skein.IsQuantumTrace.IsElementaryValue`) when the surface itself is a triangle.

For one face nothing is cut: the sum over the lifts of a tangle has one term, the pull-back of
the tangle under the characteristic map of the face, and a vertical arc is pulled back to a
vertical arc between the corresponding sides, with the same heights.  So the value of `T` on a
corner arc is the value of the triangle trace on a corner arc of the model triangle, and its
value on a returning arc is the scalar of the returning arc of the model triangle.

## Main statements

* `Skein.IsQuantumTrace.coe_apply_mk_eq_of_isElementaryValue`: the Elementary Cases for a map
  whose splitting is `φ` applied to the cut, for any linear `φ` with the corner values.
* `Skein.IsQuantumTrace.coe_apply_mk_eq_of_isElementaryValue_of_cornerHom`: the same when `φ`
  is the triangle trace `Skein.TriangleAlgebra.cornerHom` read through an isomorphism of Lê's
  presented algebra onto the stated skein algebra of the triangle.
* `Skein.IsQuantumTrace.coe_apply_mk_eq_of_isElementaryValue_of_isTriangularDecomposition`: the
  same when `ρ` is a triangular decomposition.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite

universe u

noncomputable section

namespace Skein

namespace IsQuantumTrace

variable {R : Type*} [CommRing R] (w : Rˣ)
  {D S : Type u} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o' : Manifold.Orientation (𝓡∂ 2) D}
  {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type*} [Fintype F] [Subsingleton F]
  {lam : Surface.IdealTriangulation S F E} {τ : Surface.IdealTriangulation D Unit (Fin 3)}

/-- **The Elementary Cases for a map defined through the faces.**  Let `lam` be a smooth ideal
triangulation with one face `f`, whose three sides lie on three different edges, read on a smooth
triangle `τ` through the characteristic map `χ f`.  Let `ρ` be a linear map which sends the class
of every stated tangle to the sum over its lifts, and `φ` a linear map from the stated skein
module of the triangle to its Chekhov–Fock algebra with `φ 1 = 1` which sends every vertical arc
from the side `k + 1` to the side `k` to its corner value; suppose that the returning arcs of
the triangle are the scalars `returnValue`.  If the splitting of `T [K]` over the faces is the
tensor power of `φ` applied to `ρ [K]` for every stated tangle `K`, then `T` takes the value
prescribed by the Elementary Cases on every tangle to which they apply. -/
theorem coe_apply_mk_eq_of_isElementaryValue (h : lam.IsSmooth (𝓡∂ 2) o)
    (hτ : τ.IsSmooth (𝓡∂ 2) o') (f : F) (hf : Function.Injective (lam.side f)) {χ : F → D → S}
    (hχ : lam.IsFaceMapFamily τ χ)
    (ρ : StatedSkein o R w⁻¹ →ₗ[R] ⨂[R] _ : F, StatedSkein o' R w⁻¹)
    (hρ : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S, ρ (StatedSkein.mk o R w⁻¹ K) =
      ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ K,
        PiTensorProduct.tprod R fun g => StatedSkein.mk o' R w⁻¹ (T₀ g))
    (φ : StatedSkein o' R w⁻¹ →ₗ[R] ChekhovFock R w τ.side) (hφ1 : φ 1 = 1)
    (hcorner : ∀ (k : Fin 3) (ε ε' : ℤˣ) (K₀ : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
      K₀.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
      p₂.1 ∈ τ.edgeSet (τ.side () k) →
      φ (StatedSkein.mk o' R w⁻¹ K₀) = cornerValue w τ.side () k ε ε')
    (hreturn : ∀ (k : Fin 3) (ε₁ ε₂ : ℤˣ) (K₀ : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
      K₀.IsVerticalArc p₁ p₂ ε₁ ε₂ → p₂.2 < p₁.2 →
      (∃ t₁ t₂ : ℝ, τ.IsSidePoint () k t₁ p₁.1 ∧ τ.IsSidePoint () k t₂ p₂.1 ∧ t₁ < t₂) →
      StatedSkein.mk o' R w⁻¹ K₀ = algebraMap R (StatedSkein o' R w⁻¹) (returnValue w ε₁ ε₂))
    (T : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ChekhovFock.balanced (R := R) w lam.side)
    (hT : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
      ChekhovFock.faceSplit w lam.side (Surface.IdealTriangulation.side_unit_injective τ)
          (T (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) =
        PiTensorProduct.map (fun _ : F => φ) (ρ (StatedSkein.mk o R w⁻¹ K)))
    {K : StatedSurfaceTangle (𝓡∂ 2) S} {x : ChekhovFock R w lam.side}
    (hKx : IsElementaryValue w lam f K x) :
    (T (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) = x := by
  obtain ⟨j, h1, h2, hχe, hj⟩ :=
    exists_isMarkedEmbedding_inverse_of_isFaceMapFamily hχ hτ h f hf
  have hs := Surface.IdealTriangulation.side_unit_injective τ
  have hsb : Function.Bijective (τ.side ()) := ⟨hs, Finite.injective_iff_surjective.1 hs⟩
  -- with one face the cut of a tangle is its pull-back
  have hcut : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S, ρ (StatedSkein.mk o R w⁻¹ K) =
      PiTensorProduct.tprod R fun _ : F => StatedSkein.mk o' R w⁻¹ (K.mapEmbedding hj) :=
    fun K => by
      rw [hρ, IsTriangularDecomposition.lifts_eq_singleton f h1 h2 hj
        (fun x hx => hχe.boundary x hx) K, finsum_mem_singleton]
  -- the inverse of the characteristic map matches the sides
  have hjface : ∀ y : Surface.idealTriangle, j (lam.faceMap f y) = τ.faceMap () y := fun y => by
    rw [← hχ f y, h1]
  have hsurj : ∀ s : S, ∃ y : Surface.idealTriangle, lam.faceMap f y = s :=
    (lam.isHomeomorph_faceMap_of_injective f hf).surjective
  have hedge : ∀ (k : Fin 3) (s : S), s ∈ lam.edgeSet (lam.side f k) →
      j s ∈ τ.edgeSet (τ.side () k) := by
    intro k s hs'
    obtain ⟨y, rfl⟩ := hsurj s
    rw [lam.faceMap_mem_edgeSet_side_iff f hf] at hs'
    rw [hjface]
    exact τ.faceMap_mem_edgeSet hs'
  have hsidept : ∀ (k : Fin 3) (t : ℝ) (s : S), lam.IsSidePoint f k t s →
      τ.IsSidePoint () k t (j s) := by
    rintro k t s ⟨y, hy, hyt, rfl⟩
    exact ⟨y, hy, hyt, (hjface y).symm⟩
  apply ChekhovFock.faceSplit_injective w lam.side hs lam.side_surjective
  rw [hT, hcut, PiTensorProduct.map_tprod]
  obtain ⟨p₁, p₂, ε₁, ε₂, k, hK, ⟨hp₁, hp₂, rfl⟩ | ⟨hlt, ⟨t₁, t₂, ht₁, ht₂, ht⟩, rfl⟩⟩ := hKx
  · have hK₀ := StatedTangle.IsVerticalArc.mapEmbedding hj hK
    rw [ChekhovFock.faceSplit_cornerValue w lam.side hsb f hf]
    congr 1
    funext g
    exact hcorner k ε₁ ε₂ _ _ _ hK₀ (hedge _ _ hp₁) (hedge _ _ hp₂)
  · have hK₀ := StatedTangle.IsVerticalArc.mapEmbedding hj hK
    rw [AlgHom.commutes, ← ChekhovFock.tprod_algebraMap_of_subsingleton w τ.side f]
    congr 1
    funext g
    rw [hreturn k ε₁ ε₂ _ _ _ hK₀ hlt ⟨t₁, t₂, hsidept _ _ _ ht₁, hsidept _ _ _ ht₂, ht⟩,
      Algebra.algebraMap_eq_smul_one, map_smul, hφ1, ← Algebra.algebraMap_eq_smul_one]

/-- **The Elementary Cases for the map built from the triangle trace.**  Let `lam` be a smooth
ideal triangulation with one face `f`, whose three sides lie on three different edges, read on a
smooth triangle `τ` through the characteristic map `χ f`; let `ρ` be a linear map which sends the
class of every stated tangle to the sum over its lifts, and `ψ` an isomorphism from Lê's
presented algebra of the triangle onto its stated skein algebra that sends the generator
`(k, ε, ε')` to the class of every vertical arc from the side `k + 1` to the side `k` with the
states `ε`, `ε'`; suppose that the returning arcs of the triangle are the scalars `returnValue`.
If the splitting of `T [K]` over the faces is the tensor power of the triangle trace
`Skein.TriangleAlgebra.cornerHom`, read through `ψ`, applied to `ρ [K]`, then `T` takes the value
prescribed by the Elementary Cases on every tangle to which they apply. -/
theorem coe_apply_mk_eq_of_isElementaryValue_of_cornerHom (h : lam.IsSmooth (𝓡∂ 2) o)
    (hτ : τ.IsSmooth (𝓡∂ 2) o') (f : F) (hf : Function.Injective (lam.side f)) {χ : F → D → S}
    (hχ : lam.IsFaceMapFamily τ χ)
    (ρ : StatedSkein o R w⁻¹ →ₗ[R] ⨂[R] _ : F, StatedSkein o' R w⁻¹)
    (hρ : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S, ρ (StatedSkein.mk o R w⁻¹ K) =
      ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ K,
        PiTensorProduct.tprod R fun g => StatedSkein.mk o' R w⁻¹ (T₀ g))
    (ψ : TriangleAlgebra R w⁻¹ ≃ₐ[R] StatedSkein o' R w⁻¹)
    (hψ : ∀ (k : Fin 3) (ε ε' : ℤˣ) (K₀ : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
      K₀.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
      p₂.1 ∈ τ.edgeSet (τ.side () k) →
      ψ (TriangleAlgebra.gen R w⁻¹ (k, ε, ε')) = StatedSkein.mk o' R w⁻¹ K₀)
    (hreturn : ∀ (k : Fin 3) (ε₁ ε₂ : ℤˣ) (K₀ : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
      K₀.IsVerticalArc p₁ p₂ ε₁ ε₂ → p₂.2 < p₁.2 →
      (∃ t₁ t₂ : ℝ, τ.IsSidePoint () k t₁ p₁.1 ∧ τ.IsSidePoint () k t₂ p₂.1 ∧ t₁ < t₂) →
      StatedSkein.mk o' R w⁻¹ K₀ = algebraMap R (StatedSkein o' R w⁻¹) (returnValue w ε₁ ε₂))
    (T : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ChekhovFock.balanced (R := R) w lam.side)
    (hT : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
      ChekhovFock.faceSplit w lam.side (Surface.IdealTriangulation.side_unit_injective τ)
          (T (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) =
        PiTensorProduct.map (fun _ : F => (Subalgebra.val _).toLinearMap ∘ₗ
          ((TriangleAlgebra.cornerHom w τ.side ()
            (Surface.IdealTriangulation.side_unit_injective τ)).comp
              (AlgEquiv.op ψ.symm).toAlgHom).toLinearMap ∘ₗ (opLinearEquiv R).toLinearMap)
          (ρ (StatedSkein.mk o R w⁻¹ K)))
    {K : StatedSurfaceTangle (𝓡∂ 2) S} {x : ChekhovFock R w lam.side}
    (hKx : IsElementaryValue w lam f K x) :
    (T (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) = x := by
  refine coe_apply_mk_eq_of_isElementaryValue w h hτ f hf hχ ρ hρ _ ?_
    (fun k ε ε' K₀ p₁ p₂ hK₀ hp₁ hp₂ => ?_) hreturn T hT hKx
  · change ((TriangleAlgebra.cornerHom w τ.side ()
      (Surface.IdealTriangulation.side_unit_injective τ) (op (ψ.symm 1)) :
        ChekhovFock.balanced (R := R) w τ.side) : ChekhovFock R w τ.side) = 1
    rw [map_one, op_one, map_one]
    rfl
  · change ((TriangleAlgebra.cornerHom w τ.side ()
      (Surface.IdealTriangulation.side_unit_injective τ)
        (op (ψ.symm (StatedSkein.mk o' R w⁻¹ K₀))) :
          ChekhovFock.balanced (R := R) w τ.side) : ChekhovFock R w τ.side) = _
    rw [← hψ k ε ε' K₀ p₁ p₂ hK₀ hp₁ hp₂, ψ.symm_apply_apply,
      TriangleAlgebra.cornerHom_op_gen]

/-- **The Elementary Cases for the map built from a triangular decomposition and the triangle
trace.**  Let `lam` be a smooth ideal triangulation with one face `f`, whose three sides lie on
three different edges, let `ρ` be a triangular decomposition of its stated skein algebra over a
smooth triangle `τ` (`Skein.IsTriangularDecomposition`), and `ψ` an isomorphism from Lê's
presented algebra of the triangle onto its stated skein algebra that sends the generator
`(k, ε, ε')` to the class of every vertical arc from the side `k + 1` to the side `k` with the
states `ε`, `ε'`; suppose that the returning arcs of the triangle are the scalars `returnValue`.
If the splitting of `T [K]` over the faces is the tensor power of the triangle trace, read
through `ψ`, applied to `ρ [K]`, then `T` takes the value prescribed by the Elementary Cases on
every tangle to which they apply.  With one face no tangle has to be transverse to anything. -/
theorem coe_apply_mk_eq_of_isElementaryValue_of_isTriangularDecomposition (f : F)
    (hf : Function.Injective (lam.side f))
    (ρ : StatedSkein o R w⁻¹ →ₐ[R] ⨂[R] _ : F, StatedSkein o' R w⁻¹)
    (hρ : IsTriangularDecomposition lam τ ρ)
    (ψ : TriangleAlgebra R w⁻¹ ≃ₐ[R] StatedSkein o' R w⁻¹)
    (hψ : ∀ (k : Fin 3) (ε ε' : ℤˣ) (K₀ : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
      K₀.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
      p₂.1 ∈ τ.edgeSet (τ.side () k) →
      ψ (TriangleAlgebra.gen R w⁻¹ (k, ε, ε')) = StatedSkein.mk o' R w⁻¹ K₀)
    (hreturn : ∀ (k : Fin 3) (ε₁ ε₂ : ℤˣ) (K₀ : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
      K₀.IsVerticalArc p₁ p₂ ε₁ ε₂ → p₂.2 < p₁.2 →
      (∃ t₁ t₂ : ℝ, τ.IsSidePoint () k t₁ p₁.1 ∧ τ.IsSidePoint () k t₂ p₂.1 ∧ t₁ < t₂) →
      StatedSkein.mk o' R w⁻¹ K₀ = algebraMap R (StatedSkein o' R w⁻¹) (returnValue w ε₁ ε₂))
    (T : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ChekhovFock.balanced (R := R) w lam.side)
    (hT : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
      ChekhovFock.faceSplit w lam.side (Surface.IdealTriangulation.side_unit_injective τ)
          (T (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) =
        PiTensorProduct.map (fun _ : F => (Subalgebra.val _).toLinearMap ∘ₗ
          ((TriangleAlgebra.cornerHom w τ.side ()
            (Surface.IdealTriangulation.side_unit_injective τ)).comp
              (AlgEquiv.op ψ.symm).toAlgHom).toLinearMap ∘ₗ (opLinearEquiv R).toLinearMap)
          (ρ (StatedSkein.mk o R w⁻¹ K)))
    {K : StatedSurfaceTangle (𝓡∂ 2) S} {x : ChekhovFock R w lam.side}
    (hKx : IsElementaryValue w lam f K x) :
    (T (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) = x := by
  obtain ⟨h, hτ, χ, hχ, -, hsum⟩ := hρ
  obtain ⟨j, -, -, hχe, -⟩ := exists_isMarkedEmbedding_inverse_of_isFaceMapFamily hχ hτ h f hf
  exact coe_apply_mk_eq_of_isElementaryValue_of_cornerHom w h hτ f hf hχ ρ.toLinearMap
    (fun K => hsum K <|
      have : IsEmpty {e : F × D // e.2 ∈ (𝓡∂ 2).boundary D ∧ χ e.1 e.2 ∉ (𝓡∂ 2).boundary S} :=
        ⟨fun e => e.2.2 (by rw [Subsingleton.elim e.1.1 f]; exact hχe.boundary e.1.2 e.2.1)⟩
      StatedTangle.isJointlyVerticallyTransverse_of_isEmpty)
    ψ hψ hreturn T hT hKx

end IsQuantumTrace

end Skein
