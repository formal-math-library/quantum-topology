/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.BentVertices
import Canon.Lemmas.StateSum.Bridge
import Canon.Lemmas.StateSum.SphericalTraceDual

/-!
# The numbers of tetrahedral graphs and of theta graphs on the sphere

In a spherical category a coloured graph on the sphere with vectors at its vertices has a number.
For a tetrahedral graph it is one of the weights of the model of Barrett and Westbury, that of the
positive or that of the negative tetrahedron, at the vectors bent into morphisms between the
objects on the edges. For a theta graph it is the trace pairing of its bent vectors.

## Main results

* `SpineCalculus.denote_map_eq_leftTrace_cutEnd`: a closed drawing is the trace of the drawing cut
  open at a strand.
* `SpineCalculus.endScalar_tetrahedralGraph_eq_negWeight`,
  `SpineCalculus.endScalar_tetrahedralGraph_eq_posWeight`: tetrahedral graphs.
* `SpineCalculus.endScalar_thetaGraph`: theta graphs.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w v u

namespace SpineCalculus

open PivotalCategoryB TensorCat StateSum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- A closed drawing denotes the trace of the drawing cut open at a strand. -/
theorem denote_map_eq_leftTrace_cutEnd [IsSpherical C] (P : MarkedDrawing C) :
    (denote (graphCoupons C)).map (P.lower ≫ P.upper) = leftTrace P.cutEnd := by
  have h1 : leftTrace P.cutEnd = leftTrace (P.rowIso.inv ≫ ((denote (graphCoupons C)).map P.upper ≫
      (denote (graphCoupons C)).map P.lower) ≫ P.rowIso.hom) := by
    rw [MarkedDrawing.cutEnd, partialTracePlus_eq_ptrRight, partialTraceMinus_eq_ptrLeft,
      IsSpherical.leftTrace_eq_rightTrace]
    refine (rightTrace_tensor _).symm.trans ?_
    rw [← IsSpherical.leftTrace_eq_rightTrace]
    exact (leftTrace_tensor _).symm
  rw [h1, leftTrace_comp_comm, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    leftTrace_comp_comm]
  refine ((denote (graphCoupons C)).map_comp _ _).trans ?_
  have h (w : 𝟙_ C ⟶ 𝟙_ C) : w = leftTrace w := by
    rw [PivotalCategoryB.leftTrace_unit, dim_unit, Category.id_comp]
  exact h _

section Bends

attribute [local instance] leftDualPairing

/-- The composite with the mirror bracketing has the trace of a tetrahedral composite. -/
theorem leftTrace_tetraCompMirror {i j e l m n : C} (i' : C) [ExactPairing i i']
    [ExactPairing i' i] (hi : Pivotal.MatesAgree i i' i (iᘁ : C) (𝟙 i)) (g₁ : m ⟶ i ⊗ n)
    (g₂ : n ⟶ j ⊗ l) (g₃ : i ⊗ j ⟶ e) (g₄ : e ⊗ l ⟶ m) :
    leftTrace (tetraCompMirror g₁ g₂ g₃ g₄) =
      leftTrace (tetraComp g₂ (tensorLeftHomEquiv j i' i e g₃) g₄
        ((tensorLeftHomEquiv m i i' n).symm g₁)) := by
  rw [show tetraCompMirror g₁ g₂ g₃ g₄ = g₁ ≫ i ◁ g₂ ≫ (α_ i j l).inv ≫ g₃ ▷ l ≫ g₄ from rfl,
    leftTrace_comp_comm, ← leftTrace_leftPartialTrace_of_matesAgree hi,
    Pivotal.leftPartialTrace_comp_eq, Pivotal.raiseLeft_slide i']
  simp [tetraComp]

/-- A splitting vertex followed by a merging one has the same trace when the vectors exchange their
roles. -/
theorem leftTrace_split_merge_comm [IsSpherical C] {X Y Z : C} (X' Y' Z' : C) [ExactPairing X X']
    [ExactPairing Y Y'] [ExactPairing Y' Y] [ExactPairing Z Z']
    (hY : Pivotal.MatesAgree Y Y' Y (Yᘁ : C) (𝟙 Y)) (x : 𝟙_ C ⟶ Z ⊗ (Y' ⊗ X'))
    (y : 𝟙_ C ⟶ X ⊗ (Y ⊗ Z')) :
    leftTrace (Pivotal.splitLast Z y ≫ mergeVertex X' Y' x) =
      leftTrace (Pivotal.splitLast X x ≫ mergeVertex Z' Y y) := by
  rw [leftTrace_comp_comm, ← leftTrace_rightPartialTrace_of_matesAgree hY,
    Pivotal.rightPartialTrace_comp_eq, raiseRight_mergeVertex]
  rfl

end Bends

section Tetrahedron

attribute [local instance] TetrahedralLabelling.edgePairing

open TetrahedralLabelling

variable (L : TetrahedralLabelling C) (x : ∀ τ, L.multiplicitySpace τ)

/-- The two composites of the bent vertices of a labelled tetrahedron have the same trace. -/
theorem leftTrace_mirrorVertices (hx : L.IsSymmetrized x) :
    leftTrace (mirrorVertices L x) = leftTrace (tetraVertices L x) := by
  have h₁ : x (frame 2) = Pivotal.rotateFirst (A := L.edgeObj 2 1 (vertex_ne rfl))
      (B := L.edgeObj 2 0 (vertex_ne rfl)) (D := L.edgeObj 2 3 (vertex_ne rfl))
      (L.edgeObj 1 2 (vertex_ne rfl)) (x (frame 2 * turn * turn)) := by
    have e : frame 2 * turn * turn * turn = frame 2 := by decide +kernel
    rw [L.vector_congr e.symm x, hx (frame 2 * turn * turn), L.cyclicMap_eq]
    exact Category.comp_id _
  have h₃ : x (frame 1 * turn) = Pivotal.rotateFirst (A := L.edgeObj 1 2 (vertex_ne rfl))
      (B := L.edgeObj 1 3 (vertex_ne rfl)) (D := L.edgeObj 1 0 (vertex_ne rfl))
      (L.edgeObj 2 1 (vertex_ne rfl)) (x (frame 1)) := by
    rw [hx (frame 1), L.cyclicMap_eq]
    rfl
  rw [mirrorVertices, leftTrace_tetraCompMirror (L.edgeObj 1 2 (vertex_ne rfl))
      (L.edgePairing_compatible 2 1 (vertex_ne rfl)), h₃]
  erw [lowerLeft_splitLast, ← h₁, raiseLeft_mergeVertex]
  rfl

variable [Preadditive C] [MonoidalPreadditive C] (k : Type w) [Field k] [Linear k C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C]

/-- **The number of a tetrahedral graph** with symmetrised vectors is a weight of the negative
tetrahedron, at the vectors bent into morphisms. -/
theorem endScalar_tetrahedralGraph_eq_negWeight (hx : L.IsSymmetrized x) :
    endScalar k ((denote (graphCoupons C)).map
        ((L.tetrahedralGraph x).lower ≫ (L.tetrahedralGraph x).upper)) =
      negWeight (sphericalTrace k) (L.edgeObj 0 3 (vertex_ne rfl)) (L.edgeObj 3 2 (vertex_ne rfl))
        (L.edgeObj 1 3 (vertex_ne rfl)) (L.edgeObj 1 2 (vertex_ne rfl))
        (L.edgeObj 0 1 (vertex_ne rfl)) (L.edgeObj 2 0 (vertex_ne rfl))
        (Pivotal.splitLast (D := L.edgeObj 1 0 (vertex_ne rfl)) _ (x (frame 1)))
        (Pivotal.splitLast (D := L.edgeObj 0 2 (vertex_ne rfl)) _ (x (frame 0)))
        (mergeVertex (L.edgeObj 2 1 (vertex_ne rfl)) (L.edgeObj 2 3 (vertex_ne rfl)) (x (frame 2)))
        (mergeVertex (L.edgeObj 3 1 (vertex_ne rfl)) (L.edgeObj 3 0 (vertex_ne rfl))
          (x (frame 3 * turn * turn))) := by
  rw [denote_map_eq_leftTrace_cutEnd, cutEnd_eq_tetraVertices L x hx]
  exact (sphericalTrace_apply k _).symm

/-- **The number of a tetrahedral graph** with symmetrised vectors is a weight of the positive
tetrahedron, at the vectors bent into morphisms. -/
theorem endScalar_tetrahedralGraph_eq_posWeight (hx : L.IsSymmetrized x) :
    endScalar k ((denote (graphCoupons C)).map
        ((L.tetrahedralGraph x).lower ≫ (L.tetrahedralGraph x).upper)) =
      posWeight (sphericalTrace k) (L.edgeObj 0 3 (vertex_ne rfl)) (L.edgeObj 2 0 (vertex_ne rfl))
        (L.edgeObj 0 1 (vertex_ne rfl)) (L.edgeObj 2 1 (vertex_ne rfl))
        (L.edgeObj 1 3 (vertex_ne rfl)) (L.edgeObj 3 2 (vertex_ne rfl))
        (Pivotal.splitLast (D := L.edgeObj 2 3 (vertex_ne rfl)) _ (x (frame 2 * turn * turn)))
        (Pivotal.splitLast (D := L.edgeObj 0 2 (vertex_ne rfl)) _ (x (frame 0)))
        (mergeVertex (L.edgeObj 1 2 (vertex_ne rfl)) (L.edgeObj 1 0 (vertex_ne rfl))
          (x (frame 1 * turn)))
        (mergeVertex (L.edgeObj 3 1 (vertex_ne rfl)) (L.edgeObj 3 0 (vertex_ne rfl))
          (x (frame 3 * turn * turn))) := by
  rw [denote_map_eq_leftTrace_cutEnd, cutEnd_eq_tetraVertices L x hx]
  exact (congrArg (endScalar k) (leftTrace_mirrorVertices L x hx).symm).trans
    (sphericalTrace_apply k _).symm

end Tetrahedron

section Theta

variable [Preadditive C] [MonoidalPreadditive C] (k : Type w) [Field k] [Linear k C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C]

attribute [local instance 2000] RightRigidCategory.rightDual

/-- **The number of a theta graph** is the trace pairing of its vectors bent into morphisms; `f₁`,
`f₂`, `f₃` are the ends at the second vertex. -/
theorem endScalar_thetaGraph {e₁ e₂ e₃ f₁ f₂ f₃ : C × Bool} (h₁ : f₁ = flipEnd e₁)
    (h₂ : f₂ = flipEnd e₂) (h₃ : f₃ = flipEnd e₃) (h₂' : e₂ = flipEnd f₂) (h₃' : e₃ = flipEnd f₃)
    (x : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃])) (y : 𝟙_ C ⟶ rowObj (endRow id [f₃, f₂, f₁]))
    (h : rowObj (endRow id [f₃, f₂, f₁]) =
      rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁])) :
    endScalar k ((denote (graphCoupons C)).map ((thetaGraph e₁ e₂ e₃ x (y ≫ eqToHom h)).lower ≫
        (thetaGraph e₁ e₂ e₃ x (y ≫ eqToHom h)).upper)) =
      (letI := endPairing h₁
       letI := endPairing h₂'
       letI := endPairing h₃'
       tracePairing (sphericalTrace k) (signedEnd id e₁) (signedEnd id f₃ ⊗ signedEnd id f₂)
        (Pivotal.splitLast (D := signedEnd id f₁) (signedEnd id e₁) y)
        (mergeVertex (signedEnd id e₃) (signedEnd id e₂) x)) := by
  subst h₁ h₂ h₃
  rw [denote_map_eq_leftTrace_cutEnd, cutEnd_thetaGraph, eqToHom_refl, Category.comp_id]
  exact (sphericalTrace_apply k _).symm

end Theta

end SpineCalculus
