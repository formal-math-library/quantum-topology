/-
The multiplicity modules of basic data and those of the ends of a labelled tetrahedron.
-/
import Canon.Models.FurtherTheory.ModifiedSixJ.BasicData

/-!
# The multiplicity modules of basic data

Basic data label the edges of a tetrahedron by indices. The module of a vertex is
`Hom(𝟙, V i ⊗ V j ⊗ V k)`, where an edge with the label `i` that leaves the vertex counts as `i*`.
Here the edges are labelled by the objects `V i` and an edge that leaves counts as the dual of
`V i`. The isomorphisms `w` of the basic data identify the two modules, and the cyclic isomorphisms
correspond.
-/

open CategoryTheory MonoidalCategory StringDiagram PivotalCategoryB TetrahedralLabelling

universe w₁ w v u

namespace FurtherTheory.PublishedSixJ

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] {I : Type w₁} {V : I → C}

attribute [local instance] leftDualPairing edgePairing

/-- The object of the index at an end is the object at the end: the identity of `V i` for an edge
that points to the vertex, and `w i* : V i* ≅ (V i)ᘁ` for one that leaves it. -/
private def indexIso (D : FurtherTheory.BasicData k V) :
    ∀ e : I × Bool, V (endIndex D.star e) ≅ signedEnd id (V e.1, e.2)
  | (_, true) => Iso.refl _
  | (i, false) => D.iso (D.star i) i (D.star_star i)

/-- **The multiplicity modules of basic data.** Let the edges of a tetrahedron be labelled by the
indices of basic data. At each vertex, for each of the three linear orders of its ends, the module
`Hom(𝟙, V a ⊗ V b ⊗ V c)` of the indices `a, b, c` of the ends, `i` for an edge `i` that points to
the vertex and `i*` for one that leaves it, is isomorphic to the multiplicity module of the
labelling by the objects `V i`, in such a way that the isomorphism that carries the first factor
round to the last place becomes the cyclic isomorphism. -/
theorem exists_linearEquiv_multiplicitySpace (D : FurtherTheory.BasicData k V)
    (T : TetrahedralLabelling I) :
    ∃ Φ : ∀ τ : alternatingGroup (Fin 4),
        (𝟙_ C ⟶ V (endIndex D.star (T.edgeEnd (τ.1 0) (τ.1 1) (τ.1.injective.ne (by decide)))) ⊗
          (V (endIndex D.star (T.edgeEnd (τ.1 0) (τ.1 3) (τ.1.injective.ne (by decide)))) ⊗
            V (endIndex D.star (T.edgeEnd (τ.1 0) (τ.1 2) (τ.1.injective.ne (by decide)))))) ≃ₗ[k]
          (coloured V T).multiplicitySpace τ,
      ∀ τ x, (coloured V T).cyclicMap τ (Φ τ x) = Φ (τ * turn) (Pivotal.rotateFirst
        ((V (endIndex D.star (T.edgeEnd (τ.1 0) (τ.1 1) (τ.1.injective.ne (by decide)))))ᘁ : C)
          x :) := by
  let a (τ : alternatingGroup (Fin 4)) (i : Fin 4) (h : 0 ≠ i) : I :=
    endIndex D.star (T.edgeEnd (τ.1 0) (τ.1 i) (τ.1.injective.ne h))
  let e (τ : alternatingGroup (Fin 4)) (i : Fin 4) (h : 0 ≠ i) :
      V (a τ i h) ≅ (coloured V T).edgeObj (τ.1 0) (τ.1 i) (τ.1.injective.ne h) :=
    indexIso D (T.edgeEnd (τ.1 0) (τ.1 i) (τ.1.injective.ne h))
  let Φ (τ : alternatingGroup (Fin 4)) :
      (𝟙_ C ⟶ V (a τ 1 (by decide)) ⊗ (V (a τ 3 (by decide)) ⊗ V (a τ 2 (by decide)))) ≃ₗ[k]
        (coloured V T).multiplicitySpace τ :=
    Linear.homCongr k (Iso.refl (𝟙_ C))
      (e τ 1 (by decide) ⊗ᵢ (e τ 3 (by decide) ⊗ᵢ e τ 2 (by decide)))
  have hΦ (τ : alternatingGroup (Fin 4)) (x) : Φ τ x = x ≫ ((e τ 1 (by decide)).hom ⊗ₘ
      ((e τ 3 (by decide)).hom ⊗ₘ (e τ 2 (by decide)).hom)) :=
    congrArg (· ≫ _) (Category.id_comp x)
  refine ⟨Φ, fun τ x => ?_⟩
  have ne (i j : Fin 4) (h : i ≠ j) : τ.1 i ≠ τ.1 j := τ.1.injective.ne h
  refine (((coloured V T).cyclicMap_eq τ _).trans (congrArg _ (hΦ τ x))).trans ?_
  refine Eq.trans ?_ (hΦ (τ * turn) _).symm
  exact rotateFirst_naturality
    (A₂ := (coloured V T).edgeObj (τ.1 0) (τ.1 1) (ne 0 1 (by decide)))
    (B₂ := (coloured V T).edgeObj (τ.1 0) (τ.1 3) (ne 0 3 (by decide)))
    (D₂ := (coloured V T).edgeObj (τ.1 0) (τ.1 2) (ne 0 2 (by decide)))
    ((V (a τ 1 (by decide)))ᘁ : C) ((coloured V T).edgeObj (τ.1 1) (τ.1 0) (ne 1 0 (by decide)))
    (matesAgree _) ((coloured V T).edgePairing_compatible _ _ _) (e τ 1 (by decide)).hom
    (e τ 3 (by decide)).hom (e τ 2 (by decide)).hom x

end FurtherTheory.PublishedSixJ
