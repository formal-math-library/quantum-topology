import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.OperationEdges
import Canon.Lemmas.SatakeTheory.GroundLinear.UnderlyingComplexes

/-!
# The complexes beneath a tensor product

Over a field of characteristic zero the functor to complexes of vector spaces carries universal maps
to coCartesian edges of the modules over the ground field.

## Main results

* `SatakeTheory.ActionTuple.IsUniversalMap.isCoCartesianEdge_toComplexes`
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace SatakeTheory.ActionTuple

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A] {X Y : ActionTuple k A}

/-- Universal maps factor through the tensor products of the underlying complexes by an
isomorphism. -/
theorem IsUniversalMap.exists_toComplexes_eq {φ : X ⟶ Y} (hφ : IsUniversalMap φ) :
    ∃ (T : SemifreeOperators (groundAlgebra k)) (t : (toComplexes k A).obj X ⟶ T)
      (g : T ⟶ (toComplexes k A).obj Y), IsIso g ∧ t ≫ g = (toComplexes k A).map φ ∧
        ∃ b : ∀ j, (T.obj j).basis ≃ Gens ((toComplexes k A).obj X).obj (fibre t.1.indexHom j),
          ∀ j i, (t.1.maps j).value (genTuple (b j i)) = (T.obj j).gen i := by
  let M : Fin X.index.card → SemifreeModule (groundAlgebra k).obj := fun a => (X.obj a).underlying
  let α : X.index ⟶ FinPtd.of.{u} Y.index.card := φ.1.indexHom
  let T : SemifreeOperators (groundAlgebra k) :=
    ⟨FinPtd.of Y.index.card, fun j => semifreeTensor (𝟙 (groundAlgebra k).obj) M (fibre α j)⟩
  let t : (toComplexes k A).obj X ⟶ T := ⟨toTensorTuple M α, rfl⟩
  let F : (toComplexes k A).obj X ⟶ (toComplexes k A).obj Y := (toComplexes k A).map φ
  have hF : F.1.indexHom = α ≫ 𝟙 _ := Category.id_comp _
  obtain ⟨G, ⟨hG, hcomp⟩, -⟩ := existsUnique_toTensorTuple_comp M α (𝟙 _) F.1 hF
  obtain ⟨H, ⟨hH, hcomp'⟩, -⟩ := hφ (tensorTuple M α) (𝟙 _)
    (X.toComplexesIso.hom ≫ toTensorTuple M α)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  have key : ∀ {X X' Y Y' T : ModuleTuple.{u} k} (c : X ≅ X') (d : Y ≅ Y') (φ : X ⟶ Y) (t : X' ⟶ T)
      (G : T ⟶ Y') (H : Y ⟶ T), t ≫ G = c.inv ≫ φ ≫ d.hom → φ ≫ H = c.hom ≫ t →
        t ≫ G ≫ d.inv ≫ H = t ∧ φ ≫ H ≫ G = φ ≫ d.hom := fun c d φ t G H h h' => by
    rw [reassoc_of% h, reassoc_of% h', h, Iso.hom_inv_id_assoc, h', Iso.inv_hom_id_assoc,
      Iso.hom_inv_id_assoc]
    exact ⟨rfl, rfl⟩
  obtain ⟨k₁, k₂⟩ := key X.toComplexesIso Y.toComplexesIso φ.1 (toTensorTuple M α) G H hcomp hcomp'
  have h₁ : G ≫ Y.toComplexesIso.inv ≫ H = 𝟙 (tensorTuple M α) := by
    refine (existsUnique_toTensorTuple_comp M α (𝟙 _) (toTensorTuple M α)
      (Category.comp_id _).symm).unique ⟨?_, k₁⟩ ⟨rfl, Category.comp_id _⟩
    change G.indexHom ≫ 𝟙 _ ≫ H.indexHom = _
    rw [hG, hH]
    rfl
  have h₂ : H ≫ G = Y.toComplexesIso.hom := by
    refine (hφ _ (𝟙 _) (φ.1 ≫ Y.toComplexesIso.hom) rfl).unique ⟨?_, k₂⟩ ⟨rfl, rfl⟩
    change H.indexHom ≫ G.indexHom = _
    rw [hG, hH]
    rfl
  refine ⟨T, t, ⟨G, groundAlgebra_hom_ext _ _⟩, ⟨⟨Y.toComplexesIso.inv ≫ H,
    groundAlgebra_hom_ext _ _⟩, Subtype.ext h₁, Subtype.ext ?_⟩, Subtype.ext hcomp,
    fun j => Equiv.refl _, fun j i => DGModule.Homog.ext (sum_degree_genTuple i)
      (semifreeTensorMap_genTuple _ _ _ i)⟩
  change (Y.toComplexesIso.inv ≫ H) ≫ G = 𝟙 _
  rw [Category.assoc, h₂]
  exact Iso.inv_hom_id _

/-- **Universal maps give tensor products of the underlying complexes**, as coCartesian edges. -/
theorem IsUniversalMap.isCoCartesianEdge_toComplexes [CharZero k] {φ : X ⟶ Y}
    (hφ : IsUniversalMap φ) : IsCoCartesianEdge (modProj (algebraVertex (groundSemifree k)))
      ((constantForms (groundSemifree k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((toComplexes k A).map φ))) := by
  obtain ⟨T, t, g, hg, h, b, hb⟩ := hφ.exists_toComplexes_eq
  rw [← h]
  exact isCoCartesianEdge_comp_isIso t g (isCoCartesianEdge_strictEdge (groundSemifree k) t b hb)

end SatakeTheory.ActionTuple
