import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Legs
import Canon.Lemmas.StatementNotions.Supercohomology.IndexedCats
import Canon.Lemmas.StatementNotions.Supercohomology.RestrictedPassage

/-!
# The unit and the parity of relative tensor products over super vector spaces

The morphism `x ↦ (x, 1)` to the relative tensor product with a linear Gray category with one object
is natural in the first factor, on all sets of objects.  The parities of both factors together act
by the parity of the product.

## Main definitions

* `IndexedCat.leg`: the morphism `x ↦ (x, 1)` as a natural transformation.
* `IndexedCat.twist`: the action of an involution of the coefficients.

## Main results

* `IndexedCat.over_map_parity`: the parities of both factors act by the parity.
-/

universe w u v₁ u₁

open CategoryTheory HigherFusion TensorCat
open HigherFusion.CentralCat (reindexHom)

namespace FurtherProofs.MultifusionClassification

open RelativeProduct Cells

section

variable {k : Type u} [Field k] [IsAlgClosed k] {ι κ ω : Type} [Subsingleton ω] (b : ι → ω)
  (c : κ → ι) (X : CentralCat.{u, u} k ι (SuperVec k).1) (V : CentralCat.{u, u} k ω (SuperVec k).1)

/-- The restriction of the morphism `x ↦ (x, 1)` is that of the restrictions. -/
theorem overLeg_reindex : overLeg (b ∘ c) (X.reindex c) V ≫
    (productOverReindex c X (𝟭 _) (V.reindex b)).hom = reindexHom c (overLeg b X V) :=
  centralHom_ext (firstFactor_comp_reindexProduct c X b (restricted (𝟭 _) V)) fun i e =>
    (cell_compatIso_comp _ _ i e).trans ((congrArg (_ * ·)
      (cell_compatIso_productOverReindex c X (V.reindex b) i e)).trans ((mul_one _).trans
        (mapFun_balance c (X := X) (D := restricted (𝟭 _) (V.reindex b)) i e)))

variable {X} in
theorem overLeg_comp_overReindexed {X' : CentralCat.{u, u} k κ (SuperVec k).1}
    (f : X' ⟶ X.reindex c) :
    overLeg (b ∘ c) X' V ≫ IndexedCat.overReindexed (X' := X) (Y' := V.reindex b) c f
        (reindexHom (b ∘ c) (𝟙 V)) = f ≫ reindexHom c (overLeg b X V) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (overLeg_naturality (b ∘ c) f (𝟙 V))).trans
    ((Category.assoc _ _ _).trans (congrArg (f ≫ ·) (overLeg_reindex b c X V))))

end

namespace IndexedCat

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E]

/-- Two composites are equal if their maps of the sets of objects and their morphisms are. -/
theorem comp_eq_comp {X Y Y' Z : IndexedCat.{w, u} k E} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'}
    {g' : Y' ⟶ Z} (h : g.onIndex ∘ f.onIndex = g'.onIndex ∘ f'.onIndex)
    (h' : f.toHom ≫ reindexHom f.onIndex g.toHom ≍
      f'.toHom ≫ reindexHom f'.onIndex g'.toHom) : f ≫ g = f' ≫ g' :=
  Hom.ext h h'

/-- The action of a monoidal involution of the identity functor of the coefficients. -/
noncomputable def twist (θ : MonoidalInvolution E) : IdInvolution (IndexedCat.{w, u} k E) where
  app X := ⟨id, (CentralCat.twist θ).app X.toCentralCat⟩
  naturality f := Hom.ext rfl (heq_of_eq ((CentralCat.twist θ).naturality f.toHom))
  square X := Hom.ext rfl (heq_of_eq ((CentralCat.twist θ).square X.toCentralCat))

section

variable {k : Type u} [Field k] [IsAlgClosed k] (U : IndexedCat.{u, u} k (SuperVec k).1)
  [Subsingleton U.index] (u : U.index)

/-- The morphism `x ↦ (x, 1)` to the relative tensor product with a linear Gray category with one
object. -/
noncomputable def leg : 𝟭 _ ⟶ Prod.sectL _ U ⋙ IndexedCat.over where
  app T := ⟨fun i => (i, u), reindexHom (fun i => (i, u))
    (overLeg Prod.snd (T.toCentralCat.reindex Prod.fst) U.toCentralCat)⟩
  naturality _ T f := comp_eq_comp rfl (heq_of_eq (congrArg (reindexHom fun i => (i, u))
    (overLeg_comp_overReindexed Prod.snd (Prod.map f.onIndex id)
      (X := T.toCentralCat.reindex Prod.fst) U.toCentralCat (reindexHom Prod.fst f.toHom))).symm)

end

section

variable {k : Type u} [Field k] [IsAlgClosed k] {ι : Type}

theorem overReindexed_parity (X Y : CentralCat.{u, u} k ι (SuperVec k).1) :
    overReindexed (X' := X) (Y' := Y) id ((CentralCat.twist (parity k)).app X)
        ((CentralCat.twist (parity k)).app Y) =
      (CentralCat.twist (parity k)).app (MultifusionClassification.over X Y) := by
  have h := eq_of_heq (productOverReindex_id (t := 𝟭 (SuperVec k).1) X Y)
  exact (congrArg₂ (· ≫ ·) (overMap_parity X Y) h).trans (Category.comp_id _)

theorem overReindexed_parity_heq {c : ι → ι} (hc : c = id)
    {X Y : CentralCat.{u, u} k ι (SuperVec k).1} {f : X ⟶ X.reindex c} {g : Y ⟶ Y.reindex c}
    (hf : f ≍ (CentralCat.twist (parity k)).app X) (hg : g ≍ (CentralCat.twist (parity k)).app Y) :
    overReindexed c f g ≍
      (CentralCat.twist (parity k)).app (MultifusionClassification.over X Y) := by
  subst hc
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  exact heq_of_eq (overReindexed_parity X Y)

end

/-- The parities of both factors act on the relative tensor product by the parity. -/
theorem over_map_parity {k : Type u} [Field k] [IsAlgClosed k]
    (X Y : IndexedCat.{u, u} k (SuperVec k).1) :
    over.map (X := (X, Y)) (Y := (X, Y)) ((twist (parity k)).app X, (twist (parity k)).app Y) =
      (twist (parity k)).app (over.obj (X, Y)) :=
  Hom.ext rfl (overReindexed_parity_heq (c := Prod.map id id) Prod.map_id HEq.rfl HEq.rfl)

end IndexedCat

end FurtherProofs.MultifusionClassification
