import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.OverTriangle
import Canon.Lemmas.StatementNotions.Supercohomology.ProductAssociativity

/-!
# The triangle of the product of indexed linear Gray categories

The morphism `IndexedCat.leg`, `x ↦ (x, 1)`, to the product with a linear Gray category with one
object is compatible with the associativity `IndexedCat.assoc` of the product.

## Main results

* `IndexedCat.leg_comp_assoc`: the triangle.
-/

universe u

open CategoryTheory HigherFusion TensorCat FurtherProofs.RelativeProduct
open HigherFusion.CentralCat (reindexHom)

namespace FurtherProofs.MultifusionClassification.IndexedCat

/-- A square and two composites, one after the other. -/
theorem comp_eq_of_square {C : Type*} [Category* C] {A A₁ B B₁ B₂ B₃ : C} {a : A ⟶ B} {p : B ⟶ B₁}
    {q : B₁ ⟶ B₂} {s : B₂ ⟶ B₃} {a₁ : A₁ ⟶ B₁} {a₂ : A₁ ⟶ B₂} {p' : A ⟶ A₁} {s' : A₁ ⟶ B₃}
    (h₁ : a ≫ p = p' ≫ a₁) (h₂ : a₁ ≫ q = a₂) (h₃ : a₂ ≫ s = s') : a ≫ p ≫ q ≫ s = p' ≫ s' := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]

/-- An equation of composites on pairs of objects, restricted to one second object. -/
theorem reindexHom_comp_heq {k : Type u} [Field k] {ι μ ν : Type} (u : μ)
    {A : CentralCat.{u, u} k ι (SuperVec k).1} {B C : CentralCat.{u, u} k (ι × μ) (SuperVec k).1}
    {Z : CentralCat.{u, u} k ν (SuperVec k).1} {e : ι × μ → ν} {R : B ≅ A.reindex Prod.fst}
    {l : A.reindex Prod.fst ⟶ C} {a : C ⟶ Z.reindex e} {g : B ⟶ Z.reindex e}
    (h : l ≫ a = R.inv ≫ g) {f : A ⟶ B.reindex fun i => (i, u)}
    (hf : f ≫ reindexHom (fun i => (i, u)) R.hom ≍ 𝟙 A) :
    reindexHom (fun i => (i, u)) l ≫ reindexHom (fun i => (i, u)) a ≍
      f ≫ reindexHom (fun i => (i, u)) g := by
  have h₁ : f ≫ reindexHom (fun i => (i, u)) R.hom = 𝟙 A := eq_of_heq hf
  have h₂ : reindexHom (fun i => (i, u)) R.inv = f :=
    (Category.id_comp _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (f ≫ ·) (reindexHom_hom_inv_id _ R)).trans (Category.comp_id _))))
  exact heq_of_eq ((congrArg (reindexHom fun i => (i, u)) h).trans
    (congrArg (· ≫ reindexHom (fun i => (i, u)) g) h₂))

variable {k : Type u} [Field k] [IsAlgClosed k]

section

variable {ι κ μ : Type} (T : CentralCat.{u, u} k ι (SuperVec k).1)
  (V : CentralCat.{u, u} k κ (SuperVec k).1)

theorem productOverReindex_heq_id (X Y : CentralCat.{u, u} k ι (SuperVec k).1) {e : ι → ι}
    (he : e = id) : (productOverReindex e X (𝟭 (SuperVec k).1) Y).hom ≍
      𝟙 (productOver X (𝟭 (SuperVec k).1) Y) := by
  subst he
  exact productOverReindex_id X Y

theorem productOverReindex_comp_heq_id (u : μ) (X Y : CentralCat.{u, u} k ι (SuperVec k).1) :
    (productOverReindex (fun i : ι => (i, u)) (X.reindex Prod.fst) (𝟭 (SuperVec k).1)
        (Y.reindex Prod.fst)).hom ≫ reindexHom (fun i => (i, u))
        (productOverReindex (Prod.fst : ι × μ → ι) X (𝟭 (SuperVec k).1) Y).hom ≍
      𝟙 (productOver X (𝟭 (SuperVec k).1) Y) :=
  (productOverReindex_comp (Prod.fst : ι × μ → ι) X Y fun i => (i, u)).symm.trans
    (productOverReindex_heq_id X Y rfl)

theorem productOverReindex_comp_prodAssoc (u : μ) {W : CentralCat.{u, u} k (κ × μ) (SuperVec k).1}
    (l : V.reindex Prod.fst ⟶ W) :
    (productOverReindex (fun i : ι × κ => (i, u)) (T.reindex first) (𝟭 (SuperVec k).1)
        (V.reindex second)).hom ≫ reindexHom (fun i => (i, u)) (overReindexed
          (X' := T.reindex Prod.fst) (Y' := W.reindex Prod.snd) (Equiv.prodAssoc ι κ μ)
            (𝟙 (T.reindex first)) (reindexHom lastTwo l)) ≍
      overReindexed (X := T.reindex Prod.fst) (Y := V.reindex Prod.snd)
        (X' := T.reindex Prod.fst) (Y' := W.reindex Prod.snd) (Prod.map id fun j => (j, u))
          (reindexHom Prod.fst (𝟙 T)) (reindexHom Prod.snd (reindexHom (fun j => (j, u)) l)) :=
  heq_of_eq (productOverReindex_comp_overReindexed (fun i : ι × κ => (i, u))
    (Equiv.prodAssoc ι κ μ) (X'' := T.reindex Prod.fst) (Y'' := W.reindex Prod.snd)
      (𝟙 (T.reindex first)) (reindexHom lastTwo l))

/-- The morphism `x ↦ (x, 1)` from a product and the associator, on triples of objects. -/
theorem overLeg_comp_assocTo [Subsingleton μ] (U : CentralCat.{u, u} k μ (SuperVec k).1) :
    overLeg Prod.snd ((MultifusionClassification.over (T.reindex Prod.fst)
        (V.reindex Prod.snd)).reindex (Prod.fst : (ι × κ) × μ → ι × κ)) U ≫ assocTo T V U =
      (restrictFirst μ T V).inv ≫ overReindexed (X' := T.reindex Prod.fst)
        (Y' := (MultifusionClassification.over (V.reindex Prod.fst) (U.reindex Prod.snd)).reindex
          Prod.snd) (Equiv.prodAssoc ι κ μ) (𝟙 (T.reindex first))
        (reindexHom (lastTwo : (ι × κ) × μ → κ × μ) (overLeg Prod.snd (V.reindex Prod.fst) U)) := by
  refine comp_eq_of_square (overLeg_naturality (Prod.snd : (ι × κ) × μ → μ)
    (restrictFirst μ T V).inv (𝟙 U)) (overLeg_comp_overAssoc (Prod.snd : (ι × κ) × μ → μ)
      (T.reindex first) (V.reindex second) U) ?_
  exact (overMap_comp_overReindexed _ _ _ _ _).trans (congrArg₂ (overReindexed _)
    (Category.comp_id _) (overLeg_reindex Prod.snd (lastTwo : (ι × κ) × μ → κ × μ)
      (V.reindex Prod.fst) U))

end

variable (U : IndexedCat.{u, u} k (SuperVec k).1) [Subsingleton U.index] (u : U.index)

/-- The morphism `x ↦ (x, 1)` followed by a morphism that is given on pairs of objects. -/
theorem leg_comp_eq {A Z : IndexedCat.{u, u} k (SuperVec k).1} {a : IndexedCat.over.obj (A, U) ⟶ Z}
    {b : A ⟶ Z} {B : CentralCat.{u, u} k (A.index × U.index) (SuperVec k).1}
    {R : B ≅ A.toCentralCat.reindex Prod.fst} {g : B ⟶ Z.toCentralCat.reindex a.onIndex}
    (h : overLeg Prod.snd (A.toCentralCat.reindex Prod.fst) U.toCentralCat ≫ a.toHom = R.inv ≫ g)
    {f : A.toCentralCat ⟶ B.reindex fun i => (i, u)}
    (hf : f ≫ reindexHom (fun i => (i, u)) R.hom ≍ 𝟙 A.toCentralCat)
    (hb : (fun i => a.onIndex (i, u)) = b.onIndex)
    (hb' : f ≫ reindexHom (fun i => (i, u)) g ≍ b.toHom) : (leg U u).app A ≫ a = b :=
  Hom.ext hb ((reindexHom_comp_heq u h hf).trans hb')

/-- **The triangle**: the morphism `(t, v) ↦ ((t, v), 1)` followed by the associator is the product
of the identity and of the morphism `v ↦ (v, 1)`. -/
theorem leg_comp_assoc (T V : IndexedCat.{u, u} k (SuperVec k).1) :
    (leg U u).app (IndexedCat.over.obj (T, V)) ≫ (assoc V U).app T =
      IndexedCat.over.map (X := (T, V)) (Y := (T, IndexedCat.over.obj (V, U)))
        (𝟙 T, (leg U u).app V) :=
  leg_comp_eq U u (overLeg_comp_assocTo T.toCentralCat V.toCentralCat U.toCentralCat)
    (productOverReindex_comp_heq_id u (T.toCentralCat.reindex Prod.fst)
      (V.toCentralCat.reindex Prod.snd)) rfl
    (productOverReindex_comp_prodAssoc T.toCentralCat V.toCentralCat u
      (overLeg Prod.snd (V.toCentralCat.reindex Prod.fst) U.toCentralCat))

end FurtherProofs.MultifusionClassification.IndexedCat
