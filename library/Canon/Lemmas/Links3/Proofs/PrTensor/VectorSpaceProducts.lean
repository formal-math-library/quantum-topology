/-
The vector spaces as a product with themselves and as endomorphisms of the unit.
-/
import Canon.Lemmas.Links3.TensorCat.VectAlgebra
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.Points
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Loops.VectAlgebra

/-!
# Products and central algebras over the vector spaces

The Deligne–Kelly product of the category of vector spaces with itself is that category, in one way
up to a monoidal isomorphism. A tensor category is a central algebra over the vector spaces on both
sides in one way up to a monoidal isomorphism.

* `Published3.Links.VectorSpaceProducts.exists_monoidal_natIso_vectProduct`: products.
* `Published3.Links.VectorSpaceProducts.exists_monoidal_natIso_vectLoop`: central algebras.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability
open Functor.LaxMonoidal

namespace Published3.Links.VectorSpaceProducts

/-- Monoidal functors on a product that agree after a monoidal functor isomorphic to the identity
are isomorphic by a monoidal isomorphism. -/
theorem exists_monoidal_natIso {A B E : Type*} [Category* A] [Category* B] [Category* E]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory E] {F F' : A × B ⥤ E} [F.Monoidal]
    [F'.Monoidal] {G : E ⥤ E} [G.Monoidal] (φ : 𝟭 E ≅ G) (hφ : NatTrans.IsMonoidal φ.hom)
    (i : F ⋙ G ≅ (𝟭 A).prod (𝟭 B) ⋙ F') (hi : NatTrans.IsMonoidal i.hom) :
    ∃ e : F ≅ F', NatTrans.IsMonoidal e.hom := by
  refine ⟨NatIso.ofComponents (fun x => φ.app (F.obj x) ≪≫ i.app x) fun {x y} f => ?_, ?_,
    fun x y => ?_⟩
  · have h := i.hom.naturality f
    have h' := φ.hom.naturality (F.map f)
    simp only [Functor.id_map, Functor.comp_map, Functor.prod_map, Prod.mk.eta] at h h'
    simp [reassoc_of% h', h]
  · have h : φ.hom.app (𝟙_ E) = ε G := (Category.id_comp _).symm.trans hφ.unit
    have h' : (ε G ≫ G.map (ε F)) ≫ i.hom.app (𝟙_ (A × B)) = ε F' ≫ F'.map (𝟙 _) := hi.unit
    have n : ε F ≫ φ.hom.app (F.obj (𝟙_ (A × B))) = φ.hom.app (𝟙_ E) ≫ G.map (ε F) :=
      φ.hom.naturality (ε F)
    change ε F ≫ φ.hom.app _ ≫ i.hom.app _ = ε F'
    rw [reassoc_of% n, h, ← Category.assoc, h', F'.map_id, Category.comp_id]
  · have h : φ.hom.app (F.obj x ⊗ F.obj y) =
        (φ.hom.app (F.obj x) ⊗ₘ φ.hom.app (F.obj y)) ≫ μ G (F.obj x) (F.obj y) :=
      (Category.id_comp _).symm.trans (hφ.tensor (F.obj x) (F.obj y))
    have h' : (μ G (F.obj x) (F.obj y) ≫ G.map (μ F x y)) ≫ i.hom.app (x ⊗ y) =
        (i.hom.app x ⊗ₘ i.hom.app y) ≫ μ F' x y ≫ F'.map (𝟙 _) := hi.tensor x y
    have n : μ F x y ≫ φ.hom.app (F.obj (x ⊗ y)) =
        φ.hom.app (F.obj x ⊗ F.obj y) ≫ G.map (μ F x y) := φ.hom.naturality (μ F x y)
    change μ F x y ≫ φ.hom.app _ ≫ i.hom.app _ =
      (φ.hom.app _ ≫ i.hom.app x ⊗ₘ φ.hom.app _ ≫ i.hom.app y) ≫ μ F' x y
    rw [reassoc_of% n, h, Category.assoc, ← Category.assoc (μ G _ _), h', F'.map_id,
      Category.comp_id, ← tensorHom_comp_tensorHom, Category.assoc]

variable {k : Type u} [Field k]

/-- Every presentation of the category of vector spaces as a product with itself has the same pure
tensors as the chosen one, up to a monoidal isomorphism. -/
theorem exists_monoidal_natIso_vectProduct (P : TensCat.Product (BrTensCat.vect k).toTensCat
    (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat) :
    ∃ e : P.functor ≅ (TensBridge.LabelData.vectProduct (k := k)).functor,
      NatTrans.IsMonoidal e.hom := by
  obtain ⟨G, mG, i, hG, hi⟩ := TensBridge.exists_productFunctor P
    (TensBridge.LabelData.vectProduct (k := k)) (𝟭 _) (isCocontinuousLinear_id k) (𝟭 _)
    (isCocontinuousLinear_id k)
  let m : (𝟭 (BrTensCat.vect k).toTensCat.carrier).Monoidal := inferInstance
  obtain ⟨φ, hφ⟩ := @TensBridge.exists_iso_isMonoidal_of_vect k _ (BrTensCat.vect k).toTensCat
    (𝟭 (BrTensCat.vect k).toTensCat.carrier) G m mG (isCocontinuousLinear_id k) hG
  exact exists_monoidal_natIso φ hφ i hi

/-- The central algebra of a tensor category over the vector spaces that is built from a chosen
functor has the central functor `(V, W) ↦ (V ⊗ W) ⊗ 𝟙`, up to a monoidal isomorphism. -/
theorem exists_monoidal_natIso_vectLoop (C : TensCat k) :
    ∃ e : (AdjointOne.vectLoop C).functor ≅ (TensorCat.vectAlgebra C).functor,
      @NatTrans.IsMonoidal _ _ _ _ _ _ _ _ e.hom (AdjointOne.vectLoop C).monoidal.toLaxMonoidal
        (TensorCat.vectAlgebra C).monoidal.toLaxMonoidal :=
  TensorCat.exists_monoidal_natIso_vectAlgebra (AdjointOne.vectLoop C)

end Published3.Links.VectorSpaceProducts
