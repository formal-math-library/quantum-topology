import Canon.Lemmas.Homology.MapBifunctorMap
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.TermProducts
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.TotalPairs

/-!
# Products of sections of total complexes

Let `G` be an additive functor to modules on a scheme and `T` a functor of two variables with
natural maps from the tensor product of `G a` and `G b` to `G (T a b)`.  They are a natural bilinear
map of complexes into the total complexes of `T`.  It is universal where the maps are isomorphisms,
if `G` keeps direct sums.

## Main definitions and results

* `SatakeTheory.TensorMap`: the natural maps.
* `SatakeTheory.TensorMap.products`, `SatakeTheory.TensorMap.isUniversal_products`: the products of the
  terms of two complexes.
* `SatakeTheory.TensorMap.exists_products`: total complexes as a functor of pairs.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry HomologicalComplex
open AlgebraicGeometry.Scheme (GradedSection ComplexMultilinearMap)
open AlgebraicGeometry.Scheme.Modules (tensorObj tensorMap)
open ComplexShape (up)

noncomputable section

namespace SatakeTheory

variable {X : Scheme.{u}} {C : Type*} [Category* C]

/-- Natural maps from the tensor products of the underlying modules to the modules that underlie the
values of a functor of two variables. -/
structure TensorMap (G : C ⥤ X.Modules) (T : C ⥤ C ⥤ C) where
  /-- The map for two objects. -/
  hom (M N : C) : tensorObj (G.obj M) (G.obj N) ⟶ G.obj ((T.obj M).obj N)
  /-- It is natural in the first object. -/
  naturality_left {M M' : C} (f : M ⟶ M') (N : C) :
    tensorMap (G.map f) (𝟙 (G.obj N)) ≫ hom M' N = hom M N ≫ G.map ((T.map f).app N)
  /-- It is natural in the second object. -/
  naturality_right (M : C) {N N' : C} (g : N ⟶ N') :
    tensorMap (𝟙 (G.obj M)) (G.map g) ≫ hom M N' = hom M N ≫ G.map ((T.obj M).map g)

namespace TensorMap

variable [Preadditive C] {G : C ⥤ X.Modules} [G.Additive] {T : C ⥤ C ⥤ C} [T.Additive]
  [∀ M, (T.obj M).Additive] [∀ K : HomologicalComplex₂ C (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  (t : TensorMap G T)

/-- The products of the terms of two complexes in their total complex. -/
def products (K : Fin 2 → CochainComplex C ℤ) :
    TermProducts (fun a => (G.mapHomologicalComplex (up ℤ)).obj (K a))
      ((G.mapHomologicalComplex (up ℤ)).obj (mapBifunctor (K 0) (K 1) T (up ℤ))) where
  hom p q n h := t.hom ((K 0).X p) ((K 1).X q) ≫
    G.map (ιMapBifunctor (K 0) (K 1) T (up ℤ) p q n h)
  hom_d p q := by
    have e := ιMapBifunctor_comp_d T (up ℤ) (K 0) (K 1) (i₁ := p) (i₁' := p + 1) (i₂ := q)
      (i₂' := q + 1) rfl rfl (p + q) (p + q + 1) rfl (by simp; omega) (by simp; omega)
    have e₁ := reassoc_of% (t.naturality_left ((K 0).d p (p + 1)) ((K 1).X q))
    have e₂ := reassoc_of% (t.naturality_right ((K 0).X p) ((K 1).d q (q + 1)))
    refine (Category.assoc _ _ _).trans ((congrArg (t.hom _ _ ≫ ·) ((G.map_comp _ _).symm.trans
      (congrArg G.map e))).trans ?_)
    rw [G.map_add, Preadditive.comp_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine (congrArg (fun i => t.hom _ _ ≫ G.map i) (one_smul ℤˣ _)).trans ?_
      rw [G.map_comp]
      exact (e₁ _).symm
    · rw [Units.smul_def, G.map_zsmul, Preadditive.comp_zsmul, G.map_comp]
      exact congrArg (_ • ·) (e₂ _).symm

variable {K L : Fin 2 → CochainComplex C ℤ}

/-- The products of terms are natural. -/
theorem hom_products_naturality (φ : ∀ a, K a ⟶ L a) (p q n : ℤ) (h : p + q = n) :
    (t.products K).hom p q n h ≫ G.map ((mapBifunctorMap (φ 0) (φ 1) T (up ℤ)).f n) =
      tensorMap (G.map ((φ 0).f p)) (𝟙 (G.obj ((K 1).X q))) ≫
        tensorMap (𝟙 (G.obj ((L 0).X p))) (G.map ((φ 1).f q)) ≫ (t.products L).hom p q n h := by
  have e₁ := reassoc_of% (t.naturality_left ((φ 0).f p) ((K 1).X q))
  have e₂ := reassoc_of% (t.naturality_right ((L 0).X p) ((φ 1).f q))
  refine (Category.assoc _ _ _).trans ((congrArg (t.hom _ _ ≫ ·) ((G.map_comp _ _).symm.trans
    (congrArg G.map (ι_mapBifunctorMap (φ 0) (φ 1) T (up ℤ) p q n h)))).trans ?_)
  rw [G.map_comp, G.map_comp]
  exact (e₁ _).symm.trans (congrArg (tensorMap _ _ ≫ ·) (e₂ _).symm)

variable [∀ J : Type, PreservesColimitsOfShape (Discrete J) G]

/-- The bilinear map into a total complex is universal if the maps are isomorphisms on the terms. -/
theorem isUniversal_products (h : ∀ p q, IsIso (t.hom ((K 0).X p) ((K 1).X q))) :
    (t.products K).multilinear.IsUniversal := by
  refine (t.products K).isUniversal_multilinear fun n M f => ?_
  let s := {pq : ℤ × ℤ // ComplexShape.π (up ℤ) (up ℤ) (up ℤ) pq = n}
  let B := ((T.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj (K 0)).obj (K 1)
  have hc : IsColimit (Cofan.mk (G.obj ((mapBifunctor (K 0) (K 1) T (up ℤ)).X n))
      fun i : s => G.map (ιMapBifunctor (K 0) (K 1) T (up ℤ) i.1.1 i.1.2 n i.2)) :=
    isColimitCofanMkObjOfIsColimit G _ _ (B.toGradedObject.isColimitCofanMapObj _ n)
  refine ⟨Cofan.IsColimit.desc hc fun i => inv (t.hom ((K 0).X i.1.1) ((K 1).X i.1.2)) ≫ f _ _ i.2,
    fun p q hpq => ?_, fun H hH => Cofan.IsColimit.hom_ext hc _ _ fun i => ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (t.hom _ _ ≫ ·)
      (Cofan.IsColimit.fac hc _ ⟨(p, q), hpq⟩)).trans (IsIso.hom_inv_id_assoc _ _))
  · refine Eq.trans ?_ (Cofan.IsColimit.fac hc _ i).symm
    exact (IsIso.eq_inv_comp _).2 ((Category.assoc _ _ _).symm.trans (hH _ _ i.2))

/-- On a class of complexes that is kept by total complexes, these are a functor with natural
universal bilinear maps, which have every property `Q` that follows from their description by
products of sections. -/
theorem exists_products {P : ObjectProperty (CochainComplex C ℤ)}
    (hP : ∀ K : Fin 2 → P.FullSubcategory, P (mapBifunctor (K 0).obj (K 1).obj T (up ℤ)))
    (hi : ∀ (K : Fin 2 → P.FullSubcategory) p q, IsIso (t.hom ((K 0).obj.X p) ((K 1).obj.X q)))
    {H : CochainComplex C ℤ ⥤ CochainComplex X.Modules ℤ} (hH : G.mapHomologicalComplex (up ℤ) = H)
    {Q : ∀ (K : Fin 2 → CochainComplex C ℤ) (L : CochainComplex C ℤ),
      ComplexMultilinearMap (𝟙 X) (fun a => H.obj (K a)) (H.obj L) → Prop}
    (hQ : ∀ K L (μ : TermProducts (fun a => H.obj (K a)) (H.obj L)), (∀ p q n h,
      ∃ j : (T.obj ((K 0).X p)).obj ((K 1).X q) ⟶ L.X n,
        HEq (μ.hom p q n h) (t.hom ((K 0).X p) ((K 1).X q) ≫ G.map j)) → Q K L μ.multilinear) :
    ∃ R : (Fin 2 → P.FullSubcategory) ⥤ P.FullSubcategory,
      Nonempty (R ⋙ P.ι ≅ (Pi.eval _ 0 ⋙ P.ι).prod' (Pi.eval _ 1 ⋙ P.ι) ⋙ totalPairs T) ∧
      ∃ v : ∀ K, ComplexMultilinearMap (𝟙 X) (fun a => H.obj (K a).obj) (H.obj (R.obj K).obj),
        (∀ K, Q (fun a => (K a).obj) (R.obj K).obj (v K)) ∧ (∀ K, (v K).IsUniversal) ∧
        ∀ {K L : Fin 2 → P.FullSubcategory} (φ : K ⟶ L) (U : X.Opens)
          (x : ∀ a, GradedSection (H.obj (K a).obj) U) (n : ℤ),
          ((H.map (R.map φ).hom).f n).app U ((v K).app U x n) =
            (v L).app U (fun a => (x a).mapHom (H.map (φ a).hom)) n := by
  subst hH
  exact ⟨{ obj := fun K => ⟨mapBifunctor (K 0).obj (K 1).obj T (up ℤ), hP K⟩
           map := fun φ => ObjectProperty.homMk (mapBifunctorMap (φ 0).hom (φ 1).hom T (up ℤ))
           map_id := fun K => ObjectProperty.hom_ext _
             (mapBifunctorMap_id T (up ℤ) (K 0).obj (K 1).obj)
           map_comp := fun φ ψ => ObjectProperty.hom_ext _
             (mapBifunctorMap_comp T (up ℤ) (φ 0).hom (ψ 0).hom (φ 1).hom (ψ 1).hom) },
    ⟨Iso.refl _⟩, fun K => (t.products fun a => (K a).obj).multilinear,
    fun K => hQ _ _ (t.products fun a => (K a).obj)
      fun p q n h => ⟨ιMapBifunctor (K 0).obj (K 1).obj T (up ℤ) p q n h, HEq.rfl⟩,
    fun K => t.isUniversal_products (K := fun a => (K a).obj) (hi K),
    fun {K L} φ _ x n => (t.products fun a => (K a).obj).multilinear_naturality
      (t.products fun a => (L a).obj) (fun a => (G.mapHomologicalComplex (up ℤ)).map (φ a).hom)
      ((G.mapHomologicalComplex (up ℤ)).map (mapBifunctorMap (φ 0).hom (φ 1).hom T (up ℤ)))
      (fun p q n h => t.hom_products_naturality (fun a => (φ a).hom) p q n h) x n⟩

end TensorMap

end SatakeTheory

end
