import Canon.Lemmas.MainEquivalence.Atlas.CorepresentedValues
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Values that agree up to a shift

Let the maps from an object to the values of two functors be the cohomology of complexes, and let
these complexes differ by a shift. Then the maps to the values of one of the functors are those to
the values of the other one at shifted objects.

## Main results

* `CategoryTheory.exists_natural_addEquiv_shift`
-/

universe w w' v u

open CategoryTheory DerivedCategory

namespace CategoryTheory

/-- **Functors with the same cohomology up to a shift** have the same maps from an object, at
shifted objects. -/
theorem exists_natural_addEquiv_shift {C : Type u} [Category.{v} C] [Abelian C]
    [HasDerivedCategory.{w} C] {𝒞 𝒞' 𝒩 𝒩' 𝒵 : Type*} [Category* 𝒞] [Category* 𝒞'] [Category* 𝒩]
    [Category* 𝒩'] [HasShift 𝒩 ℤ] [Category* 𝒵] [Preadditive 𝒵] {𝒪 : ObjectProperty 𝒞} {J : 𝒞 ⥤ 𝒩}
    {V : 𝒞 ⥤ 𝒞'} {V' : 𝒩 ⥤ 𝒩'} {A : 𝒞 ⥤ DerivedCategory C} {B : 𝒩' ⥤ DerivedCategory C}
    {G : C ⥤ AddCommGrpCat.{w'}} {O : 𝒵} {c : 𝒞' ⥤ 𝒵} {c' : 𝒩' ⥤ 𝒵} {q' m : ℤ}
    (h : ∃ (q : ℤ) (φ : ∀ T, (O ⟶ c.obj (V.obj T)) ≃+ (A ⋙ homologyFunctor C q ⋙ G).obj T),
      ∀ {T T'} (f : T ⟶ T') (x),
        φ T' (x ≫ c.map (V.map f)) = (A ⋙ homologyFunctor C q ⋙ G).map f (φ T x))
    (h' : ∃ φ : ∀ T, (O ⟶ c'.obj T) ≃+ (B ⋙ homologyFunctor C q' ⋙ G).obj T,
      ∀ {T T'} (f : T ⟶ T') (x),
        φ T' (x ≫ c'.map f) = (B ⋙ homologyFunctor C q' ⋙ G).map f (φ T x))
    (α : Nonempty (𝒪.ι ⋙ A ≅ 𝒪.ι ⋙ J ⋙ V' ⋙ B ⋙ shiftFunctor _ m))
    (β : ∀ s : ℤ, Nonempty (shiftFunctor 𝒩 s ⋙ V' ⋙ B ≅ (V' ⋙ B) ⋙ shiftFunctor _ s)) :
    ∃ (s : ℤ) (φ : ∀ T : 𝒪.FullSubcategory,
        (O ⟶ c.obj (V.obj T.obj)) ≃+ (O ⟶ c'.obj (V'.obj ((J.obj T.obj)⟦s⟧)))),
      ∀ {T T' : 𝒪.FullSubcategory} (f : T ⟶ T') (x), φ T' (x ≫ c.map (V.map f.hom)) =
        φ T x ≫ c'.map (V'.map ((J.map f.hom)⟦s⟧' )) := by
  obtain ⟨q, φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  obtain ⟨α⟩ := α
  obtain ⟨β⟩ := β (m + q - q')
  let γ : 𝒪.ι ⋙ A ⋙ homologyFunctor C q ⋙ G ≅
      𝒪.ι ⋙ J ⋙ shiftFunctor 𝒩 (m + q - q') ⋙ V' ⋙ B ⋙ homologyFunctor C q' ⋙ G :=
    Functor.isoWhiskerRight α (homologyFunctor C q ⋙ G) ≪≫
      Functor.isoWhiskerLeft (𝒪.ι ⋙ J ⋙ V' ⋙ B) (Functor.isoWhiskerRight
        ((homologyFunctor C 0).shiftIso m q (m + q) (by omega) ≪≫
          ((homologyFunctor C 0).shiftIso (m + q - q') q' (m + q) (by omega)).symm) G) ≪≫
        Functor.isoWhiskerLeft (𝒪.ι ⋙ J) (Functor.isoWhiskerRight β.symm (homologyFunctor C q' ⋙ G))
  refine ⟨m + q - q', fun T => ((φ T.obj).trans (γ.app T).addCommGroupIsoToAddEquiv).trans
    (φ' _).symm, fun {T T'} f x => ?_⟩
  refine (φ' _).injective (Eq.trans ?_ (hφ' _ _).symm)
  refine ((φ' _).apply_symm_apply _).trans
    (Eq.trans ?_ (congrArg _ ((φ' _).apply_symm_apply _).symm))
  exact (congrArg (γ.hom.app T') (hφ f.hom x)).trans
    (ConcreteCategory.congr_hom (γ.hom.naturality f) (φ T.obj x))

end CategoryTheory
