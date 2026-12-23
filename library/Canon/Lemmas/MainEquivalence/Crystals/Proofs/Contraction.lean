import Canon.Lemmas.MainEquivalence.Crystals.Proofs.PushedSupport
import Canon.Lemmas.MainEquivalence.Punctured.Contraction
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ContractedElements

/-!
# Pullback of crystals to elements that contract to a point

Let a functor of sets on the points of a prestack in groupoids contract, along the affine line, to
one element over each point.  Then pullback of crystals to the prestack of its elements is fully
faithful.

## Main results

* `SatakeTheory.MainEquivalence.full_and_faithful_pullbackCrystals_of_contraction`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Pullback of crystals along a composite. -/
theorem pullbackCrystals_comp {X Y Z : ClassicalPrestack k}
    {F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} {G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    {K : X.toBasedCategory ⥤ᵇ Z.toBasedCategory} (h : (F.comp G).toFunctor = K.toFunctor) :
    pullbackCrystals G ⋙ pullbackCrystals F = pullbackCrystals K := by
  rw [pullbackCrystals, pullbackCrystals, pullbackCrystals, ← StableHomotopy.map_comp,
    ← DerivedGeometry.Prestack.underlyingPullback_comp, ← LanglandsTheory.Hecke.deRhamMap_comp,
    deRhamMap_congr h]

/-- Pullback of crystals along an identity. -/
theorem pullbackCrystals_eq_id {X : ClassicalPrestack k}
    {F : X.toBasedCategory ⥤ᵇ X.toBasedCategory} (h : F.toFunctor = 𝟭 X.obj) :
    pullbackCrystals F = 𝟭 _ := by
  have h' : deRhamMap F = 𝟙 X.deRham :=
    (deRhamMap_congr (G := BasedFunctor.id X.toBasedCategory) h).trans (deRhamMap_id X)
  rw [pullbackCrystals, h']
  exact DerivedGeometry.Prestack.sheafPullback_id _

/-- **Pullback of crystals to elements that contract to a point** is fully faithful. -/
theorem full_and_faithful_pullbackCrystals_of_contraction {P : ClassicalPrestack k}
    {A : P.obj ⥤ Type u} (s : ∀ z, A.obj z)
    (hs : ∀ {z z' : P.obj} (m : z ⟶ z'), A.map m (s z) = s z')
    (h : ∀ z, A.obj z → P.p.obj z → A.obj z)
    (hh : ∀ {z z' : P.obj} (m : z ⟶ z') (a : A.obj z) (t : P.p.obj z),
      A.map m (h z a t) = h z' (A.map m a) ((P.p.map m).hom t))
    (h₀ : ∀ z a, h z a 0 = s z) (h₁ : ∀ z a, h z a 1 = a) :
    (pullbackCrystals (elementsProj P A)).Full ∧
      (pullbackCrystals (elementsProj P A)).Faithful := by
  let σ : P.toBasedCategory ⥤ᵇ (elementsPrestack P A).toBasedCategory :=
    { obj := fun z => ⟨z, s z⟩
      map := fun m => ⟨m, hs m⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      w := rfl }
  let e (c : k) : A ⟶ A :=
    { app := fun z => TypeCat.ofHom fun a => h z a (algebraMap k (P.p.obj z) c)
      naturality := fun z z' m => ConcreteCategory.hom_ext _ _ fun a =>
        ((hh m a _).trans (congrArg (h z' (A.map m a)) ((P.p.map m).hom.commutes c))).symm }
  let e₀ : A ⟶ A :=
    { app := fun z => TypeCat.ofHom fun _ => s z
      naturality := fun z z' m => ConcreteCategory.hom_ext _ _ fun _ => (hs m).symm }
  have he₀ : e 0 = e₀ := NatTrans.ext (funext fun z => ConcreteCategory.hom_ext _ _ fun a =>
    (congrArg (h z a) (map_zero _)).trans (h₀ z a))
  have he₁ : e 1 = 𝟙 A := NatTrans.ext (funext fun z => ConcreteCategory.hom_ext _ _ fun a =>
    (congrArg (h z a) (map_one _)).trans (h₁ z a))
  have : (pullbackCrystals (elementsProj (elementsPrestack P A) ((elementsPrestack P A).p ⋙
      forget (CommAlgCat.{u} k)))).Full :=
    (full_and_faithful_sheafPullback_elementsProj_forget (elementsPrestack P A)).1
  let Q := elementsPrestack P A
  have hc (c : k) : pullbackCrystals (elementsProj Q (Q.p ⋙ forget (CommAlgCat.{u} k))) ⋙
      pullbackCrystals (elementsConstant Q c) = 𝟭 _ :=
    (pullbackCrystals_comp (K := BasedFunctor.id _) rfl).trans (pullbackCrystals_eq_id rfl)
  refine Functor.full_and_faithful_of_homotopy (S := pullbackCrystals σ)
    (H := pullbackCrystals (elementsHomotopy h hh)) (eqToIso ?_) (eqToIso ?_) (eqToIso ?_)
    (eqToIso (hc 0)) (eqToIso ?_) (eqToIso (hc 1))
  · exact (pullbackCrystals_comp (K := BasedFunctor.id _) rfl).trans (pullbackCrystals_eq_id rfl)
  · exact (pullbackCrystals_comp (F := elementsHomotopy h hh) (G := elementsProj P A)
      (K := (elementsProj Q (Q.p ⋙ forget (CommAlgCat.{u} k))).comp (elementsProj P A)) rfl).trans
        (pullbackCrystals_comp rfl).symm
  · exact (pullbackCrystals_comp (F := elementsConstant _ 0) (G := elementsHomotopy h hh)
      (K := elementsTrans e₀) (congrArg CategoryOfElements.map he₀)).trans
        (pullbackCrystals_comp (F := elementsProj P A) (G := σ) (K := elementsTrans e₀) rfl).symm
  · exact (pullbackCrystals_comp (F := elementsConstant _ 1) (G := elementsHomotopy h hh)
      (K := elementsTrans (𝟙 A)) (congrArg CategoryOfElements.map he₁)).trans
        (pullbackCrystals_eq_id rfl)

end SatakeTheory.MainEquivalence
