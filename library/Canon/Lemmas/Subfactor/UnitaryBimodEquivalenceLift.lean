import Canon.Lemmas.Subfactor.UnitaryBimodFunctorIso

/-!
# Unitary equivalences onto bimodules and unitary monoidal equivalences

A monoidal functor `G` from a monoidal category with a dagger to the bimodules of a class `K`
over an algebra with a conjugate linear involution, with inner products `φ` on its values, is a
unitary monoidal equivalence onto the bimodules of `K` with their inner products
(`Subfactor.IsUnitaryBimodEquivalence`) exactly when every bimodule of `K` has an inner product
and the lift of `G` by `φ` to the category of the bimodules of `K` with inner products, whose
dagger is the adjoint, is a unitary monoidal equivalence of categories with daggers
(`TensorCat.IsUnitaryMonoidalEquivalence`):
`Subfactor.isUnitaryBimodEquivalence_iff_isUnitaryMonoidalEquivalence_lift`.

The property is invariant under monoidal natural isomorphisms, the inner products being carried
along the isomorphism (`Subfactor.IsUnitaryBimodEquivalence.of_iso`).
-/

universe u v₁ u₁

open CategoryTheory MonoidalCategory TensorProduct MulOpposite TensorCat

namespace Subfactor

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]
  {U : Type u₁} [Category.{v₁} U] [Preadditive U] [Linear ℂ U] [MonoidalCategory U]
  [DaggerCategory U] {K : ObjectProperty (BimodCatB ℂ A)} [K.IsMonoidal]

/-- A unitary monoidal equivalence onto the bimodules of a class `K` with their inner products
gives an inner product on every bimodule of `K`: the inner product of a value of the functor,
carried along an isomorphism. -/
theorem IsUnitaryBimodEquivalence.nonempty_bimodForm {G : U ⥤ K.FullSubcategory} [G.Monoidal]
    {φ : ∀ u, BimodPairing (G.obj u).obj.toModuleCat} (h : IsUnitaryBimodEquivalence G φ)
    (X : K.FullSubcategory) : Nonempty (BimodPairing X.obj.toModuleCat) := by
  have := h.2.1
  exact ⟨(φ (G.objPreimage X)).ofIso (K.ι.mapIso (G.objObjPreimageIso X).symm)⟩

/-- **Unitary monoidal equivalences onto bimodules are invariant under monoidal natural
isomorphisms.** If `G` with the inner products `φ` is a unitary monoidal equivalence onto the
bimodules of `K` with their inner products and `e : G ≅ G'` is a monoidal natural isomorphism,
then so is `G'` with the inner products `φ` carried along `e`. -/
theorem IsUnitaryBimodEquivalence.of_iso {G G' : U ⥤ K.FullSubcategory} [G.Monoidal]
    [G'.Monoidal] {φ : ∀ u, BimodPairing (G.obj u).obj.toModuleCat}
    (h : IsUnitaryBimodEquivalence G φ) (e : G ≅ G') [NatTrans.IsMonoidal e.hom] :
    IsUnitaryBimodEquivalence G' fun u => (φ u).ofIso (K.ι.mapIso (e.app u).symm) := by
  obtain ⟨hT, hE, hU, hS⟩ := h
  have := hT.additive
  have := hT.linear
  have := Functor.additive_of_iso e
  have := Functor.linear_of_iso ℂ e
  have hE' : G'.IsEquivalence := Functor.isEquivalence_of_iso e
  refine ⟨IsTensorFunctor.of_isEquivalence G', hE', hU.of_iso e, fun X ψ => ?_⟩
  obtain ⟨u, i, hi⟩ := hS X ψ
  exact ⟨u, (e.app u).symm ≪≫ i, fun x y => hi _ _⟩

variable [StarModule ℂ A]

/-- **A functor to bimodules with inner products on its values is a unitary monoidal equivalence
onto the bimodules with their inner products exactly when its lift to the bimodules with inner
products is a unitary monoidal equivalence.** For a monoidal functor `G` from a monoidal category
with a dagger to the bimodules of a class `K` over an algebra with a conjugate linear involution
and inner products `φ` on its values, `G` with `φ` is a unitary monoidal equivalence onto the
bimodules of `K` with their inner products if and only if every bimodule of `K` has an inner
product and the lift of `G` by `φ` to the category of the bimodules of `K` with inner products,
with the adjoint as the dagger, is a unitary monoidal equivalence with that category: a full
tensor functor that is unitary monoidal and reaches every object up to a unitary isomorphism. -/
theorem isUnitaryBimodEquivalence_iff_isUnitaryMonoidalEquivalence_lift
    (G : U ⥤ K.FullSubcategory) [G.Monoidal] (φ : ∀ u, BimodPairing (G.obj u).obj.toModuleCat) :
    IsUnitaryBimodEquivalence G φ ↔
      (∀ X : K.FullSubcategory, Nonempty (BimodPairing X.obj.toModuleCat)) ∧
        IsUnitaryMonoidalEquivalence
          (FormBimod.lift K (G ⋙ K.ι) (fun u => (G.obj u).property) φ) := by
  constructor
  · intro h
    obtain ⟨hT, hE, hU, hS⟩ := id h
    have := hT.additive
    have := hT.linear
    have hu : ∀ Y : FormBimod K, ∃ (u : U)
        (w : (FormBimod.lift K (G ⋙ K.ι) (fun u => (G.obj u).property) φ).obj u ≅ Y),
        DaggerCategory.dagger w.hom = w.inv := by
      intro Y
      obtain ⟨u, i, hi⟩ := hS Y.obj Y.form
      refine ⟨u, InducedCategory.isoMk i, ?_⟩
      ext : 1
      exact BimodPairing.adjoint_of_isometry (φ u) Y.form (K.ι.mapIso i) hi
    have : (FormBimod.lift K (G ⋙ K.ι) (fun u => (G.obj u).property) φ).EssSurj :=
      ⟨fun Y => by
        obtain ⟨u, w, -⟩ := hu Y
        exact ⟨u, ⟨w⟩⟩⟩
    have : (FormBimod.lift K (G ⋙ K.ι) (fun u => (G.obj u).property) φ).IsEquivalence := { }
    exact ⟨h.nonempty_bimodForm, ⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩,
      (isUnitaryBimodFunctor_iff_isUnitaryMonoidalFunctor_lift G φ).1 hU,
      hu⟩
  · rintro ⟨hform, ⟨_, _⟩, ⟨hFull, _⟩, hU, hS⟩
    have : (FormBimod.lift K (G ⋙ K.ι) (fun u => (G.obj u).property) φ).EssSurj :=
      ⟨fun Y => by
        obtain ⟨u, w, -⟩ := hS Y
        exact ⟨u, ⟨w⟩⟩⟩
    have : (FormBimod.lift K (G ⋙ K.ι) (fun u => (G.obj u).property) φ).IsEquivalence := { }
    have := FormBimod.essSurj_forget K fun X hX => hform ⟨X, hX⟩
    have : (FormBimod.forget K).IsEquivalence := { }
    have hE : G.IsEquivalence :=
      inferInstanceAs (FormBimod.lift K (G ⋙ K.ι) (fun u => (G.obj u).property) φ ⋙
        FormBimod.forget K).IsEquivalence
    have : G.Additive := inferInstanceAs (FormBimod.lift K (G ⋙ K.ι)
      (fun u => (G.obj u).property) φ ⋙ FormBimod.forget K).Additive
    have : G.Linear ℂ := inferInstanceAs ((FormBimod.lift K (G ⋙ K.ι)
      (fun u => (G.obj u).property) φ ⋙ FormBimod.forget K).Linear ℂ)
    refine ⟨IsTensorFunctor.of_isEquivalence G, hE,
      (isUnitaryBimodFunctor_iff_isUnitaryMonoidalFunctor_lift G φ).2 hU, fun X ψ => ?_⟩
    obtain ⟨u, w, hw⟩ := hS ⟨X, ψ⟩
    exact ⟨u, (FormBimod.forget K).mapIso w, BimodPairing.apply_apply_of_adjoint_eq (φ u) ψ
      (congrArg (fun f => f.hom.hom) hw) (congrArg (fun f => f.hom.hom) w.hom_inv_id)⟩

end Subfactor

