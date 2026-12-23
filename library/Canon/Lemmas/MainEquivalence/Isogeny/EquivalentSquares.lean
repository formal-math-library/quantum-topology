import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.KeptCouniversal

/-!
# Squares that keep couniversal arrows, and equivalences

One side of a square of functors that keeps couniversal arrows can be changed by an equivalence.

## Main results

* `SatakeTheory.MainEquivalence.exists_keepsCounits_inv`: along a functor on the left that is an
  equivalence.
* `SatakeTheory.MainEquivalence.exists_keepsCounits_comp`: along the inverse of an equivalence on the
  right.
-/

open CategoryTheory SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {C D E C' D' : Type*} [Category* C] [Category* D] [Category* E] [Category* C']
  [Category* D']

/-- A square between an equivalence and a fully faithful functor keeps couniversal arrows. -/
theorem keepsCounits_square {P : C ⥤ D} [P.IsEquivalence] {P' : C' ⥤ D'} [P'.Full] [P'.Faithful]
    {s : C ⥤ C'} {t : D ⥤ D'} (θ : P ⋙ t ≅ s ⋙ P') (V : D) : KeepsCounits θ V := by
  let i := P.objObjPreimageIso V
  exact keepsCouniversal_of_one (ε := i.hom)
    (fun N => i.homToEquiv.bijective.comp ⟨P.map_injective, P.map_surjective⟩)
    fun N => ((θ.app _).symm ≪≫ t.mapIso i).homToEquiv.bijective.comp
      ⟨P'.map_injective, P'.map_surjective⟩

/-- **Squares that keep couniversal arrows**, with an equivalence `Q` taken to the other side. -/
theorem exists_keepsCounits_inv {Q : C ⥤ E} [Q.IsEquivalence] {R : E ⥤ C'} {s : C ⥤ C'}
    (i : Q ⋙ R ≅ s) {P : C ⥤ D} {P₁ : D ⥤ C} (adj : P ⊣ P₁) {t : D ⥤ D'} {P' : C' ⥤ D'}
    {θ : P ⋙ t ≅ s ⋙ P'} (hθ : ∀ V, KeepsCounits θ V) :
    ∃ θ' : (Q.inv ⋙ P) ⋙ t ≅ R ⋙ P', ∀ V, KeepsCounits θ' V := by
  let ω : Q.inv ⋙ s ≅ R ⋙ 𝟭 C' := Functor.isoWhiskerLeft Q.inv i.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight Q.asEquivalence.counitIso R
  exact ⟨_, fun V => KeepsCounits.comp (fun N => (adj.homEquiv N V).symm.bijective) (hθ V)
    (keepsCounits_square ω _)⟩

/-- **Squares that keep couniversal arrows**, followed by the inverse `I` of an equivalence `Q`. -/
theorem exists_keepsCounits_comp {P : C ⥤ D} {I : D ⥤ E} {Q : E ⥤ D} [Q.IsEquivalence]
    (i : Q ⋙ I ≅ 𝟭 E) {t : D ⥤ D'} {s : C ⥤ C'} {K : C' ⥤ D'} {θ : P ⋙ t ≅ s ⋙ K}
    (hθ : ∀ N, KeepsCounits θ N) :
    ∃ θ' : (P ⋙ I) ⋙ Q ⋙ t ≅ s ⋙ K, ∀ V, KeepsCounits θ' V := by
  have : I.IsEquivalence := by
    have : (Q ⋙ I).IsEquivalence := Functor.isEquivalence_of_iso i.symm
    exact Functor.isEquivalence_of_comp_left Q I
  let j : I ⋙ Q ≅ 𝟭 D := Functor.fullyFaithfulCancelRight I <| Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft I i ≪≫ I.rightUnitor ≪≫ I.leftUnitor.symm
  let κ : I ⋙ Q ⋙ t ≅ t ⋙ 𝟭 _ :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight j t
  let ε (V : E) : I.obj (Q.obj V) ≅ V := i.app V
  have hε (V N) : Function.Bijective fun f : N ⟶ Q.obj V => I.map f ≫ (ε V).hom :=
    (ε V).homToEquiv.bijective.comp ⟨I.map_injective, I.map_surjective⟩
  exact ⟨_, fun V => KeepsCounits.comp (hε V) (keepsCounits_square κ V) (hθ _)⟩

end SatakeTheory.MainEquivalence
