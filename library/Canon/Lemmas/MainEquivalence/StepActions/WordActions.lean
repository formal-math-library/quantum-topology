import Canon.Lemmas.MainEquivalence.TensorLinear.MonoidalActions
import Canon.Lemmas.MainEquivalence.TensorLinear.UnitComparison
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.DualWords

/-!
# Linear functors from words

The words of the objects of a monoidal category act on a category.  If the word of the unit acts by
an equivalence, then this is an action of the monoidal category, and functors that carry the words
to tensor products, compatibly with morphisms and products, are linear.

## Main results

* `SatakeTheory.MainEquivalence.isLinearOver_of_words`: functors that carry words to tensor products.
-/

open CategoryTheory MonoidalCategory SegalAction SatakeTheory.CoarseFunctor
open Functor.LaxMonoidal Functor.OplaxMonoidal

attribute [local instance] endofunctorMonoidalCategory

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {𝒟 𝒜 𝒳 ℛ 𝒮 : Type*} [Category* 𝒟] [Category* 𝒜] [Category* 𝒳] [Category* ℛ]
  [MonoidalCategory ℛ] [Category* 𝒮] [MonoidalCategory 𝒮] {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {o : 𝒟}
  {Q : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop} (M : MonoidalWords q o Q ℛ) (hr : IsTensored q r o Q)

/-- The action of the objects of a monoidal category through their words. -/
def wordEndofunctors : ℛ ⥤ (r ⋙ q).Fiber o ⥤ (r ⋙ q).Fiber o where
  obj V := act hr (M.word.obj V)
  map f := actMap hr (M.word.map f)
  map_id V := (congrArg (actMap hr) (M.word.map_id V)).trans (actMap_id hr _)
  map_comp f g := (congrArg (actMap hr) (M.word.map_comp f g)).trans (actMap_comp hr _ _).symm

/-- It is monoidal, if the unit acts by an equivalence. -/
theorem exists_monoidal_wordEndofunctors [(act hr (M.word.obj (𝟙_ ℛ))).IsEquivalence] :
    ∃ _ : (wordEndofunctors M hr).Monoidal, ∀ V V' m,
      (μ (wordEndofunctors M hr) V V').app m = (M.mulIso hr V V' m).inv := by
  let A := wordEndofunctors M hr
  let μ' (V V' : ℛ) : A.obj V ⊗ A.obj V' ≅ A.obj (V ⊗ V') :=
    (NatIso.ofComponents (M.mulIso hr V V') (M.valueMap_mulIso hr V V')).symm
  have : (tensorLeft (A.obj (𝟙_ ℛ))).Full := inferInstanceAs
    ((Functor.whiskeringLeft _ _ _).obj (act hr (M.word.obj (𝟙_ ℛ)))).Full
  have : (tensorLeft (A.obj (𝟙_ ℛ))).Faithful := inferInstanceAs
    ((Functor.whiskeringLeft _ _ _).obj (act hr (M.word.obj (𝟙_ ℛ)))).Faithful
  have : (tensorRight (A.obj (𝟙_ ℛ))).Faithful := inferInstanceAs
    ((Functor.whiskeringRight _ _ _).obj (act hr (M.word.obj (𝟙_ ℛ)))).Faithful
  have inv {X X' Y Y' : (r ⋙ q).Fiber o} {e : X ≅ Y} {e' : X' ≅ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}
      (h : a ≫ e'.hom = e.hom ≫ b) : b ≫ e'.inv = e.inv ≫ a :=
    e'.comp_inv_eq.2 ((e.eq_inv_comp.2 h.symm).trans (Category.assoc _ _ _).symm)
  have inv' {X₁ X₂ X₃ X₄ X₅ : (r ⋙ q).Fiber o} {a : X₁ ⟶ X₂} {e₂ : X₂ ≅ X₃} {e₃ : X₃ ≅ X₄}
      {e₁ : X₁ ≅ X₅} {Φ : X₅ ≅ X₄} (h : a ≫ e₂.hom ≫ e₃.hom = e₁.hom ≫ Φ.hom) :
      Φ.inv ≫ e₁.inv ≫ a = 𝟙 _ ≫ e₃.inv ≫ e₂.inv := by
    rw [Iso.inv_comp_eq, Iso.inv_comp_eq, ← reassoc_of% h]
    simp
  have hl {V V' : ℛ} (f : V ⟶ V') (W) :
      A.map f ▷ A.obj W ≫ (μ' V' W).hom = (μ' V W).hom ≫ A.map (f ▷ W) := by
    ext m : 2
    exact inv (M.whiskerRight_mulIso hr f W m)
  have hr' {V V' : ℛ} (W) (f : V ⟶ V') :
      A.obj W ◁ A.map f ≫ (μ' W V').hom = (μ' W V).hom ≫ A.map (W ◁ f) := by
    ext m : 2
    exact inv (M.whiskerLeft_mulIso hr W f m)
  have ha (U V W : ℛ) : (μ' U V).hom ▷ A.obj W ≫ (μ' (U ⊗ V) W).hom ≫ A.map (α_ U V W).hom =
      (α_ _ _ _).hom ≫ A.obj U ◁ (μ' V W).hom ≫ (μ' U (V ⊗ W)).hom := by
    ext m : 2
    exact inv' (Φ := (act hr (M.word.obj W)).mapIso (M.mulIso hr U V m)) (M.mulIso_assoc hr U V W m)
  obtain ⟨C, hC⟩ := exists_coreMonoidal A μ' hl hr' ha
  exact ⟨C.toMonoidal, fun V V' m => congrArg (fun e => (e V V').hom.app m) hC⟩

/-- **Functors that carry words to tensor products are linear.** -/
theorem isLinearOver_of_words [(act hr (M.word.obj (𝟙_ ℛ))).IsEquivalence] [BraidedCategory ℛ]
    [SymmetricCategory 𝒮] {T : ℛ ⥤ 𝒮} [T.Braided] {S : (r ⋙ q).Fiber o ⥤ 𝒮}
    {w : ∀ V, act hr (M.word.obj V) ⋙ S ≅ S ⋙ tensorLeft (T.obj V)}
    (hmap : ∀ {V V' : ℛ} (f : V ⟶ V') (m : (r ⋙ q).Fiber o),
      S.map (valueMap hr (M.word.map f) (𝟙 m)) ≫ (w V').hom.app m =
        (w V).hom.app m ≫ T.map f ▷ S.obj m)
    (hmul : ∀ (V V' : ℛ) (m : (r ⋙ q).Fiber o), S.map (M.mulIso hr V V' m).hom ≫
      (w V').hom.app (hr.valueFiber _ m) ≫ T.obj V' ◁ (w V).hom.app m =
        (w (V ⊗ V')).hom.app m ≫ (δ T V V' ≫ (β_ _ _).hom) ▷ S.obj m ≫ (α_ _ _ _).hom) :
    IsLinearOver T S w := by
  obtain ⟨_, h⟩ := exists_monoidal_wordEndofunctors M hr
  refine isLinearOver_of_monoidal (A := wordEndofunctors M hr) (w := w) hmap fun V V' m => ?_
  let d : T.obj (V ⊗ V') ⊗ S.obj m ≅ T.obj V' ⊗ T.obj V ⊗ S.obj m :=
    whiskerRightIso ((Functor.Monoidal.μIso T V V').symm ≪≫ β_ _ _) _ ≪≫ α_ _ _ _
  have hd : d.inv = (α_ _ _ _).inv ≫ ((β_ _ _).hom ≫ μ T V V') ▷ S.obj m := by
    simp [d, SymmetricCategory.braiding_swap_eq_inv_braiding]
  rw [h, ← hd]
  refine (Iso.inv_comp_eq (S.mapIso (M.mulIso hr V V' m))).2 (((Iso.eq_comp_inv d).2 ?_).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
  refine Eq.trans ?_ (hmul V V' m).symm
  simp only [d, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom]
  rfl

end SatakeTheory.MainEquivalence

end
