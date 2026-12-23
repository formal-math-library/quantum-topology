import Canon.Lemmas.MainEquivalence.Families.ActedPoints

/-!
# Images that agree

Two families of objects have images over some operations, and a natural map from the first family to
the second one takes the images of the second to those of the first over some of the operations.
Then the functors of the images agree there.  So do the points of spaces that are given by images of
chains with an action.

## Main results

* `SatakeTheory.MainEquivalence.FamilyImages.functor_eq_functor`
* `SatakeTheory.MainEquivalence.Deck.actedPoints_square`
-/

universe u

open CategoryTheory Limits MonoidalCategory SSet InfinityCat DerivedGeometry LanglandsSpectral

noncomputable section

namespace SatakeTheory.MainEquivalence

namespace FamilyImages

variable {A B C D D₂ I I₁ I₂ : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Category* D₂] [Category* I] [Category* I₁] [Category* I₂] {p : C ⥤ B × A} {q : D ⥤ A}
  {q₂ : D₂ ⥤ A} {c : D ⥤ C} {c₂ : D₂ ⥤ C} {ρ ρ₂ : B} {Γ : I₁ ⥤ B} {Γ₂ : I₂ ⥤ B}
  {t : (Functor.const I₁).obj ρ ⟶ Γ} {t₂ : (Functor.const I₂).obj ρ₂ ⟶ Γ₂}
  (E : FamilyImages p q c t) (E₂ : FamilyImages p q₂ c₂ t₂)
  (hp : ∀ {a b : C} (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ)
  (hc : c ⋙ p = Functor.prod' ((Functor.const _).obj ρ) q)
  (hc₂ : c₂ ⋙ p = Functor.prod' ((Functor.const _).obj ρ₂) q₂)

/-- **Images that a natural map takes to each other** have the same functor. -/
theorem functor_eq_functor {T : I ⥤ I₁} {T₂ : I ⥤ I₂} (hT : T₂ ⋙ Γ₂ = T ⋙ Γ) {s : D ⥤ D₂}
    (hs : s ⋙ q₂ = q) (κ : c ⟶ s ⋙ c₂)
    (h : ∀ i x, ∃ e, E.hom (T.obj i) x ≫ eqToHom e = κ.app x ≫ E₂.hom (T₂.obj i) (s.obj x)) :
    T₂.prod s ⋙ E₂.functor hp hc₂ = T.prod (𝟭 D) ⋙ E.functor hp hc := by
  choose e he using h
  let E' : FamilyImages p q c (Functor.whiskerLeft T t) :=
    ⟨fun i x => E.obj (T.obj i) x, fun i x => E.hom (T.obj i) x, fun i x => E.isHomLift _ x⟩
  refine (E'.functor_eq hp hc ?_ (fun z => (e z.1 z.2).symm) fun {z z'} φ => ?_).trans
    (E'.functor_eq hp hc ?_ (fun _ => rfl) fun {z z'} φ => ?_).symm
  · rw [Functor.assoc, E₂.functor_comp]
    exact congrArg₂ Functor.prod hT hs
  · have h₁ := E₂.hom_functor_map hp hc₂ ((T₂.prod s).map φ)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (he z.1 z.2)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (κ.naturality φ.2).symm).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (he z'.1 z'.2).symm)
  · rw [Functor.assoc, E.functor_comp]
    rfl
  · refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Eq.trans ?_
      (congrArg (fun g => c.map φ.2 ≫ g) (Category.comp_id _).symm))
    exact E.hom_functor_map hp hc ((T.prod (𝟭 D)).map φ)

end FamilyImages

namespace Deck

variable {k : Type u} [CommRing k] {G G₂ : Type} [Group G] [Group G₂] {S S₂ O : Type (u + 1)}
  [Category.{0} S] [Category.{0} S₂] [Category.{0} O] {F : S ⥤ O} {F₂ : S₂ ⥤ O} {h : Action G F}
  {h₂ : Action G₂ F₂} {π : O ⥤ FinPtd.{u + 1}} {e₀ e₁ : S} {he₀ : IsInitial e₀}
  {he₁ : IsTerminal e₁} {r₁ : Fin (π.obj (F.obj e₁)).card} {d₀ d₁ : S₂} {hd₀ : IsInitial d₀}
  {hd₁ : IsTerminal d₁} {r₂ : Fin (π.obj (F₂.obj d₁)).card}
  {hr : ∀ (σ : G) (e : S) (r : Fin (π.obj (F.obj e)).card),
    positionMap π ((h.act σ).app e ≫ F.map (he₁.from e)) r = some r₁}
  {hr₂ : ∀ (σ : G₂) (e : S₂) (r : Fin (π.obj (F₂.obj e)).card),
    positionMap π ((h₂.act σ).app e ≫ F₂.map (hd₁.from e)) r = some r₂}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k} {q : W ⟶ nerve C}
  (hq : IsPullback q (CartesianMonoidalCategory.lift ω a)
    (CartesianMonoidalCategory.lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hp : ∀ {a b : C} (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ) {P P₂ : ClassicalPrestack k}
  {c : ActedChains he₀ he₁ hr p P.p} {c₂ : ActedChains hd₀ hd₁ hr₂ p P₂.p} (E : BaseImages c)
  (E₂ : BaseImages c₂)

/-- **Points of chains with an action agree** over operations where a natural map takes the images
of one to those of the other. -/
theorem actedPoints_square {I : Type (u + 1)} [Category.{0} I] {T : I ⥤ Operation (functor h ⋙ π)}
    {T₂ : I ⥤ Operation (functor h₂ ⋙ π)}
    (hT : T₂ ⋙ Operation.along (functor h₂) π = T ⋙ Operation.along (functor h) π)
    {s : P.toBasedCategory ⥤ᵇ P₂.toBasedCategory} (κ : c.chain ⟶ s.toFunctor ⋙ c₂.chain)
    (hκ : ∀ i x, ∃ e, E.acted.hom (T.obj i) x ≫ eqToHom e =
      κ.app x ≫ E₂.acted.hom (T₂.obj i) (s.toFunctor.obj x)) :
    nerveMap T ▷ _ ≫ actedPoints hq hp E =
      (nerveMap T₂ ⊗ₘ Prestack.dgPointsMap (ClassicalPrestack.deRhamMap s)) ≫
        actedPoints hq hp E₂ := by
  have hΦ : (T.prod (𝟭 _) ⋙ E.acted.functor hp c.chain_comp) ⋙ p =
      (T ⋙ Operation.along (functor h) π).prod P.p :=
    congrArg (T.prod (𝟭 _) ⋙ ·) (E.acted.functor_comp hp c.chain_comp)
  have h₁ := map_chainPoints hq (E.acted.functor_comp hp c.chain_comp) T
    (BasedFunctor.id P.toBasedCategory) hΦ rfl rfl
  have h₂ := map_chainPoints hq (E₂.acted.functor_comp hp c₂.chain_comp) T₂ s hΦ hT
    (E.acted.functor_eq_functor E₂.acted hp c.chain_comp c₂.chain_comp hT s.w κ hκ)
  exact h₁.trans h₂.symm

end Deck

end SatakeTheory.MainEquivalence

end
