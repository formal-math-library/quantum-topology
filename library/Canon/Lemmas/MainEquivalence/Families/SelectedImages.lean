import Canon.Lemmas.MainEquivalence.Families.ActedPoints

/-!
# Images of chains at some of the operations

A family of objects has images over operations.  At some of the operations they may be chosen, and
their functor there depends on these images only.

## Main results

* `SatakeTheory.MainEquivalence.FamilyImages.comp_functor_eq`: the functor at some of the operations.
* `SatakeTheory.MainEquivalence.Deck.exists_baseImages`: images with given values.
* `SatakeTheory.MainEquivalence.Deck.BaseImages.comp_functor_congr`: the functor of chains with an
  action depends on the images at these operations.
-/

universe w

open CategoryTheory Limits InfinityCat

namespace SatakeTheory.MainEquivalence

namespace FamilyImages

variable {A B C D I I' : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Category* I] [Category* I'] {p : C ⥤ B × A} {q : D ⥤ A} {c : D ⥤ C} {ρ : B} {Γ : I ⥤ B}
  {t : (Functor.const I).obj ρ ⟶ Γ} (E : FamilyImages p q c t)
  (hp : ∀ {a b : C} (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ)
  (hc : c ⋙ p = Functor.prod' ((Functor.const _).obj ρ) q)

/-- **The functor of the images at some of the operations**, if these are values of a functor. -/
theorem comp_functor_eq (T : I' ⥤ I) {F : I' × D ⥤ C} (hF : F ⋙ p = (T ⋙ Γ).prod q)
    {m : ∀ z : I' × D, c.obj z.2 ⟶ F.obj z}
    (hm : ∀ {z z'} (φ : z ⟶ z'), m z ≫ F.map φ = c.map φ.2 ≫ m z')
    (h : ∀ z, ∃ e : E.obj (T.obj z.1) z.2 = F.obj z, E.hom (T.obj z.1) z.2 ≫ eqToHom e = m z) :
    T.prod (𝟭 D) ⋙ E.functor hp hc = F := by
  let E' : FamilyImages p q c (Functor.whiskerLeft T t) :=
    ⟨fun i => E.obj (T.obj i), fun i => E.hom (T.obj i), fun i => E.isHomLift (T.obj i)⟩
  choose e he using h
  refine (E'.functor_eq hp hc ?_ (fun _ => rfl) fun {z z'} φ => ?_).trans
    (E'.functor_eq hp hc hF (fun z => (e z).symm) fun {z z'} φ => ?_).symm
  · exact congrArg (T.prod (𝟭 D) ⋙ ·) (E.functor_comp hp hc)
  · exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans ((E.hom_functor_map hp hc
      ((T.prod (𝟭 D)).map φ)).trans (congrArg (_ ≫ ·) (Category.comp_id _).symm))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.map φ) (he z)).trans
      ((hm φ).trans (congrArg (c.map φ.2 ≫ ·) (he z').symm)))

end FamilyImages

namespace Deck

variable {G : Type} [Group G] {S : Type w} [Category.{0} S] {O : Type w} [Category.{0} O]
  {F : S ⥤ O} {h : Action G F} {π : O ⥤ FinPtd.{w}} {e₀ e₁ : S} {he₀ : IsInitial e₀}
  {he₁ : IsTerminal e₁} {r₁ : Fin (π.obj (F.obj e₁)).card}
  {hr : ∀ (σ : G) (e : S) (r : Fin (π.obj (F.obj e)).card),
    positionMap π ((h.act σ).app e ≫ F.map (he₁.from e)) r = some r₁}
  {A C D : Type*} [Category* A] [Category* C] [Category* D] {p : C ⥤ Operation π × A} {q : D ⥤ A}
  {c : ActedChains he₀ he₁ hr p q}

/-- **Images with given values** at some of the operations. -/
theorem exists_baseImages (E₀ : BaseImages c) (Q : BaseOperation π h → Prop)
    (o : ∀ b, Q b → D → C) (m : ∀ b hb x, c.chain.obj x ⟶ o b hb x)
    (hm : ∀ b hb x, p.IsHomLift (Prod.mkHom (b.map he₀ he₁ hr) (𝟙 (q.obj x))) (m b hb x)) :
    ∃ E : BaseImages c,
      (∀ b x, ¬ Q b → ∃ e : E.obj b x = E₀.obj b x, E.hom b x ≫ eqToHom e = E₀.hom b x) ∧
      ∀ b hb x, ∃ e : E.obj b x = o b hb x, E.hom b x ≫ eqToHom e = m b hb x := by
  classical
  have key (b x) : ∃ (y : C) (φ : c.chain.obj x ⟶ y),
      p.IsHomLift (Prod.mkHom (b.map he₀ he₁ hr) (𝟙 (q.obj x))) φ ∧
      (¬ Q b → ∃ e : y = E₀.obj b x, φ ≫ eqToHom e = E₀.hom b x) ∧
      ∀ hb, ∃ e : y = o b hb x, φ ≫ eqToHom e = m b hb x := by
    by_cases hb : Q b
    · exact ⟨_, m b hb x, hm b hb x, fun h => (h hb).elim, fun _ => ⟨rfl, Category.comp_id _⟩⟩
    · exact ⟨_, E₀.hom b x, E₀.isHomLift b x, fun _ => ⟨rfl, Category.comp_id _⟩,
        fun h => (hb h).elim⟩
  choose y φ h₁ h₂ h₃ using key
  exact ⟨⟨y, φ, h₁⟩, fun b x => h₂ b x, fun b hb x => h₃ b x hb⟩

/-- The functor at some of the operations depends on the images there only. -/
theorem BaseImages.comp_functor_congr {I' : Type*} [Category* I'] {E E' : BaseImages c}
    (hp : ∀ {a b : C} (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ)
    (T : I' ⥤ Operation (functor h ⋙ π)) (hE : ∀ i x, ∃ e : E.obj (toBase (T.obj i)) x =
      E'.obj (toBase (T.obj i)) x, E.hom _ x ≫ eqToHom e = E'.hom _ x) :
    T.prod (𝟭 D) ⋙ E.acted.functor hp c.chain_comp =
      T.prod (𝟭 D) ⋙ E'.acted.functor hp c.chain_comp := by
  have key (i x) : ∃ e : E.acted.obj (T.obj i) x = E'.acted.obj (T.obj i) x,
      E.acted.hom _ x ≫ eqToHom e = E'.acted.hom _ x :=
    have ⟨e, he⟩ := hE i ((c.point (T.obj i).src.1.elem).obj x)
    ⟨e, (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) he)⟩
  exact E.acted.comp_functor_eq hp c.chain_comp T
    (congrArg (T.prod (𝟭 D) ⋙ ·) (E'.acted.functor_comp hp c.chain_comp))
    (fun φ => E'.acted.hom_functor_map hp c.chain_comp ((T.prod (𝟭 D)).map φ))
    fun z => key z.1 z.2

end Deck

end SatakeTheory.MainEquivalence
