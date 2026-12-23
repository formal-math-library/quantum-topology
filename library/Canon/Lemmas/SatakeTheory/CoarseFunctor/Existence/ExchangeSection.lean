import Canon.Lemmas.InfinityCat.ExchangeComposite

/-!
# Exchange maps followed by a section

A square of functors of infinity-categories, two of which have right adjoints, has an exchange map.
If the first functor has a section, the right adjoints agree after it as soon as the exchange map is
invertible there, which can be seen in the homotopy categories.

## Main results

* `SatakeTheory.CoarseFunctor.areNaturallyEquivalent_of_isIso_map`
-/

open CategoryTheory InfinityCat SSet Simplicial MonoidalCategory CartesianMonoidalCategory

universe u

noncomputable section

namespace SatakeTheory.CoarseFunctor

open TwoCells

variable {C H T D : SSet.QCat.{u}} {Ψ : C ⟶ H} {G : H ⟶ C} (adj : InfinityCat.Adjunction Ψ G)
  {κ : T ⟶ D} {R : D ⟶ T} (adj' : InfinityCat.Adjunction κ R) {P : C ⟶ T} {a : H ⟶ D} {x : T ⟶ C}

/-- **A right adjoint through a square with a section**: the exchange map followed by the section is
an equivalence if it is one in the homotopy category. -/
theorem areNaturallyEquivalent_of_isIso_map (hx : AreNaturallyEquivalent (P.hom ≫ x.hom) (𝟙 C.obj))
    (hα : AreNaturallyEquivalent (P.hom ≫ κ.hom) (Ψ.hom ≫ a.hom))
    (h : ∀ (α : HoCat.functor P ⋙ HoCat.functor κ ≅ HoCat.functor Ψ ⋙ HoCat.functor a) F,
      IsIso ((HoCat.functor x).map (adj'.homotopyCategoryAdjunction.homEquiv _ _
        (α.hom.app ((HoCat.functor G).obj F) ≫ (HoCat.functor a).map
          (adj.homotopyCategoryAdjunction.counit.app F))))) :
    AreNaturallyEquivalent G.hom (a.hom ≫ R.hom ≫ x.hom) := by
  have := C.property
  obtain ⟨α, α₀, α₁, hi⟩ := hα
  have α₀' : ι₀ ≫ α = (P ≫ κ).hom := α₀
  have α₁' : ι₁ ≫ α = (Ψ ≫ a).hom := α₁
  obtain ⟨d, d₀, d₁, -, hc⟩ := adj.exists_isExchangeMap_component adj' P a α α₀' α₁'
  have e₀ : ι₀ ≫ d ≫ x.hom = (G ≫ P ≫ x).hom := by
    rw [← Category.assoc, d₀]
    rfl
  have e₁ : ι₁ ≫ d ≫ x.hom = (a ≫ R ≫ x).hom := by
    rw [← Category.assoc, d₁]
    rfl
  have h₁ : HoCat.functor (P ≫ κ) = HoCat.functor P ⋙ HoCat.functor κ :=
    (Operators.mapHomotopyCategory_congr_comp (f := P.hom) (g := κ.hom) rfl).symm
  have h₂ : HoCat.functor (Ψ ≫ a) = HoCat.functor Ψ ⋙ HoCat.functor a :=
    (Operators.mapHomotopyCategory_congr_comp (f := Ψ.hom) (g := a.hom) rfl).symm
  have hi' (X) : IsIso ((homotopyNatTrans (f := P ≫ κ) (g := Ψ ≫ a) α α₀' α₁').app X) := by
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    exact (isInvertibleTransformation_iff_isIso (f := P ≫ κ) (g := Ψ ≫ a) α α₀' α₁').1 hi y
  have := NatIso.isIso_of_isIso_app (homotopyNatTrans (f := P ≫ κ) (g := Ψ ≫ a) α α₀' α₁')
  let α' := eqToIso h₁.symm ≪≫ asIso (homotopyNatTrans (f := P ≫ κ) (g := Ψ ≫ a) α α₀' α₁') ≪≫
    eqToIso h₂
  have hα' (y : C.obj _⦋0⦌) : α'.hom.app (Truncated.HomotopyCategory.mk y) =
      HoCat.component (f := P ≫ κ) (g := Ψ ≫ a) α α₀' α₁' y := by
    simp only [α', Iso.trans_hom, eqToIso.hom, NatTrans.comp_app, eqToHom_app]
    exact (Category.id_comp _).trans (Category.comp_id _)
  have hd : AreNaturallyEquivalent (G.hom ≫ P.hom ≫ x.hom) (a.hom ≫ R.hom ≫ x.hom) := by
    refine ⟨d ≫ x.hom, e₀, e₁, (isInvertibleTransformation_iff_isIso (f := G ≫ P ≫ x)
      (g := a ≫ R ≫ x) _ e₀ e₁).2 fun y => ?_⟩
    have key := h α' (Truncated.HomotopyCategory.mk y)
    rw [show adj'.homotopyCategoryAdjunction.homEquiv _ _ _ =
      HoCat.component (f := G ≫ P) (g := a ≫ R) d d₀ d₁ y from ?_] at key
    · exact key
    · exact (Equiv.eq_symm_apply _).1 ((CategoryTheory.Adjunction.homEquiv_counit
        (adj := adj'.homotopyCategoryAdjunction) _ _ _).trans
          ((hc y).trans (congrArg (· ≫ _) (hα' _)).symm)).symm
  have h₃ := hx.comp_left G.hom
  rw [Category.comp_id] at h₃
  exact h₃.symm.trans hd

end SatakeTheory.CoarseFunctor
