import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.PulledProducts

/-!
# Products of pullbacks of sheaves

Pullback of quasi-coherent sheaves on prestacks is strictly functorial, so products of pullbacks in
the monoidal homotopy categories can be pulled back coherently.

## Main definitions

* `SatakeTheory.PullbackComp.ofStrict`: the isomorphisms for strict pullbacks of symmetric monoidal
  infinity-categories.
* `SatakeTheory.PullbackComp.sheaves`: those for sheaves.
-/

universe u v₁ u₁

open CategoryTheory MonoidalCategory LanglandsSpectral DerivedGeometry InfinityCat
  InfinityCat.Operators

noncomputable section

namespace SatakeTheory

section Strict

open SymmetricMonoidalInfinityCategory

variable {C D E : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  {g : D.total ⟶ E.total} (hf : IsSymmetricMonoidalFunctor C D f)
  (hg : IsSymmetricMonoidalFunctor D E g) {h : C.total ⟶ E.total}
  (hh : IsSymmetricMonoidalFunctor C E h) (e : f ≫ g = h)

/-- The isomorphism of a composite of symmetric monoidal functors is monoidal. -/
theorem isMonoidal_colourMapComp : NatTrans.IsMonoidal (colourMapComp hf hg hh e).hom := by
  unfold colourMapComp
  dsimp only [Iso.trans_hom, Iso.symm_hom]
  infer_instance

/-- Its components are identifications of objects. -/
theorem exists_colourMapComp_app (x : Colours (isOperatorCategory_homotopyIndex C)) :
    ∃ p, (colourMapComp hf hg hh e).hom.app x = eqToHom p := by
  subst e
  exact ⟨rfl, colourMapComp_app hf hg hh x⟩

variable {ℬ : Type u₁} [Category.{v₁} ℬ] (T : ℬ → SymmetricMonoidalInfinityCategory.{u})
  (F : ∀ {X Y : ℬ}, (X ⟶ Y) → ((T Y).total ⟶ (T X).total))
  (hF : ∀ {X Y : ℬ} (f : X ⟶ Y), IsSymmetricMonoidalFunctor (T Y) (T X) (F f))
  (hF' : ∀ {X Y Z : ℬ} (f : X ⟶ Y) (g : Y ⟶ Z), F (f ≫ g) = F g ≫ F f)

/-- Strict pullbacks of symmetric monoidal infinity-categories are coherent. -/
def PullbackComp.ofStrict :
    PullbackComp (𝒞 := fun X => Colours (isOperatorCategory_homotopyIndex (T X)))
      fun {_ _} f => colourMap (hF f) where
  iso {_ _ _ f g h} w A :=
    (colourMapComp (hF g) (hF f) (hF h) ((hF' f g).symm.trans (congrArg F w))).app A
  naturality {_ _ _ f g h} w _ _ a :=
    (colourMapComp (hF g) (hF f) (hF h) ((hF' f g).symm.trans (congrArg F w))).hom.naturality a
  map_μ {_ _ _ f g h} w A B := by
    have := (isMonoidal_colourMapComp (hF g) (hF f) (hF h)
      ((hF' f g).symm.trans (congrArg F w))).tensor A B
    rw [Functor.LaxMonoidal.comp_μ, Category.assoc] at this
    exact this
  iso_iso {_ _ _ _ e f g h e' i} w w' w₁ w₂ A := by
    obtain ⟨p, hp⟩ := exists_colourMapComp_app (hF g) (hF f) (hF h)
      ((hF' f g).symm.trans (congrArg F w)) A
    obtain ⟨p', hp'⟩ := exists_colourMapComp_app (hF h) (hF e) (hF i)
      ((hF' e h).symm.trans (congrArg F w')) A
    obtain ⟨p₁, hp₁⟩ := exists_colourMapComp_app (hF f) (hF e) (hF e')
      ((hF' e f).symm.trans (congrArg F w₁)) ((colourMap (hF g)).obj A)
    obtain ⟨p₂, hp₂⟩ := exists_colourMapComp_app (hF g) (hF e') (hF i)
      ((hF' e' g).symm.trans (congrArg F w₂)) A
    refine (congrArg₂ (fun a b => (colourMap (hF e)).map a ≫ b) hp hp').trans
      (Eq.trans ?_ (congrArg₂ (· ≫ ·) hp₁ hp₂).symm)
    rw [eqToHom_map, eqToHom_trans, eqToHom_trans]

end Strict

/-- **Pullbacks of quasi-coherent sheaves are coherent.** -/
def PullbackComp.sheaves (k : Type u) [Field k] [CharZero k] :
    PullbackComp (𝒞 := fun Y : Prestack k => sheafColours Y) colourPullback :=
  .ofStrict sheafTensor Prestack.pullback isSymmetricMonoidalFunctor_pullback Prestack.pullback_comp

end SatakeTheory

end
