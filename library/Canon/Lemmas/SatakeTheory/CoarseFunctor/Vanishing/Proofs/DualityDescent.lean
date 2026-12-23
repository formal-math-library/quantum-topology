import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.TensorDescent
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Descent of duality along a square

Let `q` and `a` be pullbacks along a cover and along its product with another space, with universal
arrows that are kept by the square between them.  Duality for the projection from the cover then
gives duality for the projection `w` from the base: direct images of tensor products with an object
`N` from the cover are values of a left adjoint of `w` at tensor products with an object `N'`.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.2.

## Main results

* `SatakeTheory.CoarseFunctor.Vanishing.exists_isUniversalArrowTo_of_square`: the statement.
* `SatakeTheory.CoarseFunctor.Vanishing.exists_isUniversalArrowTo_of_isEquivalence`: equivalences.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.CoarseFunctor.Vanishing

section Square

variable {T Y Z V W : Type*} [Category* T] [Category* Y] [Category* Z] [Category* V] [Category* W]
  [MonoidalCategory Y] [MonoidalCategory Z] [BraidedCategory Z] [MonoidalCategory V]
  [BraidedCategory V] {q : T ⥤ Y} {p : T ⥤ Z} {a : Z ⥤ V} {b : Y ⥤ V} [a.Monoidal] [b.Monoidal]
  {w : W ⥤ Z} {f : W ⥤ V} (c : w ⋙ a ≅ f) (s : q ⋙ b ≅ p ⋙ a)
  (hu : ∀ (K : Z) {P : Y} {R : T} {η : P ⟶ q.obj R}, q.IsUniversalArrowTo η →
    a.IsUniversalArrowTo (b.map η ▷ a.obj K ≫ (squareTensor s K).hom.app R))

include c hu in
/-- Duality descends along a square that keeps universal arrows. -/
theorem exists_isUniversalArrowTo_of_square {P P' Q : Y} [ExactPairing P' P] {N N' : T}
    {η : P ⟶ q.obj N} (hη : q.IsUniversalArrowTo η) {η' : P' ⊗ Q ⟶ q.obj N'}
    (hη' : q.IsUniversalArrowTo η') {A : W} {E : Z} {θ : w.obj A ⊗ p.obj N ⟶ E}
    (hθ : ∀ B, Function.Bijective fun φ : B ⟶ A => w.map φ ▷ p.obj N ≫ θ)
    (hQ : ∀ {M : V} {θ : f.obj A ⟶ M}, (∀ B, Function.Bijective fun φ : B ⟶ A => f.map φ ≫ θ) →
      ∃ ζ : M ⊗ b.obj Q ⟶ f.obj A, f.IsUniversalArrowTo ζ) :
    ∃ ζ : E ⊗ p.obj N' ⟶ w.obj A, w.IsUniversalArrowTo ζ := by
  let _ := Functor.Monoidal.mapExactPairing b P' P
  let u (K : Z) := b.map η ▷ a.obj K ≫ (squareTensor s K).hom.app N
  have hu' {K K' : Z} (κ : K ⟶ K') :
      b.obj P ◁ a.map κ ≫ u K' = u K ≫ a.map (p.obj N ◁ κ) := by
    simp only [u, squareTensor_hom_app, Category.assoc]
    rw [whisker_exchange_assoc, whisker_exchange_assoc]
    exact congrArg (_ ≫ _ ≫ ·) (μ_natural_right (F := a) _ κ)
  let L (B : W) := tensorLeftHomEquiv (a.obj (w.obj B)) (b.obj P') (b.obj P) (a.obj E)
  let t (B : W) (x : w.obj B ⊗ p.obj N ⟶ E) := u (w.obj B) ≫ a.map ((β_ _ _).hom ≫ x)
  have ht (B : W) (φ : B ⟶ A) : L B (t B (w.map φ ▷ p.obj N ≫ θ)) =
      a.map (w.map φ) ≫ L A (t A θ) := by
    refine (L B).symm.injective ?_
    rw [Equiv.symm_apply_apply, tensorLeftHomEquiv_symm_naturality, Equiv.symm_apply_apply]
    dsimp only [t]
    rw [← BraidedCategory.braiding_naturality_right_assoc, a.map_comp, reassoc_of% hu']
  obtain ⟨ζ, hζ⟩ := hQ fun B => (congrArg Function.Bijective (funext fun φ =>
    (congrArg (c.inv.app B ≫ ·) (ht B φ)).trans (c.inv.naturality_assoc φ _).symm)).mp
      ((c.app B).homFromEquiv.bijective.comp ((L B).bijective.comp (((hu (w.obj B) hη E).comp
        (β_ (p.obj N) (w.obj B)).symm.homFromEquiv.bijective).comp (hθ B))))
  let i : b.obj (P' ⊗ Q) ⊗ a.obj E ≅ (b.obj P' ⊗ a.obj E) ⊗ b.obj Q :=
    whiskerRightIso (Functor.Monoidal.μIso b P' Q).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (β_ _ _) ≪≫ (α_ _ _ _).symm
  have hσ := hu E hη'
  obtain ⟨ξ, hξ⟩ := (hσ (w.obj A)).surjective (i.hom ≫ ζ ≫ c.inv.app A)
  refine ⟨(β_ _ _).hom ≫ ξ, (Functor.IsUniversalArrowTo.precomp_iff _ ξ).2
    ((Functor.IsUniversalArrowTo.comp_iff hσ ξ).1 ?_)⟩
  exact (congrArg (w ⋙ a).IsUniversalArrowTo hξ).mpr
    ((Functor.IsUniversalArrowTo.precomp_iff i.hom _).2
      ((Functor.IsUniversalArrowTo.comp_iso_iff c.symm ζ).2 hζ))

end Square

variable {A B B' : Type*} [Category* A] [Category* B] [Category* B'] [MonoidalCategory B]
  [MonoidalCategory B'] {p : A ⥤ B} {p' : A ⥤ B'} (J : B' ⥤ B) [J.Monoidal] [J.IsEquivalence]
  (c : p' ⋙ J ≅ p)

include c in
/-- Duality is carried along an equivalence. -/
theorem exists_isUniversalArrowTo_of_isEquivalence {Q : B} {Q' : B'} (e : J.obj Q' ≅ Q) {x : A}
    {M : B'} {θ : p'.obj x ⟶ M} (hθ : ∀ y, Function.Bijective fun φ : y ⟶ x => p'.map φ ≫ θ)
    (h : ∀ {M : B} {θ : p.obj x ⟶ M}, (∀ y, Function.Bijective fun φ : y ⟶ x => p.map φ ≫ θ) →
      ∃ ζ : M ⊗ Q ⟶ p.obj x, p.IsUniversalArrowTo ζ) :
    ∃ ζ : M ⊗ Q' ⟶ p'.obj x, p'.IsUniversalArrowTo ζ := by
  have hJ {X Y : B'} := (Functor.FullyFaithful.ofFullyFaithful J).map_bijective X Y
  obtain ⟨ζ, hζ⟩ := h (θ := c.inv.app x ≫ J.map θ) fun y => by
    refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
      ((c.app y).homFromEquiv.bijective.comp (hJ.comp (hθ y)))
    have hn := c.inv.naturality φ
    dsimp at hn
    simp [reassoc_of% hn]
  obtain ⟨ξ, hξ⟩ := hJ.surjective
    ((Functor.Monoidal.μIso J M Q').inv ≫ J.obj M ◁ e.hom ≫ ζ ≫ c.inv.app x)
  refine ⟨ξ, (Functor.IsUniversalArrowTo.map_equivalence_iff (K := J) (U := 𝟭 A)
    (c ≪≫ p.leftUnitor.symm) ξ).1 ?_⟩
  let i := (Functor.Monoidal.μIso J M Q').symm ≪≫ whiskerLeftIso (J.obj M) e
  have hi : J.map ξ ≫ (c ≪≫ p.leftUnitor.symm).hom.app x = i.hom ≫ ζ := by
    simp [hξ, i]
  exact hi ▸ (Functor.IsUniversalArrowTo.precomp_iff i.hom ζ).2 hζ

end SatakeTheory.CoarseFunctor.Vanishing
