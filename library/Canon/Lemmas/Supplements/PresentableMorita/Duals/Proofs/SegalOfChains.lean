import Canon.Lemmas.Checks.InfinityCat.Proofs.ClassifyingEquivalence
import Canon.Lemmas.InfinityCat.LeftModuleFamily.StepTrivialFibration
import Canon.Lemmas.Supplements.LiftedAlgebras.Proofs.CartesianSquares
import Canon.Lemmas.Supplements.PresentableMorita.Duals.SegalFamily

/-!
# The Segal condition of a simplicial infinity-category and its spaces of chains

A simplicial infinity-category satisfies the Segal condition if its spaces of chains do and the
maps to the parts of a simplex are isofibrations.

## Main results

* `Supplements.isSegalFamily_of_isSegalSpace_chains`
* `Supplements.IsSegalFamily.of_iso`: isomorphisms keep the Segal condition.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat InfinityCat

noncomputable section

namespace Supplements

/-- The comparison with a strict pullback along an isofibration is an equivalence if the spaces of
chains form homotopy pullbacks. -/
theorem isEquivalence_lift_of_isHomotopyPullback {W X Y Z : SSet.{u}} [SSet.Quasicategory W]
    [SSet.Quasicategory Y] {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (w : a ≫ f = b ≫ g)
    (hf : IsIsofibration f) (h : ∀ j : SimplexCategory, IsHomotopyPullback
      (coreMap ((ihom (SSet.stdSimplex.{u}.obj j)).map a))
      (coreMap ((ihom (SSet.stdSimplex.{u}.obj j)).map b))
      (coreMap ((ihom (SSet.stdSimplex.{u}.obj j)).map f))
      (coreMap ((ihom (SSet.stdSimplex.{u}.obj j)).map g))) :
    IsEquivalence (pullback.lift a b w) := by
  have hP := IsPullback.of_hasPullback f g
  have := (hf.of_isPullback hP).1
  refine (isEquivalence_iff_isWeakEquivalence_classifyingSegalSpace_map _).2 fun K => ?_
  have e (j : SimplexCategory) : IsWeakEquivalence
      (coreMap ((ihom (SSet.stdSimplex.{u}.obj j)).map (pullback.lift a b w))) := by
    let A := SSet.stdSimplex.{u}.obj j
    refine ((isHomotopyPullback_iff_of_isWeakEquivalence_right _ (coreMap ((ihom A).map b)) _
      (isWeakEquivalence_id _)).1 ((isHomotopyPullback_paste_iff
        ((IsCartesianSquare.of_isPullback hP hf).isHomotopyPullback A) ?_).2 ?_)).2
    · rw [Category.comp_id, ← coreMap_comp, ← Functor.map_comp, pullback.lift_snd]
    · rw [Category.id_comp, ← coreMap_comp, ← Functor.map_comp, pullback.lift_fst]
      exact h j
  exact e (K.unop 0)

/-- Two maps that are together an isofibration, up to isomorphisms. -/
theorem isIsofibration_lift_of_iso {X Y X' Y' : SSet.{u}} (e : X ≅ X') (e₀ : Y ≅ Y') {a b : X ⟶ Y}
    {a' b' : X' ⟶ Y'} (ha : a ≫ e₀.hom = e.hom ≫ a') (hb : b ≫ e₀.hom = e.hom ≫ b')
    (h : IsIsofibration (lift a b)) : IsIsofibration (lift a' b') := by
  obtain ⟨_, _, -⟩ := id h
  have : SSet.Quasicategory X' := quasicategory_of_iso e
  have w : lift a' b' = e.inv ≫ lift a b ≫ (e₀.hom ⊗ₘ e₀.hom) := by
    rw [lift_map, ha, hb, ← comp_lift, e.inv_hom_id_assoc]
  rw [w]
  exact (isIsofibration_isoMap _).trans (h.trans (isIsofibration_isoMap _))

/-- Comparisons with isomorphic pullbacks are isomorphic. -/
def arrowMkLiftIso {C : Type*} [Category* C] [HasPullbacks C] {W X Y Z W' X' Y' Z' : C} {a : W ⟶ X}
    {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} {a' : W' ⟶ X'} {b' : W' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (w : a ≫ f = b ≫ g) (w' : a' ≫ f' = b' ≫ g') (e : W ≅ W') (e₁ : X ≅ X') (e₂ : Y ≅ Y')
    (e₀ : Z ≅ Z') (ha : a ≫ e₁.hom = e.hom ≫ a') (hb : b ≫ e₂.hom = e.hom ≫ b')
    (hf : f ≫ e₀.hom = e₁.hom ≫ f') (hg : g ≫ e₀.hom = e₂.hom ≫ g') :
    Arrow.mk (pullback.lift a b w) ≅ Arrow.mk (pullback.lift a' b' w') :=
  have sq : e.hom ≫ pullback.lift a' b' w' =
      pullback.lift a b w ≫ pullback.map f g f' g' e₁.hom e₂.hom e₀.hom hf hg := by
    ext : 1
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
        pullback.lift_fst_assoc, ha]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd,
        pullback.lift_snd_assoc, hb]
  Arrow.isoMk e (asIso (pullback.map f g f' g' e₁.hom e₂.hom e₀.hom hf hg)) sq

variable {Φ Ψ : SimplicialObject SSet.{u}}

/-- A simplicial infinity-category satisfies the Segal condition if its spaces of chains do and the
maps to the parts of a simplex are isofibrations. -/
theorem isSegalFamily_of_isSegalSpace_chains (hΦ : ∀ k : ℕ, SSet.Quasicategory (Φ _⦋k⦌))
    (h₀ : IsIsofibration (segalFamilyEnds Φ))
    (h₁ : ∀ i : ℕ, IsIsofibration (Φ.map (SimplexCategory.const ⦋0⦌ ⦋i⦌ (Fin.last i)).op))
    (h₂ : ∀ i j : ℕ, IsIsofibration (pullback.lift _ _ (map_subinterval_comp_map_const Φ i j)))
    (h : ∀ l, IsSegalSpace (chains Φ ⋙ (evaluation _ _).obj l)) : IsSegalFamily Φ :=
  ⟨h₀, fun i j =>
    have := hΦ j
    have := hΦ (i + j)
    rlp_monomorphisms_of_isIsofibration (h₂ i j)
      (isEquivalence_lift_of_isHomotopyPullback _ (h₁ i) fun l => (h (op l)).2 i j)⟩

/-- The Segal condition does not change under isomorphisms. -/
theorem IsSegalFamily.of_iso (e : Φ ≅ Ψ) (h : IsSegalFamily Φ) : IsSegalFamily Ψ :=
  ⟨isIsofibration_lift_of_iso (e.app (op ⦋1⦌)) (e.app (op ⦋0⦌)) (e.hom.naturality _)
    (e.hom.naturality _) h.isIsofibration_ends, fun i j => (MorphismProperty.arrow_mk_iso_iff _
      (arrowMkLiftIso _ _ (e.app (op ⦋i + j⦌)) (e.app (op ⦋i⦌)) (e.app (op ⦋j⦌))
        (e.app (op ⦋0⦌)) (e.hom.naturality _) (e.hom.naturality _) (e.hom.naturality _)
          (e.hom.naturality _))).1 (h.rlp_faces i j)⟩

end Supplements

end
