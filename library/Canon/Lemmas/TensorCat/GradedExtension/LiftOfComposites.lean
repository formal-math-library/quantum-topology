/-
A lift to the Brauer–Picard categorical group from composites.
-/
import Canon.Lemmas.CategoricalGroup.Obstruction
import Canon.Lemmas.TensorCat.Dual.AssociatorNaturality
import Canon.Lemmas.TensorCat.GradedExtension.CompositeFamily
import Canon.Lemmas.TensorCat.InducedFunctorComp
import Canon.Lemmas.TensorCat.Picard.EquivalenceProduct
import Canon.TensorCat.Picard.BrauerPicard

/-!
# Lifts from composites

Presentations of invertible bimodule categories indexed by a group as composites of one another,
with associativity isomorphisms between the two bracketings, name a lift to the Brauer–Picard
categorical group.

* `TensorCat.BrauerPicardPresentation.liftOfComposites`, with
  `TensorCat.BrauerPicardPresentation.isInduced_liftOfComposites`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory IsCategoricalGroup

open scoped MonoidalLeftAction MonoidalRightAction

universe w v₁ u₁

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] [IsCategoricalGroup P]

namespace BrauerPicardPresentation

variable (S : BrauerPicardPresentation k C P) (x : G → P)

/-- The bimodule category named by `x g`. -/
abbrev namedBimod (g : G) : FinBimodCat k C C := (brauerPicardClass k C).toBimod (S.obj (x g))

variable (t : ∀ {g h m : G}, g * h = m →
  FinBimodCat.Composite (S.namedBimod x g) (S.namedBimod x h) (S.namedBimod x m))

omit [IsCategoricalGroup P] in
theorem exists_hom_isInduced (g h : G) : ∃ f : x g ⊗ x h ⟶ x (g * h),
    (S.tensor (x g) (x h)).IsInduced (t rfl) (𝟙 _) (𝟙 _) (S.map f) := by
  obtain ⟨H, hH, hHe⟩ := (S.tensor (x g) (x h)).exists_isInduced_isEquivalence (t rfl) (𝟙 _)
    (𝟙 _) (inferInstanceAs (𝟭 _).IsEquivalence) (inferInstanceAs (𝟭 _).IsEquivalence)
  obtain ⟨f, ⟨e⟩⟩ := S.map_surjective H ⟨hHe, hHe⟩
  exact ⟨f, IsInducedFunctor.of_iso e.symm hH⟩

/-- The isomorphism `x g ⊗ x h ≅ x (g h)` named by the composite. -/
def compositeTensorator (g h : G) : x g ⊗ x h ≅ x (g * h) :=
  asIso (S.exists_hom_isInduced x t g h).choose

theorem isInduced_compositeTensorator {g h m : G} (p : g * h = m) :
    (S.tensor (x g) (x h)).IsInduced (t p) (𝟙 _) (𝟙 _)
      (S.map (compTo (S.compositeTensorator x t) p)) := by
  subst p
  rw [compTo_rfl]
  exact (S.exists_hom_isInduced x t g h).choose_spec

variable (a : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
  (q' : g * hl = m), BimodClass.AssocIso (t p) (t p') (t q) (t q'))

include a in
theorem discrepancy_compositeTensorator (g h l : G) :
    discrepancy (S.compositeTensorator x t) g h l = 1 := by
  let φ := S.compositeTensorator x t
  have hφ : ∀ {g h m : G} (p : g * h = m),
      (S.tensor (x g) (x h)).IsInduced (t p) (𝟙 _) (𝟙 _) (S.map (compTo φ p)) :=
    fun p => S.isInduced_compositeTensorator x t p
  have hassoc : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
      (q' : g * hl = m), (α_ (x g) (x h) (x l)).hom ≫ x g ◁ compTo φ q ≫ compTo φ q' =
        compTo φ p ▷ x l ≫ compTo φ p' := by
    intro g h l gh hl m p q p' q'
    obtain ⟨i₁⟩ := S.map_id (x l)
    obtain ⟨i₂⟩ := S.map_id (x g)
    have h₁ : (S.tensor (x g ⊗ x h) (x l)).IsInduced (t p') (S.map (compTo φ p)) (𝟙 _)
        (S.map (compTo φ p ⊗ₘ 𝟙 (x l)) ≫ S.map (compTo φ p')) :=
      IsInducedFunctor.congr (t p').isBimoduleBalanced
        (Bicategory.rightUnitor (S.map (compTo φ p)))
        (Bicategory.rightUnitor (S.map (𝟙 (x l))) ≪≫ i₁)
        (IsInducedFunctor.comp (S.map_tensor (compTo φ p) (𝟙 (x l))) (hφ p'))
    have h₂ : (S.tensor (x g) (x h ⊗ x l)).IsInduced (t q') (𝟙 _) (S.map (compTo φ q))
        (S.map (𝟙 (x g) ⊗ₘ compTo φ q) ≫ S.map (compTo φ q')) :=
      IsInducedFunctor.congr (t q').isBimoduleBalanced
        (Bicategory.rightUnitor (S.map (𝟙 (x g))) ≪≫ i₂)
        (Bicategory.rightUnitor (S.map (compTo φ q)))
        (IsInducedFunctor.comp (S.map_tensor (𝟙 (x g)) (compTo φ q)) (hφ q'))
    have ha : FinBimodCat.Composite.IsAssociator (t p) (t p') (t q) (t q') (𝟙 _) :=
      ⟨(t p).isBimoduleBalanced, (t p').isBimoduleBalanced, (t q).isBimoduleBalanced,
        (t q').isBimoduleBalanced, _, (a p q p' q').isAssociatorIso⟩
    obtain ⟨e⟩ := FinBimodCat.Composite.IsAssociator.nonempty_iso_comp
      (S.map_associator (x g) (x h) (x l)) ha (hφ p) h₁ (hφ q) h₂
    obtain ⟨c₁⟩ := S.map_comp (compTo φ p ⊗ₘ 𝟙 (x l)) (compTo φ p')
    obtain ⟨c₂⟩ := S.map_comp (α_ (x g) (x h) (x l)).hom
      ((𝟙 (x g) ⊗ₘ compTo φ q) ≫ compTo φ q')
    obtain ⟨c₃⟩ := S.map_comp (𝟙 (x g) ⊗ₘ compTo φ q) (compTo φ q')
    have key : (α_ (x g) (x h) (x l)).hom ≫ (𝟙 (x g) ⊗ₘ compTo φ q) ≫ compTo φ q' =
        (compTo φ p ⊗ₘ 𝟙 (x l)) ≫ compTo φ p' :=
      S.map_injective ⟨c₂ ≪≫ Bicategory.whiskerLeftIso _ c₃ ≪≫ e.symm ≪≫
        Bicategory.rightUnitor _ ≪≫ c₁.symm⟩
    simpa using key
  refine discrepancy_eq φ rfl rfl rfl (mul_assoc g h l).symm ?_
  rw [unitAct_one, Category.comp_id]
  exact hassoc _ _ _ _

/-- The lift named by composites with associativity isomorphisms. -/
def liftOfComposites : MonoidalFunctor (Discrete G) P :=
  monoidalFunctorOf (S.compositeTensorator x t) (S.discrepancy_compositeTensorator x t a)

/-- The tensorators of the lift carry the products of the presentation to the composites. -/
theorem isInduced_liftOfComposites {g h m : G} (p : g * h = m) :
    (S.tensor ((S.liftOfComposites x t a).obj ⟨g⟩) ((S.liftOfComposites x t a).obj ⟨h⟩)).IsInduced
      (t p) (𝟙 _) (𝟙 _)
      (S.map ((Functor.Monoidal.μIso (S.liftOfComposites x t a).toFunctor ⟨g⟩ ⟨h⟩).hom ≫
        eqToHom (congrArg (fun j => (S.liftOfComposites x t a).obj ⟨j⟩) p))) :=
  S.isInduced_compositeTensorator x t p

end BrauerPicardPresentation

end TensorCat

end
