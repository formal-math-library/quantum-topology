import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# Couniversal arrows in squares of functors

Consider a square of functors that commutes up to isomorphism, with a left adjoint `A`.  If objects
that detect isomorphisms have universal arrows to the first functor and `A` keeps these, then
couniversal arrows of the opposite side stay couniversal, and all universal arrows are kept.

## Main results

* `SatakeTheory.CoarseFunctor.bijective_map_comp_of_detects`: couniversal arrows.
* `SatakeTheory.CoarseFunctor.isUniversalArrowTo_map_comp_of_detects`: universal arrows.
-/

open CategoryTheory

namespace SatakeTheory.CoarseFunctor

variable {B C D E : Type*} [Category* B] [Category* C] [Category* D] [Category* E] {p : B ⥤ C}
  {A : C ⥤ E} {b : B ⥤ D} {G : D ⥤ E} (α : p ⋙ A ≅ b ⋙ G) [A.IsLeftAdjoint] {ι : Type*}
  {S : ι → C}
  (hS : ∀ {M N : C} (f : M ⟶ N), (∀ i, Function.Bijective fun g : S i ⟶ M => g ≫ f) → IsIso f)
  (h : ∀ i, ∃ (M : B) (η : S i ⟶ p.obj M), p.IsUniversalArrowTo η ∧
    G.IsUniversalArrowTo (A.map η ≫ α.hom.app M))

include hS h

/-- **Couniversal arrows** are kept if universal arrows from detecting objects are. -/
theorem bijective_map_comp_of_detects {R : B} {Y : D} {κ : b.obj R ⟶ Y}
    (hκ : ∀ M, Function.Bijective fun g : M ⟶ R => b.map g ≫ κ) (N : C) :
    Function.Bijective fun f : N ⟶ p.obj R => A.map f ≫ α.hom.app R ≫ G.map κ := by
  let adj := Adjunction.ofIsLeftAdjoint A
  let ξ : p.obj R ⟶ A.rightAdjoint.obj (G.obj Y) := adj.homEquiv _ _ (α.hom.app R ≫ G.map κ)
  have h₁ (N : C) (f : N ⟶ p.obj R) :
      A.map f ≫ α.hom.app R ≫ G.map κ = (adj.homEquiv N (G.obj Y)).symm (f ≫ ξ) := by
    rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
  have : IsIso ξ := hS ξ fun i => by
    obtain ⟨M, η, hη, hη'⟩ := h i
    refine (Function.Bijective.of_comp_iff' (adj.homEquiv (S i) (G.obj Y)).symm.bijective _).1
      ((Function.Bijective.of_comp_iff _ (hη R)).1 ?_)
    refine (congrArg Function.Bijective (funext fun g => ?_)).mp ((hη' Y).comp (hκ M))
    have h₂ := α.hom.naturality g
    dsimp at h₂
    refine Eq.trans ?_ (h₁ _ (η ≫ p.map g))
    simp [reassoc_of% h₂]
  refine (congrArg Function.Bijective (funext fun f => (h₁ N f).symm)).mp
    ((adj.homEquiv N (G.obj Y)).symm.bijective.comp ((asIso ξ).homToEquiv (Z := N)).bijective)

/-- **Universal arrows** are kept if those from detecting objects are. -/
theorem isUniversalArrowTo_map_comp_of_detects [b.IsLeftAdjoint] {N : C} {M : B}
    {η : N ⟶ p.obj M} (hη : p.IsUniversalArrowTo η) :
    G.IsUniversalArrowTo (A.map η ≫ α.hom.app M) := by
  intro Y
  let adj := Adjunction.ofIsLeftAdjoint b
  have hκ (M) : Function.Bijective
      fun g : M ⟶ b.rightAdjoint.obj Y => b.map g ≫ adj.counit.app Y :=
    (congrArg Function.Bijective (funext fun g => adj.homEquiv_counit _ _ _)).mp
      (adj.homEquiv M Y).symm.bijective
  refine (Function.Bijective.of_comp_iff _ (hκ M)).1 ?_
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp
    ((bijective_map_comp_of_detects α hS h hκ N).comp (hη _))
  have h₂ := α.hom.naturality g
  dsimp at h₂
  simp [reassoc_of% h₂]

end SatakeTheory.CoarseFunctor
