import Canon.Lemmas.MicrolocalSheaf.Derived.ImageIdentities
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SupportPlus
import Mathlib.CategoryTheory.Adjunction.Triple

/-!
# The triangle of a closed subset and its complement

The derived direct image along an open embedding is fully faithful.  So the derived sections of an
object supported in a closed subset, the object and the direct image of its restriction to the
complement form a distinguished triangle.
-/

universe w w' u

open CategoryTheory TopologicalSpace Topology Pretriangulated TopCat.Sheaf TopCat.Sheaf.Microlocal
open Limits hiding pullback

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable {R : Type u} [Ring R] {X Y : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]

/-- The derived direct image along an open embedding is fully faithful. -/
theorem isIso_counit_of_isOpenEmbedding {j : X ⟶ Y} (hj : IsOpenEmbedding j) :
    IsIso (directImageAdjunction R j).counit := by
  let adj : (extendByZero hj).mapDerivedPlus ⊣ inverseImagePlus R j :=
    (extendByZeroAdjunction (R := R) hj).derivedPlus.ofNatIsoRight
      (Functor.rightDerivedPlusIsoOfExact _)
  have := isIso_extendByZeroUnit (R := R) hj
  have : PreservesFiniteLimits (extendByZero (R := R) hj ⋙ pullback (ModuleCat.{u} R) j) :=
    comp_preservesFiniteLimits _ _
  have : PreservesFiniteColimits (extendByZero (R := R) hj ⋙ pullback (ModuleCat.{u} R) j) :=
    comp_preservesFiniteColimits _ _
  exact (Adjunction.Triple.mk adj (directImageAdjunction R j)).isIso_unit_iff_isIso_counit.1
    (adj.isIso_unit_of_iso ((Functor.mapDerivedPlusComp _ _).symm ≪≫
      NatIso.mapDerivedPlus (asIso (extendByZeroAdjunction (R := R) hj).unit).symm ≪≫
        Functor.mapDerivedPlusId _))

variable [HasDerivedCategory.{w'} (ModuleCat.{u} R)] (C : Closeds X)

/-- A map from an object supported in a closed subset factors uniquely through the derived sections
supported there. -/
theorem bijective_comp_supportPlusMap {A : DPlus R X} (hA : HasStalksInPlus (C : Set X) A)
    (E : DPlus R X) : Function.Bijective fun g : A ⟶ (supportPlus R C).obj E =>
      g ≫ (supportPlusMap R C).app E := by
  have := isIso_cutClosedPlusMap C hA
  have h (g : A ⟶ (supportPlus R C).obj E) : g ≫ (supportPlusMap R C).app E =
      (cutClosedPlusMap R C).app A ≫ ((supportPlusAdjunction C).homEquiv A E).symm g := by
    have h₁ := (cutClosedPlusMap R C).naturality g
    dsimp at h₁
    rw [Adjunction.homEquiv_counit, ← reassoc_of% h₁, supportPlusMap, conjugateEquiv_apply_app]
    simp
  simp only [h]
  exact (Iso.homFromEquiv (asIso ((cutClosedPlusMap R C).app A)).symm).bijective.comp
    ((supportPlusAdjunction C).homEquiv A E).symm.bijective

/-- The derived sections supported in a closed subset are supported there. -/
theorem hasStalksIn_supportPlus (E : DPlus R X) :
    HasStalksInPlus (C : Set X) ((supportPlus R C).obj E) := fun x hx => by
  let S := (supportPlus R C).obj E
  have hz : IsZero ((cutClosedPlus R C).obj ((cutOpenPlus R C.compl).obj S)) :=
    (isZero_iff_stalkPlus _).2 fun y => by
      by_cases hy : y ∈ C
      · have := isIso_stalk_cutClosedPlusMap C hy ((cutOpenPlus R C.compl).obj S)
        exact IsZero.of_iso (hasStalksIn_cutOpenPlus C.compl S y (not_not_intro hy))
          (asIso ((stalkPlus R y).map ((cutClosedPlusMap R C).app _))).symm
      · exact hasStalksIn_cutClosedPlus C _ y hy
  have h₀ : (cutOpenPlusMap R C.compl).app S = 0 :=
    ((supportPlusAdjunction C).homEquiv _ E).symm.injective (hz.eq_of_src _ _)
  have h₁ := isIso_stalk_cutOpenPlusMap (R := R) C.compl hx S
  rw [h₀, Functor.map_zero] at h₁
  exact ((isIsoZero_iff_source_target_isZero _ _).1 h₁).2

/-- An object is supported in a closed subset if and only if its restriction to the complement is
zero. -/
theorem isZero_restriction_iff {A : DPlus R X} :
    IsZero ((inverseImagePlus R C.compl.inclusion').obj A) ↔ HasStalksInPlus (C : Set X) A := by
  rw [isZero_iff_stalkPlus]
  exact ⟨fun h x hx => (h ⟨x, hx⟩).of_iso
      ((inverseImageStalkPlusIso (R := R) C.compl.inclusion' ⟨x, hx⟩).symm.app A),
    fun h x => (h x.1 x.2).of_iso ((inverseImageStalkPlusIso (R := R) C.compl.inclusion' x).app A)⟩

/-- A map from an object supported in a closed subset to a direct image from the complement is
zero. -/
theorem eq_zero_of_hasStalksIn {A : DPlus R X} (hA : HasStalksInPlus (C : Set X) A)
    {B : DPlus R ((Opens.toTopCat X).obj C.compl)}
    (f : A ⟶ (directImagePlus R C.compl.inclusion').obj B) : f = 0 :=
  ((directImageAdjunction R C.compl.inclusion').homEquiv A B).symm.injective
    (((isZero_restriction_iff C).2 hA).eq_of_src _ _)

/-- **The triangle of a closed subset and its complement**: the derived sections supported in the
closed subset, the object, and the direct image of the restriction to the complement. -/
theorem exists_triangle_supportPlusMap (E : DPlus R X) :
    ∃ δ, Triangle.mk ((supportPlusMap R C).app E)
      ((directImageAdjunction R C.compl.inclusion').unit.app E) δ ∈ distTriang (DPlus R X) := by
  let j := C.compl.inclusion'
  let adj := directImageAdjunction R j
  obtain ⟨K, k, δ, hT⟩ := distinguished_cocone_triangle₁ (adj.unit.app E)
  have hK : HasStalksInPlus (C : Set X) K := by
    refine (isZero_restriction_iff C).1 (Triangle.isZero₁_of_isIso₂ _
      ((inverseImagePlus R j).map_distinguished _ hT) ?_)
    have : IsIso adj.counit := isIso_counit_of_isOpenEmbedding C.compl.isOpenEmbedding
    have : (directImagePlus R j).Full := adj.full_R_of_isSplitMono_counit_app
    have : (directImagePlus R j).Faithful := adj.faithful_R_of_epi_counit_app
    exact inferInstanceAs (IsIso ((inverseImagePlus R j).map (adj.unit.app E)))
  obtain ⟨a, ha⟩ := (bijective_comp_supportPlusMap C hK E).2 k
  have hS := hasStalksIn_supportPlus C E
  obtain ⟨b, hb⟩ : ∃ b : (supportPlus R C).obj E ⟶ K, (supportPlusMap R C).app E = b ≫ k :=
    Triangle.coyoneda_exact₂ _ hT ((supportPlusMap R C).app E) (eq_zero_of_hasStalksIn C hS _)
  have hba : b ≫ a = 𝟙 _ := (bijective_comp_supportPlusMap C hS E).1
    ((Category.assoc _ _ _).trans ((congrArg (b ≫ ·) ha).trans (hb.symm.trans
      (Category.id_comp _).symm)))
  have hab : a ≫ b = 𝟙 K := by
    have h₁ : (a ≫ b - 𝟙 K) ≫ k = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, sub_eq_zero, Category.id_comp]
      exact (congrArg (a ≫ ·) hb.symm).trans ha
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ _ hT ((shiftFunctor _ (1 : ℤ)).map (a ≫ b - 𝟙 K))
      (((shiftFunctor _ (1 : ℤ)).map_comp _ _).symm.trans
        ((congrArg (shiftFunctor _ (1 : ℤ)).map h₁).trans (Functor.map_zero _ _ _)))
    have hK' : HasStalksInPlus (C : Set X) (K⟦(1 : ℤ)⟧) := fun x hx =>
      (Functor.map_isZero (shiftFunctor _ (1 : ℤ)) (hK x hx)).of_iso
        (((stalkPlus R x).commShiftIso (1 : ℤ)).app K)
    exact sub_eq_zero.1 ((shiftFunctor _ (1 : ℤ)).map_injective
      (hg.trans ((congrArg (· ≫ _) (eq_zero_of_hasStalksIn C hK' g)).trans
        (zero_comp.trans (Functor.map_zero _ _ _).symm))))
  refine ⟨δ ≫ (shiftFunctor _ (1 : ℤ)).map a, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ ⟨b, a, hba, hab⟩ (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)⟩
  · exact (Category.comp_id _).trans hb
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (congrArg (δ ≫ ·) (((shiftFunctor _ (1 : ℤ)).map_comp _ _).symm.trans ((congrArg
      (shiftFunctor _ (1 : ℤ)).map hab).trans (CategoryTheory.Functor.map_id _ _)))).trans
        (Category.comp_id _)

end StatementNotions.WebsterWilliamson
