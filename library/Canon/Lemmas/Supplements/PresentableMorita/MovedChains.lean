/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.PresentableMorita.FibreChains

/-!
# Moving chains of an infinity-category into the fibres of a fibration

Let `w` be a coCartesian fibration over `V`, and let the objects of an infinity-category `C` move
over a family `S` of points of `V`: a map from `S` times `C` over `V` that takes invertible edges of
`C` to coCartesian ones.  Then the chains of `C` move in the same way, and give chains in the fibres
of `w`.

## Main definitions

* `Supplements.movedDiagrams`: moving diagrams.
* `Supplements.movedChains`: moving chains.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat
  InfinityCat
open MonoidalClosed (curry uncurry curry_natural_left curry_natural_right uncurry_natural_left
  uncurry_natural_right)

noncomputable section

namespace Supplements

variable {V W S S' C C' : SSet.{u}} {w : W ⟶ V} {p : S ⟶ V} {p' : S' ⟶ V} (K : SSet.{u})
  {K' : SSet.{u}}

/-- The diagrams in `C`, moved along `S`. -/
def movedDiagrams (σ : S ⊗ C ⟶ W) : S ⊗ (ihom K).obj C ⟶ (ihom K).obj W :=
  curry (lift (snd _ _ ≫ fst _ _) (uncurry (snd _ _)) ≫ σ)

variable {K} in
/-- Moving the restriction of a diagram. -/
theorem movedDiagrams_pre (f : K' ⟶ K) (σ : S ⊗ C ⟶ W) :
    movedDiagrams K σ ≫ (MonoidalClosed.pre f).app W =
      S ◁ (MonoidalClosed.pre f).app C ≫ movedDiagrams K' σ := by
  rw [movedDiagrams, movedDiagrams, MonoidalClosed.curry_pre_app, ← curry_natural_left,
    comp_lift_assoc, comp_lift_assoc, ← uncurry_natural_left, whiskerLeft_snd,
    MonoidalClosed.uncurry_pre_app, whiskerRight_snd_assoc, whiskerLeft_snd_assoc, whiskerLeft_fst]

/-- Moving diagrams is natural. -/
theorem movedDiagrams_natural {σ : S ⊗ C ⟶ W} {σ' : S' ⊗ C' ⟶ W} (s : S' ⟶ S) (c : C ⟶ C')
    (h : S' ◁ c ≫ σ' = s ▷ C ≫ σ) :
    S' ◁ (ihom K).map c ≫ movedDiagrams K σ' = s ▷ (ihom K).obj C ≫ movedDiagrams K σ := by
  rw [movedDiagrams, movedDiagrams, ← curry_natural_left, ← curry_natural_left, comp_lift_assoc,
    comp_lift_assoc, ← uncurry_natural_left, ← uncurry_natural_left, whiskerRight_snd,
    whiskerLeft_snd, uncurry_natural_right, whiskerLeft_snd_assoc, whiskerLeft_snd_assoc,
    whiskerRight_fst, whiskerLeft_fst, ← lift_whiskerLeft_assoc, h, lift_whiskerRight_assoc,
    Category.assoc]

/-- The members of a moved diagram. -/
theorem movedDiagrams_evalAt (σ : S ⊗ C ⟶ W) (k : K _⦋0⦌) :
    movedDiagrams K σ ≫ SSet.evalAt W k = S ◁ SSet.evalAt C k ≫ σ := by
  have h {X Y : SSet.{u}} (f : X ⟶ (ihom K).obj Y) :
      f ≫ SSet.evalAt Y k = lift (SSet.const k) (𝟙 _) ≫ uncurry f := by
    rw [SSet.evalAt, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id,
      MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp]
  rw [h, movedDiagrams, MonoidalClosed.uncurry_curry, comp_lift_assoc, lift_snd_assoc,
    Category.id_comp, ← h]
  exact congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

/-- Diagrams at one point of `S`. -/
theorem const_movedDiagrams (σ : S ⊗ C ⟶ W) (s : S _⦋0⦌) :
    lift (SSet.const s) (𝟙 _) ≫ movedDiagrams K σ =
      (ihom K).map (lift (SSet.const s) (𝟙 _) ≫ σ) := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [movedDiagrams, ← curry_natural_left, MonoidalClosed.uncurry_curry, comp_lift_assoc,
    ← uncurry_natural_left, lift_snd, whiskerLeft_snd_assoc, lift_fst, SSet.comp_const,
    ← Category.id_comp ((ihom K).map _), uncurry_natural_right, comp_lift_assoc, Category.comp_id,
    SSet.comp_const]

/-- Moved diagrams lie over constant diagrams of points. -/
theorem movedDiagrams_comp {σ : S ⊗ C ⟶ W} (hσ : σ ≫ w = fst _ _ ≫ p) :
    movedDiagrams K σ ≫ (ihom K).map w = (fst _ _ ≫ p) ≫ curry (snd K V) := by
  rw [movedDiagrams, ← curry_natural_right, ← curry_natural_left, Category.assoc, hσ,
    lift_fst_assoc, whiskerLeft_snd, Category.assoc]

variable {K}

/-- Invertible transformations of diagrams move to transformations with coCartesian members. -/
theorem range_movedDiagrams_le {σ : S ⊗ C ⟶ W} (hc : ∀ (s : S _⦋1⦌) (x : C _⦋1⦌),
    InfinityCat.IsInvertibleEdge (SSet.Edge.mk' x) → IsCoCartesianEdge w (σ.app _ (s, x))) :
    SSet.Subcomplex.range (S ◁ (core ((ihom K).obj C)).ι ≫ movedDiagrams K σ) ≤
      leftDiagrams w K := by
  rintro n _ ⟨⟨s, x⟩, rfl⟩
  refine mem_leftDiagrams.2 fun i e => ?_
  have h := hc (S.map e.op s) _ (isInvertibleEdge_of_edge_eq
    (NatTrans.naturality_apply (SSet.evalAt C i) e.op x.1) ((x.2 e).map (SSet.evalAt C i)))
  refine (congrArg (IsCoCartesianEdge w) ?_).mp h
  let y : (S ⊗ (ihom K).obj C : SSet.{u}).obj n := (s, x.1)
  have hy : (SSet.evalAt W i).app n ((movedDiagrams K σ).app n y) =
      σ.app n ((S ◁ SSet.evalAt C i).app n y) := by
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, movedDiagrams_evalAt]
  exact (NatTrans.naturality_apply σ e.op _).trans (congrArg (W.map e.op) hy.symm)

section Chains

variable (σ : S ⊗ C ⟶ W) (hσ : σ ≫ w = fst _ _ ≫ p) (hc : ∀ (s : S _⦋1⦌) (x : C _⦋1⦌),
  InfinityCat.IsInvertibleEdge (SSet.Edge.mk' x) → IsCoCartesianEdge w (σ.app _ (s, x)))
  (l : SimplexCategory)

/-- The chains of `C`, moved along `S`. -/
def movedChains : S ⊗ (core ((ihom (SSet.stdSimplex.{u}.obj l)).obj C) : SSet.{u}) ⟶
    fibreChains w l :=
  (isPullback_fibreChains w l).lift (SSet.Subcomplex.lift _ (range_movedDiagrams_le hc))
    (fst _ _ ≫ p) ((congrArg (S ◁ (core _).ι ≫ ·) (movedDiagrams_comp _ hσ)).trans rfl)

/-- Moved chains are moved diagrams. -/
theorem movedChains_ι : movedChains σ hσ hc l ≫ (fibreChains w l).ι =
    lift (S ◁ (core _).ι ≫ movedDiagrams _ σ) (fst _ _ ≫ p) :=
  CartesianMonoidalCategory.hom_ext _ _
    (((Category.assoc _ _ _).trans (congrArg (· ≫ (leftDiagrams w _).ι)
      ((isPullback_fibreChains w l).lift_fst _ _ _))).trans (lift_fst _ _).symm)
    ((Category.assoc _ _ _).trans (((isPullback_fibreChains w l).lift_snd _ _ _).trans
      (lift_snd _ _).symm))

/-- Moved chains lie over their points. -/
theorem movedChains_proj :
    movedChains σ hσ hc l ≫ (fibreChains w l).ι ≫ snd _ _ = fst _ _ ≫ p :=
  (isPullback_fibreChains w l).lift_snd _ _ _

/-- Moving chains is natural. -/
theorem movedChains_natural {σ' : S' ⊗ C' ⟶ W} (hσ' : σ' ≫ w = fst _ _ ≫ p')
    (hc' : ∀ (s : S' _⦋1⦌) (x : C' _⦋1⦌), InfinityCat.IsInvertibleEdge (SSet.Edge.mk' x) →
      IsCoCartesianEdge w (σ'.app _ (s, x))) {s : S' ⟶ S} (hs : s ≫ p = p') {c : C ⟶ C'}
    (h : S' ◁ c ≫ σ' = s ▷ C ≫ σ) {l l' : SimplexCategory} (f : l' ⟶ l) :
    S' ◁ (coreMap ((ihom (SSet.stdSimplex.{u}.obj l)).map c) ≫
        coreMap ((MonoidalClosed.pre (SSet.stdSimplex.{u}.map f)).app C')) ≫
      movedChains σ' hσ' hc' l' =
        s ▷ _ ≫ movedChains σ hσ hc l ≫ SSet.Subcomplex.lift _ (range_fibreChains_le w f) := by
  rw [← cancel_mono (fibreChains w l').ι]
  simp only [Category.assoc, SSet.Subcomplex.lift_ι]
  rw [movedChains_ι, ← Category.assoc (movedChains σ hσ hc l), movedChains_ι]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, lift_fst, whiskerRight_fst, lift_fst_assoc]
    rw [movedDiagrams_pre, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, coreMap_ι,
      coreMap_ι_assoc, NatTrans.naturality, MonoidalCategory.whiskerLeft_comp_assoc,
      MonoidalCategory.whiskerLeft_comp_assoc, movedDiagrams_natural _ s c h,
      whisker_exchange_assoc, whisker_exchange_assoc]
  · simp only [Category.assoc, lift_snd, whiskerRight_snd, whiskerLeft_fst_assoc,
      whiskerRight_fst_assoc, hs]

end Chains

end Supplements

end
