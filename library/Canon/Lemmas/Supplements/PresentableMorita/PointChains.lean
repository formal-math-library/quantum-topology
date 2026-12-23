/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.LiftSquares
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialModels
import Canon.Lemmas.Supplements.PresentableMorita.Basic
import Canon.Lemmas.Supplements.PresentableMorita.ExchangedChains

/-!
# Chains of points of algebras

A chain of composite algebras is a diagram of chains in `V`, by its values at the identity of `⟨1⟩`.
A chain of algebras with points is a diagram of chains with coCartesian members in `W`.  So the
points of a chain of algebras are the lifts of its diagram of chains.

## Main definitions and results

* `Supplements.chainValues`: the diagrams of chains.
* `Supplements.PointedMorita.pointValues`: the diagrams of chains of points.
* `Supplements.PointedMorita.keepsLifts_pointValues`: these are all lifts.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  InfinityCat
open MonoidalClosed (pre)
open InfinityFoundations (map_comp_evalAt)

noncomputable section

namespace Supplements

/-- The identity of `⟨1⟩`. -/
abbrev unitPoint : (gammaUnder.{u}.obj (op (1 : ℕ))) _⦋0⦌ :=
  nerveEquiv.symm (Under.mk (𝟙 _))

/-- The diagrams of chains in `X` that chains of composite algebras are. -/
def chainValues (X : SSet.{u}) (n : ℕ) (K : Fin (n + 1) → SimplexCategory) :
    ((gammaAmbient X n).obj (1 : ℕ)).obj (op K) ⟶
      (ihom (NDelta.over ((initFunctor n).obj K))).obj
        ((ihom (SSet.stdSimplex.obj (K (Fin.last n)))).obj X) :=
  (ihom _).map ((ihom _).map (fst _ (NDelta n) ≫ SSet.evalAt X unitPoint)) ≫ diagramSwap _ _ X

/-- The exchange of the chains of diagrams is natural. -/
theorem map_pre_comp_map_comp_diagramSwap {A A' T T' Q X : SSet.{u}} (s : A' ⟶ A) (t : T' ⟶ T)
    (f : Q ⟶ X) : ((ihom A).map ((pre t).app Q) ≫ (pre s).app ((ihom T').obj Q)) ≫
      (ihom A').map ((ihom T').map f) ≫ diagramSwap A' T' X =
        ((ihom A).map ((ihom T).map f) ≫ diagramSwap A T X) ≫ (ihom T).map ((pre s).app X) ≫
          (pre t).app ((ihom A').obj X) := by
  have h₁ := (pre s).naturality ((ihom T').map f)
  have h₂ := (pre t).naturality f
  have h₃ := (pre t).naturality ((pre s).app X)
  rw [Category.assoc, ← reassoc_of% h₁, pre_comp_diagramSwap, ← Category.assoc, ← (ihom A).map_comp,
    ← h₂, (ihom A).map_comp, Category.assoc, ← Category.assoc ((ihom A).map ((pre t).app X)),
    map_pre_comp_diagramSwap, Category.assoc, Category.assoc]
  exact congrArg (fun x => _ ≫ _ ≫ x) h₃.symm

/-- The diagrams of chains are natural. -/
theorem chainValues_naturality {X : SSet.{u}} {n : ℕ} {K K' : Fin (n + 1) → SimplexCategory}
    (g : K' ⟶ K) :
    ((gammaAmbient X n).obj (1 : ℕ)).map g.op ≫ chainValues X n K' =
      chainValues X n K ≫ (ihom _).map ((pre (SSet.stdSimplex.map (g (Fin.last n)))).app X) ≫
        (pre ((NDelta.overFunctor n).map ((initFunctor n).map g))).app _ :=
  map_pre_comp_map_comp_diagramSwap _ _ _

namespace PointedMorita

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} {n : ℕ} (P : PointedMorita q w n)
  (m : SegalGamma) (K : Fin (n + 1) → SimplexCategory)

/-- Maps to the chains of algebras with points. -/
theorem exists_comp_pointedι_iff {Z : SSet.{u}} (f : Z ⟶ ((gammaAmbient W n).obj m).obj (op K)) :
    (∃ g, g ≫ (P.pointedι.app m).app (op K) = f) ↔
      (∃ g, g ≫ (P.plainι.app m).app (op K) = f ≫ ((gammaAmbientMap w n).app m).app (op K)) ∧
      ∃ g, g ≫ (ihom _).map ((ihom _).map (leftDiagrams w _).ι) = f ≫ exchangeChains
        (SSet.stdSimplex.obj (K (Fin.last n))) (NDelta.over ((initFunctor n).obj K))
          (gammaUnder.{u}.obj (op m)) (NDelta n) W := by
  have := (P.isEmbedding_plainι m K).1
  have := (P.isEmbedding_pointedι m K).1
  rw [exists_comp_iff, (P.isEmbedding_pointedι m K).2, le_inf_iff, exists_comp_iff,
    ← range_comp_le_iff]
  exact and_congr_right fun _ => le_iInf_iff.trans
    (exists_comp_exchangeChains_iff (SSet.stdSimplex.obj (K (Fin.last n)))
      (NDelta.over ((initFunctor n).obj K)) (gammaUnder.{u}.obj (op m)) (NDelta n) w f).symm

/-- Chains of algebras with points are diagrams of chains with coCartesian members. -/
theorem exists_pointedChains : ∃ g : (P.pointed.obj m).obj (op K) ⟶
    (ihom (NDelta.over ((initFunctor n).obj K))).obj ((ihom (gammaUnder.{u}.obj (op m))).obj
      (leftDiagrams w (SSet.stdSimplex.obj (K (Fin.last n))) : SSet.{u})),
    g ≫ (ihom _).map ((ihom _).map (leftDiagrams w _).ι) =
      (P.pointedι.app m).app (op K) ≫ exchangeChains _ _ _ (NDelta n) W :=
  ((P.exists_comp_pointedι_iff m K _).1 ⟨𝟙 _, Category.id_comp _⟩).2

/-- Chains of algebras with points, as diagrams of chains with coCartesian members. -/
def pointedChains : (P.pointed.obj m).obj (op K) ⟶
    (ihom (NDelta.over ((initFunctor n).obj K))).obj ((ihom (gammaUnder.{u}.obj (op m))).obj
      (leftDiagrams w (SSet.stdSimplex.obj (K (Fin.last n))) : SSet.{u})) :=
  (P.exists_pointedChains m K).choose

/-- The diagrams of chains in `W`. -/
theorem pointedChains_ι :
    P.pointedChains m K ≫ (ihom _).map ((ihom _).map (leftDiagrams w _).ι) =
      (P.pointedι.app m).app (op K) ≫ exchangeChains _ _ _ (NDelta n) W :=
  (P.exists_pointedChains m K).choose_spec

/-- Points of chains of algebras are lifts of their diagrams of chains. -/
theorem isPullback_pointedChains : IsPullback (P.pointedChains m K) ((P.forget.app m).app (op K))
    ((ihom _).map ((ihom _).map (leftDiagrams w _).ι) ≫
      (ihom _).map ((ihom _).map ((ihom _).map w)))
    ((P.plainι.app m).app (op K) ≫ exchangeChains _ _ _ (NDelta n) V) :=
  isPullback_of_exists_comp (P.isEmbedding_pointedι m K).1 (P.isEmbedding_plainι m K).1
    (isPullback_exchangeChains _ _ _ (NDelta n) w) (P.pointedChains_ι m K)
      (NatTrans.congr_app (NatTrans.congr_app P.forget_ι m) (op K)) (P.exists_comp_pointedι_iff m K)

/-- The diagrams of chains of points that chains of algebras with points are. -/
def pointValues : (P.pointed.obj (1 : ℕ)).obj (op K) ⟶
    (ihom (NDelta.over ((initFunctor n).obj K))).obj
      (leftDiagrams w (SSet.stdSimplex.obj (K (Fin.last n))) : SSet.{u}) :=
  P.pointedChains (1 : ℕ) K ≫ (ihom _).map (SSet.evalAt _ unitPoint)

/-- The diagrams of chains in `W`. -/
theorem pointValues_ι : P.pointValues K ≫ (ihom _).map (leftDiagrams w _).ι =
    (P.pointedι.app (1 : ℕ)).app (op K) ≫ chainValues W n K := by
  have h₁ : P.pointValues K ≫ (ihom _).map (leftDiagrams w _).ι =
      (P.pointedChains (1 : ℕ) K ≫ (ihom _).map ((ihom _).map (leftDiagrams w _).ι)) ≫
        (ihom _).map (SSet.evalAt _ unitPoint) := by
    rw [pointValues, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      map_comp_evalAt]
  refine h₁.trans ((congrArg (· ≫ _) (P.pointedChains_ι (1 : ℕ) K)).trans
    ((Category.assoc _ _ _).trans ?_))
  exact congrArg (_ ≫ ·) (exchangeChains_comp_map_evalAt _ _ _ _ _)

/-- **Points of a chain of algebras are all lifts of its diagram of chains.** -/
theorem keepsLifts_pointValues [SSet.Quasicategory V] (hw : IsCoCartesianFibration w) :
    KeepsLifts (P.pointValues K) ((P.forget.app (1 : ℕ)).app (op K))
      ((ihom _).map ((leftDiagrams w _).ι ≫ (ihom _).map w))
      ((P.plainι.app (1 : ℕ)).app (op K) ≫ chainValues V n K) := by
  have h₁ := KeepsLifts.of_isPullback (P.isPullback_pointedChains (1 : ℕ) K)
  rw [← Functor.map_comp, ← Functor.map_comp] at h₁
  have h₂ := h₁.comp ((KeepsLifts.evalAt (leftFibrations_leftDiagrams hw) unitPoint ?_).ihom _)
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (exchangeChains_comp_map_evalAt _ _ _ (NDelta n) _)) ▸ h₂
  · exact SSet.yonedaEquiv_symm_zero _ ▸
      sectionArrows.leftAnodyne_vertex_of_isInitial Under.mkIdInitial

/-- The diagrams of chains of points are natural. -/
theorem pointValues_naturality {K K' : Fin (n + 1) → SimplexCategory} (g : K' ⟶ K) :
    (P.pointed.obj (1 : ℕ)).map g.op ≫ P.pointValues K' =
      P.pointValues K ≫
        (ihom _).map (leftDiagrams.precomp w (SSet.stdSimplex.map (g (Fin.last n)))) ≫
          (pre (NDelta.overMap ((initFunctor n).map g))).app _ := by
  have h₁ := P.pointValues_ι K'
  have h₂ := (P.pointedι.app (1 : ℕ)).naturality g.op
  have h₃ := chainValues_naturality (X := W) g
  have h₄ := P.pointValues_ι K
  have h₅ := (pre (NDelta.overMap.{u} ((initFunctor n).map g))).naturality
    (leftDiagrams w (SSet.stdSimplex.obj (K' (Fin.last n)))).ι
  have h₆ : (ihom (NDelta.over.{u} ((initFunctor n).obj K))).map
      (leftDiagrams.precomp w (SSet.stdSimplex.map (g (Fin.last n)))) ≫
        (ihom _).map (leftDiagrams w _).ι = (ihom _).map (leftDiagrams w _).ι ≫
          (ihom _).map ((pre (SSet.stdSimplex.map (g (Fin.last n)))).app W) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have key {C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : SSet.{u}} {m : C₁ ⟶ C₂} {v' : C₂ ⟶ C₃}
      {i' : C₃ ⟶ C₄} {p' : C₂ ⟶ C₅} {x' : C₅ ⟶ C₄} {p : C₁ ⟶ C₆} {m' : C₆ ⟶ C₅} {x : C₆ ⟶ C₇}
      {r : C₇ ⟶ C₈} {t : C₈ ⟶ C₄} {v : C₁ ⟶ C₉} {i : C₉ ⟶ C₇} {r' : C₉ ⟶ C₁₀} {t' : C₁₀ ⟶ C₃}
      {j : C₁₀ ⟶ C₈} (h₁ : v' ≫ i' = p' ≫ x') (h₂ : m ≫ p' = p ≫ m') (h₃ : m' ≫ x' = x ≫ r ≫ t)
      (h₄ : v ≫ i = p ≫ x) (h₅ : j ≫ t = t' ≫ i') (h₆ : r' ≫ j = i ≫ r) :
      (m ≫ v') ≫ i' = (v ≫ r' ≫ t') ≫ i' := by
    rw [Category.assoc, h₁, reassoc_of% h₂, h₃, ← reassoc_of% h₄, ← reassoc_of% h₆, h₅,
      Category.assoc, Category.assoc]
  exact (cancel_mono ((ihom (NDelta.over ((initFunctor n).obj K'))).map
    (leftDiagrams w (SSet.stdSimplex.obj (K' (Fin.last n)))).ι)).1 (key h₁ h₂ h₃ h₄ h₅ h₆)

end PointedMorita

end Supplements

end
