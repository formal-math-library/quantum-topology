import Canon.Lemmas.InfinityCat.CommaInitialOverSource
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.QuotientFibre

/-!
# Pairs of arrows of trivial torsors with a common end

For points `v` and `r` of a quasicategory, a pair of arrows out of them with a common end is
initial over its source `r` among all pairs of an arrow out of `v` and an arrow with the same end
exactly when it is strongly initial among the pairs out of `v` and `r`.  The maps of a trivial
torsor to points of `G` give such pairs in `S`.

## Main definitions and results

* `InfinityCat.LeftLocalization.pairsToArrows`: pairs out of `v` and `r`, among all pairs.
* `InfinityCat.LeftLocalization.isInitialOver_pairsToArrows_iff`: the criterion.
* `DerivedGeometry.torsorPairs`: the pairs of maps of trivial torsors out of a fixed one.
* `DerivedGeometry.isInitialOver_torsorArrows_iff`: the loop hypothesis in terms of them.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat SatakeTheory.RankOne.InfinityCat InfinityCat.LeftLocalization
  InfinityCat.mappingFibration

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat.LeftLocalization

variable {S : SSet.{u}} (v r : S _⦋0⦌)

/-- Pairs of arrows out of `v` and `r` with a common end, among the pairs of an arrow out of `v`
and an arrow with the same end. -/
def pairsToArrows : pullback (sliceEnd v) (sliceEnd r) ⟶ pullback (sliceEnd v) (arrowTarget S) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.snd _ _)
    (pullback.condition.trans (Category.assoc _ _ _).symm)

/-- They are the pairs whose second arrow starts at `r`. -/
theorem isPullback_pairsToArrows :
    IsPullback (pairsToArrows v r) (pullback.snd _ _ ≫ pullback.fst _ _)
      (pullback.snd (sliceEnd v) (arrowTarget S) ≫ arrowSource S) (SSet.const r) := by
  have sq : IsPullback (pairsToArrows v r) (pullback.snd _ _)
      (pullback.snd (sliceEnd v) (arrowTarget S))
      (pullback.snd (SSet.const r : (Δ[0] : SSet.{u}) ⟶ S) (arrowSource S)) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback (sliceEnd v) (arrowTarget S))
    rw [pairsToArrows, pullback.lift_fst]
    exact IsPullback.of_hasPullback (sliceEnd v) (sliceEnd r)
  exact sq.paste_vert (IsPullback.of_hasPullback _ (arrowSource S)).flip

/-- **Initial over the source is strongly initial among the pairs.** -/
theorem isInitialOver_pairsToArrows_iff [Quasicategory S]
    (u : (pullback (sliceEnd v) (sliceEnd r)) _⦋0⦌) :
    IsInitialOver (pullback.snd (sliceEnd v) (arrowTarget S) ≫ arrowSource S)
        ((pairsToArrows v r).app _ u) ↔ IsStronglyInitial u := by
  constructor
  · intro h n σ hσ
    obtain ⟨l, hl, -⟩ := isInitialOver_of_isPullback (isPullback_pairsToArrows v r) h n σ
      (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _) hσ
    exact ⟨l, hl⟩
  · intro h
    let Φ : pullback (sliceEnd v) (sliceEnd r) ⟶ underObjects (sliceEnd v) r :=
      pullback.lift (pullback.snd _ _ ≫ pullback.snd _ _) (pullback.fst _ _) (by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst]
          change _ ≫ _ ≫ arrowSource S = _
          rw [← pullback.condition]
          simp only [comp_const]
        · simp only [Category.assoc, lift_snd]
          exact pullback.condition.symm)
    let Ψ : underObjects (sliceEnd v) r ⟶ pullback (sliceEnd v) (sliceEnd r) :=
      pullback.lift (pullback.snd _ _)
        (pullback.lift (stdSimplex.isTerminalObj₀.from _) (pullback.fst _ _) (by
          have e := (pullback.condition (f := lift (arrowEnd S 0) (arrowEnd S 1))
            (g := lift (SSet.const r) (sliceEnd v))) =≫ CartesianMonoidalCategory.fst S S
          simp only [Category.assoc, lift_fst, comp_const] at e
          rw [comp_const]
          exact e.symm)) (by
          have e := (pullback.condition (f := lift (arrowEnd S 0) (arrowEnd S 1))
            (g := lift (SSet.const r) (sliceEnd v))) =≫ CartesianMonoidalCategory.snd S S
          simp only [Category.assoc, lift_snd] at e
          rw [pullback.lift_snd_assoc]
          exact e.symm)
    have Φ₁ : Φ ≫ pullback.fst _ _ = pullback.snd _ _ ≫ pullback.snd _ _ := pullback.lift_fst _ _ _
    have Φ₂ : Φ ≫ pullback.snd _ _ = pullback.fst _ _ := pullback.lift_snd _ _ _
    have Ψ₁ : Ψ ≫ pullback.fst _ _ = pullback.snd _ _ := pullback.lift_fst _ _ _
    have Ψ₂ : Ψ ≫ pullback.snd _ _ ≫ pullback.snd _ _ = pullback.fst _ _ :=
      (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)
    have : IsIso Φ := ⟨Ψ,
      pullback.hom_ext (((Category.assoc _ _ _).trans (congrArg (Φ ≫ ·) Ψ₁)).trans
          (Φ₂.trans (Category.id_comp _).symm))
        (pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _)
          (((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (Φ ≫ ·) Ψ₂))).trans
            (Φ₁.trans (((Category.assoc _ _ _).trans (Category.id_comp _)).symm)))),
      pullback.hom_ext (((Category.assoc _ _ _).trans (congrArg (Ψ ≫ ·) Φ₁)).trans
          (Ψ₂.trans (Category.id_comp _).symm))
        (((Category.assoc _ _ _).trans (congrArg (Ψ ≫ ·) Φ₂)).trans
          (Ψ₁.trans (Category.id_comp _).symm))⟩
    have e : Φ ≫ underToArrowsInto (sliceEnd v) r = pairsToArrows v r :=
      pullback.hom_ext (((Category.assoc _ _ _).trans (congrArg (Φ ≫ ·)
          (pullback.lift_fst _ _ _))).trans (Φ₂.trans (pullback.lift_fst _ _ _).symm))
        (((Category.assoc _ _ _).trans (congrArg (Φ ≫ ·) (pullback.lift_snd _ _ _))).trans
          (Φ₁.trans (pullback.lift_snd _ _ _).symm))
    rw [← e]
    exact isInitialOver_source_of_isStronglyInitial (sliceEnd v)
      ((isStronglyInitial_app_iff_of_isIso Φ u).2 h)

end SatakeTheory.RankOne.InfinityCat.LeftLocalization

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {S : Over (animatedAlgebras k)} (η : classifyingPoints k H ⟶ S)

/-- The image of a trivial torsor. -/
abbrev torsorImage (R : TrivialTorsors k H) : S.left _⦋0⦌ :=
  η.left.app _ (nerveEquiv.symm R)

/-- The maps out of a trivial torsor to points of `G`, as maps of trivial torsors to points. -/
abbrev structuredToComma (R : TrivialTorsors k H) :
    StructuredArrow R (Translation.forgetPoint k H) ⥤
      Comma (𝟭 (TrivialTorsors k H)) (Translation.forgetPoint k H) where
  obj t := { left := R, right := t.right, hom := t.hom }
  map f := { left := 𝟙 R, right := f.right, w :=
               (Category.id_comp _).trans (StructuredArrow.w f).symm }

/-- The pairs of arrows of the maps out of a trivial torsor `R`. -/
def torsorPairs (R : TrivialTorsors k H) :
    nerve (StructuredArrow R (Translation.forgetPoint k H)) ⟶
      pullback (sliceEnd (torsorVertex H η)) (sliceEnd (torsorImage η R)) :=
  (LeftLocalization.isPullback_pairsToArrows _ _).lift (nerveMap (structuredToComma R) ≫
    torsorArrows η)
    (stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, comp_const, torsorArrows, pullback.lift_snd_assoc, torsorArrow_source]
      change nerveMap ((Functor.const (StructuredArrow R (Translation.forgetPoint k H))).obj R) ≫
        η.left = _
      rw [nerveMap_const]
      exact SSet.const_comp _ _)

/-- They are the pairs of maps of trivial torsors to points of `G`. -/
theorem torsorPairs_pairsToArrows (R : TrivialTorsors k H) :
    torsorPairs η R ≫ LeftLocalization.pairsToArrows _ _ = nerveMap (structuredToComma R) ≫
      torsorArrows η :=
  (LeftLocalization.isPullback_pairsToArrows _ _).lift_fst _ _ _

/-- The universal map out of a trivial torsor. -/
abbrev universalArrow (R : TrivialTorsors k H) :
    (nerve (StructuredArrow R (Translation.forgetPoint k H))) _⦋0⦌ :=
  nerveEquiv.symm (StructuredArrow.mk (Translation.unitHom R))

/-- The image of the universal map is the universal pair. -/
theorem nerveMap_structuredToComma_universalArrow (R : TrivialTorsors k H) :
    (nerveMap (structuredToComma R)).app _ (universalArrow R) = universalPair R :=
  ComposableArrows.ext₀ rfl

/-- **The loops at the trivial torsor are `G` exactly when the universal pairs are initial.** -/
theorem isInitialOver_torsorArrows_iff [Quasicategory S.left] (R : TrivialTorsors k H) :
    IsInitialOver
        (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget S.left) ≫ arrowSource S.left)
        ((torsorArrows η).app _ (universalPair R)) ↔
      IsStronglyInitial ((torsorPairs η R).app _ (universalArrow R)) := by
  rw [← LeftLocalization.isInitialOver_pairsToArrows_iff,
    ← nerveMap_structuredToComma_universalArrow]
  exact (congrArg (IsInitialOver _) (congrArg (fun f => f.app _ (universalArrow R))
    (torsorPairs_pairsToArrows η R).symm)).to_iff

end SatakeTheory.RankOne.DerivedGeometry
