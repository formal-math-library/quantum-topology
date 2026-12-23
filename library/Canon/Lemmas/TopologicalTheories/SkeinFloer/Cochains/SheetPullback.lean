/-
Pull-back of local cones along a map of bases and the generators of sheets.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Cochains.SheetGenerator

/-!
# Pull-back of local cones

A map `G : U' → U` with `f' = f ∘ G`, `φ' = φ ∘ G` and `G W' ⊆ W` pulls back the cochains of the
spaces over `W` to those over `W'`, hence the local cone of `W` to that of `W'`; it carries the
generator of a root and a coordinate to that of their composites with `G`.

## Main definitions

* `FarTopology.SkeinFloer.cochainsOverPullback`, `FarTopology.SkeinFloer.localConePullback`.

## Main results

* `FarTopology.SkeinFloer.localConePullback_sheetGenerator`.
-/

open CategoryTheory Limits Opposite AlgebraicTopology TopologicalSpace CochainComplex

noncomputable section

namespace FarTopology.SkeinFloer

variable (k : Type) [Field k] {U U' : TopCat.{0}} (G : U' ⟶ U) {W : Opens U} {W' : Opens U'}
  (hW : Set.MapsTo G W' W)

/-- Pull-back of cochains over a map of bases. -/
def cochainsOverPullback : (Over.map G).op ⋙ cochainsOver k W ⟶ cochainsOver k W' where
  app q := (cochainFunctor k).map
    (spaceOverMap G hW (𝟙 ((Over.map G).obj q.unop))).op
  naturality _ _ g := by
    refine ((cochainFunctor k).map_comp _ _).symm.trans ?_
    refine Eq.trans ?_ ((cochainFunctor k).map_comp _ _)
    rfl

variable {f φ : U → ℂ} {f' φ' : U' → ℂ} (hf : ∀ u, f' u = f (G u))
  (hφ : ∀ u, φ' u = φ (G u))

/-- Pull-back of the odd cochains of the covers of square roots. -/
def sqrtOddPullback : oddPart (cochainsOver k W) (sqrtCover φ) (sqrtDeck φ) ⟶
    oddPart (cochainsOver k W') (sqrtCover φ') (sqrtDeck φ') :=
  oddPartBaseChange (cochainsOver k W) (cochainsOver k W') (Over.map G) (𝟭 _)
    (cochainsOverPullback k G hW) (sqrtCoverMap G hφ) (Over.OverMorphism.ext rfl)

/-- Pull-back of the odd cochains of the pulled back covers. -/
def logOddPullback : oddPart (cochainsOver k W) (logSqrtCover f φ) (logSqrtDeck f φ) ⟶
    oddPart (cochainsOver k W') (logSqrtCover f' φ') (logSqrtDeck f' φ') :=
  oddPartBaseChange (cochainsOver k W) (cochainsOver k W') (Over.map G) (𝟭 _)
    (cochainsOverPullback k G hW) (logSqrtCoverMap G hf hφ) (Over.OverMorphism.ext rfl)

/-- Pull-back of odd cochains is pull-back along the map of the covers. -/
theorem sqrtOddPullback_comp_oddInclusion :
    sqrtOddPullback k G hW hφ ≫ oddInclusion k _ _ W' = oddInclusion k _ _ W ≫
      (cochainFunctor k).map (spaceOverMap G hW (sqrtCoverMap G hφ)).op := by
  refine (kernel.lift_ι _ _ _).trans (congrArg (oddInclusion k _ _ W ≫ ·) ?_)
  exact ((cochainFunctor k).map_comp _ _).symm

/-- Pull-back of odd cochains is pull-back along the map of the pulled back covers. -/
theorem logOddPullback_comp_oddInclusion :
    logOddPullback k G hW hf hφ ≫ oddInclusion k _ _ W' = oddInclusion k _ _ W ≫
      (cochainFunctor k).map (spaceOverMap G hW (logSqrtCoverMap G hf hφ)).op := by
  refine (kernel.lift_ι _ _ _).trans (congrArg (oddInclusion k _ _ W ≫ ·) ?_)
  exact ((cochainFunctor k).map_comp _ _).symm

/-- Pull-back commutes with the comparisons. -/
theorem localComparison_logOddPullback :
    localComparison k f φ W ≫ logOddPullback k G hW hf hφ =
      sqrtOddPullback k G hW hφ ≫ localComparison k f' φ' W' :=
  (oddPartBaseChange_naturality (cochainsOver k W) (cochainsOver k W') (Over.map G) (𝟭 _)
    (cochainsOverPullback k G hW) (sqrtCoverMap G hφ) (Over.OverMorphism.ext rfl)
    (logSqrtCoverMap G hf hφ) (Over.OverMorphism.ext rfl) (logProjection f φ)
    (logSqrtDeck_comp_logProjection f φ) (logProjection f' φ')
    (logSqrtDeck_comp_logProjection f' φ') (Over.OverMorphism.ext rfl)).symm

/-- **Pull-back of local cones.** -/
def localConePullback : localCone k f φ W ⟶ localCone k f' φ' W' :=
  mappingCone.map _ _ (sqrtOddPullback k G hW hφ) (logOddPullback k G hW hf hφ)
    (localComparison_logOddPullback k G hW hf hφ)

/-- **Pull-back carries the generator to the generator.** -/
theorem localConePullback_sheetGenerator [T2Space U] [T2Space U'] {m : ℕ} (r : C(W, ℂ))
    (hr : ∀ u, r u ^ 2 = φ u.1) (h0 : ∀ u, r u ≠ 0) (r' : C(W', ℂ))
    (hr' : ∀ u, r' u ^ 2 = φ' u.1) (h0' : ∀ u, r' u ≠ 0)
    (hrr : ∀ u : W', r' u = r ⟨G u.1, hW u.2⟩) (y : C(W, Fin m → ℂ))
    (hy : ∀ u, ∑ i, y u i ^ 2 = f u.1) (y' : C(W', Fin m → ℂ))
    (hy' : ∀ u, ∑ i, y' u i ^ 2 = f' u.1) (hyy : ∀ u : W', y' u = y ⟨G u.1, hW u.2⟩) :
    HomologicalComplex.homologyMap (localConePullback k G hW hf hφ) ((m : ℤ) - 1)
        (sheetGenerator k f r hr h0 y hy) =
      sheetGenerator k f' r' hr' h0' y' hy' :=
  map_sheetGenerator r hr h0 r' hr' h0' G hW hf hφ hrr _
    (sqrtOddPullback_comp_oddInclusion k G hW hφ) _
    (logOddPullback_comp_oddInclusion k G hW hf hφ)
    (localComparison_logOddPullback k G hW hf hφ) y hy y' hy' hyy

end FarTopology.SkeinFloer
