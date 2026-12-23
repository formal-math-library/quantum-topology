import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ChainEnds
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ExtendedAgreement

/-!
# The modifications of pairs of bundles and of their chains

Two bundles over an `R`-algebra that agree on the base change to `R` of a part of a curve are a
modification at points over `R`.  Its maps to the modification of their chain are natural when they
are the given ones at both bundles.

## Main results

* `SatakeTheory.MainEquivalence.modificationMap_naturality`: the maps are natural.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack
open SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre LanglandsTheory.Hecke

namespace SatakeTheory.MainEquivalence

/-- Squares after an isomorphism. -/
theorem comp_eq_comp_of_isIso {C : Type*} [Category* C] {P P' A A' D D' : C} {t : P ⟶ A}
    {t' : P' ⟶ A'} {b b' : P ⟶ P'} {n : A ⟶ A'} {r : A ⟶ D} {r' : A' ⟶ D'} {s s' : D ⟶ D'}
    {g : P ⟶ D} {g' : P' ⟶ D'} (h : IsIso t) (h₁ : b ≫ t' = t ≫ n) (h₂ : t' ≫ r' = g')
    (h₃ : t ≫ r = g) (h₄ : g ≫ s' = b' ≫ g') (hs : s' = s) (hb : b' = b) : n ≫ r' = r ≫ s := by
  subst h₂ h₃ hs hb
  rw [← cancel_epi t, ← reassoc_of% h₁, ← h₄, Category.assoc]

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {S R : CommAlgCat.{u} k} {f : S ⟶ R} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  (hq : IsPullback q p' p ((algSpec (.of k)).map f.op)) {v : U ⟶ X}
  {ι : Type u} [Fintype ι] {ρ : ModuleOperation.{u + 1}} {l : ι → Fin ρ.tgt.size}
  {x : Fin ρ.tgt.size → ((algSpec (.of k)).obj (op R) ⟶ X)}
  (d : graphsComplement (fun i => x (l i)) ⟶ U')
  (hd : d ≫ lift (q ≫ v) p' = graphsComplementι fun i => x (l i))

/-- The map of the first bundles of a map of chains. -/
theorem rootHom_start_point (h : IsStep l) {a b : (rootedCurveFibre L ρ).obj} (φ : a ⟶ b) :
    (rootHom φ (GlobalCut.start ρ)).point = (heckeSource X (hopfGroup k H) ι).map
      ((stepFunctor X H h).map ((forgetCurveRoots L ρ).map φ)) :=
  rootHom_point φ (GlobalCut.start ρ)

/-- The map of the last bundles of a map of chains. -/
theorem rootHom_finish_point (h : IsStep l) {a b : (rootedCurveFibre L ρ).obj} (φ : a ⟶ b) :
    (rootHom φ (finish ρ)).point = (heckeModified X (hopfGroup k H) ι).map
      ((stepFunctor X H h).map ((forgetCurveRoots L ρ).map φ)) :=
  rootHom_point φ (finish ρ)

/-- Maps of modifications are determined by those of both bundles. -/
theorem heckePoint_hom_ext {A C : HeckePoint X (hopfGroup k H) ι} {m n : A ⟶ C}
    (h₁ : (heckeSource X (hopfGroup k H) ι).map m = (heckeSource X (hopfGroup k H) ι).map n)
    (h₂ : (heckeModified X (hopfGroup k H) ι).map m = (heckeModified X (hopfGroup k H) ι).map n) :
    m = n :=
  HeckePoint.Hom.ext (congrArg BunPoint.Hom.map h₁) (congrArg (fun z => z.torsor.hom) h₁)
    (congrArg (fun z => z.torsor.hom) h₂)

/-- The map to the modified bundle is natural. -/
theorem toModified_map {y y' : (rootedPairsOff L p' (q ≫ v)).obj} (μ : y ⟶ y') :
    μ.snd.point.fst ≫ toModified d hd (agreement y') = toModified d hd (agreement y) ≫
      (heckeModified X (hopfGroup k H) ι).map ((partModifications (hopfGroup k H) d hd).map
        ((forgetRoots L p' (q ≫ v)).map μ)) :=
  toModified_naturality d hd (agreement y) (agreement y') μ.fst.point.fst _ μ.snd.point.fst _
    (map_comp_inv ((forgetRoots L p' (q ≫ v)).map μ))

variable [IsAlgClosed k] [Mono (lift v p)] {d hd} {h : IsStep l}
  {ζ : PairLabels (extendPairs L hq v) l}

/-- Maps of the modifications of pairs to those of their chains are natural. -/
theorem modificationMap_naturality
    {m : ∀ y, (partModifications (hopfGroup k H) d hd).obj ((forgetRoots L p' (q ≫ v)).obj y) ⟶
      (stepFunctor X H h).obj ((forgetCurveRoots L ρ).obj (ζ.fitted h y).chain)}
    (hs : ∀ y, (heckeSource X (hopfGroup k H) ι).map (m y) = (ζ.fitted h y).first.point)
    (ht : ∀ y, toModified d hd (agreement y) ≫ (heckeModified X (hopfGroup k H) ι).map (m y) =
      (ζ.fitted h y).second.point) {y y' : (rootedPairsOff L p' (q ≫ v)).obj} (μ : y ⟶ y') :
    (partModifications (hopfGroup k H) d hd).map ((forgetRoots L p' (q ≫ v)).map μ) ≫ m y' =
      m y ≫ (stepFunctor X H h).map ((forgetCurveRoots L ρ).map ((ζ.chains h).map μ)) := by
  let φ := (ζ.chains h).map μ
  have k₁ : (ζ.fitted h y).first.point ≫ (rootHom φ (GlobalCut.start ρ)).point =
      ((rootOver L).map ((extendPairs L hq v).map μ).fst).point ≫ (ζ.fitted h y').first.point :=
    congrArg SquareRootPoint.Hom.point ((ζ.isFittedHom_map h μ).first
      (cutAt_lift ((forgetCurveRoots L ρ).map φ) (GlobalCut.start ρ)))
  have k₂ := rootHom_start_point h φ
  have k₃ : (heckeSource X (hopfGroup k H) ι).map ((partModifications (hopfGroup k H) d hd).map
      ((forgetRoots L p' (q ≫ v)).map μ)) =
        ((rootOver L).map ((extendPairs L hq v).map μ).fst).point := rfl
  have e₁ : (heckeSource X (hopfGroup k H) ι).map ((partModifications (hopfGroup k H) d hd).map
      ((forgetRoots L p' (q ≫ v)).map μ)) ≫ (heckeSource X (hopfGroup k H) ι).map (m y') =
        (heckeSource X (hopfGroup k H) ι).map (m y) ≫ (heckeSource X (hopfGroup k H) ι).map
          ((stepFunctor X H h).map ((forgetCurveRoots L ρ).map φ)) :=
    (congrArg₂ (· ≫ ·) k₃ (hs y')).trans (k₁.symm.trans (congrArg₂ (· ≫ ·) (hs y).symm k₂))
  have k₄ : (ζ.fitted h y).second.point ≫ (rootHom φ (finish ρ)).point =
      ((rootOver L).map ((extendPairs L hq v).map μ).snd).point ≫ (ζ.fitted h y').second.point :=
    congrArg SquareRootPoint.Hom.point ((ζ.isFittedHom_map h μ).second
      (cutAt_lift ((forgetCurveRoots L ρ).map φ) (finish ρ)))
  have k₅ := rootHom_finish_point h φ
  have k₆ : ((rootOver L).map ((extendPairs L hq v).map μ).snd).point = μ.snd.point.fst := rfl
  have k₇ := toModified_map (d := d) (hd := hd) μ
  have k₈ : IsIso (toModified d hd (agreement y)) :=
    isIso_of_isIso_map (Z := bunStack X (hopfGroup k H)) (toModified d hd (agreement y))
      (inferInstanceAs (IsIso ((partialBundles p' (hopfGroup k H)).p.map (agreement y))))
  have e₂ : (heckeModified X (hopfGroup k H) ι).map ((partModifications (hopfGroup k H) d hd).map
      ((forgetRoots L p' (q ≫ v)).map μ)) ≫ (heckeModified X (hopfGroup k H) ι).map (m y') =
        (heckeModified X (hopfGroup k H) ι).map (m y) ≫ (heckeModified X (hopfGroup k H) ι).map
          ((stepFunctor X H h).map ((forgetCurveRoots L ρ).map φ)) :=
    comp_eq_comp_of_isIso k₈ k₇ (ht y') (ht y) k₄ k₅ k₆
  exact heckePoint_hom_ext (((heckeSource X (hopfGroup k H) ι).map_comp _ _).trans (e₁.trans
    ((heckeSource X (hopfGroup k H) ι).map_comp _ _).symm))
      (((heckeModified X (hopfGroup k H) ι).map_comp _ _).trans (e₂.trans
        ((heckeModified X (hopfGroup k H) ι).map_comp _ _).symm))

end SatakeTheory.MainEquivalence

end
