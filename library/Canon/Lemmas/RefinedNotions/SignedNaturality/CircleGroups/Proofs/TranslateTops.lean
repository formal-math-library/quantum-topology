/-
The top of a small translate as a hat top, with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteAssociativity
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.ChainLaws
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.EvenCounts
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.Tops
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.SingleTops
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.TranslateGenerator

/-!
# The hat top of a small translate

For a family of circles and a small translate of it the degree is highest at the top point alone,
and the numbers of discs that avoid the basepoint are even.  So the top point is a hat top for every
regular path with one.

## Main results

* `RefinedNotions.SignedNaturality.isHatTop_single_of_isWaveTranslate`: the statement.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerTheory.AbsoluteGrading
open FurtherProofs.FloerNaturality
open FloerAnalysis.Isotopy (topPoint)
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D}
  {m : Fin D.k} {i j l : Fin N} {G : Fin D.d → ℝ × ℝ → D.Surface} {v v' : ℝ × ℝ}
  {χ : ClassCharacter D.Surface D.d}

/-- **The top of a small translate** is a hat top for each regular path with one. -/
theorem isHatTop_single_of_isWaveTranslate {f : Flavour} {hjl : j ≠ l}
    (W : IsWaveTranslate D G v v' i j l) (hk : D.k = 1) {Q : D.PathOn}
    (hQ : Δ.IsRegularPath 3 j l hjl Q)
    (hS : IsDiscSetting (D.pair j l hjl) f (torsionGenerators D m j l))
    {θ : torsionGenerators D m j l} (hθ : θ.1.1 = SymmetricProductSpace.mk (topPoint G v v'))
    (h : ((absoluteRule _ _).twist χ).HasHatTop m j l Q) :
    ((absoluteRule _ _).twist χ).IsHatTop m Q (Finsupp.single θ 1) := by
  obtain ⟨t, hone, M, e, hM, ht⟩ := h
  obtain ⟨B, -, hwB, hG, -⟩ := W.marks
  obtain ⟨gr, θ', hθ', hgr, hmax⟩ := exists_top_of_lower_upper (E := D.pair j l hjl) hk
    ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp hp' => hG.notMem i p hp (hwB hp')⟩
    W.lt_one W.lt_one' W.ne W.curve_eq W.curve_eq'
  obtain rfl : θ' = θ.1 := Subtype.ext (hθ'.trans hθ.symm)
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have := (D.pair j l hjl).finite_generator
  refine ⟨hone, M, _, hM, ht.of_even (SignRule.shiftsDegree_differential hM hjl) (fun s => ?_)
    (fun y hy => ?_) fun y => ?_⟩
  · exact (isLawful_twist_absoluteRule χ m).differential_differential hk hQ hS s
  · obtain ⟨φ, μ, n, hμ, hn⟩ := hone y.1 θ.1 y.2 θ.2
    have h₁ := hM y.1 θ.1 y.2 θ.2 φ μ n hμ hn
    have h₂ := (hgr _ _ _).1 (hasDegreeDifference_of_class (D := D.pair j l hjl) hk m φ hμ hn)
    have h₃ := hmax y.1 fun h => hy (Subtype.ext h)
    omega
  · rw [SignRule.differential, matrixMap_single_apply, one_mul]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ((intCast_discs hk χ hQ hS.antichain θ.2
      y.2).trans (DFunLike.congr_fun (LinearMap.congr_fun
        (hatDifferential_eq_zero_of_isWaveTranslate Δ hjl W hk hQ) _) y.1))

end RefinedNotions.SignedNaturality
