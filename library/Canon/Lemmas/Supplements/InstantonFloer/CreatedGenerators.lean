/-
Generators of the instanton complex of the three-torus which a perturbation creates.
-/
import Canon.Lemmas.GaugeAnalysis.WebCritical
import Canon.Lemmas.InstantonFloer.Admissible.TorusClasses
import Canon.Lemmas.FurtherNotions.InstantonFloer.PerturbedTorus

/-!
# A perturbation creates generators

The three-torus with a marked coordinate circle has two classes of flat connections.  For some
perturbation the differential of the instanton complex is not zero, while the homology has dimension
two for all data.  So there are more than two generators, and some of them are not flat.

## Main results

* `Supplements.InstantonFloer.exists_two_lt_card_criticalClass`: more generators than classes of
  flat connections.
* `Supplements.InstantonFloer.exists_curvature_ne_zero`: a generator which is not flat.
-/

open scoped Manifold
open Set Module InstantonWeb InstantonFloer.Admissible
open GaugeAnalysis (criticalClass_eq_iff finite_criticalClass_of_isTransverseCurve
  mem_criticalSet_nil_iff)
open GaugeAnalysis.TwistedTorus (dualCircle isTransverseCurve_dualCircle)
open InstantonFloer.Admissible.TorusModel (atlas metric isGood card_criticalClass)
open FurtherNotions.InstantonFloer (perturbedTorus exists_isCanonicalParity_eq_zero parityPart_ne_bot
  parityPart_threeTorus_eq_bot finrank_homology_threeTorus)

noncomputable section

namespace Supplements.InstantonFloer

/-- **A perturbation creates generators**: with some perturbation the instanton complex of the flat
three-torus has more than two, though there are only two classes of flat connections. -/
theorem exists_two_lt_card_criticalClass :
    ∃ (π : Perturbation atlas univ dualCircle) (h : IsGoodUpTo metric π 5),
      2 < Nat.card (perturbedTorus h).CriticalClass := by
  obtain ⟨π, h, d, ε, x, hε, hx⟩ := exists_isCanonicalParity_eq_zero
  refine ⟨π, h, ?_⟩
  have := finite_criticalClass_of_isTransverseCurve (perturbedTorus h) isTransverseCurve_dualCircle
  have := Fintype.ofFinite (perturbedTorus h).CriticalClass
  rw [← finrank_homology_threeTorus d, Nat.card_eq_fintype_card, ← finrank_finsupp_self ℂ]
  refine (Submodule.finrank_quotient_le _).trans_lt (Submodule.finrank_lt fun h1 => ?_)
  exact parityPart_ne_bot (LinearMap.ker_eq_top.1 h1) hε x
    (by rw [hx, parityPart_threeTorus_eq_bot])

/-- **A generator need not be flat**: for some data on the standard charts of the three-torus there
are more than two generators, and one of them has curvature. -/
theorem exists_curvature_ne_zero :
    ∃ a : InstantonFloer.Admissible.FloerData (Manifold.FlatTorus.orientation 3) dualCircle,
      a.atlas = TorusModel.atlas ∧ 2 < Nat.card a.CriticalClass ∧
        ∃ (p : a.toWebData.CriticalPoint) (i : a.atlas.Index), ∃ x ∈ a.atlas.domain i,
          curvature p.1.form i x ≠ 0 := by
  obtain ⟨π, h, h1⟩ := exists_two_lt_card_criticalClass
  refine ⟨perturbedTorus h, rfl, h1, ?_⟩
  by_contra! h2
  let f (p : (perturbedTorus h).toWebData.CriticalPoint) :
      (TorusModel.data isGood).toWebData.CriticalPoint :=
    ⟨p.1, (mem_criticalSet_nil_iff metric _).2 ⟨p.1.isConnection, fun i x hx μ ν =>
      congrFun (congrFun (h2 p i x hx) μ) ν⟩⟩
  let F : (perturbedTorus h).CriticalClass → (TorusModel.data isGood).CriticalClass :=
    Quot.map f fun _ _ h => h
  have h3 : F.Injective := fun x y =>
    Quot.induction_on₂ x y fun p q hpq => (criticalClass_eq_iff _ p q).2
      ((criticalClass_eq_iff _ (f p) (f q)).1 hpq)
  have h4 := card_criticalClass isGood
  have : Finite (TorusModel.data isGood).CriticalClass :=
    Nat.finite_of_card_ne_zero (h4.trans_ne two_ne_zero)
  exact h1.not_ge ((Nat.card_le_card_of_injective F h3).trans_eq h4)

end Supplements.InstantonFloer

end
