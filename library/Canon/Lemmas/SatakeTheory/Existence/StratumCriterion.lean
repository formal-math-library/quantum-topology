import Canon.Lemmas.SatakeTheory.Existence.ConservativeTransports
import Canon.Lemmas.SatakeTheory.Existence.StratumMaps

/-!
# CoCartesian edges over the factorisation operad from those over strata

Let a family over the operators of the factorisation operad be detected on strata: an edge over an
identity is coCartesian when its transports along all restrictions to strata are equivalences.  A
map to it from a coCartesian fibration keeps all coCartesian edges as soon as it keeps those over
restrictions to strata and over maps along which separate labels stay apart: convolution at single
points, products over different points and the action of sheaves on tuples of distinct points.

## Main definitions and results

* `SatakeTheory.IsDetectedOnStrata`: the hypothesis.
* `SatakeTheory.keepsTransports_of_isDetectedOnStrata`: the criterion.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement

namespace SatakeTheory

variable {A B : SSet.{w}} {p : A ⟶ nerve FactorisationOperad.{w}}
  {q : B ⟶ nerve FactorisationOperad.{w}}

/-- The restrictions of a tuple of colours to strata. -/
abbrev StratumMap (Z : FactorisationOperad.{w}) : Type w :=
  {g : Σ W : FactorisationOperad.{w}, Z ⟶ W // IsStratumMap g.2}

/-- Restrictions to strata are jointly conservative. -/
def IsDetectedOnStrata (q : B ⟶ nerve FactorisationOperad.{w}) : Prop :=
  ∀ Z, AreConservative q fun g : StratumMap Z => g.1.2

/-- **CoCartesian edges over the factorisation operad from those over strata.** -/
theorem keepsTransports_of_isDetectedOnStrata (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration q) (hqs : IsDetectedOnStrata q) {Φ : A ⟶ B} (hΦ : Φ ≫ q = p)
    (hs : ∀ {Y Z : FactorisationOperad.{w}} {g : Y ⟶ Z}, IsStratumMap g →
      KeepsTransports p q Φ g)
    (ha : ∀ {Y Z : FactorisationOperad.{w}} {g : Y ⟶ Z}, IsSeparateMap g →
      KeepsTransports p q Φ g) {Y Z : FactorisationOperad.{w}} (f : Y ⟶ Z) :
    KeepsTransports p q Φ f := by
  refine .of_areConservative hp hq hΦ f (hqs Z) (fun g => hs g.2) fun g => ?_
  obtain ⟨c, hc⟩ := g.2.isSeparateAt
  obtain ⟨W, u, v, huv, hu, hv⟩ := exists_unary_separate (f ≫ g.1.2) hc
  rw [← huv]
  exact .comp hp hq.1 (.of_areConservative hp hq hΦ u (hqs W) (fun g => hs g.2)
    fun g => hs (hu.comp_stratum g.2)) (ha hv)

end SatakeTheory
