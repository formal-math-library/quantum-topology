/-
The twisted instanton homology of the flat three-torus.
-/
import Canon.Lemmas.TopologicalTheories.Excision.TorusValue.Framing
import Canon.Lemmas.TopologicalTheories.Excision.TorusValue.Rigid
import Canon.Lemmas.FurtherNotions.InstantonFloer.TorusHomology

/-!
# The value of the three-torus

On the flat three-torus with `w` a circle no perturbation is needed.  For the gauge group enlarged
by the dual of a torus that meets the circle once there is one critical point, and for the trivial
group there are two.  Each has a framing, and all indices are even.  So the homology is `ℤ` for the
first group and `ℤ²` for the second.

## Main definitions

* `FarTopology.Excision.TorusValue.torusData`, `FarTopology.Excision.TorusValue.torusDataBot`: the
  data for the two groups.

## Main results

* `FarTopology.Excision.TorusValue.exists_point`: critical points have framings.
* `FarTopology.Excision.TorusValue.exists_chain_equiv`: the chain group is `ℤ`.
* `FarTopology.Excision.TorusValue.homology_equiv_int`: so is the homology.
* `FarTopology.Excision.TorusValue.homology_equiv_prod`: for the trivial group it is `ℤ²`.
-/

open scoped Manifold ContDiff
open Set
open InstantonWeb
open InstantonFloer.Admissible.TorusModel (Torus atlas metric)
open GaugeAnalysis.TwistedTorus
open GaugeAnalysis.TwistedOrientation
open FurtherProofs.InstantonKnot.TorusClasses (isGoodUpTo_nil isIso_circleConnection_or)
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.Excision.TorusValue

/-- The flat data for the group enlarged by the dual of the third torus. -/
abbrev torusData : TwistedFloerData twistedTorusLink (dualClasses thirdTorus) :=
  torusTwisted (isGoodUpTo_nil 2) actsFreely_thirdTorus

/-- The flat data for the trivial group. -/
abbrev torusDataBot : TwistedFloerData twistedTorusLink ⊥ :=
  torusUntwisted (isGoodUpTo_nil 2) actsFreely_thirdTorus

/-- **Every critical point has a framing.** -/
theorem exists_framing {c : MarkedConnection atlas (univ : Set Torus) dualCircle}
    (hc : c.form ∈ criticalForms metric ([] : Perturbation atlas univ dualCircle) c.spin) :
    ∃ b : Border (PairPaths atlas) (PairPaths atlas),
      b.IsFraming (endOperator axisUp ([] : Perturbation atlas univ dualCircle) c.spin c.form)
        (orientingSections c.bundle) (orientingSections c.bundle) (pointEvaluations atlas) := by
  have key : ∀ {d : MarkedConnection atlas (univ : Set Torus) dualCircle} {τ},
      d.bundle = bundle → d.form = 0 → c.IsIso d τ →
        ∃ b : Border (PairPaths atlas) (PairPaths atlas),
          b.IsFraming (endOperator axisUp ([] : Perturbation atlas univ dualCircle) c.spin c.form)
            (orientingSections c.bundle) (orientingSections c.bundle) (pointEvaluations atlas) := by
    rintro ⟨P, B, hB, L, hL⟩ τ h1 h2 h
    obtain rfl : P = bundle := h1
    obtain rfl : B = 0 := h2
    have hτ := GaugeAnalysis.isTwistedIso_of_isIso (⊥ : AddSubgroup (signClasses Torus))
      (GaugeAnalysis.BifoldConnection.isIso_symm h)
    exact ⟨_, (relSign_transport_nil axisUp hτ (isFraming_zero L) (isFraming_zero L)).1⟩
  rcases isIso_circleConnection_or hc with ⟨τ, h⟩ | ⟨τ, h⟩
  · exact key rfl rfl h
  · exact key rfl rfl h

/-- No orbit counts in the differential, as all indices are even. -/
theorem not_isIncidence {φ : AddSubgroup (signClasses Torus)}
    (hfree : ActsFreely φ metric ([] : Perturbation atlas univ dualCircle)) (r O s σ) :
    ¬ TwistedFloerData.IsIncidence (a := torusTwisted (isGoodUpTo_nil 2) hfree) r O s σ := by
  rintro ⟨B, -, -, -, -, h, -⟩
  exact Int.not_even_one (FurtherNotions.InstantonFloer.even_of_hasIndex_torus _ h)

/-- **The chain group of the flat three-torus is `ℤ`** for the dual of a torus: every framed
critical point is a generator. -/
theorem exists_chain_equiv :
    ∃ e : torusData.Chain ≃+ ℤ, ∀ p : torusData.OrientedPoint,
      IsUnit (e (SignedQuotient.point _ p)) := by
  obtain ⟨e, he⟩ := exists_equiv_chain_of_free (a := torusData)
    (fun c => isLinearOn_endOperator_nil _ _ _)
    (fun c c' τ hτ u hu => endOperator_conjugateBy _ _ _ hτ.1 hτ.2.1 hu)
    (fun c c' c'' τ τ' h h' => isTwistedIso_div c'.2 c''.2 h h')
    (fun c => (exists_framing c.2).elim fun b hb => ⟨⟨c, b, hb⟩, rfl⟩)
  have : Subsingleton (Quotient (GaugeAnalysis.classSetoid torusData)) := ⟨fun x y => by
    obtain ⟨c, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨c', rfl⟩ := Quotient.mk_surjective y
    exact Quotient.sound (Relation.EqvGen.rel _ _ (exists_isTwistedIso c.2 c'.2))⟩
  obtain ⟨x⟩ : Nonempty (Quotient (GaugeAnalysis.classSetoid torusData)) :=
    ⟨Quotient.mk _ ⟨circleConnection, zero_mem_criticalSet _⟩⟩
  refine ⟨e.trans (Finsupp.uniqueAddEquiv x), fun p => ?_⟩
  obtain ⟨σ, hσ⟩ := he p
  have h : Finsupp.single (Quotient.mk (GaugeAnalysis.classSetoid torusData) p.point) (σ : ℤ) x = σ :=
    Finsupp.single_apply.trans (if_pos (Subsingleton.elim _ _))
  show IsUnit (e (SignedQuotient.point _ p) x)
  rw [hσ, h]
  exact σ.isUnit

/-- **The homology of the flat three-torus is `ℤ`** for the gauge group enlarged by the dual of a
torus that meets the circle once. -/
theorem homology_equiv_int : Nonempty (torusData.homology ≃+ ℤ) := by
  obtain ⟨e⟩ := GaugeAnalysis.nonempty_twistedHomology_equiv_chain torusData
    (not_isIncidence actsFreely_thirdTorus)
  obtain ⟨e', -⟩ := exists_chain_equiv
  exact ⟨e.trans e'⟩

/-- **For the trivial group the homology of the flat three-torus is `ℤ²`.** -/
theorem homology_equiv_prod : Nonempty (torusDataBot.homology ≃+ ℤ × ℤ) := by
  obtain ⟨e⟩ := GaugeAnalysis.nonempty_twistedHomology_equiv_chain torusDataBot
    (not_isIncidence (actsFreely_bot actsFreely_thirdTorus))
  obtain ⟨e', -⟩ := exists_equiv_chain_bot torusDataBot rfl
    fun c => (exists_framing c.2).elim fun b hb => ⟨⟨c, b, hb⟩, rfl⟩
  let x : torusDataBot.CriticalPoint := ⟨circleConnection, zero_mem_criticalSet _⟩
  let y : torusDataBot.CriticalPoint := ⟨flippedConnection, zero_mem_criticalSet _⟩
  let f : Fin 2 → Quotient (GaugeAnalysis.classSetoid torusDataBot) :=
    ![Quotient.mk _ x, Quotient.mk _ y]
  have hxy : f 0 ≠ f 1 := fun h => by
    obtain ⟨τ, hτ⟩ := eqvGen_isIso (Quotient.exact h)
    exact flippedConnection_not_isIso τ hτ
  have hf : Function.Bijective f := by
    refine ⟨fun i j h => ?_, fun z => ?_⟩
    · fin_cases i <;> fin_cases j
      exacts [rfl, absurd h hxy, absurd h.symm hxy, rfl]
    · obtain ⟨c, rfl⟩ := Quotient.mk_surjective z
      rcases isIso_circleConnection_or c.2 with ⟨τ, h⟩ | ⟨τ, h⟩
      · exact ⟨0, (Quotient.sound (Relation.EqvGen.rel _ _
          ⟨τ, GaugeAnalysis.isTwistedIso_of_isIso _ h⟩)).symm⟩
      · exact ⟨1, (Quotient.sound (Relation.EqvGen.rel _ _
          ⟨τ, GaugeAnalysis.isTwistedIso_of_isIso _ h⟩)).symm⟩
  exact ⟨(e.trans e').trans ((Finsupp.domCongr (Equiv.ofBijective f hf).symm).trans
    ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 2)).trans
      (LinearEquiv.finTwoArrow ℤ ℤ)).toAddEquiv)⟩

end FarTopology.Excision.TorusValue

end
