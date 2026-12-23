/-
A degenerate critical connection on a bundle without frames on the given charts.
-/
import Canon.Lemmas.SharedLemmasB.TrivialInstantons
import Canon.Lemmas.GaugeAnalysis.CritFinite.NondegenerateParallel
import Canon.Lemmas.GaugeAnalysis.ExcisionDataExample.SumAtlas
import Canon.Lemmas.GaugeAnalysis.WideTorus
import Canon.Lemmas.Supplements.InstantonWeb.Restriction

/-!
# Bundles without frames on the given charts

Take the disjoint union of a manifold and the three-torus, marked along the third circle of the
torus.  With a wide chart of the torus there is no marked connection over the charts of the union:
the marked bundles have no frames there.  Over the charts of radius one half there is one, which is
trivial over the first manifold.  It is flat, and the constant sections over the first manifold make
it degenerate.  So no metric is good without perturbation.

## Main definitions

* `Supplements.WideSum.marked`: a marked connection, next to the trivial one.

## Main results

* `Supplements.WideSum.isEmpty_markedConnection`: the union has no marked connection over its
  charts.
* `Supplements.WideSum.not_isGoodUpTo`: no metric is good.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.ExcisionDataExample
open SharedLemmasB.TrivialInstantons

noncomputable section

namespace Supplements.WideSum

variable {M M' : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  (A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)) {B : BifoldAtlas 3 (𝓡 3) M' (∅ : Set M')}
  {C : Set M'}

/-- A bundle over the second part, next to the trivial bundle over the first. -/
def bundle (P : BifoldBundle B) : BifoldBundle (sumAtlas A B) where
  transition
    | .inr i, .inr j => P.transition i j
    | _, _ => fun _ _ => 1
  isRotation := by
    rintro (i | i) (j | j) x y hx hy e
    · exact isRotation_one
    · exact isRotation_one
    · exact isRotation_one
    · exact P.isRotation i j x y hx hy (Sum.inr_injective e)
  transition_self := by
    rintro (i | i) x hx
    · rfl
    · exact P.transition_self i x hx
  transition_comp := by
    rintro (i | i) (j | j) (l | l) x y z hx hy hz e e'
    · exact one_mul 1
    · exact one_mul 1
    · exact one_mul 1
    · exact absurd e Sum.inl_ne_inr
    · exact one_mul 1
    · exact absurd e Sum.inr_ne_inl
    · exact absurd e' Sum.inr_ne_inl
    · exact P.transition_comp i j l x y z hx hy hz (Sum.inr_injective e) (Sum.inr_injective e')
  exists_extension := by
    rintro (i | i) (j | j) V ψ h
    · exact ⟨fun _ => 1, contDiffOn_const, fun _ _ _ => rfl⟩
    · exact ⟨fun _ => 1, contDiffOn_const, fun _ _ _ => rfl⟩
    · exact ⟨fun _ => 1, contDiffOn_const, fun _ _ _ => rfl⟩
    · exact P.exists_extension i j V ψ (isLift_right h)
  nontrivial_action := by
    rintro (i | i) x hx s hs h1 h
    · exact absurd (isFree_of_mem_domain A hx s hs h) h1
    · exact P.nontrivial_action i x hx s hs h1 h

/-- A lift over the second part, next to that of the trivial bundle. -/
def lift {P : BifoldBundle B} (L : SpinLift P (univ \ (∅ ∪ C))) :
    SpinLift (bundle A P) (univ \ (∅ ∪ Sum.inr '' C)) where
  pieces := range (fun i => (Sum.inl i, A.domain i)) ∪ toUnion '' L.pieces
  isOpen_piece := by
    rintro _ (⟨i, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨A.isOpen_domain i, fun x hx => ⟨⟨hx, isFree_of_mem_domain A hx⟩, by simp⟩⟩
    · refine ⟨(L.isOpen_piece p hp).1, fun x hx => ⟨((L.isOpen_piece p hp).2 x hx).1, ?_⟩⟩
      simpa using ((L.isOpen_piece p hp).2 x hx).2
  exists_piece := by
    rintro (m | m) hm
    · obtain ⟨i, x, hx, h⟩ := A.exists_chart m
      exact ⟨_, .inl ⟨i, rfl⟩, x, hx, congrArg Sum.inl h⟩
    · obtain ⟨p, hp, x, hx, h⟩ := L.exists_piece m (by simpa using hm)
      exact ⟨_, .inr ⟨p, hp, rfl⟩, x, hx, congrArg Sum.inr h⟩
  lift := extendPair L.lift
  liftsRotation := by
    rintro _ (⟨i, rfl⟩ | ⟨p, hp, rfl⟩) _ (⟨j, rfl⟩ | ⟨q, hq, rfl⟩) x hx y hy e
    · exact FlatModel.liftsRotation_one
    · exact FlatModel.liftsRotation_one
    · exact FlatModel.liftsRotation_one
    · exact L.liftsRotation p hp q hq x hx y hy (Sum.inr_injective e)
  lift_comp := by
    rintro _ (⟨i, rfl⟩ | ⟨p, hp, rfl⟩) _ (⟨j, rfl⟩ | ⟨q, hq, rfl⟩) _ (⟨l, rfl⟩ | ⟨o, ho, rfl⟩)
      x hx y hy z hz e e'
    · exact one_mul 1
    · exact one_mul 1
    · exact one_mul 1
    · exact absurd e Sum.inl_ne_inr
    · exact one_mul 1
    · exact absurd e Sum.inr_ne_inl
    · exact absurd e' Sum.inr_ne_inl
    · exact L.lift_comp p hp q hq o ho x hx y hy z hz (Sum.inr_injective e) (Sum.inr_injective e')
  continuousOn_lift := by
    rintro _ (⟨i, rfl⟩ | ⟨p, hp, rfl⟩) _ (⟨j, rfl⟩ | ⟨q, hq, rfl⟩) V ψ h
    · exact continuousOn_const
    · exact continuousOn_const
    · exact continuousOn_const
    · exact L.continuousOn_lift p hp q hq V ψ (isLift_right h)

/-- A marking of the second part is one of the union. -/
theorem isMarking_lift {P : BifoldBundle B} {L : SpinLift P (univ \ (∅ ∪ C))}
    (hL : L.IsMarking univ C) : (lift A L).IsMarking univ (Sum.inr '' C) := by
  refine ⟨rfl, ?_⟩
  rintro _ ⟨⟨⟨m, hm, rfl⟩, -⟩, -⟩
  obtain ⟨⟨-, k, hk, hc⟩, h⟩ := hL.2 m ⟨⟨hm, mem_univ m⟩, notMem_empty m⟩
  refine ⟨⟨by simp, k, hk, .of_isOpenEmbedding .inr <| by
    rwa [preimage_image_eq _ Sum.inr_injective]⟩, fun N hN hmN _ L' ⟨u, h1, h2, h3⟩ => ?_⟩
  have hT : ∀ {y : M'}, y ∈ (Sum.inr ⁻¹' N : Set M') \ C →
      (Sum.inr y : M ⊕ M') ∈ N \ Sum.inr '' C :=
    fun hy => ⟨hy.1, fun h => hy.2 ((Sum.inr_injective.mem_set_image).1 h)⟩
  exact h (Sum.inr ⁻¹' N) (hN.preimage continuous_inr) hmN (fun y _ => ⟨mem_univ y, notMem_empty y⟩)
    (restrictSpin L' fun _ => Iff.rfl) ⟨fun p q => u (toUnion p) (toUnion q),
      fun p hp q hq x hx y hy e ht => h1 _ (.inr ⟨p, hp, rfl⟩) _ hq x hx y hy (congrArg Sum.inr e)
        (hT ht),
      fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e1 e2 ht =>
        h2 _ (.inr ⟨p, hp, rfl⟩) _ (.inr ⟨p', hp', rfl⟩) _ hq _ hq' x hx x' hx' y hy y' hy'
          (congrArg Sum.inr e) (congrArg Sum.inr e1) (congrArg Sum.inr e2) (hT ht),
      fun p hp q hq V ψ hl => (h3 _ (.inr ⟨p, hp, rfl⟩) _ hq V ψ (isLift_union_right hl)).mono
        fun r hr => ⟨hr.1, hr.2.1, hT hr.2.2⟩⟩

/-- **A marked connection over the second part, next to the trivial one** over the first. -/
def marked (c : MarkedConnection B univ C) :
    MarkedConnection (sumAtlas A B) univ (Sum.inr '' C) where
  bundle := bundle A c.bundle
  form := Sum.elim 0 c.form
  isConnection := by
    obtain ⟨h1, h2, h3, h4⟩ := c.isConnection
    obtain ⟨t1, t2, t3, t4⟩ := isConnection_trivial (A := A)
    refine ⟨Sum.rec t1 h1, Sum.rec t2 h2, Sum.rec t3 h3, ?_⟩
    rintro (i | i) (j | j) V ψ h r hr hf μ
    · exact t4 i j V ψ (isLift_left h) r hr hf μ
    · exact absurd (h.2.2.2.2 r hr) Sum.inr_ne_inl
    · exact absurd (h.2.2.2.2 r hr) Sum.inl_ne_inr
    · exact h4 i j V ψ (isLift_right h) r hr hf μ
  spin := lift A c.spin
  isMarking := isMarking_lift A c.isMarking

/-- **There is no marked connection** over the charts of the union with a wide chart. -/
theorem isEmpty_markedConnection : IsEmpty
    (MarkedConnection (sumAtlas A WideTorus.atlas) univ (Sum.inr '' TwistedTorus.dualCircle)) := by
  rw [show Sum.inr '' TwistedTorus.dualCircle =
    (Sum.inl '' ∅ ∪ Sum.inr '' TwistedTorus.dualCircle : Set (M ⊕ _)) by simp]
  refine ⟨fun c => WideTorus.isEmpty_markedConnection.false ⟨restrictBundle c.bundle,
    fun j => c.form (Sum.inr j), ?_, restrictSpin c.spin inr_mem_off,
      isMarking_restrictSpin c.isMarking⟩⟩
  obtain ⟨h1, h2, h3, h4⟩ := c.isConnection
  exact ⟨fun j => h1 (Sum.inr j), fun j => h2 (Sum.inr j), fun j => h3 (Sum.inr j),
    fun i j V ψ hl => h4 _ _ V ψ (isLift_union_right hl)⟩

/-- **No metric is good without perturbation**: over smaller charts there is a degenerate critical
connection. -/
theorem not_isGoodUpTo [Nonempty M] (g : BifoldMetric (sumAtlas A WideTorus.atlas)) (k : ℤ) :
    ¬ IsGoodUpTo g ([] : Perturbation (sumAtlas A WideTorus.atlas) univ
      (Sum.inr '' TwistedTorus.dualCircle)) k := fun h => by
  have hf : (sumAtlas A InstantonFloer.Admissible.TorusModel.atlas).IsRestriction
      (sumAtlas A WideTorus.atlas) (Sum.map id WideTorus.Sheet.ball) :=
    Sum.rec (fun _ => ⟨subset_rfl, fun _ _ => rfl⟩) fun u => ⟨(WideTorus.isRestriction_atlas u).1,
      fun x hx => congrArg Sum.inr ((WideTorus.isRestriction_atlas u).2 hx)⟩
  let c := marked A TwistedTorus.circleConnection
  have h0 : c.form = 0 := funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have hc : c.form ∈ criticalForms (restrictedMetric hf g) ([] : Perturbation _ univ _) c.spin := by
    refine ⟨c.isConnection, fun i x _ => ?_⟩
    simp only [vectorField, FlatModel.gradient_nil_eq, h0, add_zero]
    funext μ
    simp [starTwo, curvature, pderiv]
  have h1 := (h _ _ (restrictedMetric hf g) hf (fun _ _ _ => rfl) c hc).1
  have hz := isZeroForm_constantSection (A := A) (star_soBasis 0)
  have h2 : (Sum.elim (constantSection A (soBasis 0)) 0 :
      FrameZeroForm (sumAtlas A InstantonFloer.Admissible.TorusModel.atlas)) = 0 := by
    refine eq_zero_of_covDeriv_eq_zero h1 (P := c.bundle) ⟨Sum.rec hz.1 fun _ => contDiffOn_const,
      Sum.rec hz.2.1 fun _ _ _ => rfl, Sum.rec hz.2.2.1 fun _ _ =>
        (star_zero End3).trans neg_zero.symm, ?_⟩ ?_
    · rintro (i | i) (j | j) V ψ h r hr hf
      · exact hz.2.2.2 i j V ψ (isLift_left h) r hr hf
      · exact absurd (h.2.2.2.2 r hr) Sum.inr_ne_inl
      · exact absurd (h.2.2.2.2 r hr) Sum.inl_ne_inr
      · simp
    · rintro (i | i) x hx <;> funext μ
      · have e : constantSection A (soBasis 0) i =ᶠ[𝓝 x] fun _ => soBasis 0 :=
          Filter.eventually_of_mem ((A.isOpen_domain i).mem_nhds hx) fun z hz =>
            constantSection_apply hz
        simp [covDeriv, h0, pderiv, e.fderiv_eq]
      · simp [covDeriv, h0, pderiv]
  obtain ⟨i, x, hx, -⟩ := A.exists_chart (Classical.arbitrary M)
  have e : constantSection A (soBasis 0) i x = 0 := congrFun (congrFun h2 (Sum.inl i)) x
  rw [constantSection_apply hx] at e
  have := congrArg (fun a : End3 => a (EuclideanSpace.single 1 1) 2) e
  simp [soBasis] at this

end Supplements.WideSum
