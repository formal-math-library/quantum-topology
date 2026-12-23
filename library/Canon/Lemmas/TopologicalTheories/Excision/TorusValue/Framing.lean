/-
The flat generator of the twisted complex of the three-torus has a framing.
-/
import Canon.Lemmas.GaugeAnalysis.TorusFraming.Twisted
import Canon.Lemmas.GaugeAnalysis.TwistedTorusData

/-!
# Orienting the flat connection of the twisted three-torus

The extended Hessian of a connection of the flat torus is linear for the complex structure of the
field along the third axis, so its complex linear part is the Hessian itself.  So the operator of
the twisted flat connection is invariant under translation, and it is bijective on the sections of
the source: the border without equations and unknowns orients the connection.

## Main results

* `FarTopology.Excision.TorusValue.homotopyHessian_axisUp`: the complex linear part.
* `FarTopology.Excision.TorusValue.isFraming_zero`: the framing of the flat connection.
-/

open Set
open scoped ContDiff
open InstantonWeb InstantonWeb.FlatModel
open InstantonFloer.Admissible.TorusModel (Torus atlas metric gram_metric)
open GaugeAnalysis.TwistedTorus (bundle axisUp)
open GaugeAnalysis.TorusParity (along extendedHessian_apply pderiv_neg neg_mul_of_end mul_neg_of_end)
open GaugeAnalysis.WebIndexValue (Quadruples pairOf opOf slot component periodSign fieldOf
  cylinderOp linearizedOperator_pairOf eq_of_agreeOnCharts)
open GaugeAnalysis.TorusFraming (IsTameTwisted isTameTwisted_component
  pairOf_mem_weightedSections_twisted exists_cylinderOp_eq_twisted cylinderOp_sub
  eq_zero_of_cylinderOp_eq_zero_twisted)
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.Excision.TorusValue

/-- The complex structure of the field along the third axis. -/
theorem pairI_axisUp (u : FramePair atlas) :
    axisUp.pairI u = (fun i x => -u.2 i x 2, fun i x => ![-u.2 i x 1, u.2 i x 0, u.1 i x]) := by
  refine Prod.ext ?_ ?_
  · funext i x
    simp [OrbifoldField.pairI, axisUp, zero_smul_end]
  · funext i x μ
    fin_cases μ <;>
      simp [OrbifoldField.pairI, OrbifoldField.flat, axisUp, starTwo, gram_metric,
        Matrix.one_apply, zero_smul_end]

variable {w : Set Torus} {P : BifoldBundle atlas} (L : SpinLift P (univ \ (∅ ∪ w)))
  (B : FrameOneForm atlas)

/-- The Hessian of a connection is complex linear. -/
theorem pairI_extendedHessian_pairI (u : FramePair atlas) :
    axisUp.pairI (extendedHessian metric ([] : Perturbation atlas univ w) L B (axisUp.pairI u)) =
      -extendedHessian metric ([] : Perturbation atlas univ w) L B u := by
  simp only [pairI_axisUp]
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · simp [extendedHessian_apply, along, pderiv_neg, mul_neg_of_end, neg_mul_of_end,
      Fin.sum_univ_three]
    module
  · fin_cases μ <;> simp [extendedHessian_apply, along, pderiv_neg, mul_neg_of_end,
      neg_mul_of_end, Fin.sum_univ_three] <;> module

/-- So its complex linear part is the Hessian itself. -/
theorem homotopyHessian_axisUp (s : ℝ) (u : FramePair atlas) :
    homotopyHessian axisUp ([] : Perturbation atlas univ w) L s B u =
      extendedHessian metric ([] : Perturbation atlas univ w) L B u := by
  show (1 - s / 2) • _ - (s / 2) • axisUp.pairI (extendedHessian metric _ L B (axisUp.pairI u)) = _
  rw [pairI_extendedHessian_pairI]
  module

/-- The operator at zero components, componentwise. -/
theorem endOperator_pairOf (L : SpinLift bundle (univ \ (∅ ∪ w))) {F : Quadruples}
    (hF : ∀ k l, ContDiff ℝ ∞ (F k l)) :
    endOperator axisUp ([] : Perturbation atlas univ w) L 0 (pairOf F) = pairOf (opOf F) := by
  funext t
  have h := linearizedOperator_pairOf L hF t
  simp only [endOperator, pathOperator, homotopyHessian_axisUp]
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  all_goals by_cases hx : x ∈ atlas.domain i
  · simp only [restrictToCharts, if_pos hx]
    exact (h i x hx).1
  · simp [restrictToCharts, hx, pairOf, fieldOf]
  · simp only [restrictToCharts, if_pos hx]
    exact congrFun (h i x hx).2 μ
  · simp [restrictToCharts, hx, pairOf, fieldOf]

/-- The first order operator of the cylinder is bijective on tame twisted quadruples. -/
theorem existsUnique_cylinderOp {s : GaugeAnalysis.WebIndexValue.SignTwist}
    {g : Fin 4 → GaugeAnalysis.WebIndexValue.SpaceTime → ℝ} (hg : IsTameTwisted s g) :
    ∃! F, IsTameTwisted s F ∧ cylinderOp F = g := by
  obtain ⟨G, hG, he⟩ := exists_cylinderOp_eq_twisted hg
  refine ⟨G, ⟨hG, funext fun k => funext (he k)⟩, fun F ⟨hF, hFe⟩ => ?_⟩
  have hd : IsTameTwisted s fun k p => F k p - G k p :=
    ⟨fun k => by simpa [sub_eq_add_neg] using (hF.1 k).add (hG.1 k).neg, fun k t x n => by
      simp only [hF.2 k t x n, hG.2 k t x n]
      ring⟩
  have hz := eq_zero_of_cylinderOp_eq_zero_twisted hd fun k p => by
    rw [cylinderOp_sub (fun j => (hF.1 j).1) (fun j => (hG.1 j).1), hFe, he, sub_self]
  exact funext fun k => funext fun p => sub_eq_zero.1 (congrFun (congrFun hz k) p)

/-- **The operator of the twisted flat connection is bijective** on the orienting sections. -/
theorem existsUnique_endOperator (L : SpinLift bundle (univ \ (∅ ∪ w))) {v : PairPaths atlas}
    (hv : v ∈ orientingSections bundle) :
    ∃! u, u ∈ orientingSections bundle ∧
      endOperator axisUp ([] : Perturbation atlas univ w) L 0 u = v := by
  choose F hF hu using fun l => existsUnique_cylinderOp (isTameTwisted_component hv l)
  let G : Quadruples := fun k l => F l k
  have hG : ∀ l, IsTameTwisted (periodSign l) fun k => G k l := fun l => (hF l).1
  have e : opOf G = fun k => component (slot v k) :=
    funext fun k => funext fun l => congrFun (hF l).2 k
  refine ⟨pairOf G, ⟨pairOf_mem_weightedSections_twisted hG, ?_⟩, fun u ⟨hu', hue⟩ => ?_⟩
  · rw [endOperator_pairOf L fun k l => ((hG l).1 k).1, e,
      GaugeAnalysis.WebIndexValue.pairOf_component hv.1]
  · let U : Quadruples := fun k => component (slot u k)
    have hU : ∀ l, IsTameTwisted (periodSign l) fun k => U k l := isTameTwisted_component hu'
    have hUu : pairOf U = u := GaugeAnalysis.WebIndexValue.pairOf_component hu'.1
    have he := endOperator_pairOf L (F := U) fun k l => ((hU l).1 k).1
    rw [hUu, hue, ← GaugeAnalysis.WebIndexValue.pairOf_component hv.1] at he
    have hop : (fun k => component (slot v k)) = opOf U :=
      eq_of_agreeOnCharts fun t i x _ => by rw [he]; exact ⟨rfl, rfl⟩
    rw [← hUu]
    refine congrArg pairOf (funext fun k => funext fun l => ?_)
    exact congrFun (hu l (fun j => U j l)
      ⟨hU l, funext fun j => (congrFun (congrFun hop j) l).symm⟩) k

/-- **The border without equations and unknowns orients the flat connection.** -/
theorem isFraming_zero (L : SpinLift bundle (univ \ (∅ ∪ w))) :
    Border.IsFraming (⟨0, 0, fun j => j.elim0, fun _ i => i.elim0, 0⟩ :
        Border (PairPaths atlas) (PairPaths atlas))
      (endOperator axisUp ([] : Perturbation atlas univ w) L 0)
      (orientingSections bundle) (orientingSections bundle) (pointEvaluations atlas) := by
  refine ⟨fun j => j.elim0, fun i => i.elim0, fun _ _ _ _ => funext fun i => i.elim0,
    fun _ _ _ => funext fun i => i.elim0, fun f hf y => ?_⟩
  obtain ⟨u, ⟨hu, he⟩, huniq⟩ := existsUnique_endOperator L hf
  refine ⟨(u, Fin.elim0), ⟨hu, Prod.ext ?_ (funext fun i => i.elim0)⟩, fun q ⟨hq, hqe⟩ => ?_⟩
  · simpa [Border.extend] using he
  · have h1 := congrArg Prod.fst hqe
    exact Prod.ext (huniq q.1 ⟨hq, by simpa [Border.extend] using h1⟩) (funext fun i => i.elim0)

end FarTopology.Excision.TorusValue

end
