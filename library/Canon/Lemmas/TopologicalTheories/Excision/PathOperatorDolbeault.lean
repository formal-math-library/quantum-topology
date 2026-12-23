/-
The complex linear end of the operators which orient trajectories is `∂̄ + ∂̄*` up to order zero.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ComplexPath
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.OrderZero
import Canon.Lemmas.InstantonFloer.Admissible.CylinderOperator
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.FieldTerms

/-!
# The complex linear operator over the cylinder on a bifold

A field `ξ` of length one on a closed oriented bifold gives an almost complex structure of the
cylinder, and with it the operator `∂̄_B + ∂̄_B*` for a path `B` of connections.  The operator
`FarTopology.Excision.pathOperator` with the parameter one is `∂̄_B + ∂̄_B*` plus a complex linear
term of order zero: the complex linear part of the derivative of the perturbation and a real matrix.

## Main definition

* `FarTopology.Excision.orderZeroTerm`: the term.

## Main results

* `FarTopology.Excision.pathOperator_one_eq`: the operator with the parameter one.
* `FarTopology.Excision.orderZeroTerm_pairI`: the term is complex linear.
* `FarTopology.Excision.isOrderZero_orderZeroTerm`: the term has order zero.
* `FarTopology.Excision.exists_isOrderZero_pathOperator_eq`: **the comparison of the operators.**
-/

open scoped Manifold ContDiff
open Set InstantonWeb InstantonWeb.Dolbeault
open GaugeAnalysis (pairForms)
open GaugeAnalysis.TwistedOrientation (pairI_add pairI_mem_pairForms pairI_restrictToCharts pairI_smul
  restrictToCharts_add restrictToCharts_smul restrictToCharts_sub)
open InstantonFloer.Admissible
open FurtherProofs.Orbifold.Official (restrictToCharts_eq_self)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.Excision

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {K w : Set Y} {A : BifoldAtlas 3 I Y K}
  {g : BifoldMetric A} (ξ : OrbifoldField g) (π : Perturbation A univ w) {P : BifoldBundle A}
  (L : SpinLift P (univ \ (K ∪ w)))

/-- The difference between `FarTopology.Excision.pathOperator` with the parameter one and
`∂̄_B + ∂̄_B*` at one time, where the path is at the connection `B`: the complex linear part of the
derivative of the perturbation minus a real matrix, which is made of the first derivatives of the
metric and of the field. -/
def orderZeroTerm (B : FrameOneForm A) (u : FramePair A) : FramePair A :=
  restrictToCharts ((2 : ℝ)⁻¹ • ((0, π.gradientDeriv g L B u.2) -
    ξ.pairI (0, π.gradientDeriv g L B (ξ.pairI u).2)) - sliceTerm g ξ.toFun u)

/-- The complex linear part of the extended Hessian. -/
private theorem homotopyHessian_one (B : FrameOneForm A) (u : FramePair A) :
    homotopyHessian ξ π L 1 B u = (2 : ℝ)⁻¹ • (hessian g B u -
      fieldI g ξ.toFun (hessian g B (fieldI g ξ.toFun u))) + (2 : ℝ)⁻¹ •
        ((0, π.gradientDeriv g L B u.2) - ξ.pairI (0, π.gradientDeriv g L B (ξ.pairI u).2)) := by
  have h (v : FramePair A) : extendedHessian g π L B v =
      hessian g B v + (0, π.gradientDeriv g L B v.2) :=
    Prod.ext (add_zero _).symm (add_sub_right_comm _ _ _)
  have hI (v : FramePair A) : fieldI g ξ.toFun v = ξ.pairI v := rfl
  rw [homotopyHessian, h, h, pairI_add, hI, hI]
  module

/-- Pairs which agree on the charts have one restriction. -/
private theorem restrictToCharts_congr {u v : FramePair A}
    (h : ∀ i, ∀ x ∈ A.domain i, u.1 i x = v.1 i x ∧ u.2 i x = v.2 i x) :
    restrictToCharts u = restrictToCharts v := by
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;> by_cases hx : x ∈ A.domain i
  · simpa [restrictToCharts, hx] using (h i x hx).1
  · simp [restrictToCharts, hx]
  · simpa [restrictToCharts, hx] using congrFun (h i x hx).2 μ
  · simp [restrictToCharts, hx]

/-- **The operator with the parameter one is `∂̄_B + ∂̄_B*`** plus the term
`FarTopology.Excision.orderZeroTerm`, for every path `B`. -/
theorem pathOperator_one_eq (B : ℝ → FrameOneForm A) {u : PairPaths A}
    (hu : u ∈ orientingSections P) (t : ℝ) : pathOperator ξ π L B (fun _ => 1) u t =
      restrictToCharts (cylinderOperator g ξ.toFun B u t) + orderZeroTerm ξ π L (B t) (u t) := by
  rw [pathOperator, homotopyHessian_one, orderZeroTerm, ← restrictToCharts_add]
  refine restrictToCharts_congr fun i x hx => ?_
  have hd := isDifferentiableAt_of_contDiffOn hx (hu.2.1 i) t
  have hξ : DifferentiableAt ℝ (ξ.toFun i) x :=
    ((ξ.contDiffOn_toFun i).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ (fun y : Coord 3 => (t, y)) x :=
    (differentiableAt_const t).prodMk differentiableAt_id
  obtain ⟨h1, h2⟩ := cylinderOperator_apply hx hξ (ξ.unit i x hx) hd B
  obtain ⟨h3, h4⟩ := sliceOperator_eq hx hξ (ξ.unit i x hx) (u := u t)
    (DifferentiableAt.comp (g := fun p : ℝ × Coord 3 => (u p.1).1 i p.2) x hd.1 hc)
    (fun μ => DifferentiableAt.comp (g := fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) x (hd.2 μ) hc)
    (B t)
  constructor
  · simp only [Prod.fst_add, Prod.fst_sub, Pi.add_apply, Pi.sub_apply, h1, h3]
    simp only [timeDerivative]
    abel
  · funext μ
    simp only [Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, h2, h4]
    simp only [timeDerivative]
    abel

/-- **The term is complex linear.** -/
theorem orderZeroTerm_pairI (B : FrameOneForm A) {u : FramePair A} (hu : u ∈ pairForms P) :
    orderZeroTerm ξ π L B (ξ.pairI u) = ξ.pairI (orderZeroTerm ξ π L B u) := by
  have h1 : π.gradientDeriv g L B (-u.2) = -π.gradientDeriv g L B u.2 := by
    funext i x μ
    have h := deriv_comp_neg (fun s : ℝ => π.gradient g L (B + s • u.2) i x μ) 0
    simp only [neg_zero, neg_smul, ← smul_neg] at h
    exact h
  have h2 : ((0, -π.gradientDeriv g L B u.2) : FramePair A) =
      (-1 : ℝ) • (0, π.gradientDeriv g L B u.2) :=
    Prod.ext (smul_zero _).symm (neg_one_smul ℝ _).symm
  have h3 (v : FramePair A) :
      restrictToCharts (ξ.pairI (ξ.pairI v)) = restrictToCharts ((-1 : ℝ) • v) := by
    rw [neg_one_smul]
    exact restrictToCharts_congr fun i x hx =>
      have h := fieldI_fieldI hx (ξ.unit i x hx) v
      ⟨h.1, funext h.2⟩
  have h4 : restrictToCharts (sliceTerm g ξ.toFun (ξ.pairI u)) =
      restrictToCharts (ξ.pairI (sliceTerm g ξ.toFun u)) :=
    restrictToCharts_congr fun i x hx =>
      have hn := (A.isOpen_domain i).mem_nhds hx
      sliceTerm_fieldI hx (((ξ.contDiffOn_toFun i).contDiffAt hn).differentiableAt (by simp))
        (Filter.eventually_of_mem hn (ξ.unit i)) u
  have h5 (v v' : FramePair A) : ξ.pairI (v - v') = ξ.pairI v - ξ.pairI v' := by
    rw [eq_sub_iff_add_eq, ← pairI_add, sub_add_cancel]
  simp only [orderZeroTerm, pairI_restrictToCharts, h5, pairI_smul, restrictToCharts_sub,
    restrictToCharts_smul, h3, h4, pairI_pairI ξ hu, Prod.snd_neg, h1, h2]
  module

/-- Operators which agree on the smooth sections with compact support have order zero together. -/
private theorem isOrderZero_congr {Z Z' : PairPaths A → PairPaths A} (h : IsOrderZero P Z)
    (hZ : ∀ φ ∈ testSections P, Z' φ = Z φ) : IsOrderZero P Z' where
  mem_testSections φ hφ := by
    rw [hZ φ hφ]
    exact h.mem_testSections φ hφ
  isLinearMap := by
    convert h.isLinearMap using 2 with φ
    exact hZ φ φ.2
  timeMul_eq θ hθ φ hφ := by
    rw [hZ φ hφ, hZ _ (timeMul_mem_testSections hθ hφ), h.timeMul_eq θ hθ φ hφ]
  exists_le K hK R k := (h.exists_le K hK R k).imp fun c hc φ hφ hR => by
    rw [hZ φ hφ]
    exact hc φ hφ hR

section Closed

variable [IsManifold I ∞ Y] [I.Boundaryless] [CompactSpace Y] [T2Space Y] (ho : A.IsOriented)
  {B : ℝ → FrameOneForm A} (hB : ∀ t, P.IsConnection (B t))
  (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => B q.1 i q.2 μ) (univ ×ˢ A.domain i))

include ho hB hs

/-- **The term has order zero** for every smooth path of connections on a closed oriented bifold. -/
theorem isOrderZero_orderZeroTerm : IsOrderZero P fun u t => orderZeroTerm ξ π L (B t) (u t) := by
  have hJ (u : FramePair A) (hu : u ∈ pairForms P) : fieldI g ξ.toFun u ∈ pairForms P :=
    pairI_mem_pairForms ξ ho hu
  have h1 := (isOrderZero_gradientDeriv g ho π L hB hs).complexPart
    (isOrderZero_fieldI ξ.contDiffOn_toFun hJ)
  have h2 := isOrderZero_sliceTerm ξ.contDiffOn_toFun hJ ho (hB 0) ξ.unit
  refine isOrderZero_congr (h1.add (h2.smul (-1))) fun φ hφ => funext fun t => ?_
  have h3 := restrictToCharts_eq_self ((h1.mem_testSections φ hφ).1 t)
  refine (restrictToCharts_sub _ _).trans ((congrArg (· - _) h3).trans ?_)
  rw [sub_eq_add_neg, ← neg_one_smul ℝ]
  rfl

/-- **The operator with the parameter one is `∂̄_B + ∂̄_B*` up to a complex linear term of order
zero**, for every metric, perturbation and field of length one on a closed oriented bifold and every
smooth path `B` of connections. -/
theorem exists_isOrderZero_pathOperator_eq : ∃ Z : PairPaths A → PairPaths A, IsOrderZero P Z ∧
    (∀ u ∈ orientingSections P, Z (fun t => ξ.pairI (u t)) = fun t => ξ.pairI (Z u t)) ∧
      ∀ u ∈ orientingSections P, pathOperator ξ π L B (fun _ => 1) u =
        fun t => restrictToCharts (cylinderOperator g ξ.toFun B u t) + Z u t :=
  ⟨_, isOrderZero_orderZeroTerm ξ π L ho hB hs,
    fun _ hu => funext fun t => orderZeroTerm_pairI ξ π L (B t) (hu.1 t),
    fun _ hu => funext fun t => pathOperator_one_eq ξ π L B hu t⟩

end Closed

end FarTopology.Excision
