/-
Complex linear operators along a path of connections and their complex orientation.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.Covariance
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.PairForms
import Canon.Lemmas.InstantonFloer.ComplexTransport
import Canon.Lemmas.InstantonFloer.Webs.CylinderSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Official.OrientingPaths

/-!
# The complex orientation along a path of connections

A unit vector field on a bifold makes the pairs of a section and a 1-form a complex vector space,
and `FarTopology.Excision.pathOperator` with the parameter one is complex linear.  So its complex
orientation corresponds to that of every complex linear operator which complex linear ones join to
it, for example the sums with the multiples of a complex linear term of order zero.

## Main definition

* `FarTopology.Excision.pairIHom`: the complex structure as a linear map.

## Main results

* `FarTopology.Excision.pairI_pairI`: it squares to minus one.
* `FarTopology.Excision.pathOperator_one_pairI`: the operator with the parameter one is complex
  linear.
* `FarTopology.Excision.eq_one_of_isComplexFraming`: the complex orientations agree.
-/

open scoped Manifold ContDiff
open Set InstantonWeb
open GaugeAnalysis (pairForms)
open GaugeAnalysis.TwistedOrientation
open InstantonWeb.Dolbeault (fieldI_fieldI)
open FurtherProofs.Orbifold.Official (orientingSubmodule eq_zero_of_pointEvaluations
  isLinearMap_pointEvaluations neg_comp_pairI_mem_pointEvaluations restrictToCharts_eq_self)
open SingularInstanton (Border TransportSign)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.Excision

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {K w : Set Y} {A : BifoldAtlas 3 I Y K}
  {P : BifoldBundle A} {g : BifoldMetric A} (ξ : OrbifoldField g) {u : FramePair A}

/-- The complex structure of a unit vector field as a linear map. -/
def pairIHom : FramePair A →ₗ[ℝ] FramePair A where
  toFun := ξ.pairI
  map_add' := pairI_add ξ
  map_smul' := pairI_smul ξ

/-- The complex structure squares to minus one on the charts. -/
private theorem restrictToCharts_pairI_pairI (u : FramePair A) :
    restrictToCharts (ξ.pairI (ξ.pairI u)) = -restrictToCharts u := by
  have h {i x} (hx : x ∈ A.domain i) : (ξ.pairI (ξ.pairI u)).1 i x = -u.1 i x ∧
      ∀ μ, (ξ.pairI (ξ.pairI u)).2 i x μ = -u.2 i x μ := fieldI_fieldI hx (ξ.unit i x hx) u
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;> by_cases hx : x ∈ A.domain i
  · simpa [restrictToCharts, hx] using (h hx).1
  · simp [restrictToCharts, hx]
  · simpa [restrictToCharts, hx] using (h hx).2 μ
  · simp [restrictToCharts, hx]

/-- **The complex structure squares to minus one.** -/
theorem pairI_pairI (hu : u ∈ pairForms P) : ξ.pairI (ξ.pairI u) = -u := by
  have h := restrictToCharts_pairI_pairI ξ u
  rwa [← pairI_restrictToCharts, ← pairI_restrictToCharts, restrictToCharts_eq_self hu] at h

section Sections

variable {D : Set (Coord 3)} {T : Set ℝ} {e : ℝ → ℝ}

/-- The smooth functions on the cylinder with the bound `e` on all derivatives. -/
private def boundedFunctions (hD : IsOpen D) (T : Set ℝ) (e : ℝ → ℝ) :
    Submodule ℝ (ℝ × Coord 3 → End3) where
  carrier := {F | ContDiffOn ℝ ∞ F (univ ×ˢ D) ∧ HasBounds D T e F}
  add_mem' h h' := ⟨h.1.add h'.1, h.2.add hD h.1 h'.1 h'.2⟩
  zero_mem' := ⟨contDiffOn_const, hasBounds_zero⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, h.2.smul hD h.1 c⟩

/-- Smooth functions of the point keep the bounds. -/
private theorem smul_mem_boundedFunctions {hD : IsOpen D} (he : ∀ t ∈ T, 0 ≤ e t)
    {c : Coord 3 → ℝ} (hc : ContDiffOn ℝ ∞ c D) {F : ℝ × Coord 3 → End3}
    (h : F ∈ boundedFunctions hD T e) : (fun p => c p.2 • F p) ∈ boundedFunctions hD T e := by
  have h1 : ContDiffOn ℝ ∞ (fun x => c x • (1 : End3)) D := hc.smul contDiffOn_const
  refine ⟨(hc.comp contDiff_snd.contDiffOn fun p hp => hp.2).smul h.1, ?_⟩
  convert h.2.mul hD h1 (contDiffOn_const (c := (1 : End3))) h.1 he using 2
  rw [mul_one, GaugeAnalysis.smul_mul_end3, one_mul]

/-- **The complex structure keeps the orienting sections.** -/
theorem pairI_mem_orientingSections (ho : A.IsOriented) {u : PairPaths A}
    (hu : u ∈ orientingSections P) : (fun t => ξ.pairI (u t)) ∈ orientingSections P := by
  rw [mem_orientingSections_iff] at hu ⊢
  obtain ⟨hu1, hu2, ⟨δ, hδ, hu3⟩, hu4⟩ := hu
  have key (i : A.Index) {T : Set ℝ} {e : ℝ → ℝ} (he : ∀ t ∈ T, 0 ≤ e t)
      (h : HasPairBounds T e u) :
      (fun p : ℝ × Coord 3 => (ξ.pairI (u p.1)).1 i p.2) ∈
          boundedFunctions (A.isOpen_domain i) T e ∧
        ∀ μ, (fun p : ℝ × Coord 3 => (ξ.pairI (u p.1)).2 i p.2 μ) ∈
          boundedFunctions (A.isOpen_domain i) T e := by
    have h1 : (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) ∈
        boundedFunctions (A.isOpen_domain i) T e := ⟨(hu2 i).1, (h i).1⟩
    have h2 (μ) : (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) ∈
        boundedFunctions (A.isOpen_domain i) T e := ⟨(hu2 i).2 μ, (h i).2 μ⟩
    have h3 (μ) := contDiffOn_flat ξ i μ
    constructor
    · convert neg_mem (sum_mem fun μ (_ : μ ∈ Finset.univ) =>
        smul_mem_boundedFunctions he (contDiffOn_euclidean.1 (ξ.contDiffOn_toFun i) μ) (h2 μ))
          using 1
      funext p
      simp [OrbifoldField.pairI]
    · intro μ
      convert add_mem (smul_mem_boundedFunctions he (h3 μ) h1) (smul_mem_boundedFunctions he
        ((GaugeAnalysis.contDiffOn_sqrt_det g i).inv fun x hx => (GaugeAnalysis.sqrt_det_pos g hx).ne')
          (sum_mem fun d (_ : d ∈ Finset.univ) => smul_mem_boundedFunctions he
            (g.contDiffOn_gram i μ d) (sub_mem
              (smul_mem_boundedFunctions he (h3 (d + 1)) (h2 (d + 2)))
              (smul_mem_boundedFunctions he (h3 (d + 2)) (h2 (d + 1)))))) using 1
      funext p
      simp [OrbifoldField.pairI, starTwo]
  have h1 (i) := key i (fun t _ => (Real.exp_pos _).le) hu3
  exact ⟨fun t => pairI_mem_pairForms ξ ho (hu1 t), fun i => ⟨(h1 i).1.1, fun μ => ((h1 i).2 μ).1⟩,
    ⟨δ, hδ, fun i => ⟨(h1 i).1.2, fun μ => ((h1 i).2 μ).2⟩⟩, fun η hη i =>
      have h2 := key i (fun t _ => (Real.exp_pos _).le) (hu4 η hη)
      ⟨h2.1.2, fun μ => (h2.2 μ).2⟩⟩

end Sections

variable {π : Perturbation A univ w} {L : SpinLift P (univ \ (K ∪ w))}

/-- The complex structure is constant in time. -/
private theorem timeDerivative_pairI {u : PairPaths A} (hu : u ∈ orientingSections P) (t : ℝ) :
    restrictToCharts (timeDerivative (fun s => ξ.pairI (u s)) t) =
      ξ.pairI (restrictToCharts (timeDerivative u t)) := by
  have hd {i x} (hx : x ∈ A.domain i) : DifferentiableAt ℝ (fun s => (u s).1 i x) t ∧
      ∀ μ, DifferentiableAt ℝ (fun s => (u s).2 i x μ) t := by
    have hn := (isOpen_univ.prod (A.isOpen_domain i)).mem_nhds (mk_mem_prod (mem_univ t) hx)
    have h {F : ℝ × Coord 3 → End3} (hF : ContDiffOn ℝ ∞ F (univ ×ˢ A.domain i)) :
        DifferentiableAt ℝ (fun s => F (s, x)) t :=
      ((hF.contDiffAt hn).differentiableAt (by simp)).comp t
        (differentiableAt_id.prodMk (differentiableAt_const x))
    exact ⟨h (hu.2.1 i).1, fun μ => h ((hu.2.1 i).2 μ)⟩
  rw [pairI_restrictToCharts]
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;>
  simp only [restrictToCharts] <;> split_ifs with hx <;> try rfl
  · exact (HasDerivAt.fun_sum fun μ _ =>
      ((hd hx).2 μ).hasDerivAt.fun_const_smul (ξ.toFun i x μ)).fun_neg.deriv
  · exact (((hd hx).1.hasDerivAt.fun_const_smul (ξ.flat i x μ)).fun_add
      ((HasDerivAt.fun_sum fun d _ => ((((hd hx).2 (d + 2)).hasDerivAt.fun_const_smul _).fun_sub
        (((hd hx).2 (d + 1)).hasDerivAt.fun_const_smul _)).fun_const_smul
          (g.gram i x μ d)).fun_const_smul _)).deriv

/-- The extended Hessian is odd. -/
private theorem extendedHessian_neg (C : FrameOneForm A) (hu : IsSmoothPair u) :
    restrictToCharts (extendedHessian g π L C (-u)) =
      -restrictToCharts (extendedHessian g π L C u) := by
  have h1 (v : FramePair A) : extendedHessian g π L C v =
      extendedHessian g ([] : Perturbation A univ w) L C v + (0, π.gradientDeriv g L C v.2) := by
    have h : Perturbation.gradientDeriv ([] : Perturbation A univ w) g L C v.2 = 0 := by
      funext i x μ
      simp [Perturbation.gradientDeriv, FlatModel.gradient_nil_eq]
    refine Prod.ext (add_zero _).symm ?_
    simp only [extendedHessian, h, Prod.snd_add]
    abel
  have h2 : π.gradientDeriv g L C (-u.2) = -π.gradientDeriv g L C u.2 := by
    funext i x μ
    have h := deriv_comp_neg (fun s : ℝ => π.gradient g L (C + s • u.2) i x μ) 0
    simp only [neg_zero, neg_smul, ← smul_neg] at h
    exact h
  have h3 (v : FramePair A) : restrictToCharts (-v) = -restrictToCharts v := by
    simpa using restrictToCharts_smul (-1) v
  have h4 : restrictToCharts (extendedHessian g ([] : Perturbation A univ w) L C (-u)) =
      restrictToCharts (-extendedHessian g ([] : Perturbation A univ w) L C u) := by
    simpa using restrict_extendedHessian_smul L (C := C) (g := g) (-1) hu
  have h5 : ((0, -π.gradientDeriv g L C u.2) : FramePair A) = -(0, π.gradientDeriv g L C u.2) := by
    simp
  rw [h1, h1 u, restrictToCharts_add, restrictToCharts_add, h4, h3, Prod.snd_neg, h2, h5, h3,
    neg_add]

/-- **The operator with the parameter one is complex linear.** -/
theorem pathOperator_one_pairI (B : ℝ → FrameOneForm A) {u : PairPaths A}
    (hu : u ∈ orientingSections P) :
    pathOperator ξ π L B (fun _ => 1) (fun t => ξ.pairI (u t)) =
      fun t => ξ.pairI (pathOperator ξ π L B (fun _ => 1) u t) := by
  funext t
  have h1 (v : FramePair A) : ξ.pairI (ξ.pairI (restrictToCharts v)) = -restrictToCharts v := by
    rw [pairI_restrictToCharts, pairI_restrictToCharts, restrictToCharts_pairI_pairI]
  have h2 := extendedHessian_neg (g := g) (π := π) (L := L) (B t) (isSmoothPair_apply hu t)
  have h3 (v v' : FramePair A) : ξ.pairI (v - v') = ξ.pairI v - ξ.pairI v' :=
    (pairIHom ξ).map_sub v v'
  have h4 (v : FramePair A) : ξ.pairI (-v) = -ξ.pairI v := (pairIHom ξ).map_neg v
  simp only [pathOperator, homotopyHessian, restrictToCharts_add, restrictToCharts_sub,
    restrictToCharts_smul, ← pairI_restrictToCharts, timeDerivative_pairI ξ hu,
    pairI_pairI ξ (hu.1 t), h2, pairI_add, pairI_smul, h1, h3, h4]
  module

variable {b c : Border (PairPaths A) (PairPaths A)} {s : ℤ}

/-- **Complex linear operators have corresponding complex orientations** if complex linear ones join
them. -/
theorem eq_one_of_isComplexFraming (ho : A.IsOriented) {D : ℝ → PairPaths A → PairPaths A}
    (hD : ∀ r ∈ Icc (0 : ℝ) 1, ∀ u ∈ orientingSections P,
      D r (fun t => ξ.pairI (u t)) = fun t => ξ.pairI (D r u t))
    (h : TransportSign D (orientingSections P) (orientingSections P) (pointEvaluations A) b c s)
    (hb : b.IsComplexFraming (D 0) (fun u t => ξ.pairI (u t)) (fun u t => ξ.pairI (u t))
      (orientingSections P) (orientingSections P) (pointEvaluations A))
    (hc : c.IsComplexFraming (D 1) (fun u t => ξ.pairI (u t)) (fun u t => ξ.pairI (u t))
      (orientingSections P) (orientingSections P) (pointEvaluations A)) : s = 1 := by
  let J : PairPaths A →ₗ[ℝ] PairPaths A := (pairIHom ξ).compLeft ℝ
  have h1 (u) (hu : u ∈ orientingSubmodule P) : J u ∈ orientingSubmodule P :=
    pairI_mem_orientingSections ξ ho hu
  have h2 (u) (hu : u ∈ orientingSubmodule P) : J (J u) = -u :=
    funext fun t => pairI_pairI ξ (hu.1 t)
  exact TransportSign.eq_one_of_isComplexFraming (U0 := orientingSubmodule P)
    (T0 := orientingSubmodule P) (K := J) (J := J) (J ∘ₗ (orientingSubmodule P).subtype).isLinear
    h1 h2 h1 h2 (fun q hq => ⟨fun u v => (isLinearMap_pointEvaluations hq).map_add u v,
      fun c u => (isLinearMap_pointEvaluations hq).map_smul c u⟩)
    (fun u hu => eq_zero_of_pointEvaluations hu.1) (fun q => neg_comp_pairI_mem_pointEvaluations ξ)
    hD h hb hc

/-- **The complex orientation** of the operator with the parameter one is that of every operator
which differs from it by a complex linear term. -/
theorem eq_one_of_isComplexFraming_pathOperator (ho : A.IsOriented) (B : ℝ → FrameOneForm A)
    {Z : PairPaths A → PairPaths A} (hZ : ∀ u ∈ orientingSections P,
      Z (fun t => ξ.pairI (u t)) = fun t => ξ.pairI (Z u t))
    (h : TransportSign (fun r u => pathOperator ξ π L B (fun _ => 1) u - (1 - r) • Z u)
      (orientingSections P) (orientingSections P) (pointEvaluations A) b c s)
    (hb : b.IsComplexFraming (fun u => pathOperator ξ π L B (fun _ => 1) u - Z u)
      (fun u t => ξ.pairI (u t)) (fun u t => ξ.pairI (u t)) (orientingSections P)
      (orientingSections P) (pointEvaluations A))
    (hc : c.IsComplexFraming (pathOperator ξ π L B fun _ => 1) (fun u t => ξ.pairI (u t))
      (fun u t => ξ.pairI (u t)) (orientingSections P) (orientingSections P)
      (pointEvaluations A)) : s = 1 := by
  refine eq_one_of_isComplexFraming ξ ho (fun r _ u hu => ?_) h (by simpa using hb)
    (by simpa using hc)
  rw [pathOperator_one_pairI ξ B hu, hZ u hu]
  funext t
  simp only [Pi.sub_apply, Pi.smul_apply, sub_eq_add_neg, ← neg_smul, pairI_add, pairI_smul]

end FarTopology.Excision
