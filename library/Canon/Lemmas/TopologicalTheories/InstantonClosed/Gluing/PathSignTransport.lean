/-
Signs of paths under changes of the sections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SwitchTheory
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.BorderSections
import Canon.Lemmas.InstantonFloer.Closed.GradientCovariance

/-!
# Signs of paths under changes of sections

A change of sections which commutes with translations and with the complex structure and
intertwines the operators of two paths carries signs to signs.  Conjugation by a gauge
transformation does this for a path of connections and its transform.

## Main results

* `FarTopology.InstantonClosed.IsPathSign.push`: changes of sections.
* `FarTopology.InstantonClosed.IsPathSign.gaugeTransform`: gauge transformations.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border TransportSign)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {L L' : ℝ → Pair M → Pair M} {bA fα fβ : Border (PairPath M) (PairPath M)} {s : ℤ}
  (C : BorderEquiv (orientationSubmodule e : Set (PairPath M))
    (orientationSubmodule e : Set (PairPath M)) (evalForms M)
    (orientationSubmodule e : Set (PairPath M))
    (orientationSubmodule e : Set (PairPath M)) (evalForms M))

/-- **A change of sections carries signs of paths.** -/
theorem IsPathSign.push
    (hshift : ∀ c u, shift c (C.unknown u) = C.unknown (shift c u) ∧
      shift c (C.rhs u) = C.rhs (shift c u))
    (hI : ∀ u, (fun t => pairI (C.unknown u t)) = C.unknown (fun t => pairI (u t)) ∧
      (fun t => pairI (C.rhs u t)) = C.rhs fun t => pairI (u t))
    (hop : ∀ (c : ℝ) (r : ℝ → ℝ), ∀ u ∈ (orientationSubmodule e : Set (PairPath M)),
      pathOperator (fun t => L' (t - c)) r (C.unknown u) =
        C.rhs (pathOperator (fun t => L (t - c)) r u))
    (hs : IsPathSign e L bA fα fβ s) :
    IsPathSign e L' (C.push bA) (C.push fα) (C.push fβ) s := by
  obtain ⟨c, hc, R, hR⟩ := hs
  have h0 : ∀ r : ℝ → ℝ, ∀ u ∈ (orientationSubmodule e : Set (PairPath M)),
      pathOperator L' r (C.unknown u) = C.rhs (pathOperator L r u) := fun r u hu => by
    simpa using hop 0 r u hu
  refine ⟨C.push c, C.isComplexFraming_push (h0 _) (fun u => (hI u).1) (fun u => (hI u).2) hc, R,
    fun p hp q hq => ?_⟩
  have hgl : ∀ x y p, gluedBorder (C.push x) (C.push y) p = C.push (gluedBorder x y p) :=
    fun x y p => by
    simp only [gluedBorder,
      C.transport_push (k := shift p.1) (k' := shift p.1) (l := shift (-p.1)) (l' := shift (-p.1))
        (fun w => (hshift _ w).2) (fun u => (hshift _ u).1),
      C.transport_push (k := shift p.2) (k' := shift p.2) (l := shift (-p.2)) (l' := shift (-p.2))
        (fun w => (hshift _ w).2) (fun u => (hshift _ u).1), C.push_append]
  rw [hgl, hgl]
  exact C.transportSign_push_on (fun w hw w' hw' => Submodule.sub_mem _ hw hw')
    (Submodule.zero_mem _) (fun r u hu => hop _ _ u hu) (hR p hp q hq)

variable {g : M → ℍ[ℝ]}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Paths of operators which correspond under conjugation have corresponding deformed
operators. -/
theorem pathOperator_gaugeConj_of_covariant
    (hcov : ∀ (t : ℝ) (v : Pair M), IsSmoothPair v →
      L' t (fun x => (g x)⁻¹ * v.1 x * g x, fun a x => (g x)⁻¹ * v.2 a x * g x) =
        (fun x => (g x)⁻¹ * (L t v).1 x * g x, fun a x => (g x)⁻¹ * (L t v).2 a x * g x))
    (c : ℝ) (r : ℝ → ℝ) {u : PairPath M} (hu : u ∈ smoothPaths M) :
    pathOperator (fun t => L' (t - c)) r (gaugeConj g u) =
      gaugeConj g (pathOperator (fun t => L (t - c)) r u) := by
  obtain ⟨hs, hre⟩ := hu
  funext t
  have hsm := hcov (t - c)
  have hu : IsSmoothPair (u t) := ⟨contMDiff_slice hs.1 t, fun x => (hre t x).1,
    fun a => ⟨contMDiff_slice (hs.2 a) t, fun x => (hre t x).2 a⟩⟩
  have hIu : IsSmoothPair (pairI (u t)) := by
    refine ⟨(hu.2.2 0).1.neg, fun x => by simp [pairI, (hre t x).2 0], fun a => ?_⟩
    fin_cases a
    exacts [⟨hu.1, hu.2.1⟩, hu.2.2 2,
      ⟨(hu.2.2 1).1.neg, fun x => by simp [pairI, (hre t x).2 1]⟩]
  have hI : ∀ v : Pair M,
      pairI (fun x => (g x)⁻¹ * v.1 x * g x, fun a x => (g x)⁻¹ * v.2 a x * g x) =
        (fun x => (g x)⁻¹ * (pairI v).1 x * g x, fun a x => (g x)⁻¹ * (pairI v).2 a x * g x) :=
    fun v => by
    refine Prod.ext (funext fun x => by simp [pairI]) (funext fun a => funext fun x => ?_)
    fin_cases a <;> simp [pairI]
  have hd : timeDeriv (gaugeConj g u) t =
      (fun x => (g x)⁻¹ * (timeDeriv u t).1 x * g x,
        fun a x => (g x)⁻¹ * (timeDeriv u t).2 a x * g x) :=
    Prod.ext (funext fun x => ((((contDiff_time hs.1 x).differentiable (by simp) t).hasDerivAt
        |>.const_mul ((g x)⁻¹)).mul_const (g x)).deriv)
      (funext fun a => funext fun x => ((((contDiff_time (hs.2 a) x).differentiable (by simp)
        t).hasDerivAt |>.const_mul ((g x)⁻¹)).mul_const (g x)).deriv)
  simp only [pathOperator, deformedOperator, hd]
  change _ + ((r t / 2) • pairI (L' (t - c)
      (pairI (fun x => (g x)⁻¹ * (u t).1 x * g x, fun a x => (g x)⁻¹ * (u t).2 a x * g x))) -
    (1 - r t / 2) • L' (t - c)
      (fun x => (g x)⁻¹ * (u t).1 x * g x, fun a x => (g x)⁻¹ * (u t).2 a x * g x) +
    r t • pairI (fun x => (g x)⁻¹ * (u t).1 x * g x, fun a x => (g x)⁻¹ * (u t).2 a x * g x)) = _
  rw [hI, hsm _ hIu, hI, hsm _ hu]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    simp [gaugeConj, pathOperator, deformedOperator, mul_add, add_mul, mul_sub, sub_mul]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Conjugation commutes with translations and with the complex structure. -/
theorem gaugeConj_commutes (c : ℝ) (u : PairPath M) :
    shift c (gaugeConj g u) = gaugeConj g (shift c u) ∧
      (fun t => pairI (gaugeConj g u t)) = gaugeConj g fun t => pairI (u t) := by
  refine ⟨rfl, funext fun t => Prod.ext (funext fun x => by simp [pairI, gaugeConj])
    (funext fun a => funext fun x => ?_)⟩
  fin_cases a <;> simp [pairI, gaugeConj]

variable [CompactSpace M] (hg : g ∈ gaugeGroup M)
include hg

/-- The change of sections conjugates. -/
theorem gaugeBorderEquiv_apply (u : PairPath M) :
    (gaugeBorderEquiv e hg).unknown u = gaugeConj g u ∧
      (gaugeBorderEquiv e hg).rhs u = gaugeConj g u :=
  ⟨rfl, rfl⟩

/-- **Operators which correspond under conjugation have the same signs**, the borders being
carried along. -/
theorem IsPathSign.gaugeConj_of_covariant
    (hcov : ∀ (t : ℝ) (v : Pair M), IsSmoothPair v →
      L' t (fun x => (g x)⁻¹ * v.1 x * g x, fun a x => (g x)⁻¹ * v.2 a x * g x) =
        (fun x => (g x)⁻¹ * (L t v).1 x * g x, fun a x => (g x)⁻¹ * (L t v).2 a x * g x))
    (hs : IsPathSign e L bA fα fβ s) :
    IsPathSign e L' ((gaugeBorderEquiv e hg).push bA) ((gaugeBorderEquiv e hg).push fα)
      ((gaugeBorderEquiv e hg).push fβ) s :=
  IsPathSign.push (gaugeBorderEquiv e hg)
    (fun c u => ⟨(gaugeConj_commutes c u).1, (gaugeConj_commutes c u).1⟩)
    (fun u => ⟨(gaugeConj_commutes 0 u).2, (gaugeConj_commutes 0 u).2⟩)
    (fun c r _ hu =>
      pathOperator_gaugeConj_of_covariant hcov c r (orientationSubmodule_le_smoothPaths hu))
    hs

/-- Operators which correspond under conjugation have corresponding framings. -/
theorem IsPathFraming.gaugeConj_of_covariant
    (hcov : ∀ (t : ℝ) (v : Pair M), IsSmoothPair v →
      L' t (fun x => (g x)⁻¹ * v.1 x * g x, fun a x => (g x)⁻¹ * v.2 a x * g x) =
        (fun x => (g x)⁻¹ * (L t v).1 x * g x, fun a x => (g x)⁻¹ * (L t v).2 a x * g x))
    (hb : IsPathFraming e L bA) : IsPathFraming e L' ((gaugeBorderEquiv e hg).push bA) :=
  ⟨((gaugeBorderEquiv e hg).push_levels bA).1 ▸ hb.1,
    ((gaugeBorderEquiv e hg).isFraming_push_on (fun u hu => by
      have h := pathOperator_gaugeConj_of_covariant hcov 0 (fun _ => 0)
        (orientationSubmodule_le_smoothPaths hu)
      simp only [sub_zero] at h
      exact h) bA).2 hb.2⟩

variable [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}

/-- The Hessians along a path and along its transform correspond. -/
theorem hessian_gaugeConj {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t)) (t : ℝ) (v : Pair M)
    (hv : IsSmoothPair v) :
    hessian P π (InstantonFloer.Closed.gaugeTransform e g (A t))
        (fun x => (g x)⁻¹ * v.1 x * g x, fun a x => (g x)⁻¹ * v.2 a x * g x) =
      (fun x => (g x)⁻¹ * (hessian P π (A t) v).1 x * g x,
        fun a x => (g x)⁻¹ * (hessian P π (A t) v).2 a x * g x) := by
  simp only [inv_eq_star_of_mem_gaugeGroup hg]
  exact hessian_gaugeTransform P π hg (hA t) hv

/-- The operators along a path and along its transform correspond. -/
theorem pathOperator_gaugeConj {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t)) (r : ℝ → ℝ)
    {u : PairPath M} (hu : u ∈ smoothPaths M) :
    pathOperator (fun t => hessian P π (InstantonFloer.Closed.gaugeTransform e g (A t))) r
        (gaugeConj g u) =
      gaugeConj g (pathOperator (fun t => hessian P π (A t)) r u) := by
  simpa only [sub_zero] using pathOperator_gaugeConj_of_covariant (hessian_gaugeConj hg hA) 0 r hu

/-- **A gauge transformation constant in time keeps signs of paths**, the borders being carried
along. -/
theorem IsPathSign.gaugeTransform {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
    (hs : IsPathSign e (fun t => hessian P π (A t)) bA fα fβ s) :
    IsPathSign e (fun t => hessian P π (InstantonFloer.Closed.gaugeTransform e g (A t)))
      ((gaugeBorderEquiv e hg).push bA) ((gaugeBorderEquiv e hg).push fα)
      ((gaugeBorderEquiv e hg).push fβ) s :=
  hs.gaugeConj_of_covariant hg (hessian_gaugeConj hg hA)

/-- A gauge transformation keeps framings of the linearised operators. -/
theorem IsPathFraming.gaugeTransform {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
    (hb : IsPathFraming e (fun t => hessian P π (A t)) bA) :
    IsPathFraming e (fun t => hessian P π (InstantonFloer.Closed.gaugeTransform e g (A t)))
      ((gaugeBorderEquiv e hg).push bA) :=
  hb.gaugeConj_of_covariant hg (hessian_gaugeConj hg hA)

end FarTopology.InstantonClosed

end
