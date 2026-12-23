/-
Broken solutions with one connection at the common end.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ChainMap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyGauge
import Canon.Lemmas.InstantonFloer.Closed.HessianCovariance
import Canon.Lemmas.FurtherNotions.InstantonFloer.TrajectoryOrbits

/-!
# Broken solutions as composable pairs

The linearised operator of interpolating data is covariant under gauge transformations constant in
time, so the transform of a solution of index zero still has no decaying kernel.  A broken
solution, a class and two counted solutions through it, is therefore a pair of a trajectory and a
solution of index zero with one connection at their common end: the input of the splicing.

## Main results

* `FarTopology.InstantonClosed.homotopy_linearizedOperator_gaugeTransform`.
* `FarTopology.InstantonClosed.kernel_gaugeTransform_eq_zero`.
* `FarTopology.InstantonClosed.exists_composable_of_mem_brokenBefore`,
  `FarTopology.InstantonClosed.exists_composable_of_mem_brokenAfter`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed
open FurtherNotions.InstantonFloer (mem_trajectoryOrbits_iff)

noncomputable section

namespace FarTopology.InstantonClosed

/-- Differentiation commutes with two-sided multiplication by fixed invertible quaternions,
whether or not the function is differentiable. -/
theorem deriv_mul_mul_of_inverse {p q p' q' : ℍ[ℝ]} (hp : p' * p = 1) (hq : q * q' = 1)
    (f : ℝ → ℍ[ℝ]) (t : ℝ) : deriv (fun s => p * f s * q) t = p * deriv f t * q := by
  by_cases h : DifferentiableAt ℝ f t
  · exact ((h.hasDerivAt.const_mul p).mul_const q).deriv
  · rw [deriv_zero_of_not_differentiableAt h, mul_zero, zero_mul,
      deriv_zero_of_not_differentiableAt]
    intro hc
    apply h
    have h' := (hc.const_mul p').mul_const q'
    have he : (fun s => p' * (p * f s * q) * q') = f := by
      funext s
      rw [← mul_assoc, ← mul_assoc, hp, one_mul, mul_assoc, hq, mul_one]
    rwa [he] at h'

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π') {g : M → ℍ[ℝ]}

/-- The derivative of the gradient of interpolating data is covariant. -/
theorem deriv_homotopyGradient_gaugeTransform (hg : g ∈ gaugeGroup M) (t : ℝ) {A b : Form M}
    (hA : IsConnection A) (hb : IsConnection b) (a : Fin 3) (x : M) :
    deriv (fun s : ℝ => H.gradient t
        (gaugeTransform (H.frame t) g A +
          s • (fun a x => star (g x) * b a x * g x : Form M)) a x) 0 =
      star (g x) * deriv (fun s : ℝ => H.gradient t (A + s • b) a x) 0 * g x := by
  have hs : ∀ s : ℝ, gaugeTransform (H.frame t) g A +
      s • (fun a x => star (g x) * b a x * g x : Form M) =
      gaugeTransform (H.frame t) g (A + s • b) := fun s => by
    funext a x
    simp only [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg, Pi.add_apply, Pi.smul_apply,
      mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    abel
  simp only [hs, fun s : ℝ => homotopyGradient_gaugeTransform H hg t (hA.add (hb.smul s))]
  exact deriv_mul_mul_of_inverse (mul_star_of_mem_gaugeGroup hg x)
    (mul_star_of_mem_gaugeGroup hg x) _ _

/-- **The linearised operator of interpolating data is covariant.** -/
theorem homotopy_linearizedOperator_gaugeTransform (hg : g ∈ gaugeGroup M) {A : ℝ → Form M}
    (hA : ∀ t, IsConnection (A t)) {u : PairPath M} (hu : ∀ t, IsSmoothPair (u t)) :
    H.linearizedOperator (fun t => gaugeTransform (H.frame t) g (A t)) (gaugeConj g u) =
      gaugeConj g (H.linearizedOperator A u) := by
  have hinv := inv_eq_star_of_mem_gaugeGroup hg
  have hd : ∀ (f : ℝ → ℍ[ℝ]) (x : M) (t : ℝ),
      deriv (fun s => star (g x) * f s * g x) t = star (g x) * deriv f t * g x := fun f x t =>
    deriv_mul_mul_of_inverse (mul_star_of_mem_gaugeGroup hg x) (mul_star_of_mem_gaugeGroup hg x) f t
  funext t
  simp only [Homotopy.linearizedOperator, Homotopy.operatorAt, gaugeConj, hinv, timeDeriv, hd]
  rw [extendedHessian_gaugeTransform (H.frame t) hg (A t) (hu t), matForm_conj]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp [mul_add, add_mul, mul_sub, sub_mul]
  · simp [deriv_homotopyGradient_gaugeTransform H hg t (hA t) (hu t).2.2, mul_add, add_mul,
      mul_sub, sub_mul]

omit [MeasurableSpace M] [BorelSpace M] in
/-- Conjugation by a gauge transformation keeps the decaying sections. -/
theorem gaugeConj_mem_sections (hg : g ∈ gaugeGroup M) {u : PairPath M} (hu : u ∈ sections e) :
    gaugeConj g u ∈ sections e := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have hsg := (star_mem_gaugeGroup hg).1
  have hc : ∀ {F : ℝ → M → ℍ[ℝ]}, IsSmoothFamily F →
      IsSmoothFamily fun t x => star (g x) * F t x * g x := fun hF =>
    contDiff_mul.comp_contMDiff ((contDiff_mul.comp_contMDiff
      ((hsg.comp contMDiff_snd).prodMk_space hF)).prodMk_space (hg.1.comp contMDiff_snd))
  have hre : ∀ x (v : ℍ[ℝ]), v.re = 0 → (star (g x) * v * g x).re = 0 := fun x v hv => by
    rw [re_star_mul_mul (star_mul_of_mem_gaugeGroup hg x), hv]
  refine ⟨?_, fun a => ?_, fun t x => ?_, ?_⟩
  · have h := hc (F := fun t x => (u t).1 x) h1
    simp only [gaugeConj, inv_eq_star_of_mem_gaugeGroup hg]
    exact h
  · have h := hc (F := fun t x => (u t).2 a x) (h2 a)
    simp only [gaugeConj, inv_eq_star_of_mem_gaugeGroup hg]
    exact h
  · simp only [gaugeConj, inv_eq_star_of_mem_gaugeGroup hg]
    exact ⟨hre x _ (h3 t x).1, fun a => hre x _ ((h3 t x).2 a)⟩
  · have h := isExpSmall_mul e (u := u) ⟨h1, h2⟩ hsg hg.1 h4
    unfold gaugeConj
    simp only [inv_eq_star_of_mem_gaugeGroup hg]
    exact h

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The pairs of a decaying section are smooth pairs. -/
theorem isSmoothPair_of_mem_sections {u : PairPath M} (hu : u ∈ sections e) (t : ℝ) :
    IsSmoothPair (u t) :=
  ⟨hu.1.comp (contMDiff_const.prodMk contMDiff_id), fun x => (hu.2.2.1 t x).1,
    fun a => ⟨(hu.2.1 a).comp (contMDiff_const.prodMk contMDiff_id),
      fun x => (hu.2.2.1 t x).2 a⟩⟩

/-- **A transform of a solution without decaying kernel has none.** -/
theorem kernel_gaugeTransform_eq_zero (hg : g ∈ gaugeGroup M) {A : ℝ → Form M}
    (hA : ∀ t, IsConnection (A t))
    (h : ∀ u ∈ sections e, H.linearizedOperator A u = 0 → u = 0) :
    ∀ u ∈ sections e,
      H.linearizedOperator (fun t => gaugeTransform (H.frame t) g (A t)) u = 0 → u = 0 := by
  intro u hu hu0
  have hi := inv_eq_star_of_mem_gaugeGroup hg
  have hsg := star_mem_gaugeGroup hg
  have hi' := inv_eq_star_of_mem_gaugeGroup hsg
  have h1 := mul_star_of_mem_gaugeGroup hg
  have h2 := star_mul_of_mem_gaugeGroup hg
  set v := gaugeConj (fun x => star (g x)) u with hv
  have hvu : gaugeConj g v = u := by
    funext t
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      simp only [hv, gaugeConj, hi, hi', star_star, ← mul_assoc, h2, one_mul] <;>
      rw [mul_assoc, h2, mul_one]
  have hv0 : H.linearizedOperator A v = 0 := by
    have hc := homotopy_linearizedOperator_gaugeTransform H hg hA
      (isSmoothPair_of_mem_sections (gaugeConj_mem_sections hsg hu))
    rw [← hv, hvu, hu0] at hc
    funext t
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · simpa [gaugeConj, hi, left_ne_zero_of_mul_eq_one (h1 x),
        right_ne_zero_of_mul_eq_one (h1 x)] using congrFun (congrArg Prod.fst (congrFun hc t)) x
    · simpa [gaugeConj, hi, left_ne_zero_of_mul_eq_one (h1 x),
        right_ne_zero_of_mul_eq_one (h1 x)] using
        congrFun (congrFun (congrArg Prod.snd (congrFun hc t)) a) x
  rw [← hvu, h v (gaugeConj_mem_sections hsg hu) hv0]
  funext t
  exact Prod.ext (funext fun x => by simp [gaugeConj]) (funext fun a => funext fun x => by
    simp [gaugeConj])

variable [T2Space M] (d : OrientationData P π) (d' : OrientationData P' π')

omit [CompactSpace M] [T2Space M] in
/-- The representative of a class is a connection. -/
theorem isConnection_rep (a : IrreducibleCriticalClass P π) : IsConnection (d.rep a) := by
  obtain ⟨B, hB, -⟩ := (d.representative a).2
  rw [OrientationData.rep, ← hB]
  exact B.2.1.1

/-- **A trajectory followed by a solution, through one connection.** -/
theorem exists_composable_of_mem_brokenBefore {a : IrreducibleCriticalClass P π}
    {c : IrreducibleCriticalClass P' π'}
    {p : IrreducibleCriticalClass P π × Set (ℝ → Form M) × (ℝ → Form M)}
    (hp : p ∈ brokenBefore H d d' a c) :
    ∃ (A : ℝ → Form M) (g g' : M → ℍ[ℝ]), (A, g) ∈ indexOneTrajectories d a p.1 ∧
      translationOrbit A = p.2.1 ∧ g' ∈ gaugeGroup M ∧
      (p.2.2, g') ∈ H.indexZeroSolutions d d' p.1 c ∧
      H.IsFlowLine (gaugeTransform e g (d.rep p.1)) (gaugeTransform e' (g' * g) (d'.rep c))
        (fun t => gaugeTransform (H.frame t) g (p.2.2 t)) ∧
      ∀ u ∈ sections e,
        H.linearizedOperator (fun t => gaugeTransform (H.frame t) g (p.2.2 t)) u = 0 → u = 0 := by
  obtain ⟨hp, ⟨A', g'⟩, hA', hfst⟩ := hp
  obtain ⟨⟨A, g⟩, hA, hO⟩ := mem_trajectoryOrbits_iff.1 hp
  simp only at hO hfst
  subst hfst
  refine ⟨A, g, g', hA, hO, hA'.1, hA', ?_, kernel_gaugeTransform_eq_zero H hA.1 hA'.2.1.1 hA'.2.2⟩
  have h := homotopy_isFlowLine_gaugeTransform H hA.1 (isConnection_rep d p.1)
    (isConnection_gaugeTransform e' hA'.1 (isConnection_rep d' c)) hA'.2.1
  rw [← gaugeTransform_mul e' hA'.1 hA.1] at h
  exact h

/-- **A solution followed by a trajectory, through one connection.** -/
theorem exists_composable_of_mem_brokenAfter {a : IrreducibleCriticalClass P π}
    {c : IrreducibleCriticalClass P' π'}
    {p : IrreducibleCriticalClass P' π' × (ℝ → Form M) × Set (ℝ → Form M)}
    (hp : p ∈ brokenAfter H d d' a c) :
    ∃ (A : ℝ → Form M) (g g' : M → ℍ[ℝ]), g ∈ gaugeGroup M ∧
      (p.2.1, g) ∈ H.indexZeroSolutions d d' a p.1 ∧ (A, g') ∈ indexOneTrajectories d' p.1 c ∧
      translationOrbit A = p.2.2 ∧
      InstantonFloer.Closed.IsFlowLine P' π' (gaugeTransform e' g (d'.rep p.1))
        (gaugeTransform e' (g' * g) (d'.rep c)) fun t => gaugeTransform e' g (A t) := by
  obtain ⟨⟨⟨A', g⟩, hA', hfst⟩, hp⟩ := hp
  obtain ⟨⟨A, g'⟩, hA, hO⟩ := mem_trajectoryOrbits_iff.1 hp
  simp only at hO hfst
  subst hfst
  refine ⟨A, g, g', hA'.1, hA', hA, hO, ?_⟩
  have h := isFlowLine_gaugeTransform hA'.1 (isConnection_rep d' p.1)
    (isConnection_gaugeTransform e' hA.1 (isConnection_rep d' c)) hA.2.1
  rw [← gaugeTransform_mul e' hA.1 hA'.1] at h
  exact h

end FarTopology.InstantonClosed

end
