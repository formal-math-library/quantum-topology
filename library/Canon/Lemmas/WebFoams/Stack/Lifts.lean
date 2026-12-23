/-
Changes of charts of a bifold over the identity, compared with each other.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldPositive

/-!
# Changes of charts of a bifold

Two changes of charts over the identity between the same charts differ at each point, singular or
not, by an element of the local group.  So a bifold is oriented if near each point one change of
charts keeps the orientation, and Gram matrices in some of its charts are known in all the others.

## Main results

* `WebFoams.exists_jacobian_eq`: two changes of charts differ by a sign change.
* `WebFoams.isOriented_of_exists_isLift`: one change of charts at each point is enough.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb GaugeAnalysis

noncomputable section

namespace WebFoams

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {i j l : A.Index}
  {U V : Set (Coord n)} {ψ φ : Coord n → Coord n} {r : Coord n}

/-- A change of charts is differentiable. -/
theorem isLift_differentiableAt (h : A.IsLift i j U ψ) (hr : r ∈ U) : DifferentiableAt ℝ ψ r :=
  (h.2.2.2.1.contDiffAt (h.1.mem_nhds hr)).differentiableAt (by simp)

/-- The identity is a change of charts. -/
theorem isLift_id (i : A.Index) : A.IsLift i i (A.domain i) id :=
  ⟨A.isOpen_domain i, subset_rfl, mapsTo_id _, contDiffOn_id, fun _ _ => rfl⟩

/-- Changes of charts may be composed. -/
theorem isLift_comp (h' : A.IsLift j l V φ) (h : A.IsLift i j U ψ) :
    A.IsLift i l (U ∩ ψ ⁻¹' V) (φ ∘ ψ) :=
  ⟨h.2.2.2.1.continuousOn.isOpen_inter_preimage h.1 h'.1, inter_subset_left.trans h.2.1,
    fun _ hx => h'.2.2.1 hx.2,
    h'.2.2.2.1.comp (h.2.2.2.1.mono inter_subset_left) fun _ hx => hx.2,
    fun x hx => (h'.2.2.2.2 (ψ x) hx.2).trans (h.2.2.2.2 x hx.1)⟩

/-- The Jacobian of a smooth map is smooth. -/
theorem contDiffOn_jacobian (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U) (a b : Fin n) :
    ContDiffOn ℝ ∞ (fun q => jacobian ψ q a b) U :=
  contDiffOn_euclidean.1 ((hψ.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const) a

/-- Two maps into the free part of a chart which agree below have one derivative. -/
theorem fderiv_eq_of_chart_eq (hr : A.IsRegularPoint j (φ r)) (e : φ r = ψ r)
    (hφ : DifferentiableAt ℝ φ r) (hψ : DifferentiableAt ℝ ψ r)
    (h : A.chart j ∘ φ =ᶠ[𝓝 r] A.chart j ∘ ψ) : fderiv ℝ φ r = fderiv ℝ ψ r := by
  have hd := (A.contMDiffAt_chart j _ hr.1 hr.2).mdifferentiableAt (by simp)
  have hd' : MDifferentiableAt 𝓘(ℝ, Coord n) I (A.chart j) (ψ r) := e ▸ hd
  have h1 := h.mfderiv_eq (I := 𝓘(ℝ, Coord n)) (I' := I)
  rw [mfderiv_comp r hd hφ.mdifferentiableAt, mfderiv_comp r hd' hψ.mdifferentiableAt,
    mfderiv_eq_fderiv, mfderiv_eq_fderiv] at h1
  ext1 v
  refine (A.bijective_mfderiv j _ hr.1 hr.2).1 ?_
  have h2 := DFunLike.congr_fun h1 v
  rw [← e] at h2
  exact h2

/-- **Two changes of charts** between the same charts differ at each point by an element of the
local group. -/
theorem exists_jacobian_eq (h : A.IsLift i j U ψ) (h' : A.IsLift i j V φ) (hr : r ∈ U ∩ V) :
    ∃ s ∈ signGroup (A.axes j), φ r = signAct s (ψ r) ∧
      jacobian φ r = jacobian (signAct s) (ψ r) * jacobian ψ r := by
  have hfree : ∀ q ∈ U ∩ V, IsFree (A.axes i) q → ∃ s ∈ signGroup (A.axes j),
      φ q = signAct s (ψ q) ∧ jacobian φ q = jacobian (signAct s) (ψ q) * jacobian ψ q := by
    intro q hq hf
    obtain ⟨s, hs, e⟩ := (A.chart_eq_iff j _ (h.2.2.1 hq.1) _ (h'.2.2.1 hq.2)).1
      ((h.2.2.2.2 q hq.1).trans (h'.2.2.2.2 q hq.2).symm)
    have hd : DifferentiableAt ℝ (signAct s) (ψ q) :=
      (contDiff_signAct s).differentiable (by simp) _
    refine ⟨s, hs, e, ?_⟩
    rw [← jacobian_comp hd (isLift_differentiableAt h hq.1), jacobian_eq_toMatrix,
      jacobian_eq_toMatrix, fderiv_eq_of_chart_eq (A := A) (j := j) (ψ := signAct s ∘ ψ)
        ⟨h'.2.2.1 hq.2, ?_⟩ e (isLift_differentiableAt h' hq.2)
        (hd.comp q (isLift_differentiableAt h hq.1)) ?_]
    · rw [← not_not (a := IsFree _ _), ← A.chart_mem_iff j _ (h'.2.2.1 hq.2), h'.2.2.2.2 q hq.2,
        A.chart_mem_iff i _ (h.2.1 hq.1), not_not]
      exact hf
    · filter_upwards [(h.1.inter h'.1).mem_nhds hq] with p hp
      exact (h'.2.2.2.2 p hp.2).trans ((h.2.2.2.2 p hp.1).symm.trans
        ((A.chart_eq_iff j _ (h.2.2.1 hp.1) _ (A.stable_domain j s hs (h.2.2.1 hp.1))).2
          ⟨s, hs, rfl⟩))
  have hcl : ∃ᶠ q in 𝓝 r, ∃ s, s ∈ signGroup (A.axes j) ∧ φ q = signAct s (ψ q) ∧
      jacobian φ q = jacobian (signAct s) (ψ q) * jacobian ψ q :=
    (mem_closure_iff_frequently.1 (mem_closure_isFree (T := A.axes i) (h.1.inter h'.1) hr)).mono
      fun q hq => hfree q hq.1 hq.2
  obtain ⟨s, hs⟩ : ∃ s, ∃ᶠ q in 𝓝 r, s ∈ signGroup (A.axes j) ∧ φ q = signAct s (ψ q) ∧
      jacobian φ q = jacobian (signAct s) (ψ q) * jacobian ψ q := by
    by_contra hne
    simp only [not_exists, not_frequently] at hne
    exact hcl ((eventually_all.2 hne).mono fun q hq ⟨s, hs⟩ => hq s hs)
  have hc : ∀ {W : Set (Coord n)} {χ : Coord n → Coord n}, IsOpen W → r ∈ W → ContDiffOn ℝ ∞ χ W →
      ContinuousAt (fun q => jacobian χ q) r := fun hW hrW hχ =>
    continuousAt_pi.2 fun a => continuousAt_pi.2 fun b =>
      (contDiffOn_jacobian hW hχ a b).continuousOn.continuousAt (hW.mem_nhds hrW)
  refine ⟨s, hs.exists.choose_spec.1, ?_, ?_⟩
  · exact tendsto_nhds_unique_of_frequently_eq
      (h'.2.2.2.1.continuousOn.continuousAt (h'.1.mem_nhds hr.2))
      ((continuous_signAct s).continuousAt.comp (h.2.2.2.1.continuousOn.continuousAt
        (h.1.mem_nhds hr.1))) (hs.mono fun q hq => hq.2.1)
  · simp only [jacobian_signAct] at hs ⊢
    exact tendsto_nhds_unique_of_frequently_eq (hc h'.1 hr.2 h'.2.2.2.1)
      (continuousAt_const.mul (hc h.1 hr.1 h.2.2.2.1)) (hs.mono fun q hq => hq.2.2)

/-- Two changes of charts have the same determinant. -/
theorem det_jacobian_eq (h : A.IsLift i j U ψ) (h' : A.IsLift i j V φ) (hr : r ∈ U ∩ V) :
    (jacobian φ r).det = (jacobian ψ r).det := by
  obtain ⟨s, hs, -, e⟩ := exists_jacobian_eq h h' hr
  have hp : ∏ k, ((s k : ℤ) : ℝ) = 1 := by
    simpa using congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) hs.2
  rw [e, Matrix.det_mul, jacobian_signAct, Matrix.det_diagonal, hp, one_mul]

/-- **A bifold is oriented** if at each point one change of charts keeps the orientation. -/
theorem isOriented_of_exists_isLift (h : ∀ i j, ∀ x ∈ A.domain i, ∀ y ∈ A.domain j,
    A.chart i x = A.chart j y → ∃ U ψ, A.IsLift i j U ψ ∧ x ∈ U ∧ 0 < (jacobian ψ x).det) :
    A.IsOriented := by
  intro i j V φ hφ r hr
  obtain ⟨U, ψ, hψ, hrU, hp⟩ :=
    h i j r (hφ.2.1 hr) (φ r) (hφ.2.2.1 hr) (hφ.2.2.2.2 r hr).symm
  exact (det_jacobian_eq hψ hφ ⟨hrU, hr⟩).symm ▸ hp

end WebFoams

end
