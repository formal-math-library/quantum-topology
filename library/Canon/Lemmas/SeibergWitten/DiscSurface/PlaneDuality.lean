/-
Approximate solutions of linear equations of order one on the plane.
-/
import Canon.Lemmas.Analysis.DiracSystem.FormalAdjoint
import Canon.Lemmas.Analysis.DiracSystem.WeakStrong
import Canon.Lemmas.SeibergWitten.DiscSurface.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Approximate solutions from an estimate for the adjoint

If the square mean of every test function is bounded by that of its image under the adjoint of an
operator of order one, then the equation of the operator has square integrable weak solutions with
the same bound. Cut-offs and mollifications turn them into test functions that solve the equation
approximately in square mean on compact sets.

## Main results

* `SeibergWitten.DiscSurface.isPlaneTest_planeAdjoint`: the adjoint preserves test functions.
* `SeibergWitten.DiscSurface.exists_integral_planeOperator_sub_le`: the approximate solutions.
-/

open Complex DiracSystem Filter MeasureTheory Set Topology
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace SeibergWitten.DiscSurface

/-- A functional bounded by the norm of a linear image is the inner product with an element. -/
private theorem exists_inner_eq {V H : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : V →ₗ[ℝ] H) (l : V →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ w, |l w| ≤ C * ‖T w‖) : ∃ g : H, ‖g‖ ≤ C ∧ ∀ w, ⟪g, T w⟫ = l w := by
  obtain ⟨s, hs⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have hTs : ∀ y : T.range, T (s y) = y := fun y => congrArg Subtype.val (LinearMap.congr_fun hs y)
  obtain ⟨Φ, hΦ, hn⟩ := exists_extension_norm_eq T.range ((l ∘ₗ s).mkContinuous C fun y => by
    simpa [hTs] using h (s y))
  refine ⟨(InnerProductSpace.toDual ℝ H).symm Φ, ?_, fun w => ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hn]
    exact LinearMap.mkContinuous_norm_le _ hC _
  · have h0 := h (s ⟨T w, w, rfl⟩ - w)
    rw [map_sub T, hTs, sub_self, norm_zero, mul_zero, abs_nonpos_iff, map_sub, sub_eq_zero] at h0
    rw [InnerProductSpace.toDual_symm_apply, ← h0]
    exact hΦ ⟨T w, w, rfl⟩

/-- Multiples of a vector by numbers between zero and one are not longer. -/
private theorem norm_smul_le_of_mem_Icc {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (y : G) : ‖t • y‖ ≤ ‖y‖ := by
  rw [norm_smul, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg y) ht.2

/-- A function that is smooth on an open set with its support in it is smooth. -/
private theorem contDiff_of_tsupport {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set ℂ} (hU : IsOpen U) {k : ℂ → G} (hk : ContDiffOn ℝ ∞ k U) (hs : tsupport k ⊆ U) :
    ContDiff ℝ ∞ k := contDiff_iff_contDiffAt.2 fun x => by
  by_cases hx : x ∈ tsupport k
  · exact hk.contDiffAt (hU.mem_nhds (hs hx))
  · exact (contDiffAt_const (c := (0 : G))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.1 hx)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The inner product of the classes of square integrable functions. -/
private theorem inner_toLp {k k' : ℂ → F} (hk : MemLp k 2) (hk' : MemLp k' 2) :
    ⟪hk.toLp k, hk'.toLp k'⟫ = ∫ z, ⟪k z, k' z⟫ := by
  rw [L2.inner_def]
  exact integral_congr_ae ((hk.coeFn_toLp.and hk'.coeFn_toLp).mono fun z hz => by
    simp only [hz.1, hz.2])

/-- The norm of the class of a square integrable function. -/
private theorem norm_toLp_sq {k : ℂ → F} (hk : MemLp k 2) : ‖hk.toLp k‖ ^ 2 = ∫ z, ‖k z‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_toLp]

variable {U : Set ℂ} {A B C : ℂ → E →L[ℝ] F}

variable (F U) in
/-- The test functions form a vector space. -/
private def planeTests : Submodule ℝ (ℂ → F) where
  carrier := {w | IsPlaneTest U w}
  add_mem' h h' := ⟨h.1.add h'.1, h.2.add h'.2,
    (tsupport_add _ _).trans (union_subset h.3 h'.3)⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  smul_mem' c w h := ⟨h.1.const_smul c, h.2.smul_left,
    (closure_mono (Function.support_const_smul_subset c w)).trans h.3⟩

/-- A derivative of a test function is a test function. -/
private theorem isPlaneTest_fderiv {w : ℂ → F} (hw : IsPlaneTest U w) (e : ℂ) :
    IsPlaneTest U fun x => fderiv ℝ w x e :=
  ⟨contDiff_fderiv_apply hw.1 e, hw.2.fderiv_apply ℝ e,
    (tsupport_fderiv_apply_subset ℝ e).trans hw.3⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The image of a test function under the adjoints of a family is a test function. -/
private theorem isPlaneTest_adjoint (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) {w : ℂ → F}
    (hw : IsPlaneTest U w) : IsPlaneTest U fun x => (A x).adjoint (w x) := by
  have hs : tsupport (fun x => (A x).adjoint (w x)) ⊆ tsupport w :=
    closure_mono fun x hx h => hx (by simp [h])
  exact ⟨contDiff_of_tsupport hU ((contDiff_adjoint.comp_contDiffOn hA).clm_apply hw.1.contDiffOn)
    (hs.trans hw.3), hw.2.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hw.3⟩

/-- The adjoint of an operator is local. -/
theorem planeAdjoint_congr {w w' : ℂ → F} {z : ℂ} (h : w =ᶠ[𝓝 z] w') :
    planeAdjoint A B C w z = planeAdjoint A B C w' z := by
  have h1 (A : ℂ → E →L[ℝ] F) : fderiv ℝ (fun x => (A x).adjoint (w x)) z =
      fderiv ℝ (fun x => (A x).adjoint (w' x)) z :=
    Filter.EventuallyEq.fderiv_eq (h.mono fun x hx => congrArg _ hx)
  rw [planeAdjoint, planeAdjoint, h1, h1, h.eq_of_nhds]

/-- The image of a test function under the adjoint of an operator is a test function. -/
theorem isPlaneTest_planeAdjoint (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (hB : ContDiffOn ℝ ∞ B U) (hC : ContDiffOn ℝ ∞ C U) {w : ℂ → F} (hw : IsPlaneTest U w) :
    IsPlaneTest U (planeAdjoint A B C w) :=
  (planeTests E U).sub_mem ((planeTests E U).sub_mem (isPlaneTest_adjoint hU hC hw)
    (isPlaneTest_fderiv (isPlaneTest_adjoint hU hA hw) 1))
    (isPlaneTest_fderiv (isPlaneTest_adjoint hU hB hw) I)

/-- The equation has a weak solution with the bound of the estimate for the adjoint. -/
private theorem exists_weak_solution (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (hB : ContDiffOn ℝ ∞ B U) (hC : ContDiffOn ℝ ∞ C U) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ w, IsPlaneTest U w → ∫ z, ‖w z‖ ^ 2 ≤ c * ∫ z, ‖planeAdjoint A B C w z‖ ^ 2)
    {f : ℂ → F} (hf : MemLp f 2) : ∃ g : ℂ → E, MemLp g 2 ∧ ∫ z, ‖g z‖ ^ 2 ≤ c * ∫ z, ‖f z‖ ^ 2 ∧
      ∀ w, IsPlaneTest U w → ∫ z, ⟪g z, planeAdjoint A B C w z⟫ = ∫ z, ⟪f z, w z⟫ := by
  have hm : ∀ w : planeTests F U, MemLp (planeAdjoint A B C w.1) 2 := fun w =>
    have h := isPlaneTest_planeAdjoint hU hA hB hC w.2
    h.1.continuous.memLp_of_hasCompactSupport h.2
  have hd : ∀ {A : ℂ → E →L[ℝ] F}, ContDiffOn ℝ ∞ A U → ∀ (w : planeTests F U) x,
      DifferentiableAt ℝ (fun x => (A x).adjoint (w.1 x)) x := fun hA w x =>
    (isPlaneTest_adjoint hU hA w.2).1.differentiable (by simp) x
  let T : planeTests F U →ₗ[ℝ] Lp E 2 (volume : Measure ℂ) :=
    { toFun := fun w => (hm w).toLp _
      map_add' := fun w w' => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun z => ?_)
        simp [planeAdjoint, fderiv_fun_add, hd hA, hd hB]
        abel
      map_smul' := fun r w => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun z => ?_)
        simp [planeAdjoint, fderiv_fun_const_smul, hd hA, hd hB, smul_sub] }
  have hm' : ∀ w : planeTests F U, MemLp w.1 2 := fun w =>
    w.2.1.continuous.memLp_of_hasCompactSupport w.2.2
  let S : planeTests F U →ₗ[ℝ] Lp F 2 (volume : Measure ℂ) :=
    { toFun := fun w => (hm' w).toLp _
      map_add' := fun w w' => MemLp.toLp_add (hm' w) (hm' w')
      map_smul' := fun r w => MemLp.toLp_const_smul r (hm' w) }
  obtain ⟨g, hg, hgw⟩ := exists_inner_eq T ((innerₛₗ ℝ (hf.toLp f)) ∘ₗ S)
    (C := √c * ‖hf.toLp f‖) (by positivity) fun w => by
      have h1 : ‖S w‖ ≤ √c * ‖T w‖ := by
        refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
        rw [mul_pow, Real.sq_sqrt hc]
        exact (norm_toLp_sq (hm' w)).trans_le ((h _ w.2).trans_eq (by
          rw [← norm_toLp_sq (hm w)]; rfl))
      calc |⟪hf.toLp f, S w⟫| ≤ ‖hf.toLp f‖ * ‖S w‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖hf.toLp f‖ * (√c * ‖T w‖) := by gcongr
        _ = _ := by ring
  refine ⟨g, Lp.memLp g, ?_, fun w hw => ?_⟩
  · have h2 : ‖g‖ ^ 2 = ∫ z, ‖g z‖ ^ 2 := by
      rw [← norm_toLp_sq (Lp.memLp g), Lp.toLp_coeFn]
    rw [← h2, ← norm_toLp_sq hf]
    refine (pow_le_pow_left₀ (norm_nonneg _) hg 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hc]
  · have h3 := hgw ⟨w, hw⟩
    rw [← Lp.toLp_coeFn g (Lp.memLp g)] at h3
    exact (inner_toLp _ (hm ⟨w, hw⟩)).symm.trans (h3.trans (inner_toLp hf (hm' ⟨w, hw⟩)))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Continuous families of operators preserve square integrability of functions that vanish outside
a compact set. -/
private theorem memLp_clm {K : Set ℂ} (hK : IsCompact K) (hA : Continuous A) {w : ℂ → E}
    (hw : MemLp w 2) (h0 : ∀ x ∉ K, w x = 0) : MemLp (fun x => A x (w x)) 2 := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hA.continuousOn
  refine hw.of_le_mul (c := M) (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    (hA.aestronglyMeasurable.prodMk hw.aestronglyMeasurable)) (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ K
  · exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _))
  · simp [h0 x hx]

/-- The derivative of the image under the adjoints of a family. -/
private theorem inner_fderiv_adjoint (hU : IsOpen U) (hA : ContDiff ℝ ∞ A) {k : ℂ → F}
    (hk : IsPlaneTest U k) (p : E) (z e : ℂ) :
    ⟪p, fderiv ℝ (fun x => (A x).adjoint (k x)) z e⟫ =
      ⟪A z p, fderiv ℝ k z e⟫ + ⟪fderiv ℝ A z e p, k z⟫ := by
  have h1 := (innerSL ℝ p).hasFDerivAt.comp z
    ((isPlaneTest_adjoint hU hA.contDiffOn hk).1.differentiable (by simp) z).hasFDerivAt
  have h2 := ((hA.differentiable (by simp) z).hasFDerivAt.clm_apply (hasFDerivAt_const p z)).inner ℝ
    (hk.1.differentiable (by simp) z).hasFDerivAt
  have h3 := (h1.congr_of_eventuallyEq (.of_forall fun x => by
    simp [ContinuousLinearMap.adjoint_inner_right])).unique h2
  simpa using DFunLike.congr_fun h3 e

/-- The equation satisfied by a weak solution times a cut-off. -/
private theorem integral_inner_cutoff (hU : IsOpen U) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hC : ContDiff ℝ ∞ C) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ0 : ∀ z ∉ K, χ z = 0) {f : ℂ → F} {g : ℂ → E} (hf : MemLp f 2)
    (hg : MemLp g 2) (hw : MemLp (fun z => χ z • g z) 2)
    (hf' : MemLp (fun z => χ z • f z + (fderiv ℝ χ z 1 • A z + fderiv ℝ χ z I • B z - χ z • C z)
      (g z)) 2)
    (h : ∀ w, IsPlaneTest U w → ∫ z, ⟪g z, planeAdjoint A B C w z⟫ = ∫ z, ⟪f z, w z⟫)
    {ψ : ℂ → F} (hψ : ContDiff ℝ ∞ ψ) (hψs : HasCompactSupport ψ) :
    ∫ z, ⟪ψ z, χ z • f z + (fderiv ℝ χ z 1 • A z + fderiv ℝ χ z I • B z - χ z • C z) (g z)⟫ =
      -∑ i, ∫ z, (⟪fderiv ℝ ψ z (![1, I] i), ![A, B] i z (χ z • g z)⟫ +
        ⟪ψ z, fderiv ℝ (![A, B] i) z (![1, I] i) (χ z • g z)⟫) := by
  have hs : tsupport (fun z => χ z • ψ z) ⊆ K := closure_minimal
    (fun z hz => by_contra fun hn => hz (by simp [hχ0 z hn])) hK.isClosed
  have hk : IsPlaneTest U fun z => χ z • ψ z :=
    ⟨hχ.smul hψ, hK.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hKU⟩
  have hD := isPlaneTest_planeAdjoint hU hA.contDiffOn hB.contDiffOn hC.contDiffOn hk
  have hw0 : ∀ z ∉ K, χ z • g z = 0 := fun z hz => by simp [hχ0 z hz]
  have hi : ∀ {A : ℂ → E →L[ℝ] F}, ContDiff ℝ ∞ A → ∀ e, Integrable fun z =>
      ⟪fderiv ℝ ψ z e, A z (χ z • g z)⟫ + ⟪ψ z, fderiv ℝ A z e (χ z • g z)⟫ := fun hA e =>
    (integrable_inner_test (contDiff_fderiv_apply hψ e).continuous (hψs.fderiv_apply ℝ e)
      (memLp_clm hK hA.continuous hw hw0)).add (integrable_inner_test hψ.continuous hψs
        (memLp_clm hK (contDiff_fderiv_apply hA e).continuous hw hw0))
  have h0 : ∫ z, (⟪χ z • ψ z, f z⟫ - ⟪planeAdjoint A B C (fun z => χ z • ψ z) z, g z⟫) = 0 := by
    rw [integral_sub (integrable_inner_test hk.1.continuous hk.2 hf)
      (integrable_inner_test hD.1.continuous hD.2 hg), sub_eq_zero]
    simpa only [real_inner_comm] using (h _ hk).symm
  have hpt : ∀ z, ⟪χ z • ψ z, f z⟫ - ⟪planeAdjoint A B C (fun z => χ z • ψ z) z, g z⟫ =
      ⟪ψ z, χ z • f z + (fderiv ℝ χ z 1 • A z + fderiv ℝ χ z I • B z - χ z • C z) (g z)⟫ +
      ((⟪fderiv ℝ ψ z 1, A z (χ z • g z)⟫ + ⟪ψ z, fderiv ℝ A z 1 (χ z • g z)⟫) +
        (⟪fderiv ℝ ψ z I, B z (χ z • g z)⟫ + ⟪ψ z, fderiv ℝ B z I (χ z • g z)⟫)) := by
    intro z
    have hd : ∀ e, fderiv ℝ (fun z => χ z • ψ z) z e =
        χ z • fderiv ℝ ψ z e + fderiv ℝ χ z e • ψ z := fun e => by
      rw [fderiv_fun_smul (hχ.differentiable (by simp) z) (hψ.differentiable (by simp) z)]
      simp
    rw [real_inner_comm (g z), planeAdjoint, inner_sub_right, inner_sub_right,
      ContinuousLinearMap.adjoint_inner_right, inner_fderiv_adjoint hU hA hk,
      inner_fderiv_adjoint hU hB hk, hd, hd]
    simp only [inner_add_right, inner_smul_right, inner_smul_left, map_smul, add_apply, sub_apply,
      smul_apply, inner_sub_right, conj_trivial, real_inner_comm (ψ z),
      real_inner_comm (fderiv ℝ ψ z 1), real_inner_comm (fderiv ℝ ψ z I)]
    ring
  rw [← sub_eq_zero, sub_neg_eq_add, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 := integral_add (integrable_inner_test hψ.continuous hψs hf') ((hi hA 1).add (hi hB I))
  simp only [Pi.add_apply] at h1
  rw [← integral_add (hi hA 1) (hi hB I), ← h1, ← h0]
  exact integral_congr_ae (ae_of_all _ fun z => (hpt z).symm)

/-- `exists_integral_planeOperator_sub_le` for an operator on the whole plane. -/
private theorem exists_integral_planeOperator_sub_le_aux (hU : IsOpen U) (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C) {c : ℝ} (hc : 0 ≤ c) (h : ∀ w, IsPlaneTest U w →
      ∫ z, ‖w z‖ ^ 2 ≤ c * ∫ z, ‖planeAdjoint A B C w z‖ ^ 2) {f : ℂ → F} (hf : MemLp f 2)
    {Q : Set ℂ} (hQ : IsCompact Q) (hQU : Q ⊆ U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℂ → E, IsPlaneTest U g ∧ ∫ z, ‖g z‖ ^ 2 ≤ c * ∫ z, ‖f z‖ ^ 2 ∧
      ∫ z in Q, ‖planeOperator A B C g z - f z‖ ^ 2 ≤ δ := by
  obtain ⟨g, hg, hgf, hgw⟩ :=
    exists_weak_solution hU hA.contDiffOn hB.contDiffOn hC.contDiffOn hc h hf
  obtain ⟨K, hK, hQK, hKU⟩ := exists_compact_between hQ hU hQU
  obtain ⟨χ, hχ1, hχ0, hχ01⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, ℂ) hQ.isClosed hQK
  have hχ : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  have hχd : ∀ z ∉ K, fderiv ℝ χ z = 0 := fun z hz =>
    (Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : ℝ)) (mem_of_superset
      (hK.isClosed.isOpen_compl.mem_nhds hz) hχ0)).trans (fderiv_const_apply _)
  have hχQ : ∀ z ∈ Q, χ z = 1 ∧ fderiv ℝ χ z = 0 := fun z hz =>
    have h1 : ∀ᶠ x in 𝓝 z, χ x = 1 := hχ1.filter_mono (nhds_le_nhdsSet hz)
    ⟨h1.self_of_nhds, (Filter.EventuallyEq.fderiv_eq (f := fun _ => (1 : ℝ)) h1).trans
      (fderiv_const_apply _)⟩
  have hw : MemLp (fun z => χ z • g z) 2 :=
    hg.of_le (hχ.continuous.aestronglyMeasurable.smul hg.1)
      (ae_of_all _ fun z => norm_smul_le_of_mem_Icc (hχ01 z) _)
  have hP : MemLp (fun z => (fderiv ℝ χ z 1 • A z + fderiv ℝ χ z I • B z - χ z • C z) (g z)) 2 := by
    refine (memLp_clm (A := fun z => fderiv ℝ χ z 1 • A z + fderiv ℝ χ z I • B z - χ z • C z) hK ?_
      (hg.indicator hK.measurableSet) fun z hz => indicator_of_notMem hz _).ae_eq
      (ae_of_all _ fun z => ?_)
    · exact ((((contDiff_fderiv_apply hχ 1).smul hA).add ((contDiff_fderiv_apply hχ I).smul hB)).sub
        (hχ.smul hC)).continuous
    · by_cases hz : z ∈ K
      · simp [hz]
      · simp [hχ0 z hz, hχd z hz]
  have hf' : MemLp (fun z => χ z • f z + (fderiv ℝ χ z 1 • A z + fderiv ℝ χ z I • B z - χ z • C z)
      (g z)) 2 := (hf.of_le (hχ.continuous.aestronglyMeasurable.smul hf.1)
    (ae_of_all _ fun z => norm_smul_le_of_mem_Icc (hχ01 z) (f z))).add hP
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn hC.continuous.continuousOn
  obtain ⟨u, hu, hus, huU, hun, huw, huf⟩ := exists_contDiff_of_weak_image (v := ![1, I])
    (a := ![A, B]) hK hU hKU (by simp [Fin.forall_fin_two, hA, hB]) hw
    (fun z hz => by simp [hχ0 z hz]) hf' (fun ψ hψ hψs => integral_inner_cutoff hU hA hB hC hK hKU
      hχ hχ0 hf hg hw hf' hgw hψ hψs) (δ := δ / (2 * (1 + M ^ 2))) (by positivity)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at huf
  refine ⟨u, ⟨hu, hus, huU⟩, hun.trans (le_trans ?_ hgf), ?_⟩
  · exact integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hg.norm.integrable_sq
      (ae_of_all _ fun z => pow_le_pow_left₀ (norm_nonneg _) (norm_smul_le_of_mem_Icc (hχ01 z) _) 2)
  have hd : ∀ z ∉ tsupport u, fderiv ℝ u z = 0 := fun z hz => fderiv_of_notMem_tsupport ℝ hz
  have hAB : Continuous fun z => A z (fderiv ℝ u z 1) + B z (fderiv ℝ u z I) :=
    ((hA.clm_apply (contDiff_fderiv_apply hu 1)).add
      (hB.clm_apply (contDiff_fderiv_apply hu I))).continuous
  have ha : MemLp (fun z => A z (fderiv ℝ u z 1) + B z (fderiv ℝ u z I) - (χ z • f z +
      (fderiv ℝ χ z 1 • A z + fderiv ℝ χ z I • B z - χ z • C z) (g z))) 2 :=
    (hAB.memLp_of_hasCompactSupport (HasCompactSupport.intro hus.isCompact fun z hz => by
      simp [hd z hz])).sub hf'
  have hb : MemLp (fun z => u z - χ z • g z) 2 :=
    (hu.continuous.memLp_of_hasCompactSupport hus).sub hw
  have hD : MemLp (fun z => planeOperator A B C u z - f z) 2 :=
    ((hAB.add (hC.clm_apply hu).continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.intro hus.isCompact fun z hz => by
        simp [hd z hz, image_eq_zero_of_notMem_tsupport hz])).sub hf
  have hi := (ha.norm.integrable_sq.const_mul 2).add (hb.norm.integrable_sq.const_mul (2 * M ^ 2))
  calc ∫ z in Q, ‖planeOperator A B C u z - f z‖ ^ 2 ≤ ∫ z in Q, _ := by
        refine setIntegral_mono_on hD.norm.integrable_sq.integrableOn hi.integrableOn
          hQ.measurableSet fun z hz => ?_
        obtain ⟨h1, h2⟩ := hχQ z hz
        have h3 : planeOperator A B C u z - f z = (A z (fderiv ℝ u z 1) + B z (fderiv ℝ u z I) -
            (χ z • f z + (fderiv ℝ χ z 1 • A z + fderiv ℝ χ z I • B z - χ z • C z) (g z))) +
            C z (u z - χ z • g z) := by
          simp [planeOperator, h1, h2]
          abel
        have h4 := ((C z).le_opNorm (u z - χ z • g z)).trans
          (mul_le_mul_of_nonneg_right (hM z hz) (norm_nonneg _))
        rw [h3]
        refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
          (add_le_add_right h4 _)) 2).trans ?_
        simp only [Pi.add_apply]
        nlinarith [sq_nonneg (‖A z (fderiv ℝ u z 1) + B z (fderiv ℝ u z I) - (χ z • f z +
          (fderiv ℝ χ z 1 • A z + fderiv ℝ χ z I • B z - χ z • C z) (g z))‖ -
            M * ‖u z - χ z • g z‖)]
    _ ≤ ∫ z, _ := setIntegral_le_integral hi (ae_of_all _ fun z => by simp; positivity)
    _ ≤ δ := by
        simp only [Pi.add_apply]
        rw [integral_add (ha.norm.integrable_sq.const_mul 2)
          (hb.norm.integrable_sq.const_mul (2 * M ^ 2)), integral_const_mul, integral_const_mul]
        have h5 : δ = 2 * (δ / (2 * (1 + M ^ 2))) + 2 * M ^ 2 * (δ / (2 * (1 + M ^ 2))) := by
          field_simp
        rw [h5]
        gcongr

/-- If an estimate holds for the adjoint, the equation of an operator of order one has approximate
solutions with the same bound. -/
theorem exists_integral_planeOperator_sub_le {U : Set ℂ} (hU : IsOpen U) {A B C : ℂ → E →L[ℝ] F}
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) (hC : ContDiffOn ℝ ∞ C U) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ w, IsPlaneTest U w →
      ∫ z, ‖w z‖ ^ 2 ≤ c * ∫ z, ‖planeAdjoint A B C w z‖ ^ 2) {f : ℂ → F} (hf : IsPlaneTest U f)
    {Q : Set ℂ} (hQ : IsCompact Q) (hQU : Q ⊆ U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℂ → E, IsPlaneTest U g ∧ ∫ z, ‖g z‖ ^ 2 ≤ c * ∫ z, ‖f z‖ ^ 2 ∧
      ∫ z in Q, ‖planeOperator A B C g z - f z‖ ^ 2 ≤ δ := by
  obtain ⟨K, hK, hQK, hKU⟩ := exists_compact_between hQ hU hQU
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨η, hη1, hη0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, ℂ) hK.isClosed hKL
  have hη : ∀ z ∈ K, η z = 1 := fun z hz => hη1.self_of_nhdsSet z hz
  have hs : ∀ {A : ℂ → E →L[ℝ] F}, ContDiffOn ℝ ∞ A U → ContDiff ℝ ∞ fun z => η z • A z := by
    intro A hA
    have h0 : tsupport (fun z => η z • A z) ⊆ L := closure_minimal
      (fun z hz => by_contra fun hn => hz (by simp [hη0 z hn])) hL.isClosed
    exact contDiff_of_tsupport hU (η.contMDiff.contDiff.contDiffOn.smul hA) (h0.trans hLU)
  have hKU' := interior_subset.trans hKU
  obtain ⟨g, hg, hgf, hgQ⟩ := exists_integral_planeOperator_sub_le_aux isOpen_interior (hs hA)
    (hs hB) (hs hC) hc (fun w hw => by
      have he : ∀ (A : ℂ → E →L[ℝ] F) x, (η x • A x).adjoint (w x) = (A x).adjoint (w x) := by
        intro A x
        by_cases hx : x ∈ interior K
        · rw [hη x (interior_subset hx), one_smul]
        · simp [image_eq_zero_of_notMem_tsupport fun h => hx (hw.3 h)]
      simpa only [planeAdjoint, he] using h w ⟨hw.1, hw.2, hw.3.trans hKU'⟩)
    (hf.1.continuous.memLp_of_hasCompactSupport hf.2) hQ hQK hδ
  refine ⟨g, ⟨hg.1, hg.2, hg.3.trans hKU'⟩, hgf, (setIntegral_congr_fun hQ.measurableSet
    fun z hz => ?_).trans_le hgQ⟩
  simp [planeOperator, hη z (interior_subset (hQK hz))]

end SeibergWitten.DiscSurface
