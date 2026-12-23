/-
Coordinates at a transverse intersection of a curve and a moving curve.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossingChart
import Canon.Lemmas.Skein.Homotopy.EventChart

/-!
# Coordinates at a transverse intersection

Let a curve `γ` and a surface `σ`, swept out by a moving curve, pass through an interior point
of a three-manifold, transversally.  Then there is an injective immersion of `E3` which, near
the origin, carries the first axis to `γ` and the plane of the last two axes to `σ`.

## Main results

* `Skein.KCF.exists_isLocalDiffeomorphAt_of_transverse₃`: the local model.
* `Skein.KCF.exists_injective_chart_of_isLocalDiffeomorphAt`: the coordinates on all of `E3`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Euclidean space of three coordinates. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

omit [IsManifold I ∞ M] in
/-- A map read in a chart about the value at `x` is differentiable at `x`, and its derivative
takes on a direction the velocity of the curve through `x` in this direction. -/
theorem exists_hasFDerivAt_extChartAt_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → M} (hf : ContMDiff 𝓘(ℝ, V) I ∞ f) {x : V} {p : M} (hp : f x = p) :
    ∃ L : V →L[ℝ] E, HasFDerivAt (fun y => extChartAt I p (f y)) L x ∧
      ∀ (c : ℝ → V) (v : V) (t : ℝ), c t = x → HasDerivAt c v t → ContDiff ℝ ∞ c →
        L v = velocity I (fun s => f (c s)) t := by
  subst hp
  have h1 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (fun y => extChartAt I (f x) (f y)) x :=
    ContMDiffAt.comp x contMDiffAt_extChartAt hf.contMDiffAt
  have hd : DifferentiableAt ℝ (fun y => extChartAt I (f x) (f y)) x :=
    (contMDiffAt_iff_contDiffAt.1 h1).differentiableAt (by simp)
  refine ⟨_, hd.hasFDerivAt, fun c v t hct hc hcs => ?_⟩
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun s => f (c s)) t :=
    hf.contMDiffAt.comp t hcs.contMDiff.contMDiffAt
  have h3 := hasDerivAt_extChartAt_comp h2
  rw [hct] at h3
  have h4 : HasDerivAt (fun s => extChartAt I (f x) (f (c s)))
      (fderiv ℝ (fun y => extChartAt I (f x) (f y)) x v) t := by
    have := (hct ▸ hd.hasFDerivAt : HasFDerivAt (fun y => extChartAt I (f x) (f y))
      (fderiv ℝ (fun y => extChartAt I (f x) (f y)) x) (c t))
    exact this.comp_hasDerivAt t hc
  exact h4.unique h3

/-- **The local model of a transverse intersection in dimension three.**  A curve and a surface
through an interior point, whose velocities there are linearly independent, are the first axis
and the plane of the other two axes of a local diffeomorphism at the origin of `E3`. -/
theorem exists_isLocalDiffeomorphAt_of_transverse₃ [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 3) {γ : ℝ → M} {σ : ℝ × ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ σ)
    {t₀ : ℝ} (h : σ (0, 0) = γ t₀) (hint : I.IsInteriorPoint (γ t₀))
    (htr : ∀ x y z : ℝ, x • velocity I γ t₀ + y • velocity I (fun s => σ (s, 0)) 0 +
      z • velocity I (fun u => σ (0, u)) 0 = 0 → x = 0 ∧ y = 0 ∧ z = 0) :
    ∃ f : E3 → M, IsLocalDiffeomorphAt 𝓘(ℝ, E3) I ∞ f 0 ∧
      ∀ᶠ q in 𝓝 (0 : E3), f !₂[q 0, 0, 0] = γ (t₀ + q 0) ∧
        f !₂[0, q 1, q 2] = σ (q 1, q 2) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set φ := extChartAt I (γ t₀) with hφ
  have hsrc : IsOpen φ.source := isOpen_extChartAt_source (γ t₀)
  let P0 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  let P12 : E3 →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).prod (EuclideanSpace.proj (2 : Fin 3))
  have hP0 : ∀ q, P0 q = q 0 := fun q => rfl
  have hP12 : ∀ q, P12 q = (q 1, q 2) := fun q => rfl
  set a : E3 → M := fun q => γ (t₀ + P0 q) with hadef
  set b : E3 → M := fun q => σ (P12 q) with hbdef
  have ha : ContMDiff 𝓘(ℝ, E3) I ∞ a :=
    hγ.comp (contDiff_const.add P0.contDiff).contMDiff
  have hb : ContMDiff 𝓘(ℝ, E3) I ∞ b := hσ.comp P12.contDiff.contMDiff
  have ha0 : a 0 = γ t₀ := by simp [hadef]
  have hb0 : b 0 = γ t₀ := by
    simp only [hbdef, map_zero, Prod.zero_eq_mk, h]
  set U : Set E3 := a ⁻¹' φ.source ∩ b ⁻¹' φ.source with hU
  have hUo : IsOpen U := (hsrc.preimage ha.continuous).inter (hsrc.preimage hb.continuous)
  have h0U : (0 : E3) ∈ U :=
    ⟨by show a 0 ∈ φ.source; rw [ha0]; exact mem_extChartAt_source _,
      by show b 0 ∈ φ.source; rw [hb0]; exact mem_extChartAt_source _⟩
  set G : E3 → E := fun q => φ (a q) + φ (b q) - φ (γ t₀) with hG
  have hG0 : G 0 = φ (γ t₀) := by simp [hG, ha0, hb0]
  have hGsm : ∀ q ∈ U, ContDiffAt ℝ ∞ G q := by
    intro q hq
    have h1 : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E) ∞ (fun q => φ (a q)) q :=
      ContMDiffAt.comp q (contMDiffAt_extChartAt' (by rw [← extChartAt_source I]; exact hq.1))
        ha.contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E) ∞ (fun q => φ (b q)) q :=
      ContMDiffAt.comp q (contMDiffAt_extChartAt' (by rw [← extChartAt_source I]; exact hq.2))
        hb.contMDiffAt
    exact ((contMDiffAt_iff_contDiffAt.1 h1).add (contMDiffAt_iff_contDiffAt.1 h2)).sub
      contDiffAt_const
  obtain ⟨La, hLa, hLa'⟩ := exists_hasFDerivAt_extChartAt_comp ha ha0
  obtain ⟨Lb, hLb, hLb'⟩ := exists_hasFDerivAt_extChartAt_comp hb hb0
  have hGd : HasFDerivAt G (La + Lb) 0 := (hLa.add hLb).sub_const _
  let e : Fin 3 → E3 := fun i => EuclideanSpace.single i 1
  have hline : ∀ i, HasDerivAt (fun s : ℝ => s • e i) (e i) 0 ∧
      ContDiff ℝ ∞ fun s : ℝ => s • e i := fun i =>
    ⟨by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (e i), contDiff_id.smul contDiff_const⟩
  have hvel : ∀ (f : ℝ → M) (c : ℝ), velocity I (fun _ : ℝ => f c) 0 = 0 := fun f c => by
    rw [velocity, mfderiv_const]
    rfl
  have va : ∀ i, La (e i) = velocity I (fun s : ℝ => a (s • e i)) 0 := fun i =>
    hLa' _ _ 0 (zero_smul ℝ _) (hline i).1 (hline i).2
  have vb : ∀ i, Lb (e i) = velocity I (fun s : ℝ => b (s • e i)) 0 := fun i =>
    hLb' _ _ 0 (zero_smul ℝ _) (hline i).1 (hline i).2
  have hγv : velocity I (fun s => γ (t₀ + s)) 0 = velocity I γ t₀ := by
    have h1 : HasDerivAt (fun s => φ (γ (t₀ + s))) (velocity I γ t₀) 0 := by
      refine HasDerivAt.comp_const_add (f := fun s => φ (γ s)) t₀ 0 ?_
      rw [add_zero]
      exact hasDerivAt_extChartAt_comp hγ.contMDiffAt
    have h2 : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s => γ (t₀ + s) :=
      hγ.comp (contDiff_const.add contDiff_id).contMDiff
    have h3 := hasDerivAt_extChartAt_comp (t := (0 : ℝ)) h2.contMDiffAt
    rw [show γ (t₀ + 0) = γ t₀ by rw [add_zero]] at h3
    exact h3.unique h1
  have e0 : (fun s : ℝ => a (s • e 0)) = fun s => γ (t₀ + s) := by
    funext s; simp [hadef, hP0, e]
  have e1 : (fun s : ℝ => a (s • e 1)) = fun _ => γ t₀ := by
    funext s; simp [hadef, hP0, e]
  have e2 : (fun s : ℝ => a (s • e 2)) = fun _ => γ t₀ := by
    funext s; simp [hadef, hP0, e]
  have f0 : (fun s : ℝ => b (s • e 0)) = fun _ => σ (0, 0) := by
    funext s; simp [hbdef, hP12, e]
  have f1 : (fun s : ℝ => b (s • e 1)) = fun s => σ (s, 0) := by
    funext s; simp [hbdef, hP12, e]
  have f2 : (fun s : ℝ => b (s • e 2)) = fun s => σ (0, s) := by
    funext s; simp [hbdef, hP12, e]
  have L0 : (La + Lb) (e 0) = velocity I γ t₀ := by
    rw [add_apply, va, vb, e0, f0, hγv, hvel (fun _ => σ (0, 0)) 0, add_zero]
  have L1 : (La + Lb) (e 1) = velocity I (fun s => σ (s, 0)) 0 := by
    rw [add_apply, va, vb, e1, f1, hvel γ t₀, zero_add]
  have L2 : (La + Lb) (e 2) = velocity I (fun s => σ (0, s)) 0 := by
    rw [add_apply, va, vb, e2, f2, hvel γ t₀, zero_add]
  have hsum : ∀ v : E3, v = v 0 • e 0 + v 1 • e 1 + v 2 • e 2 := fun v => by
    ext k; fin_cases k <;> simp [e]
  have hinj : Injective (La + Lb) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [hsum v, map_add, map_add, map_smul, map_smul, map_smul, L0, L1, L2] at hv
    obtain ⟨x0, x1, x2⟩ := htr _ _ _ hv
    rw [hsum v, x0, x1, x2]
    simp
  have hfin : Module.finrank ℝ E3 = Module.finrank ℝ E := by
    rw [hE, finrank_euclideanSpace_fin]
  have hLbij : Bijective (La + Lb) := ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    hfin (f := ((La + Lb : E3 →L[ℝ] E) : E3 →ₗ[ℝ] E))).1 hinj⟩
  have htgt : interior φ.target ∈ 𝓝 (G 0) := by
    rw [hG0]
    exact isOpen_interior.mem_nhds (ModelWithCorners.isInteriorPoint_iff.1 hint)
  have hev : ∀ᶠ q in 𝓝 (0 : E3), q ∈ U ∧ G q ∈ interior φ.target :=
    (hUo.eventually_mem h0U).and ((hGsm 0 h0U).continuousAt htgt)
  have hfsm : ∀ᶠ q in 𝓝 (0 : E3), ContMDiffAt 𝓘(ℝ, E3) I ∞ (fun q => φ.symm (G q)) q := by
    filter_upwards [hev] with q hq
    have h1 : ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm (G q) :=
      (contMDiffOn_extChartAt_symm (γ t₀)).contMDiffAt (mem_interior_iff_mem_nhds.1 hq.2)
    exact h1.comp q (contMDiffAt_iff_contDiffAt.2 (hGsm q hq.1))
  have hf0 : φ.symm (G 0) = γ t₀ := by rw [hG0]; exact extChartAt_to_inv (γ t₀)
  have hfd : ∀ v, mfderiv 𝓘(ℝ, E3) I (fun q => φ.symm (G q)) 0 v = (La + Lb) v := by
    intro v
    have hmd : MDifferentiableAt 𝓘(ℝ, E3) I (fun q => φ.symm (G q)) 0 :=
      hfsm.self_of_nhds.mdifferentiableAt (by simp)
    have h1 : HasFDerivWithinAt
        (writtenInExtChartAt 𝓘(ℝ, E3) I (0 : E3) (fun q => φ.symm (G q)))
        (mfderiv 𝓘(ℝ, E3) I (fun q => φ.symm (G q)) 0) (range 𝓘(ℝ, E3))
        (extChartAt 𝓘(ℝ, E3) (0 : E3) 0) := hmd.hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id, id, Function.comp_id,
      hf0] at h1
    have h2 : HasFDerivAt (fun q => φ (φ.symm (G q)))
        (show E3 →L[ℝ] E from mfderiv 𝓘(ℝ, E3) I (fun q => φ.symm (G q)) 0) 0 :=
      hasFDerivWithinAt_univ.1 h1
    have h3 : (fun q => φ (φ.symm (G q))) =ᶠ[𝓝 0] G := by
      filter_upwards [hev] with q hq
      exact φ.right_inv (interior_subset hq.2)
    exact DFunLike.congr_fun ((h2.congr_of_eventuallyEq h3.symm).unique hGd) v
  refine ⟨fun q => φ.symm (G q), Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hfsm ?_, ?_⟩
  · rw [show ⇑(mfderiv 𝓘(ℝ, E3) I (fun q => φ.symm (G q)) 0) = ⇑(La + Lb) from funext hfd]
    exact hLbij
  · filter_upwards [hUo.eventually_mem h0U] with q hq
    have h1 : a !₂[q 0, 0, 0] = a q := by simp [hadef, hP0]
    have h1' : b !₂[q 0, 0, 0] = γ t₀ := by simp [hbdef, hP12, h]
    have h2 : a !₂[0, q 1, q 2] = γ t₀ := by simp [hadef, hP0]
    have h2' : b !₂[0, q 1, q 2] = b q := by simp [hbdef, hP12]
    constructor
    · show φ.symm (φ (a !₂[q 0, 0, 0]) + φ (b !₂[q 0, 0, 0]) - φ (γ t₀)) = _
      rw [h1, h1', add_sub_cancel_right]
      exact φ.left_inv hq.1
    · show φ.symm (φ (a !₂[0, q 1, q 2]) + φ (b !₂[0, q 1, q 2]) - φ (γ t₀)) = _
      rw [h2, h2', add_sub_cancel_left]
      exact φ.left_inv hq.2

omit [IsManifold I ∞ M] in
/-- **Coordinates from a local diffeomorphism.**  For a local diffeomorphism `f` at the origin and
a neighbourhood `N` of it, some injective immersion `φ` of space is `q ↦ f (w • q)` on the cube
`|q k| ≤ 8`, with `w • q ∈ N` there. -/
theorem exists_injective_chart_of_isLocalDiffeomorphAt {f : E3 → M}
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, E3) I ∞ f 0) {N : Set E3} (hN : N ∈ 𝓝 0) :
    ∃ (φ : E3 → M) (w : ℝ), 0 < w ∧ ContMDiff 𝓘(ℝ, E3) I ∞ φ ∧ Injective φ ∧
      (∀ q, Bijective (mfderiv 𝓘(ℝ, E3) I φ q)) ∧
      ∀ q : E3, (∀ k, |q k| ≤ 8) → w • q ∈ N ∧ φ q = f (w • q) := by
  obtain ⟨Φ, h0, hΦ⟩ := hf
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (Φ.open_source.mem_nhds h0) hN)
  set d : Fin 3 → ℝ := fun _ => ε / 10 with hd
  have hd0 : ∀ k, d k ≠ 0 := fun _ => (by positivity : (0 : ℝ) < ε / 10).ne'
  set G : E3 → E3 := fun q => Homotopy.squashScale d ((1 / 2 : ℝ) • q) with hG
  have hGs : ContDiff ℝ ∞ G :=
    (Homotopy.contDiff_squashScale d).comp (contDiff_id.const_smul (1 / 2 : ℝ))
  have hlt : ∀ q, G q ∈ Metric.ball (0 : E3) ε := fun q => by
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' hε, Fin.sum_univ_three]
    have h1 : ∀ k, ‖G q k‖ ^ 2 ≤ (ε / 2) ^ 2 := fun k => by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [Real.norm_eq_abs, hG, Homotopy.squashScale_apply, abs_mul, hd,
        abs_of_pos (by positivity : (0 : ℝ) < ε / 10)]
      nlinarith [Homotopy.abs_squashLine_lt (((1 / 2 : ℝ) • q) k)]
    nlinarith [h1 0, h1 1, h1 2]
  have hid : ∀ q : E3, (∀ k, |q k| ≤ 8) → G q = (ε / 20) • q := fun q hq => by
    rw [hG]
    simp only
    rw [Homotopy.squashScale_of_abs_le d fun k => by
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul]
      norm_num
      linarith [hq k]]
    ext k
    simp only [PiLp.smul_apply, smul_eq_mul, hd]
    ring
  have hloc : ∀ q, IsLocalDiffeomorphAt 𝓘(ℝ, E3) I ∞ f (G q) := fun q =>
    ⟨Φ, (hball (hlt q)).1, hΦ⟩
  refine ⟨fun q => f (G q), ε / 20, by positivity,
    fun q => (hloc q).contMDiffAt.comp q hGs.contMDiff.contMDiffAt, fun q q' hqq' => ?_,
    fun q => ?_, fun q hq => ⟨hid q hq ▸ (hball (hlt q)).2, congrArg f (hid q hq)⟩⟩
  · have h1 := (hball (hlt q)).1
    have h2 := (hball (hlt q')).1
    have h3 : Φ (G q) = Φ (G q') := by rw [← hΦ h1, ← hΦ h2]; exact hqq'
    exact smul_right_injective E3 (by norm_num : (1 / 2 : ℝ) ≠ 0)
      (Homotopy.injective_squashScale hd0 (Φ.injOn h1 h2 h3))
  · have hh : HasFDerivAt (fun q : E3 => (1 / 2 : ℝ) • q)
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E3) q := (hasFDerivAt_id q).const_smul (1 / 2 : ℝ)
    have hGd : HasFDerivAt G ((fderiv ℝ (Homotopy.squashScale d) ((1 / 2 : ℝ) • q)).comp
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E3)) q :=
      (((Homotopy.contDiff_squashScale d).differentiable (by simp)) _).hasFDerivAt.comp q hh
    have e := mfderiv_comp q ((hloc q).mdifferentiableAt (by simp))
      hGd.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hGd.fderiv] at e
    change Bijective (mfderiv 𝓘(ℝ, E3) I (f ∘ G) q)
    rw [e]
    refine ((hloc q).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      ((Homotopy.bijective_fderiv_squashScale hd0 _).comp ?_)
    show Bijective fun v : E3 => (1 / 2 : ℝ) • v
    exact ⟨smul_right_injective E3 (by norm_num), fun v => ⟨(2 : ℝ) • v, by simp [smul_smul]⟩⟩

end Skein.KCF
