/-
Smooth multicurves and the topological notions of curves: a smooth simple closed curve is a
simple closed curve and an arc near each point, smooth isotopy is isotopy.
-/
import Canon.Lemmas.Surface.SmoothMulticurve
import Canon.Surface.Multicurve
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Diagram.MarkedImage
import Canon.Lemmas.Brouwer.InvarianceOfDimension

/-!
# Smooth multicurves and the topological notions

The notions of `Canon.Surface.SmoothMulticurve` are smooth forms of the notions of
`Canon.Surface.Curve` and `Canon.Surface.Multicurve`, which are stated for subsets of a
topological space.  This file proves the implications between them that need no classification
of curves.

## Main results

* `Surface.IsSmoothSimpleClosedCurve.isSimpleClosedCurve`: a smooth simple closed curve is a
  simple closed curve.
* `Surface.IsSmoothSimpleClosedCurve.isArcAt`: a smooth simple closed curve is a smooth arc near
  each of its points, as the curves of a link diagram without crossings are.
* `Surface.BoundsSmoothDisk.isSmoothSimpleClosedCurve`: a curve that bounds a smooth disc is a
  smooth simple closed curve.
* `Surface.IsSmoothMulticurve.exists_isSimpleClosedCurve`,
  `Surface.IsMulticurve.isSmoothMulticurve`: a smooth multicurve is a finite disjoint union of
  simple closed curves, and a multicurve with smooth components is a smooth multicurve.
* `Surface.SmoothIsotopic.isotopic`: smoothly isotopic subsets are isotopic.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface

open Skein Skein.SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-! ### Curves of period `1` run with period `2π` -/

omit [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  [TopologicalSpace F] in
/-- A curve of period `1`, run at the speed `1 / 2π`, has period `2π`. -/
theorem periodic_comp_div_two_pi {γ : ℝ → F} (hper : ∀ t, γ (t + 1) = γ t) :
    Function.Periodic (fun t : ℝ => γ (t / (2 * Real.pi))) (2 * Real.pi) := by
  intro t
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  show γ ((t + 2 * Real.pi) / (2 * Real.pi)) = γ (t / (2 * Real.pi))
  rw [add_div, div_self hpi, hper]

omit [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  [TopologicalSpace F] in
/-- A curve run at the speed `1 / 2π` has the same image. -/
theorem range_comp_div_two_pi (γ : ℝ → F) :
    Set.range (fun t : ℝ => γ (t / (2 * Real.pi))) = Set.range γ := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩
    refine ⟨t * (2 * Real.pi), ?_⟩
    show γ (t * (2 * Real.pi) / (2 * Real.pi)) = γ t
    rw [mul_div_cancel_right₀ _ hpi]

omit [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  [TopologicalSpace F] in
/-- If a curve takes the same value at two parameters only when they differ by an integer, then
run at the speed `1 / 2π` it takes the same value at two parameters only when they differ by a
multiple of `2π`. -/
theorem exists_sub_eq_of_comp_div_two_pi {γ : ℝ → F}
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) {s t : ℝ}
    (h : γ (s / (2 * Real.pi)) = γ (t / (2 * Real.pi))) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  obtain ⟨k, hk⟩ := hinj _ _ h
  refine ⟨-k, ?_⟩
  push_cast
  field_simp at hk
  linarith

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A smooth curve on the surface with nowhere vanishing velocity, run at the speed `1 / 2π`,
has nowhere vanishing velocity. -/
theorem mfderiv_comp_div_two_pi_ne_zero {γ : ℝ → F} (hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ)
    (himm : ∀ t, Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t)) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ (t / (2 * Real.pi))) t ≠ 0 := by
  intro h0
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hφ : DifferentiableAt ℝ (fun t : ℝ => t / (2 * Real.pi)) t :=
    differentiableAt_id.div_const _
  have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ ∘ fun t : ℝ => t / (2 * Real.pi)) t =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (t / (2 * Real.pi))).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t / (2 * Real.pi)) t) :=
    mfderiv_comp t (hsm.mdifferentiableAt (by simp)) hφ.mdifferentiableAt
  have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (t / (2 * Real.pi))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t / (2 * Real.pi)) t (1 : ℝ)) = 0 :=
    DFunLike.congr_fun (hcomp.symm.trans h0) (1 : ℝ)
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t / (2 * Real.pi)) t (1 : ℝ) =
      (2 * Real.pi)⁻¹ := by
    rw [mfderiv_eq_fderiv]
    show fderiv ℝ (fun t : ℝ => t / (2 * Real.pi)) t 1 = (2 * Real.pi)⁻¹
    rw [fderiv_apply_one_eq_deriv, deriv_div_const, deriv_id'', one_div]
  have h3 := himm _ (h1.trans (map_zero _).symm)
  rw [h2] at h3
  exact inv_ne_zero hpi h3

/-- A smooth simple closed curve is a simple closed curve: the image of an embedding of the
circle. -/
theorem IsSmoothSimpleClosedCurve.isSimpleClosedCurve {C : Set F}
    (h : IsSmoothSimpleClosedCurve C) : IsSimpleClosedCurve C := by
  obtain ⟨γ, hsm, hper, -, hinj, -, rfl⟩ := h
  have hper' := periodic_comp_div_two_pi hper
  have hsm' : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t : ℝ => γ (t / (2 * Real.pi)) :=
    hsm.comp (contDiff_id.div_const (2 * Real.pi)).contMDiff
  have hc : Continuous (Manifold.circleDescent fun t : ℝ => γ (t / (2 * Real.pi))) :=
    (Manifold.contMDiff_circleDescent hsm' hper').continuous
  have hinj' : Function.Injective (Manifold.circleDescent fun t : ℝ => γ (t / (2 * Real.pi))) :=
    Manifold.injective_circleDescent fun s t hst => exists_sub_eq_of_comp_div_two_pi hinj hst
  refine ⟨_, (hc.isClosedEmbedding hinj').isEmbedding, ?_⟩
  rw [Manifold.range_circleDescent hper', range_comp_div_two_pi]

/-- A smooth closed curve of period `1` on the surface, with nowhere vanishing velocity, lying in
the interior and taking the same value at two parameters only if they differ by an integer, is,
run at the speed `1 / 2π`, the only component of a marked diagram without vertices. -/
theorem exists_markedDiagram_of_curve {γ : ℝ → F} (hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ)
    (hper : ∀ t, γ (t + 1) = γ t)
    (himm : ∀ t, Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t))
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k)
    (hint : ∀ t, (𝓡∂ 2).IsInteriorPoint (γ t)) :
    ∃ D : Diagram.MarkedDiagram (𝓡∂ 2) F 1, (∀ t, D 0 t = γ (t / (2 * Real.pi))) ∧
      ∀ i j s t, D i s = D j t → Diagram.SameParam i j s t := by
  have hkey : ∀ (i j : Fin 1) (s t : ℝ), γ (s / (2 * Real.pi)) = γ (t / (2 * Real.pi)) →
      Diagram.SameParam i j s t := fun i j s t h =>
    ⟨Subsingleton.elim i j, exists_sub_eq_of_comp_div_two_pi hinj h⟩
  exact ⟨{ toFun := fun _ t => γ (t / (2 * Real.pi))
           finrank_eq_two' := by simp
           contMDiff' := fun _ => hsm.comp (contDiff_id.div_const (2 * Real.pi)).contMDiff
           periodic' := fun _ => periodic_comp_div_two_pi hper
           interior' := fun _ t => hint _
           mfderiv_ne_zero' := fun _ t => mfderiv_comp_div_two_pi_ne_zero hsm himm t
           transversal' := fun i j s t h hne => absurd (hkey i j s t h) hne
           no_triple' := fun i j k s t u h _ => Or.inl (hkey i j s t h)
           IsAhead := fun _ _ => False
           isAhead_periodic' := fun _ _ => Iff.rfl
           isAhead_crossing' := fun _ _ h => h.elim }, fun t => rfl,
    fun i j s t h => hkey i j s t h⟩

/-- A smooth simple closed curve is a smooth arc near each of its points: in smooth plane
coordinates centred at the point it is the first coordinate axis. -/
theorem IsSmoothSimpleClosedCurve.isArcAt {C : Set F} (h : IsSmoothSimpleClosedCurve C)
    {p : F} (hp : p ∈ C) : IsArcAt C p := by
  obtain ⟨γ, hsm, hper, himm, hinj, hint, rfl⟩ := h
  obtain ⟨t₀, rfl⟩ := hp
  obtain ⟨D, hD, hsame⟩ := exists_markedDiagram_of_curve hsm hper himm hinj hint
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h1 := D.isArcAt_of_forall_sameParam (i := 0) (s := t₀ * (2 * Real.pi))
    fun j t hjt => hsame j 0 t _ hjt
  have hU : (⋃ k, Set.range (D k)) = Set.range γ := by
    rw [← range_comp_div_two_pi γ]
    ext x
    simp only [Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨k, t, rfl⟩
      obtain rfl : k = 0 := Subsingleton.elim _ _
      exact ⟨t, (hD t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨0, t, hD t⟩
  rw [hU, hD, mul_div_cancel_right₀ _ hpi] at h1
  exact h1

/-! ### The unit circle of the plane, run once on each interval of length `1` -/

/-- The point `(cos 2πt, sin 2πt)` of the plane depends smoothly on `t`. -/
theorem contDiff_unitCircleParam :
    ContDiff ℝ ∞ fun t : ℝ =>
      (!₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] : EuclideanSpace ℝ (Fin 2)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ fun t : ℝ => Real.cos (2 * Real.pi * t)
    fun_prop
  · change ContDiff ℝ ∞ fun t : ℝ => Real.sin (2 * Real.pi * t)
    fun_prop

/-- The points `(cos 2πt, sin 2πt)` are exactly the points of the unit circle of the plane. -/
theorem range_unitCircleParam :
    (Set.range fun t : ℝ =>
      (!₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] : EuclideanSpace ℝ (Fin 2))) =
      Metric.sphere 0 1 := by
  rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one]
  ext y
  simp only [Set.mem_range, Set.mem_ofPred_eq, Fin.sum_univ_two, one_pow]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Real.cos_sq_add_sin_sq _
  · intro hy
    have hz : ‖(⟨y 0, y 1⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp only
      rw [hy, Real.sqrt_one]
    have hre := Complex.norm_mul_cos_arg (⟨y 0, y 1⟩ : ℂ)
    have him := Complex.norm_mul_sin_arg (⟨y 0, y 1⟩ : ℂ)
    rw [hz, one_mul] at hre him
    refine ⟨Complex.arg ⟨y 0, y 1⟩ / (2 * Real.pi), ?_⟩
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hre, him]
    ext i
    fin_cases i <;> rfl

/-- Two parameters with the same point `(cos 2πt, sin 2πt)` differ by an integer. -/
theorem exists_int_of_unitCircleParam_eq {t t' : ℝ}
    (h : (!₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] : EuclideanSpace ℝ (Fin 2)) =
      !₂[Real.cos (2 * Real.pi * t'), Real.sin (2 * Real.pi * t')]) : ∃ k : ℤ, t' = t + k := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h0 h1).symm
  refine ⟨k, ?_⟩
  have hpi := Real.pi_pos
  have h2 : 2 * Real.pi * (t' - t - k) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · linarith

/-- The velocity of `t ↦ (cos 2πt, sin 2πt)` vanishes nowhere: its derivative is injective. -/
theorem injective_fderiv_unitCircleParam (t : ℝ) :
    Function.Injective (fderiv ℝ (fun t : ℝ =>
      (!₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] : EuclideanSpace ℝ (Fin 2)))
      t) := by
  set c : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
    !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] with hc
  have hd : HasFDerivAt c (fderiv ℝ c t) t :=
    (contDiff_unitCircleParam.differentiable (by simp) t).hasFDerivAt
  have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have h0 : HasFDerivAt (fun s : ℝ => Real.cos (2 * Real.pi * s))
      ((EuclideanSpace.proj (0 : Fin 2)).comp (fderiv ℝ c t)) t :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp t hd
  have h1 : HasFDerivAt (fun s : ℝ => Real.sin (2 * Real.pi * s))
      ((EuclideanSpace.proj (1 : Fin 2)).comp (fderiv ℝ c t)) t :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp t hd
  have h0' := ((Real.hasDerivAt_cos _).comp t hlin).hasFDerivAt.unique h0
  have h1' := ((Real.hasDerivAt_sin _).comp t hlin).hasFDerivAt.unique h1
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have e0 := DFunLike.congr_fun h0' v
  have e1 := DFunLike.congr_fun h1' v
  simp only [ContinuousLinearMap.comp_apply, hv, map_zero,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at e0 e1
  have hpi := Real.pi_pos
  have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
  have e0' : v * Real.sin (2 * Real.pi * t) = 0 := by
    have : 2 * Real.pi * (v * Real.sin (2 * Real.pi * t)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have e1' : v * Real.cos (2 * Real.pi * t) = 0 := by
    have : 2 * Real.pi * (v * Real.cos (2 * Real.pi * t)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have : v * 1 = 0 := by
    rw [← hcs]
    linear_combination Real.cos (2 * Real.pi * t) * e1' + Real.sin (2 * Real.pi * t) * e0'
  simpa using this

/-- A curve that bounds a smooth disc is a smooth simple closed curve: the unit circle of the
coordinates, run once. -/
theorem BoundsSmoothDisk.isSmoothSimpleClosedCurve {C : Set F} (h : BoundsSmoothDisk C) :
    IsSmoothSimpleClosedCurve C := by
  obtain ⟨e, he, hes, hball, rfl⟩ := h
  set c : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
    !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] with hc
  have hcs : ∀ t, c t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun t => by
    rw [← range_unitCircleParam]
    exact Set.mem_range_self t
  have hct : ∀ t, c t ∈ e.target := fun t => hball (Metric.sphere_subset_closedBall (hcs t))
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t => e.symm (c t) :=
    hes.comp_contMDiff contDiff_unitCircleParam.contMDiff hct
  refine ⟨fun t => e.symm (c t), hγ, fun t => ?_, fun t => ?_, fun t t' htt' => ?_, fun t => ?_, ?_⟩
  · simp only [hc, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => e.symm (c t)) t :=
      (hγ t).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt (𝓡∂ 2) (𝓡 2) e (e.symm (c t)) :=
      ((he _ (e.map_target (hct t))).contMDiffAt
        (e.open_source.mem_nhds (e.map_target (hct t)))).mdifferentiableAt (by simp)
    have h3 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s => e (e.symm (c s))) t =
        (mfderiv (𝓡∂ 2) (𝓡 2) e (e.symm (c t))).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => e.symm (c t)) t) :=
      mfderiv_comp t h2 h1
    have h4 : (fun s => e (e.symm (c s))) = c := funext fun s => e.right_inv (hct s)
    rw [h4, mfderiv_eq_fderiv] at h3
    intro v w hvw
    apply injective_fderiv_unitCircleParam t
    change fderiv ℝ c t v = fderiv ℝ c t w
    rw [h3]
    exact congrArg (mfderiv (𝓡∂ 2) (𝓡 2) e (e.symm (c t))) hvw
  · have h1 := congrArg e htt'
    simp only [e.right_inv (hct t), e.right_inv (hct t')] at h1
    exact exists_int_of_unitCircleParam_eq h1
  · exact (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph (𝓡∂ 2) _).2
      ⟨e, e.map_target (hct t)⟩
  · rw [← range_unitCircleParam, ← Set.range_comp]
    rfl

/-! ### Smooth multicurves and smooth isotopy -/

/-- A smooth multicurve is the union of finitely many pairwise disjoint simple closed curves. -/
theorem IsSmoothMulticurve.exists_isSimpleClosedCurve {C : Set F} (h : IsSmoothMulticurve C) :
    ∃ (n : ℕ) (c : Fin n → Set F), (∀ i, IsSimpleClosedCurve (c i)) ∧
      Pairwise (Function.onFun Disjoint c) ∧ C = ⋃ i, c i := by
  obtain ⟨n, c, hc, hdis, hC⟩ := h
  exact ⟨n, c, fun i => (hc i).1.isSimpleClosedCurve, hdis, hC⟩

/-- A multicurve all of whose connected components are smooth simple closed curves is a smooth
multicurve: a curve that does not bound a disc does not bound a smooth disc. -/
theorem IsMulticurve.isSmoothMulticurve {C : Set F} (h : IsMulticurve C)
    (hs : ∀ p ∈ C, IsSmoothSimpleClosedCurve (connectedComponentIn C p)) :
    IsSmoothMulticurve C := by
  obtain ⟨n, c, hc, hdis, rfl⟩ := h
  refine ⟨n, c, fun i => ?_, hdis, rfl⟩
  obtain ⟨p, hp⟩ := (hc i).1.isConnected.nonempty
  have hcomp : connectedComponentIn (⋃ j, c j) p = c i :=
    connectedComponentIn_iUnion_of_mem (fun j => (hc j).1.isConnected.isPreconnected)
      (fun j => (hc j).1.isCompact.isClosed) hdis hp
  refine ⟨?_, fun hb => (hc i).2 (hb.boundsDisk)⟩
  have h1 := hs p (Set.mem_iUnion.2 ⟨i, hp⟩)
  rwa [hcomp] at h1

/-- Smoothly isotopic subsets are isotopic: the isotopy of the surface, restricted to the times
of the unit interval and to the subset, is an isotopy through embeddings. -/
theorem SmoothIsotopic.isotopic {C D : Set F} (h : SmoothIsotopic C D) : IsotopicB C D := by
  obtain ⟨Φ, h1, h0, him⟩ := h
  refine ⟨fun q => (Φ ((q.1 : ℝ), (q.2 : F))).2, ?_, fun t => ?_, fun x => ?_, ?_⟩
  · exact continuous_snd.comp (Φ.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)))
  · exact (timeMap Φ.toHomeomorph h1 t).isEmbedding.comp Topology.IsEmbedding.subtypeVal
  · show (Φ (((0 : unitInterval) : ℝ), (x : F))).2 = x
    rw [Set.Icc.coe_zero, h0]
  · rw [← him]
    ext y
    simp [Set.Icc.coe_one]

end Surface
