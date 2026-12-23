import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.Skein.Curves
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Curves on oriented surfaces are cores of bands

About every simple closed curve of an oriented surface there is a band with that curve as core
which preserves orientation. The band is got by composing finitely many moves, each supported in
a chart and pushing the curve to its positive side, and cutting down to a thin strip.

## Main results

* `Canon.SimpleClosedCurve.exists_band`: the band.
-/

noncomputable section

open Set Function Filter Module Topology
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (finrank ℝ E = 2)]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

namespace SimpleClosedCurve

variable (γ : SimpleClosedCurve 𝓘(ℝ, E) M)

/-- The linear map of the plane to the tangent plane given by the velocity and a second vector. -/
def frameLinear (t : ℝ) (v : E) : ℝ × ℝ →L[ℝ] E :=
  (ContinuousLinearMap.toSpanSingleton ℝ (γ.velocity t)).coprod
    (ContinuousLinearMap.toSpanSingleton ℝ v)

omit [FiniteDimensional ℝ E] [Fact (finrank ℝ E = 2)] [T2Space M]
  [IsManifold 𝓘(ℝ, E) ∞ M] in
lemma frameLinear_apply (t : ℝ) (v : E) (z : ℝ × ℝ) :
    γ.frameLinear t v z = z.1 • γ.velocity t + z.2 • v := by
  simp [frameLinear]

omit [FiniteDimensional ℝ E] [Fact (finrank ℝ E = 2)] [T2Space M]
  [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The velocity has period one. -/
lemma velocity_add_int (t : ℝ) (m : ℤ) : γ.velocity (t + m) = γ.velocity t := by
  have h : γ.toFun = γ.toFun ∘ fun u => u + (m : ℝ) := funext fun u => by
    have := γ.periodic.int_mul m u
    simpa using this.symm
  have hd : HasFDerivAt (fun u : ℝ => u + (m : ℝ)) (ContinuousLinearMap.id ℝ ℝ) t :=
    (hasFDerivAt_id t).add_const _
  have hc := mfderiv_comp t
    (γ.contMDiff_toFun.mdifferentiableAt (by simp) (x := t + m))
    hd.differentiableAt.mdifferentiableAt
  rw [← h, mfderiv_eq_fderiv, hd.fderiv] at hc
  exact (congrArg (fun L : ℝ →L[ℝ] E => L 1) hc).symm

omit [FiniteDimensional ℝ E] [Fact (finrank ℝ E = 2)] [T2Space M]
  [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The differential of a map of the plane which extends the curve, at a point of the line. -/
lemma differential_eq_frameLinear {F : ℝ × ℝ → M} {t : ℝ}
    (hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) F (t, 0))
    (h : ∀ᶠ u in 𝓝 t, F (u, 0) = γ u) :
    differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) F (t, 0) =
      γ.frameLinear t (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun s => F (t, s)) 0 (1 : ℝ)) := by
  set D : ℝ × ℝ →L[ℝ] E := differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) F (t, 0)
  have h₁ : γ.velocity t = D (1, 0) := by
    have hd : HasFDerivAt (fun u : ℝ => (u, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℝ ℝ) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const 0 t)
    have hc := mfderiv_comp t (f := fun u : ℝ => (u, (0 : ℝ))) (g := F) hF
      hd.differentiableAt.mdifferentiableAt
    have hev : (F ∘ fun u : ℝ => (u, (0 : ℝ))) =ᶠ[𝓝 t] γ.toFun := h
    rw [mfderiv_eq_fderiv, hd.fderiv, hev.mfderiv_eq] at hc
    exact congrArg (fun L : ℝ →L[ℝ] E => L 1) hc
  have h₂ : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun s => F (t, s)) 0 (1 : ℝ) = D (0, 1) := by
    have hd : HasFDerivAt (fun s : ℝ => (t, s)) (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
      (hasFDerivAt_const t 0).prodMk (hasFDerivAt_id 0)
    have hc := mfderiv_comp (0 : ℝ) (f := fun s : ℝ => (t, s)) (g := F) hF
      hd.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hd.fderiv] at hc
    exact congrArg (fun L : ℝ →L[ℝ] E => L 1) hc
  ext
  · simp [frameLinear, h₁]
  · simp [frameLinear, h₂]

variable (o : ManifoldOrientation 𝓘(ℝ, E) M) (p : Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ))))

/-- A tangent vector at a point of the curve points to its positive side. -/
def IsPositiveSide (t : ℝ) (v : E) : Prop :=
  PreservesOrientation (γ.frameLinear t v).toLinearMap p (o.orient (γ t))

variable {γ o p}

omit [T2Space M] [Fact (finrank ℝ E = 2)] in
/-- Pointing to the positive side is positivity of a linear form. -/
lemma IsPositiveSide.exists_form {t : ℝ} {v₀ : E} (h : γ.IsPositiveSide o p t v₀) :
    ∃ φ : E →ₗ[ℝ] ℝ, ∀ v, γ.IsPositiveSide o p t v ↔ 0 < φ v := by
  let e := LinearEquiv.ofBijective (γ.frameLinear t v₀).toLinearMap h.bijective
  let φ : E →ₗ[ℝ] ℝ := (LinearMap.snd ℝ ℝ ℝ) ∘ₗ e.symm.toLinearMap
  refine ⟨φ, fun v => ?_⟩
  let S : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    (LinearMap.toSpanSingleton ℝ (ℝ × ℝ) (1, 0)).coprod (LinearMap.toSpanSingleton ℝ _ (e.symm v))
  have hS : (γ.frameLinear t v).toLinearMap = (γ.frameLinear t v₀).toLinearMap ∘ₗ S := by
    have hv : γ.frameLinear t v₀ (e.symm v) = v := e.apply_symm_apply v
    refine LinearMap.ext fun z => ?_
    show γ.frameLinear t v z = γ.frameLinear t v₀ (S z)
    have : S z = z.1 • ((1, 0) : ℝ × ℝ) + z.2 • e.symm v := by simp [S]
    rw [this, map_add, map_smul, map_smul, hv]
    simp [frameLinear_apply]
  have hdet : LinearMap.det S = φ v := by
    rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ) S, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, S, φ]
  rw [IsPositiveSide, hS, ← hdet, ← preservesOrientation_self_iff_det_pos S p]
  exact ⟨fun h' => PreservesOrientation.of_comp_left h h', fun h' => h'.comp h⟩

omit [T2Space M] in
/-- Some vector points to the positive side. -/
lemma exists_isPositiveSide (t : ℝ) : ∃ v, γ.IsPositiveSide o p t v := by
  obtain ⟨w, hw⟩ : ∃ w, w ∉ Submodule.span ℝ {γ.velocity t} := by
    by_contra hcon
    have h₁ : finrank ℝ (Submodule.span ℝ {γ.velocity t}) ≤ 1 := by
      exact (finrank_span_singleton (show γ.velocity t ≠ 0 from γ.immersion t)).le
    have htop : Submodule.span ℝ {γ.velocity t} = ⊤ :=
      Submodule.eq_top_iff'.2 fun x => not_not.1 (not_exists.1 hcon x)
    rw [htop, finrank_top, (Fact.out : finrank ℝ E = 2)] at h₁
    omega
  have hinj : Injective (γ.frameLinear t w) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    rw [frameLinear_apply] at hz
    have h₂ : z.2 = 0 := by
      by_contra h₂
      refine hw (Submodule.mem_span_singleton.2 ⟨-(z.1 / z.2), ?_⟩)
      have := congrArg (fun x : E => z.2⁻¹ • x) hz
      simp only [smul_add, smul_smul, smul_zero, inv_mul_cancel₀ h₂, one_smul] at this
      rw [neg_smul, neg_eq_iff_add_eq_zero, div_eq_inv_mul]
      exact this
    rw [h₂, zero_smul, add_zero] at hz
    replace hz : z.1 = 0 :=
      (smul_eq_zero.1 hz).resolve_right (show γ.velocity t ≠ 0 from γ.immersion t)
    exact Prod.ext hz h₂
  have hbij : Bijective (γ.frameLinear t w).toLinearMap :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [(Fact.out : finrank ℝ E = 2)]; simp)).1 hinj⟩
  rcases preservesOrientation_or_neg hbij p (o.orient (γ t)) with h | h
  · exact ⟨w, h⟩
  · refine ⟨-w, ?_⟩
    let R : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := LinearMap.prodMap LinearMap.id (-LinearMap.id)
    have hdet : LinearMap.det R = -1 := by
      rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ) R, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, R]
    have hR : Bijective R := by
      have : Involutive R := fun z => by simp [R]
      exact this.bijective
    have hRn : PreservesOrientation R p (-p) := by
      refine (preservesOrientation_or_neg hR p p).resolve_left fun h' => ?_
      rw [preservesOrientation_self_iff_det_pos, hdet] at h'
      linarith
    have hfl : (γ.frameLinear t (-w)).toLinearMap = (γ.frameLinear t w).toLinearMap ∘ₗ R :=
      LinearMap.ext fun z => by
        show γ.frameLinear t (-w) z = γ.frameLinear t w (R z)
        simp [frameLinear_apply, R]
    rw [IsPositiveSide, hfl, ← neg_neg (o.orient (γ t))]
    exact hRn.comp (preservesOrientation_neg_iff.2 h)

omit [Fact (finrank ℝ E = 2)] [T2Space M] in
/-- Every point is the origin of a copy of the whole model space, embedded as an open set. -/
lemma _root_.Canon.exists_modelSpace_embedding (x₀ : M) :
    ∃ c : E → M, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c ∧ IsOpenEmbedding c ∧
      (∀ q, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c q)) ∧ c 0 = x₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (chartAt E x₀).open_target _ (mem_chart_target E x₀)
  let c := (OpenPartialHomeomorph.univBall (chartAt E x₀ x₀) r).trans (chartAt E x₀).symm
  have hbs : ∀ q, OpenPartialHomeomorph.univBall (chartAt E x₀ x₀) r q ∈ (chartAt E x₀).target :=
    fun q => hball (by
      rw [← OpenPartialHomeomorph.univBall_target (chartAt E x₀ x₀) hr]
      exact OpenPartialHomeomorph.map_source _ (by simp))
  have hcs : c.source = univ := eq_univ_of_forall fun q => ⟨by simp, hbs q⟩
  have hmd : c.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) := by
    refine OpenPartialHomeomorph.MDifferentiable.trans ⟨?_, ?_⟩ (mdifferentiable_chart x₀).symm
    · exact (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).contMDiff.mdifferentiable
        (by simp) |>.mdifferentiableOn
    · rw [OpenPartialHomeomorph.univBall_target _ hr]
      exact OpenPartialHomeomorph.contDiffOn_univBall_symm (n := (⊤ : ℕ∞)) |>.contMDiffOn
        |>.mdifferentiableOn (by simp)
  have hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c :=
    contMDiffOn_chart_symm.comp_contMDiff
      (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).contMDiff hbs
  have hemb : IsOpenEmbedding c := c.isOpenEmbedding hcs
  have hbij : ∀ q, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c q) :=
    fun q => hmd.mfderiv_bijective (by simp [hcs])
  exact ⟨c, hφ, hemb, hbij, by simp [c, mem_chart_source E x₀]⟩

variable (γ o p)

/-- A move of the surface, parametrised by the line and starting at the identity, which pushes
no point of the curve to the negative side. -/
structure SideMove where
  /-- The move. -/
  toFun : ℝ × M → M
  contMDiff : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ toFun
  apply_zero : ∀ x, toFun (0, x) = x
  eq_zero_or_pos : ∀ t, mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun s => toFun (s, γ t)) 0 (1 : ℝ) = (0 : E) ∨
    γ.IsPositiveSide o p t (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun s => toFun (s, γ t)) 0 (1 : ℝ))

/-- The velocity with which a move pushes the point of the curve at the parameter. -/
def SideMove.push {γ : SimpleClosedCurve 𝓘(ℝ, E) M} {o : ManifoldOrientation 𝓘(ℝ, E) M}
    {p : Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ)))} (μ : γ.SideMove o p) (t : ℝ) : E :=
  mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun s => μ.toFun (s, γ t)) 0 (1 : ℝ)

/-- Near every parameter some move pushes the curve strictly to its positive side. -/
theorem exists_sideMove (t₀ : ℝ) :
    ∃ μ : γ.SideMove o p, ∀ᶠ t in 𝓝 t₀, γ.IsPositiveSide o p t (μ.push t) := by
  set x₀ := γ t₀
  obtain ⟨c, hφ, hemb, hbij, hc0⟩ := exists_modelSpace_embedding (E := E) x₀
  obtain ⟨v₁, hv₁⟩ := exists_isPositiveSide (γ := γ) (o := o) (p := p) t₀
  obtain ⟨v, hv⟩ : ∃ v : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c 0 v : E) = v₁ := (hbij 0).2 v₁
  let F : ℝ × ℝ → M := fun z => c (invFun c (γ z.1) + z.2 • v)
  have hFs : ∀ t, γ t ∈ Set.range c → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ F (t, 0) := by
    rintro t ⟨q, hq⟩
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun z : ℝ × ℝ => invFun c (γ z.1)) (t, 0) :=
      ContMDiffAt.comp (x := ((t, 0) : ℝ × ℝ)) (g := invFun c)
        (f := fun z : ℝ × ℝ => γ z.1)
        (by show ContMDiffAt _ _ _ _ (γ t); rw [← hq]; exact contMDiffAt_invFun hφ hemb (hbij q))
        (γ.contMDiff_toFun.comp contDiff_fst.contMDiff).contMDiffAt
    refine (hφ _).comp _ ?_
    exact h1.add ((contDiff_snd.smul contDiff_const).contMDiff.contMDiffAt)
  have hFline : ∀ t, γ t ∈ Set.range c → ∀ᶠ u in 𝓝 t, F (u, 0) = γ u := by
    intro t ht
    filter_upwards [(γ.contMDiff_toFun.continuous.continuousAt (x := t)).preimage_mem_nhds
      (hemb.isOpen_range.mem_nhds ht)] with u hu
    obtain ⟨q, hq⟩ := hu
    simp [F, ← hq, leftInverse_invFun hemb.injective q]
  have hFd : ∀ t q, c q = γ t → differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) F (t, 0) =
      γ.frameLinear t (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c q v) := by
    intro t q hq
    rw [γ.differential_eq_frameLinear ((hFs t ⟨q, hq⟩).mdifferentiableAt (by simp))
      (hFline t ⟨q, hq⟩)]
    congr 1
    have hd : HasFDerivAt (fun s : ℝ => q + s • v)
        (ContinuousLinearMap.toSpanSingleton ℝ v) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q).hasFDerivAt
    have hc := mfderiv_comp_of_eq (x := (0 : ℝ)) (f := fun s : ℝ => q + s • v) (g := c) (y := q)
      ((hφ _).mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt (by simp)
    rw [mfderiv_eq_fderiv, hd.fderiv] at hc
    have he : (fun s : ℝ => F (t, s)) = c ∘ fun s : ℝ => q + s • v := funext fun s => by
      simp [F, ← hq, leftInverse_invFun hemb.injective q]
    rw [he]
    refine (congrArg (fun L : ℝ →L[ℝ] E => L 1) hc).trans ?_
    show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (q + (0 : ℝ) • v)
      (ContinuousLinearMap.toSpanSingleton ℝ v 1) = _
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    exact congrArg (fun y => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c y v : E))
      (show q + (0 : ℝ) • v = q by simp)
  have hx₀ : x₀ ∈ Set.range c := ⟨0, hc0⟩
  let oP := ManifoldOrientation.ofVectorSpace p
  have hJ : ∀ᶠ z in 𝓝 ((t₀, 0) : ℝ × ℝ), PreservesOrientationAt oP o F z := by
    refine PreservesOrientationAt.eventually ?_ ((hFs t₀ hx₀).of_le (by simp))
    rw [PreservesOrientationAt, hFd t₀ 0 hc0, hv]
    have : F (t₀, 0) = γ t₀ := (hFline t₀ hx₀).self_of_nhds
    rw [this]
    exact hv₁
  have hJ' : ∀ᶠ t in 𝓝 t₀, γ t ∈ Set.range c ∧ PreservesOrientationAt oP o F (t, 0) :=
    Filter.Eventually.and ((γ.contMDiff_toFun.continuous.continuousAt (x := t₀)).preimage_mem_nhds
      (hemb.isOpen_range.mem_nhds hx₀))
      ((continuous_id.prodMk continuous_const).continuousAt.eventually hJ)
  obtain ⟨δ₀, hδ₀, hδJ₀⟩ := Metric.eventually_nhds_iff.1 hJ'
  set δ := min δ₀ (1 / 4)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  have hδJ := fun {u : ℝ} (hu : dist u t₀ < δ) => hδJ₀ (hu.trans_le (min_le_left _ _))
  have hfar : IsClosed (γ.toFun '' Icc (t₀ + δ) (t₀ + 1 - δ)) :=
    (isCompact_Icc.image γ.contMDiff_toFun.continuous).isClosed
  have hx₀far : x₀ ∉ γ.toFun '' Icc (t₀ + δ) (t₀ + 1 - δ) := by
    rintro ⟨u, hu, hux⟩
    obtain ⟨m, hm⟩ := γ.injective_mod t₀ u hux.symm
    have h1 : (0 : ℝ) < m ∧ (m : ℝ) < 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have : (0 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    omega
  obtain ⟨ε, hε, hεc⟩ := Metric.eventually_nhds_iff.1
    (hφ.continuous.continuousAt.preimage_mem_nhds (x := (0 : E))
      (hfar.isOpen_compl.mem_nhds (by rw [hc0]; exact hx₀far)) :
        ∀ᶠ q in 𝓝 (0 : E), c q ∉ γ.toFun '' Icc (t₀ + δ) (t₀ + 1 - δ))
  let g : ContDiffBump (0 : E) := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  let h : ℝ → E → E := fun s q => q + s • g q • v
  have hh : ContDiff ℝ ∞ fun z : ℝ × E => h z.1 z.2 :=
    contDiff_snd.add (contDiff_fst.smul
      (((g.contDiff (n := (⊤ : ℕ∞))).comp contDiff_snd).smul contDiff_const))
  have hhC : ∀ s q, q ∉ Metric.closedBall (0 : E) (ε / 2) → h s q = q := fun s q hq => by
    have h0 : g q = 0 := g.zero_of_le_dist (le_of_lt (not_le.1 (show ¬dist q 0 ≤ g.rOut from hq)))
    simp [h, h0]
  have hsm : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      fun z : ℝ × M => extendById c (h z.1) z.2 :=
    contMDiff_extendById hφ hemb hbij hh (isCompact_closedBall _ _) hhC
  have hpush : ∀ t q, c q = γ t →
      mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun s => extendById c (h s) (γ t)) 0 (1 : ℝ) =
        (g q • (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c q v : E) : E) := by
    intro t q hq
    have he : (fun s => extendById c (h s) (γ t)) = c ∘ fun s : ℝ => h s q :=
      funext fun s => by rw [← hq, extendById_apply hemb.injective]; rfl
    have hd : HasFDerivAt (fun s : ℝ => h s q)
        (ContinuousLinearMap.toSpanSingleton ℝ (g q • v)) 0 := by
      simpa [h] using (((hasDerivAt_id (0 : ℝ)).smul_const (g q • v)).const_add q).hasFDerivAt
    have hc := mfderiv_comp_of_eq (x := (0 : ℝ)) (f := fun s : ℝ => h s q) (g := c) (y := q)
      ((hφ _).mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt (by simp [h])
    rw [mfderiv_eq_fderiv, hd.fderiv] at hc
    rw [he]
    refine (congrArg (fun L : ℝ →L[ℝ] E => L 1) hc).trans ?_
    show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (h 0 q)
      (ContinuousLinearMap.toSpanSingleton ℝ (g q • v) 1) = _
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    exact (congrArg (fun y => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c y (g q • v) : E))
      (show h 0 q = q by simp [h])).trans ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c q).map_smul (g q) v)
  have hpos : ∀ t q, c q = γ t → g q ≠ 0 →
      γ.IsPositiveSide o p t (g q • (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c q v : E)) := by
    intro t q hq hgq
    have hqε : dist q 0 < ε := by
      by_contra hge
      exact hgq (g.zero_of_le_dist (show ε / 2 ≤ dist q 0 by linarith))
    obtain ⟨m, hm⟩ : ∃ m : ℤ, dist (t + m) t₀ < δ := by
      refine ⟨-⌊t - t₀ + δ⌋, ?_⟩
      set u := t + ((-⌊t - t₀ + δ⌋ : ℤ) : ℝ)
      have h1 : t₀ - δ ≤ u ∧ u < t₀ + 1 - δ := by
        simp only [u, Int.cast_neg]
        constructor <;> linarith [Int.floor_le (t - t₀ + δ), Int.lt_floor_add_one (t - t₀ + δ)]
      have hu : γ u = γ t := by
        have := γ.periodic.int_mul (-⌊t - t₀ + δ⌋) t
        simpa [u] using this
      have hnot : u ∉ Icc (t₀ + δ) (t₀ + 1 - δ) := fun hu' =>
        hεc hqε ⟨u, hu', hu.trans hq.symm⟩
      have h2 : u < t₀ + δ := not_le.1 fun h' => hnot ⟨h', h1.2.le⟩
      have h3 : t₀ - δ < u := by
        refine lt_of_le_of_ne h1.1 fun h' => hεc hqε ⟨u + 1, ⟨?_, ?_⟩, ?_⟩
        · by_contra h4
          exact absurd (show (1 : ℝ) < 2 * δ by linarith) (fun h5 => by
            exact hnot ⟨by linarith, by linarith⟩)
        · linarith
        · exact (γ.periodic u).trans (hu.trans hq.symm)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hγ : γ (t + m) = γ t := by simpa using γ.periodic.int_mul m t
    obtain ⟨-, hP⟩ := hδJ hm
    have hq' : c q = γ (t + m) := hq.trans hγ.symm
    rw [PreservesOrientationAt, hFd _ q hq',
      (hFline _ ⟨q, hq'⟩).self_of_nhds] at hP
    have hP' : γ.IsPositiveSide o p t (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c q v) := by
      unfold IsPositiveSide
      have hfl : γ.frameLinear (t + m) = γ.frameLinear t := by
        funext w
        simp [frameLinear, γ.velocity_add_int]
      rw [hfl, hγ] at hP
      exact hP
    obtain ⟨φ, hφpos⟩ := hP'.exists_form
    refine (hφpos _).2 ?_
    refine lt_of_lt_of_eq ?_ (φ.map_smul (g q) _).symm
    exact mul_pos (lt_of_le_of_ne g.nonneg (Ne.symm hgq)) ((hφpos _).1 hP')
  refine ⟨⟨fun z => extendById c (h z.1) z.2, hsm, fun x => ?_, fun t => ?_⟩, ?_⟩
  · by_cases hx : x ∈ Set.range c
    · obtain ⟨q, rfl⟩ := hx
      rw [extendById_apply hemb.injective]
      simp [h]
    · exact extend_apply' _ _ _ hx
  · by_cases hx : γ t ∈ Set.range c
    · obtain ⟨q, hq⟩ := hx
      by_cases hgq : g q = 0
      · exact Or.inl ((hpush t q hq).trans (by rw [hgq]; exact zero_smul ℝ _))
      · refine Or.inr ?_
        rw [show (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun s => extendById c (h s) (γ t)) 0 (1 : ℝ) : E) = _
          from hpush t q hq]
        exact hpos t q hq hgq
    · refine Or.inl ?_
      rw [show (fun s => extendById c (h s) (γ t)) = fun _ => γ t from
        funext fun s => extend_apply' _ _ _ hx, mfderiv_const]
      rfl
  · have hev : ∀ᶠ t in 𝓝 t₀, γ t ∈ c '' Metric.ball 0 (ε / 4) :=
      (γ.contMDiff_toFun.continuous.continuousAt (x := t₀)).preimage_mem_nhds
        ((hemb.isOpenMap _ Metric.isOpen_ball).mem_nhds
          ⟨0, Metric.mem_ball_self (by linarith), hc0⟩)
    filter_upwards [hev] with t ht
    obtain ⟨q, hqb, hq⟩ := ht
    show γ.IsPositiveSide o p t
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun s => extendById c (h s) (γ t)) 0 (1 : ℝ))
    rw [show (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun s => extendById c (h s) (γ t)) 0 (1 : ℝ) : E) = _
      from hpush t q hq]
    refine hpos t q hq ?_
    rw [g.one_of_mem_closedBall (Metric.ball_subset_closedBall hqb)]
    exact one_ne_zero

variable {γ o p}

/-- The composite of a list of moves, along the curve. -/
def sweep : List (γ.SideMove o p) → ℝ × ℝ → M
  | [], z => γ z.1
  | μ :: l, z => μ.toFun (z.2, sweep l z)

omit [T2Space M] [Fact (finrank ℝ E = 2)] in
/-- A composite of moves is smooth, starts at the curve and has period one. -/
lemma sweep_props : ∀ l : List (γ.SideMove o p),
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (sweep l) ∧ (∀ t, sweep l (t, 0) = γ t) ∧
      ∀ t s, sweep l (t + 1, s) = sweep l (t, s)
  | [] => ⟨γ.contMDiff_toFun.comp contDiff_fst.contMDiff, fun _ => rfl, fun t _ => γ.periodic t⟩
  | μ :: l => by
    obtain ⟨h₁, h₂, h₃⟩ := sweep_props l
    refine ⟨μ.contMDiff.comp ((contDiff_snd.contMDiff).prodMk h₁), fun t => ?_, fun t s => ?_⟩
    · show μ.toFun (0, sweep l (t, 0)) = γ t
      rw [μ.apply_zero, h₂]
    · show μ.toFun (s, sweep l (t + 1, s)) = μ.toFun (s, sweep l (t, s))
      rw [h₃]

omit [T2Space M] [Fact (finrank ℝ E = 2)] in
/-- A composite of moves pushes the curve by the sum of their pushes. -/
lemma mfderiv_sweep : ∀ (l : List (γ.SideMove o p)) (t : ℝ),
    mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun s => sweep l (t, s)) 0 (1 : ℝ) = ((l.map (·.push t)).sum : E)
  | [], t => by
    show mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun _ => γ t) 0 (1 : ℝ) = _
    rw [mfderiv_const]
    rfl
  | μ :: l, t => by
    obtain ⟨h₁, h₂, -⟩ := sweep_props l
    have hl : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ fun s => sweep l (t, s) :=
      h₁.comp (contDiff_const.prodMk contDiff_id).contMDiff
    have hpair : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, E)) (fun s : ℝ => (s, sweep l (t, s))) 0 :=
      (contMDiff_id.prodMk hl).mdifferentiableAt (by simp)
    have hμ : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) μ.toFun (0, sweep l (t, 0)) :=
      μ.contMDiff.mdifferentiableAt (by simp)
    have hc := mfderiv_comp (0 : ℝ) hμ hpair
    have hp : mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, E)) (fun s : ℝ => (s, sweep l (t, s))) 0 =
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) id 0).prod (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun s => sweep l (t, s)) 0) :=
      mfderiv_prodMk mdifferentiableAt_id (hl.mdifferentiableAt (by simp))
    rw [hp] at hc
    refine (congrArg (fun L : ℝ →L[ℝ] E => L 1) hc).trans ?_
    refine (mfderiv_prod_eq_add_apply hμ).trans ?_
    rw [List.map_cons, List.sum_cons]
    refine congrArg₂ (fun a b : E => a + b) ?_ ?_
    · show mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun z => μ.toFun (z, sweep l (t, 0))) 0
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) id (0 : ℝ) (1 : ℝ)) = μ.push t
      rw [h₂, mfderiv_id]
      rfl
    · show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z => μ.toFun (0, z)) (sweep l (t, 0))
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun s => sweep l (t, s)) 0 (1 : ℝ)) = _
      rw [show (fun z => μ.toFun (0, z)) = id from funext μ.apply_zero, mfderiv_id]
      exact mfderiv_sweep l t

variable (γ o p)

/-- Along the whole curve some composite of moves pushes strictly to the positive side. -/
theorem exists_sweep_pos : ∃ l : List (γ.SideMove o p), ∀ t,
    γ.IsPositiveSide o p t (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun s => sweep l (t, s)) 0 (1 : ℝ)) := by
  choose μ hμ using γ.exists_sideMove o p
  have hμ' : ∀ t₀, ∃ U : Set ℝ, IsOpen U ∧ t₀ ∈ U ∧
      ∀ t ∈ U, γ.IsPositiveSide o p t ((μ t₀).push t) := fun t₀ => by
    obtain ⟨U, h₁, h₂, h₃⟩ := eventually_nhds_iff.1 (hμ t₀)
    exact ⟨U, h₂, h₃, h₁⟩
  choose U hUo hU hUpos using hμ'
  obtain ⟨S, hS⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_finite_subcover U hUo
    (fun t _ => mem_iUnion.2 ⟨t, hU t⟩)
  refine ⟨S.toList.map μ, fun t => ?_⟩
  rw [mfderiv_sweep, List.map_map]
  set u := Int.fract t
  obtain ⟨t₁, ht₁, hu⟩ : ∃ t₁ ∈ S, u ∈ U t₁ := by
    simpa using hS ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hγ : γ t = γ u := by
    have := γ.periodic.int_mul ⌊t⌋ u
    rw [mul_one, show u + ⌊t⌋ = t from Int.fract_add_floor t] at this
    exact this
  have hper : ∀ ν : γ.SideMove o p, ν.push t = ν.push u := fun ν => by
    unfold SideMove.push
    rw [hγ]
  have hside : ∀ v, γ.IsPositiveSide o p u v → γ.IsPositiveSide o p t v := fun v hv => by
    have hfl : γ.frameLinear t v = γ.frameLinear u v := by
      have ht : t = u + (⌊t⌋ : ℝ) := (Int.fract_add_floor t).symm
      rw [ht]
      simp [frameLinear, γ.velocity_add_int]
    unfold IsPositiveSide
    rw [hfl, hγ]
    exact hv
  have h₁ := hside _ (hUpos t₁ u hu)
  rw [← hper] at h₁
  obtain ⟨φ, hφ⟩ := h₁.exists_form
  rw [hφ, map_list_sum, List.map_map, Finset.sum_map_toList]
  refine Finset.sum_pos' (fun s _ => ?_) ⟨t₁, ht₁, (hφ _).1 h₁⟩
  rcases (μ s).eq_zero_or_pos t with h | h
  · show (0 : ℝ) ≤ φ ((μ s).push t)
    rw [show (μ s).push t = 0 from h, map_zero]
  · exact ((hφ _).1 h).le

/-- Every simple closed curve of an oriented surface is the core of a band which preserves
orientation, for any orientation of the plane. -/
theorem exists_band : ∃ e : ℝ × ℝ → M, IsAnnularBand 𝓘(ℝ, E) e ∧ (∀ t, e (t, 0) = γ t) ∧
    IsOrientationPreserving (ManifoldOrientation.ofVectorSpace p) o e := by
  obtain ⟨l, hl⟩ := γ.exists_sweep_pos o p
  obtain ⟨hG, hG0, hGper⟩ := sweep_props l
  set G := sweep l
  let oP := ManifoldOrientation.ofVectorSpace p
  have hpos0 : ∀ t, PreservesOrientationAt oP o G (t, 0) := fun t => by
    rw [PreservesOrientationAt, γ.differential_eq_frameLinear
      (hG.mdifferentiableAt (by simp)) (.of_forall hG0), hG0]
    exact hl t
  have hperm : ∀ t s, ∀ m : ℤ, G (t + m, s) = G (t, s) := fun t s m => by
    have hp : Periodic (fun u => G (u, s)) 1 := fun u => hGper u s
    simpa using hp.int_mul m t
  have hloc : ∀ t, ∃ W ∈ 𝓝 ((t, 0) : ℝ × ℝ), InjOn G W ∧
      ∀ z ∈ W, PreservesOrientationAt oP o G z := fun t => by
    have hev := (hpos0 t).eventually ((hG.of_le (by simp)) _)
    have hb : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) G (t, 0)) := (hpos0 t).bijective
    have hd : ∃ W ∈ 𝓝 ((t, 0) : ℝ × ℝ), InjOn G W := by
      set e' := extChartAt 𝓘(ℝ, E) (G (t, 0))
      have hh : ContDiffAt ℝ ∞ (e' ∘ G) (t, 0) :=
        contMDiffAt_iff_contDiffAt.1
          ((contMDiffAt_extChartAt (x := G (t, 0))).comp _ (hG (t, 0)))
      have hdd : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) G (t, 0) = fderiv ℝ (e' ∘ G) (t, 0) := by
        rw [(hG.mdifferentiableAt (by simp)).mfderiv]
        simp [writtenInExtChartAt, e']
        rfl
      rw [hdd] at hb
      let L : (ℝ × ℝ) ≃L[ℝ] E :=
        (LinearEquiv.ofBijective (fderiv ℝ (e' ∘ G) (t, 0)).toLinearMap hb).toContinuousLinearEquiv
      have hs : HasStrictFDerivAt (e' ∘ G) (L : ℝ × ℝ →L[ℝ] E) (t, 0) :=
        hh.hasStrictFDerivAt' (hh.differentiableAt (by simp)).hasFDerivAt (by simp)
      obtain ⟨W, hW, hinj⟩ := (hs.eventually_left_inverse).exists_mem
      exact ⟨W, hW, fun a ha b hb hab => by
        rw [← hinj a ha, ← hinj b hb, comp_apply, hab]; rfl⟩
    obtain ⟨W, hW, hinj⟩ := hd
    exact ⟨W ∩ {z | PreservesOrientationAt oP o G z}, inter_mem hW hev,
      hinj.mono inter_subset_left, fun z hz => hz.2⟩
  choose W hW hWinj hWpos using hloc
  let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {z | ¬PreservesOrientationAt oP o G z.1 ∨
    G z.1 = G z.2 ∧ ¬(z.1.2 = z.2.2 ∧ ∃ m : ℤ, z.2.1 = z.1.1 + m)}
  obtain ⟨δ, hδ, hgood⟩ : ∃ δ > (0 : ℝ), ∀ z : (ℝ × ℝ) × (ℝ × ℝ), z.1.1 ∈ Icc (0 : ℝ) 1 →
      z.2.1 ∈ Icc (0 : ℝ) 1 → |z.1.2| < δ → |z.2.2| < δ → z ∉ S := by
    by_contra hcon
    push Not at hcon
    choose z hz₁ hz₂ hzs hzs' hzS using fun n : ℕ =>
      hcon (1 / (n + 1)) (by positivity)
    obtain ⟨⟨a, b⟩, -, ψ, hψ, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
      (x := fun n => ((z n).1.1, (z n).2.1)) fun n => ⟨hz₁ n, hz₂ n⟩
    have hz0 : ∀ y : ℕ → ℝ, (∀ n : ℕ, |y n| < 1 / ((n : ℝ) + 1)) →
        Tendsto (y ∘ ψ) atTop (𝓝 0) := fun y hy =>
      squeeze_zero_norm (fun n => (hy (ψ n)).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)
    have h1 : Tendsto (fun n => (z (ψ n)).1) atTop (𝓝 (a, 0)) :=
      ((continuous_fst.tendsto _).comp hlim).prodMk_nhds (hz0 _ hzs)
    have h2 : Tendsto (fun n => (z (ψ n)).2) atTop (𝓝 (b, 0)) :=
      ((continuous_snd.tendsto _).comp hlim).prodMk_nhds (hz0 _ hzs')
    have hgood : ∀ᶠ n in atTop, G (z (ψ n)).1 = G (z (ψ n)).2 :=
      (h1.eventually (hW a)).mono fun n hn =>
        ((hzS (ψ n)).resolve_left fun h => h (hWpos a _ hn)).1
    have hab : γ a = γ b := by
      rw [← hG0, ← hG0]
      refine tendsto_nhds_unique_of_eventuallyEq ((hG.continuous.tendsto _).comp h1)
        ((hG.continuous.tendsto _).comp h2) ?_
      exact hgood
    obtain ⟨m, hm⟩ := γ.injective_mod a b hab
    have h2' : Tendsto (fun n => ((z (ψ n)).2.1 - m, (z (ψ n)).2.2)) atTop (𝓝 (a, 0)) := by
      have := ((continuous_fst.sub continuous_const).prodMk continuous_snd).tendsto
        ((b, (0 : ℝ))) |>.comp h2 (g := fun w : ℝ × ℝ => (w.1 - (m : ℝ), w.2))
      simp only [hm, Pi.sub_apply, add_sub_cancel_right] at this
      exact this
    obtain ⟨n, hn1, hn2, hn3⟩ :=
      ((h1.eventually (hW a)).and ((h2'.eventually (hW a)).and hgood)).exists
    have hG2 : G ((z (ψ n)).2.1 - m, (z (ψ n)).2.2) = G (z (ψ n)).1 := by
      rw [hn3, ← hperm _ _ m, sub_add_cancel]
    have heq := hWinj a hn1 hn2 hG2.symm
    refine ((hzS (ψ n)).resolve_left fun h => h (hWpos a _ hn1)).2
      ⟨show (z (ψ n)).1.2 = (z (ψ n)).2.2 by rw [heq], m, ?_⟩
    show (z (ψ n)).2.1 = (z (ψ n)).1.1 + m
    rw [heq, sub_add_cancel]
  let σ : ℝ → ℝ := fun s => δ / 2 * Real.arctan s
  have hσ : ∀ s, |σ s| < δ := fun s => by
    simp only [σ, abs_mul, abs_of_pos (show 0 < δ / 2 by linarith)]
    have : |Real.arctan s| < 2 := by
      rw [abs_lt]
      constructor <;>
        linarith [Real.neg_pi_div_two_lt_arctan s, Real.arctan_lt_pi_div_two s, Real.pi_le_four]
    nlinarith
  have hσinj : Injective σ := fun s s' h => Real.arctan_injective
    (mul_left_cancel₀ (show δ / 2 ≠ 0 by linarith) h)
  let h : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, σ q.2)
  have hh : ContDiff ℝ ∞ h :=
    contDiff_fst.prodMk ((contDiff_const.mul Real.contDiff_arctan).comp contDiff_snd)
  have hred : ∀ q : ℝ × ℝ, ∃ m : ℤ, q.1 + m ∈ Icc (0 : ℝ) 1 := fun q =>
    ⟨-⌊q.1⌋, by push_cast; constructor <;> linarith [Int.floor_le q.1, Int.lt_floor_add_one q.1]⟩
  have hzero : ((0 : ℝ), (0 : ℝ)).1 ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hstrip : ∀ q : ℝ × ℝ, PreservesOrientationAt oP o G (h q) := fun q => by
    obtain ⟨m, hm⟩ := hred q
    have h0 : |((0 : ℝ), (0 : ℝ)).2| < δ := by simpa using hδ
    have h1 : PreservesOrientationAt oP o G (q.1 + m, σ q.2) := not_not.1 fun hn =>
      hgood ((q.1 + m, σ q.2), (0, 0)) hm hzero (hσ _) h0 (Or.inl hn)
    have hT : ∀ w : ℝ × ℝ, G (w + ((m : ℝ), 0)) = G w := fun w => by
      simpa [Prod.add_def] using hperm w.1 w.2 m
    have hd : differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) G (q.1 + m, σ q.2) =
        differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) G (q.1, σ q.2) := by
      have hd' : HasFDerivAt (fun w : ℝ × ℝ => w + ((m : ℝ), 0))
          (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (q.1, σ q.2) := (hasFDerivAt_id _).add_const _
      have hc := mfderiv_comp (q.1, σ q.2)
        (hG.mdifferentiableAt (by simp) (x := (q.1, σ q.2) + ((m : ℝ), 0)))
        hd'.differentiableAt.mdifferentiableAt
      rw [mfderiv_eq_fderiv, hd'.fderiv,
        show (G ∘ fun w : ℝ × ℝ => w + ((m : ℝ), 0)) = G from funext hT] at hc
      rw [show (q.1 + m, σ q.2) = (q.1, σ q.2) + ((m : ℝ), (0 : ℝ)) by simp]
      exact ContinuousLinearMap.ext fun w => (congrArg (fun L : ℝ × ℝ →L[ℝ] E => L w) hc).symm
    unfold PreservesOrientationAt at h1 ⊢
    rwa [hd, hperm] at h1
  have hhd : ∀ q : ℝ × ℝ, PreservesOrientation
      (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) h q).toLinearMap p p := fun q => by
    have hd : HasFDerivAt h ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((δ / 2 * (1 / (1 + q.2 ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      (hasFDerivAt_fst (p := q)).prodMk
        (((Real.hasDerivAt_arctan q.2).const_mul (δ / 2)).comp_hasFDerivAt q hasFDerivAt_snd)
    rw [preservesOrientation_self_iff_det_pos]
    unfold differential
    rw [mfderiv_eq_fderiv, hd.fderiv, ← LinearMap.det_toMatrix (Basis.finTwoProd ℝ),
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
    positivity
  have hed : ∀ q, differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (G ∘ h) q =
      (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) G (h q)).comp
        (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) h q) := fun q =>
    mfderiv_comp q (hG.mdifferentiableAt (by simp)) (hh.contMDiff.mdifferentiableAt (by simp))
  have hop : IsOrientationPreserving oP o (G ∘ h) := fun q => by
    rw [hed]
    exact (hhd q).comp (hstrip q)
  refine ⟨G ∘ h, ⟨hG.comp hh.contMDiff, fun x s => hGper x _, fun q q' he => ?_,
    fun q => (hop q).bijective⟩, fun t => ?_, hop⟩
  · obtain ⟨m, hm⟩ := hred q
    obtain ⟨m', hm'⟩ := hred q'
    by_contra hn
    refine hgood ((q.1 + m, σ q.2), (q'.1 + m', σ q'.2)) hm hm' (hσ _) (hσ _)
      (Or.inr ⟨?_, fun ⟨h₂, k, hk⟩ => hn ⟨hσinj h₂, k + m - m', ?_⟩⟩)
    · simpa [hperm] using he
    · push_cast
      simp only at hk
      linarith
  · simp [h, σ, hG0]

end SimpleClosedCurve

end Canon
