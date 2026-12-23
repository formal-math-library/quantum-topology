/-
Retractions onto the zeros of a section that are static in a part of the three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveEquation
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldCommutator
import Canon.Lemmas.SeibergWitten.VortexSurface.Foot
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalMap
import Canon.Lemmas.SeibergWitten.VortexSurface.Steady

/-!
# Joined retractions

Let `foot` be a retraction onto the zeros of the section `σ` on `ℝ × Y`. Where `σ` does not depend
on the time, there may be another one, `(t, y) ↦ (t, f y)`. We move each point `y` towards `f y` by
a cut-off function, and then apply `foot`. At the zeros both retractions have the same differential,
and so this is a retraction again, which is the second one near a given closed set.

## Main results

* `SeibergWitten.VortexSurface.HasBoundedDerivs.tubeCutoff_smul`: functions on a tube are cut off.
* `SeibergWitten.VortexSurface.IsRetraction.exists_eq_static`: the joined retraction.
-/

open Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

private theorem tubeCutoff_smul_eq {Y F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {σ : ℝ → Y → ℍ[ℝ]} {d : ℝ} (hd : 0 < d) {f : F} {t : ℝ} {y : Y} (hy : ‖σ t y‖ ≤ d / 9) :
    tubeCutoff σ (d / 3) t y • f = f := by
  rw [tubeCutoff_eq_one (by positivity) (by linarith), one_smul]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The derivative in the time and the derivatives of a map into the ambient space. -/
private def graphDeriv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (g : Y → V) (t : ℝ) (y : Y) : ℍ[ℝ] →L[ℝ] ℝ × V :=
  ∑ k, (innerSL ℝ (unit k)).smulRight ((unit k).re, pathDeriv e (fun _ => g) t y (unit k))

private theorem graphDeriv_apply {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Y → V}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g) (t : ℝ) (y : Y) (h : ℍ[ℝ]) :
    graphDeriv e g t y h = pathDeriv e (fun t y => (t, g y)) t y h := by
  have h1 := (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) (n := ∞) (M := ℝ) (N := Y)).mdifferentiableAt
    (by simp) (x := (t, y))
  have h2 := (hg.comp (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) (M := ℝ) (N := Y))).mdifferentiableAt
    (by simp) (x := (t, y))
  have h3 (h : ℍ[ℝ]) := pathDeriv_prodMk (e := e) (f := fun t _ => t) (g := fun _ => g) h1 h2 h
  have h4 (h : ℍ[ℝ]) : pathDeriv e (fun (t : ℝ) (_ : Y) => t) t y h = h.re := by
    simp [pathDeriv, frameDeriv_fun_const]
  rw [pathDeriv_eq_sum, graphDeriv, sum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [h3, h4]; rfl

/-- The differential of a map of the three-manifold that is given in the ambient space. -/
private theorem hasMFDerivAt_retract {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : Ambient e V) {g : Y → V} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g) (t : ℝ) {y : Y}
    (hgA : g y ∈ A.dom) (h : ℍ[ℝ]) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p : ℝ × Y => (p.1, A.retract (g p.2)))
      (t, y) (tangentVector e (t, y) h) =
        tangentVector e (t, A.retract (g y)) (A.coframe (g y) (graphDeriv e g t y h)) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × V) ∞ fun p : ℝ × Y => (p.1, g p.2) :=
    contMDiff_fst.prodMk_space (hg.comp contMDiff_snd)
  have h2 := (h1.mdifferentiableAt (by simp) (x := (t, y))).hasMFDerivAt
  have h3 := ((A.hasMFDerivAt_prod t hgA).comp (t, y) h2).mfderiv
  have h4 := pathDeriv_eq_mfderiv (e := e) (f := fun t y => (t, g y)) h2 h
  rw [graphDeriv_apply hg, h4]
  exact (congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) =>
    L (tangentVector e (t, y) h)) h3).trans (A.mfderiv_retract t hgA _)

variable [IsManifold (𝓡 3) ∞ Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {σ : ℝ → Y → ℍ[ℝ]} {d : ℝ}

include he

/-- Functions with bounded derivatives on a tube are cut off. -/
theorem HasBoundedDerivs.tubeCutoff_smul [CompactSpace Y] [T2Space Y] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hσ : HasBoundedDerivs e σ) (hd : 0 < d)
    {f : ℝ → Y → F}
    (hf : ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d →
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞ (fun p : ℝ × Y => f p.1 p.2) p)
    (hfb : ∀ l, ∃ C, ∀ t y, ‖σ t y‖ < d → ‖pathDerivs e f l t y‖ ≤ C) :
    HasBoundedDerivs e fun t y => tubeCutoff σ (d / 3) t y • f t y := by
  have hc := hσ.contMDiff.continuous.norm
  have hopen (a : ℝ) (p : ℝ × Y) (hp : a < ‖σ p.1 p.2‖) : ∀ᶠ q : ℝ × Y in 𝓝 p, a < ‖σ q.1 q.2‖ :=
    hc.continuousAt.eventually_const_lt hp
  have hτ {a : ℝ} (ha : 0 < a) : HasBoundedDerivs e (tubeCutoff σ a) :=
    hσ.comp he (contDiff_smoothTransition_norm ha)
  set g : ℝ → Y → F := fun t y => tubeCutoff σ d t y • f t y
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞ fun p : ℝ × Y => g p.1 p.2 := fun p => by
    rcases lt_or_ge ‖σ p.1 p.2‖ d with hp | hp
    · exact ((hτ hd).contMDiff p).smul (hf p hp)
    · refine (contMDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [hopen (2 * d / 3) p (by linarith)] with q hq
      exact (congrArg (· • f q.1 q.2) (tubeCutoff_eq_zero hd hq.le)).trans (zero_smul _ _)
  have hgb : HasPathBound e (fun _ => 1) g {p | ‖σ p.1 p.2‖ < d / 3} := fun l => by
    obtain ⟨C, hC⟩ := hfb l
    refine ⟨C, fun p hp => ?_⟩
    have hp' : ‖σ p.1 p.2‖ < d / 3 := hp
    have h1 := (pathDerivs_congr (e := e) (f := g) (g := f) (p := p) ?_ l).self_of_nhds
    · rw [h1, mul_one]
      exact hC p.1 p.2 (by linarith)
    · filter_upwards [hc.continuousAt.eventually_lt_const hp'] with q hq
      exact (congrArg (· • f q.1 q.2) (tubeCutoff_eq_one hd hq.le)).trans (one_smul _ _)
  have hd3 : 0 < d / 3 := by positivity
  have h1 := HasPathBound.bilin he (hτ hd3).contMDiff hg (.lsmul ℝ ℝ) (fun _ => zero_le_one)
    (fun _ => zero_le_one) ((hτ hd3).hasPathBound _) hgb
  have h2 : (fun t y => tubeCutoff σ (d / 3) t y • f t y) =
      fun t y => ContinuousLinearMap.lsmul ℝ ℝ (tubeCutoff σ (d / 3) t y) (g t y) := by
    funext t y
    rcases lt_or_ge ‖σ t y‖ (d / 3) with hp | hp
    · exact congrArg (tubeCutoff σ (d / 3) t y • ·)
        ((congrArg (· • f t y) (tubeCutoff_eq_one hd hp.le)).trans (one_smul _ _)).symm
    · simp [tubeCutoff_eq_zero hd3 (by linarith : 2 * (d / 3) / 3 ≤ ‖σ t y‖)]
  rw [h2]
  refine ⟨(hτ hd3).contMDiff.smul hg, fun l => ?_⟩
  obtain ⟨C, hC⟩ := h1 l
  refine ⟨|C|, fun t y => ?_⟩
  rcases lt_or_ge ‖σ t y‖ (d / 3) with hp | hp
  · simpa using (hC (t, y) hp).trans (by simpa using le_abs_self C)
  · have h3 := (pathDerivs_congr (e := e) (f := fun t y =>
      ContinuousLinearMap.lsmul ℝ ℝ (tubeCutoff σ (d / 3) t y) (g t y)) (g := fun _ _ => (0 : F))
      (p := (t, y)) ?_ l).self_of_nhds
    · rw [h3, pathDerivs_zero, norm_zero]
      exact abs_nonneg C
    · filter_upwards [hopen (2 * (d / 3) / 3) (t, y) (by simp only; linarith)] with q hq
      simp [tubeCutoff_eq_zero hd3 hq.le]

/-- Functions with bounded derivatives and smooth maps of the three-manifold. -/
theorem HasBoundedDerivs.comp_retract [CompactSpace Y] {V F : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : Ambient e V) {f : ℝ → Y → F}
    (hf : HasBoundedDerivs e f) {g : Y → V} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g)
    (hgA : ∀ y, g y ∈ A.dom) : HasBoundedDerivs e fun t y => f t (A.retract (g y)) := by
  have h0 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × Y => (p.1, A.retract (g p.2)) :=
    contMDiff_fst.prodMk ((A.contMDiffOn_retract.comp_contMDiff hg hgA).comp contMDiff_snd)
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞
      fun p : ℝ × Y => f p.1 (A.retract (g p.2)) := hf.contMDiff.comp h0
  have hO : IsOpen (univ ×ˢ A.dom : Set (ℝ × V)) := isOpen_univ.prod A.isOpen_dom
  have hgr : ContDiffOn ℝ ∞ (fun x => g (A.retract x)) A.dom :=
    contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn A.contMDiffOn_retract)
  have hg2 : ContDiffOn ℝ ∞ (fun q : ℝ × V => g (A.retract q.2)) (univ ×ˢ A.dom) :=
    hgr.comp contDiffOn_snd fun q hq => hq.2
  have hT : IsCompact (range g) := isCompact_range hg.continuous
  refine HasPathBound.hasBoundedDerivs h1 ((A.hasPathBound_iff he h1 fun _ => zero_le_one).2
    fun N => ?_)
  refine DerivBoundOn.comp_of_lt (f := fun q : ℝ × V => (q.1, g (A.retract q.2)))
    (Φ := fun q : ℝ × V => f q.1 (A.retract q.2)) (T := {q : ℝ × V | q.2 ∈ range g ∧ True}) hO
    A.over_subset hO ?_ (A.contDiffOn_comp hf.contMDiff)
    (contDiffOn_fst.prodMk hg2) (fun q _ => ⟨trivial, hgA _⟩) (fun q _ => ⟨⟨_, rfl⟩, trivial⟩)
    (A.derivBoundOn_comp he hf.contMDiff (hf.hasPathBound univ) (fun _ => zero_le_one) hT
      (range_subset_iff.2 hgA) N) fun M _ => ?_
  · rintro q ⟨⟨y, hy⟩, -⟩
    exact ⟨trivial, hy ▸ hgA y⟩
  · have h2 : DerivBoundOn (M + 1) (fun _ => 1) (fun q : ℝ × V => g (A.retract q.2))
        (A.over univ) := (DerivBoundOn.comp_snd A.isOpen_dom hgr
      (isCompact_range A.contMDiff_emb.continuous) (range_subset_iff.2 A.emb_mem)).mono_set
        fun q hq => ⟨trivial, hq.1⟩
    set J := ContinuousLinearMap.compL ℝ (ℝ × V) V (ℝ × V) (.inr ℝ ℝ V)
    have h3 := hg2.fderiv_of_isOpen hO (m := ∞) (by simp)
    refine (DerivBoundOn.add hO A.over_subset contDiffOn_const (J.contDiff.comp_contDiffOn h3)
      (.const (.inl ℝ ℝ V ∘L .fst ℝ ℝ V) _)
        (.clm hO A.over_subset J h3 h2.fderiv)).congr_eventuallyEq fun x hx => ?_
    filter_upwards [hO.mem_nhds (A.over_subset hx)] with y hy
    refine (hasFDerivAt_fst.prodMk ((hg2.contDiffAt (hO.mem_nhds hy)).differentiableAt
      (by simp)).hasFDerivAt).fderiv.trans ?_
    ext <;> simp [J]

private theorem hasBoundedDerivs_graphDeriv [CompactSpace Y] {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {g : Y → V} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g) :
    HasBoundedDerivs e (graphDeriv e g) := by
  refine .sum he fun k => ?_
  exact (((hasBoundedDerivs_const he contMDiff_const).prodMk he
    ((hasBoundedDerivs_const he hg).pathDeriv he k))).comp he
      (Φ := fun a : ℝ × V => (innerSL ℝ (unit k)).smulRight a)
      (ContinuousLinearMap.smulRightL ℝ ℍ[ℝ] (ℝ × V) (innerSL ℝ (unit k))).contDiff

variable {foot J : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {S : ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {t : ℝ}
  {y : Y}

/-- A map that fixes the zeros has the differential one along them. -/
private theorem IsRetraction.apply_apply_eq (hσ : Continuous fun p : ℝ × Y => σ p.1 p.2)
    (h : IsRetraction e σ d foot R) (h0 : σ t y = 0)
    (hJ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) J (t, y))
    (hJ0 : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), σ p.1 p.2 = 0 → J p = p)
    (hS : ∀ x, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) J (t, y)
      (tangentVector e (t, y) x) = tangentVector e (J (t, y)) (S x)) (x : ℍ[ℝ]) :
    S (R t y x) = R t y x := by
  have hU : IsOpen {p : ℝ × Y | ‖σ p.1 p.2‖ < d} := isOpen_lt hσ.norm continuous_const
  have hp : ‖σ (t, y).1 (t, y).2‖ < d := by simpa [h0] using h.pos
  have h1 := h.contMDiffOn.contMDiffAt (hU.mem_nhds hp)
  have h2 : foot (t, y) = (t, y) := h.eq_self _ h0
  have h3 : J ∘ foot =ᶠ[𝓝 (t, y)] foot := by
    have h4 := h1.continuousAt
    rw [ContinuousAt, h2] at h4
    filter_upwards [h4.eventually hJ0, hU.mem_nhds hp] with p hp hp'
    exact hp (h.eq_zero p hp')
  have h4 := mfderiv_comp (t, y) (h2.symm ▸ hJ) (h1.mdifferentiableAt (by simp))
  rw [h3.mfderiv_eq] at h4
  have h5 := congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) =>
    L (tangentVector e (t, y) x)) h4
  have h6 := h.mfderiv_apply (t, y) hp x
  have h7 (q : ℝ × Y) (hq : q = (t, y)) (x : ℍ[ℝ]) :
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) J q (tangentVector e q x) :
        ℝ × EuclideanSpace ℝ (Fin 3)) = tangentVector e (t, y) (S x) := by
    subst hq
    refine (hS x).trans (congrArg (fun q => (tangentVector e q (S x) :
      ℝ × EuclideanSpace ℝ (Fin 3))) (hJ0.self_of_nhds h0))
  have h8 := congrArg (fun q => (tangentVector e q (R t y x) : ℝ × EuclideanSpace ℝ (Fin 3))) h2
  refine injective_tangentVector he (p := (t, y)) ?_
  refine ((h7 _ h2 (R t y x)).symm.trans ?_).trans h8
  refine Eq.trans ?_ (h5.symm.trans h6)
  exact congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) J (foot (t, y))) h6.symm

/-- The differential of a retraction at the zeros is a projection. -/
private theorem IsRetraction.apply_apply (hσ : Continuous fun p : ℝ × Y => σ p.1 p.2)
    (h : IsRetraction e σ d foot R) (h0 : σ t y = 0) (x : ℍ[ℝ]) : R t y (R t y x) = R t y x := by
  have hp : ‖σ (t, y).1 (t, y).2‖ < d := by simpa [h0] using h.pos
  have hU : IsOpen {p : ℝ × Y | ‖σ p.1 p.2‖ < d} := isOpen_lt hσ.norm continuous_const
  exact h.apply_apply_eq he hσ h0
    ((h.contMDiffOn.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
    (.of_forall fun p hp => h.eq_self p hp) (S := R t y) (fun x => h.mfderiv_apply (t, y) hp x) x

/-- The differential of a retraction at the zeros is determined by its fixed points and the normal
vectors. -/
private theorem IsRetraction.eq_of_eq_self
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (h : IsRetraction e σ d foot R) (h0 : σ t y = 0)
    (hJ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) J (t, y))
    (hJ0 : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), σ p.1 p.2 = 0 → J p = p)
    (hS : ∀ x, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) J (t, y)
      (tangentVector e (t, y) x) = tangentVector e (J (t, y)) (S x))
    (hSn : ∀ w, S (normalVector e σ t y w) = 0) (x : ℍ[ℝ]) : S x = R t y x := by
  have hp : ‖σ (t, y).1 (t, y).2‖ < d := by simpa [h0] using h.pos
  have h1 := h.apply_apply_eq he hσ.continuous h0 hJ hJ0 hS
  have h2 := h.apply_apply he hσ.continuous h0
  have h3 (x : ℍ[ℝ]) : pathDeriv e σ t y (R t y x) = 0 := by
    have h4 := derivMap_foot_apply hσ h hp x
    rw [h.eq_self (t, y) h0, derivMap_apply] at h4
    exact h4
  obtain ⟨n, ⟨w, hw⟩, k, hk, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal
    (K := LinearMap.range (normalCLM e σ t y).toLinearMap) x
  have hn : normalVector e σ t y w = n := (normalCLM_apply t y w).symm.trans hw
  have hk0 : pathDeriv e σ t y k = 0 := by
    refine ext_inner_right ℝ fun w => ?_
    rw [inner_pathDeriv, inner_zero_left, real_inner_comm, ← normalCLM_apply]
    exact hk _ ⟨w, rfl⟩
  have hRk : R t y k = k := by
    obtain ⟨C, hC⟩ := h.exists_norm_le
    have h4 := hC t y hp (k - R t y k)
    have h5 : pathDeriv e σ t y (k - R t y k) = 0 := by
      rw [← derivMap_apply (e := e) (σ := σ) (t, y), map_sub, derivMap_apply, derivMap_apply]
      simp only [hk0, h3, sub_zero]
    rw [map_sub, h2, sub_self, h5, norm_zero, add_zero, mul_zero, norm_le_zero_iff] at h4
    exact (sub_eq_zero.1 h4).symm
  rw [map_add, map_add, ← hn, hSn, h.apply_normalVector t y w h0, zero_add, zero_add, ← hRk, h1, h2]

/-- **Retractions are joined to a static one.** Over the open set `O` the section `σ` does not
depend on the time, and the map `f` goes to its zeros and is the identity there, with the
differential `R₁` that vanishes on normal vectors. Then there is a retraction to the zeros of `σ`
which is `f` near the closed subset `K` of `O`. -/
theorem IsRetraction.exists_eq_static [CompactSpace Y] [T2Space Y] (hσ : HasBoundedDerivs e σ)
    (h : IsRetraction e σ d foot R)
    {K O : Set Y} (hK : IsClosed K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hσO : ∀ t, ∀ y ∈ O, σ t y = σ 0 y) {f : Y → Y} (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f O)
    (h0 : ∀ t, ∀ y ∈ O, σ t (f y) = 0) (h1 : ∀ y ∈ O, σ 0 y = 0 → f y = y)
    {R₁ : Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hR₁ : ∀ t, ∀ y ∈ O, ∀ x : ℍ[ℝ],
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p : ℝ × Y => (p.1, f p.2)) (t, y)
        (tangentVector e (t, y) x) = tangentVector e (t, f y) (R₁ y x))
    (hR₁n : ∀ y ∈ O, σ 0 y = 0 → ∀ w, R₁ y (normalVector e σ 0 y w) = 0) :
    ∃ (d' : ℝ) (foot' : ℝ × Y → ℝ × Y) (R' : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]),
      IsRetraction e σ d' foot' R' ∧ ∀ᶠ y in 𝓝ˢ K, ∀ t, ‖σ t y‖ < d' →
        foot' (t, y) = (t, f y) ∧ R' t y = R₁ y := by
  cases isEmpty_or_nonempty Y with
  | inl hY => exact ⟨d, foot, R, h, .of_forall fun y => hY.elim y⟩
  | inr hY =>
  obtain ⟨m, ⟨A⟩⟩ := exists_ambient he
  obtain ⟨δ, hδ, hδA⟩ := (isCompact_range A.contMDiff_emb.continuous).exists_cthickening_subset_open
    A.isOpen_dom (range_subset_iff.2 A.emb_mem)
  have hd := h.pos
  have hσc : Continuous fun y => σ 0 y :=
    hσ.contMDiff.continuous.comp (by fun_prop : Continuous fun y : Y => ((0 : ℝ), y))
  obtain ⟨C₁, hC₁, hL₁⟩ := A.exists_norm_comp_sub_le he hσ.contMDiff (hσ.hasPathBound univ) hδA
  -- the points that `f` moves by less than `η`
  obtain ⟨η, hη, hηδ, hηd⟩ : ∃ η > 0, η ≤ δ ∧ C₁ * η ≤ d / 18 :=
    ⟨min δ (d / (18 * (C₁ + 1))), by positivity, min_le_left _ _, by
      have h2 := mul_le_mul_of_nonneg_left (min_le_right δ (d / (18 * (C₁ + 1)))) hC₁
      refine h2.trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith⟩
  set b : Y → EuclideanSpace ℝ (Fin m) := fun y => A.emb (f y) - A.emb y
  have hfO {y : Y} (hy : y ∈ O) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f y := hf.contMDiffAt (hO.mem_nhds hy)
  have hb {y : Y} (hy : y ∈ O) : ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ b y :=
    ((A.contMDiff_emb (f y)).comp y (hfO hy)).sub (A.contMDiff_emb y)
  have hbc : ContinuousOn b O := fun y hy => (hb hy).continuousAt.continuousWithinAt
  set U : Set Y := O ∩ b ⁻¹' ball 0 η
  have hU : IsOpen U := hbc.isOpen_inter_preimage hO isOpen_ball
  have hbU {y : Y} (hy : y ∈ U) : ‖b y‖ < η := mem_ball_zero_iff.1 hy.2
  have hZ : IsClosed (K ∩ {y | σ 0 y = 0}) := hK.inter (isClosed_eq hσc continuous_const)
  obtain ⟨a, ha0, ha1, ha⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    hU.isClosed_compl hZ (disjoint_left.2 fun y hy hy' => hy
      ⟨hKO hy'.1, by simp [b, h1 y (hKO hy'.1) hy'.2, hη]⟩)
  replace ha0 {y : Y} (hy : y ∉ U) : ∀ᶠ z in 𝓝 y, a z = 0 :=
    eventually_nhdsSet_iff_forall.1 ha0 y hy
  -- the map `ψ` between the identity and `f`
  set g : Y → EuclideanSpace ℝ (Fin m) := fun y => A.emb y + a y • b y
  have hg0 {y : Y} (hy : y ∉ U) : ∀ᶠ z in 𝓝 y, g z = A.emb z :=
    (ha0 hy).mono fun z hz => by simp [g, hz]
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ g := fun y => by
    by_cases hy : y ∈ U
    · exact (A.contMDiff_emb y).add ((a.contMDiff y).smul (hb hy.1))
    · exact (A.contMDiff_emb y).congr_of_eventuallyEq (hg0 hy)
  have hgb (y : Y) : ‖g y - A.emb y‖ < η := by
    by_cases hy : y ∈ U
    · rw [show g y - A.emb y = a y • b y from add_sub_cancel_left _ _, norm_smul,
        Real.norm_of_nonneg (ha y).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha y).2).trans_lt (hbU hy)
    · rw [(hg0 hy).self_of_nhds, sub_self, norm_zero]
      exact hη
  have hgA (y : Y) : g y ∈ A.dom := hδA (thickening_subset_cthickening _ _ (mem_thickening_iff.2
    ⟨_, mem_range_self y, by rw [dist_eq_norm]; exact (hgb y).trans_le hηδ⟩))
  set ψ : Y → Y := fun y => A.retract (g y)
  have hψσ {t : ℝ} {y : Y} (hy : ‖σ t y‖ ≤ d / 18) : ‖σ t (ψ y)‖ ≤ d / 9 := by
    have h2 : ‖((t, g y) : ℝ × EuclideanSpace ℝ (Fin m)) - (t, A.emb y)‖ = ‖g y - A.emb y‖ := by
      simp [Prod.norm_def]
    have h3 := hL₁ (t, y) (t, g y) (by rw [h2]; exact (hgb y).trans_le hηδ)
    rw [h2] at h3
    have h4 := h3.trans ((mul_le_mul_of_nonneg_left (hgb y).le hC₁).trans hηd)
    have h5 := norm_le_norm_add_norm_sub' (σ t (ψ y)) (σ t y)
    linarith
  have hψ0 {t : ℝ} {y : Y} (hy : σ t y = 0) : g y = A.emb y := by
    by_cases hyU : y ∈ U
    · simp [g, b, h1 y hyU.1 ((hσO t y hyU.1).symm.trans hy)]
    · exact (hg0 hyU).self_of_nhds
  -- the differential of the new retraction
  set F : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun t y => tubeCutoff σ (d / 3) t y • R t y
  have hF : HasBoundedDerivs e F := hσ.tubeCutoff_smul he hd
    (fun p hp => h.contMDiffAt he hσ.contMDiff.continuous hp) h.exists_le
  have hFR {t : ℝ} {y : Y} (hy : ‖σ t y‖ ≤ d / 9) : F t y = R t y := by
    exact tubeCutoff_smul_eq (F := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) hd hy
  set D : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun t y => A.coframe (g y) ∘L graphDeriv e g t y
  have hD : HasBoundedDerivs e D := (hasBoundedDerivs_const he
    ((contMDiffOn_iff_contDiffOn.2 A.contDiffOn_coframe).comp_contMDiff hg hgA)).bilin he
      (hasBoundedDerivs_graphDeriv he hg) (.compL ℝ ℍ[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) ℍ[ℝ])
  obtain ⟨R', hR'⟩ : ∃ R' : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ], R' = fun t y => F t (ψ y) ∘L D t y := ⟨_, rfl⟩
  have hRb : HasBoundedDerivs e R' := hR' ▸ (hF.comp_retract he A hg hgA).bilin he hD
    (.compL ℝ ℍ[ℝ] ℍ[ℝ] ℍ[ℝ])
  have hRD {t : ℝ} {y : Y} (hy : ‖σ t y‖ ≤ d / 18) (x : ℍ[ℝ]) :
      R' t y x = R t (ψ y) (D t y x) := by
    rw [hR', ← hFR (hψσ hy)]
    rfl
  have hRa {t : ℝ} {y : Y} (hy : g y = A.emb y) (hσ : ‖σ t y‖ ≤ d / 18) (x : ℍ[ℝ]) :
      R' t y x = R t y (A.coframe (A.emb y) (pathDeriv e (fun t y => (t, g y)) t y x)) := by
    rw [hRD hσ]
    simp only [ψ, D, ContinuousLinearMap.comp_apply, hy, A.retract_emb, graphDeriv_apply hg]
  have hRn {t : ℝ} {y : Y} (hy : ‖σ t y‖ ≤ d / 18) (hya : ∀ᶠ z in 𝓝 y, a z = 0) (x : ℍ[ℝ]) :
      R' t y x = R t y x := by
    have h2 : ∀ᶠ z in 𝓝 y, g z = A.emb z := hya.mono fun z hz => by simp [g, hz]
    rw [hRa h2.self_of_nhds hy, congrFun (pathDeriv_congr (e := e) (f := fun t y => (t, g y))
      (g := fun t y => (t, A.emb y)) (t := t) (y := y) ?_) x, A.pathDeriv_emb, A.coframe_frame he]
    filter_upwards [continuousAt_snd.eventually h2] with p hp
    rw [hp]
  have hR0 {t : ℝ} {y : Y} (hy : σ t y = 0) (x : ℍ[ℝ]) : R' t y x = R t y x := by
    have hyd : ‖σ t y‖ ≤ d / 18 := by
      rw [hy, norm_zero]
      positivity
    by_cases hyU : y ∈ U
    · have hyO := hO.mem_nhds hyU.1
      have h4 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
          (fun p : ℝ × Y => (p.1, f p.2)) (t, y) :=
        contMDiffAt_fst.prodMk ((hfO hyU.1).comp (t, y) contMDiffAt_snd)
      have h5 := h.eq_of_eq_self he hσ.contMDiff hy (h4.mdifferentiableAt (by simp)) ?_
        (hR₁ t y hyU.1) fun w => ?_
      · have h6 := A.contMDiff_prod_emb
        have h7 : f y = y := h1 y hyU.1 ((hσO t y hyU.1).symm.trans hy)
        have h8 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞
            (fun p : ℝ × Y => (p.1, A.emb (f p.2))) (t, y) := (h6 (t, f y)).comp (t, y) h4
        have h9 : pathDeriv e (fun t y => (t, A.emb (f y))) t y x = A.frame y (R t y x) := by
          have h10 := mfderiv_comp (t, y) (h6.mdifferentiableAt (by simp) (x := (t, f y)))
            (h4.mdifferentiableAt (by simp))
          rw [pathDeriv_eq_mfderiv_apply (f := fun t y => (t, A.emb (f y)))
            (h8.mdifferentiableAt (by simp)), ← h5, ← A.pathDeriv_emb t y,
            pathDeriv_eq_mfderiv_apply (h6.mdifferentiableAt (by simp))]
          refine (congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ]
            ℝ × EuclideanSpace ℝ (Fin m) => L (tangentVector e (t, y) x)) h10).trans ?_
          refine (congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m))
            (fun p : ℝ × Y => (p.1, A.emb p.2)) (t, f y)) (hR₁ t y hyU.1 x)).trans ?_
          exact congrArg (fun z => (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3))
            𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) (fun p : ℝ × Y => (p.1, A.emb p.2)) (t, z)
              (tangentVector e (t, z) (R₁ y x)) : ℝ × EuclideanSpace ℝ (Fin m))) h7
        have h10 : pathDeriv e (fun t y => (t, g y)) t y x =
            A.frame y x + a y • (A.frame y (R t y x) - A.frame y x) := by
          have h10 := h6.mdifferentiableAt (by simp) (x := (t, y))
          have h11 := h8.mdifferentiableAt (by simp)
          have h12 := ((a.contMDiff.comp contMDiff_snd : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
            fun p : ℝ × Y => a p.2).mdifferentiableAt (by simp) (x := (t, y)))
          have h13 := pathDeriv_add (e := e) (f := fun t y => (t, A.emb (f y)) - (t, A.emb y))
            (g := fun t y => (t, A.emb y)) (h11.sub h10) h10 x
          simp only [sub_add_cancel] at h13
          rw [h9, A.pathDeriv_emb] at h13
          have h14 : (fun (t : ℝ) (y : Y) => (t, g y)) = fun t y => (t, A.emb y) +
              ContinuousLinearMap.lsmul ℝ ℝ (a y) ((t, A.emb (f y)) - (t, A.emb y)) := by
            funext t y
            simp [g, b]
          rw [h14, pathDeriv_add h10 (h12.smul (h11.sub h10)), pathDeriv_bilin _ h12 (h11.sub h10),
            A.pathDeriv_emb, h13, h7]
          simp
        rw [hRa (hψ0 hy) hyd, h10, map_add, map_smul, map_sub, A.coframe_frame he,
          A.coframe_frame he, map_add, map_smul, map_sub,
          h.apply_apply he hσ.contMDiff.continuous hy, sub_self, smul_zero, add_zero]
      · filter_upwards [continuousAt_snd.eventually_mem hyO] with p hp hp0
        exact Prod.ext rfl (h1 p.2 hp ((hσO p.1 p.2 hp).symm.trans hp0))
      · have h6 (t : ℝ) : pathDeriv e σ t y = pathDeriv e (fun _ => σ 0) t y :=
          pathDeriv_congr <| (continuousAt_snd.eventually_mem hyO).mono fun p => hσO p.1 p.2
        have h7 : pathDeriv e σ t y = pathDeriv e σ 0 y := by
          rw [h6, h6]
          funext x
          simp [pathDeriv]
        simp only [normalVector, h7]
        exact hR₁n y hyU.1 ((hσO t y hyU.1).symm.trans hy) w
    · exact hRn hyd (ha0 hyU) x
  -- the constants
  set E : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun t y => derivMap e σ (t, y)
  have hE : HasBoundedDerivs e E := .sum he fun k => (hσ.pathDeriv he k).comp he
    (Φ := fun a => (innerSL ℝ (unit k)).smulRight a)
    (ContinuousLinearMap.smulRightL ℝ ℍ[ℝ] ℍ[ℝ] (innerSL ℝ (unit k))).contDiff
  obtain ⟨C₀, hC₀⟩ := h.exists_norm_le
  obtain ⟨C₂, hC₂, hL₂⟩ := A.exists_norm_comp_sub_le he hRb.contMDiff (hRb.hasPathBound univ) hδA
  obtain ⟨C₃, hC₃, hL₃⟩ := A.exists_norm_comp_sub_le he hE.contMDiff (hE.hasPathBound univ) hδA
  obtain ⟨κ, hκ, hκδ, hκC⟩ : ∃ κ > 0, κ ≤ δ ∧ |C₀| * ((C₂ + C₃) * κ) ≤ 1 / 2 := by
    refine ⟨min δ (1 / (2 * (|C₀| * (C₂ + C₃) + 1))), by positivity, min_le_left _ _, ?_⟩
    have h2 := mul_le_mul_of_nonneg_left (min_le_right δ (1 / (2 * (|C₀| * (C₂ + C₃) + 1))))
      (by positivity : 0 ≤ |C₀| * (C₂ + C₃))
    rw [← mul_assoc]
    refine h2.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  -- where `f` moves points by `κ` or more the section has no zeros
  have hTU : tsupport a ⊆ U := fun y hy => by
    by_contra hyU
    exact notMem_tsupport_iff_eventuallyEq.2 (ha0 hyU) hy
  obtain ⟨r₂, hr₂, hr₂'⟩ : ∃ r > 0, ∀ y ∈ tsupport a, ‖σ 0 y‖ < r → ‖b y‖ < κ := by
    have h2 : IsCompact (tsupport a ∩ b ⁻¹' (ball 0 κ)ᶜ) :=
      ((hbc.mono (hTU.trans inter_subset_left)).preimage_isClosed_of_isClosed (isClosed_tsupport a)
        isOpen_ball.isClosed_compl).isCompact
    obtain ⟨r, hr, hr'⟩ := h2.exists_forall_le' hσc.norm.continuousOn (a := 0) fun y hy => by
      refine norm_pos_iff.2 fun h3 => hy.2 ?_
      simp [b, h1 y (hTU hy.1).1 h3, hκ]
    refine ⟨r, hr, fun y hy hyr => ?_⟩
    by_contra h3
    exact (hr' y ⟨hy, fun h4 => h3 (mem_ball_zero_iff.1 h4)⟩).not_gt hyr
  obtain ⟨N, hN⟩ : ∃ N, N = {y | ∀ᶠ z in 𝓝 y, a z = 1} := ⟨_, rfl⟩
  have hNo : IsOpen N := hN ▸ isOpen_setOfPred_eventually_nhds
  obtain ⟨r₁, hr₁, hr₁'⟩ : ∃ r > 0, ∀ y ∈ K \ N, r ≤ ‖σ 0 y‖ :=
    (hK.isCompact.diff hNo).exists_forall_le' hσc.norm.continuousOn fun y hy => by
      refine norm_pos_iff.2 fun h3 => hy.2 ?_
      rw [hN]
      exact eventually_nhdsSet_iff_forall.1 ha1 y ⟨hy.1, h3⟩
  obtain ⟨d', hd', hd'1, hd'2, hd'3⟩ : ∃ d' > 0, d' ≤ d / 18 ∧ d' ≤ r₁ / 2 ∧ d' ≤ r₂ :=
    ⟨min (d / 18) (min (r₁ / 2) r₂), by positivity, by simp⟩
  have hγ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun p : ℝ × Y => (p.1, ψ p.2) :=
    contMDiff_fst.prodMk ((A.contMDiffOn_retract.comp_contMDiff hg hgA).comp contMDiff_snd)
  have hS : IsOpen {p : ℝ × Y | ‖σ p.1 p.2‖ < d} :=
    isOpen_lt hσ.contMDiff.continuous.norm continuous_const
  have hγS {p : ℝ × Y} (hp : ‖σ p.1 p.2‖ < d') : ‖σ p.1 (ψ p.2)‖ < d := by
    linarith [hψσ (hp.le.trans hd'1)]
  have hret : IsRetraction e σ d' (fun p => foot (p.1, ψ p.2)) R' := by
    refine ⟨hd', ?_, fun p hp => h.eq_zero _ (hγS hp), fun p hp => ?_, fun p hp x => ?_,
      fun t y w hy => ?_, fun l => (hRb.exists_norm_le l).imp fun C hC t y _ => hC t y, ?_⟩
    · exact h.contMDiffOn.comp hγ.contMDiffOn fun p hp => hγS hp
    · simp only [ψ, hψ0 hp, A.retract_emb]
      exact h.eq_self p hp
    · have h2 := mfderiv_comp p (I' := 𝓘(ℝ, ℝ).prod (𝓡 3)) ((h.contMDiffOn.contMDiffAt (hS.mem_nhds
        (hγS hp))).mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp) (x := p))
      refine (congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) =>
        L (tangentVector e p x)) h2).trans ?_
      rw [hRD (hp.le.trans hd'1)]
      refine Eq.trans ?_ (h.mfderiv_apply (p.1, ψ p.2) (hγS hp) _)
      exact congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) foot (p.1, ψ p.2))
        (hasMFDerivAt_retract A hg p.1 (hgA p.2) x)
    · rw [hR0 hy, h.apply_normalVector t y w hy]
    · refine ⟨2 * |C₀|, fun t y hy x => ?_⟩
      have hyd := hy.trans_le hd'1
      by_cases hya : y ∈ tsupport a
      · have hyO := (hTU hya).1
        have hby := hr₂' y hya (by rw [← hσO t y hyO]; exact hy.trans_le hd'3)
        have hf0 := h0 t y hyO
        have h2 : ‖((t, A.emb (f y)) : ℝ × EuclideanSpace ℝ (Fin m)) - (t, A.emb y)‖ = ‖b y‖ := by
          simp [Prod.norm_def, b]
        have h3 := hL₂ (t, y) (t, A.emb (f y)) (by rw [h2]; exact hby.trans_le hκδ)
        have h4 := hL₃ (t, y) (t, A.emb (f y)) (by rw [h2]; exact hby.trans_le hκδ)
        rw [h2, A.retract_emb] at h3 h4
        have h5 := hC₀ t (f y) (by rw [hf0, norm_zero]; exact hd) x
        rw [← hR0 hf0] at h5
        have h6 := (R' t (f y) - R' t y).le_of_opNorm_le (h3.trans
          (mul_le_mul_of_nonneg_left hby.le hC₂)) x
        have h7 := (E t (f y) - E t y).le_of_opNorm_le (h4.trans
          (mul_le_mul_of_nonneg_left hby.le hC₃)) x
        simp only [sub_apply, E, derivMap_apply] at h6 h7
        have h8 := norm_le_norm_add_norm_sub' (R' t (f y) x) (R' t y x)
        have h9 := norm_le_norm_add_norm_sub' (pathDeriv e σ t (f y) x) (pathDeriv e σ t y x)
        have h10 := mul_le_mul_of_nonneg_right hκC (norm_nonneg x)
        have h11 : ‖x‖ ≤ |C₀| * (‖R' t y x‖ + ‖pathDeriv e σ t y x‖ + (C₂ + C₃) * κ * ‖x‖) :=
          h5.trans ((mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)).trans
            (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C₀)))
        linarith
      · rw [hRn hyd.le (notMem_tsupport_iff_eventuallyEq.1 hya)]
        refine (hC₀ t y (by linarith) x).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        linarith [le_abs_self C₀, abs_nonneg C₀]
  refine ⟨d', _, R', hret, ?_⟩
  have hKN : K ⊆ N ∪ {y | r₁ / 2 < ‖σ 0 y‖} := fun y hy => by
    by_cases hyN : y ∈ N
    · exact .inl hyN
    · exact .inr ((half_lt_self hr₁).trans_le (hr₁' y ⟨hy, hyN⟩))
  filter_upwards [(hNo.union (isOpen_lt continuous_const hσc.norm)).mem_nhdsSet.2 hKN,
    hO.mem_nhdsSet.2 hKO] with y hy hyO t ht
  replace hy : ∀ᶠ z in 𝓝 y, a z = 1 := by
    rcases hy with hy | hy
    · rwa [hN] at hy
    · rw [mem_ofPred_eq, ← hσO t y hyO] at hy
      linarith
  have h2 : (fun p : ℝ × Y => foot (p.1, ψ p.2)) =ᶠ[𝓝 (t, y)] fun p => (p.1, f p.2) := by
    filter_upwards [continuousAt_snd.eventually hy,
      continuousAt_snd.eventually_mem (hO.mem_nhds hyO)] with p hp hpO
    have h3 : ψ p.2 = f p.2 := by simp only [ψ, g, b, hp, one_smul, add_sub_cancel, A.retract_emb]
    rw [h3]
    exact h.eq_self _ (h0 _ _ hpO)
  refine ⟨h2.self_of_nhds, ContinuousLinearMap.ext fun x =>
    injective_tangentVector he (p := (t, f y)) ?_⟩
  refine ((congrArg (fun q => (tangentVector e q (R' t y x) : ℝ × EuclideanSpace ℝ (Fin 3)))
    h2.self_of_nhds).symm.trans (hret.mfderiv_apply (t, y) ht x).symm).trans
      (.trans ?_ (hR₁ t y hyO x))
  exact congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) =>
    L (tangentVector e (t, y) x)) h2.mfderiv_eq

end SeibergWitten.VortexSurface
