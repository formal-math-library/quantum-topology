/-
A connection shifted along a wall by the holonomies of its loops.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.WallLoop
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.WallShift
import Canon.Lemmas.InstantonFloer.Closed.HolonomyWeight

/-!
# The shift along a wall

A connection, in a family, shifted along a wall by the imaginary parts of the holonomies round
its loops, weighted by the integral of a density along the height.  Where these are parallel,
the curvature drops by the density times them over the Jacobian, along the velocity of the loops.

* `FarTopology.InstantonClosed.Casson.exists_wallShift`: the shifted family and its curvature.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed Function

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

variable {Φ : ℝ × EuclideanSpace ℝ (Fin 2) → M}

/-- The differential of a local diffeomorphism has as images vectors with any coefficients in the
frame. -/
theorem exists_layerCoeff_eq (hΦ : IsLocalDiffeomorph 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ Φ)
    (t : ℝ × EuclideanSpace ℝ (Fin 2)) (b : Fin 3) :
    ∃ v : ℝ × EuclideanSpace ℝ (Fin 2), ∀ a, layerCoeff e Φ t v a = if a = b then 1 else 0 := by
  set L := (hΦ t).mfderivToContinuousLinearEquiv (by simp)
  refine ⟨L.symm (e.toFun b (Φ t)), fun a => ?_⟩
  have h : mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) Φ t (L.symm (e.toFun b (Φ t))) =
      e.toFun b (Φ t) :=
    L.apply_symm_apply _
  show e.isFrame.coeff a (Φ t) _ = _
  rw [h, IsLocalFrameOn.coeff, dif_pos (mem_univ _)]
  show (e.isFrame.toBasisAt (mem_univ (Φ t))).repr (e.toFun b (Φ t)) a = _
  rw [← e.isFrame.toBasisAt_coe (mem_univ (Φ t)) b, Module.Basis.repr_self, Finsupp.single_apply]
  simp [eq_comm]

/-- The Jacobian of a local diffeomorphism does not vanish. -/
theorem layerJacobian_ne_zero (hΦ : IsLocalDiffeomorph 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ Φ)
    (t : ℝ × EuclideanSpace ℝ (Fin 2)) :
    layerJacobian e Φ t ≠ 0 := by
  set C := Matrix.of fun a i => layerCoeff e Φ t (layerVec i) a
  choose v hv using exists_layerCoeff_eq e hΦ t
  have h : C * Matrix.of (fun i b => ![(v b).1, (v b).2 0, (v b).2 1] i) = 1 := by
    ext a b
    have hdec : v b = ∑ i, ![(v b).1, (v b).2 0, (v b).2 1] i • layerVec i := by
      refine Prod.ext ?_ ?_
      · simp [layerVec, Fin.sum_univ_three]
      · ext i
        fin_cases i <;> simp [layerVec, Fin.sum_univ_three]
    let T : (ℝ × EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ :=
      (show EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ from e.isFrame.coeff a (Φ t)).comp
        (show (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) Φ t).toLinearMap
    have hT : ∀ u, layerCoeff e Φ t u a = T u := fun u => rfl
    rw [Matrix.mul_apply, Matrix.one_apply, ← hv b a, hT, hdec, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    simp [C, hT]
  exact fun h0 => by
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one, show C.det = 0 from h0, zero_mul] at this
    exact zero_ne_one this

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [T2Space M]

/-- **The shift along a wall.**  A smooth family of connections shifted along a wall: it changes
only where the cut-off, the profile and the factor are non-zero, where the cut-off is `1` its
pull-back gains the profile times the imaginary part of the holonomy across the wall, and where
that part is parallel too the curvature drops by the density times it over the Jacobian, along the
velocity of the loops. -/
theorem exists_wallShift (hΦ : IsLocalDiffeomorph 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ Φ)
    (hper : ∀ y, Periodic (fun τ => Φ (τ, y)) (2 * Real.pi))
    (hinj : ∀ t t', Φ t = Φ t' → t.2 = t'.2 ∧ ∃ k : ℤ, t'.1 = t.1 + k * (2 * Real.pi))
    {A : W → Form M}
    (hA : ∀ a, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : W × M => A p.1 a p.2)
    (hA' : ∀ w, IsConnection (A w)) {s : W → ℝ} (hs : ContDiff ℝ ∞ s) {χ : M → ℝ}
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ) {F μ : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hμ : ∀ y, HasDerivAt (fun r : ℝ => F !₂[y 0, r]) (μ y) (y 1)) {K : Set M} (hK : IsClosed K)
    (hKΦ : K ⊆ range Φ) (hKF : ∀ t, χ (Φ t) * F t.2 ≠ 0 → Φ t ∈ K) :
    ∃ A' : W → Form M, (∀ w, IsConnection (A' w)) ∧
      (∀ a, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : W × M => A' p.1 a p.2) ∧
      (∀ w a x, (∀ t, Φ t = x → χ x * F t.2 = 0) → A' w a x = A w a x) ∧
      (∀ w, s w = 0 → A' w = A w) ∧
      (∀ w t v, χ (Φ t) = 1 → layerPullback e Φ (A' w) t v = layerPullback e Φ (A w) t v +
        (s w * F t.2 * v.2 0) • imPart (holonomy e (A w) fun r => Φ (t.1 + r, t.2))) ∧
      ∀ w t, χ =ᶠ[𝓝 (Φ t)] (fun _ => 1) →
        (∀ v, fderiv ℝ (fun t' : ℝ × EuclideanSpace ℝ (Fin 2) =>
            imPart (holonomy e (A w) fun r => Φ (t'.1 + r, t'.2))) t v +
          ⁅layerPullback e Φ (A w) t v,
            imPart (holonomy e (A w) fun r => Φ (t.1 + r, t.2))⁆ = 0) →
        ∀ a, starCurvature e (A' w) a (Φ t) = starCurvature e (A w) a (Φ t) -
          (s w * μ t.2 / layerJacobian e Φ t * layerCoeff e Φ t (layerVec 0) a) •
            imPart (holonomy e (A w) fun r => Φ (t.1 + r, t.2)) := by
  classical
  set Q : W → ℝ × EuclideanSpace ℝ (Fin 2) → ℍ[ℝ] := fun w t =>
    imPart (holonomy e (A w) fun r => Φ (t.1 + r, t.2))
  have hQ : ContDiff ℝ ∞ fun p : W × (ℝ × EuclideanSpace ℝ (Fin 2)) => Q p.1 p.2 :=
    contDiff_imPart.comp (contDiff_holonomy_shift e hΦ.contMDiff hA hA')
  obtain ⟨η, hη, hηQ⟩ := exists_contMDiffOn_descent hΦ hinj hQ fun w y τ =>
    congrArg (fun c => imPart (holonomy e (A w) c)) (funext fun r => by
      rw [add_right_comm]; exact hper y (τ + r))
  obtain ⟨G, hG, hGy⟩ := exists_contMDiffOn_descent hΦ hinj (W := W) (F := fun _ t => t.2)
    (contDiff_snd.comp contDiff_snd) fun _ _ _ => rfl
  set Y : M → (EuclideanSpace ℝ (Fin 2)) := G 0
  have hYy : ∀ t, Y (Φ t) = t.2 := hGy 0
  have hop : IsOpen (range Φ) := hΦ.isOpen_range
  have hsl : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : W → M → V}, ContMDiffOn
      (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, V) ∞ (fun p : W × M => H p.1 p.2) (univ ×ˢ range Φ) →
      ∀ w, ∀ x ∈ range Φ, ContMDiffAt (𝓡 3) 𝓘(ℝ, V) ∞ (H w) x := fun hH w x hx =>
    ((hH.contMDiffAt ((isOpen_univ.prod hop).mem_nhds (show (w, x) ∈ _ from ⟨trivial, hx⟩))).comp x
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt :)
  have hY : ContMDiffOn (𝓡 3) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 2))) ∞ Y (range Φ) := fun x hx =>
    (hsl hG 0 x hx).contMDiffWithinAt
  set U : M → ℝ := fun x => Y x 0
  have hp0 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => y 0 := contDiff_piLp_apply (p := 2)
  have hU : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ U (range Φ) := hp0.contMDiff.comp_contMDiffOn hY
  set f : W → M → ℝ := fun w x => s w * (χ x * F (Y x))
  set A' : W → Form M := fun w a x => A w a x +
    if x ∈ range Φ then (f w x * Manifold.frameDeriv e.toFun a U x) • η w x else 0
  have hdU : ∀ a, ∀ x ∈ range Φ,
      ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (Manifold.frameDeriv e.toFun a U) x := fun a x hx => by
    obtain ⟨U', hU', hUU⟩ := Gauge.exists_contMDiff_eventuallyEq hop
      (fun y hy => hU.contMDiffAt (hop.mem_nhds hy)) hx
    refine ((Manifold.contMDiff_frameDeriv (e.contMDiff_toFun a) hU') x).congr_of_eventuallyEq ?_
    filter_upwards [hUU.eventuallyEq_nhds] with y hy
    simp only [Manifold.frameDeriv]
    rw [hy.mfderiv_eq]
    rfl
  have hf : ∀ w, ∀ x ∈ range Φ, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (f w) x := fun w x hx =>
    contMDiffAt_const.mul (hχ.contMDiffAt.mul
      (hF.contMDiff.contMDiffAt.comp x (hY.contMDiffAt (hop.mem_nhds hx))))
  have hzero : ∀ w a x, (∀ t, Φ t = x → χ x * F t.2 = 0) → A' w a x = A w a x := by
    intro w a x h
    simp only [A']
    split_ifs with hx
    · obtain ⟨t, rfl⟩ := hx
      simp [f, hYy, h t rfl]
    · simp
  have hsm : ∀ a, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : W × M => A' p.1 a p.2 := fun a => by
    rintro ⟨w, x⟩
    refine (hA a (w, x)).add ?_
    by_cases hx : x ∈ range Φ
    · have hmem : univ ×ˢ range Φ ∈ 𝓝 (w, x) := (isOpen_univ.prod hop).mem_nhds ⟨trivial, hx⟩
      have hFY : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun y => F (Y y)) x :=
        hF.contMDiff.contMDiffAt.comp x (hY.contMDiffAt (hop.mem_nhds hx))
      have hd : ContMDiffAt (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ) ∞
          (fun p : W × M => Manifold.frameDeriv e.toFun a U p.2) (w, x) :=
        (hdU a x hx).comp (w, x) contMDiffAt_snd
      have hc : ContMDiffAt (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ) ∞
          (fun p : W × M => s p.1 * (χ p.2 * F (Y p.2))) (w, x) :=
        (hs.contMDiff.contMDiffAt.comp (w, x) contMDiffAt_fst).mul
          ((hχ.contMDiffAt.comp (w, x) contMDiffAt_snd).mul
            (hFY.comp (f := Prod.snd) (w, x) contMDiffAt_snd))
      have h1 : ContMDiffAt (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : W × M =>
          (s p.1 * (χ p.2 * F (Y p.2)) * Manifold.frameDeriv e.toFun a U p.2) • η p.1 p.2)
          (w, x) :=
        (hc.mul hd).smul (hη.contMDiffAt hmem)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hmem] with p hp
      simp [f, hp.2]
    · refine (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (hK.isOpen_compl.mem_nhds
        (fun h => hx (hKΦ h)))] with p hp
      split_ifs with h
      · obtain ⟨t, ht⟩ := h
        have h0 : χ p.2 * F t.2 = 0 := by_contra fun h0 => hp (ht ▸ hKF t (ht ▸ h0))
        simp [f, ← ht, hYy] at h0 ⊢
        rcases h0 with h0 | h0 <;> simp [h0]
      · rfl
  have hpull : ∀ w t (v : ℝ × EuclideanSpace ℝ (Fin 2)), χ (Φ t) = 1 →
      layerPullback e Φ (A' w) t v = layerPullback e Φ (A w) t v +
        (s w * F t.2 * v.2 0) • imPart (holonomy e (A w) fun r => Φ (t.1 + r, t.2)) := by
    intro w t v hχ1
    have hsum : ∑ a, layerCoeff e Φ t v a • Manifold.frameDeriv e.toFun a U (Φ t) = v.2 0 := by
      have h := Manifold.fderiv_comp_eq_sum_coeff e.isFrame
        ((hΦ.contMDiff t).mdifferentiableAt (by simp))
        ((hU.contMDiffAt (hop.mem_nhds ⟨t, rfl⟩)).mdifferentiableAt (by simp)) v
      rw [show (U ∘ Φ) = ⇑((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) from
        funext fun t' => by simp [U, hYy], ContinuousLinearMap.fderiv] at h
      exact h.symm
    have hterm : ∀ a, layerCoeff e Φ t v a • A' w a (Φ t) = layerCoeff e Φ t v a • A w a (Φ t) +
        (s w * F t.2 * (layerCoeff e Φ t v a * Manifold.frameDeriv e.toFun a U (Φ t))) •
          η w (Φ t) := fun a => by
      simp only [A', f, if_pos (mem_range_self t), hYy, hχ1, one_mul, smul_add, smul_smul]
      congr 2
      ring
    simp only [layerPullback, hterm, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.mul_sum]
    simp only [smul_eq_mul] at hsum
    rw [hsum, hηQ]
  refine ⟨A', fun w a => ⟨(hsm a).comp (contMDiff_const.prodMk contMDiff_id), fun x => ?_⟩, hsm,
    hzero, fun w h0 => funext fun a => funext fun x => by simp [A', f, h0], hpull,
    fun w t hχ1 hpar a => ?_⟩
  · simp only [A']
    split_ifs with hx
    · obtain ⟨t, rfl⟩ := hx
      simp [(hA' w a).2, hηQ, Q, re_imPart]
    · simp [(hA' w a).2]
  have hx : Φ t ∈ range Φ := ⟨t, rfl⟩
  have hev : ∀ b, A' w b =ᶠ[𝓝 (Φ t)] fun y =>
      A w b y + (s w * F (Y y) * Manifold.frameDeriv e.toFun b U y) • η w y := fun b => by
    filter_upwards [hop.mem_nhds hx, hχ1] with y hy hy1
    simp only [A', if_pos hy, f, hy1, one_mul]
  have hΦd : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) Φ t :=
    (hΦ.contMDiff t).mdifferentiableAt (by simp)
  have hηd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (η w) (Φ t) :=
    (hsl hη w (Φ t) hx).mdifferentiableAt (by simp)
  have hg : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun y => s w * F (Y y)) (Φ t) :=
    contMDiffAt_const.mul (hF.contMDiff.contMDiffAt.comp _ (hY.contMDiffAt (hop.mem_nhds hx)))
  have hcov : ∀ b, covDeriv e (A w) (η w) b (Φ t) = 0 := fun b => by
    obtain ⟨v, hv⟩ := exists_layerCoeff_eq e hΦ t b
    have h := hpar v
    rw [show (fun t' : ℝ × EuclideanSpace ℝ (Fin 2) =>
        imPart (holonomy e (A w) fun r => Φ (t'.1 + r, t'.2))) =
      η w ∘ Φ from funext fun t' => (hηQ w t').symm,
      Manifold.fderiv_comp_eq_sum_coeff e.isFrame hΦd hηd v] at h
    simp only [layerPullback, layerCoeff] at h hv
    simpa [hv, ite_smul, covDeriv, OrientedFrame.deriv, hηQ, Q] using h
  rw [starCurvature_congr_germ e hev a, starCurvature_add_wall e hop hx hU
    (fun b => ((hA' w b).1 _).mdifferentiableAt (by simp)) hηd (hg.mdifferentiableAt (by simp))
    hcov a, hηQ]
  show _ = starCurvature e (A w) a (Φ t) - _ • Q w t
  rw [sub_eq_add_neg (starCurvature e (A w) a (Φ t)), ← neg_smul]
  congr 2
  have hgΦ : ((fun y => s w * F (Y y)) ∘ Φ) =
      fun t' : ℝ × EuclideanSpace ℝ (Fin 2) => s w * F t'.2 :=
    funext fun t' => by simp [hYy]
  have hUΦ : (U ∘ Φ) = fun t' : ℝ × EuclideanSpace ℝ (Fin 2) => t'.2 0 :=
    funext fun t' => by simp [U, hYy]
  have hFd : fderiv ℝ F t.2 (EuclideanSpace.single 1 1) = μ t.2 := by
    have hl : HasDerivAt (fun r : ℝ => (!₂[t.2 0, r] : EuclideanSpace ℝ (Fin 2)))
        (EuclideanSpace.single 1 1) (t.2 1) := by
      rw [show (fun r : ℝ => (!₂[t.2 0, r] : EuclideanSpace ℝ (Fin 2))) = fun r =>
        t.2 0 • EuclideanSpace.single 0 1 + r • EuclideanSpace.single 1 1 from
        funext fun r => by ext i; fin_cases i <;> simp]
      simpa using ((hasDerivAt_id (t.2 1)).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add (t.2 0 • EuclideanSpace.single 0 1)
    have he : (!₂[t.2 0, t.2 1] : EuclideanSpace ℝ (Fin 2)) = t.2 := by ext i; fin_cases i <;> rfl
    have h := ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (t.2 1) hl).unique
      (hμ t.2)
    rwa [he] at h
  rw [cross_frameDeriv_eq_coeff_div e hΦd layerVec (hg.mdifferentiableAt (by simp))
    ((hU.contMDiffAt (hop.mem_nhds hx)).mdifferentiableAt (by simp))
    (α := s w * fderiv ℝ F t.2 (EuclideanSpace.single 0 1)) (β := s w * μ t.2) (γ := 1) (δ := 0)
    (fun i => ?_) (fun i => ?_) (layerJacobian_ne_zero e hΦ t) a]
  · simp [layerJacobian, layerCoeff]
    ring
  · have hd : HasFDerivAt (fun t' : ℝ × EuclideanSpace ℝ (Fin 2) => s w * F t'.2)
        (s w • (fderiv ℝ F t.2).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) t :=
      ((hF.differentiable (by simp) t.2).hasFDerivAt.comp t
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt).const_mul (s w)
    rw [hgΦ, hd.fderiv]
    fin_cases i <;> simp [layerVec, hFd]
  · rw [hUΦ, show (fun t' : ℝ × EuclideanSpace ℝ (Fin 2) => t'.2 0) =
      ⇑((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) from rfl,
      ContinuousLinearMap.fderiv]
    fin_cases i <;> simp [layerVec]

end FarTopology.InstantonClosed.Casson
