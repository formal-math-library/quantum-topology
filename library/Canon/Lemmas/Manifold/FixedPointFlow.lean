/-
The derivative of an isotopy at a fixed point.
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The derivative of an isotopy at a fixed point

The derivative of a flow in the starting point solves the linearised equation.  At a fixed point of
an isotopy, where its field `g Z` vanishes with the function `g`, this is the equation
`y' = dg (y) Z`, and its solutions are the images of the tangent vectors.

## Main results

* `Manifold.hasDerivAt_fderiv_of_flow`: the linearised equation in a vector space.
* `Manifold.mfderiv_eq_of_hasDerivAt`: the derivative of an isotopy at a fixed point.
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The linearised equation of a flow**: the derivative of the flow in the starting point solves
it. -/
theorem hasDerivAt_fderiv_of_flow {Φ F : ℝ × E → E} {t₀ : ℝ} {z₀ : E}
    (hΦ : ContDiffAt ℝ 2 Φ (t₀, z₀)) (hF : DifferentiableAt ℝ F (t₀, Φ (t₀, z₀)))
    (hflow : ∀ᶠ p in 𝓝 (t₀, z₀), fderiv ℝ Φ p (1, 0) = F (p.1, Φ p)) (w : E) :
    HasDerivAt (fun t => fderiv ℝ Φ (t, z₀) (0, w))
      (fderiv ℝ F (t₀, Φ (t₀, z₀)) (0, fderiv ℝ Φ (t₀, z₀) (0, w))) t₀ := by
  have hΦd : DifferentiableAt ℝ Φ (t₀, z₀) := hΦ.differentiableAt (by norm_num)
  have hG : HasFDerivAt (fun p : ℝ × E => F (p.1, Φ p)) ((fderiv ℝ F (t₀, Φ (t₀, z₀))).comp
      ((ContinuousLinearMap.fst ℝ ℝ E).prod (fderiv ℝ Φ (t₀, z₀)))) (t₀, z₀) :=
    HasFDerivAt.comp (g := F) (f := fun p : ℝ × E => (p.1, Φ p)) (t₀, z₀)
      hF.hasFDerivAt (hasFDerivAt_fst.prodMk hΦd.hasFDerivAt)
  have hD : DifferentiableAt ℝ (fderiv ℝ Φ) (t₀, z₀) :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : HasDerivAt (fun t => fderiv ℝ Φ (t, z₀)) (fderiv ℝ (fderiv ℝ Φ) (t₀, z₀) (1, 0)) t₀ :=
    hD.hasFDerivAt.comp_hasDerivAt t₀ ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ z₀))
  refine (h1.clm_apply (hasDerivAt_const t₀ ((0 : ℝ), w))).congr_deriv ?_
  have h3 : fderiv ℝ (fun p => fderiv ℝ Φ p (1, 0)) (t₀, z₀) (0, w) =
      fderiv ℝ (fderiv ℝ Φ) (t₀, z₀) (0, w) (1, 0) := by
    rw [fderiv_clm_apply hD (differentiableAt_const _)]
    simp
  rw [map_zero, add_zero, (hΦ.isSymmSndFDerivAt (by simp)) (1, 0) (0, w), ← h3,
    Filter.EventuallyEq.fderiv_eq hflow, hG.fderiv]
  simp

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : (p : ℝ × X) → TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) p} {ψ : ℝ → X → X} {x₀ : X}
  {g : ℝ × X → ℝ} {Z : ℝ × X → E}

/-- At a fixed point of an isotopy, where its field vanishes with the factor `g`, the derivative of
the isotopy solves a linear equation. -/
theorem exists_linearisedEquation
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × X => ψ p.1 p.2)
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ g)
    (hZ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞
      fun p => (⟨p.2, Z p⟩ : TangentBundle 𝓘(ℝ, E) X))
    (hW : ∀ p, (W p : ℝ × E) = (1, g p • Z p))
    (h : ∀ x, IsMIntegralCurve (fun t => (t, ψ t x)) W) (hx : ∀ t, ψ t x₀ = x₀)
    (hg0 : ∀ t, g (t, x₀) = 0) : ∃ L : ℝ → E →L[ℝ] E, Continuous L ∧
      (∀ t (u : E), L t u = mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) g (t, x₀) ((0 : ℝ), u) • Z (t, x₀)) ∧
      ∀ (w : E) t, HasDerivAt (fun t => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ t) x₀ w : E))
        (L t (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ t) x₀ w)) t := by
  set φ := extChartAt 𝓘(ℝ, E) x₀ with hφ
  set z₀ := φ x₀
  have hz : φ.symm z₀ = x₀ := extChartAt_to_inv x₀
  have hs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm z₀ :=
    (contMDiffOn_extChartAt_symm x₀).contMDiffAt (extChartAt_target_mem_nhds x₀)
  have hj : ∀ t, ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × E => (q.1, φ.symm q.2)) (t, z₀) := fun t =>
    contDiff_fst.contMDiff.contMDiffAt.prodMk
      (ContMDiffAt.comp (t, z₀) (f := Prod.snd) hs contDiff_snd.contMDiff.contMDiffAt)
  have htriv : ∀ {y} (_ : y ∈ (chartAt E x₀).source) (v : TangentSpace 𝓘(ℝ, E) y),
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y v : E) =
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ ⟨y, v⟩).2 := fun {y} hy v => by
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt hy]
    exact congrFun ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).coe_linearMapAt_of_mem (R := ℝ)
      (by rwa [TangentBundle.trivializationAt_baseSet])) v
  -- the isotopy, the function and the field in the chart
  let Φ : ℝ × E → E := fun q => φ (ψ q.1 (φ.symm q.2))
  have hΦ : ∀ t, ContDiffAt ℝ ∞ Φ (t, z₀) := fun t => by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (t, z₀) (g := φ) ?_
      (ContMDiffAt.comp (t, z₀) (g := fun p : ℝ × X => ψ p.1 p.2) (hψ _) (hj t)))
    change ContMDiffAt _ _ _ φ (ψ t (φ.symm z₀))
    rw [hz, hx]
    exact contMDiffAt_extChartAt
  have hΦ0 : ∀ t, Φ (t, z₀) = z₀ := fun t => by
    change φ (ψ t (φ.symm z₀)) = z₀
    rw [hz, hx]
  let G : ℝ × E → ℝ := fun q => g (q.1, φ.symm q.2)
  have hG : ∀ t, ContDiffAt ℝ ∞ G (t, z₀) := fun t =>
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (t, z₀) (hg _) (hj t))
  have hG0 : ∀ t, G (t, z₀) = 0 := fun t => by
    change g (t, φ.symm z₀) = 0
    rw [hz, hg0]
  let Y : ℝ × E → E := fun q =>
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ ⟨φ.symm q.2, Z (q.1, φ.symm q.2)⟩).2
  have hY : ∀ t, ContDiffAt ℝ ∞ Y (t, z₀) := fun t => by
    have h2 := ContMDiffAt.comp (t, z₀) (Bundle.contMDiffAt_totalSpace.1 (hZ (t, φ.symm z₀))).2
      (hj t)
    simp only [hz] at h2
    exact contMDiffAt_iff_contDiffAt.1 h2
  have hY0 : ∀ t, Y (t, z₀) = Z (t, x₀) := fun t => by
    change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ ⟨φ.symm z₀, Z (t, φ.symm z₀)⟩).2 = _
    rw [hz]
    exact (htriv (mem_chart_source E x₀) _).symm.trans
      (congrArg (fun L : E →L[ℝ] E => L (Z (t, x₀))) mfderiv_extChartAt_self)
  have hA : ∀ t (w : E), (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ t) x₀ w : E) = fderiv ℝ Φ (t, z₀) (0, w) :=
    fun t w => by
      have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ t) x₀ =
          fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) x₀ (ψ t)) (range 𝓘(ℝ, E)) z₀ :=
        (((hψ.comp (contMDiff_const (c := t).prodMk contMDiff_id)) x₀).mdifferentiableAt
          (by simp)).mfderiv
      have h2 : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) x₀ (ψ t) = fun z => Φ (t, z) := by
        funext z
        simp only [writtenInExtChartAt, hx, Function.comp_apply]
        rfl
      have h3 : HasFDerivAt (fun z => Φ (t, z)) ((fderiv ℝ Φ (t, z₀)).comp
          (ContinuousLinearMap.inr ℝ ℝ E)) z₀ :=
        ((hΦ t).differentiableAt (by simp)).hasFDerivAt.comp z₀ (hasFDerivAt_prodMk_right t z₀)
      rw [h2, modelWithCornersSelf_coe, range_id, fderivWithin_univ, h3.fderiv] at h1
      exact congrArg (fun L : E →L[ℝ] E => L w) h1
  have hflow : ∀ t, ∀ᶠ q in 𝓝 (t, z₀), fderiv ℝ Φ q (1, 0) = G (q.1, Φ q) • Y (q.1, Φ q) := by
    intro t
    have h2 : ∀ᶠ q : ℝ × E in 𝓝 (t, z₀), ψ q.1 (φ.symm q.2) ∈ (chartAt E x₀).source := by
      refine (ContMDiffAt.comp (t, z₀) (g := fun p : ℝ × X => ψ p.1 p.2) (hψ _)
        (hj t)).continuousAt.eventually_mem ?_
      change _ ∈ 𝓝 (ψ t (φ.symm z₀))
      rw [hz, hx]
      exact (chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀)
    filter_upwards [((hΦ t).of_le (m := 1) (by simp)).eventually (by simp), h2] with q hq1 hq2
    set x := φ.symm q.2
    set y := ψ q.1 x
    have h4 : HasFDerivAt (fun s => Φ (s, q.2)) ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y).comp
        ((ContinuousLinearMap.snd ℝ ℝ E).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (W (q.1, y) : ℝ × E))))
          q.1 :=
      hasMFDerivAt_iff_hasFDerivAt.1 (HasMFDerivAt.comp (f := fun s => ψ s x) q.1
        (mdifferentiableAt_extChartAt hq2).hasMFDerivAt
        ((hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (q.1, y)).comp q.1 (h x q.1)))
    have h5 : HasFDerivAt (fun s => Φ (s, q.2)) ((fderiv ℝ Φ q).comp
        (ContinuousLinearMap.inl ℝ ℝ E)) q.1 :=
      HasFDerivAt.comp (g := Φ) (f := fun s : ℝ => (s, q.2)) q.1
        (hq1.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_left q.1 q.2)
    refine Eq.trans (by simp) ((congrArg (fun L : ℝ →L[ℝ] E => L 1) (h5.unique h4)).trans ?_)
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y ((1 : ℝ) • (W (q.1, y) : ℝ × E)).2 =
      g (q.1, φ.symm (Φ q)) • (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
        ⟨φ.symm (Φ q), Z (q.1, φ.symm (Φ q))⟩).2
    rw [one_smul, hW, show φ.symm (Φ q) = y from φ.left_inv (by rwa [hφ, extChartAt_source])]
    exact (map_smul (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y) _ _).trans (congrArg _ (htriv hq2 _))
  -- the linear equation
  refine ⟨fun t => ((fderiv ℝ G (t, z₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)).smulRight
    (Y (t, z₀)), ?_, fun t u => ?_, fun w t => ?_⟩
  · refine continuous_iff_continuousAt.2 fun t => ?_
    have h1 : ContinuousAt (fun t => fderiv ℝ G (t, z₀)) t :=
      ContinuousAt.comp (f := fun t => (t, z₀))
        ((hG t).fderiv_right (m := 0) (by simp)).continuousAt (by fun_prop)
    have h2 : ContinuousAt (fun t => Y (t, z₀)) t :=
      ContinuousAt.comp (f := fun t => (t, z₀)) (hY t).continuousAt (by fun_prop)
    exact ((ContinuousLinearMap.smulRightL ℝ E E).continuous.continuousAt.comp
      (h1.clm_comp continuousAt_const)).clm_apply h2
  · have h5 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm z₀ (ContinuousLinearMap.id ℝ E) := by
      have h := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ, E)) (x := x₀)
      rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
      exact h ▸ (hs.mdifferentiableAt (by simp)).hasMFDerivAt
    have h6 := (hasFDerivAt_fst (𝕜 := ℝ) (p := (t, z₀))).hasMFDerivAt.prodMk
      (HasMFDerivAt.comp (t, z₀) (f := Prod.snd) h5
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (t, z₀))).hasMFDerivAt)
    have h8 : HasFDerivAt G ((mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) g (t, φ.symm z₀)).comp
        ((ContinuousLinearMap.fst ℝ ℝ E).prod ((ContinuousLinearMap.id ℝ E).comp
          (ContinuousLinearMap.snd ℝ ℝ E)))) (t, z₀) :=
      hasMFDerivAt_iff_hasFDerivAt.1 (HasMFDerivAt.comp (t, z₀) (g := g)
        (f := fun q : ℝ × E => (q.1, φ.symm q.2)) ((hg _).mdifferentiableAt (by simp)).hasMFDerivAt
        h6)
    change fderiv ℝ G (t, z₀) (0, u) • Y (t, z₀) = _
    rw [h8.fderiv, hY0]
    change mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) g (t, φ.symm z₀) ((0 : ℝ), u) • _ = _
    rw [hz]
  · have hF := ((hG t).differentiableAt (by simp)).hasFDerivAt.smul
      ((hY t).differentiableAt (by simp)).hasFDerivAt
    have h1 := hasDerivAt_fderiv_of_flow (F := fun q => G q • Y q)
      ((hΦ t).of_le (WithTop.coe_le_coe.2 le_top)) (by rw [hΦ0]; exact hF.differentiableAt)
      (hflow t) w
    have h2 : fderiv ℝ (fun q => G q • Y q) (t, z₀) =
        (fderiv ℝ G (t, z₀)).smulRight (Y (t, z₀)) := by
      refine hF.fderiv.trans ?_
      rw [hG0, zero_smul, zero_add]
    simp only [hA]
    refine h1.congr_deriv ?_
    rw [hΦ0, h2]
    rfl

/-- **The derivative of an isotopy at a fixed point**, where its field vanishes with the factor `g`:
the images of a tangent vector are the solution of the linearised equation. -/
theorem mfderiv_eq_of_hasDerivAt
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × X => ψ p.1 p.2)
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ g)
    (hZ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞
      fun p => (⟨p.2, Z p⟩ : TangentBundle 𝓘(ℝ, E) X))
    (hW : ∀ p, (W p : ℝ × E) = (1, g p • Z p))
    (h : ∀ x, IsMIntegralCurve (fun t => (t, ψ t x)) W) (hx : ∀ t, ψ t x₀ = x₀)
    (hg0 : ∀ t, g (t, x₀) = 0) {y : ℝ → E} (hy : ∀ t, HasDerivAt y
      (mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) g (t, x₀) ((0 : ℝ), y t) • Z (t, x₀)) t) {w : E} {t₀ : ℝ}
    (h0 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ t₀) x₀ w : E) = y t₀) (t : ℝ) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ t) x₀ w : E) = y t := by
  obtain ⟨L, hL, hLu, hd⟩ := exists_linearisedEquation hψ hg hZ hW h hx hg0
  have ha : min t₀ t - 1 < t₀ := by linarith [min_le_left t₀ t]
  have ha' : min t₀ t - 1 < t := by linarith [min_le_right t₀ t]
  have hb : t₀ < max t₀ t + 1 := by linarith [le_max_left t₀ t]
  have hb' : t < max t₀ t + 1 := by linarith [le_max_right t₀ t]
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (min t₀ t - 1) (max t₀ t + 1)) hL.continuousOn
  refine ODE_solution_unique_of_mem_Ioo (v := fun t => L t) (s := fun _ => univ) (K := K.toNNReal)
    (fun s hs => ((L s).lipschitz.weaken ?_).lipschitzOnWith) ⟨ha, hb⟩
    (fun s _ => ⟨hd w s, mem_univ _⟩) (fun s _ => ⟨?_, mem_univ _⟩) h0 ⟨ha', hb'⟩
  · exact NNReal.le_toNNReal_of_coe_le (hK s (Ioo_subset_Icc_self hs))
  · rw [hLu]
    exact hy s

end Manifold
