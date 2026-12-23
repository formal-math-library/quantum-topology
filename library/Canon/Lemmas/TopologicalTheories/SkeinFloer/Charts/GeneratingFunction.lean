/-
The generating function of a family of graphs.
-/
import Canon.TopologicalTheories.SkeinFloer.LagrangianPair
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Kappa.MorseSubmersion
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generating functions

A holomorphic family `G` of maps with symmetric derivatives is the gradient of a holomorphic family
of functions.  If the zero set of `G` is clean and submersed over the parameters at a point, the
functions can be normalised to vanish on it near the point.

## Main results

* `FarTopology.SkeinFloer.exists_radial_primitive`: a family of primitives.
* `FarTopology.SkeinFloer.exists_generatingFunction`: the normalised family.
-/

open Set Filter Topology Metric MeasureTheory

noncomputable section

namespace FarTopology.SkeinFloer

variable {d n : ℕ}

/-- The pairing of two vectors as a continuous bilinear map. -/
def dotPairing (n : ℕ) : Coord n →L[ℂ] Coord n →L[ℂ] ℂ :=
  ∑ j, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).smulRight
    (ContinuousLinearMap.proj j)

/-- The value of the pairing. -/
theorem dotPairing_apply (v w : Coord n) : dotPairing n v w = ∑ j, v j * w j := by
  simp [dotPairing]

/-- The pairing is injective. -/
theorem injective_dotPairing : Function.Injective (dotPairing n) := fun v w h => funext fun j => by
  have := DFunLike.congr_fun h (Pi.single j 1)
  simpa [dotPairing_apply, Pi.single_apply] using this

/-- A vector of the pairing with the unit vectors. -/
theorem dotPairing_single (v : Coord n) (j : Fin n) : dotPairing n v (Pi.single j 1) = v j := by
  simp [dotPairing_apply, Pi.single_apply]

/-- A family of primitives of a family of maps with symmetric derivatives. -/
theorem exists_radial_primitive {G : Coord d × Coord n → Coord n} {z₀ : Coord d × Coord n}
    (hG : AnalyticAt ℂ G z₀)
    (hsymm : ∀ᶠ z in 𝓝 z₀, ∀ a b, dotPairing n (fderiv ℂ G z (0, a)) b =
      dotPairing n (fderiv ℂ G z (0, b)) a) :
    ∃ g : Coord d × Coord n → ℂ, AnalyticAt ℂ g z₀ ∧ ∀ᶠ z in 𝓝 z₀,
      AnalyticAt ℂ g z ∧ (fderiv ℂ g z).comp (ContinuousLinearMap.inr ℂ _ _) =
        dotPairing n (G z) := by
  obtain ⟨t₀, q₀⟩ := z₀
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hG.eventually_analyticAt.and hsymm)
  rw [← ball_prod_same] at hball
  let γ : (Coord d × Coord n) × ℂ → Coord d × Coord n :=
    fun w => (w.1.1, q₀ + w.2 • (w.1.2 - q₀))
  let ψ : (Coord d × Coord n) × ℂ → ℂ := fun w => dotPairing n (G (γ w)) (w.1.2 - q₀)
  have hseg : ∀ z ∈ ball t₀ r ×ˢ ball q₀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      γ (z, (s : ℂ)) ∈ ball t₀ r ×ˢ ball q₀ r := by
    intro z hz s hs
    refine ⟨hz.1, ?_⟩
    have h2 := hz.2
    rw [mem_ball, dist_eq_norm] at h2 ⊢
    simp only [γ, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    calc s * ‖z.2 - q₀‖ ≤ 1 * ‖z.2 - q₀‖ := by gcongr; exact hs.2
      _ < r := by rwa [one_mul]
  have hψ : ∀ z ∈ ball t₀ r ×ˢ ball q₀ r, ∀ s ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ ψ (z, (s : ℂ)) := by
    intro z hz s hs
    have hd : AnalyticAt ℂ (fun w : (Coord d × Coord n) × ℂ => w.1.2 - q₀) (z, (s : ℂ)) :=
      (analyticAt_snd.comp analyticAt_fst).sub analyticAt_const
    have hγ : AnalyticAt ℂ γ (z, (s : ℂ)) :=
      (analyticAt_fst.comp analyticAt_fst).prod (analyticAt_const.add (analyticAt_snd.smul hd))
    exact ((dotPairing n).analyticAt_bilinear _).comp₂
      ((hball _ (hseg z hz s hs)).1.comp_of_eq hγ rfl) hd
  let g : Coord d × Coord n → ℂ := fun z => ∫ s in (0 : ℝ)..1, ψ (z, (s : ℂ))
  have hg : AnalyticOnNhd ℂ g (ball t₀ r ×ˢ ball q₀ r) :=
    analyticOnNhd_intervalIntegral (isOpen_ball.prod isOpen_ball) hψ
  have hz₀ : (t₀, q₀) ∈ ball t₀ r ×ˢ ball q₀ r := ⟨mem_ball_self hr, mem_ball_self hr⟩
  refine ⟨g, hg _ hz₀, eventually_of_mem ((isOpen_ball.prod isOpen_ball).mem_nhds hz₀) ?_⟩
  rintro ⟨t, q⟩ ⟨ht, hq⟩
  refine ⟨hg _ ⟨ht, hq⟩, ?_⟩
  -- in each fibre compare with a primitive on the ball
  let : NormedSpace ℝ (Coord n) := NormedSpace.restrictScalars ℝ ℂ (Coord n)
  let l : Coord n → Coord n →L[ℂ] ℂ := fun u => dotPairing n (G (t, u))
  have hl : ∀ u ∈ ball q₀ r, HasFDerivAt l
      ((dotPairing n).comp ((fderiv ℂ G (t, u)).comp (ContinuousLinearMap.inr ℂ _ _))) u :=
    fun u hu => (dotPairing n).hasFDerivAt.comp u
      ((hball (t, u) ⟨ht, hu⟩).1.differentiableAt.hasFDerivAt.comp u
        (hasFDerivAt_prodMk_right t u))
  let lR : Coord n → Coord n →L[ℝ] ℂ := fun u => (l u).restrictScalars ℝ
  have hlR : ∀ u ∈ ball q₀ r, HasFDerivAt lR
      ((ContinuousLinearMap.restrictScalarsL ℂ (Coord n) ℂ ℝ ℝ).comp
        (((dotPairing n).comp ((fderiv ℂ G (t, u)).comp
          (ContinuousLinearMap.inr ℂ _ _))).restrictScalars ℝ)) u := fun u hu =>
    (ContinuousLinearMap.restrictScalarsL ℂ (Coord n) ℂ ℝ ℝ).hasFDerivAt.comp u
      ((hl u hu).restrictScalars ℝ)
  obtain ⟨p, hp⟩ := (convex_ball q₀ r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_ball (ω := lR) (fun u hu => (hlR u hu).differentiableAt.differentiableWithinAt)
    fun u hu v w => by
      rw [(hlR u hu).fderiv]
      exact (hball (t, u) ⟨ht, hu⟩).2 v w
  have hgp : ∀ u ∈ ball q₀ r, g (t, u) = p u - p q₀ := by
    intro u hu
    have hcurve : ∀ s : ℝ, HasDerivAt (fun s : ℝ => q₀ + (s : ℂ) • (u - q₀)) (u - q₀) s :=
      fun s => by
        simpa using (((hasDerivAt_id (s : ℂ)).comp_ofReal).smul_const (u - q₀)).const_add q₀
    have hder : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => p (q₀ + (s : ℂ) • (u - q₀))) (ψ ((t, u), (s : ℂ))) s := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      exact (hp _ (hseg (t, u) ⟨ht, hu⟩ s hs).2).comp_hasDerivAt s (hcurve s)
    have hcont : ContinuousOn (fun s : ℝ => ψ ((t, u), (s : ℂ))) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_of_forall_continuousAt fun s hs =>
        (hψ (t, u) ⟨ht, hu⟩ s hs).continuousAt.comp_of_eq (by fun_prop) rfl
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
    simp only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero,
      add_sub_cancel] at hint
    exact hint
  have h1 : HasFDerivAt (fun u => g (t, u)) ((fderiv ℂ g (t, q)).comp
      (ContinuousLinearMap.inr ℂ _ _)) q :=
    (hg _ ⟨ht, hq⟩).differentiableAt.hasFDerivAt.comp q (hasFDerivAt_prodMk_right t q)
  have h2 : HasFDerivAt (fun u => g (t, u)) (l q) q :=
    ((hasFDerivAt_of_restrictScalars ℝ (hp q hq) rfl).sub_const (p q₀)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ball.mem_nhds hq) hgp)
  exact h1.unique h2

/-- **The generating function.** -/
theorem exists_generatingFunction {k : ℕ} {G : Coord d × Coord n → Coord n}
    {z₀ : Coord d × Coord n} (hG : AnalyticAt ℂ G z₀)
    (hsymm : ∀ᶠ z in 𝓝 z₀, ∀ a b, dotPairing n (fderiv ℂ G z (0, a)) b =
      dotPairing n (fderiv ℂ G z (0, b)) a)
    {γ : (Fin k → ℂ) → Coord d × Coord n} (hγ : AnalyticAt ℂ γ 0) (hγ0 : γ 0 = z₀)
    (hinj : Function.Injective (fderiv ℂ γ 0)) (hGγ : ∀ᶠ s in 𝓝 0, G (γ s) = 0)
    (hsub : Function.Surjective fun s => (fderiv ℂ γ 0 s).1)
    (hker : ∀ v, fderiv ℂ G z₀ v = 0 →
      v ∈ (fderiv ℂ γ 0 : (Fin k → ℂ) →ₗ[ℂ] Coord d × Coord n).range) :
    ∃ f : Coord d × Coord n → ℂ, AnalyticAt ℂ f z₀ ∧ ∀ᶠ z in 𝓝 z₀,
      coordGradient f z = G z ∧ (G z = 0 → f z = 0) := by
  obtain ⟨g, hg, hgev⟩ := exists_radial_primitive hG hsymm
  -- coordinates on the germ with the parameters first
  set A := (ContinuousLinearMap.fst ℂ (Coord d) (Coord n)).comp (fderiv ℂ γ 0) with hA
  obtain ⟨K, hK⟩ := (LinearMap.ker (A : (Fin k → ℂ) →ₗ[ℂ] Coord d)).subtype
    |>.exists_leftInverse_of_injective (LinearMap.ker (A : (Fin k → ℂ) →ₗ[ℂ] Coord d)).ker_subtype
  let M : (Fin k → ℂ) →ₗ[ℂ] Coord d × LinearMap.ker (A : (Fin k → ℂ) →ₗ[ℂ] Coord d) :=
    (A : (Fin k → ℂ) →ₗ[ℂ] Coord d).prod K
  have hMinj : Function.Injective M := (injective_iff_map_eq_zero _).2 fun s hs => by
    have h1 : A s = 0 := congrArg Prod.fst hs
    have h2 : K s = 0 := congrArg Prod.snd hs
    have h3 := LinearMap.congr_fun hK ⟨s, h1⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply, h2] at h3
    simpa [Subtype.ext_iff] using h3.symm
  have hMsurj : Function.Surjective M := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hMinj
    have h := LinearMap.finrank_range_add_finrank_ker (A : (Fin k → ℂ) →ₗ[ℂ] Coord d)
    rw [LinearMap.range_eq_top.2 hsub, finrank_top] at h
    rw [Module.finrank_prod, h]
  let i := (LinearEquiv.ofBijective M ⟨hMinj, hMsurj⟩).toContinuousLinearEquiv
  let Kc := LinearMap.toContinuousLinearMap K
  have hΦd : HasFDerivAt (fun s => ((γ s).1, Kc s)) (i : (Fin k → ℂ) →L[ℂ] _) 0 :=
    (hγ.differentiableAt.hasFDerivAt.fst.prodMk Kc.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v => rfl)
  have hgγ : ∀ᶠ s in 𝓝 0, AnalyticAt ℂ γ s ∧ G (γ s) = 0 ∧ AnalyticAt ℂ g (γ s) ∧
      (fderiv ℂ g (γ s)).comp (ContinuousLinearMap.inr ℂ _ _) = dotPairing n (G (γ s)) :=
    hγ.eventually_analyticAt.and (hGγ.and (hγ.continuousAt.tendsto.eventually (hγ0.symm ▸ hgev)))
  obtain ⟨eΦ, hΦ0, hΦs, hΦ, -, hΦsymm, -⟩ :=
    exists_biholomorphism ((analyticAt_fst.comp hγ).prod (Kc.analyticAt 0)) hΦd hgγ
  have hΦ' : ∀ s, eΦ s = ((γ s).1, Kc s) := fun s => congrFun hΦ s
  have hΦ00 : eΦ 0 = (z₀.1, 0) := by rw [hΦ', hγ0, map_zero]
  have hΦt : (z₀.1, 0) ∈ eΦ.target := hΦ00 ▸ eΦ.map_source hΦ0
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 eΦ.open_target _ hΦt
  rw [← ball_prod_same] at hball
  -- subtract the value on the germ
  let c : Coord d → Coord d × Coord n := fun t => γ (eΦ.symm (t, 0))
  have hback : eΦ.symm (z₀.1, 0) = 0 := by rw [← hΦ00, eΦ.left_inv hΦ0]
  have hc : AnalyticAt ℂ c z₀.1 :=
    hγ.comp_of_eq ((hΦsymm _ hΦt).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl) hback
  have hgc : AnalyticAt ℂ (fun z : Coord d × Coord n => g (c z.1)) z₀ :=
    hg.comp_of_eq (hc.comp analyticAt_fst) (by simp [c, hback, hγ0])
  have hf : AnalyticAt ℂ (fun z => g z - g (c z.1)) z₀ := hg.sub hgc
  set f : Coord d × Coord n → ℂ := fun z => g z - g (c z.1) with hfdef
  have hcv : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ g z ∧ AnalyticAt ℂ (fun t => g (c t)) z.1 := by
    refine hg.eventually_analyticAt.and (continuousAt_fst.tendsto.eventually ?_)
    exact (hg.comp_of_eq hc (by simp [c, hback, hγ0])).eventually_analyticAt
  have hdf : ∀ᶠ z in 𝓝 z₀, (fderiv ℂ f z).comp (ContinuousLinearMap.inr ℂ _ _) =
      dotPairing n (G z) := by
    filter_upwards [hgev, hcv] with z hz hzc
    have h := hz.1.differentiableAt.hasFDerivAt.sub
      (hzc.2.differentiableAt.hasFDerivAt.comp z hasFDerivAt_fst)
    rw [← hz.2, show fderiv ℂ f z = _ from h.fderiv]
    ext v
    simp
  -- on the germ it vanishes
  have hfγ : ∀ᶠ s in 𝓝 0, f (γ s) = 0 := by
    filter_upwards [eΦ.open_source.eventually_mem hΦ0, (eΦ.continuousAt hΦ0).preimage_mem_nhds
      ((isOpen_ball.prod isOpen_ball).mem_nhds
        (show eΦ 0 ∈ ball z₀.1 r ×ˢ ball 0 r by
          rw [hΦ00]; exact ⟨mem_ball_self hr, mem_ball_self hr⟩))] with s hs hsB
    set t := (γ s).1 with ht
    have hst : eΦ s = (t, Kc s) := hΦ' s
    have htB : t ∈ ball z₀.1 r ∧ Kc s ∈ ball 0 r := by
      have : eΦ s ∈ ball z₀.1 r ×ˢ ball 0 r := hsB
      rwa [hst] at this
    let φ : LinearMap.ker (A : (Fin k → ℂ) →ₗ[ℂ] Coord d) → ℂ :=
      fun u => g (γ (eΦ.symm (t, u)))
    have hφd : ∀ u ∈ ball (0 : LinearMap.ker (A : (Fin k → ℂ) →ₗ[ℂ] Coord d)) r,
        HasFDerivAt φ (0 : _ →L[ℂ] ℂ) u := by
      intro u hu
      have htu := hball (mk_mem_prod htB.1 hu)
      obtain ⟨hγu, hGu, hgu, hdg⟩ := hΦs (eΦ.map_target htu)
      have h2 := hγu.differentiableAt.hasFDerivAt.comp u
        ((hΦsymm _ htu).differentiableAt.hasFDerivAt.comp u (hasFDerivAt_prodMk_right t u))
      have hfst : ∀ v, ((fderiv ℂ γ (eΦ.symm (t, u))).comp ((fderiv ℂ eΦ.symm (t, u)).comp
          (ContinuousLinearMap.inr ℂ _ _)) v).1 = 0 := by
        have hev : (fun u => (γ (eΦ.symm (t, u))).1) =ᶠ[𝓝 u] fun _ => t := by
          filter_upwards [isOpen_ball.eventually_mem hu] with w hw
          have h := eΦ.right_inv (hball (mk_mem_prod htB.1 hw))
          rw [hΦ'] at h
          exact (congrArg Prod.fst h :)
        exact fun v => DFunLike.congr_fun
          (h2.fst.unique ((hasFDerivAt_const t u).congr_of_eventuallyEq hev)) v
      refine (hgu.differentiableAt.hasFDerivAt.comp u h2).congr_fderiv
        (ContinuousLinearMap.ext fun v => ?_)
      have hv : ∀ w : Coord d × Coord n, w.1 = 0 →
          fderiv ℂ g (γ (eΦ.symm (t, u))) w = 0 := fun w hw => by
        rw [show w = ((0 : Coord d), w.2) from Prod.ext hw rfl]
        have := DFunLike.congr_fun hdg w.2
        simpa [hGu] using this
      exact hv _ (hfst v)
    have hconst := isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ)
      (convex_ball (0 : LinearMap.ker (A : (Fin k → ℂ) →ₗ[ℂ] Coord d)) r).isPreconnected
      (fun u hu => (hφd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hφd u hu).fderiv) htB.2 (mem_ball_self hr)
    have hs' : eΦ.symm (t, Kc s) = s := by rw [← hst, eΦ.left_inv hs]
    simp only [φ, hs'] at hconst
    simp only [hfdef, c, hconst, ← ht, sub_self]
  obtain ⟨m, e, -, h0, he0, -, -, he, -⟩ := MorseBott.exists_morseSubmersion (h := f) hf hG
    (Λ := fun _ => dotPairing n) analyticAt_const injective_dotPairing hdf hγ hγ0 hinj hGγ hfγ
    hsub hker
  refine ⟨f, hf, ?_⟩
  filter_upwards [hdf, e.open_target.eventually_mem (he0 ▸ e.map_source h0)] with z hz hzt
  refine ⟨funext fun j => ?_, fun hGz => ?_⟩
  · rw [← dotPairing_single (G z) j, ← hz]
    rfl
  · obtain ⟨hval, hlocus⟩ := he (e.symm z) (e.map_target hzt)
    rw [e.right_inv hzt] at hval hlocus
    rw [hval, hlocus.1 hGz]
    simp

end FarTopology.SkeinFloer

end
