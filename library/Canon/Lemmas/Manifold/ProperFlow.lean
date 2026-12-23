/-
The isotopy of a field that depends on time and carries no point to infinity.
-/
import Canon.Lemmas.Manifold.TimeFlow

/-!
# The isotopy of a field without compact support

A field on a manifold that depends on time has a flow for all times if its support is compact.  It
has one, too, if a function with compact sublevel sets grows at a bounded rate along the field:
then no point runs to infinity in finite time.  The field is given on the product of the line with
the manifold, with the first component one.

## Main results

* `Manifold.exists_isotopy_of_proper_timeField`: the isotopy.
* `Manifold.isProperMap_of_abs_sub_le`: it is proper, uniformly for bounded times.
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace Manifold

section Growth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : (p : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) p} {ρ : M → ℝ} {C : ℝ}

/-- Along a curve of a field that depends on time, a function grows at most at the rate of its
derivative along the field. -/
theorem abs_sub_le_of_isMIntegralCurve {γ : ℝ → M}
    (hγ : IsMIntegralCurve (fun t => (t, γ t)) W) (hρ : MDifferentiable I 𝓘(ℝ, ℝ) ρ)
    (hC : ∀ p, |mvfderiv I ρ p.2 (W p : ℝ × E).2| ≤ C) (s t : ℝ) :
    |ρ (γ t) - ρ (γ s)| ≤ C * |t - s| := by
  have h : ∀ t, HasDerivAt (fun t => ρ (γ t))
      (mvfderiv I ρ (γ t) (W (t, γ t) : ℝ × E).2) t := fun t => by
    have h1 := (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := I) (t, γ t)).comp t (hγ t)
    have h2 : HasFDerivAt (fun t => ρ (γ t)) ((mvfderiv I ρ (γ t)).comp
        ((ContinuousLinearMap.snd ℝ ℝ E).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (W (t, γ t) : ℝ × E)))) t :=
      hasMFDerivAt_iff_hasFDerivAt.1
        (HasMFDerivAt.comp (f := γ) t (hρ (γ t)).hasMFDerivAt h1)
    refine h2.hasDerivAt.congr_deriv ?_
    change mvfderiv I ρ (γ t) ((1 : ℝ) • (W (t, γ t) : ℝ × E)).2 = _
    rw [one_smul]
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (h s).hasDerivWithinAt) (fun s _ => hC (s, γ s)) (mem_univ s) (mem_univ t)

/-- A family of maps which changes a function with compact sublevel sets at most at a constant rate
is proper, uniformly for bounded times. -/
theorem isProperMap_of_abs_sub_le [T2Space M] [LocallyCompactSpace M] {f : ℝ → M → M}
    (hf : Continuous fun p : ℝ × M => f p.1 p.2) (hρ : Continuous ρ)
    (hc : ∀ r, IsCompact (ρ ⁻¹' Iic r)) (hC : ∀ x t, |ρ (f t x) - ρ x| ≤ C * |t|) :
    IsProperMap fun p : ℝ × M => (p.1, f p.1 p.2) := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_fst.prodMk hf, fun K hK => ?_⟩
  obtain ⟨T, hT⟩ := (hK.image (continuous_abs.comp continuous_fst)).bddAbove
  obtain ⟨R, hR⟩ := (hK.image (hρ.comp continuous_snd)).bddAbove
  refine (isCompact_Icc.prod (hc (R + |C| * T)) : IsCompact (Icc (-T) T ×ˢ _)).of_isClosed_subset
    (hK.isClosed.preimage (continuous_fst.prodMk hf)) fun p hp => ?_
  have h1 : |p.1| ≤ T := hT ⟨_, hp, rfl⟩
  have h2 : ρ (f p.1 p.2) ≤ R := hR ⟨_, hp, rfl⟩
  have h3 : C * |p.1| ≤ |C| * T :=
    mul_le_mul (le_abs_self C) h1 (abs_nonneg _) (abs_nonneg _)
  exact ⟨abs_le.1 h1, show ρ p.2 ≤ _ by linarith [(abs_le.1 (hC p.2 p.1)).1]⟩

end Growth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {W : (p : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) p} {ρ : M → ℝ} {C : ℝ}

/-- The isotopy of the field cut off above a level: below the level its lines are lines of the
field. -/
theorem exists_isotopy_below_level
    (hW : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
      fun p => (⟨p, W p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M)))
    (h1 : ∀ p, (W p : ℝ × E).1 = 1) (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hc : ∀ r, IsCompact (ρ ⁻¹' Iic r))
    (hC : ∀ p, |mvfderiv I ρ p.2 (W p : ℝ × E).2| ≤ C) (r : ℝ) :
    ∃ ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, (∀ x, ψ 0 x = x) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => ψ p.1 p.2) ∧
      (∀ x t, |ρ (ψ t x) - ρ x| ≤ C * |t|) ∧
      (∀ x, (∀ t, (W (t, x) : ℝ × E).2 = 0) → ∀ t, ψ t x = x) ∧
      ∀ x T, ρ x + C * T ≤ r → IsMIntegralCurveOn (fun t => (t, ψ t x)) W (Ioo (-T) T) := by
  let θ : M → ℝ := fun x => Real.smoothTransition (r + 1 - ρ x)
  have hθ : ContMDiff I 𝓘(ℝ, ℝ) ∞ θ :=
    Real.smoothTransition.contDiff.contMDiff.comp (contMDiff_const.sub hρ)
  have hθ0 : ∀ x, 0 ≤ θ x := fun x => Real.smoothTransition.nonneg _
  have hθ1 : ∀ x, θ x ≤ 1 := fun x => Real.smoothTransition.le_one _
  let X : (p : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) p := fun p =>
    ((1 : ℝ), θ p.2 • (W p : ℝ × E).2)
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
      fun p => (⟨p, X p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M)) := by
    have h := ((hθ.comp contMDiff_snd).smul_section hW).add_section
      ((contMDiff_const (c := (1 : ℝ)).sub (hθ.comp contMDiff_snd)).smul_section
        contMDiff_timeField)
    refine h.congr fun p => congrArg (Bundle.TotalSpace.mk' (ℝ × E) p) (Prod.ext ?_ ?_)
    · change 1 = θ p.2 * (W p : ℝ × E).1 + (1 - θ p.2) * 1
      rw [h1]
      ring
    · change _ = θ p.2 • (W p : ℝ × E).2 + (1 - θ p.2) • (0 : E)
      rw [smul_zero, add_zero]
  have hXC : ∀ p, |mvfderiv I ρ p.2 (X p : ℝ × E).2| ≤ C := fun p => by
    have h : ∀ v : TangentSpace I p.2, |mvfderiv I ρ p.2 (θ p.2 • v)| ≤ |mvfderiv I ρ p.2 v| :=
      fun v => by
        rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (hθ0 _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (hθ1 _)
    exact (h _).trans (hC p)
  obtain ⟨ψ, ⟨hψ, hψ0, -⟩, hψX, hψf⟩ := exists_isotopy_of_timeField hX (fun _ => rfl) (hc (r + 1))
    fun p hp => by
      have h : r + 1 < ρ p.2 := not_le.1 hp
      change θ p.2 • (W p : ℝ × E).2 = 0
      rw [show θ p.2 = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  have hψ0' : ∀ x, ψ 0 x = x := fun x => by rw [hψ0]; rfl
  have hψC : ∀ x t, |ρ (ψ t x) - ρ x| ≤ C * |t| := fun x t => by
    have h := abs_sub_le_of_isMIntegralCurve (hψX x) (hρ.mdifferentiable (by simp)) hXC 0 t
    rwa [hψ0', sub_zero] at h
  refine ⟨ψ, hψ0', hψ, hψC, fun x hx => hψf x fun t => (congrArg (θ x • ·) (hx t)).trans
    (smul_zero _), fun x T hT t ht => ?_⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (0, x))
  have h2 : θ (ψ t x) = 1 := Real.smoothTransition.one_of_one_le (by
    have h3 := mul_le_mul_of_nonneg_left (abs_lt.2 ht).le hC0
    linarith [(abs_le.1 (hψC x t)).2])
  refine (hψX x t).hasMFDerivWithinAt.congr_mfderiv ?_
  refine congrArg (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)) (Prod.ext (h1 _).symm ?_)
  change θ (ψ t x) • (W (t, ψ t x) : ℝ × E).2 = _
  rw [h2, one_smul]

/-- **The isotopy of a field that depends on time** along which a function with compact sublevel
sets grows at most at a constant rate. -/
theorem exists_isotopy_of_proper_timeField
    (hW : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
      fun p => (⟨p, W p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M)))
    (h1 : ∀ p, (W p : ℝ × E).1 = 1) (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hc : ∀ r, IsCompact (ρ ⁻¹' Iic r))
    (hC : ∀ p, |mvfderiv I ρ p.2 (W p : ℝ × E).2| ≤ C) :
    ∃ ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, ψ 0 = Diffeomorph.refl I M ∞ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => ψ p.1 p.2) ∧
      (∀ x, IsMIntegralCurve (fun t => (t, ψ t x)) W) ∧
      (∀ x t, |ρ (ψ t x) - ρ x| ≤ C * |t|) ∧
      ∀ x, (∀ t, (W (t, x) : ℝ × E).2 = 0) → ∀ t, ψ t x = x := by
  choose φ hφ0 hφ hφC hφf hφW using exists_isotopy_below_level hW h1 hρ hc hC
  have hC0 : ∀ _ : M, 0 ≤ C := fun x => (abs_nonneg _).trans (hC (0, x))
  have hmem : ∀ t : ℝ, t ∈ Ioo (-(|t| + 1)) (|t| + 1) := fun t =>
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  -- below the level all these isotopies agree
  let f : ℝ → M → M := fun t x => φ (ρ x + C * (|t| + 1)) t x
  have hf : ∀ {r t x}, ρ x + C * (|t| + 1) ≤ r → φ r t x = f t x := fun {r t x} hr =>
    congrArg Prod.snd (isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0)
      ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩ (hW.of_le (by simp))
      (hφW r x _ hr) (hφW _ x _ le_rfl) (by simp [hφ0]) (hmem t))
  have hleft : ∀ {r t x}, ρ (f t x) + C * (2 * |t| + 1) ≤ r → (φ r t).symm (f t x) = x :=
    fun {r t x} hr => by
      have h := (abs_le.1 (hφC (ρ x + C * (|t| + 1)) x t)).1
      rw [← hf (r := r) (by linarith), Diffeomorph.symm_apply_apply]
  have hright : ∀ {r t y}, ρ y + C * (2 * |t| + 1) ≤ r → f t ((φ r t).symm y) = y :=
    fun {r t y} hr => by
      have h := (abs_le.1 (hφC r ((φ r t).symm y) t)).1
      rw [Diffeomorph.apply_symm_apply] at h
      rw [← hf (r := r) (by linarith), Diffeomorph.apply_symm_apply]
  let g : ℝ → M → M := fun t y => (φ (ρ y + C * (2 * |t| + 1)) t).symm y
  have hg : ∀ {r t y}, ρ y + C * (2 * |t| + 1) ≤ r → (φ r t).symm y = g t y :=
    fun {r t y} hr => by
      have h : f t (g t y) = y := hright le_rfl
      have h2 := hleft (r := r) (t := t) (x := g t y) (by rwa [h])
      rwa [h] at h2
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => f p.1 p.2 := fun p => by
    refine (hφ (ρ p.2 + C * (|p.1| + 1) + 1) p).congr_of_eventuallyEq ?_
    have h : Continuous fun p : ℝ × M => ρ p.2 + C * (|p.1| + 1) := by
      have := hρ.continuous
      fun_prop
    filter_upwards [h.continuousAt.eventually_lt_const (lt_add_one _)] with q hq
    exact (hf hq.le).symm
  let ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M := fun t =>
    { toFun := f t
      invFun := g t
      left_inv := fun x => hleft le_rfl
      right_inv := fun y => hright le_rfl
      contMDiff_toFun := hsm.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := fun y => by
        refine ((φ (ρ y + C * (2 * |t| + 1) + 1) t).symm.contMDiff y).congr_of_eventuallyEq ?_
        filter_upwards [hρ.continuous.continuousAt.eventually_lt_const (lt_add_one _)] with z hz
        exact (hg (by linarith)).symm }
  refine ⟨ψ, Diffeomorph.ext fun x => hφ0 _ x, hsm, fun x t => ?_, fun x t => hφC _ x t,
    fun x hx t => hφf _ x hx t⟩
  have h := (hφW (ρ x + C * (|t| + 1 + 1)) x _ le_rfl t
    ⟨by linarith [(hmem t).1], by linarith [(hmem t).2]⟩).hasMFDerivAt
      (Ioo_mem_nhds (by linarith [(hmem t).1]) (by linarith [(hmem t).2]))
  have hev : ∀ᶠ s in 𝓝 t, φ (ρ x + C * (|t| + 1 + 1)) s x = f s x := by
    filter_upwards [Ioo_mem_nhds (hmem t).1 (hmem t).2] with s hs
    refine hf (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (hC0 x)) _)
    linarith [abs_lt.2 hs]
  exact (h.congr_of_eventuallyEq (hev.mono fun s hs => congrArg (Prod.mk s) hs.symm)).congr_mfderiv
    (congrArg (fun y => (1 : ℝ →L[ℝ] ℝ).smulRight (W (t, y) : ℝ × E)) hev.self_of_nhds)

end Manifold
