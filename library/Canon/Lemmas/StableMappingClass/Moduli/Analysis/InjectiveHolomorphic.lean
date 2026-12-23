/-
An injective holomorphic map between spaces of one dimension has invertible derivative.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.LinearAlgebra.Determinant

/-!
# Injective holomorphic maps

By induction on the dimension: at a point where the derivative `A` is not zero, the map sends the
level hypersurface of a functional `ψ` with `ψ ∘ A ≠ 0` injectively into a hyperplane, so that `A`
is injective.  Hence the derivative is zero wherever its determinant `J` is.  An iterated
directional derivative of `J` cuts out, near one of the zeros, a hypersurface that by the maximum
principle consists of zeros only; the map would be constant on it.

## Main results

* `StableMappingClass.Moduli.bijective_fderiv_of_injOn`: the derivative of an injective
  holomorphic map on an open set is bijective.
-/

open Set Filter Topology Metric

noncomputable section

namespace StableMappingClass.Moduli

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- The zero set of a function with nonzero derivative near a zero `q`: a graph over the kernel of
the derivative, met at most once by each line in a direction `v` that leaves the kernel. -/
theorem exists_levelChart {W : Set E} (hW : IsOpen W) {h : E → ℂ} (hh : DifferentiableOn ℂ h W)
    {q : E} (hq : q ∈ W) (h0 : h q = 0) {L : E →L[ℂ] ℂ} (hL : fderiv ℂ h q = L) {v : E}
    (hv : L v ≠ 0) :
    ∃ σ : LinearMap.ker (L : E →ₗ[ℂ] ℂ) → E, σ 0 = q ∧
      HasFDerivAt σ (LinearMap.ker (L : E →ₗ[ℂ] ℂ)).subtypeL 0 ∧
      (∀ᶠ k in 𝓝 0, DifferentiableAt ℂ σ k ∧ σ k ∈ W ∧ h (σ k) = 0) ∧
      (∃ S ∈ 𝓝 (0 : LinearMap.ker (L : E →ₗ[ℂ] ℂ)), InjOn σ S) ∧
      ∃ O ∈ 𝓝 q, ∀ (z : E) (t : ℂ), z ∈ O → z + t • v ∈ O → h z = 0 → h (z + t • v) = 0 →
        t = 0 := by
  have := FiniteDimensional.complete ℂ E
  let Φ : E → E := fun z => z + ((L v)⁻¹ * (h z - L (z - q))) • v
  have hhq : ContDiffAt ℂ 1 h q :=
    ((contDiffOn_of_differentiableOn hW hh).contDiffAt (hW.mem_nhds hq)).of_le
      (by exact_mod_cast le_top)
  have hΦd : ContDiffAt ℂ 1 Φ q :=
    contDiffAt_id.add ((contDiffAt_const.mul
      (hhq.sub ((L.contDiff.contDiffAt).comp q (contDiffAt_id.sub contDiffAt_const)))).smul
      contDiffAt_const)
  have hΦ' : HasFDerivAt Φ ((ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E)) q := by
    have h1 : HasFDerivAt (fun z => h z - L (z - q)) (L - L.comp (ContinuousLinearMap.id ℂ E)) q :=
      (hL ▸ (hh.differentiableAt (hW.mem_nhds hq)).hasFDerivAt).sub
        (L.hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const q))
    refine ((hasFDerivAt_id q).add ((h1.const_mul (L v)⁻¹).smul_const v)).congr_fderiv ?_
    ext z
    simp
  set P := hΦd.toOpenPartialHomeomorph Φ hΦ' one_ne_zero with hP
  have hPcoe : (P : E → E) = Φ := hΦd.toOpenPartialHomeomorph_coe hΦ' one_ne_zero
  have hqs : q ∈ P.source := hΦd.mem_toOpenPartialHomeomorph_source hΦ' one_ne_zero
  have hΦq : Φ q = q := by simp [Φ, h0]
  let σ : LinearMap.ker (L : E →ₗ[ℂ] ℂ) → E := fun k => P.symm (q + k)
  have hqt : q ∈ P.target := by simpa [hPcoe, hΦq] using P.map_source hqs
  have hsq : P.symm q = q := by
    have := P.left_inv hqs
    rwa [hPcoe, hΦq] at this
  have hcd : ContDiffAt ℂ 1 P.symm q := by
    have := hΦd.to_localInverse hΦ' one_ne_zero
    rwa [hΦq] at this
  have hσ' : HasFDerivAt σ (LinearMap.ker (L : E →ₗ[ℂ] ℂ)).subtypeL 0 := by
    have h1 : HasFDerivAt P.symm ((ContinuousLinearEquiv.refl ℂ E).symm : E →L[ℂ] E) q :=
      P.hasFDerivAt_symm hqt (by rw [hsq, hPcoe]; exact hΦ')
    have h2 : HasFDerivAt (fun k : LinearMap.ker (L : E →ₗ[ℂ] ℂ) => q + (k : E))
        (LinearMap.ker (L : E →ₗ[ℂ] ℂ)).subtypeL 0 :=
      (LinearMap.ker (L : E →ₗ[ℂ] ℂ)).subtypeL.hasFDerivAt.const_add q
    have h3 := HasFDerivAt.comp 0 (g := P.symm) (by simpa using h1) h2
    exact h3
  have htend : Tendsto (fun k : LinearMap.ker (L : E →ₗ[ℂ] ℂ) => q + (k : E)) (𝓝 0) (𝓝 q) :=
    (continuous_const.add continuous_subtype_val).tendsto' _ _ (by simp)
  have hσq : σ 0 = q := by simp [σ, hsq]
  refine ⟨σ, hσq, hσ', ?_, ⟨_, htend.eventually (P.open_target.mem_nhds hqt), ?_⟩,
    P.source, P.open_source.mem_nhds hqs, ?_⟩
  · have hWσ : ∀ᶠ k in 𝓝 0, σ k ∈ W := by
      refine hσ'.continuousAt.eventually ?_
      rw [hσq]
      exact hW.mem_nhds hq
    filter_upwards [htend.eventually (P.open_target.mem_nhds hqt),
      htend.eventually (hcd.eventually (by decide)), hWσ] with k hk hd hkW
    refine ⟨(hd.differentiableAt (by decide)).comp k
      (((LinearMap.ker (L : E →ₗ[ℂ] ℂ)).subtypeL.differentiableAt).const_add q), hkW, ?_⟩
    have e := P.right_inv hk
    rw [hPcoe] at e
    have e' := congrArg (fun z => L (z - q)) e
    have hk0 : L (k : E) = 0 := k.2
    simp only [Φ, map_sub, map_add, map_smul, smul_eq_mul, add_sub_cancel_left, hk0] at e'
    have e'' : L (σ k) - L q + (h (σ k) - (L (σ k) - L q)) = 0 := by
      rw [mul_assoc, mul_comm (h _ - _), ← mul_assoc, inv_mul_cancel₀ hv, one_mul] at e'
      linear_combination e'
    linear_combination e''
  · intro k hk k' hk' he
    have := congrArg P he
    rw [P.right_inv hk, P.right_inv hk'] at this
    exact Subtype.ext (add_left_cancel this)
  · intro z t hz hzt h1 h2
    have e : Φ (z + t • v) = Φ z := by
      simp only [Φ, h1, h2, map_sub, map_add, map_smul, smul_eq_mul]
      rw [add_assoc, ← add_smul]
      congr 2
      field_simp
      ring
    have := P.injOn hzt hz (by rw [hPcoe]; exact e)
    simpa [smul_eq_zero, show v ≠ 0 from fun hv0 => hv (by simp [hv0])] using this

/-- If the derivative along the direction `v` of every iterated derivative along `v` of `J`
vanishes at `p`, then `J` is constant on a segment through `p` in that direction. -/
theorem eq_zero_on_line {W : Set E} (hW : IsOpen W) {J : E → ℂ} (hJ : DifferentiableOn ℂ J W)
    {p : E} {r : ℝ} (hr : ball p r ⊆ W) {v : E} (hv : ‖v‖ < r)
    (h : ∀ n : ℕ, ((fun g => fun x => fderiv ℂ g x v)^[n] J) p = 0) : J (p + v) = 0 := by
  set D : (E → ℂ) → E → ℂ := fun g => fun x => fderiv ℂ g x v
  have hD : ∀ n, DifferentiableOn ℂ (D^[n] J) W := by
    intro n
    induction n with
    | zero => exact hJ
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact differentiableOn_fderiv_apply hW ih v
  have hr0 : 0 < r := (norm_nonneg v).trans_lt hv
  let T : Set ℂ := (fun t : ℂ => p + t • v) ⁻¹' ball p r
  have hT : IsOpen T := isOpen_ball.preimage (by fun_prop)
  have hiter : ∀ n, ∀ t ∈ T, iteratedDeriv n (fun t : ℂ => J (p + t • v)) t =
      D^[n] J (p + t • v) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro t ht
      rw [iteratedDeriv_succ,
        (Filter.eventuallyEq_of_mem (hT.mem_nhds ht) fun s hs => ih s hs).deriv_eq,
        Function.iterate_succ_apply']
      have hl : HasDerivAt (fun t : ℂ => p + t • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add p
      exact (((hD n).differentiableAt (hW.mem_nhds (hr ht))).hasFDerivAt.comp_hasDerivAt t hl).deriv
  have hmaps : MapsTo (fun t : ℂ => p + t • v) (closedBall 0 1) (ball p r) := fun t ht => by
    rw [mem_closedBall_zero_iff] at ht
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
    nlinarith [norm_nonneg v]
  obtain ⟨ε, hε, hεT⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hT hmaps
  have hR : ball (0 : ℂ) (ε + 1) ⊆ T := by
    refine Subset.trans ?_ hεT
    rw [cthickening_closedBall hε.le zero_le_one]
    exact ball_subset_closedBall
  have hd : DifferentiableOn ℂ (fun t : ℂ => J (p + t • v)) (ball 0 (ε + 1)) :=
    hJ.comp (by fun_prop) fun t ht => hr (hR ht)
  have hsum := Complex.hasSum_taylorSeries_on_ball hd (z := 1) (by simpa using hε)
  have hz : ∀ n, iteratedDeriv n (fun t : ℂ => J (p + t • v)) 0 = 0 := fun n => by
    rw [hiter n 0 (by simp [T, hr0])]
    simpa using h n
  simp only [hz, smul_zero, one_smul] at hsum
  exact hsum.unique hasSum_zero

omit [FiniteDimensional ℂ E] in
/-- Points of a hypersurface near a zero `q` of `J` are zeros, if each line in the direction `v`
meets the hypersurface once and meets the zeros of `J` inside it. -/
theorem eventually_eq_zero_of_line {W O : Set E} (hW : IsOpen W) {J h : E → ℂ}
    (hJ : DifferentiableOn ℂ J W) {q : E} (hq : q ∈ W) (hO : O ∈ 𝓝 q) (hJq : J q = 0) {v : E}
    (hsub : ∀ z ∈ W, J z = 0 → h z = 0)
    (honce : ∀ (z : E) (t : ℂ), z ∈ O → z + t • v ∈ O → h z = 0 → h (z + t • v) = 0 → t = 0) :
    ∀ᶠ z in 𝓝 q, h z = 0 → J z = 0 := by
  have hc : Continuous fun x : E × ℂ => x.1 + x.2 • v := by fun_prop
  have hev : ∀ᶠ x : E × ℂ in 𝓝 (q, 0), x.1 + x.2 • v ∈ W ∩ interior O := by
    refine hc.continuousAt.eventually ?_
    simpa using inter_mem (hW.mem_nhds hq) (interior_mem_nhds.2 hO)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨ρ, hρ, hρB⟩ := nhds_basis_closedBall.mem_iff.1 hB
  have hmem : ∀ {z t}, z ∈ A → t ∈ closedBall (0 : ℂ) ρ → z + t • v ∈ W ∩ interior O :=
    fun hz ht => hAB (Set.mk_mem_prod hz (hρB ht))
  have hz0 : ∀ {z}, z ∈ A → z ∈ W ∩ interior O := fun hz => by
    simpa using hmem hz (mem_closedBall_self hρ.le)
  have hsphere : ∀ t ∈ sphere (0 : ℂ) ρ, J (q + t • v) ≠ 0 := by
    intro t ht hJt
    have hqA : q ∈ A := mem_of_mem_nhds hA
    have := honce q t (interior_subset (hz0 hqA).2)
      (interior_subset (hmem hqA (sphere_subset_closedBall ht)).2) (hsub q hq hJq)
      (hsub _ (hmem hqA (sphere_subset_closedBall ht)).1 hJt)
    simp [this, hρ.ne] at ht
  obtain ⟨m, hm, hmb⟩ : ∃ m > 0, ∀ t ∈ sphere (0 : ℂ) ρ, m < ‖J (q + t • v)‖ := by
    have hcs : ContinuousOn (fun t : ℂ => ‖J (q + t • v)‖) (sphere 0 ρ) :=
      (hJ.continuousOn.comp (by fun_prop)
        fun t ht => (hmem (mem_of_mem_nhds hA) (sphere_subset_closedBall ht)).1).norm
    obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 hρ.le) hcs
    refine ⟨‖J (q + t₀ • v)‖ / 2, half_pos (norm_pos_iff.2 (hsphere t₀ ht₀)), fun t ht => ?_⟩
    exact (half_lt_self (norm_pos_iff.2 (hsphere t₀ ht₀))).trans_le (hmin ht)
  have hev₁ : ∀ᶠ z in 𝓝 q, ∀ t ∈ sphere (0 : ℂ) ρ, m < ‖J (z + t • v)‖ := by
    refine (isCompact_sphere (0 : ℂ) ρ).eventually_forall_of_forall_eventually fun t ht => ?_
    have hcx : ContinuousAt (fun x : E × ℂ => ‖J (x.1 + x.2 • v)‖) (q, t) :=
      ((hJ.continuousOn.continuousAt (hW.mem_nhds (hmem (mem_of_mem_nhds hA)
        (sphere_subset_closedBall ht)).1)).comp_of_eq hc.continuousAt rfl).norm
    exact hcx.eventually (lt_mem_nhds (hmb t ht))
  have hev₂ : ∀ᶠ z in 𝓝 q, ‖J z‖ < m := by
    have hcq : ContinuousAt (fun z => ‖J z‖) q :=
      (hJ.continuousOn.continuousAt (hW.mem_nhds hq)).norm
    exact hcq.eventually (gt_mem_nhds (by simpa [hJq] using hm))
  filter_upwards [hA, hev₁, hev₂] with z hz h₁ h₂ hh
  by_contra hJz
  have hne : ∀ t ∈ closedBall (0 : ℂ) ρ, J (z + t • v) ≠ 0 := fun t ht hJt => by
    have := honce z t (interior_subset (hz0 hz).2) (interior_subset (hmem hz ht).2) hh
      (hsub _ (hmem hz ht).1 hJt)
    exact hJz (by simpa [this] using hJt)
  have hd : DifferentiableOn ℂ (fun t : ℂ => (J (z + t • v))⁻¹) (closedBall 0 ρ) :=
    (hJ.comp (by fun_prop) fun t ht => (hmem hz ht).1).inv hne
  have hle : ‖(J (z + (0 : ℂ) • v))⁻¹‖ ≤ m⁻¹ :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hd.diffContOnCl_ball subset_rfl)
      (fun t ht => by
        rw [frontier_ball 0 hρ.ne'] at ht
        rw [norm_inv]
        exact inv_anti₀ hm (h₁ t ht).le)
      (subset_closure (mem_ball_self hρ))
  simp only [zero_smul, add_zero, norm_inv] at hle
  exact absurd ((inv_le_inv₀ (norm_pos_iff.2 hJz) hm).1 hle) (not_le.2 h₂)

/-- The step of the induction: below a dimension for which the theorem holds, a derivative is
bijective or zero. -/
theorem bijective_or_eq_zero {n : ℕ}
    (hE : Module.finrank ℂ E = n + 1) (hF : Module.finrank ℂ F = n + 1)
    (ih : ∀ (E' F' : Type) [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
      [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F'],
      Module.finrank ℂ E' = n → Module.finrank ℂ F' = n → ∀ (g : E' → F') (U' : Set E'),
      IsOpen U' → DifferentiableOn ℂ g U' → InjOn g U' → ∀ x ∈ U',
      Function.Bijective (fderiv ℂ g x))
    {f : E → F} {U : Set E} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    {p : E} (hp : p ∈ U) : Function.Bijective (fderiv ℂ f p) ∨ fderiv ℂ f p = 0 := by
  rcases eq_or_ne (fderiv ℂ f p) 0 with hA0 | hA0
  · exact Or.inr hA0
  refine Or.inl ?_
  set A := fderiv ℂ f p with hA
  obtain ⟨v, hv⟩ : ∃ v, A v ≠ 0 := by
    by_contra! h
    exact hA0 (ContinuousLinearMap.ext h)
  obtain ⟨ψ₀, hψ₀⟩ : ∃ ψ : Module.Dual ℂ F, ψ (A v) ≠ 0 :=
    not_forall.1 fun h => hv ((Module.forall_dual_apply_eq_zero_iff ℂ (A v)).1 h)
  set ψ : F →L[ℂ] ℂ := LinearMap.toContinuousLinearMap ψ₀
  have hψv : ψ (A v) ≠ 0 := hψ₀
  have hh : DifferentiableOn ℂ (fun z => ψ (f z) - ψ (f p)) U :=
    (ψ.differentiable.comp_differentiableOn hf).sub_const _
  have hLeq : fderiv ℂ (fun z => ψ (f z) - ψ (f p)) p = ψ.comp A :=
    ((ψ.hasFDerivAt.comp p (hf.differentiableAt (hU.mem_nhds hp)).hasFDerivAt).sub_const
      _).fderiv
  obtain ⟨σ, hσ0, hσ', hev, ⟨S, hS, hSinj⟩, -⟩ :=
    exists_levelChart hU hh hp (by simp) hLeq (v := v) hψv
  let K := LinearMap.ker (ψ.comp A : E →ₗ[ℂ] ℂ)
  let M := LinearMap.ker (ψ : F →ₗ[ℂ] ℂ)
  obtain ⟨P₀, hP₀⟩ := LinearMap.exists_leftInverse_of_injective M.subtype (Submodule.ker_subtype M)
  set P : F →L[ℂ] M := LinearMap.toContinuousLinearMap P₀
  have hPM : ∀ y, ψ y = 0 → (P y : F) = y := fun y hy => by
    have := congrArg (fun l => ((l ⟨y, hy⟩ : M) : F)) hP₀
    simpa [P] using this
  have hKn : Module.finrank ℂ K = n := by
    have : Module.finrank ℂ K + 1 = Module.finrank ℂ E :=
      Module.Dual.finrank_ker_add_one_of_ne_zero fun h => hψv (LinearMap.congr_fun h v)
    rw [hE] at this
    omega
  have hMn : Module.finrank ℂ M = n := by
    have : Module.finrank ℂ M + 1 = Module.finrank ℂ F :=
      Module.Dual.finrank_ker_add_one_of_ne_zero fun h => hψv (LinearMap.congr_fun h (A v))
    rw [hF] at this
    omega
  obtain ⟨U', hU'sub, hU'open, hU'0⟩ := _root_.mem_nhds_iff.1 (inter_mem hev hS)
  let g : K → M := fun k => P (f (σ k) - f p)
  have hgd : DifferentiableOn ℂ g U' := fun k hk =>
    ((P.differentiableAt.comp k ((((hf.differentiableAt (hU.mem_nhds (hU'sub hk).1.2.1))).comp k
      (hU'sub hk).1.1).sub_const (f p)))).differentiableWithinAt
  have hg_inj : InjOn g U' := by
    intro k hk k' hk' he
    have hval : ∀ {k}, k ∈ U' → ψ (f (σ k) - f p) = 0 := fun hk => by
      simpa [map_sub] using (hU'sub hk).1.2.2
    have := congrArg Subtype.val he
    simp only [g] at this
    rw [hPM _ (hval hk), hPM _ (hval hk')] at this
    exact hSinj (hU'sub hk).2 (hU'sub hk').2
      (hinj (hU'sub hk).1.2.1 (hU'sub hk').1.2.1 (sub_left_inj.1 this))
  have hbij := ih K M hKn hMn g U' hU'open hgd hg_inj 0 hU'0
  have hg' : HasFDerivAt g (P.comp (A.comp K.subtypeL)) 0 := by
    have h1 : HasFDerivAt f A (σ 0) := by
      rw [hσ0]
      exact (hf.differentiableAt (hU.mem_nhds hp)).hasFDerivAt
    exact P.hasFDerivAt.comp 0 ((h1.comp 0 hσ').sub_const (f p))
  rw [hg'.fderiv] at hbij
  have hinjA : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun w hw => ?_
    have hwK : w ∈ K := by simp [K, hw]
    have : (⟨w, hwK⟩ : K) = 0 := hbij.1 (by simp [hw])
    simpa using this
  exact ⟨hinjA, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hE.trans hF.symm)
    (f := (A : E →ₗ[ℂ] F))).1 hinjA⟩

/-- **The derivative of an injective holomorphic map between spaces of one dimension is
bijective.** -/
theorem bijective_fderiv_of_injOn {f : E → F} {U : Set E}
    (hd : Module.finrank ℂ E = Module.finrank ℂ F) (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) {x : E} (hx : x ∈ U) :
    Function.Bijective (fderiv ℂ f x) := by
  suffices ∀ (n : ℕ) (E' F' : Type) [NormedAddCommGroup E'] [NormedSpace ℂ E']
      [FiniteDimensional ℂ E'] [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F'],
      Module.finrank ℂ E' = n → Module.finrank ℂ F' = n → ∀ (g : E' → F') (U' : Set E'),
      IsOpen U' → DifferentiableOn ℂ g U' → InjOn g U' → ∀ x ∈ U',
      Function.Bijective (fderiv ℂ g x) from this _ E F rfl hd.symm f U hU hf hinj x hx
  clear! E F
  intro n
  induction n with
  | zero =>
    intro E F _ _ _ _ _ _ hE hF g U _ _ _ x _
    have := Module.finrank_zero_iff.1 hE
    have := Module.finrank_zero_iff.1 hF
    exact ⟨Function.injective_of_subsingleton _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    intro E F _ _ _ _ _ _ hE hF f U hU hf hinj p hp
    have halt : ∀ z ∈ U, Function.Bijective (fderiv ℂ f z) ∨ fderiv ℂ f z = 0 := fun z hz =>
      bijective_or_eq_zero hE hF ih hU hf hinj hz
    refine (halt p hp).resolve_right fun h0 => ?_
    obtain ⟨w, hw⟩ : ∃ w : E, w ≠ 0 := by
      have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
      exact exists_ne 0
    rcases n with - | n
    · obtain ⟨ψ₀, hψ₀⟩ : ∃ ψ : F →ₗ[ℂ] ℂ, Function.Injective ψ :=
        ⟨(LinearEquiv.ofFinrankEq F ℂ (by simp [hF])).toLinearMap, LinearEquiv.injective _⟩
      set ψ : F →L[ℂ] ℂ := LinearMap.toContinuousLinearMap ψ₀
      let φ : ℂ → ℂ := fun t => ψ (f (p + t • w))
      have hT : IsOpen ((fun t : ℂ => p + t • w) ⁻¹' U) := hU.preimage (by fun_prop)
      have hφ : DifferentiableOn ℂ φ ((fun t : ℂ => p + t • w) ⁻¹' U) :=
        ψ.differentiable.comp_differentiableOn (hf.comp (by fun_prop) fun _ h => h)
      refine deriv_ne_zero_of_injOn hT hφ (fun t ht t' ht' he => ?_)
        (show (0 : ℂ) ∈ (fun t : ℂ => p + t • w) ⁻¹' U by simpa using hp) ?_
      · exact smul_left_injective ℂ hw (add_left_cancel (hinj ht ht' (hψ₀ he)))
      · have hl : HasDerivAt (fun t : ℂ => p + t • w) w 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add p
        have h1 : HasFDerivAt f (0 : E →L[ℂ] F) (p + (0 : ℂ) • w) := by
          simpa [h0] using (hf.differentiableAt (hU.mem_nhds hp)).hasFDerivAt
        simpa using! (ψ.hasFDerivAt.comp_hasDerivAt (0 : ℂ) (h1.comp_hasDerivAt (0 : ℂ) hl)).deriv
    obtain ⟨bE⟩ : Nonempty (Module.Basis (Fin (n + 2)) ℂ E) := ⟨Module.finBasisOfFinrankEq ℂ E hE⟩
    obtain ⟨bF⟩ : Nonempty (Module.Basis (Fin (n + 2)) ℂ F) := ⟨Module.finBasisOfFinrankEq ℂ F hF⟩
    let J : E → ℂ := fun z => (LinearMap.toMatrix bE bF (fderiv ℂ f z : E →ₗ[ℂ] F)).det
    have hJd : DifferentiableOn ℂ J U := by
      simp only [J, Matrix.det_apply', LinearMap.toMatrix_apply]
      refine DifferentiableOn.fun_sum fun τ _ => DifferentiableOn.const_mul ?_ _
      intro z hz
      refine (HasFDerivWithinAt.finsetProd fun i _ => DifferentiableWithinAt.hasFDerivWithinAt
        ?_).differentiableWithinAt
      exact ((LinearMap.toContinuousLinearMap (bF.coord (τ i))).differentiable.comp_differentiableOn
        (differentiableOn_fderiv_apply hU hf (bE i))) z hz
    have hJ0 : ∀ z ∈ U, J z = 0 → fderiv ℂ f z = 0 := by
      intro z hz hJz
      refine (halt z hz).resolve_left fun hb => ?_
      have := LinearEquiv.isUnit_det (LinearEquiv.ofBijective (fderiv ℂ f z : E →ₗ[ℂ] F) hb) bE bF
      exact this.ne_zero hJz
    have hJp : J p = 0 := by simp [J, h0]
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU p hp
    obtain ⟨z₀, hz₀, hJz₀⟩ : ∃ z ∈ ball p R, J z ≠ 0 := by
      by_contra! hall
      set t : ℂ := ((R / 2 / ‖w‖ : ℝ) : ℂ) with ht
      have hy : p + t • w ∈ ball p R := by
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, ht, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)]
        linarith
      have hc := (convex_ball p R).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (hf.mono hRU)
        (fun z hz => by
          rw [fderivWithin_of_isOpen isOpen_ball hz]
          exact hJ0 z (hRU hz) (hall z hz))
        hy (mem_ball_self hR)
      have h' := hinj (hRU hy) hp hc
      simp only [add_eq_left, smul_eq_zero, hw, or_false, ht, Complex.ofReal_eq_zero] at h'
      have : 0 < R / 2 / ‖w‖ := by positivity
      linarith
    set v := z₀ - p with hv
    set D : (E → ℂ) → E → ℂ := fun g => fun z => fderiv ℂ g z v with hD
    obtain ⟨m, hmZ, q, hqU, hqJ, hmq⟩ : ∃ m, (∀ z ∈ U, J z = 0 → D^[m] J z = 0) ∧
        ∃ q ∈ U, J q = 0 ∧ D^[m + 1] J q ≠ 0 := by
      by_contra! hno
      have hall : ∀ m, ∀ z ∈ U, J z = 0 → D^[m] J z = 0 := by
        intro m
        induction m with
        | zero => exact fun z _ h => h
        | succ m ih => exact hno m ih
      refine hJz₀ ?_
      have := eq_zero_on_line hU hJd hRU (v := v)
        (by simpa [hv, ← dist_eq_norm] using mem_ball.1 hz₀)
        fun m => hall m p hp hJp
      simpa [hv] using this
    set h := D^[m] J
    have hh : DifferentiableOn ℂ h U := by
      simp only [h]
      clear hmZ hmq h
      induction m with
      | zero => exact hJd
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact differentiableOn_fderiv_apply hU ih v
    rw [Function.iterate_succ_apply'] at hmq
    obtain ⟨σ, hσ0, -, hev, ⟨S, hS, hSinj⟩, O, hO, honce⟩ :=
      exists_levelChart hU hh hqU (hmZ q hqU hqJ) rfl hmq
    have hσc : ContinuousAt σ 0 := hev.self_of_nhds.1.continuousAt
    have hzero : ∀ᶠ k in 𝓝 0, h (σ k) = 0 → J (σ k) = 0 := by
      refine Tendsto.eventually (p := fun z => h z = 0 → J z = 0) hσc ?_
      rw [hσ0]
      exact eventually_eq_zero_of_line hU hJd hqU hO hqJ hmZ honce
    obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hev hzero) hS)
    obtain ⟨k, hk⟩ : ∃ k : LinearMap.ker (fderiv ℂ h q : E →ₗ[ℂ] ℂ), k ≠ 0 := by
      have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero
        (f := (fderiv ℂ h q : E →ₗ[ℂ] ℂ)) (fun e => hmq (LinearMap.congr_fun e v))
      rw [hE] at hdim
      have : Nontrivial (LinearMap.ker (fderiv ℂ h q : E →ₗ[ℂ] ℂ)) :=
        Module.nontrivial_of_finrank_eq_succ (R := ℂ) (n := n) (by omega)
      exact exists_ne 0
    set t : ℂ := ((r / 2 / ‖k‖ : ℝ) : ℂ) with ht
    have hy : t • k ∈ ball (0 : LinearMap.ker (fderiv ℂ h q : E →ₗ[ℂ] ℂ)) r := by
      rw [mem_ball_zero_iff, norm_smul, ht, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hk)]
      linarith
    have hfσ : ∀ z ∈ ball (0 : LinearMap.ker (fderiv ℂ h q : E →ₗ[ℂ] ℂ)) r, HasFDerivAt (f ∘ σ)
        (0 : LinearMap.ker (fderiv ℂ h q : E →ₗ[ℂ] ℂ) →L[ℂ] F) z := fun z hz => by
      obtain ⟨⟨⟨hdσ, hσU, hhσ⟩, hJσ⟩, -⟩ := hrS hz
      have h1 := (hf.differentiableAt (hU.mem_nhds hσU)).hasFDerivAt
      rw [hJ0 _ hσU (hJσ hhσ)] at h1
      simpa using h1.comp z hdσ.hasFDerivAt
    have hc := (convex_ball (0 : LinearMap.ker (fderiv ℂ h q : E →ₗ[ℂ] ℂ)) r)
      |>.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (f := f ∘ σ)
      (fun z hz => (hfσ z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => by rw [fderivWithin_of_isOpen isOpen_ball hz, (hfσ z hz).fderiv])
      hy (mem_ball_self hr)
    have h' := hSinj (hrS hy).2 (hrS (mem_ball_self hr)).2
      (hinj (hrS hy).1.1.2.1 (hrS (mem_ball_self hr)).1.1.2.1 hc)
    simp only [smul_eq_zero, hk, or_false, ht, Complex.ofReal_eq_zero] at h'
    have : 0 < r / 2 / ‖k‖ := by positivity
    linarith

end StableMappingClass.Moduli
