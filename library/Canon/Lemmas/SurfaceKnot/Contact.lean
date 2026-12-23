/-
Two sheets of a projection that are, in coordinates, a plane and a paraboloid.
-/
import Canon.SurfaceKnot.Projection
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Sheets in contact

Where two sheets of the projection are a plane and a paraboloid in common coordinates of
three-space the normals are dependent.  If the paraboloid moves vertically while the surface stays
fixed, the projection has more double points than one.

## Main results

* `SurfaceKnot.not_isGenericOver_of_contact`
* `SurfaceKnot.false_of_stationary_contact`
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Filter Module

noncomputable section

namespace SurfaceKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M] {L : SurfaceKnot M}

/-- Two normals orthogonal to the same two independent vectors are dependent. -/
theorem not_linearIndependent_of_orthogonal {n m w₀ w₁ : EuclideanSpace ℝ (Fin 3)}
    (hw : LinearIndependent ℝ ![w₀, w₁]) (hn₀ : ⟪w₀, n⟫ = 0) (hn₁ : ⟪w₁, n⟫ = 0)
    (hm₀ : ⟪w₀, m⟫ = 0) (hm₁ : ⟪w₁, m⟫ = 0) : ¬ LinearIndependent ℝ ![n, m] := by
  intro h
  set W := Submodule.span ℝ (Set.range ![w₀, w₁])
  have hW : finrank ℝ W = 2 := (finrank_span_eq_card hw).trans (Fintype.card_fin 2)
  have hperp : finrank ℝ ↥Wᗮ = 1 := by
    have := W.finrank_add_finrank_orthogonal
    rw [hW, finrank_euclideanSpace_fin] at this
    linarith
  have hmem : ∀ i, ![n, m] i ∈ Wᗮ := by
    intro i
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨j, rfl⟩ := hu
      fin_cases i <;> fin_cases j <;> assumption
    | zero => simp
    | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul r u _ hu => rw [real_inner_smul_left, hu, mul_zero]
  have h' : LinearIndependent ℝ fun i => (⟨![n, m] i, hmem i⟩ : Wᗮ) :=
    LinearIndependent.of_comp Wᗮ.subtype h
  have := h'.fintype_card_le_finrank
  rw [hperp, Fintype.card_fin] at this
  omega

/-- The normal is orthogonal to the image of the differential of the projection. -/
theorem inner_shadowDeriv_normal (L : SurfaceKnot M) (a : M) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪L.shadowDeriv a v, L.normal a⟫ = 0 := by
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  rw [hv, map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    normal, real_inner_smul_right, real_inner_smul_right]
  generalize L.shadowDeriv a (EuclideanSpace.single 0 1) = p
  generalize L.shadowDeriv a (EuclideanSpace.single 1 1) = q
  split_ifs <;> simp [PiLp.inner_apply, Fin.sum_univ_three, cross_apply] <;> ring

/-- A derivative of the projection along a parametrisation of the surface is a value of the
differential of the projection. -/
theorem exists_shadowDeriv_eq {φ : EuclideanSpace ℝ (Fin 2) → M} (hφ : MDifferentiableAt (𝓡 2) (𝓡 2) φ 0)
    {Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (e : ∀ᶠ p in 𝓝 0, L.shadow (φ p) = Ψ p) (v : EuclideanSpace ℝ (Fin 2)) :
    ∃ u, L.shadowDeriv (φ 0) u = fderiv ℝ Ψ 0 v := by
  set u := extChartAt (𝓡 2) (φ 0) ∘ φ
  have hu : DifferentiableAt ℝ u 0 := by
    have := hφ.differentiableWithinAt_writtenInExtChartAt
    simpa [writtenInExtChartAt, chartAt_self_eq, differentiableWithinAt_univ, Function.comp_def,
      u] using this
  have hL : DifferentiableAt ℝ (L.localShadow (φ 0)) (u 0) := by
    have := (contMDiffAt_iff.1 (L.contMDiff (φ 0))).2
    have hP : ContDiffAt ℝ ∞ (L.toFun ∘ (extChartAt (𝓡 2) (φ 0)).symm) (u 0) := by
      simpa [chartAt_self_eq, contDiffWithinAt_univ, Function.comp_def, u] using this
    exact (projection.contDiff.contDiffAt.comp _ hP).differentiableAt (by simp)
  have hev : L.localShadow (φ 0) ∘ u =ᶠ[𝓝 0] Ψ := by
    filter_upwards [e, hφ.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡 2) (φ 0))]
      with p hp hmem
    rw [← hp]
    exact congrArg L.shadow ((extChartAt (𝓡 2) (φ 0)).left_inv hmem)
  refine ⟨fderiv ℝ u 0 v, ?_⟩
  rw [← hev.fderiv_eq, fderiv_comp _ hL hu]
  rfl

/-- Where two sheets are the plane and the paraboloid in common coordinates the projection is
not in general position. -/
theorem not_isGenericOver_of_contact {x : EuclideanSpace ℝ (Fin 3)}
    {φ₀ φ₁ : EuclideanSpace ℝ (Fin 2) → M} (hne : φ₀ 0 ≠ φ₁ 0)
    (h₀ : L.shadow (φ₀ 0) = x) (h₁ : L.shadow (φ₁ 0) = x)
    (hd₀ : MDifferentiableAt (𝓡 2) (𝓡 2) φ₀ 0) (hd₁ : MDifferentiableAt (𝓡 2) (𝓡 2) φ₁ 0)
    {Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hΨ : DifferentiableAt ℝ Ψ 0)
    (hinj : Function.Injective (fderiv ℝ Ψ 0))
    (e₀ : ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      L.shadow (φ₀ p) = Ψ !₂[p 0, p 1, 0])
    (e₁ : ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      L.shadow (φ₁ p) = Ψ !₂[p 0, p 1, p 0 ^ 2 + p 1 ^ 2]) :
    ¬ L.IsGenericOver x := by
  intro hg
  let ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun p => !₂[p 0, p 1, 0]
        map_add' := fun p q => by ext i; fin_cases i <;> simp
        map_smul' := fun r p => by ext i; fin_cases i <;> simp }
  have hg₁ : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) =>
      (!₂[p 0, p 1, p 0 ^ 2 + p 1 ^ 2] : EuclideanSpace ℝ (Fin 3))) ι 0 := by
    have hp : ∀ i : Fin 2, HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) => p i)
        (EuclideanSpace.proj (𝕜 := ℝ) i) 0 := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have hsq : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) => p 0 * p 0 + p 1 * p 1)
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
      simpa using ((hp 0).fun_mul (hp 0)).fun_add ((hp 1).fun_mul (hp 1))
    have := ι.hasFDerivAt.fun_add (hsq.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
    refine (this.congr_fderiv (by ext v i; simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun p => ?_)
    ext i; fin_cases i <;> simp [ι, pow_two]
  have hι : ι (0 : EuclideanSpace ℝ (Fin 2)) = 0 := map_zero _
  set A := fderiv ℝ Ψ 0 ∘L ι with hA
  have d₀ : fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) => Ψ !₂[p 0, p 1, 0]) 0 = A := by
    have hc : HasFDerivAt Ψ (fderiv ℝ Ψ 0) (ι 0) := by rw [hι]; exact hΨ.hasFDerivAt
    exact (hc.comp 0 ι.hasFDerivAt).fderiv
  have d₁ : fderiv ℝ
      (fun p : EuclideanSpace ℝ (Fin 2) => Ψ !₂[p 0, p 1, p 0 ^ 2 + p 1 ^ 2]) 0 = A := by
    have hz : (!₂[(0 : EuclideanSpace ℝ (Fin 2)) 0, (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (0 : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (0 : EuclideanSpace ℝ (Fin 2)) 1 ^ 2] :
          EuclideanSpace ℝ (Fin 3)) = 0 := by
      ext i; fin_cases i <;> simp
    exact ((show HasFDerivAt Ψ (fderiv ℝ Ψ 0) _ by rw [hz]; exact hΨ.hasFDerivAt).comp 0
      hg₁).fderiv
  have hw : LinearIndependent ℝ ![A (EuclideanSpace.single 0 1), A (EuclideanSpace.single 1 1)] := by
    refine LinearIndependent.pair_iff.2 fun r t h => ?_
    rw [← map_smul, ← map_smul, ← map_add] at h
    have h' : ι (r • EuclideanSpace.single 0 1 + t • EuclideanSpace.single 1 1) = 0 :=
      hinj (h.trans (map_zero _).symm)
    have hc := fun i => congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z i) h'
    exact ⟨by simpa [ι] using hc 0, by simpa [ι] using hc 1⟩
  have key : ∀ φ : EuclideanSpace ℝ (Fin 2) → M, MDifferentiableAt (𝓡 2) (𝓡 2) φ 0 →
      ∀ Ψ' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
      (∀ᶠ p in 𝓝 0, L.shadow (φ p) = Ψ' p) → fderiv ℝ Ψ' 0 = A →
      ∀ v, ⟪A v, L.normal (φ 0)⟫ = 0 := by
    intro φ hd Ψ' e hA' v
    obtain ⟨u, hu⟩ := exists_shadowDeriv_eq hd e v
    rw [← hA', ← hu]
    exact inner_shadowDeriv_normal L _ u
  exact not_linearIndependent_of_orthogonal hw (key _ hd₀ _ e₀ d₀ _) (key _ hd₀ _ e₀ d₀ _)
    (key _ hd₁ _ e₁ d₁ _) (key _ hd₁ _ e₁ d₁ _) (hg.double _ _ hne h₀ h₁)

/-- A smooth moving map of three-space with injective differential is injective near the point,
uniformly in the time. -/
theorem exists_nhds_slice_injective {Φ : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {s₀ : ℝ} (hΦ : ContDiffAt ℝ ∞ Φ (s₀, 0))
    (hinj : Function.Injective (fderiv ℝ (fun q => Φ (s₀, q)) 0)) :
    ∃ V ∈ 𝓝 (s₀, (0 : EuclideanSpace ℝ (Fin 3))), ∀ s u w, (s, u) ∈ V → (s, w) ∈ V →
      Φ (s, u) = Φ (s, w) → u = w := by
  set D := fderiv ℝ Φ (s₀, 0)
  have hstrict : HasStrictFDerivAt Φ D (s₀, 0) := hΦ.hasStrictFDerivAt (by simp)
  set A := D ∘L ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3))
  have hA : fderiv ℝ (fun q => Φ (s₀, q)) 0 = A :=
    (hstrict.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 3))
      (hasFDerivAt_prodMk_right s₀ (0 : EuclideanSpace ℝ (Fin 3)))).fderiv
  rw [hA] at hinj
  obtain ⟨K, hK0, hK⟩ := A.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
  have hK0' : (0 : ℝ) < K := hK0
  have hbound := hstrict.isLittleO.def (show (0 : ℝ) < 1 / (2 * K) by positivity)
  rw [nhds_prod_eq] at hbound
  obtain ⟨U, hU, U', hU', hV⟩ := Filter.mem_prod_iff.1 hbound
  refine ⟨U ∩ U', inter_mem hU hU', fun s u w hu hw he => ?_⟩
  have hb := hV (Set.mk_mem_prod hu.1 hw.2)
  rw [Set.mem_ofPred_eq] at hb
  simp only [he, sub_self, zero_sub, norm_neg, Prod.mk_sub_mk, Prod.norm_mk, norm_zero,
    max_eq_right (norm_nonneg (u - w))] at hb
  have h1 : ‖u - w‖ ≤ K * ‖D ((0 : ℝ), u - w)‖ :=
    A.bound_of_antilipschitz hK (u - w)
  have h2 : ‖u - w‖ ≤ K * (1 / (2 * K) * ‖u - w‖) := h1.trans (by gcongr)
  rw [show (K : ℝ) * (1 / (2 * K) * ‖u - w‖) = ‖u - w‖ / 2 by field_simp] at h2
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))

/-- A function with a simple zero is negative arbitrarily near it. -/
theorem frequently_neg_of_deriv_ne_zero {τ : ℝ → ℝ} {s₀ : ℝ} (h₀ : τ s₀ = 0)
    (h : deriv τ s₀ ≠ 0) : ∃ᶠ s in 𝓝 s₀, τ s < 0 := by
  have hslope :=
    hasDerivAt_iff_tendsto_slope.1 (differentiableAt_of_deriv_ne_zero h).hasDerivAt
  rcases lt_or_gt_of_ne h with hd | hd
  · refine (Eventually.frequently ?_).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi s₀))
    filter_upwards [(hslope.mono_left (nhdsWithin_mono _ fun a (ha : a ∈ Set.Ioi s₀) =>
      ne_of_gt ha)).eventually (gt_mem_nhds hd), self_mem_nhdsWithin] with s h1 h3
    rw [slope_def_field, h₀, sub_zero] at h1
    have := (div_lt_iff₀ (sub_pos.2 (show s₀ < s from h3))).1 h1
    linarith
  · refine (Eventually.frequently ?_).filter_mono (nhdsWithin_le_nhds (s := Set.Iio s₀))
    filter_upwards [(hslope.mono_left (nhdsWithin_mono _ fun a (ha : a ∈ Set.Iio s₀) =>
      ne_of_lt ha)).eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with s h1 h3
    rw [slope_def_field, h₀, sub_zero] at h1
    have := (lt_div_iff_of_neg (sub_neg.2 (show s < s₀ from h3))).1 h1
    linarith

/-- A fixed surface whose double points all lie over one point shows no vertically moving contact
of a plane and a paraboloid. -/
theorem false_of_stationary_contact {x : EuclideanSpace ℝ (Fin 3)}
    (hd : ∀ c d, c ≠ d → L.shadow c = L.shadow d → L.shadow c = x) {s₀ : ℝ}
    {φ₀ φ₁ : ℝ × EuclideanSpace ℝ (Fin 2) → M} (hne : φ₀ (s₀, 0) ≠ φ₁ (s₀, 0))
    (hc₀ : ContinuousAt φ₀ (s₀, 0)) (hc₁ : ContinuousAt φ₁ (s₀, 0))
    {τ : ℝ → ℝ} (hτ₀ : τ s₀ = 0) (hτ : deriv τ s₀ ≠ 0)
    {Φ : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΦ : ContDiffAt ℝ ∞ Φ (s₀, 0))
    (hinj : Function.Injective (fderiv ℝ (fun q => Φ (s₀, q)) 0))
    (e₀ : ∀ᶠ sp in 𝓝 (s₀, (0 : EuclideanSpace ℝ (Fin 2))),
      L.shadow (φ₀ sp) = Φ (sp.1, !₂[sp.2 0, sp.2 1, 0]))
    (e₁ : ∀ᶠ sp in 𝓝 (s₀, (0 : EuclideanSpace ℝ (Fin 2))),
      L.shadow (φ₁ sp) = Φ (sp.1, !₂[sp.2 0, sp.2 1, sp.2 0 ^ 2 + sp.2 1 ^ 2 + τ sp.1])) :
    False := by
  obtain ⟨V, hV, hVinj⟩ := exists_nhds_slice_injective hΦ hinj
  -- at times when the paraboloid has come through the plane, two points of the circle of double
  -- points
  let pl : ℝ → ℝ → ℝ × EuclideanSpace ℝ (Fin 2) := fun σ s =>
    (s, (σ * √(-τ s)) • EuclideanSpace.single 0 1)
  let sp3 : ℝ → ℝ → ℝ × EuclideanSpace ℝ (Fin 3) := fun σ s =>
    (s, (σ * √(-τ s)) • EuclideanSpace.single 0 1)
  have hτc : ContinuousAt τ s₀ := (differentiableAt_of_deriv_ne_zero hτ).continuousAt
  have hsq : ∀ σ, Tendsto (fun s => σ * √(-τ s)) (𝓝 s₀) (𝓝 0) := fun σ => by
    simpa [hτ₀] using ((hτc.neg.sqrt).const_mul σ).tendsto
  have hpl : ∀ σ, Tendsto (pl σ) (𝓝 s₀) (𝓝 (s₀, 0)) := fun σ => by
    simpa [pl] using tendsto_id.prodMk_nhds ((hsq σ).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
  have hsp : ∀ σ, Tendsto (sp3 σ) (𝓝 s₀) (𝓝 (s₀, 0)) := fun σ => by
    simpa [sp3] using tendsto_id.prodMk_nhds ((hsq σ).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
  have hsep : ∀ᶠ sp in 𝓝 (s₀, (0 : EuclideanSpace ℝ (Fin 2))), φ₀ sp ≠ φ₁ sp :=
    (hc₀.prodMk hc₁).preimage_mem_nhds
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne)
  have hall : ∀ σ : ℝ, σ ^ 2 = 1 →
      ∀ᶠ s in 𝓝 s₀, (τ s < 0 → Φ (sp3 σ s) = x) ∧ sp3 σ s ∈ V := by
    intro σ hσ
    filter_upwards [(hpl σ).eventually (e₀.and (e₁.and hsep)), (hsp σ).eventually hV]
      with s ⟨h0, h1, hn⟩ hv
    refine ⟨fun hs => ?_, hv⟩
    have hz : (σ * √(-τ s)) ^ 2 + τ s = 0 := by
      rw [mul_pow, hσ, Real.sq_sqrt (by linarith)]; ring
    have e3 : (!₂[(pl σ s).2 0, (pl σ s).2 1, 0] : EuclideanSpace ℝ (Fin 3)) = (sp3 σ s).2 := by
      ext i; fin_cases i <;> simp [pl, sp3]
    have e4 : (!₂[(pl σ s).2 0, (pl σ s).2 1, (pl σ s).2 0 ^ 2 + (pl σ s).2 1 ^ 2 + τ s] :
        EuclideanSpace ℝ (Fin 3)) = (sp3 σ s).2 := by
      ext i; fin_cases i <;> simp [pl, sp3, hz]
    rw [e3] at h0
    rw [e4] at h1
    have := hd _ _ hn (h0.trans h1.symm)
    exact h0.symm.trans this
  obtain ⟨s, hs, ⟨hp, hpV⟩, hm, hmV⟩ := ((frequently_neg_of_deriv_ne_zero hτ₀ hτ).and_eventually
    ((hall 1 (one_pow 2)).and (hall (-1) neg_one_sq))).exists
  have := hVinj s _ _ hpV hmV ((hp hs).trans (hm hs).symm)
  have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) this
  simp at this
  linarith [Real.sqrt_pos.2 (neg_pos.2 hs)]

end SurfaceKnot

end
