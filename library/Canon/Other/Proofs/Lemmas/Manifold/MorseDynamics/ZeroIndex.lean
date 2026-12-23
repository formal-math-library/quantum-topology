import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ChartCurve
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.GradientField
import Canon.Other.Proofs.Lemmas.Manifold.Morse.Index

/-!
# The index of a linear zero

The derivative at the origin of the change between two linear charts of a field commutes with the
two diagonal fields, so the numbers of rates `-1` agree.

## Main results

* `IsLinearZero.unique`: a linear zero has one index;
* `IsGradientLike.isLinearZero_of_hasMorseIndex`: at a critical point it is the Morse index.
-/

noncomputable section

open Set Filter Module
open scoped Manifold ContDiff Topology

namespace Canon

open MorseDynamics

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {X : M → EuclideanSpace ℝ (Fin n)} {p : M} {i j : ℕ}

/-- The change between two linear charts carries the rates `-1` of one into those of the other. -/
private theorem index_le {e e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hc : IsLinearChart X p i e) (hc' : IsLinearChart X p j e') (hi : i ≤ n) (hj : j ≤ n) :
    i ≤ j := by
  classical
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ e.target :=
    hc.map_center ▸ e.map_source hc.mem_source
  have hp : e.symm 0 = p := by rw [← hc.map_center, e.left_inv hc.mem_source]
  set ψ : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n)) := e' ∘ e.symm with hψ
  have hmem : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), y ∈ e.target ∧ e.symm y ∈ e'.source :=
    (e.open_target.eventually_mem h0).and ((e.continuousAt_symm h0).eventually
      (e'.open_source.eventually_mem (hp.symm ▸ hc'.mem_source)))
  have hsm : ∀ y, y ∈ e.target → e.symm y ∈ e'.source → ContDiffAt ℝ ∞ ψ y := fun y hy hy' =>
    (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp _
      (contMDiffAt_of_mem_maximalAtlas hc'.mem_atlas hy')
      (contMDiffAt_symm_of_mem_maximalAtlas hc.mem_atlas hy)))
  have hψ0 : ψ 0 = 0 := by simp [hψ, hp, hc'.map_center]
  -- the differential of the second chart factors through the change of charts
  have hfac : ∀ y, y ∈ e.target → e.symm y ∈ e'.source → ∀ v : EuclideanSpace ℝ (Fin n),
      differential (𝓡 n) (𝓡 n) e' (e.symm y) v =
        fderiv ℝ ψ y (differential (𝓡 n) (𝓡 n) e (e.symm y) v) := by
    intro y hy hy' v
    have hs : e.symm y ∈ e.source := e.map_target hy
    have hd : MDifferentiableAt (𝓡 n) (𝓡 n) ψ (e (e.symm y)) := by
      rw [e.right_inv hy]
      exact ((hsm y hy hy').differentiableAt (by simp)).mdifferentiableAt
    have hev : ⇑e' =ᶠ[𝓝 (e.symm y)] ψ ∘ e := eventually_of_mem (e.open_source.mem_nhds hs)
      fun z hz => by simp [hψ, e.left_inv hz]
    change mfderiv (𝓡 n) (𝓡 n) e' (e.symm y) v = _
    rw [hev.mfderiv_eq, mfderiv_comp _ hd (hc.mdifferentiable.mdifferentiableAt hs),
      mfderiv_eq_fderiv, e.right_inv hy]
    rfl
  set A := fderiv ℝ ψ 0 with hA
  have hAinj : Function.Injective A := by
    refine LinearMap.injective_iff_surjective (f := A.toLinearMap).2 fun w => ?_
    obtain ⟨v, hv⟩ := (hc'.mdifferentiable.mfderiv_bijective hc'.mem_source).2 w
    exact ⟨differential (𝓡 n) (𝓡 n) e p v, by
      have := hfac 0 h0 (hp.symm ▸ hc'.mem_source) v
      rw [hp] at this
      exact this.symm.trans hv⟩
  -- the rates `-1` go to rates `-1`
  have key : ∀ v : EuclideanSpace ℝ (Fin n), v ∈ coordSubspace {l : Fin n | (l : ℕ) < i} →
      A v ∈ coordSubspace {l : Fin n | (l : ℕ) < j} := by
    intro v hv l hl
    have hsmall : Tendsto (fun c : ℝ => c • v) (𝓝[≠] 0) (𝓝 0) :=
      ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ v)).mono_left
        nhdsWithin_le_nhds
    have hd : HasDerivAt (fun c : ℝ => ψ (c • v)) (A v) 0 := by
      have hc0 : HasDerivAt (fun c : ℝ => c • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      exact ((hsm 0 h0 (hp.symm ▸ hc'.mem_source)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc0 (by simp)
    have hslope : Tendsto (fun c : ℝ => c⁻¹ * ψ (c • v) l) (𝓝[≠] 0) (𝓝 (A v l)) := by
      have h := ((EuclideanSpace.proj l :
          EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.tendsto _).comp
        (hasDerivAt_iff_tendsto_slope.1 hd)
      refine h.congr fun c => ?_
      simp [slope_def_module, hψ0]
    have hcont : ContinuousAt (fderiv ℝ ψ) 0 :=
      ((hsm 0 h0 (hp.symm ▸ hc'.mem_source)).fderiv_right (m := 0) (by simp)).continuousAt
    have hlim : Tendsto (fun c : ℝ => -fderiv ℝ ψ (c • v) v l) (𝓝[≠] 0) (𝓝 (-A v l)) := by
      refine Tendsto.neg ?_
      have h1 : Tendsto (fun c : ℝ => fderiv ℝ ψ (c • v) v) (𝓝[≠] 0) (𝓝 (A v)) :=
        (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) v).continuous.tendsto _).comp
          (hcont.tendsto.comp hsmall))
      exact ((EuclideanSpace.proj l :
          EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.tendsto _).comp h1
    have heq : (fun c : ℝ => -fderiv ℝ ψ (c • v) v l) =ᶠ[𝓝[≠] 0]
        fun c => c⁻¹ * ψ (c • v) l := by
      filter_upwards [hsmall.eventually hmem, self_mem_nhdsWithin] with c hcm (hc0 : c ≠ 0)
      set x := e.symm (c • v)
      have hX : differential (𝓡 n) (𝓡 n) e x (X x) = (-c) • v := by
        ext m
        rw [hc.differential_apply x (e.map_target hcm.1) m, e.right_inv hcm.1]
        rcases lt_or_ge (m : ℕ) i with hm | hm
        · simp [morseSign, hm]
        · simp [hv m (by simp [hm])]
      have h := hc'.differential_apply x hcm.2 l
      rw [hfac _ hcm.1 hcm.2, hX, map_smul, PiLp.smul_apply,
        show morseSign j l = 1 from if_neg (by simpa using hl)] at h
      simp only [hψ, Function.comp_apply, smul_eq_mul, neg_mul, one_mul] at h ⊢
      rw [← h]
      field_simp
    linarith [tendsto_nhds_unique (hlim.congr' heq) hslope]
  have hcard : ∀ k, k ≤ n → finrank ℝ (coordSubspace {l : Fin n | (l : ℕ) < k}) = k := fun k hk =>
    by rw [finrank_coordSubspace]; exact Fintype.card_fin_lt_of_le hk
  let L := A.toLinearMap.restrict key
  have := LinearMap.finrank_le_finrank_of_injective (f := L) fun a b hab =>
    Subtype.ext (hAinj (congrArg Subtype.val hab))
  rwa [hcard i hi, hcard j hj] at this

/-- A linear zero has one index. -/
theorem IsLinearZero.unique (h : IsLinearZero X p i) (h' : IsLinearZero X p j) : i = j := by
  obtain ⟨e, hc⟩ := h.exists_chart
  obtain ⟨e', hc'⟩ := h'.exists_chart
  exact le_antisymm (index_le hc hc' h.1 h'.1) (index_le hc' hc h'.1 h.1)

/-- A linear zero of the index of a Morse chart, at the centre of such a chart. -/
theorem IsGradientLike.isLinearZero_of_hasMorseIndex {n i : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {g : N → ℝ}
    {X : N → EuclideanSpace ℝ (Fin n)} {p : N} (h : IsGradientLike g X)
    (hp : IsCriticalPoint (𝓡 n) g p) (hi : HasMorseIndex n g p i) : IsLinearZero X p i := by
  obtain ⟨j, ψ, hψ, hlin⟩ := h.2.2 p hp
  have hj : HasMorseIndex n g p (min j n) :=
    ⟨min_le_right _ _, ψ, hψ.1, hψ.2.1, hψ.2.2.1, fun x hx => by
      simpa only [morseSign_min] using hψ.2.2.2 x hx⟩
  rw [hi.unique hj]
  exact ⟨min_le_right _ _, ψ, hψ.1, hψ.2.1, hψ.2.2.1, fun x hx l => by
    rw [morseSign_min]; exact hlin x hx l⟩

end Canon
