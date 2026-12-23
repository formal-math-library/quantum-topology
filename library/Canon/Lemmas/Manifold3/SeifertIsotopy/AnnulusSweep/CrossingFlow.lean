/-
A band flow that crosses a two-sided hypersurface once near a level without opposite tangencies.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.BandFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# A flow across a band that crosses a surface once

Let the compact set `A` lie in the zeros of a smooth function `F`, and let `t` be a regular value
of the height `h`. If at no point of `A` on the level is the differential of `F` a non-positive
multiple of that of `h`, some band flow of `h` about `t` raises `F` near `A`, so each of its lines
meets `A` at most once in the band. Hence the levels of `A` in the band have disjoint projections
to the level `t`, also when `t` is a critical value of the height on `A`.

## Main results

* `Manifold3.SeifertIsotopy.exists_vector_of_forall_smul_ne`
* `Manifold3.SeifertIsotopy.exists_isBandFlow_crossing_once`
-/

open Set Function Topology
open scoped Manifold ContDiff Bundle

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- Two functionals of which the second is no non-positive multiple of the first, which is not
zero, are positive at one vector. -/
theorem exists_vector_of_forall_smul_ne {V : Type*} [AddCommGroup V] [Module ℝ V]
    (l m : V →ₗ[ℝ] ℝ) (hl : l ≠ 0) (hm : ∀ c : ℝ, c ≤ 0 → m ≠ c • l) :
    ∃ v, 0 < l v ∧ 0 < m v := by
  obtain ⟨w, hw⟩ : ∃ w, l w = 1 := by
    obtain ⟨w, hw⟩ : ∃ w, l w ≠ 0 := by
      by_contra! h
      exact hl (LinearMap.ext h)
    exact ⟨(l w)⁻¹ • w, by simp [hw]⟩
  by_cases hu : ∃ u, l u = 0 ∧ m u ≠ 0
  · obtain ⟨u, hu0, hum⟩ := hu
    refine ⟨w + ((1 - m w) / m u) • u, ?_, ?_⟩
    · simp [hw, hu0]
    · simp [hum]
  · push Not at hu
    refine ⟨w, by rw [hw]; exact one_pos, ?_⟩
    by_contra! hle
    refine hm (m w) hle (LinearMap.ext fun v => ?_)
    have := hu (v - l v • w) (by simp [hw])
    simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
    simpa [mul_comm] using this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {h F : M → ℝ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A vector at which both differentials are positive extends to a field with this property
nearby. -/
theorem exists_local_field_pos (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F)
    {x : M} {v : TangentSpace I x} (hv : (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) h x v)
    (hv' : (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) F x v) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ W : (y : M) → TangentSpace I y,
      ContMDiffOn I I.tangent ∞ (fun y => (⟨y, W y⟩ : TangentBundle I M)) U ∧
      ∀ y ∈ U, (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) h y (W y) ∧
        (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) F y (W y) := by
  obtain ⟨s, hs, hW⟩ :=
    FiberBundle.exists_contMDiffOn_extend (k := ∞) I E (V := TangentSpace I) v
  obtain ⟨O, hOs, hO, hxO⟩ := mem_nhds_iff.1 hs
  set W : (y : M) → TangentSpace I y := FiberBundle.extend E v with hWdef
  have hW' : ContMDiffOn I I.tangent ∞ (fun y => (⟨y, W y⟩ : TangentBundle I M)) O :=
    hW.mono hOs
  have c1 := (Manifold.contMDiffOn_mfderiv_apply_field hh hW').continuousOn
  have c2 := (Manifold.contMDiffOn_mfderiv_apply_field hF hW').continuousOn
  have hWx : W x = v := FiberBundle.extend_apply_self E v
  refine ⟨(O ∩ (fun y => (mfderiv I 𝓘(ℝ, ℝ) h y (W y) : ℝ)) ⁻¹' Ioi 0) ∩
      (O ∩ (fun y => (mfderiv I 𝓘(ℝ, ℝ) F y (W y) : ℝ)) ⁻¹' Ioi 0),
    (c1.isOpen_inter_preimage hO isOpen_Ioi).inter (c2.isOpen_inter_preimage hO isOpen_Ioi),
    ⟨⟨hxO, ?_⟩, hxO, ?_⟩, W, hW'.mono fun y hy => hy.1.1, fun y hy => ⟨hy.1.2, hy.2.2⟩⟩
  · show (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) h x (W x)
    rwa [hWx]
  · show (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) F x (W x)
    rwa [hWx]

omit [I.Boundaryless] in
/-- Regular values and positive pairs persist to a band of levels. -/
theorem exists_band_pos [CompactSpace M] (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F) {A : Set M} (hA : IsClosed A) {t : ℝ}
    (ht : ∀ x, h x = t → mfderiv I 𝓘(ℝ, ℝ) h x ≠ 0)
    (hpos : ∀ x ∈ A, h x = t → ∀ c : ℝ, c ≤ 0 →
      mfderiv I 𝓘(ℝ, ℝ) F x ≠ c • mfderiv I 𝓘(ℝ, ℝ) h x) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ x, |h x - t| ≤ δ → mfderiv I 𝓘(ℝ, ℝ) h x ≠ 0) ∧
      ∀ x ∈ A, |h x - t| ≤ δ → ∃ v : TangentSpace I x,
        (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) h x v ∧ (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) F x v := by
  set P : Set M := {x | ∃ v : TangentSpace I x,
    (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) h x v ∧ (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) F x v} with hP
  have hPo : IsOpen P := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro x ⟨v, hv, hv'⟩
    obtain ⟨U, hU, hxU, W, -, hW⟩ := exists_local_field_pos hh hF hv hv'
    exact Filter.mem_of_superset (hU.mem_nhds hxU) fun y hy => ⟨W y, hW y hy⟩
  have hlev : A ∩ h ⁻¹' {t} ⊆ P := by
    rintro x ⟨hxA, hxt⟩
    obtain ⟨v, hv, hv'⟩ := exists_vector_of_forall_smul_ne
      (mfderiv I 𝓘(ℝ, ℝ) h x).toLinearMap (mfderiv I 𝓘(ℝ, ℝ) F x).toLinearMap
      (fun e => ht x hxt (ContinuousLinearMap.coe_injective e))
      fun c hc e => hpos x hxA hxt c hc (ContinuousLinearMap.coe_injective e)
    exact ⟨v, hv, hv'⟩
  obtain ⟨δ₁, hδ₁, -, hreg⟩ := Manifold.exists_pos_forall_abs_sub_le_mfderiv_ne_zero hh
    (δ₀ := 1) one_pos ((isClosed_Icc.preimage hh.continuous).isCompact) ht
  have hK : IsCompact (A ∩ Pᶜ) := (hA.inter hPo.isClosed_compl).isCompact
  obtain ⟨δ₂, hδ₂, hball⟩ : ∃ δ₂ > 0, Metric.ball t δ₂ ⊆ (h '' (A ∩ Pᶜ))ᶜ := by
    refine Metric.isOpen_iff.1 (hK.image hh.continuous).isClosed.isOpen_compl t ?_
    rintro ⟨x, ⟨hxA, hxP⟩, hxt⟩
    exact hxP (hlev ⟨hxA, hxt⟩)
  refine ⟨min δ₁ (δ₂ / 2), lt_min hδ₁ (half_pos hδ₂),
    fun x hx => hreg x (hx.trans (min_le_left _ _)), fun x hxA hx => ?_⟩
  by_contra hxP
  refine hball (a := h x) ?_ ⟨x, ⟨hxA, hxP⟩, rfl⟩
  rw [Metric.mem_ball, Real.dist_eq]
  linarith [min_le_right δ₁ (δ₂ / 2)]

omit [I.Boundaryless] in
/-- A field with speed one across the band that raises `F` along `A`. -/
theorem exists_field_crossing [T2Space M] [SigmaCompactSpace M] (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F) {K A : Set M} (hK : IsClosed K) (hA : IsClosed A)
    (hreg : ∀ x ∈ K, mfderiv I 𝓘(ℝ, ℝ) h x ≠ 0)
    (hpos : ∀ x ∈ A, x ∈ K → ∃ v : TangentSpace I x,
      (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) h x v ∧ (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) F x v) :
    ∃ Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I M)) ∧
      ∀ x ∈ K, mfderiv I 𝓘(ℝ, ℝ) h x (Y x) = (1 : ℝ) ∧
        (x ∈ A → (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) F x (Y x)) := by
  let S : (x : M) → Set (TangentSpace I x) := fun x =>
    {v | x ∈ K → mfderiv I 𝓘(ℝ, ℝ) h x v = (1 : ℝ) ∧
      (x ∈ A → (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) F x v)}
  have hS : ∀ x, Convex ℝ (S x) := by
    intro x v₁ hv₁ v₂ hv₂ c₁ c₂ hc₁ hc₂ hc hx
    refine ⟨?_, fun hxA => ?_⟩
    · rw [map_add, map_smul, map_smul, (hv₁ hx).1, (hv₂ hx).1]
      show c₁ * 1 + c₂ * 1 = 1
      rw [mul_one, mul_one, hc]
    · rw [map_add, map_smul, map_smul]
      exact (convex_Ioi (0 : ℝ)) ((hv₁ hx).2 hxA) ((hv₂ hx).2 hxA) hc₁ hc₂ hc
  have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ s : (x : M) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, s x⟩ : TangentBundle I M)) U ∧
      ∀ y ∈ U, s y ∈ S y := by
    intro x₀
    by_cases hx₀ : x₀ ∈ K
    · by_cases hx₀A : x₀ ∈ A
      · obtain ⟨v, hv, hv'⟩ := hpos x₀ hx₀A hx₀
        obtain ⟨U, hU, hxU, W, hW, hWpos⟩ := exists_local_field_pos hh hF hv hv'
        let g : M → ℝ := fun y => mfderiv I 𝓘(ℝ, ℝ) h y (W y)
        have hg : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ g U := Manifold.contMDiffOn_mfderiv_apply_field hh hW
        refine ⟨U, hU.mem_nhds hxU, fun y => (g y)⁻¹ • W y,
          (hg.inv₀ fun y hy => (hWpos y hy).1.ne').smul_section hW, fun y hy _ => ?_⟩
        obtain ⟨h1, h2⟩ := hWpos y hy
        refine ⟨?_, fun _ => ?_⟩
        · rw [map_smul]
          exact inv_mul_cancel₀ h1.ne'
        · rw [map_smul]
          exact mul_pos (inv_pos.2 h1) h2
      · obtain ⟨U, hU, Z, hZ, hZ1⟩ :=
          Manifold.exists_local_field_mfderiv_eq_one hh (hreg x₀ hx₀)
        exact ⟨U ∩ Aᶜ, Filter.inter_mem hU (hA.isOpen_compl.mem_nhds hx₀A), Z,
          hZ.mono inter_subset_left, fun y hy _ => ⟨hZ1 y hy.1, fun h => absurd h hy.2⟩⟩
    · refine ⟨Kᶜ, hK.isOpen_compl.mem_nhds hx₀, fun _ => 0, ?_, fun y hy hyK => (hy hyK).elim⟩
      exact (Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffOn
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (TangentSpace I)
    (n := ⊤) S hS hloc
  exact ⟨fun x => s x, s.contMDiff, fun x hx => hs x hx⟩

/-- **A band flow which crosses the surface once.** -/
theorem exists_isBandFlow_crossing_once [T2Space M] [CompactSpace M]
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F) {A : Set M}
    (hA : IsClosed A) (hA0 : ∀ x ∈ A, F x = 0) {t : ℝ}
    (ht : ∀ x, h x = t → mfderiv I 𝓘(ℝ, ℝ) h x ≠ 0)
    (hpos : ∀ x ∈ A, h x = t → ∀ c : ℝ, c ≤ 0 →
      mfderiv I 𝓘(ℝ, ℝ) F x ≠ c • mfderiv I 𝓘(ℝ, ℝ) h x) :
    ∃ (Θ : ℝ → M → M) (δ : ℝ), Thin.IsBandFlow h Θ t δ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Θ p.1 p.2) ∧
      (∀ x, |h x - t| ≤ δ → mfderiv I 𝓘(ℝ, ℝ) h x ≠ 0) ∧
      ∀ x ∈ A, |h x - t| ≤ δ → ∀ s : ℝ, s ≠ 0 → |h x + s - t| ≤ δ → Θ s x ∉ A := by
  obtain ⟨δ₁, hδ₁, hreg, hex⟩ := exists_band_pos hh hF hA ht hpos
  set K : Set M := {x | |h x - t| ≤ δ₁}
  have hK : IsClosed K := isClosed_le ((hh.continuous.sub continuous_const).abs) continuous_const
  obtain ⟨Y, hY, hY1⟩ := exists_field_crossing hh hF hK hA hreg hex
  obtain ⟨Θ, hΘ, h0, hint, hadd, -, -, -⟩ := Manifold.exists_contMDiff_flow hY isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  have hd : ∀ (f : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞ f → ∀ r x,
      HasDerivAt (fun r => f (Θ r x)) (mfderiv I 𝓘(ℝ, ℝ) f (Θ r x) (Y (Θ r x))) r := by
    intro f hf r x
    have hc := ((hf.mdifferentiableAt (by simp)).hasMFDerivAt).comp r (hint x r)
    rw [hasMFDerivAt_iff_hasFDerivAt] at hc
    refine hasDerivAt_iff_hasFDerivAt.2 (hc.congr_fderiv (ContinuousLinearMap.ext_ring ?_))
    show mfderiv I 𝓘(ℝ, ℝ) f (Θ r x) ((1 : ℝ) • Y (Θ r x)) =
      (1 : ℝ) • mfderiv I 𝓘(ℝ, ℝ) f (Θ r x) (Y (Θ r x))
    rw [one_smul]
    exact (one_smul ℝ _).symm
  -- near `A` in the band `F` increases along the flow
  have hYF : Continuous fun x => (mfderiv I 𝓘(ℝ, ℝ) F x (Y x) : ℝ) :=
    continuousOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field hF
      (U := univ) hY.contMDiffOn).continuousOn
  have hG : IsOpen ((fun p : ℝ × M =>
      (mfderiv I 𝓘(ℝ, ℝ) F (Θ p.1 p.2) (Y (Θ p.1 p.2)) : ℝ)) ⁻¹' Ioi 0) :=
    (isOpen_Ioi).preimage (hYF.comp hΘ.continuous)
  obtain ⟨u, v, hu, -, h0u, hKv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
    (hA.inter hK).isCompact hG (by
      rintro ⟨r, x⟩ ⟨rfl, hxA, hxK⟩
      show (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) F (Θ 0 x) (Y (Θ 0 x))
      rw [h0]
      exact (hY1 x hxK).2 hxA)
  obtain ⟨η, hη, hηu⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
  refine ⟨Θ, min (δ₁ / 2) (η / 3), ⟨lt_min (half_pos hδ₁) (by positivity), hΘ.continuous, h0,
    hadd, fun s x hx hs => ?_⟩, hΘ, fun x hx => hreg x
      (by linarith [hx.trans (min_le_left (δ₁ / 2) (η / 3))]), fun x hxA hx s hs0 hs hsA => ?_⟩
  · have hle := min_le_left (δ₁ / 2) (η / 3)
    have := Thin.eq_add_of_slope_one (hh.continuous.comp (hΘ.continuous.comp
      (continuous_id.prodMk continuous_const) : Continuous fun r => Θ r x)) (δ := δ₁) (t := t)
      (fun r hr => (hY1 (Θ r x) hr).1 ▸ hd h hh r x) (s := s)
      (by simp only [comp_apply, id, h0]; linarith) (by simp only [comp_apply, id, h0]; linarith)
    simpa [h0] using this
  have hle := min_le_left (δ₁ / 2) (η / 3)
  have hle' := min_le_right (δ₁ / 2) (η / 3)
  have hsη : |s| < η := by
    have := abs_sub (h x + s - t) (h x - t)
    rw [show h x + s - t - (h x - t) = s by ring] at this
    linarith
  have hder : ∀ r ∈ uIcc 0 s,
      (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) F (Θ r x) (Y (Θ r x)) := by
    intro r hr
    refine huv (mk_mem_prod (hηu ?_) (hKv ⟨hxA, (hx.trans hle).trans (half_le_self hδ₁.le)⟩))
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (by simpa using abs_sub_left_of_mem_uIcc hr) hsη
  have hmono : StrictMonoOn (fun r => F (Θ r x)) (uIcc 0 s) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_uIcc 0 s)
      (fun r _ => (hd F hF r x).continuousAt.continuousWithinAt)
      (fun r _ => (hd F hF r x).hasDerivWithinAt) fun r hr => hder r (interior_subset hr)
  have e : F (Θ 0 x) = F (Θ s x) := by rw [h0, hA0 x hxA, hA0 _ hsA]
  exact hs0 (hmono.injOn left_mem_uIcc right_mem_uIcc e).symm

end Manifold3.SeifertIsotopy
