/-
Smooth isotopy along a product region.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Diffeomorph
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Slides along smooth product regions

Two levels of an open smooth embedding of a compact manifold times the line are carried onto one
another by a smooth ambient isotopy that is the identity off a compact part of the product: a
small change of level is a supported change of the line, and the line is connected.

## Main results

* `NormalSurfaces.TorusIsotopy.exists_supported_level`: the isotopy.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace NormalSurfaces.TorusIsotopy

/-- An increasing change of the line supported in a bounded interval carrying a point to a
nearby one. -/
theorem eventually_exists_bump (a : ℝ) :
    ∀ᶠ b in 𝓝 a, ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t, 0 < 1 + s * (deriv h t - 1)) ∧
      (∀ t ∉ Icc (a - 2) (a + 2), h t = t) ∧ h a = b := by
  let β : ContDiffBump a := ⟨1, 2, one_pos, one_lt_two⟩
  have hβ : ContDiff ℝ ∞ (β : ℝ → ℝ) := β.contDiff
  obtain ⟨C, hC⟩ := (β.hasCompactSupport.deriv).exists_bound_of_continuous
    (hβ.continuous_deriv (by simp))
  filter_upwards [Metric.ball_mem_nhds a (inv_pos.2 (show 0 < |C| + 1 by positivity))] with b hb
  refine ⟨fun t => t + (b - a) * β t, contDiff_id.add (contDiff_const.mul hβ),
    fun s hs t => ?_, fun t ht => ?_, ?_⟩
  · have hd : HasDerivAt (fun t => t + (b - a) * β t) (1 + (b - a) * deriv β t) t :=
      (hasDerivAt_id' t).add ((hβ.differentiable (by simp) t).hasDerivAt.const_mul _)
    rw [hd.deriv]
    have h1 : |b - a| < (|C| + 1)⁻¹ := by
      rwa [Metric.mem_ball, Real.dist_eq] at hb
    have h2 : |deriv β t| ≤ |C| := (Real.norm_eq_abs _ ▸ hC t).trans (le_abs_self C)
    have h3 : |s * ((b - a) * deriv β t)| < 1 := by
      rw [abs_mul, abs_mul]
      calc |s| * (|b - a| * |deriv β t|) ≤ 1 * ((|C| + 1)⁻¹ * |C|) := by
              gcongr
              rw [abs_of_nonneg hs.1]; exact hs.2
        _ < 1 := by
              rw [one_mul, inv_mul_lt_iff₀ (by positivity)]
              linarith
    have := abs_lt.1 h3
    linarith
  · have : β t = 0 := β.zero_of_le_dist <| by
      show (2 : ℝ) ≤ dist t a
      rw [Real.dist_eq]
      by_contra hlt
      exact ht ⟨by linarith [(abs_lt.1 (not_le.1 hlt)).1],
        by linarith [(abs_lt.1 (not_le.1 hlt)).2]⟩
    simp [this]
  · simp [β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]
  {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  [TopologicalSpace HY] {K : ModelWithCorners ℝ EY HY}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold K ∞ Y] [CompactSpace Y]

/-- A smooth family of diffeomorphisms from the identity supported in a compact part of `U`
carries `f` to `g`. -/
private def IsSupportedMove (I : ModelWithCorners ℝ E H) {X : Type*} (U : Set F) (f g : X → F) :
    Prop :=
  ∃ (C : Set F) (Φ : ℝ → F ≃ₘ⟮I, I⟯ F), IsCompact C ∧ C ⊆ U ∧ (∀ t, EqOn (Φ t) id Cᶜ) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × F => Φ p.1 p.2) ∧
    Φ 0 = Diffeomorph.refl I F ∞ ∧ Φ 1 ∘ f = g

omit [FiniteDimensional ℝ E] [T2Space F] [IsManifold I ∞ F] in
private theorem isSupportedMove_refl {X : Type*} {U : Set F} (f : X → F) :
    IsSupportedMove I U f f :=
  ⟨∅, fun _ => Diffeomorph.refl I F ∞, isCompact_empty, empty_subset _, fun _ _ _ => rfl,
    contMDiff_snd, rfl, rfl⟩

omit [FiniteDimensional ℝ E] [T2Space F] [IsManifold I ∞ F] in
private theorem isSupportedMove_trans {X : Type*} {U : Set F} {f g k : X → F}
    (h : IsSupportedMove I U f g) (h' : IsSupportedMove I U g k) : IsSupportedMove I U f k := by
  obtain ⟨C, Φ, hC, hCU, hfix, hΦ, h0, rfl⟩ := h
  obtain ⟨D, Θ, hD, hDU, hfix', hΘ, θ0, rfl⟩ := h'
  refine ⟨C ∪ D, fun t => (Φ t).trans (Θ t), hC.union hD, union_subset hCU hDU,
    fun t x hx => ?_, hΘ.comp (contMDiff_fst.prodMk hΦ), ?_, ?_⟩
  · show Θ t (Φ t x) = x
    rw [hfix t fun h => hx (.inl h)]
    exact hfix' t fun h => hx (.inr h)
  · ext x
    simp [h0, θ0]
  · funext x
    simp

omit [FiniteDimensional ℝ E] [T2Space F] [IsManifold I ∞ F] in
private theorem isSupportedMove_symm {X : Type*} {U : Set F} {f g : X → F}
    (h : IsSupportedMove I U f g) : IsSupportedMove I U g f := by
  obtain ⟨C, Φ, hC, hCU, hfix, hΦ, h0, rfl⟩ := h
  have hsub : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × F => 1 - p.1 :=
    (contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst
  refine ⟨C, fun t => (Φ 1).symm.trans (Φ (1 - t)), hC, hCU, fun t x hx => ?_,
    hΦ.comp (hsub.prodMk ((Φ 1).symm.contMDiff.comp contMDiff_snd)), ?_, ?_⟩
  · show Φ (1 - t) ((Φ 1).symm x) = x
    rw [show (Φ 1).symm x = x from
      (Φ 1).injective (((Φ 1).apply_symm_apply x).trans (hfix 1 hx).symm)]
    exact hfix (1 - t) hx
  · ext x
    simp
  · funext x
    simp [h0]

/-- Two levels of a smooth product region are carried onto one another by a smooth isotopy
supported in a compact part of the region. -/
theorem exists_supported_level [Nonempty Y] {ψ : Y × ℝ → F}
    (hψo : Topology.IsOpenEmbedding ψ) (hψs : ContMDiff (K.prod 𝓘(ℝ)) I ∞ ψ)
    (hψd : ∀ p, Bijective (mfderiv (K.prod 𝓘(ℝ)) I ψ p)) (a b : ℝ) :
    ∃ (C : Set F) (Φ : ℝ → F ≃ₘ⟮I, I⟯ F), IsCompact C ∧ C ⊆ range ψ ∧
      (∀ t, EqOn (Φ t) id Cᶜ) ∧ ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × F => Φ p.1 p.2) ∧
      Φ 0 = Diffeomorph.refl I F ∞ ∧ ∀ y, Φ 1 (ψ (y, a)) = ψ (y, b) := by
  let R : ℝ → ℝ → Prop := fun a b =>
    IsSupportedMove I (range ψ) (fun y => ψ (y, a)) fun y => ψ (y, b)
  suffices hnear : ∀ a, ∀ᶠ b in 𝓝 a, R a b by
    have hopen : ∀ a, IsOpen {b | R a b} := fun a => isOpen_iff_mem_nhds.2 fun c hc =>
      (hnear c).mono fun d hd => isSupportedMove_trans hc hd
    have hclosed : IsClosed {b | R a b} := isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2
      fun c hc => (hnear c).mono fun d hd hd' =>
        hc (isSupportedMove_trans hd' (isSupportedMove_symm hd))
    have := IsClopen.eq_univ ⟨hclosed, hopen a⟩
      ⟨a, isSupportedMove_refl fun y => ψ (y, a)⟩
    obtain ⟨C, Φ, hC, hCU, hfix, hΦ, h0, h1⟩ := (Set.ext_iff.1 this b).2 (mem_univ b)
    exact ⟨C, Φ, hC, hCU, hfix, hΦ, h0, congrFun h1⟩
  intro a
  filter_upwards [eventually_exists_bump a] with b hb
  obtain ⟨h, hh, hpos, hfix, hab⟩ := hb
  set σ := Real.smoothTransition
  let k : ℝ → ℝ → ℝ := fun s t => t + σ s * (h t - t)
  have hks : ContDiff ℝ ∞ fun q : ℝ × ℝ => k q.1 q.2 :=
    contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hh.comp contDiff_snd).sub contDiff_snd))
  have hk : ∀ s, ContDiff ℝ ∞ (k s) := fun s =>
    contDiff_id.add (contDiff_const.mul (hh.sub contDiff_id))
  have hk' : ∀ s t, 0 < deriv (k s) t := fun s t => by
    have hd : HasDerivAt (k s) (1 + σ s * (deriv h t - 1)) t :=
      (hasDerivAt_id' t).add
        (((hh.differentiable (by simp) t).hasDerivAt.sub (hasDerivAt_id' t)).const_mul _)
    rw [hd.deriv]
    exact hpos _ ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩ t
  have hkfix : ∀ s, ∀ t ∉ Icc (a - 2) (a + 2), k s t = t := fun s t ht => by
    simp [k, hfix t ht]
  let g : ℝ → Y × ℝ → Y × ℝ := fun s p => (p.1, k s p.2)
  have hg : ContMDiff (𝓘(ℝ).prod (K.prod 𝓘(ℝ))) (K.prod 𝓘(ℝ)) ∞
      fun p : ℝ × (Y × ℝ) => g p.1 p.2 :=
    (contMDiff_fst.comp contMDiff_snd).prodMk (hks.contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd)))
  have hbij : ∀ s, Bijective (g s) := fun s => by
    refine bijective_id.prodMap ⟨(strictMono_of_deriv_pos (hk' s)).injective, fun y => ?_⟩
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc
      (show min y (a - 3) ≤ max y (a + 3) from (min_le_left _ _).trans (le_max_left _ _))
      (hk s).continuous.continuousOn
      (show y ∈ Icc (k s (min y (a - 3))) (k s (max y (a + 3))) by
        rw [hkfix s _ fun hm => by linarith [hm.1, min_le_right y (a - 3)],
          hkfix s _ fun hm => by linarith [hm.2, le_max_right y (a + 3)]]
        exact ⟨min_le_left _ _, le_max_left _ _⟩)
    exact ⟨x, hx⟩
  have hd : ∀ s p, Bijective (mfderiv (K.prod 𝓘(ℝ)) (K.prod 𝓘(ℝ)) (g s) p) := fun s p => by
    have e := mfderiv_prodMap (I := K) (I' := 𝓘(ℝ)) (J := K) (J' := 𝓘(ℝ)) (f := (id : Y → Y))
      (g := k s) (p := p) mdifferentiableAt_id
      ((hk s).differentiable (by simp) p.2).mdifferentiableAt
    rw [show g s = Prod.map id (k s) from rfl, e, mfderiv_id]
    refine bijective_id.prodMap ?_
    rw [mfderiv_eq_fderiv]
    have hL : (fderiv ℝ (k s) p.2 : ℝ → ℝ) = fun c => deriv (k s) p.2 * c := funext fun c => by
      rw [show c = c • (1 : ℝ) by simp, map_smul, fderiv_apply_one_eq_deriv]
      simp [mul_comm]
    have hbl : Bijective (fderiv ℝ (k s) p.2 : ℝ → ℝ) := by
      rw [hL]
      exact (Equiv.mulLeft₀ _ (hk' s p.2).ne').bijective
    exact hbl
  obtain ⟨Φ, hΦs, hΦψ, hΦid, hΦout⟩ := Canon.exists_diffeomorph_extend hψo hψs hψd hg hbij hd
    (isCompact_univ.prod (isCompact_Icc (a := a - 2) (b := a + 2))) fun s p hp =>
      Prod.ext rfl (hkfix s p.2 fun hm => hp ⟨mem_univ _, hm⟩)
  refine ⟨_, Φ, (isCompact_univ.prod (isCompact_Icc (a := a - 2) (b := a + 2))).image
    hψo.continuous, image_subset_range _ _, fun t x hx => hΦout t x hx, hΦs,
    Diffeomorph.ext fun x => hΦid 0 ?_ x, ?_⟩
  · funext p
    simp [g, k, σ, Real.smoothTransition.zero]
  · funext y
    refine (hΦψ 1 (y, a)).trans ?_
    simp [g, k, σ, Real.smoothTransition.one, hab]

end NormalSurfaces.TorusIsotopy
