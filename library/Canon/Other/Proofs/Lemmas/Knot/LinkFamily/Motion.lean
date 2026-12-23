import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Lemmas.Analysis.SmoothFlow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The motion of space along a family of links

The velocity of a two-parameter family of links extends to a smooth field on space, which may be
taken zero at the parameters where the family is at rest. Its flow is a family of diffeomorphisms
of space, smooth in both parameters together, that carries the family along.

## Main results

* `Link.exists_motion_of_family`.
-/

noncomputable section

open scoped ContDiff Manifold Topology NNReal
open Set Filter Function

namespace Canon.Link

/-- Euclidean three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {H : Fin n → (ℝ × ℝ) × ℝ → Space} (hH : ∀ i, ContDiff ℝ ∞ (H i))
  (hper : ∀ i p, Periodic (fun t => H i (p, t)) 1)
  (hd : ∀ i p t, deriv (fun t => H i (p, t)) t ≠ 0)
  (hinj : ∀ i j p t t', H i (p, t) = H j (p, t') → i = j ∧ ∃ k : ℤ, t' = t + k)

include hH hper hinj in
/-- Near a point of a member only the parameters near that of the point are used. -/
theorem eventually_near_parameter (i : Fin n) (p₀ : ℝ × ℝ) (t₀ : ℝ) {N : Set ℝ} (hN : N ∈ 𝓝 t₀) :
    ∀ᶠ q in 𝓝 (p₀, H i (p₀, t₀)), ∀ j t, H j (q.1, t) = q.2 →
      j = i ∧ ∃ k : ℤ, t + k ∈ N := by
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  have hfar : ∀ j, ∀ᶠ q in 𝓝 (p₀, H i (p₀, t₀)),
      ∀ t ∈ Icc (t₀ - 1) (t₀ + 1) \ {t | j = i ∧ t ∈ Ioo (t₀ - min ε (1 / 2)) (t₀ + min ε (1 / 2))},
        |t - t₀| ≤ 1 / 2 → H j (q.1, t) ≠ q.2 := fun j => by
    have hK : IsCompact (Icc (t₀ - 1 / 2) (t₀ + 1 / 2) \
        {t | j = i ∧ t ∈ Ioo (t₀ - min ε (1 / 2)) (t₀ + min ε (1 / 2))}) := by
      refine IsCompact.diff isCompact_Icc ?_
      by_cases hj : j = i
      · convert isOpen_Ioo (a := t₀ - min ε (1 / 2)) (b := t₀ + min ε (1 / 2)) using 1
        ext t
        simp [hj]
      · simp [hj]
    have := hK.eventually_forall_of_forall_eventually
      (P := fun (q : (ℝ × ℝ) × Space) t => H j (q.1, t) ≠ q.2) (x₀ := (p₀, H i (p₀, t₀)))
      fun t ht => by
        refine (isOpen_ne_fun ((hH j).continuous.comp ((continuous_fst.comp continuous_fst).prodMk
          continuous_snd)) (continuous_snd.comp continuous_fst)).mem_nhds fun e => ?_
        obtain ⟨rfl, k, hk⟩ := hinj _ _ _ _ _ e
        have ht' := ht.1
        simp only [mem_Icc] at ht'
        have hlt : |(k : ℝ)| < 1 := by
          rw [abs_lt]; constructor <;> linarith [ht'.1, ht'.2]
        obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
        refine ht.2 ⟨rfl, ?_⟩
        have : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
        simp only [Int.cast_zero, add_zero] at hk
        subst hk
        constructor <;> linarith
    filter_upwards [this] with q hq t ht habs
    exact hq t ⟨abs_le.1 habs |> fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, ht.2⟩
  filter_upwards [eventually_all.2 hfar] with q hq j t e
  set k : ℤ := -round (t - t₀)
  have hk : |t + k - t₀| ≤ 1 / 2 := by
    rw [show t + k - t₀ = t - t₀ - (round (t - t₀) : ℤ) by simp [k]; ring]
    exact abs_sub_round (t - t₀)
  by_contra h
  refine hq j (t + k) ⟨⟨by linarith [(abs_le.1 hk).1], by linarith [(abs_le.1 hk).2]⟩, fun hm => ?_⟩
    hk ?_
  · refine h ⟨hm.1, k, hεN ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hm.2.1, hm.2.2, min_le_left ε (1 / 2 : ℝ)]
  · rw [← e]
    simpa using ((hper j q.1).int_mul k t)

include hH hper hd hinj in
/-- A smooth function that reads the parameter of the points of the members near a given one. -/
theorem exists_parameter (i : Fin n) (p₀ : ℝ × ℝ) (t₀ : ℝ) :
    ∃ U ∈ 𝓝 (p₀, H i (p₀, t₀)), ∃ τ : (ℝ × ℝ) × Space → ℝ, ContDiffOn ℝ ∞ τ U ∧
      ∀ q ∈ U, ∀ j t, H j (q.1, t) = q.2 → j = i ∧ ∃ k : ℤ, τ q = t + k := by
  set v := deriv (fun t => H i (p₀, t)) t₀
  let ℓ : Space →L[ℝ] ℝ := innerSL ℝ v
  let g : (ℝ × ℝ) × ℝ → ℝ := fun z => ℓ (H i z)
  have hg : ContDiff ℝ ∞ g := ℓ.contDiff.comp (hH i)
  let G : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun z => (z.1, g z)
  have hG : ContDiff ℝ ∞ G := contDiff_fst.prodMk hg
  let Dg := fderiv ℝ g (p₀, t₀)
  have hDg : HasFDerivAt g Dg (p₀, t₀) := (hg.differentiable (by simp) _).hasFDerivAt
  have hc : Dg (0, 1) ≠ 0 := by
    have h₁ : HasDerivAt (fun t : ℝ => g (p₀, t)) (Dg (0, 1)) t₀ :=
      hDg.comp_hasDerivAt t₀ ((hasDerivAt_const t₀ p₀).prodMk (hasDerivAt_id t₀))
    have h₂ : HasDerivAt (fun t : ℝ => g (p₀, t)) (ℓ v) t₀ :=
      ℓ.hasFDerivAt.comp_hasDerivAt t₀ ((((hH i).comp (contDiff_const.prodMk contDiff_id)
        ).differentiable (by simp)) t₀).hasDerivAt
    rw [h₁.unique h₂]
    simp [ℓ, innerSL_apply_apply, v, hd]
  have hinj' : Injective ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod Dg).toLinearMap := by
    intro a b hab
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hab
    refine Prod.ext hab.1 (sub_eq_zero.1 ?_)
    have h0 : Dg (a - b) = 0 := by rw [map_sub, hab.2, sub_self]
    have hsplit : a - b = (a.2 - b.2) • ((0, 1) : (ℝ × ℝ) × ℝ) := by
      refine Prod.ext ?_ ?_
      · simpa using sub_eq_zero.2 hab.1
      · simp
    rw [hsplit, map_smul, smul_eq_zero] at h0
    exact h0.resolve_right hc
  let e : ((ℝ × ℝ) × ℝ) ≃L[ℝ] (ℝ × ℝ) × ℝ := (LinearEquiv.ofBijective _
    ⟨hinj', LinearMap.injective_iff_surjective.1 hinj'⟩).toContinuousLinearEquiv
  have hGD : HasFDerivAt G (e : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ) (p₀, t₀) :=
    (hasFDerivAt_fst (𝕜 := ℝ)).prodMk hDg
  let Φ := hG.contDiffAt.toOpenPartialHomeomorph G hGD (by simp)
  have hsrc : (p₀, t₀) ∈ Φ.source :=
    hG.contDiffAt.mem_toOpenPartialHomeomorph_source hGD (by simp)
  have hΦ : ⇑Φ = G := rfl
  obtain ⟨V, hV, hVs⟩ : ∃ V ∈ 𝓝 (p₀, g (p₀, t₀)), ContDiffOn ℝ ∞ Φ.symm V := by
    let good : Set ((ℝ × ℝ) × ℝ) := fderiv ℝ G ⁻¹' range ContinuousLinearEquiv.toContinuousLinearMap
    have hgood : IsOpen good :=
      ContinuousLinearEquiv.isOpen.preimage (hG.continuous_fderiv (by simp))
    refine ⟨_, (Φ.isOpen_inter_preimage_symm hgood).mem_nhds ⟨Φ.map_source hsrc, ?_⟩,
      fun z hz => ?_⟩
    · show Φ.symm (Φ (p₀, t₀)) ∈ good
      rw [Φ.left_inv hsrc]
      exact ⟨e, hGD.fderiv.symm⟩
    · obtain ⟨e', he'⟩ := hz.2
      refine (Φ.contDiffAt_symm hz.1 (f₀' := e') ?_ hG.contDiffAt).contDiffWithinAt
      rw [hΦ, he']
      exact (hG.differentiable (by simp) _).hasFDerivAt
  obtain ⟨A, hA, N, hN, hAN⟩ : ∃ A ∈ 𝓝 p₀, ∃ N ∈ 𝓝 t₀, A ×ˢ N ⊆ Φ.source := by
    have := Φ.open_source.mem_nhds hsrc
    rw [mem_nhds_prod_iff] at this
    exact this
  have hcont : Continuous fun q : (ℝ × ℝ) × Space => (q.1, ℓ q.2) :=
    continuous_fst.prodMk (ℓ.continuous.comp continuous_snd)
  refine ⟨_, inter_mem (inter_mem (eventually_near_parameter hH hper hinj i p₀ t₀ hN)
    (hcont.continuousAt.preimage_mem_nhds hV)) (continuous_fst.continuousAt.preimage_mem_nhds hA),
    fun q => (Φ.symm (q.1, ℓ q.2)).2, ?_, ?_⟩
  · exact (contDiff_snd.comp_contDiffOn (hVs.comp
      (contDiff_fst.prodMk (ℓ.contDiff.comp contDiff_snd)).contDiffOn fun q hq => hq.1.2))
  · rintro q ⟨⟨hq, -⟩, hqA⟩ j t e'
    obtain ⟨rfl, k, hk⟩ := hq j t e'
    refine ⟨rfl, k, ?_⟩
    have hz : (q.1, t + k) ∈ Φ.source := hAN ⟨hqA, hk⟩
    have : Φ (q.1, t + k) = (q.1, ℓ q.2) := by
      rw [hΦ, ← e']
      exact Prod.ext rfl (congrArg ℓ (by simpa using (hper j q.1).int_mul k t))
    show (Φ.symm (q.1, ℓ q.2)).2 = t + k
    rw [← this, Φ.left_inv hz]

variable {D : Fin n → (ℝ × ℝ) × ℝ → Space} {Z : Set (ℝ × ℝ)}

include hH hper hd hinj in
/-- A smooth periodic vector along the members, zero over a set of parameters, extends to a
smooth field, zero over that set. -/
theorem exists_field (hD : ∀ i, ContDiff ℝ ∞ (D i))
    (hDper : ∀ i p, Periodic (fun t => D i (p, t)) 1)
    (hDZ : ∀ i t p, p ∈ Z → D i (p, t) = 0) :
    ∃ X : (ℝ × ℝ) × Space → Space, ContDiff ℝ ∞ X ∧ (∀ p ∈ Z, ∀ x, X (p, x) = 0) ∧
      ∀ i p t, X (p, H i (p, t)) = D i (p, t) := by
  let T : (ℝ × ℝ) × Space → Set Space := fun q =>
    {v | (q.1 ∈ Z → v = 0) ∧ ∀ i t, H i (q.1, t) = q.2 → v = D i (q.1, t)}
  have hT : ∀ q, Convex ℝ (T q) := fun q v hv w hw a b _ _ hab =>
    ⟨fun h => by rw [hv.1 h, hw.1 h]; simp,
      fun i t ht => by rw [hv.2 i t ht, hw.2 i t ht, ← add_smul, hab, one_smul]⟩
  have hloc : ∀ q, ∃ U ∈ 𝓝 q, ∃ g : (ℝ × ℝ) × Space → Space,
      ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × Space) 𝓘(ℝ, Space) ∞ g U ∧ ∀ q' ∈ U, g q' ∈ T q' := by
    intro q
    by_cases hq : ∃ i t, H i (q.1, t) = q.2
    · obtain ⟨i, t₀, e⟩ := hq
      obtain ⟨U, hU, τ, hτ, hτU⟩ := exists_parameter hH hper hd hinj i q.1 t₀
      rw [e] at hU
      have hval : ∀ q' ∈ U, ∀ j t, H j (q'.1, t) = q'.2 → D i (q'.1, τ q') = D j (q'.1, t) :=
        fun q' hq' j t ht => by
          obtain ⟨rfl, k, hk⟩ := hτU q' hq' j t ht
          rw [hk]
          simpa using (hDper j q'.1).int_mul k t
      refine ⟨U, hU, fun q' => D i (q'.1, τ q'), ?_, fun q' hq' => ⟨fun hz => hDZ _ _ _ hz,
        fun j t ht => hval q' hq' j t ht⟩⟩
      rw [contMDiffOn_iff_contDiffOn]
      exact (hD i).comp_contDiffOn (contDiffOn_fst.prodMk hτ)
    · push Not at hq
      have hfree : ∀ᶠ q' in 𝓝 q, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, H i (q'.1, t) ≠ q'.2 :=
        eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
          (isOpen_ne_fun ((hH i).continuous.comp ((continuous_fst.comp continuous_fst).prodMk
            continuous_snd)) (continuous_snd.comp continuous_fst)).mem_nhds (hq i t)
      refine ⟨_, hfree, fun _ => 0, contMDiffOn_const, fun q' hq' => ⟨fun _ => rfl,
        fun i t ht => absurd ?_ (hq' i (Int.fract t)
          ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)⟩⟩
      rw [← ht]
      simpa only [Int.fract, mul_one] using (hper i q'.1).sub_int_mul_eq ⌊t⌋
  obtain ⟨X, hX⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, (ℝ × ℝ) × Space) hT hloc
  exact ⟨X, contMDiff_iff_contDiff.mp X.contMDiff, fun p hp x => (hX (p, x)).1 hp,
    fun i p t => (hX (p, H i (p, t))).2 i t rfl⟩

include hH hper hd hinj in
/-- **The motion of space along a family of links.** Over the unit square of its two parameters a
family of links is carried along the first by diffeomorphisms of space, smooth in all variables,
which are the identity where the second is at rest for all values of the first. -/
theorem exists_motion_of_family :
    ∃ Φ Ψ : ℝ → ℝ → Space → Space,
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × Space => Φ z.1 z.2.1 z.2.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × Space => Ψ z.1 z.2.1 z.2.2) ∧
      (∀ y x, Φ 0 y x = x) ∧ (∀ s y x, Ψ s y (Φ s y x) = x) ∧ (∀ s y x, Φ s y (Ψ s y x) = x) ∧
      (∀ s y x, (∀ i t s', H i ((s', y), t) = H i ((0, y), t)) → Φ s y x = x) ∧
      ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ t,
        Φ s y (H i ((0, y), t)) = H i ((s, y), t) := by
  let D : Fin n → (ℝ × ℝ) × ℝ → Space := fun i z => fderiv ℝ (H i) z ((1, 0), 0)
  have hD : ∀ i, ContDiff ℝ ∞ (D i) := fun i =>
    ((hH i).fderiv_right (by norm_num)).clm_apply contDiff_const
  have hcurve : ∀ i y t s, HasDerivAt (fun s => H i ((s, y), t)) (D i ((s, y), t)) s :=
    fun i y t s =>
    ((hH i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (((hasDerivAt_id s).prodMk (hasDerivAt_const s y)).prodMk (hasDerivAt_const s t))
  have hDper : ∀ i p, Periodic (fun t => D i (p, t)) 1 := fun i p t => by
    have h : (fun s => H i ((s, p.2), t + 1)) = fun s => H i ((s, p.2), t) :=
      funext fun s => hper i (s, p.2) t
    exact ((h ▸ hcurve i p.2 (t + 1) p.1).unique (hcurve i p.2 t p.1) :)
  let Z : Set (ℝ × ℝ) := {p | ∀ i t s, H i ((s, p.2), t) = H i ((0, p.2), t)}
  obtain ⟨X₀, hX₀, hXZ, hXD⟩ := exists_field hH hper hd hinj hD hDper
    (Z := Z) fun i t p hp => by
      have h : (fun s => H i ((s, p.2), t)) = fun _ => H i ((0, p.2), t) :=
        funext fun s => hp i t s
      exact (h ▸ hcurve i p.2 t p.1).unique (hasDerivAt_const _ _)
  obtain ⟨R, hR⟩ : ∃ R, ∀ i, ∀ z ∈ (Icc (-1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 2) ×ˢ Icc (0 : ℝ) 1,
      ‖H i z‖ ≤ R := by
    obtain ⟨R, hR⟩ := ((isCompact_iUnion fun i : Fin n =>
      (((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 2))).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1))).image (hH i).continuous).isBounded).exists_norm_le
    exact ⟨R, fun i z hz => hR _ (mem_iUnion.2 ⟨i, z, hz, rfl⟩)⟩
  let χ₁ : ContDiffBump (1 / 2 : ℝ) := ⟨3 / 2, 2, by norm_num, by norm_num⟩
  let χ₂ : ContDiffBump (0 : Space) := ⟨max R 1, max R 1 + 1, by positivity, by linarith⟩
  let X : (ℝ × ℝ) × Space → Space := fun q => (χ₁ q.1.1 * χ₁ q.1.2 * χ₂ q.2) • X₀ q
  have hXd : ContDiff ℝ ∞ X := (((χ₁.contDiff.comp (contDiff_fst.comp contDiff_fst)).mul
    (χ₁.contDiff.comp (contDiff_snd.comp contDiff_fst))).mul
      (χ₂.contDiff.comp contDiff_snd)).smul hX₀
  have hXc : HasCompactSupport X := by
    refine HasCompactSupport.intro (((isCompact_closedBall (1 / 2 : ℝ) 2).prod
      (isCompact_closedBall (1 / 2 : ℝ) 2)).prod (isCompact_closedBall (0 : Space) (max R 1 + 1)))
      fun q hq => ?_
    simp only [mem_prod, Metric.mem_closedBall, not_and_or, not_le] at hq
    rcases hq with (h | h) | h
    · simp [X, χ₁.zero_of_le_dist h.le]
    · simp [X, χ₁.zero_of_le_dist h.le]
    · simp [X, χ₂.zero_of_le_dist h.le]
  let W : ℝ × ℝ × Space → ℝ × ℝ × Space := fun z => (1, 0, X ((z.1, z.2.1), z.2.2))
  have hWd : ContDiff ℝ ∞ W := contDiff_const.prodMk (contDiff_const.prodMk (hXd.comp
    ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))))
  obtain ⟨K, hK⟩ := (hXd.of_le (by simp) : ContDiff ℝ 1 X).lipschitzWith_of_hasCompactSupport hXc
    one_ne_zero
  obtain ⟨B, hB⟩ := hXc.exists_bound_of_continuous hXd.continuous
  have hWK : LipschitzWith K W := LipschitzWith.of_dist_le_mul fun z z' => by
    have h := hK.dist_le_mul ((z.1, z.2.1), z.2.2) ((z'.1, z'.2.1), z'.2.2)
    simpa [W, Prod.dist_eq, max_assoc] using h
  have hWB : ∀ z, ‖W z‖ ≤ max 1 B := fun z => by
    simp only [W, Prod.norm_def, norm_one, norm_zero]
    exact max_le_max le_rfl (max_le ((norm_nonneg _).trans (hB ((z.1, z.2.1), z.2.2))) (hB _))
  obtain ⟨F, hF, hF0, hFadd, hFd⟩ :=
    exists_smoothFlow hWK (L := ⟨max 1 B, zero_le_one.trans (le_max_left _ _)⟩) hWB hWd
  have htime : ∀ z u, (F u z).1 = z.1 + u ∧ (F u z).2.1 = z.2.1 := by
    intro z
    have h₁ : ∀ u, HasDerivAt (fun u => (F u z).1 - u) 0 u := fun u => by
      have h := hasFDerivAt_fst.comp_hasDerivAt u (hFd z u)
      have h' := h.sub (hasDerivAt_id u)
      simp [W] at h'
      exact h'
    have h₂ : ∀ u, HasDerivAt (fun u => (F u z).2.1) 0 u := fun u => by
      have h := (hasFDerivAt_fst.comp (F u z) hasFDerivAt_snd).comp_hasDerivAt u (hFd z u)
      simpa [W, Function.comp_def] using h
    refine fun u => ⟨?_, ?_⟩
    · have := is_const_of_deriv_eq_zero (fun u => (h₁ u).differentiableAt) (fun u => (h₁ u).deriv)
        u 0
      simp [hF0] at this
      linarith
    · simpa [hF0] using
        is_const_of_deriv_eq_zero (fun u => (h₂ u).differentiableAt) (fun u => (h₂ u).deriv) u 0
  refine ⟨fun s y x => (F s (0, y, x)).2.2, fun s y x => (F (-s) (s, y, x)).2.2,
    (hF.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))).snd.snd,
    (hF.comp (contDiff_fst.neg.prodMk contDiff_id)).snd.snd,
    fun y x => by simp [hF0], fun s y x => ?_, fun s y x => ?_, fun s y x hy => ?_,
    fun i s hs y hy t => ?_⟩
  · have e : ((s, y, (F s (0, y, x)).2.2) : ℝ × ℝ × Space) = F s (0, y, x) :=
      Prod.ext (by simp [htime]) (Prod.ext (by simp [htime]) rfl)
    simp [e, ← hFadd, hF0]
  · have e : ((0, y, (F (-s) (s, y, x)).2.2) : ℝ × ℝ × Space) = F (-s) (s, y, x) :=
      Prod.ext (by simp [htime]) (Prod.ext (by simp [htime]) rfl)
    simp [e, ← hFadd, hF0]
  · have h := integralCurve_unique hWK (δ := fun u => ((u, y, x) : ℝ × ℝ × Space))
      (hFd (0, y, x)) (fun u => by
        have h0 : X ((u, y), x) = 0 := by simp [X, hXZ (u, y) hy x]
        simpa [W, h0] using
          (hasDerivAt_id u).prodMk ((hasDerivAt_const u y).prodMk (hasDerivAt_const u x)))
      (t₀ := 0) (hF0 _)
    exact congrArg (fun z : ℝ × ℝ × Space => z.2.2) (congrFun h s)
  · -- the family is an integral curve over the unit square
    let δ : ℝ → ℝ × ℝ × Space := fun u => (u, y, H i ((u, y), t))
    have hδ : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt δ (W (δ u)) u := fun u hu => by
      have h1 : χ₁ u = 1 := χ₁.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        constructor <;> simp only [χ₁] <;> linarith [hu.1, hu.2])
      have h2 : χ₁ y = 1 := χ₁.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        constructor <;> simp only [χ₁] <;> linarith [hy.1, hy.2])
      have h3 : χ₂ (H i ((u, y), t)) = 1 := χ₂.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff]
        refine le_trans ?_ (le_max_left R 1)
        rw [show H i ((u, y), t) = H i ((u, y), Int.fract t) by
          simpa only [Int.fract, mul_one] using ((hper i (u, y)).sub_int_mul_eq ⌊t⌋).symm]
        exact hR i _ ⟨⟨⟨by linarith [hu.1], by linarith [hu.2]⟩,
          ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)
      have hX : X ((u, y), H i ((u, y), t)) = D i ((u, y), t) := by
        simp [X, h1, h2, h3, hXD]
      show HasDerivAt δ (1, 0, X ((u, y), H i ((u, y), t))) u
      rw [hX]
      exact (hasDerivAt_id u).prodMk ((hasDerivAt_const u y).prodMk (hcurve i y t u))
    have h := integralCurve_eq_of_Icc hWK hδ (hFd (δ 0)) (hF0 _).symm s hs
    exact (congrArg (fun z : ℝ × ℝ × Space => z.2.2) h).symm
where
  /-- An integral curve over the unit interval is the global one from the same point. -/
  integralCurve_eq_of_Icc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → E}
      {K : ℝ≥0} {δ γ : ℝ → E} (hV : LipschitzWith K V)
      (hδ : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt δ (V (δ u)) u)
      (hγ : ∀ u, HasDerivAt γ (V (γ u)) u) (h0 : δ 0 = γ 0) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      δ s = γ s :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ => V) (s := fun _ => univ)
      (fun _ _ => hV.lipschitzOnWith) (fun u hu => (hδ u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hδ u (Ico_subset_Icc_self hu)).hasDerivWithinAt) (fun _ _ => trivial)
      (fun u _ => (hγ u).continuousAt.continuousWithinAt) (fun u _ => (hγ u).hasDerivWithinAt)
      (fun _ _ => trivial) h0 hs

end Canon.Link

end
