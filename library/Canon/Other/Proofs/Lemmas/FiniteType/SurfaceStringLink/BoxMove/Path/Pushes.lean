import Canon.Other.Proofs.Lemmas.Manifold.Link.Motion
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Displacement

/-!
# Motions of space that push points and directions

Finitely many moving points of an open set are carried by one motion, fixed outside a compact part
of the set, along any homotopy through distinct points. Finitely many directions at fixed points
are turned along any homotopy through nonzero vectors. Where the homotopy stands still, so does
the motion.

## Main results

* `Canon.exists_motion_of_displacement`
* `Canon.exists_motion_push`
* `Canon.exists_motion_turn`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- A motion of space is jointly smooth. -/
theorem LinkMotion.contDiff_space (T : LinkMotion (𝓡 3) V) :
    ContDiff ℝ ∞ fun p : ℝ × V => T.toFun p.1 p.2 := by
  have h := T.contMDiff_toFun
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiff

/-- A small family of displacements, zero at time `0`, is a motion. -/
theorem exists_motion_of_displacement {X : ℝ × V → V} (hX : ContDiff ℝ ∞ X)
    (hsmall : ∀ s x, ‖fderiv ℝ (fun y => X (s, y)) x‖ ≤ 1 / 2) (h0 : ∀ x, X (0, x) = 0) :
    ∃ T : LinkMotion (𝓡 3) V, ∀ s x, T.toFun s x = x + X (s, x) := by
  have hXs : ∀ s, ContDiff ℝ ∞ fun y => X (s, y) := fun s =>
    hX.comp (contDiff_const.prodMk contDiff_id)
  have hbd : ∀ s, Bijective (fun x => x + X (s, x)) ∧
      ∀ q, Injective (fderiv ℝ (fun x => x + X (s, x)) q) := fun s => by
    obtain ⟨A, B, -, -, hBA, hAB, -, hA1, -⟩ :=
      exists_displacement_isotopy (hXs s) fun x => by
        rw [← NNReal.coe_le_coe]; simpa using hsmall s x
    have e : (fun x => x + X (s, x)) = A 1 := funext fun x => (hA1 x).symm
    refine ⟨e ▸ ⟨LeftInverse.injective (hBA 1), RightInverse.surjective (hAB 1)⟩, fun q => ?_⟩
    have hd : HasFDerivAt (fun x => x + X (s, x)) _ q :=
      (hasFDerivAt_id q).fun_add ((hXs s).differentiable (by simp) q).hasFDerivAt
    rw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : v = -fderiv ℝ (fun y => X (s, y)) q v := eq_neg_of_add_eq_zero_left hv
    have h1 := ((fderiv ℝ (fun y => X (s, y)) q).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hsmall s q) (norm_nonneg v))
    rw [← norm_neg, ← hv'] at h1
    exact norm_le_zero_iff.1 (by linarith)
  obtain ⟨ψ, hψ, hψl, hψr⟩ := exists_inverse_family (φ := fun s x => x + X (s, x))
    (contDiff_snd.add hX) (fun s => (hbd s).1) fun s => (hbd s).2
  exact ⟨{
    toFun := fun s x => x + X (s, x)
    invFun := ψ
    contMDiff_toFun := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (contDiff_snd.add hX).contMDiff
    contMDiff_invFun := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hψ.contMDiff
    left_inv := hψl
    right_inv := hψr
    zero := fun x => by rw [h0, add_zero]
    boundary := fun s x hx => absurd BoundarylessManifold.isInteriorPoint
      ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint x).1 hx) },
    fun s x => rfl⟩

variable {ι : Type*} [Fintype ι]

/-- Moving points are carried along a homotopy through distinct points of an open set by a motion
fixed outside a compact part of the set, which rests when the homotopy does. -/
theorem exists_motion_push {H : ι → ℝ × ℝ → V} (hH : ∀ i, ContDiff ℝ ∞ (H i))
    (hclamp : ∀ s, ∃ s' ∈ Icc (0 : ℝ) 1, ∀ i u, H i (u, s) = H i (u, s'))
    (h0 : ∀ i u, H i (u, 0) = H i (0, 0)) {U : Set V} (hU : IsOpen U)
    (hmem : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, H i (u, s) ∈ U)
    (hne : ∀ i j, i ≠ j → ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, H i (u, s) ≠ H j (u, s)) :
    ∃ T : LinkMotion (𝓡 3) V,
      (∃ K ⊆ U, IsCompact K ∧ ∀ s, ∀ x ∉ K, T.toFun s x = x) ∧
      (∀ i s, T.toFun s (H i (0, s)) = H i (1, s)) ∧
      ∀ s, (∀ i u, H i (u, s) = H i (0, s)) → ∀ x, T.toFun s x = x := by
  classical
  set Q : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  -- room about the points
  have hS : IsCompact (⋃ i, H i '' Q) := isCompact_iUnion fun i => hQ.image (hH i).continuous
  obtain ⟨r, hr, hrU⟩ := hS.exists_cthickening_subset_open hU <| iUnion_subset fun i => by
    rintro _ ⟨q, hq, rfl⟩
    exact hmem i q.1 hq.1 q.2 hq.2
  have hsep : ∀ i j, ∃ δ > 0, i ≠ j → ∀ q ∈ Q, δ < ‖H i q - H j q‖ := fun i j => by
    by_cases hij : i = j
    · exact ⟨1, one_pos, fun h => absurd hij h⟩
    obtain ⟨δ, hδ, hle⟩ := hQ.exists_forall_le' (a := (0 : ℝ))
      ((hH i).continuous.sub (hH j).continuous).norm.continuousOn fun q hq =>
        norm_pos_iff.2 (sub_ne_zero.2 (hne i j hij q.1 hq.1 q.2 hq.2))
    exact ⟨δ / 2, half_pos hδ, fun _ q hq => (half_lt_self hδ).trans_le (hle q hq)⟩
  choose δ hδ hsep using hsep
  obtain ⟨ρ, hρ, hρr, hρδ⟩ : ∃ ρ > 0, 2 * ρ ≤ r ∧ ∀ i j, 2 * ρ ≤ δ i j := by
    have hev : ∀ᶠ ρ in 𝓝 (0 : ℝ), 2 * ρ ≤ r ∧ ∀ i j, 2 * ρ ≤ δ i j := by
      refine Eventually.and ?_ (eventually_all.2 fun i => eventually_all.2 fun j => ?_)
      · exact (eventually_le_nhds (half_pos hr)).mono fun ρ h => by linarith
      · exact (eventually_le_nhds (half_pos (hδ i j))).mono fun ρ h => by linarith
    obtain ⟨ρ, h, hρ⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
      eventually_mem_nhdsWithin).exists
    exact ⟨ρ, hρ, h⟩
  let χ : ContDiffBump (0 : V) := ⟨ρ, 2 * ρ, hρ, by linarith⟩
  obtain ⟨C, hC⟩ := (χ.contDiff : ContDiff ℝ ∞ χ).continuous_fderiv (by simp)
    |>.bounded_above_of_compact_support
    (χ.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  -- the size of a step
  have hLip : ∀ i, ∃ L : NNReal, LipschitzOnWith L (H i) Q := fun i =>
    ((hH i).of_le (by simp) : ContDiff ℝ 1 (H i)).contDiffOn.exists_lipschitzOnWith one_ne_zero
      ((convex_Icc 0 1).prod (convex_Icc 0 1)) hQ
  choose L hL using hLip
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * C * ∑ i, (L i : ℝ))
  have hM0 : (0 : ℝ) < M :=
    lt_of_le_of_lt (mul_nonneg (mul_nonneg two_pos.le hC0) (Finset.sum_nonneg fun i _ => (L i).2))
      hM
  -- the motions up to the time k / M
  suffices key : ∀ k ≤ M, ∃ T : LinkMotion (𝓡 3) V,
      (∀ s, ∀ x ∉ cthickening r (⋃ i, H i '' Q), T.toFun s x = x) ∧
      (∀ i s, T.toFun s (H i (0, s)) = H i ((k : ℝ) / M, s)) ∧
      ∀ s, (∀ i u, H i (u, s) = H i (0, s)) → ∀ x, T.toFun s x = x by
    obtain ⟨T, h1, h2, h3⟩ := key M le_rfl
    refine ⟨T, ⟨_, hrU, hS.cthickening, h1⟩, fun i s => ?_, h3⟩
    simpa [div_self hM0.ne'] using h2 i s
  intro k
  induction k with
  | zero =>
    exact fun _ => ⟨LinkMotion.refl (J := 𝓡 3) (M := V), fun _ _ _ => rfl,
      fun i s => by simp [LinkMotion.refl],
      fun _ _ _ => rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨T, hT1, hT2, hT3⟩ := ih (Nat.le_of_succ_le hk)
    have hu : (k : ℝ) / M ∈ Icc (0 : ℝ) 1 ∧ ((k + 1 : ℕ) : ℝ) / M ∈ Icc (0 : ℝ) 1 :=
      ⟨⟨by positivity, (div_le_one hM0).2 (by exact_mod_cast Nat.le_of_succ_le hk)⟩,
        by positivity, (div_le_one hM0).2 (by exact_mod_cast hk)⟩
    set a : ι → ℝ → V := fun i s => H i ((k : ℝ) / M, s)
    set b : ι → ℝ → V := fun i s => H i (((k + 1 : ℕ) : ℝ) / M, s)
    set X : ℝ × V → V := fun q => ∑ i, χ (q.2 - a i q.1) • (b i q.1 - a i q.1) with hXdef
    have ha : ∀ i, ContDiff ℝ ∞ (a i) := fun i => (hH i).comp (contDiff_const.prodMk contDiff_id)
    have hb : ∀ i, ContDiff ℝ ∞ (b i) := fun i => (hH i).comp (contDiff_const.prodMk contDiff_id)
    have hab : ∀ i s, ‖b i s - a i s‖ ≤ L i / M := fun i s => by
      obtain ⟨s', hs', e⟩ := hclamp s
      show ‖H i _ - H i _‖ ≤ _
      rw [e, e, ← dist_eq_norm]
      refine ((hL i).dist_le_mul _ ⟨hu.2, hs'⟩ _ ⟨hu.1, hs'⟩).trans_eq ?_
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, ← sub_div, Nat.cast_add,
        Nat.cast_one, add_sub_cancel_left, abs_of_pos (one_div_pos.2 hM0)]
      ring
    have hder : ∀ s x, HasFDerivAt (fun y => X (s, y)) (∑ i,
        (fderiv ℝ χ (x - a i s)).smulRight (b i s - a i s)) x := fun s x => by
      refine HasFDerivAt.fun_sum fun i _ => ?_
      have h := (((χ.contDiff : ContDiff ℝ ∞ χ).differentiable (by simp)
        (x - a i s)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const (a i s))).smul_const (b i s - a i s)
      simpa [comp_def] using h
    obtain ⟨S, hS'⟩ := exists_motion_of_displacement (X := X)
      (ContDiff.sum fun i _ => ((χ.contDiff : ContDiff ℝ ∞ χ).comp
        (contDiff_snd.sub ((ha i).comp contDiff_fst))).smul
          (((hb i).sub (ha i)).comp contDiff_fst))
      (fun s x => by
        rw [(hder s x).fderiv]
        calc _ ≤ ∑ i, ‖(fderiv ℝ χ (x - a i s)).smulRight (b i s - a i s)‖ := norm_sum_le _ _
          _ ≤ ∑ i, C * (L i / M) := Finset.sum_le_sum fun i _ => by
            rw [ContinuousLinearMap.norm_smulRight_apply]
            exact mul_le_mul (hC _) (hab i s) (norm_nonneg _) hC0
          _ ≤ 1 / 2 := by
            rw [← Finset.mul_sum, ← Finset.sum_div, ← mul_div_assoc, div_le_iff₀ hM0]
            linarith)
      fun x => Finset.sum_eq_zero fun i _ => by simp [a, b, h0 i]
    have hrest : ∀ s, (∀ i u, H i (u, s) = H i (0, s)) → ∀ x, X (s, x) = 0 := fun s hs x =>
      Finset.sum_eq_zero fun i _ => by simp [a, b, hs i]
    have hout : ∀ s, ∀ x ∉ cthickening r (⋃ i, H i '' Q), X (s, x) = 0 := fun s x hx =>
      Finset.sum_eq_zero fun i _ => by
        obtain ⟨s', hs', e⟩ := hclamp s
        rw [χ.zero_of_le_dist, zero_smul]
        rw [dist_zero_right, ← dist_eq_norm]
        by_contra h
        refine hx (mem_cthickening_of_dist_le x (a i s) r _ ?_ ((not_le.1 h).le.trans hρr))
        exact mem_iUnion.2 ⟨i, ((k : ℝ) / M, s'), ⟨hu.1, hs'⟩, (e i _).symm⟩
    have hpt : ∀ i s, a i s + X (s, a i s) = b i s := fun i s => by
      obtain ⟨s', hs', e⟩ := hclamp s
      simp only [hXdef]
      rw [Finset.sum_eq_single i (fun j _ hji => ?_) (by simp), sub_self,
        χ.one_of_mem_closedBall (mem_closedBall_self hρ.le), one_smul, add_sub_cancel]
      rw [χ.zero_of_le_dist, zero_smul]
      rw [dist_zero_right]
      have := hsep i j (Ne.symm hji) ((k : ℝ) / M, s') ⟨hu.1, hs'⟩
      rw [← e, ← e] at this
      exact (hρδ i j).trans this.le
    refine ⟨T.trans S, fun s x hx => ?_, fun i s => ?_, fun s hs x => ?_⟩
    · show S.toFun s (T.toFun s x) = x
      rw [hT1 s x hx, hS', hout s x hx, add_zero]
    · show S.toFun s (T.toFun s (H i (0, s))) = _
      rw [hT2, hS']
      exact hpt i s
    · show S.toFun s (T.toFun s x) = x
      rw [hT3 s hs, hS', hrest s hs, add_zero]

/-- Directions at fixed points are turned along a homotopy through nonzero vectors by a motion
fixed outside small balls about the points, which rests when the homotopy does. -/
theorem exists_motion_turn {m : ι → V} {ρ : ℝ} (hρ : 0 < ρ)
    (hm : ∀ i j, i ≠ j → 2 * ρ < ‖m i - m j‖) {H : ι → ℝ × ℝ → V}
    (hH : ∀ i, ContDiff ℝ ∞ (H i))
    (hclamp : ∀ s, ∃ s' ∈ Icc (0 : ℝ) 1, ∀ i u, H i (u, s) = H i (u, s'))
    (h0 : ∀ i u, H i (u, 0) = H i (0, 0))
    (hne : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, H i (u, s) ≠ 0) :
    ∃ T : LinkMotion (𝓡 3) V,
      (∀ s x, (∀ i, ρ < dist x (m i)) → T.toFun s x = x) ∧
      (∀ i s, T.toFun s (m i) = m i) ∧
      (∀ i s (c : ℝ → V) z₀, c z₀ = m i → HasDerivAt c (H i (0, s)) z₀ →
        HasDerivAt (fun z => T.toFun s (c z)) (H i (1, s)) z₀) ∧
      ∀ s, (∀ i u, H i (u, s) = H i (0, s)) → ∀ x, T.toFun s x = x := by
  classical
  set Q : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  let χ : ContDiffBump (0 : V) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  set g : V → V := fun y => χ y • y with hgdef
  have hg : ContDiff ℝ ∞ g := (χ.contDiff : ContDiff ℝ ∞ χ).smul contDiff_id
  obtain ⟨C, hC⟩ := (hg.continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((χ.hasCompactSupport.smul_right (f' := id)).fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hlow : ∀ i, ∃ ν > 0, ∀ q ∈ Q, ν ≤ ‖H i q‖ := fun i => by
    obtain ⟨ν, hν, hle⟩ := hQ.exists_forall_le' (a := (0 : ℝ)) (hH i).continuous.norm.continuousOn
      fun q hq => norm_pos_iff.2 (hne i q.1 hq.1 q.2 hq.2)
    exact ⟨ν, hν, hle⟩
  choose ν hν hlow using hlow
  have hLip : ∀ i, ∃ L : NNReal, LipschitzOnWith L (H i) Q := fun i =>
    ((hH i).of_le (by simp) : ContDiff ℝ 1 (H i)).contDiffOn.exists_lipschitzOnWith one_ne_zero
      ((convex_Icc 0 1).prod (convex_Icc 0 1)) hQ
  choose L hL using hLip
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * C * ∑ i, (L i : ℝ) / ν i)
  have hM0 : (0 : ℝ) < M := lt_of_le_of_lt (mul_nonneg (mul_nonneg two_pos.le hC0)
    (Finset.sum_nonneg fun i _ => div_nonneg (L i).2 (hν i).le)) hM
  suffices key : ∀ k ≤ M, ∃ T : LinkMotion (𝓡 3) V,
      (∀ s x, (∀ i, ρ < dist x (m i)) → T.toFun s x = x) ∧
      (∀ i s, T.toFun s (m i) = m i) ∧
      (∀ i s (c : ℝ → V) z₀, c z₀ = m i → HasDerivAt c (H i (0, s)) z₀ →
        HasDerivAt (fun z => T.toFun s (c z)) (H i ((k : ℝ) / M, s)) z₀) ∧
      ∀ s, (∀ i u, H i (u, s) = H i (0, s)) → ∀ x, T.toFun s x = x by
    obtain ⟨T, h1, h2, h3, h4⟩ := key M le_rfl
    exact ⟨T, h1, h2, by simpa [div_self hM0.ne'] using h3, h4⟩
  intro k
  induction k with
  | zero =>
    exact fun _ => ⟨LinkMotion.refl (J := 𝓡 3) (M := V), fun _ _ _ => rfl, fun _ _ => rfl,
      fun i s c z₀ _ hc => by simpa [LinkMotion.refl] using hc, fun _ _ _ => rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨T, hT1, hT2, hT3, hT4⟩ := ih (Nat.le_of_succ_le hk)
    have hu : (k : ℝ) / M ∈ Icc (0 : ℝ) 1 ∧ ((k + 1 : ℕ) : ℝ) / M ∈ Icc (0 : ℝ) 1 :=
      ⟨⟨by positivity, (div_le_one hM0).2 (by exact_mod_cast Nat.le_of_succ_le hk)⟩,
        by positivity, (div_le_one hM0).2 (by exact_mod_cast hk)⟩
    set a : ι → ℝ → V := fun i s => H i ((k : ℝ) / M, s)
    set b : ι → ℝ → V := fun i s => H i (((k + 1 : ℕ) : ℝ) / M, s)
    have ha : ∀ i, ContDiff ℝ ∞ (a i) := fun i => (hH i).comp (contDiff_const.prodMk contDiff_id)
    have hb : ∀ i, ContDiff ℝ ∞ (b i) := fun i => (hH i).comp (contDiff_const.prodMk contDiff_id)
    have ha0 : ∀ i s, ν i ≤ ‖a i s‖ := fun i s => by
      obtain ⟨s', hs', e⟩ := hclamp s
      show ν i ≤ ‖H i _‖
      rw [e]; exact hlow i _ ⟨hu.1, hs'⟩
    set A : ι → ℝ → V →L[ℝ] V := fun i s =>
      ((‖a i s‖ ^ 2)⁻¹ • innerSL ℝ (a i s)).smulRight (b i s - a i s)
    have hA : ∀ i s, ‖A i s‖ ≤ L i / ν i / M := fun i s => by
      obtain ⟨s', hs', e⟩ := hclamp s
      have hab : ‖b i s - a i s‖ ≤ L i / M := by
        show ‖H i _ - H i _‖ ≤ _
        rw [e, e, ← dist_eq_norm]
        refine ((hL i).dist_le_mul _ ⟨hu.2, hs'⟩ _ ⟨hu.1, hs'⟩).trans_eq ?_
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, ← sub_div, Nat.cast_add,
          Nat.cast_one, add_sub_cancel_left, abs_of_pos (one_div_pos.2 hM0)]
        ring
      have hpos := (hν i).trans_le (ha0 i s)
      simp only [A, ContinuousLinearMap.norm_smulRight_apply, norm_smul, innerSL_apply_norm,
        norm_inv, norm_pow, norm_norm]
      rw [show (‖a i s‖ ^ 2)⁻¹ * ‖a i s‖ = ‖a i s‖⁻¹ by field_simp]
      calc ‖a i s‖⁻¹ * ‖b i s - a i s‖ ≤ (ν i)⁻¹ * (L i / M) :=
            mul_le_mul (inv_anti₀ (hν i) (ha0 i s)) hab (norm_nonneg _) (inv_nonneg.2 (hν i).le)
        _ = L i / ν i / M := by ring
    set X : ℝ × V → V := fun q => ∑ i,
      ((‖a i q.1‖ ^ 2)⁻¹ * ⟪a i q.1, g (q.2 - m i)⟫) • (b i q.1 - a i q.1) with hXdef
    have hXA : ∀ s, (fun y => X (s, y)) = fun y => ∑ i, A i s (g (y - m i)) := fun s =>
      funext fun y => Finset.sum_congr rfl fun i _ => by simp [A]
    have hXs : ContDiff ℝ ∞ X := ContDiff.sum fun i _ =>
      ((((contDiff_norm_sq ℝ).comp ((ha i).comp contDiff_fst)).inv fun q => by
        exact pow_ne_zero 2 ((hν i).trans_le (ha0 i q.1)).ne').mul
          (((ha i).comp contDiff_fst).inner ℝ (hg.comp (contDiff_snd.sub contDiff_const)))).smul
        (((hb i).sub (ha i)).comp contDiff_fst)
    obtain ⟨S, hS'⟩ := exists_motion_of_displacement hXs
      (fun s x => by
        have hd : HasFDerivAt (fun y => X (s, y))
            (∑ i, (A i s).comp (fderiv ℝ g (x - m i))) x := by
          rw [hXA]
          refine HasFDerivAt.fun_sum fun i _ => (A i s).hasFDerivAt.comp x ?_
          simpa [comp_def] using ((hg.differentiable (by simp) (x - m i)).hasFDerivAt.comp x
            ((hasFDerivAt_id x).sub_const (m i)))
        rw [hd.fderiv]
        calc _ ≤ ∑ i, ‖(A i s).comp (fderiv ℝ g (x - m i))‖ := norm_sum_le _ _
          _ ≤ ∑ i, L i / ν i / M * C := Finset.sum_le_sum fun i _ =>
            ((A i s).opNorm_comp_le _).trans (mul_le_mul (hA i s) (hC _) (norm_nonneg _)
              ((norm_nonneg _).trans (hA i s)))
          _ ≤ 1 / 2 := by
            rw [← Finset.sum_mul, ← Finset.sum_div, div_mul_eq_mul_div, div_le_iff₀ hM0]
            linarith)
      fun x => Finset.sum_eq_zero fun i _ => by simp [a, b, h0 i]
    have hXm : ∀ i s, X (s, m i) = 0 := fun i s => Finset.sum_eq_zero fun j _ => by
      rcases eq_or_ne j i with rfl | hji
      · simp [g]
      · have : χ (m i - m j) = 0 := χ.zero_of_le_dist (by
          rw [dist_zero_right]; linarith [hm i j hji.symm])
        simp [g, this]
    refine ⟨T.trans S, fun s x hx => ?_, fun i s => ?_, fun i s c z₀ hcz hc => ?_,
      fun s hs x => ?_⟩
    · show S.toFun s (T.toFun s x) = x
      rw [hT1 s x hx, hS', add_eq_left]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : χ (x - m i) = 0 := χ.zero_of_le_dist (by
        rw [dist_zero_right, ← dist_eq_norm]; exact (hx i).le)
      simp [g, this]
    · show S.toFun s (T.toFun s (m i)) = m i
      rw [hT2, hS', hXm, add_zero]
    · show HasDerivAt (fun z => S.toFun s (T.toFun s (c z))) _ z₀
      have hd := hT3 i s c z₀ hcz hc
      have hTc : T.toFun s (c z₀) = m i := by rw [hcz, hT2]
      have hnear : ∀ᶠ z in 𝓝 z₀, S.toFun s (T.toFun s (c z)) =
          T.toFun s (c z) + A i s (T.toFun s (c z) - m i) := by
        filter_upwards [hd.continuousAt.preimage_mem_nhds
          (hTc.symm ▸ ball_mem_nhds (m i) (half_pos hρ))] with z hz
        have hz' : dist (T.toFun s (c z)) (m i) < ρ / 2 := hTc ▸ hz
        rw [hS', show X (s, T.toFun s (c z)) = _ from congrFun (hXA s) _]
        congr 1
        rw [Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)]
        · have : χ (T.toFun s (c z) - m i) = 1 := χ.one_of_mem_closedBall (by
            rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]; exact hz'.le)
          simp [g, this]
        · have : χ (T.toFun s (c z) - m j) = 0 := χ.zero_of_le_dist (by
            rw [dist_zero_right, ← dist_eq_norm]
            have h1 := hm i j hji.symm
            rw [← dist_eq_norm] at h1
            linarith [dist_triangle (m i) (T.toFun s (c z)) (m j),
              dist_comm (m i) (T.toFun s (c z))])
          simp [g, this]
      refine HasDerivAt.congr_of_eventuallyEq ?_ hnear
      refine (hd.add ((A i s).hasFDerivAt.comp_hasDerivAt z₀ (hd.sub_const (m i)))).congr_deriv ?_
      have hpos := (hν i).trans_le (ha0 i s)
      change a i s + A i s (a i s) = b i s
      simp [A, inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne')]
    · show S.toFun s (T.toFun s x) = x
      rw [hT4 s hs, hS', add_eq_left]
      exact Finset.sum_eq_zero fun i _ => by simp [a, b, hs i]

end Canon
