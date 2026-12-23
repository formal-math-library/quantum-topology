/-
The region of the model of a diagram.
-/
import Canon.Lemmas.Sutured.DiagramModel.Integral

/-!
# The region of the model

The product of a surface and the line with handles contains a compact region with regular edge,
whose middle level is a given compact part of the surface.

## Main definitions

* `Sutured.DiagramModel.IsShell a ρ`: the function `ρ` bounds a compact part of the surface.

## Main results

* `Sutured.DiagramModel.IsShell.exists_region`
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.DiagramModel

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}

/-- The function `ρ` vanishes on the tubes and bounds the compact part `ρ ≤ 1` of the surface. -/
structure IsShell (a : ι → Circle × ℝ → S) (ρ : S → ℝ) : Prop where
  /-- The function is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ρ
  /-- It is not negative. -/
  nonneg : ∀ y, 0 ≤ ρ y
  /-- It vanishes on the tubes. -/
  apply_tube : ∀ i z, ρ (a i z) = 0
  /-- It bounds a compact part. -/
  isCompact : IsCompact {y | ρ y ≤ 1}
  /-- It is regular near the edge of this part. -/
  regular : ∀ y, 3 / 4 ≤ ρ y → ρ y ≤ 1 → mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ρ y ≠ 0

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {a : ι → Circle × ℝ → S} {ε : ι → ℝ} {j : S × ℝ → N}
  {k : ι → ℂ × ℝ → N} {s : N → ℝ} {ρ : S → ℝ}

/-- Points of a handle at bounded distance from the circle and bounded height are near the
middle. -/
theorem mem_closedBall_of_saddle {p : ℂ × ℝ} (h1 : |‖p.1‖ * p.2| ≤ 1 / 2)
    (h2 : |p.2 ^ 2 - ‖p.1‖ ^ 2| ≤ 1) : p ∈ Metric.closedBall (0 : ℂ × ℝ) 2 := by
  have h3 : (p.2 ^ 2 + ‖p.1‖ ^ 2) ^ 2 ≤ 2 := by
    have e1 : (p.2 ^ 2 - ‖p.1‖ ^ 2) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) h2
    have e2 : (‖p.1‖ * p.2) ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith
  have h4 : p.2 ^ 2 + ‖p.1‖ ^ 2 ≤ 2 := by nlinarith [sq_nonneg (p.2 ^ 2 + ‖p.1‖ ^ 2)]
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
  exact ⟨by nlinarith [norm_nonneg p.1, sq_nonneg p.2],
    abs_le.2 ⟨by nlinarith [sq_nonneg ‖p.1‖], by nlinarith [sq_nonneg ‖p.1‖]⟩⟩

/-- An exponent is at most one in absolute value where the exponential is between `1 / 2` and
`2`. -/
theorem abs_le_one_of_exp_mem {u : ℝ} (h1 : 1 / 2 ≤ Real.exp u) (h2 : Real.exp u ≤ 2) :
    |u| ≤ 1 := by
  refine abs_le.2 ⟨?_, by linarith [Real.add_one_le_exp u]⟩
  have h3 : Real.exp (-u) ≤ 2 := by
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) h1).trans_eq (by norm_num)
  linarith [Real.add_one_le_exp (-u)]

/-- The region is compact. -/
theorem isCompact_region [Finite ι] (h : IsSignedTubes a ε) (P : IsModelSpace a ε j k)
    (hs : Continuous s) (hsj : ∀ x ∉ slits a ε, s (j x) = x.2)
    (hsk : ∀ i p, s (k i p) = ε i * Real.exp (p.2 ^ 2 - ‖p.1‖ ^ 2)) (hρ : IsShell a ρ)
    {R : N → ℝ} (hR : Continuous R) (hRj : ∀ x ∉ slits a ε, R (j x) = ρ x.1)
    (hRk : ∀ i p, R (k i p) = 0) : IsCompact {m | 0 ≤ 1 - R m - s m ^ 2 / 4} := by
  let B : Set (S × ℝ) := ⋃ i, {x | x.1 ∈ a i '' {z | |z.2| < 1 / 2} ∧ 1 / 2 < ε i * x.2}
  have hB : IsOpen B := isOpen_iUnion fun i =>
    (((h.isLocalDiffeomorph i).isOpenMap _ (isOpen_lt continuous_snd.abs continuous_const)).preimage
      continuous_fst).inter (isOpen_lt continuous_const (continuous_const.mul continuous_snd))
  have hsB : slits a ε ⊆ B := fun x ⟨i, z, hz, ht⟩ =>
    mem_iUnion.2 ⟨i, ⟨(z, 0), by norm_num, hz⟩, by linarith⟩
  have hK : IsCompact (({y | ρ y ≤ 1} ×ˢ Icc (-2 : ℝ) 2) \ B) :=
    (hρ.isCompact.prod isCompact_Icc).diff hB
  have hj : ContinuousOn j (({y | ρ y ≤ 1} ×ˢ Icc (-2 : ℝ) 2) \ B) := fun x hx =>
    (P.isLocalDiffeomorphAt x fun h' => hx.2 (hsB h')).contMDiffAt.continuousAt.continuousWithinAt
  refine ((hK.image_of_continuousOn hj).union (isCompact_iUnion fun i =>
    (isCompact_closedBall (0 : ℂ × ℝ) 2).image
      (P.isLocalDiffeomorph i).contMDiff.continuous)).of_isClosed_subset
    (isClosed_le continuous_const ((continuous_const.sub hR).sub ((hs.pow 2).div_const 4)))
    fun m hm => ?_
  have hm' : 0 ≤ 1 - R m - s m ^ 2 / 4 := hm
  rcases P.cover m with ⟨x, hx, rfl⟩ | ⟨i, p, hp, rfl⟩
  · rw [hsj x hx, hRj x hx] at hm'
    have h0 := hρ.nonneg x.1
    have hx2 : x.2 ∈ Icc (-2 : ℝ) 2 := ⟨by nlinarith, by nlinarith⟩
    by_cases hxB : x ∈ B
    · obtain ⟨i, ⟨z, hz, hzx⟩, ht⟩ := mem_iUnion.1 hxB
      have ht2 : ε i * x.2 ≤ 2 := by
        rcases h.eq_or_eq_neg i with h1 | h1 <;> rw [h1] <;> linarith [hx2.1, hx2.2]
      have hq : (z, x.2) ∈ saddleSet (ε i) := ⟨by change 0 < ε i * x.2; linarith, fun hz0 =>
        not_le.1 fun h1 => hx ⟨i, z.1, by rw [← hzx, ← show z.2 = 0 from hz0], h1⟩⟩
      obtain ⟨hp0, hp⟩ := saddleMap_saddleInv (h.mul_self i) hq
      have hpx : handleMap a ε i (saddleInv (ε i) (z, x.2)) = x := by
        rw [handleMap, hp]
        exact Prod.ext hzx rfl
      refine Or.inr (mem_iUnion.2 ⟨i, saddleInv (ε i) (z, x.2), mem_closedBall_of_saddle ?_ ?_,
        by rw [P.apply_eq i _ hp0, hpx]⟩)
      · rw [show ‖(saddleInv (ε i) (z, x.2)).1‖ * (saddleInv (ε i) (z, x.2)).2 = z.2 from
          congrArg (fun q => q.1.2) hp]
        exact le_of_lt hz
      · have h1 := mul_saddleMap_snd (h.mul_self i) (saddleInv (ε i) (z, x.2))
        rw [hp] at h1
        exact abs_le_one_of_exp_mem (h1 ▸ ht.le) (h1 ▸ ht2)
    · exact Or.inl ⟨x, ⟨⟨by change ρ x.1 ≤ 1; nlinarith [sq_nonneg x.2], hx2⟩, hxB⟩, rfl⟩
  · have hp0 : p.1 = 0 := hp
    refine Or.inr (mem_iUnion.2 ⟨i, p, mem_closedBall_of_saddle ?_ ?_, rfl⟩)
    · rw [hp0, norm_zero, zero_mul, abs_zero]
      norm_num
    rw [hRk, hsk, mul_pow, sq (ε i), h.mul_self, one_mul] at hm'
    refine abs_le_one_of_exp_mem ?_ (by nlinarith [Real.exp_pos (p.2 ^ 2 - ‖p.1‖ ^ 2)])
    rw [hp0, norm_zero]
    have h1 := Real.one_le_exp (sq_nonneg p.2)
    norm_num
    linarith

/-- **The region**: the function `H` is positive inside the region and zero on its edge, which is
regular and transverse to the level near the middle level. -/
theorem IsShell.exists_region [Finite ι] [IsManifold (𝓡 3) ∞ N] (hρ : IsShell a ρ)
    (h : IsSignedTubes a ε) (P : IsModelSpace a ε j k) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hsj : ∀ x ∉ slits a ε, s (j x) = x.2)
    (hsk : ∀ i p, s (k i p) = ε i * Real.exp (p.2 ^ 2 - ‖p.1‖ ^ 2))
    {V : N → EuclideanSpace ℝ (Fin 3)} (hV : IsVertical a ε j k s V) :
    ∃ H R : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ R ∧ (∀ x ∉ slits a ε, R (j x) = ρ x.1) ∧
      (∀ i p, R (k i p) = 0) ∧ (∀ m, H m = 1 - R m - s m ^ 2 / 4) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H ∧ IsCompact {m | 0 ≤ H m} ∧
      (∀ m, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H m (V m)) =
        -(s m / 2 * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s m (V m)))) ∧
      (∀ m, H m = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H m ≠ 0) ∧
      ∀ m, H m = 0 → |2 * s m| ≤ 1 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (H x, 2 * s x)) m) := by
  obtain ⟨R, hRj, hRk, hR⟩ := hV.exists_integral P hρ.contMDiff (T := univ) (φ := fun _ _ => 0)
    (fun _ _ => contDiff_const) fun i _ z => hρ.apply_tube i z
  replace hRk : ∀ i p, R (k i p) = 0 := fun i p => hRk i (mem_univ i) p
  have hRs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ R := fun m => (hR m fun i hi => (hi (mem_univ i)).elim).1
  have hRV : ∀ m, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) R m (V m)) = 0 := fun m =>
    (hR m fun i hi => (hi (mem_univ i)).elim).2
  have hHs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun m => 1 - R m - s m ^ 2 / 4 :=
    (contMDiff_const.sub hRs).sub ((contDiff_id.pow 2).div_const 4 |>.contMDiff.comp hs)
  obtain ⟨DR, hDR⟩ : ∃ L : N → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      ∀ m, L m = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) R m := ⟨fun m => mfderiv (𝓡 3) 𝓘(ℝ, ℝ) R m, fun _ => rfl⟩
  obtain ⟨Ds, hDs⟩ : ∃ L : N → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      ∀ m, L m = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s m := ⟨fun m => mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s m, fun _ => rfl⟩
  have hD : ∀ m, HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun m => 1 - R m - s m ^ 2 / 4) m
      (-DR m - (s m / 2) • Ds m) := fun m => by
    have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) R m (DR m) :=
      hDR m ▸ ((hRs m).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) s m (Ds m) :=
      hDs m ▸ ((hs m).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun x => s x ^ 2 / 4) m ((s m / 2) • Ds m) := by
      refine (((hasDerivAt_pow 2 (s m)).div_const 4).hasFDerivAt.hasMFDerivAt.comp m
        h2).congr_mfderiv (ContinuousLinearMap.ext fun v => ?_)
      change Ds m v * (((2 : ℕ) : ℝ) * s m ^ (2 - 1) / 4) = s m / 2 * Ds m v
      norm_num
      ring
    exact (((hasMFDerivAt_const (1 : ℝ) m).sub h1).sub h3).congr_mfderiv
      (congrArg (· - (s m / 2) • Ds m) (zero_sub (DR m)))
  have h2s : ∀ m, HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => 2 * s y) m ((2 : ℝ) • Ds m) := fun m =>
    (hDs m ▸ ((hs m).mdifferentiableAt (by simp)).hasMFDerivAt).const_smul 2
  obtain ⟨L, hL⟩ : ∃ L : N → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ,
      ∀ m, L m = mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (1 - R y - s y ^ 2 / 4, 2 * s y)) m :=
    ⟨fun m => mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (1 - R y - s y ^ 2 / 4, 2 * s y)) m,
      fun _ => rfl⟩
  have hL' : ∀ m v, L m v = (-DR m v - s m / 2 * Ds m v, 2 * Ds m v) := fun m v => by
    have hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (1 - R y - s y ^ 2 / 4, 2 * s y)) m :=
      (hD m).mdifferentiableAt.prodMk_space (h2s m).mdifferentiableAt
    rw [hL]
    refine Prod.ext ?_ ?_
    · have h1 := mfderiv_comp_apply m
        (ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt.mdifferentiableAt hF v
      rw [mfderiv_eq_fderiv, (ContinuousLinearMap.fst ℝ ℝ ℝ).fderiv] at h1
      exact h1.symm.trans (DFunLike.congr_fun (hD m).mfderiv v)
    · have h1 := mfderiv_comp_apply m
        (ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt.mdifferentiableAt hF v
      rw [mfderiv_eq_fderiv, (ContinuousLinearMap.snd ℝ ℝ ℝ).fderiv] at h1
      exact h1.symm.trans (DFunLike.congr_fun (h2s m).mfderiv v)
  have hRV' : ∀ m, DR m (V m) = 0 := fun m => hDR m ▸ hRV m
  have hsur : ∀ m, 1 - R m - s m ^ 2 / 4 = 0 → |2 * s m| ≤ 1 → Surjective (L m) := by
    intro m hm hm2
    have hs2 : s m ^ 2 ≤ 1 / 4 := by
      have := (sq_le_one_iff_abs_le_one (2 * s m)).2 hm2
      nlinarith
    have hR0 : ∀ i p, k i p ≠ m := fun i p hp => by
      rw [← hp, hRk, hp] at hm
      linarith
    obtain ⟨x, hx, rfl⟩ := (P.cover m).resolve_right fun ⟨i, p, _, hp⟩ => hR0 i p hp
    have hρx := hRj x hx
    obtain ⟨u, hu⟩ : ∃ u : ℂ, (show ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ρ x.1 u) ≠ 0 := by
      by_contra! h0
      exact hρ.regular x.1 (by linarith) (by linarith [sq_nonneg (s (j x))])
        (ContinuousLinearMap.ext h0)
    have hjd := (P.isLocalDiffeomorphAt x hx).contMDiffAt.mdifferentiableAt (n := ∞) (by simp)
    have hev : ∀ {f : N → ℝ} {g : S × ℝ → ℝ}, (∀ x ∉ slits a ε, f (j x) = g x) →
        f ∘ j =ᶠ[𝓝 x] g := fun hfg =>
      eventually_of_mem (P.isClosed.isOpen_compl.mem_nhds hx) hfg
    obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin 3),
        w = mfderiv lineModel (𝓡 3) j x ((u, 0) : ℂ × ℝ) := ⟨_, rfl⟩
    have hRw : DR (j x) w ≠ 0 := by
      have h1 := mfderiv_comp_apply x ((hRs (j x)).mdifferentiableAt (by simp)) hjd
        ((u, 0) : ℂ × ℝ)
      have h2 := mfderiv_comp_apply x ((hρ.contMDiff x.1).mdifferentiableAt (by simp))
        (mdifferentiableAt_fst (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ))) ((u, 0) : ℂ × ℝ)
      rw [(hev hRj).mfderiv_eq] at h1
      rw [mfderiv_fst] at h2
      rw [hDR, hw]
      exact fun h0 => hu (h2.symm.trans (h1.trans h0))
    have hsw : Ds (j x) w = 0 := by
      have h1 := mfderiv_comp_apply x ((hs (j x)).mdifferentiableAt (by simp)) hjd
        ((u, 0) : ℂ × ℝ)
      rw [(hev hsj).mfderiv_eq, mfderiv_snd] at h1
      rw [hDs, hw]
      exact h1.symm
    have hsV : 0 < Ds (j x) (V (j x)) := hDs (j x) ▸ hV.increases _ fun i => hR0 i 0
    rintro ⟨p, q⟩
    refine ⟨(-(p + s (j x) * q / 4) / DR (j x) w) • w +
      (q / (2 * Ds (j x) (V (j x)))) • V (j x), ?_⟩
    rw [hL']
    simp only [map_add, map_smul, smul_eq_mul, hsw, hRV', mul_zero, add_zero, zero_add]
    refine Prod.ext ?_ ?_
    · field_simp
      ring
    · field_simp
  have hH : ∀ m v, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun m => 1 - R m - s m ^ 2 / 4) m v) =
      -DR m v - s m / 2 * Ds m v := fun m v => DFunLike.congr_fun (hD m).mfderiv v
  refine ⟨fun m => 1 - R m - s m ^ 2 / 4, R, hRs, hRj, hRk, fun _ => rfl, hHs,
    isCompact_region h P hs.continuous hsj hsk hρ hRs.continuous hRj hRk, fun m => ?_,
    fun m (hm : 1 - R m - s m ^ 2 / 4 = 0) h0 => ?_, fun m hm hm2 => ?_⟩
  · refine (hH m (V m)).trans ?_
    rw [hRV', neg_zero, zero_sub, hDs]
    rfl
  · by_cases h2 : |2 * s m| ≤ 1
    · obtain ⟨v, hv⟩ := hsur m hm h2 (1, 0)
      have h3 := (hH m v).symm.trans (DFunLike.congr_fun h0 v)
      rw [hL'] at hv
      exact one_ne_zero (α := ℝ) ((congrArg Prod.fst hv).symm.trans h3)
    · have hs0 : s m ≠ 0 := fun hs0 => h2 (by rw [hs0, mul_zero, abs_zero]; exact zero_le_one)
      have h3 := (hH m (V m)).symm.trans (DFunLike.congr_fun h0 (V m))
      rw [hRV', neg_zero, zero_sub] at h3
      refine (mul_ne_zero (div_ne_zero hs0 two_ne_zero) ?_) (neg_eq_zero.1 h3)
      rw [hDs]
      refine (hV.increases m fun i hi => ?_).ne'
      rw [← hi, hRk, hsk] at hm
      have h4 := h.mul_self i
      simp at hm
      nlinarith
  · have h3 := hsur m hm hm2
    rw [hL] at h3
    exact h3

end Sutured.DiagramModel

end
