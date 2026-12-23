/-
A corner of a curve of a level cut by a small perturbation.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BridgePair
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LevelDisc

/-!
# Corners of curves of a level

A curve of a regular level which rests on an interval at a point between two regular arcs that do
not leave the point in one direction is moved within any neighbourhood of the point to a regular
embedded curve: in a disc round the point a linear function rises along both arcs, and a small
multiple of a bump which rises over the rest is added to it.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_pos_functional`
* `Manifold3.SeifertIsotopy.Thin.exists_cornerCut`
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- Two vectors of the plane which are not opposite are positive on some linear function. -/
theorem exists_pos_functional {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : ∀ c : ℝ, 0 < c → v ≠ -(c • u)) :
    ∃ (ℓ : ℂ →L[ℝ] ℝ) (n : ℂ), ℓ n = 1 ∧ 0 < ℓ u ∧ 0 < ℓ v := by
  have hu' := norm_pos_iff.2 hu
  have hv' := norm_pos_iff.2 hv
  have hkey : -(‖u‖ * ‖v‖) < inner ℝ u v := by
    have h := real_inner_le_norm (-u) v
    rw [inner_neg_left, norm_neg] at h
    refine lt_of_le_of_ne (by linarith) fun he => hne (‖v‖ / ‖u‖) (div_pos hv' hu') ?_
    have h2 : ‖v‖ • (-u) = ‖u‖ • v := by
      have := (inner_eq_norm_mul_iff_real (x := -u) (y := v)).1 (by
        rw [inner_neg_left, norm_neg]; linarith)
      rwa [norm_neg] at this
    rw [div_eq_inv_mul, mul_smul, ← smul_neg, ← smul_neg, h2, inv_smul_smul₀ hu'.ne']
  set w : ℂ := ‖v‖ • u + ‖u‖ • v
  have h1 : 0 < inner ℝ w u := by
    simp only [w, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm u v]
    nlinarith
  have h2 : 0 < inner ℝ w v := by
    simp only [w, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    nlinarith
  refine ⟨innerSL ℝ w, (inner ℝ w u)⁻¹ • u, ?_, h1, h2⟩
  rw [map_smul, smul_eq_mul]
  exact inv_mul_cancel₀ h1.ne'

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {h : M → ℝ} {T : ℝ}

/-- **A corner is cut.** The curve `W` of the level rests at `P` on `[l₁, l₂]`, comes there along
`A` and leaves along `B`. In any neighbourhood of `P` it is moved through curves of the level to
one which is regular round the rest and meets itself there at no two times. -/
theorem exists_cornerCut (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {W A B : ℝ → M}
    (hW : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ W) (hA : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ A)
    (hB : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ B) (hWt : ∀ z ∈ Icc (-1 : ℝ) 1, h (W z) = T)
    {P : M} (hA1 : A 1 = P) (hB1 : B (-1) = P) (hAv : curveVelocity A 1 ≠ 0)
    (hBv : curveVelocity B (-1) ≠ 0)
    (hne : ∀ c : ℝ, 0 < c → curveVelocity B (-1) ≠ -(c • curveVelocity A 1))
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h P ≠ 0) {z₀ l₁ l₂ z₃ : ℝ} {κ κ' : ℝ → ℝ}
    (h0 : -1 ≤ z₀) (h01 : z₀ < l₁) (h12 : l₁ ≤ l₂) (h23 : l₂ < z₃) (h3 : z₃ ≤ 1)
    (hκ : ContDiff ℝ ∞ κ) (hκ' : ContDiff ℝ ∞ κ') (hκ1 : κ l₁ = 1) (hκ'1 : κ' l₂ = -1)
    (hWA : ∀ z ∈ Icc z₀ l₁, W z = A (κ z)) (hWB : ∀ z ∈ Icc l₂ z₃, W z = B (κ' z))
    (hκd : ∀ z ∈ Ico z₀ l₁, 0 < deriv κ z) (hκ'd : ∀ z ∈ Ioc l₂ z₃, 0 < deriv κ' z)
    (hflat : ∀ z ∈ Icc l₁ l₂, W z = P)
    (hsep : ∀ z ∈ Icc (-1 : ℝ) 1, W z = P → z ∈ Icc l₁ l₂)
    {V : Set M} (hV : IsOpen V) (hPV : P ∈ V) :
    ∃ (G : ℝ → ℝ → M) (za zb : ℝ), za ∈ Ioo z₀ l₁ ∧ zb ∈ Ioo l₂ z₃ ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun x : ℝ × ℝ => G x.1 x.2) ∧
      (∀ z, G 0 z = W z) ∧ (∀ r z, z ∉ Ioo za zb → G r z = W z) ∧
      (∀ r, ∀ z ∈ Icc za zb, h (G r z) = T ∧ G r z ∈ V) ∧
      (∀ z ∈ Icc za zb, curveVelocity (G 1) z ≠ 0) ∧
      ∀ z ∈ Icc za zb, ∀ z' ∈ Icc (-1 : ℝ) 1, G 1 z = G 1 z' → z = z' := by
  classical
  have hP : h P = T := hflat l₁ (left_mem_Icc.2 h12) ▸ hWt l₁ ⟨by linarith, by linarith⟩
  obtain ⟨q, Q, O, R, hq, hq0, -⟩ := exists_levelDisc hh hP hreg
  have hPO : P ∈ O := hq0 ▸ (hq.mem 0 (mem_ball_self hq.pos)).2
  set N₀ : Set ℝ := W ⁻¹' O
  have hN₀ : IsOpen N₀ := hq.isOpen.preimage hW.continuous
  have hQW : ContDiffOn ℝ ∞ (Q ∘ W) N₀ :=
    contMDiffOn_iff_contDiffOn.1 (hq.smooth_inv.comp hW.contMDiffOn fun r hr => hr)
  have hQc : ∀ {C : ℝ → M}, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ C →
      ContDiffOn ℝ ∞ (Q ∘ C) (C ⁻¹' O) := fun {C} hC =>
    contMDiffOn_iff_contDiffOn.1 (hq.smooth_inv.comp hC.contMDiffOn fun r hr => hr)
  -- the velocities of the arcs in the disc
  have hsee : ∀ {C : ℝ → M} {l : ℝ} {I : Set ℝ}, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ C → C l = P →
      l ∈ I → UniqueDiffWithinAt ℝ I l → (∀ᶠ s in 𝓝[I] l, h (C s) = T) →
      curveVelocity C l = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) q 0 (deriv (Q ∘ C) l) := by
    intro C l I hC hCl hlI hud hlev
    have hCO : C l ∈ O := hCl ▸ hPO
    have hQd : HasDerivAt (Q ∘ C) (deriv (Q ∘ C) l) l :=
      ((((hQc hC).contDiffAt ((hq.isOpen.preimage hC.continuous).mem_nhds hCO))
        ).differentiableAt (by simp)).hasDerivAt
    have hQe : (Q ∘ C) l = 0 := by
      rw [comp_apply, hCl, ← hq0, hq.left_inv 0 (mem_ball_self hq.pos)]
    have hqd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) q ((Q ∘ C) l) := by
      rw [hQe]
      exact (hq.smooth.contMDiffAt (ball_mem_nhds 0 hq.pos)).mdifferentiableAt (by simp)
    have h1 := curveVelocity_comp (Φ := q) (k := Q ∘ C) hqd hQd
    rw [hQe] at h1
    refine Eq.trans ?_ h1
    have hev : C =ᶠ[𝓝[I] l] fun s => q ((Q ∘ C) s) := by
      filter_upwards [hlev, nhdsWithin_le_nhds ((hq.isOpen.preimage hC.continuous).mem_nhds hCO)]
        with s hs hsO
      exact (hq.right_inv _ hsO hs).2.symm
    have hd1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) C l := hC.mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => q ((Q ∘ C) s)) l :=
      hqd.comp l hQd.differentiableAt.mdifferentiableAt
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) I l := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hud
    have he : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) C l =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => q ((Q ∘ C) s)) l := by
      rw [← mfderivWithin_eq_mfderiv hu hd1, ← mfderivWithin_eq_mfderiv hu hd2,
        hev.mfderivWithin_eq_of_mem hlI]
    exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) he
  have hκcont : ∀ᶠ s in 𝓝[Iic (1 : ℝ)] 1, h (A s) = T := by
    have hlim : Tendsto κ (𝓝[<] l₁) (𝓝[Iic (1 : ℝ)] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact hκ1 ▸ hκ.continuous.continuousWithinAt.tendsto
      · filter_upwards [Ioo_mem_nhdsLT h01] with z hz
        have := strictMonoOn_of_deriv_pos (convex_Icc z₀ l₁) hκ.continuous.continuousOn
          (fun r hr => by rw [interior_Icc] at hr; exact hκd r (Ioo_subset_Ico_self hr))
          (Ioo_subset_Icc_self hz) (right_mem_Icc.2 h01.le) hz.2
        rw [hκ1] at this
        exact this.le
    have hlo : κ z₀ < 1 := hκ1 ▸ strictMonoOn_of_deriv_pos (convex_Icc z₀ l₁)
      hκ.continuous.continuousOn (fun r hr => by
        rw [interior_Icc] at hr; exact hκd r (Ioo_subset_Ico_self hr))
      (left_mem_Icc.2 h01.le) (right_mem_Icc.2 h01.le) h01
    filter_upwards [Icc_mem_nhdsLE hlo] with s hs
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc h01.le hκ.continuous.continuousOn
      (show s ∈ Icc (κ z₀) (κ l₁) by rwa [hκ1])
    rw [← hWA z hz]
    exact hWt z ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hκcont' : ∀ᶠ s in 𝓝[Ici (-1 : ℝ)] (-1), h (B s) = T := by
    have hhi : -1 < κ' z₃ := hκ'1 ▸ strictMonoOn_of_deriv_pos (convex_Icc l₂ z₃)
      hκ'.continuous.continuousOn (fun r hr => by
        rw [interior_Icc] at hr; exact hκ'd r (Ioo_subset_Ioc_self hr))
      (left_mem_Icc.2 h23.le) (right_mem_Icc.2 h23.le) h23
    filter_upwards [Icc_mem_nhdsGE hhi] with s hs
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc h23.le hκ'.continuous.continuousOn
      (show s ∈ Icc (κ' l₂) (κ' z₃) by rwa [hκ'1])
    rw [← hWB z hz]
    exact hWt z ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hvA := hsee hA hA1 self_mem_Iic (uniqueDiffOn_Iic 1 1 self_mem_Iic) hκcont
  have hvB := hsee hB hB1 self_mem_Ici (uniqueDiffOn_Ici (-1) (-1) self_mem_Ici) hκcont'
  obtain ⟨ℓ, n, hℓn, hℓA, hℓB⟩ := exists_pos_functional (u := deriv (Q ∘ A) 1)
    (v := deriv (Q ∘ B) (-1))
    (fun h0 => hAv (hvA.trans ((congrArg _ h0).trans (map_zero _))))
    (fun h0 => hBv (hvB.trans ((congrArg _ h0).trans (map_zero _))))
    fun c hc he => hne c hc (hvB.trans ((congrArg _ he).trans ((map_neg _ _).trans
      (congrArg Neg.neg ((map_smul _ _ _).trans (congrArg (c • ·) hvA.symm))))))
  -- the function along the curve
  set g : ℝ → ℝ := fun z => ℓ (Q (W z))
  have hgs : ContDiffOn ℝ ∞ g N₀ := ℓ.contDiff.comp_contDiffOn hQW
  have hgd : ∀ z ∈ N₀, HasDerivAt g (deriv g z) z := fun z hz =>
    ((hgs.contDiffAt (hN₀.mem_nhds hz)).differentiableAt (by simp)).hasDerivAt
  have hNflat : Icc l₁ l₂ ⊆ N₀ := fun z hz => by simp [N₀, hflat z hz, hPO]
  have harc : ∀ {C : ℝ → M} {k : ℝ → ℝ} {I : Set ℝ} {z : ℝ}, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ C →
      ContDiff ℝ ∞ k → z ∈ I → UniqueDiffWithinAt ℝ I z → (∀ s ∈ I, W s = C (k s)) → z ∈ N₀ →
      deriv g z = ℓ (deriv (Q ∘ C) (k z)) * deriv k z := by
    intro C k I z hC hk hzI hud hWC hzN
    have hzO : C (k z) ∈ O := hWC z hzI ▸ hzN
    have h1 : HasDerivAt (Q ∘ C) (deriv (Q ∘ C) (k z)) (k z) :=
      (((hQc hC).contDiffAt ((hq.isOpen.preimage hC.continuous).mem_nhds hzO)
        ).differentiableAt (by simp)).hasDerivAt
    have h2 := ℓ.hasFDerivAt.comp_hasDerivAt z
      (h1.scomp z (hk.differentiable (by simp) z).hasDerivAt)
    rw [map_smul, smul_eq_mul, mul_comm] at h2
    exact hud.eq_deriv _ (hgd z hzN).hasDerivWithinAt
      (h2.hasDerivWithinAt.congr (fun s hs => by simp [g, hWC s hs]) (by simp [g, hWC z hzI]))
  -- the zone where it rises
  have hside : ∀ {C : ℝ → M} {k : ℝ → ℝ} {e l : ℝ}, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ C →
      ContDiff ℝ ∞ k → C e = P → k l = e → l ∈ Icc l₁ l₂ → 0 < ℓ (deriv (Q ∘ C) e) →
      ∀ᶠ z in 𝓝 l, z ∈ N₀ ∧ 0 < ℓ (deriv (Q ∘ C) (k z)) := by
    intro C k e l hC hk hCe hkl hl hpos
    have hCO : C e ∈ O := hCe ▸ hPO
    have hcont : ContinuousAt (fun z => ℓ (deriv (Q ∘ C) (k z))) l :=
      ℓ.continuous.continuousAt.comp (ContinuousAt.comp_of_eq
        (((hQc hC).continuousOn_deriv_of_isOpen (hq.isOpen.preimage hC.continuous)
          (by simp)).continuousAt ((hq.isOpen.preimage hC.continuous).mem_nhds hCO))
        hk.continuous.continuousAt hkl)
    exact ((hN₀.eventually_mem (hNflat hl))).and
      (hcont.eventually (lt_mem_nhds (by simpa [hkl] using hpos)))
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.1
    (hside hA hκ hA1 hκ1 (left_mem_Icc.2 h12) hℓA)
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.1
    (hside hB hκ' hB1 hκ'1 (right_mem_Icc.2 h12) hℓB)
  set y₀ := max z₀ (l₁ - ε₁ / 2)
  set y₃ := min z₃ (l₂ + ε₂ / 2)
  have hy₀ : y₀ < l₁ := max_lt h01 (by linarith)
  have hy₃ : l₂ < y₃ := lt_min h23 (by linarith)
  have hy₀' : z₀ ≤ y₀ := le_max_left _ _
  have hy₃' : y₃ ≤ z₃ := min_le_left _ _
  have hb₁ : ∀ z ∈ Icc y₀ l₁, z ∈ N₀ ∧ 0 < ℓ (deriv (Q ∘ A) (κ z)) := fun z hz => hball₁ z <| by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2, le_max_right z₀ (l₁ - ε₁ / 2)]
  have hb₂ : ∀ z ∈ Icc l₂ y₃, z ∈ N₀ ∧ 0 < ℓ (deriv (Q ∘ B) (κ' z)) := fun z hz => hball₂ z <| by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2, min_le_right z₃ (l₂ + ε₂ / 2)]
  have hzone : Icc y₀ y₃ ⊆ N₀ := fun z hz => by
    rcases le_or_gt z l₁ with h1 | h1
    · exact (hb₁ z ⟨hz.1, h1⟩).1
    rcases le_or_gt z l₂ with h2 | h2
    · exact hNflat ⟨h1.le, h2⟩
    · exact (hb₂ z ⟨h2.le, hz.2⟩).1
  have hg₁ : ∀ z ∈ Ico y₀ l₁, 0 < deriv g z := fun z hz => by
    rw [harc (I := Icc z₀ l₁) hA hκ ⟨hy₀'.trans hz.1, hz.2.le⟩
      (uniqueDiffOn_Icc h01 z ⟨hy₀'.trans hz.1, hz.2.le⟩) hWA (hb₁ z (Ico_subset_Icc_self hz)).1]
    exact mul_pos (hb₁ z (Ico_subset_Icc_self hz)).2 (hκd z ⟨hy₀'.trans hz.1, hz.2⟩)
  have hg₂ : ∀ z ∈ Ioc l₂ y₃, 0 < deriv g z := fun z hz => by
    rw [harc (I := Icc l₂ z₃) hB hκ' ⟨hz.1.le, hz.2.trans hy₃'⟩
      (uniqueDiffOn_Icc h23 z ⟨hz.1.le, hz.2.trans hy₃'⟩) hWB (hb₂ z (Ioc_subset_Icc_self hz)).1]
    exact mul_pos (hb₂ z (Ioc_subset_Icc_self hz)).2 (hκ'd z ⟨hz.1, hz.2.trans hy₃'⟩)
  have hg₀ : ∀ z ∈ Icc y₀ y₃, 0 ≤ deriv g z := by
    have hcont : ContinuousOn (deriv g) (Icc y₀ y₃) :=
      (hgs.continuousOn_deriv_of_isOpen hN₀ (by simp)).mono hzone
    intro z hz
    rcases lt_or_ge z l₁ with h1 | h1
    · exact (hg₁ z ⟨hz.1, h1⟩).le
    rcases lt_or_ge l₂ z with h2 | h2
    · exact (hg₂ z ⟨h2, hz.2⟩).le
    rcases h1.eq_or_lt with rfl | h1'
    · have ht : Tendsto (deriv g) (𝓝[<] l₁) (𝓝 (deriv g l₁)) :=
        ((hgs.continuousOn_deriv_of_isOpen hN₀ (by simp)).continuousAt
          (hN₀.mem_nhds (hzone hz))).tendsto.mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto ht (eventually_of_mem (Ico_mem_nhdsLT hy₀) fun r hr => (hg₁ r hr).le)
    rcases h2.eq_or_lt with rfl | h2'
    · have ht : Tendsto (deriv g) (𝓝[>] z) (𝓝 (deriv g z)) :=
        ((hgs.continuousOn_deriv_of_isOpen hN₀ (by simp)).continuousAt
          (hN₀.mem_nhds (hzone hz))).tendsto.mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto ht (eventually_of_mem (Ioc_mem_nhdsGT hy₃) fun r hr => (hg₂ r hr).le)
    · have hev : g =ᶠ[𝓝 z] fun _ => ℓ (Q P) := eventually_of_mem (Ioo_mem_nhds h1' h2')
        fun r hr => by simp [g, hflat r (Ioo_subset_Icc_self hr)]
      rw [hev.deriv_eq, deriv_const]
  -- the part moved stays away from the rest of the curve
  set C₀ := W '' (Icc (-1) y₀ ∪ Icc y₃ 1)
  have hC₀ : IsClosed C₀ :=
    ((isCompact_Icc.union isCompact_Icc).image hW.continuous).isClosed
  have hPC : P ∉ C₀ := by
    rintro ⟨z, hz | hz, he⟩
    · have := hsep z ⟨hz.1, by linarith [hz.2]⟩ he
      linarith [hz.2, this.1]
    · have := hsep z ⟨by linarith [hz.1], hz.2⟩ he
      linarith [hz.1, this.2]
  set V' := V ∩ C₀ᶜ ∩ O
  have hV' : IsOpen V' := (hV.inter hC₀.isOpen_compl).inter hq.isOpen
  obtain ⟨η, hη, -, hηV⟩ := exists_Ioo_subset_of_isOpen h12 one_pos
    ((hV'.preimage hW.continuous).inter (isOpen_Ioo (a := y₀) (b := y₃)))
    (fun z hz => ⟨by rw [mem_preimage, hflat z hz]; exact ⟨⟨hPV, hPC⟩, hPO⟩,
      by linarith [hz.1], by linarith [hz.2]⟩)
  set za := l₁ - η / 2
  set zm := l₂ + η / 4
  set zc := l₂ + η / 3
  set zb := l₂ + η / 2
  have hsub : Icc za zb ⊆ (W ⁻¹' V') ∩ Ioo y₀ y₃ := (Icc_subset_Ioo
    (by simp only [za]; linarith) (by simp only [zb]; linarith)).trans hηV
  have hab : za ∈ Ioo y₀ y₃ ∧ zb ∈ Ioo y₀ y₃ :=
    ⟨(hsub (left_mem_Icc.2 (by simp only [za, zb]; linarith))).2,
      (hsub (right_mem_Icc.2 (by simp only [za, zb]; linarith))).2⟩
  set b : ℝ → ℝ := fun z => (edgeStep za zm z + 1) * (1 - edgeStep zc zb z)
  have hbs : ContDiff ℝ ∞ b :=
    ((contDiff_edgeStep _ _).add contDiff_const).mul
      (contDiff_const.sub (contDiff_edgeStep _ _))
  have hb0 : ∀ z, z ∉ Ioo za zb → b z = 0 := fun z hz => by
    rcases le_or_gt z za with h1 | h1
    · simp [b, edgeStep_of_le (show za < zm by simp only [za, zm]; linarith) h1]
    · simp [b, edgeStep_of_ge (show zc < zb by simp only [zc, zb]; linarith)
        (not_lt.1 fun h2 => hz ⟨h1, h2⟩)]
  have hbd : ∀ z ∈ Icc za zc, 0 ≤ deriv b z ∧ (z ∈ Ioo za zm → 0 < deriv b z) := by
    intro z hz
    have hd := (((contDiff_edgeStep za zm).differentiable (by simp) z).hasDerivAt.add_const 1).mul
      (((contDiff_edgeStep zc zb).differentiable (by simp) z).hasDerivAt.const_sub 1)
    have hmono : Monotone (edgeStep za zm) := fun r r' hr => by
      simp only [edgeStep]
      gcongr
      exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith)
        (by simp only [za, zm]; linarith))
    have he : edgeStep zc zb z = -1 :=
      edgeStep_of_le (by simp only [zc, zb]; linarith) hz.2
    have he' : deriv (edgeStep zc zb) z = 0 := IsLocalMin.deriv_eq_zero
      (Eventually.of_forall fun r => by rw [he]; exact (edgeStep_mem zc zb r).1)
    rw [show deriv b z = _ from hd.deriv]
    simp only [he, he', neg_zero, mul_zero, add_zero]
    exact ⟨mul_nonneg hmono.deriv_nonneg (by norm_num),
      fun hz' => mul_pos (deriv_edgeStep_pos hz') (by norm_num)⟩
  have hg' : ∀ z ∈ Icc zc zb, 0 < deriv g z := fun z hz =>
    hg₂ z ⟨by simp only [zc] at hz; linarith [hz.1], hz.2.trans hab.2.2.le⟩
  set σ : ℝ → ℝ := Real.smoothTransition
  set β : ℝ → ℝ → ℝ → ℂ := fun ε r z => Q (W z) + (ε * σ r * b z) • n
  have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ),
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc za zb, Q (W x.2) + (ε * x.1 * b x.2) • n ∈
        ball 0 R ∩ q ⁻¹' V') ∧ ∀ z ∈ Icc zc zb, 0 < deriv g z + ε * deriv b z := by
    refine Filter.Eventually.and ?_ ?_
    · refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
        fun x hx => ?_
      have hxW := hsub hx.2
      have hop : IsOpen (ball 0 R ∩ q ⁻¹' V') :=
        hq.continuousOn.isOpen_inter_preimage isOpen_ball hV'
      have hin : Q (W x.2) ∈ ball 0 R ∩ q ⁻¹' V' := by
        obtain ⟨h1, h2⟩ := hq.right_inv _ hxW.1.2
          (hWt x.2 ⟨by linarith [hxW.2.1], by linarith [hxW.2.2]⟩)
        exact ⟨h1, by rw [mem_preimage, h2]; exact hxW.1⟩
      have hc : ContinuousAt (fun p : ℝ × (ℝ × ℝ) => Q (W p.2.2) + (p.1 * p.2.1 * b p.2.2) • n)
          (0, x) := by
        refine ContinuousAt.add ?_ (Continuous.continuousAt (by fun_prop))
        exact ContinuousAt.comp_of_eq (g := Q ∘ W)
          (hQW.continuousOn.continuousAt (hN₀.mem_nhds hxW.1.2)) (by fun_prop) rfl
      exact hc.eventually (hop.mem_nhds (by simpa using hin))
    · refine isCompact_Icc.eventually_forall_of_forall_eventually fun z hz => ?_
      have hzN : z ∈ N₀ := hzone ⟨hy₀.le.trans (by simp only [zc] at hz; linarith [hz.1]),
        hz.2.trans hab.2.2.le⟩
      have hc : ContinuousAt (fun p : ℝ × ℝ => deriv g p.2 + p.1 * deriv b p.2) (0, z) :=
        (ContinuousAt.comp_of_eq ((hgs.continuousOn_deriv_of_isOpen hN₀ (by simp)).continuousAt
          (hN₀.mem_nhds hzN)) continuousAt_snd rfl).add
          (continuousAt_fst.mul ((hbs.continuous_deriv (by simp)).continuousAt.comp_of_eq
            continuousAt_snd rfl))
      exact hc.eventually (lt_mem_nhds (by simpa using hg' z hz))
  obtain ⟨ε, ⟨hεm, hεd⟩, hε⟩ :=
    ((hsmall.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace hε : 0 < ε := hε
  have hσ : ∀ r, σ r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨Real.smoothTransition.nonneg r, Real.smoothTransition.le_one r⟩
  have hW' : ∀ z ∈ Icc za zb, q (Q (W z)) = W z := fun z hz =>
    (hq.right_inv _ (hsub hz).1.2
      (hWt z ⟨by linarith [(hsub hz).2.1], by linarith [(hsub hz).2.2]⟩)).2
  set G : ℝ → ℝ → M := fun r z => if z ∈ Icc za zb then q (β ε r z) else W z
  have hGout : ∀ r z, z ∉ Ioo za zb → G r z = W z := fun r z hz => by
    simp only [G]
    split_ifs with h1
    · simp [β, hb0 z hz, hW' z h1]
    · rfl
  set N := Ioo y₀ y₃ ∩ W ⁻¹' V'
  have hN : IsOpen N := isOpen_Ioo.inter (hV'.preimage hW.continuous)
  have hβball : ∀ r, ∀ z ∈ N, β ε r z ∈ ball 0 R ∧ G r z = q (β ε r z) := fun r z hz => by
    by_cases h1 : z ∈ Icc za zb
    · exact ⟨(hεm (σ r, z) ⟨hσ r, h1⟩).1, if_pos h1⟩
    · obtain ⟨h3, h4⟩ := hq.right_inv _ hz.2.2
        (hWt z ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩)
      have he : β ε r z = Q (W z) := by simp [β, hb0 z fun h => h1 (Ioo_subset_Icc_self h)]
      exact ⟨he ▸ h3, by rw [he, h4]; exact if_neg h1⟩
  have hNI : Icc za zb ⊆ N := fun z hz => ⟨(hsub hz).2, (hsub hz).1⟩
  have hβs : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => β ε x.1 x.2) (univ ×ˢ N) :=
    (hQW.comp contDiffOn_snd fun x hx => hx.2.2.2).add
      ((((contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
        (hbs.comp contDiff_snd)).smul contDiff_const).contDiffOn)
  have hGd : ∀ z ∈ N, HasDerivAt (fun s => ℓ (β ε 1 s)) (deriv g z + ε * deriv b z) z := by
    intro z hz
    have he : (fun s => ℓ (β ε 1 s)) = fun s => g s + ε * b s := funext fun s => by
      simp only [β, g, σ, map_add, map_smul, smul_eq_mul, hℓn, mul_one,
        Real.smoothTransition.one_of_one_le le_rfl]
    rw [he]
    exact (hgd z hz.2.2).add ((hbs.differentiable (by simp) z).hasDerivAt.const_mul ε)
  have hpos : ∀ z ∈ Ioo y₀ y₃, 0 < deriv g z + ε * deriv b z := by
    intro z hz
    have hout : z ∉ Icc za zb → 0 < deriv g z + ε * deriv b z := fun h1 => by
      have hb' : deriv b z = 0 := by
        have hev : b =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
          eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds h1)
            fun r hr => hb0 r fun hr' => hr (Ioo_subset_Icc_self hr')
        rw [hev.deriv_eq, deriv_const]
      rw [hb', mul_zero, add_zero]
      rcases not_and_or.1 h1 with h2 | h2
      · exact hg₁ z ⟨hz.1.le, by simp only [za] at h2; linarith [not_le.1 h2]⟩
      · exact hg₂ z ⟨by simp only [zb] at h2; linarith [not_le.1 h2], hz.2.le⟩
    by_cases h1 : z ∈ Icc za zb
    swap
    · exact hout h1
    rcases le_or_gt zc z with h2 | h2
    · exact hεd z ⟨h2, h1.2⟩
    obtain ⟨hb', hb''⟩ := hbd z ⟨h1.1, h2.le⟩
    by_cases h3 : z ∈ Ioo za zm
    · exact add_pos_of_nonneg_of_pos (hg₀ z (Ioo_subset_Icc_self hz)) (mul_pos hε (hb'' h3))
    refine add_pos_of_pos_of_nonneg ?_ (mul_nonneg hε.le hb')
    rcases not_and_or.1 h3 with h4 | h4
    · exact hg₁ z ⟨hz.1.le, by
        have := le_antisymm (not_lt.1 h4) h1.1
        simp only [za] at this
        linarith⟩
    · exact hg₂ z ⟨by simp only [zm] at h4; linarith [not_lt.1 h4], hz.2.le⟩
  refine ⟨G, za, zb, ⟨hy₀'.trans_lt hab.1.1, by simp only [za]; linarith⟩,
    ⟨by simp only [zb]; linarith, hab.2.2.trans_le hy₃'⟩, fun x => ?_, fun z => ?_, hGout,
    fun r z hz => ?_, fun z hz => ?_, fun z hz z' hz' he => ?_⟩
  · by_cases hx : x.2 ∈ Icc za zb
    · refine ((hq.smooth.comp hβs.contMDiffOn fun y hy => (hβball y.1 y.2 hy.2).1).contMDiffAt
        ((isOpen_univ.prod hN).mem_nhds ⟨mem_univ _, hNI hx⟩)).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto x).eventually (hN.mem_nhds (hNI hx))] with y hy
      exact (hβball y.1 y.2 hy).2
    · refine ((hW.comp contDiff_snd.contMDiff) x).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto x).eventually
        (isClosed_Icc.isOpen_compl.mem_nhds hx)] with y hy
      exact hGout y.1 y.2 fun h' => hy (Ioo_subset_Icc_self h')
  · simp only [G]
    split_ifs with h1
    · simp [β, σ, hW' z h1]
    · rfl
  · have h1 := hεm (σ r, z) ⟨hσ r, hz⟩
    simp only [G, if_pos hz]
    exact ⟨(hq.mem _ h1.1).1, (h1.2 : q (β ε r z) ∈ V').1.1⟩
  · have hd := ((hβs.comp (f := fun s : ℝ => ((1 : ℝ), s)) (contDiff_const.prodMk contDiff_id).contDiffOn
      fun s hs => ⟨mem_univ _, hs⟩).contDiffAt (hN.mem_nhds (hNI hz))).differentiableAt (by simp)
    rw [curveVelocity_congr (eventually_of_mem (hN.mem_nhds (hNI hz))
      fun s hs => (hβball 1 s hs).2)]
    refine hq.curveVelocity_comp_ne_zero hd (fun h0 => ?_) (hβball 1 z (hNI hz)).1
    have h1 := (ℓ.hasFDerivAt.comp_hasDerivAt z hd.hasDerivAt).unique (hGd z (hNI hz))
    exact (hpos z (hsub hz).2).ne' (h1.symm.trans ((congrArg ℓ h0).trans (map_zero ℓ)))
  · have h1 := (hεm (σ 1, z) ⟨hσ 1, hz⟩)
    have hmem : G 1 z ∈ V' := by
      simp only [G, if_pos hz]
      exact h1.2
    have hz'I : z' ∈ Ioo y₀ y₃ := by
      by_contra hcon
      refine hmem.1.2 ⟨z', ?_, ?_⟩
      · rcases not_and_or.1 hcon with h2 | h2
        · exact Or.inl ⟨hz'.1, not_lt.1 h2⟩
        · exact Or.inr ⟨not_lt.1 h2, hz'.2⟩
      · rw [he, hGout 1 z' fun h' => hcon ⟨hab.1.1.trans h'.1, h'.2.trans hab.2.2⟩]
    have hz'N : z' ∈ N := by
      refine ⟨hz'I, ?_⟩
      by_cases h2 : z' ∈ Icc za zb
      · exact (hsub h2).1
      · show W z' ∈ V'
        rw [← hGout 1 z' fun h' => h2 (Ioo_subset_Icc_self h'), ← he]
        exact hmem
    obtain ⟨hb, hg1⟩ := hβball 1 z (hNI hz)
    obtain ⟨hb', hg1'⟩ := hβball 1 z' hz'N
    rw [hg1, hg1'] at he
    have hβe := hq.injOn hb hb' he
    by_contra hne'
    have hkey : ∀ a b : ℝ, a ∈ N → b ∈ N → a < b → β ε 1 a ≠ β ε 1 b := by
      intro a c ha hc hac he'
      have hfd : ∀ s ∈ Icc a c, HasDerivAt (fun s => g s + ε * b s)
          (deriv g s + ε * deriv b s) s := fun s hs =>
        (hgd s (hzone ⟨ha.1.1.le.trans hs.1, hs.2.trans hc.1.2.le⟩)).add
          ((hbs.differentiable (by simp) s).hasDerivAt.const_mul ε)
      obtain ⟨s, hs, hs0⟩ := exists_hasDerivAt_eq_zero hac
        (fun s hs => (hfd s hs).continuousAt.continuousWithinAt)
        (by
          have := congrArg ℓ he'
          simp only [β, σ, map_add, map_smul, smul_eq_mul, hℓn, mul_one,
            Real.smoothTransition.one_of_one_le le_rfl] at this
          exact this)
        fun s hs => hfd s (Ioo_subset_Icc_self hs)
      exact (hpos s ⟨ha.1.1.trans hs.1, hs.2.trans hc.1.2⟩).ne' hs0
    rcases lt_or_gt_of_ne hne' with h2 | h2
    · exact hkey z z' (hNI hz) hz'N h2 hβe
    · exact hkey z' z hz'N (hNI hz) h2 hβe.symm

end Manifold3.SeifertIsotopy.Thin
