/-
General position of the cores of a collared system of bands by a cut-off shear.
-/
import Canon.Lemmas.QuantumTrace.Unique.CoreCollared

/-!
# General position of collared cores by a cut-off shear

For the cores of a collared system of bands over the plane triangle (`Skein.IsCollaredCores`)
there is a small cut-off shear after which the shadows of the cores are immersed curves with
transverse double points and without triple points: `Skein.IsCollaredCores.exists_shear`.

The cut-off `χ` of the triangle is `1` at the depths from `d / 2` on and vanishes at the depths
up to `d / 4`, where `d` is smaller than the depth of the closed cores, of the middle parts of
the arcs and of the collars.  Where the shear is linear the three properties are the
regularity of the direction `(-w, 1)` (`Skein.exists_regular_shear`).  The other parameters are
parameters of the first parts of the collars; the sheared shadow of such a point stays near its
collar line, the collar lines are pairwise apart, and the points of the other curves at a
small depth below the same side are on these lines; so such a point is a point of no other
curve, and on its own collar line the shear is injective with a nonzero velocity.
-/

open scoped Manifold ContDiff Topology
open Set Surface

noncomputable section

namespace Skein

namespace IsCollaredCores

variable {n m : ℕ} {G : Fin n ⊕ Fin m → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
  {k : Fin m → Bool → Fin 3} {t c h : Fin m → Bool → ℝ} {δ : ℝ}

/-- **General position by a cut-off shear.**  For the cores of a collared system of bands over
the plane triangle there are a depth `d`, cut-off functions `χ` of the triangle (vanishing at
the depths up to `d / 4`) and `ζ` of the heights (the identity on the heights of the cores) and
a vector `w`, as small as the cut-off shear needs, such that the sheared shadows of the cores
are immersed, meet transversally, and never three times. -/
theorem exists_shear (hG : IsCollaredCores G k t c h δ) :
    ∃ (d : ℝ) (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (ζ : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin 2))
      (K : NNReal) (B R : ℝ),
      0 < d ∧ (∀ j b, d ≤ c j b * δ) ∧ ContDiff ℝ ∞ χ ∧ LipschitzWith K χ ∧
      (∀ p, χ p ∈ Icc (0 : ℝ) 1) ∧ (∀ p, (∃ i, planeToTriangle p i ≤ d / 4) → χ p = 0) ∧
      ContDiff ℝ ∞ ζ ∧ (∀ z, |ζ z| ≤ B) ∧ (∀ z, R ≤ |z| → ζ z = 0) ∧ B * K * ‖w‖ < 1 ∧
      B * (|w 0| + |w 1|) < d / 4 ∧ (∀ κ τ, ζ (G κ τ).2 = (G κ τ).2) ∧
      (∀ κ τ, |(G κ τ).2| ≤ B) ∧
      (∀ κ τ, deriv (fun τ => shearedShadow χ w (G κ τ)) τ ≠ 0) ∧
      (∀ κ κ' τ τ', shearedShadow χ w (G κ τ) = shearedShadow χ w (G κ' τ') →
        ¬ (κ = κ' ∧ ∃ z : ℤ, τ - τ' = z * corePeriod κ) →
        LinearIndependent ℝ ![deriv (fun τ => shearedShadow χ w (G κ τ)) τ,
          deriv (fun τ => shearedShadow χ w (G κ' τ)) τ']) ∧
      ∀ κ κ' κ'' τ τ' τ'', shearedShadow χ w (G κ τ) = shearedShadow χ w (G κ' τ') →
        shearedShadow χ w (G κ' τ') = shearedShadow χ w (G κ'' τ'') →
        (κ = κ' ∧ ∃ z : ℤ, τ - τ' = z * corePeriod κ) ∨
        (κ' = κ'' ∧ ∃ z : ℤ, τ' - τ'' = z * corePeriod κ') ∨
        (κ = κ'' ∧ ∃ z : ℤ, τ - τ'' = z * corePeriod κ) := by
  classical
  have hδ := hG.δ_pos
  have hδ4 := hG.δ_le
  obtain ⟨Z, hZ, hZb⟩ := hG.exists_abs_height_le
  obtain ⟨d₁, hd₁, hd₁l, hd₁a⟩ := hG.exists_le_planeToTriangle
  -- the constants of the collars
  obtain ⟨m₀, hm₀, hm₀'⟩ := NormalBand.exists_pos_forall_le
    (fun p : (Fin m × Bool) × Fin 3 => ![1 - t p.1.1 p.1.2, t p.1.1 p.1.2 - c p.1.1 p.1.2 * δ,
      c p.1.1 p.1.2 * δ] p.2) (by
      rintro ⟨⟨j, b⟩, i⟩
      fin_cases i
      · simpa using hG.t_lt j b
      · simpa using hG.lt_t j b
      · simpa using mul_pos (hG.c_pos j b) hδ)
  have hm1 : ∀ j b, m₀ ≤ 1 - t j b := fun j b => hm₀' ((j, b), 0)
  have hm2 : ∀ j b, m₀ ≤ t j b - c j b * δ := fun j b => hm₀' ((j, b), 1)
  have hm3 : ∀ j b, m₀ ≤ c j b * δ := fun j b => hm₀' ((j, b), 2)
  obtain ⟨g₀, hg₀, hg₀'⟩ := NormalBand.exists_pos_forall_le
    (fun p : (Fin m × Bool) × (Fin m × Bool) =>
      if p.1 ≠ p.2 ∧ k p.1.1 p.1.2 = k p.2.1 p.2.2 then |t p.1.1 p.1.2 - t p.2.1 p.2.2| else 1)
    (by
      rintro ⟨⟨j, b⟩, ⟨j', b'⟩⟩
      dsimp only
      split_ifs with hp
      · refine abs_pos.2 (sub_ne_zero.2 fun heq => hp.1 ?_)
        obtain ⟨rfl, rfl⟩ := hG.ends_ne j b j' b' hp.2 heq
        rfl
      · exact one_pos)
  have hgap : ∀ j b j' b', (j, b) ≠ (j', b') → k j b = k j' b' → g₀ ≤ |t j b - t j' b'| := by
    intro j b j' b' hne hk
    have := hg₀' ((j, b), (j', b'))
    dsimp only at this
    rwa [if_pos ⟨hne, hk⟩] at this
  set d₂ : ℝ := min d₁ m₀ with hd₂
  have hd₂pos : 0 < d₂ := lt_min hd₁ hm₀
  set d : ℝ := d₂ / 2 with hd
  have hdpos : 0 < d := by positivity
  set η : ℝ := min (d₂ / 8) (g₀ / 4) with hη
  have hηpos : 0 < η := lt_min (by positivity) (by positivity)
  have hη8 : η ≤ d₂ / 8 := min_le_left _ _
  have hηg : η ≤ g₀ / 4 := min_le_right _ _
  have hdd₁ : d + 2 * η < d₁ := by
    have : d₂ ≤ d₁ := min_le_left _ _
    linarith
  have hdm₀ : d + 2 * η < m₀ := by
    have : d₂ ≤ m₀ := min_le_right _ _
    linarith
  have hdc : ∀ j b, d ≤ c j b * δ := fun j b => by linarith [hm3 j b]
  -- the cut-off functions
  obtain ⟨χ, hχs, hχ01, hχ0, hχ1, hχc⟩ := exists_triangleCutoff hdpos
  obtain ⟨K, hK⟩ := hχs.lipschitzWith_of_hasCompactSupport hχc (by simp)
  obtain ⟨ζ, hζs, hζid, hζB, hζ0⟩ := exists_heightCutoff hZ
  have hχd : Differentiable ℝ χ := hχs.differentiable (by simp)
  -- the vector of the shear
  have hK1 : (0 : ℝ) < K + 1 := by positivity
  set ε : ℝ := min (min (1 / (2 * Z * (K + 1))) (d / (8 * Z))) (η / Z) with hε
  have hεpos : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hε1 : ε ≤ 1 / (2 * Z * (K + 1)) := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ d / (8 * Z) := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ η / Z := min_le_right _ _
  obtain ⟨w, hw1, hwn, hreg1, hreg2, hreg3⟩ :=
    exists_regular_shear (fun κ => (hG.contDiff κ).of_le (WithTop.coe_le_coe.2 le_top)) hεpos
  have hwK : 2 * Z * K * ‖w‖ < 1 := by
    have h1 : 2 * Z * (K + 1) * ε ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hε1 (by positivity : (0 : ℝ) ≤ 2 * Z * (K + 1))
      rwa [mul_one_div_cancel (by positivity)] at this
    have h2 : 2 * Z * K * ‖w‖ ≤ 2 * Z * K * ε :=
      mul_le_mul_of_nonneg_left hwn.le (by positivity)
    nlinarith [norm_nonneg w, K.2]
  have hwd : 2 * Z * (|w 0| + |w 1|) < d / 4 := by
    have h1 : 8 * Z * ε ≤ d := by
      have := mul_le_mul_of_nonneg_left hε2 (by positivity : (0 : ℝ) ≤ 8 * Z)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    nlinarith
  have hwη : Z * (|w 0| + |w 1|) ≤ η := by
    have h1 : Z * ε ≤ η := by
      have := mul_le_mul_of_nonneg_left hε3 hZ.le
      rwa [mul_div_cancel₀ _ hZ.ne'] at this
    nlinarith
  have hZB : ∀ κ τ, |(G κ τ).2| ≤ 2 * Z := fun κ τ => (hZb κ τ).trans (by linarith)
  -- every displacement is small
  have hsmall : ∀ κ τ, |(G κ τ).2 * χ (G κ τ).1| * (|w 0| + |w 1|) ≤ η := by
    intro κ τ
    refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans hwη
    rw [abs_mul, abs_of_nonneg (hχ01 _).1]
    calc |(G κ τ).2| * χ (G κ τ).1 ≤ Z * 1 :=
          mul_le_mul (hZb κ τ) (hχ01 _).2 (hχ01 _).1 hZ.le
      _ = Z := mul_one Z
  -- the parameters at which the shear is linear
  set lin : Fin n ⊕ Fin m → ℝ → Prop := fun κ τ =>
    Sum.elim (fun _ => True) (fun j => d ≤ c j false * τ ∧ d ≤ c j true * (1 - τ)) κ with hlin
  -- the distance from the side along the collar of an end
  set dep : Fin m → Bool → ℝ → ℝ := fun j b τ =>
    bif b then c j true * (1 - τ) else c j false * τ with hdep
  have hcol : ∀ j b τ, dep j b τ ≤ c j b * δ →
      G (Sum.inr j) τ = (collarPlane (k j b) (t j b) (dep j b τ), h j b) := by
    intro j b τ hτ
    cases b
    · exact hG.collar_false j τ (le_of_mul_le_mul_left hτ (hG.c_pos j false))
    · refine hG.collar_true j τ ?_
      have : 1 - τ ≤ δ := le_of_mul_le_mul_left hτ (hG.c_pos j true)
      linarith
  have hdepinj : ∀ j b τ σ, dep j b τ = dep j b σ → τ = σ := by
    intro j b τ σ hτσ
    cases b
    · exact mul_left_cancel₀ (hG.c_pos j false).ne' hτσ
    · have : 1 - τ = 1 - σ := mul_left_cancel₀ (hG.c_pos j true).ne' hτσ
      linarith
  have hany : ∀ j σ, σ ∈ Icc δ (1 - δ) ∨ ∃ b, dep j b σ ≤ c j b * δ := by
    intro j σ
    rcases le_total σ δ with h1 | h1
    · exact Or.inr ⟨false, mul_le_mul_of_nonneg_left h1 (hG.c_pos j false).le⟩
    rcases le_total (1 - δ) σ with h2 | h2
    · exact Or.inr ⟨true, mul_le_mul_of_nonneg_left (by linarith) (hG.c_pos j true).le⟩
    · exact Or.inl ⟨h1, h2⟩
  have hnl : ∀ j τ, ¬ lin (Sum.inr j) τ → ∃ b, dep j b τ < d := by
    intro j τ hτ
    by_contra hcon
    push Not at hcon
    exact hτ ⟨hcon false, hcon true⟩
  have hlindom : ∀ j τ, lin (Sum.inr j) τ → τ ∈ Ioo (0 : ℝ) 1 := by
    rintro j τ ⟨h1, h2⟩
    constructor
    · by_contra hneg
      have : c j false * τ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hG.c_pos j false).le (not_lt.1 hneg)
      linarith
    · by_contra hneg
      have : c j true * (1 - τ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hG.c_pos j true).le (by linarith [not_lt.1 hneg])
      linarith
  have key3 : ∀ a i : Fin 3, i = a ∨ i = a + 1 ∨ i = a + 2 := by decide
  have hlindeep : ∀ κ τ, lin κ τ → ∀ idx, d ≤ planeToTriangle (G κ τ).1 idx := by
    rintro (i | j) τ hτ idx
    · linarith [hd₁l i τ idx]
    · rcases hany j τ with h1 | ⟨b, hb⟩
      · linarith [hd₁a j τ h1 idx]
      · rw [hcol j b τ hb, planeToTriangle_collarPlane]
        rcases key3 (k j b) idx with rfl | rfl | rfl
        · rw [collarPoint_self]
          linarith [hm1 j b]
        · rw [collarPoint_add_one]
          linarith [hm2 j b]
        · rw [collarPoint_add_two]
          cases b
          · exact hτ.1
          · exact hτ.2
  have hlinone : ∀ κ τ, lin κ τ → ∀ᶠ τ' in 𝓝 τ, χ (G κ τ').1 = 1 := by
    intro κ τ hτ
    have hopen : IsOpen {τ' : ℝ | ∀ idx, d / 2 < planeToTriangle (G κ τ').1 idx} := by
      have : {τ' : ℝ | ∀ idx, d / 2 < planeToTriangle (G κ τ').1 idx} =
          ⋂ idx : Fin 3, {τ' | d / 2 < planeToTriangle (G κ τ').1 idx} := by
        ext τ'
        simp
      rw [this]
      exact isOpen_iInter_of_finite fun idx => isOpen_lt continuous_const
        ((continuous_apply idx).comp (continuous_planeToTriangle.comp
          (continuous_fst.comp (hG.contDiff κ).continuous)))
    filter_upwards [hopen.mem_nhds (fun idx => by linarith [hlindeep κ τ hτ idx])] with τ' hτ'
    exact hχ1 _ fun idx => (hτ' idx).le
  have hlinderiv : ∀ κ τ, lin κ τ → deriv (G κ) τ ≠ 0 := by
    rintro (i | j) τ hτ
    · exact hG.deriv_loop i τ
    · exact hG.deriv_arc j τ (hlindom j τ hτ)
  have hE : ∀ κ κ' τ τ', lin κ τ → lin κ' τ' → G κ τ = G κ' τ' →
      κ = κ' ∧ ∃ z : ℤ, τ - τ' = z * corePeriod κ := by
    intro κ κ' τ τ' hτ hτ' hGG
    refine hG.injective κ κ' τ τ' ?_ ?_ hGG
    · rcases κ with i | j
      · exact mem_univ _
      · exact Ioo_subset_Icc_self (hlindom j τ hτ)
    · rcases κ' with i | j
      · exact mem_univ _
      · exact Ioo_subset_Icc_self (hlindom j τ' hτ')
  have hdiff : ∀ κ τ, DifferentiableAt ℝ (G κ) τ := fun κ τ =>
    (hG.contDiff κ).differentiable (by simp) τ
  -- the sheared shadow of a point of a collar near the side meets nothing else
  have hsep : ∀ j τ, ¬ lin (Sum.inr j) τ → ∀ κ' σ,
      shearedShadow χ w (G (Sum.inr j) τ) = shearedShadow χ w (G κ' σ) →
      κ' = Sum.inr j ∧ σ = τ := by
    intro j τ hτ κ' σ hQ
    obtain ⟨b, hb⟩ := hnl j τ hτ
    have hGτ := hcol j b τ (hb.le.trans (hdc j b))
    have hQ' := hQ
    unfold shearedShadow at hQ'
    have hs1 := hsmall (Sum.inr j) τ
    have hs2 := hsmall κ' σ
    rw [hGτ] at hQ' hs1
    have hdeep : ∀ Y : EuclideanSpace ℝ (Fin 2), (G κ' σ).1 = Y →
        d + 2 * η < planeToTriangle Y (k j b + 2) → False := fun Y hY hYd => by
      rw [hY] at hQ' hs2
      exact collarPlane_add_ne_of_lt hb hs1 hs2 hYd hQ'
    rcases κ' with i | j'
    · exact (hdeep _ rfl (by linarith [hd₁l i σ (k j b + 2)])).elim
    · rcases hany j' σ with h1 | ⟨b', hb'⟩
      · exact (hdeep _ rfl (by linarith [hd₁a j' σ h1 (k j b + 2)])).elim
      · have hGσ := hcol j' b' σ hb'
        by_cases hsame : (j, b) = (j', b')
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsame
          refine ⟨rfl, ?_⟩
          rw [hGτ, hGσ] at hQ
          have hh : |h j b| ≤ 2 * Z := by
            have := hZB (Sum.inr j) τ
            rwa [hGτ] at this
          have h2 := eq_of_shearedShadow_eq hK hh hwK hQ
          rw [collarPlane_eq_add_smul _ _ (dep j b τ), collarPlane_eq_add_smul _ _ (dep j b σ),
            add_right_inj] at h2
          have h3 : (dep j b τ - dep j b σ) • collarDir (k j b) = 0 := by
            rw [sub_smul, h2, sub_self]
          rcases smul_eq_zero.1 h3 with h4 | h4
          · exact (hdepinj j b τ σ (sub_eq_zero.1 h4)).symm
          · exact (collarDir_ne_zero _ h4).elim
        · by_cases hk : k j b = k j' b'
          · exfalso
            rw [hGσ] at hQ' hs2
            rw [hk] at hQ' hs1
            refine collarPlane_add_ne_of_ne ?_ hs1 hs2 hQ'
            linarith [hgap j b j' b' hsame hk]
          · refine (hdeep _ (by rw [hGσ]) ?_).elim
            rw [planeToTriangle_collarPlane]
            have hcases : k j b + 2 = k j' b' ∨ k j b + 2 = k j' b' + 1 := by
              revert hk
              generalize k j b = a
              generalize k j' b' = a'
              revert a a'
              decide
            rcases hcases with h5 | h5
            · rw [h5, collarPoint_self]
              linarith [hm1 j' b']
            · rw [h5, collarPoint_add_one]
              linarith [hm2 j' b']
  refine ⟨d, χ, ζ, w, K, 2 * Z, 2 * Z, hdpos, hdc, hχs, hK, hχ01, hχ0, hζs, hζB, hζ0, hwK, hwd,
    fun κ τ => hζid _ (hZb κ τ), hZB, ?_, ?_, ?_⟩
  · -- the sheared shadows are immersed
    intro κ τ
    by_cases hτ : lin κ τ
    · rw [deriv_shearedShadow (hdiff κ τ) (hlinone κ τ hτ)]
      exact coreProj_ne_zero (hreg1 κ τ (hlinderiv κ τ hτ))
    · rcases κ with i | j
      · exact (hτ trivial).elim
      · obtain ⟨b, hb⟩ := hnl j τ hτ
        have hcontdep : Continuous (dep j b) := by
          cases b
          · exact continuous_const.mul continuous_id
          · exact continuous_const.mul (continuous_const.sub continuous_id)
        have hev : ∀ᶠ τ' in 𝓝 τ, dep j b τ' < d :=
          (isOpen_lt hcontdep continuous_const).mem_nhds hb
        cases b
        · have h1 : (fun τ => shearedShadow χ w (G (Sum.inr j) τ)) =ᶠ[𝓝 τ] fun τ =>
              shearedShadow χ w
                (collarPlane (k j false) (t j false) (c j false * τ + 0), h j false) := by
            filter_upwards [hev] with τ' hτ'
            rw [hcol j false τ' (hτ'.le.trans (hdc j false))]
            have : dep j false τ' = c j false * τ' + 0 := by
              simp only [hdep, cond_false, add_zero]
            rw [this]
          rw [h1.deriv_eq]
          exact deriv_shearedShadow_collarPlane_ne_zero hχd hK
            (by
              have := hZB (Sum.inr j) τ
              rwa [hcol j false τ (hb.le.trans (hdc j false))] at this) hwK _ _
            (hG.c_pos j false).ne' 0 τ
        · have h1 : (fun τ => shearedShadow χ w (G (Sum.inr j) τ)) =ᶠ[𝓝 τ] fun τ =>
              shearedShadow χ w
                (collarPlane (k j true) (t j true) (-c j true * τ + c j true), h j true) := by
            filter_upwards [hev] with τ' hτ'
            rw [hcol j true τ' (hτ'.le.trans (hdc j true))]
            have : dep j true τ' = -c j true * τ' + c j true := by
              simp only [hdep, cond_true]
              ring
            rw [this]
          rw [h1.deriv_eq]
          exact deriv_shearedShadow_collarPlane_ne_zero hχd hK
            (by
              have := hZB (Sum.inr j) τ
              rwa [hcol j true τ (hb.le.trans (hdc j true))] at this) hwK _ _
            (neg_ne_zero.2 (hG.c_pos j true).ne') _ τ
  · -- the double points are transverse
    intro κ κ' τ τ' hQ hns
    by_cases hτ : lin κ τ
    · by_cases hτ' : lin κ' τ'
      · have hne : G κ τ ≠ G κ' τ' := fun he => hns (hE κ κ' τ τ' hτ hτ' he)
        rw [shearedShadow_of_eq_one (hlinone κ τ hτ).self_of_nhds,
          shearedShadow_of_eq_one (hlinone κ' τ' hτ').self_of_nhds] at hQ
        have hsub := sub_eq_smul_of_coreProj_eq hQ
        have hr : (G κ τ).2 - (G κ' τ').2 ≠ 0 := fun h0 => by
          rw [h0, zero_smul] at hsub
          exact hne (sub_eq_zero.1 hsub)
        rw [deriv_shearedShadow (hdiff κ τ) (hlinone κ τ hτ),
          deriv_shearedShadow (hdiff κ' τ') (hlinone κ' τ' hτ')]
        exact linearIndependent_coreProj (hreg2 κ κ' τ τ' _ hr hsub)
      · rcases κ' with i | j
        · exact (hτ' trivial).elim
        · obtain ⟨rfl, rfl⟩ := hsep j τ' hτ' κ τ hQ.symm
          exact (hns ⟨rfl, 0, by simp⟩).elim
    · rcases κ with i | j
      · exact (hτ trivial).elim
      · obtain ⟨rfl, rfl⟩ := hsep j τ hτ κ' τ' hQ
        exact (hns ⟨rfl, 0, by simp⟩).elim
  · -- there are no triple points
    intro κ κ' κ'' τ τ' τ'' hQ1 hQ2
    by_contra hcon
    rw [not_or, not_or] at hcon
    obtain ⟨h12, h23, h13⟩ := hcon
    have hlin1 : lin κ τ := by
      by_contra hτ
      rcases κ with i | j
      · exact hτ trivial
      · obtain ⟨rfl, rfl⟩ := hsep j τ hτ κ' τ' hQ1
        exact h12 ⟨rfl, 0, by simp⟩
    have hlin2 : lin κ' τ' := by
      by_contra hτ
      rcases κ' with i | j
      · exact hτ trivial
      · obtain ⟨rfl, rfl⟩ := hsep j τ' hτ κ τ hQ1.symm
        exact h12 ⟨rfl, 0, by simp⟩
    have hlin3 : lin κ'' τ'' := by
      by_contra hτ
      rcases κ'' with i | j
      · exact hτ trivial
      · obtain ⟨rfl, rfl⟩ := hsep j τ'' hτ κ' τ' hQ2.symm
        exact h23 ⟨rfl, 0, by simp⟩
    have hne12 : G κ τ ≠ G κ' τ' := fun he => h12 (hE κ κ' τ τ' hlin1 hlin2 he)
    have hne23 : G κ' τ' ≠ G κ'' τ'' := fun he => h23 (hE κ' κ'' τ' τ'' hlin2 hlin3 he)
    have hne13 : G κ τ ≠ G κ'' τ'' := fun he => h13 (hE κ κ'' τ τ'' hlin1 hlin3 he)
    rw [shearedShadow_of_eq_one (hlinone κ τ hlin1).self_of_nhds,
      shearedShadow_of_eq_one (hlinone κ' τ' hlin2).self_of_nhds] at hQ1
    rw [shearedShadow_of_eq_one (hlinone κ' τ' hlin2).self_of_nhds,
      shearedShadow_of_eq_one (hlinone κ'' τ'' hlin3).self_of_nhds] at hQ2
    have hsub1 := sub_eq_smul_of_coreProj_eq hQ1
    have hsub2 := sub_eq_smul_of_coreProj_eq hQ2
    have ha : (G κ τ).2 - (G κ' τ').2 ≠ 0 := fun h0 => by
      rw [h0, zero_smul] at hsub1
      exact hne12 (sub_eq_zero.1 hsub1)
    have hb : (G κ' τ').2 - (G κ'' τ'').2 ≠ 0 := fun h0 => by
      rw [h0, zero_smul] at hsub2
      exact hne23 (sub_eq_zero.1 hsub2)
    have hab : (G κ τ).2 - (G κ' τ').2 + ((G κ' τ').2 - (G κ'' τ'').2) ≠ 0 := fun h0 => by
      have h3 : G κ τ - G κ'' τ'' = ((G κ τ).2 - (G κ' τ').2 + ((G κ' τ').2 - (G κ'' τ'').2)) •
          ((-w, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
        rw [add_smul, ← hsub1, ← hsub2]
        abel
      rw [h0, zero_smul] at h3
      exact hne13 (sub_eq_zero.1 h3)
    exact hreg3 κ κ' κ'' τ τ' τ'' _ _ ha hb hab hsub1 hsub2

end IsCollaredCores

end Skein
