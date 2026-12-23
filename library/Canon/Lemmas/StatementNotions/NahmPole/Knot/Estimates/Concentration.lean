/-
A minimising sequence of sections.
-/
import Canon.Lemmas.Analysis.DiracSystem.Compact
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Pieces

/-!
# Minimising sequences

If the angular operator has no gap above `m`, there are sections that are Cauchy in square mean
together with their images under it and whose energies tend to their infimum `G ≤ m²`.

## Main results

* `KapustinWitten.KnotEstimate.System.exists_section_le`: a section from a test function.
* `KapustinWitten.KnotEstimate.System.exists_concentration`: the sequence.
-/

open Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [InnerProductSpace ℝ F] in
/-- Functions equal on the half space have the same integral over the base annulus. -/
theorem baseMass_congr {f g : (Fin 3 → ℝ) → F} (h : ∀ x ∈ upperThree, f x = g x) :
    baseMass f = baseMass g :=
  lintegral_congr fun x => by
    by_cases hx : x ∈ upperThree
    · simp [density, hx, h x hx]
    · simp [density_eq_zero _ x hx]

/-- A constant factor. -/
theorem baseMass_smul (a : ℝ) (f : (Fin 3 → ℝ) → F) :
    baseMass (a • f) = ENNReal.ofReal (a ^ 2) * baseMass f := by
  rw [baseMass, baseMass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ upperThree
  · simp only [density, indicator_of_mem hx, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs]
    rw [mul_left_comm _ (a ^ 2), ENNReal.ofReal_mul (sq_nonneg a)]
    ring
  · simp [density_eq_zero _ x hx]

/-- The mass is the integral of the density. -/
theorem ofReal_mass {p : (Fin 3 → ℝ) → F} {K : Set (Fin 3 → ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ upperThree) (hp : ContinuousOn p upperThree) (hp0 : ∀ x ∉ K, p x = 0) :
    ENNReal.ofReal (mass p) = ∫⁻ x, density p x := by
  have hn : ∀ x, 0 ≤ (radius x)⁻¹ * ‖p x‖ ^ 2 := fun x =>
    mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (sq_nonneg _)
  rw [mass, ofReal_integral_eq_lintegral_ofReal
    (by simpa [real_inner_self_eq_norm_sq] using integrable_weighted_inner hK hKU hp hp hp0)
    (ae_of_all _ hn)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ upperThree
  · simp [density, hx]
  · simp [density_eq_zero _ x hx, hp0 x fun h => hx (hKU h)]

/-- A piece lies over the support of its profile. -/
theorem radius_mem_of_mem_tsupport {χ : ℝ → ℝ} {f : (Fin 3 → ℝ) → F} {x : Fin 3 → ℝ}
    (hx : x ∈ tsupport (radialPiece χ f)) : radius x ∈ tsupport χ :=
  closure_minimal (fun y (hy : radialPiece χ f y ≠ 0) => subset_tsupport χ fun h =>
    hy (by simp [radialPiece, h]))
    ((isClosed_tsupport χ).preimage continuous_radius) hx

end KapustinWitten.KnotEstimate

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : System F)

/-- **A section from a test function.** -/
theorem exists_section_le {φ : (Fin 3 → ℝ) → F} (hφ : IsTest φ) {b : ℝ} (hb : 0 < b)
    (hlt : S.angularEnergy φ < b * mass φ) :
    ∃ f, S.IsSection f ∧ baseMass f = 1 ∧ (baseMass (S.angular f)).toReal ≤ b := by
  obtain ⟨χ, h1, h2, h3, h4⟩ := exists_cutoff (a := 2) (b := 3) two_pos (by norm_num)
  obtain ⟨M, hM⟩ := (h1.continuous.pow 2).bounded_above_of_compact_support
    (h2.mono fun r hr h => hr (by simp [h]))
  have h3' : tsupport χ ⊆ Ioi 0 := h3.trans fun r hr => lt_of_lt_of_le (by norm_num) hr.1
  set P : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (χ r ^ 2) with hP
  have hPm : Measurable P := (h1.continuous.pow 2).measurable.ennreal_ofReal
  have hL0 : profileLength P ≠ 0 := profileLength_ne_zero fun r hr => by simp [P, h4 r hr]
  have hLT : profileLength P ≠ ⊤ := profileLength_ne_top (a := 2 / 2) (b := 3 + 2 / 2) (by norm_num)
    M fun r => by
      by_cases hr : r ∈ Icc (2 / 2 : ℝ) (3 + 2 / 2)
      · rw [indicator_of_mem hr]
        exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM r))
      · simp [P, image_eq_zero_of_notMem_tsupport fun h => hr (h3 h)]
  have hsec : ∀ s : ℝ, 0 < s → S.IsSection (sphereExtend s φ) := fun s hs => by
    simpa using S.isSection_sphereExtend hφ hs 1
  have hT : ∀ s : ℝ, 0 < s → ∀ x ∈ upperThree,
      S.angular (sphereExtend s φ) x = sphereExtend s (S.angular φ) x := fun s hs x hx =>
    S.angular_sphere hs hx (hφ.1.differentiable (by simp) _)
  have hTc : ContinuousOn (S.angular φ) upperThree :=
    S.continuousOn_angular (hφ.1.of_le (by simp)).contDiffOn
  obtain ⟨s, hs, hsb⟩ : ∃ s > (0 : ℝ), baseMass (S.angular (sphereExtend s φ)) <
      ENNReal.ofReal b * baseMass (sphereExtend s φ) := by
    by_contra! hall
    have h := lintegral_mass_sphereExtend hφ.1.continuous.continuousOn h1.continuous
    have h' := lintegral_mass_sphereExtend hTc h1.continuous
    have hle : ENNReal.ofReal b * (profileLength P * ∫⁻ x, density φ x) ≤
        profileLength P * ∫⁻ x, density (S.angular φ) x := by
      rw [← h, ← h', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioi fun s (hs : 0 < s) => ?_
      have hd : ∫⁻ x, P (radius x) * density (sphereExtend s (S.angular φ)) x =
          ∫⁻ x, P (radius x) * density (S.angular (sphereExtend s φ)) x :=
        lintegral_congr fun x => by
          by_cases hx : x ∈ upperThree
          · simp [density, hx, hT s hs x hx]
          · simp [density_eq_zero _ x hx]
      rw [mul_left_comm]
      refine mul_le_mul_right ?_ _
      rw [lintegral_profile (hsec s hs).smooth.continuousOn (hsec s hs).hom hPm, hd,
        lintegral_profile (S.continuousOn_angular ((hsec s hs).smooth.of_le (by simp)))
          (hsec s hs).hom_angular hPm, mul_left_comm]
      exact mul_le_mul_right (hall s hs) _
    rw [mul_left_comm, ENNReal.mul_le_mul_iff_right hL0 hLT,
      ← ofReal_mass hφ.2.1 hφ.2.2 hφ.1.continuous.continuousOn
        (fun x hx => image_eq_zero_of_notMem_tsupport hx),
      ← ofReal_mass hφ.2.1 hφ.2.2 hTc (fun x hx => S.angular_eq_zero hx),
      ← ENNReal.ofReal_mul hb.le, ENNReal.ofReal_le_ofReal_iff (mass_nonneg _)] at hle
    exact hlt.not_ge hle
  have hfin := (hsec s hs).baseMass_ne_top.1
  set B := (baseMass (sphereExtend s φ)).toReal
  have hB : 0 < B := ENNReal.toReal_pos (fun h => by simp [h] at hsb) hfin
  set a := (Real.sqrt B)⁻¹
  have ha : a ^ 2 = B⁻¹ := by rw [inv_pow, Real.sq_sqrt hB.le]
  refine ⟨a • sphereExtend s φ, S.isSection_sphereExtend hφ hs a, ?_, ?_⟩
  · rw [baseMass_smul, ha, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (inv_nonneg.2 hB.le),
      inv_mul_cancel₀ hB.ne', ENNReal.ofReal_one]
  · rw [baseMass_congr (g := a • S.angular (sphereExtend s φ)) fun x hx =>
      S.angular_const_smul ((hsec s hs).differentiableAt hx) a, baseMass_smul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sq_nonneg a), ha, inv_mul_le_iff₀ hB, mul_comm]
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hsb.le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb.le] at this

/-- **The sequence.** -/
theorem exists_concentration [FiniteDimensional ℝ F] {m : ℝ} (hm0 : 0 ≤ m)
    (hno : ∀ γ > m, ∃ u, IsTest u ∧ S.angularEnergy u < γ ^ 2 * mass u) :
    ∃ G : ℝ, 0 ≤ G ∧ G ≤ m ^ 2 ∧ (∀ u, IsTest u → G * mass u ≤ S.angularEnergy u) ∧
      ∃ f : ℕ → (Fin 3 → ℝ) → F, (∀ n, S.IsSection (f n)) ∧ (∀ n, baseMass (f n) = 1) ∧
        (∀ n, (baseMass (S.angular (f n))).toReal ≤ G + 1 / ((n : ℝ) + 1)) ∧
        ∀ ε > (0 : ℝ), ∃ N, ∀ i, N ≤ i → ∀ j, N ≤ j →
          baseMass (f i - f j) ≤ ENNReal.ofReal ε ∧
            baseMass (S.angular (f i) - S.angular (f j)) ≤ ENNReal.ofReal ε := by
  set Rs : Set ℝ := {r | ∃ u, IsTest u ∧ 0 < mass u ∧ r = S.angularEnergy u / mass u}
  have hpos : ∀ u, S.angularEnergy u < 0 * mass u → False := fun u h => by
    simp [angularEnergy, (mass_nonneg _).not_gt] at h
  have hex : ∀ γ > m, ∃ r ∈ Rs, r < γ ^ 2 := fun γ hγ => by
    obtain ⟨u, hu, hlt⟩ := hno γ hγ
    have hm : 0 < mass u := (mass_nonneg u).lt_of_ne fun h => hpos u (by simpa [← h] using hlt)
    exact ⟨_, ⟨u, hu, hm, rfl⟩, (div_lt_iff₀ hm).2 hlt⟩
  have hne : Rs.Nonempty := let ⟨r, hr, _⟩ := hex (m + 1) (by simp); ⟨r, hr⟩
  have hbdd : BddBelow Rs := ⟨0, fun r ⟨u, _, hm, hr⟩ =>
    hr ▸ div_nonneg (mass_nonneg _) hm.le⟩
  set G := sInf Rs
  have hG0 : 0 ≤ G := le_csInf hne fun r ⟨u, _, hm, hr⟩ => hr ▸ div_nonneg (mass_nonneg _) hm.le
  have hGm : G ≤ m ^ 2 := by
    refine le_of_forall_pos_le_add fun e he => ?_
    obtain ⟨r, hr, hlt⟩ := hex (Real.sqrt (m ^ 2 + e)) (by
      rw [gt_iff_lt, Real.lt_sqrt hm0]; linarith)
    rw [Real.sq_sqrt (by positivity)] at hlt
    exact (csInf_le hbdd hr).trans hlt.le
  have hG : ∀ u, IsTest u → G * mass u ≤ S.angularEnergy u := fun u hu => by
    rcases (mass_nonneg u).eq_or_lt with h | h
    · rw [← h, mul_zero]; exact mass_nonneg _
    · exact (le_div_iff₀ h).1 (csInf_le hbdd ⟨u, hu, h, rfl⟩)
  have hseq : ∀ n : ℕ, ∃ f, S.IsSection f ∧ baseMass f = 1 ∧
      (baseMass (S.angular f)).toReal ≤ G + 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨r, ⟨u, hu, hm, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right G (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))
    exact S.exists_section_le hu (by positivity) ((div_lt_iff₀ hm).1 hlt)
  choose f hf hf1 hfT using hseq
  -- the pieces in one annulus
  obtain ⟨χ, h1, h2, h3, h4⟩ := exists_cutoff (a := 2) (b := 3) two_pos (by norm_num)
  have h3' : tsupport χ ⊆ Ioi 0 := h3.trans fun r hr => lt_of_lt_of_le (by norm_num) hr.1
  set κ := (sqProfile χ).toReal
  have hκ : 0 < κ := sqProfile_toReal_pos h1.continuous h2 h3' h4
  set u : ℕ → (Fin 3 → ℝ) → F := fun n => radialPiece χ (f n)
  have hu : ∀ n, IsTest (u n) := fun n => (hf n).piece χ h1 h2 h3'
  have hRu : ∀ (g : (Fin 3 → ℝ) → F), ∀ x ∈ tsupport (radialPiece χ g),
      1 ≤ radius x ∧ radius x ≤ 4 := fun g x hx => by
    have := h3 (radius_mem_of_mem_tsupport hx)
    exact ⟨le_trans (by norm_num) this.1, this.2.trans (by norm_num)⟩
  have hm : ∀ n, mass (u n) = κ := fun n => by
    rw [((hf n).mass_radialPiece h1 h2 h3').2, hf1 n, ENNReal.toReal_one, mul_one]
  have hE : ∀ n, S.angularEnergy (u n) ≤ κ * (G + 1 / ((n : ℝ) + 1)) := fun n => by
    rw [((hf n).angularEnergy_radialPiece h1 h2 h3').2]
    exact mul_le_mul_of_nonneg_left (hfT n) hκ.le
  set κ' := (sqProfile fun r => r * deriv χ r).toReal
  have heu : ∀ n, mass (euler (u n)) = κ' := fun n => by
    obtain ⟨e1, e2, e3, e4⟩ := (hf n).euler_radialPiece h1 h2 h3'
    rw [e4, ((hf n).mass_radialPiece e1 e2 e3).2, hf1 n, ENNReal.toReal_one, mul_one]
  obtain ⟨C, hC, hbound⟩ := S.exists_annulus_bound (a := 1) (b := 4) one_pos
  have hint : ∀ n, Integrable fun x => ‖u n x‖ ^ 2 := fun n =>
    ((hu n).1.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hu n).2.1 fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  have h2u : ∀ n, ∫ x, ‖u n x‖ ^ 2 ≤ 4 * κ := fun n => by
    rw [← hm n, mass, ← integral_const_mul]
    refine integral_mono (hint n)
      ((integrable_mass (hu n).1.continuous (hu n).2.1 (hu n).2.2).const_mul 4) fun x => ?_
    by_cases hx : x ∈ tsupport (u n)
    · obtain ⟨r1, r4⟩ := hRu _ x hx
      rw [← mul_assoc, ← div_eq_mul_inv]
      exact le_mul_of_one_le_left (sq_nonneg _) ((one_le_div (one_pos.trans_le r1)).2 r4)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hLu : ∀ n, ∫ x, ‖S.opThree (u n) x‖ ^ 2 ≤ κ' + κ * (G + 1) := fun n => by
    refine le_trans ?_ (add_le_add (heu n).le ((hE n).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ((div_le_one (by positivity)).2 (le_add_of_nonneg_left
        (Nat.cast_nonneg n))))
      hκ.le)))
    rw [← S.integral_radius_norm_sq_opThree (hu n).1 (hu n).2.1 (hu n).2.2]
    have hc := S.continuousOn_opThree ((hu n).1.of_le (by simp)).contDiffOn
    refine integral_mono (integrable_of_upperThree (hu n).2.1 (hu n).2.2
      (fun x hx => (hc.continuousAt (isOpen_upperThree.mem_nhds hx)).norm.pow 2)
      fun x hx => by simp [S.opThree_eq_zero hx]) (integrable_of_upperThree (hu n).2.1 (hu n).2.2
      (fun x hx => continuous_radius.continuousAt.mul
        ((hc.continuousAt (isOpen_upperThree.mem_nhds hx)).norm.pow 2))
      fun x hx => by simp [S.opThree_eq_zero hx]) fun x => ?_
    by_cases hx : x ∈ tsupport (u n)
    · exact le_mul_of_one_le_left (sq_nonneg _) (hRu _ x hx).1
    · simp [S.opThree_eq_zero hx]
  have hD : ∀ n, ∑ i, ∫ x, ‖fderiv ℝ (u n) x (Pi.basisFun ℝ (Fin 3) i)‖ ^ 2 ≤
      4 * κ + C * (κ' + κ * (G + 1) + 4 * κ) := fun n => by
    have h := hbound (u n) (hu n).1 (hu n).2.1 (hu n).2.2 (hRu _)
    simp only [Pi.basisFun_apply]
    have h0 : 0 ≤ ∫ x, (x 2 ^ 2)⁻¹ * ‖u n x‖ ^ 2 := integral_nonneg fun x => by positivity
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (hLu n) (h2u n)) hC]
  set K : Set (Fin 3 → ℝ) := Icc (fun _ => -4) fun _ => 4
  obtain ⟨σ, hσ, hcau⟩ := DiracSystem.exists_subseq_cauchy_integral_norm_sq_of_basis
    (μ := volume) (Pi.basisFun ℝ (Fin 3)) (K := K) isCompact_Icc
    (fun n => (hu n).1.of_le (by simp)) (fun n x hx => by
      refine image_eq_zero_of_notMem_tsupport fun h => hx ?_
      have hb : ∀ i, |x i| ≤ 4 := fun i => (Real.abs_le_sqrt
        (Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i))).trans (hRu _ x h).2
      exact ⟨fun i => (abs_le.1 (hb i)).1, fun i => (abs_le.1 (hb i)).2⟩)
    (B := 4 * κ + C * (κ' + κ * (G + 1) + 4 * κ)) (fun n => (h2u n).trans
      (le_add_of_nonneg_right (mul_nonneg hC (by positivity)))) hD
  have hd : ∀ n, 1 / ((σ n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := fun n =>
    one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.2 (hσ.id_le n)) le_rfl)
  refine ⟨G, hG0, hGm, hG, f ∘ σ, fun n => hf _, fun n => hf1 _,
    fun n => (hfT _).trans (add_le_add le_rfl (hd n)), fun ε hε => ?_⟩
  obtain ⟨N1, hN1⟩ := hcau (ε * κ / (2 * (1 + G))) (by positivity)
  obtain ⟨N2, hN2⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 8 by positivity)
  refine ⟨max N1 N2, fun i hi j hj => ?_⟩
  set d := f (σ i) - f (σ j)
  have hds : S.IsSection d := (hf _).sub (hf _)
  have hdp : radialPiece χ d = u (σ i) - u (σ j) :=
    funext fun x => by simp [d, u, radialPiece, smul_sub]
  have hB : (1 + G) * (baseMass d).toReal ≤ ε / 2 := by
    have hle : mass (radialPiece χ d) ≤ ∫ x, ‖u (σ i) x - u (σ j) x‖ ^ 2 := by
      have hp := hds.piece χ h1 h2 h3'
      refine integral_mono (integrable_mass hp.1.continuous hp.2.1 hp.2.2)
        ((((hu _).1.continuous.sub (hu _).1.continuous).norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.intro hp.2.1 fun x hx => ?_)) fun x => ?_
      · simpa [hdp] using image_eq_zero_of_notMem_tsupport hx
      by_cases hx : x ∈ tsupport (radialPiece χ d)
      · rw [hdp]
        exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ (hRu _ x hx).1)
      · have := image_eq_zero_of_notMem_tsupport hx
        simp [this]
    rw [(hds.mass_radialPiece h1 h2 h3').2] at hle
    have := hle.trans (hN1 i ((le_max_left _ _).trans hi) j ((le_max_left _ _).trans hj)).le
    rw [le_div_iff₀ (by positivity)] at this
    exact le_of_mul_le_mul_left (by linarith) hκ
  have hBT : (baseMass (S.angular d)).toReal ≤ ε := by
    have hQ := S.gapForm_sub_le hG (hu (σ i)) (hu (σ j))
    rw [← hdp] at hQ
    simp only [gapForm_self, (hds.angularEnergy_radialPiece h1 h2 h3').2,
      (hds.mass_radialPiece h1 h2 h3').2, hm] at hQ
    have hk : ∀ k, max N1 N2 ≤ k → S.angularEnergy (u (σ k)) - G * κ ≤ κ * (ε / 8) := fun k hk => by
      have h' : 1 / ((k : ℝ) + 1) ≤ 1 / ((N2 : ℝ) + 1) := one_div_le_one_div_of_le (by positivity)
        (add_le_add (Nat.cast_le.2 ((le_max_right _ _).trans hk)) le_rfl)
      nlinarith [hE (σ k), hd k]
    have hGB : G * (baseMass d).toReal ≤ ε / 2 := by
      linarith [ENNReal.toReal_nonneg (a := baseMass d)]
    refine le_of_mul_le_mul_left ?_ hκ
    nlinarith [hk i hi, hk j hj]
  have hfin := hds.baseMass_ne_top
  refine ⟨(ENNReal.le_ofReal_iff_toReal_le hfin.1 hε.le).2 (by
    linarith [mul_nonneg hG0 (ENNReal.toReal_nonneg (a := baseMass d))]), ?_⟩
  have e : ∀ x ∈ upperThree, (S.angular (f (σ i)) - S.angular (f (σ j))) x = S.angular d x :=
    fun x hx => (S.angular_sub ((hf _).differentiableAt hx) ((hf _).differentiableAt hx)).symm
  simp only [Function.comp_apply]
  rw [baseMass_congr e]
  exact (ENNReal.le_ofReal_iff_toReal_le hfin.2 hε.le).2 hBT

end KapustinWitten.KnotEstimate.System

end
