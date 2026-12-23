import Canon.NumberTheory.ModularForms.Cusps

open Matrix OnePoint ModularGroup Filter Topology TopologicalSpace ExtendedUpperHalfPlane
open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace ModularForms.CuspsSanity

/-- `6` is a divisor of `12`; `4` is not a divisor of `6`. -/
theorem divisor_test : 6 ∈ Nat.divisors 12 ∧ 4 ∉ Nat.divisors 6 := by
  refine ⟨Nat.mem_divisors.mpr ⟨by norm_num, by norm_num⟩, fun h => ?_⟩
  have := (Nat.mem_divisors.mp h).1
  omega

/-- An element of `Γ₀(N)`, `N > 1`, does not send the cusp `0` to `∞`. -/
lemma Gamma0_smul_zero_ne_infty {N : ℕ} (hN : 1 < N) {g : SL(2, ℤ)}
    (hg : g ∈ CongruenceSubgroup.Gamma0 N) : g • ((0 : ℚ) : OnePoint ℚ) ≠ ∞ := by
  intro h
  change (SpecialLinearGroup.mapGL ℚ g) • ((0 : ℚ) : OnePoint ℚ) = ∞ at h
  rw [smul_some_eq_ite] at h
  split_ifs at h with h11
  · have h11' : g 1 1 = 0 := by simpa using h11
    have hdet := g.det_coe
    rw [det_fin_two, h11'] at hdet
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hg
    have h1 : (N : ℤ) ∣ 1 := dvd_trans hg ⟨-g 0 1, by linear_combination -hdet⟩
    have h1' : N ∣ 1 := by exact_mod_cast h1
    have := Nat.le_of_dvd one_pos h1'
    omega
  · exact OnePoint.coe_ne_infty _ h

/-- The lower-left entry of `δ(h) = γ T^h γ⁻¹` for `γ = cuspMatrix q` is `-h b²`, `b` the
denominator of `q`. -/
lemma conj_apply_one_zero (q : ℚ) (h : ℕ) :
    (cuspMatrix q * T ^ h * (cuspMatrix q)⁻¹) 1 0 = -((h : ℤ) * q.den ^ 2) := by
  have hT : ((T ^ h : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, (h : ℤ); 0, 1] := by
    rw [← zpow_natCast]; exact coe_T_zpow _
  have hA : ((cuspMatrix q : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![q.num, -Int.gcdB q.num q.den; (q.den : ℤ), Int.gcdA q.num q.den] := rfl
  have hinv : (((cuspMatrix q)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      adjugate ((cuspMatrix q : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) :=
    Matrix.SpecialLinearGroup.coe_inv (cuspMatrix q)
  change (((cuspMatrix q : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
    ((T ^ h : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
      (((cuspMatrix q)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = _
  rw [hinv, hT, hA, adjugate_fin_two_of, mul_fin_two, mul_fin_two]
  simp
  ring

lemma conj_mem_Gamma0_iff (N : ℕ) (q : ℚ) (h : ℕ) :
    cuspMatrix q * T ^ h * (cuspMatrix q)⁻¹ ∈ CongruenceSubgroup.Gamma0 N ↔
      (N : ℤ) ∣ h * q.den ^ 2 := by
  rw [CongruenceSubgroup.Gamma0_mem, conj_apply_one_zero, ZMod.intCast_zmod_eq_zero_iff_dvd,
    dvd_neg]

/-- The point `(n + 1) i` of `ℍ`. -/
def upPt (n : ℕ) : ℍ :=
  UpperHalfPlane.mk (((n : ℝ) + 1 : ℝ) * Complex.I) (by simpa using Nat.cast_add_one_pos (α := ℝ) n)

lemma upPt_im (n : ℕ) : (upPt n).im = n + 1 := by
  simp [upPt]

/-- The point `ε + ε² i` of `ℍ`, `ε = 1 / (n + 1)`: it tends to `0` tangentially. -/
def tanPt (n : ℕ) : ℍ :=
  UpperHalfPlane.mk (((n : ℝ) + 1)⁻¹ + ((((n : ℝ) + 1)⁻¹ ^ 2 : ℝ) : ℂ) * Complex.I) (by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    positivity)

/-- `SL(2, ℤ)` has exactly one cusp: all of `ℙ¹(ℚ)` is one orbit. -/
theorem cusps_top_subsingleton : Subsingleton (Cusps (⊤ : Subgroup SL(2, ℤ))) := by
  have key : ∀ c : OnePoint ℚ, (Quotient.mk _ c : Cusps ⊤) = Quotient.mk _ ∞ := by
    intro c
    obtain ⟨g, hg⟩ := c.exists_mem_SL2 ℤ
    exact Quotient.sound (MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨⟨g, Subgroup.mem_top g⟩, hg⟩))
  exact ⟨fun a b => Quotient.inductionOn₂ a b fun x y => (key x).trans (key y).symm⟩

/-- For `N > 1` the cusps `∞` and `0` of `Γ₀(N)` are distinct. -/
theorem cusps_Gamma0_infty_ne_zero {N : ℕ} (hN : 1 < N) :
    (Quotient.mk _ ∞ : Cusps (CongruenceSubgroup.Gamma0 N)) ≠
      Quotient.mk _ ((0 : ℚ) : OnePoint ℚ) := by
  intro h
  obtain ⟨⟨g, hg⟩, hg0⟩ :=
    MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
  exact Gamma0_smul_zero_ne_infty hN hg hg0

/-- Step (1) is correct: `cuspMatrix α` sends `∞` to `α`. -/
theorem cuspMatrix_smul_infty (α : OnePoint ℚ) : cuspMatrix α • (∞ : OnePoint ℚ) = α := by
  cases α with
  | infty => exact one_smul _ _
  | coe q =>
    change (SpecialLinearGroup.mapGL ℚ (cuspMatrix q)) • (∞ : OnePoint ℚ) = q
    have h10 : (SpecialLinearGroup.mapGL ℚ (cuspMatrix q)) 1 0 = ((q.den : ℤ) : ℚ) := rfl
    have h00 : (SpecialLinearGroup.mapGL ℚ (cuspMatrix q)) 0 0 = (q.num : ℚ) := rfl
    have hd : ((q.den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    rw [smul_infty_eq_ite, h10, h00, if_neg hd, Int.cast_natCast, Rat.num_div_den]

/-- The width of `∞` for `Γ(1) = SL(2, ℤ)` is `1`. -/
theorem cuspWidth_top_infty : cuspWidth ⊤ ∞ = 1 := by
  unfold cuspWidth
  exact le_antisymm (Nat.sInf_le ⟨one_pos, Subgroup.mem_top _⟩)
    (le_csInf ⟨1, one_pos, Subgroup.mem_top _⟩ fun h hh => hh.1)

/-- The width of the cusp `0` for `Γ₀(N)` is `N`. -/
theorem cuspWidth_Gamma0_zero (N : ℕ) [NeZero N] :
    cuspWidth (CongruenceSubgroup.Gamma0 N) ((0 : ℚ) : OnePoint ℚ) = N := by
  have h0 : (0 : ℚ).den = 1 := rfl
  have key : ∀ h : ℕ, cuspMatrix ((0 : ℚ) : OnePoint ℚ) * T ^ h *
      (cuspMatrix ((0 : ℚ) : OnePoint ℚ))⁻¹ ∈ CongruenceSubgroup.Gamma0 N ↔ N ∣ h := by
    intro h
    rw [conj_mem_Gamma0_iff, h0, Nat.cast_one, one_pow, mul_one]
    exact Int.natCast_dvd_natCast
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  unfold cuspWidth
  simp only [key]
  exact le_antisymm (Nat.sInf_le ⟨hN, dvd_refl N⟩)
    (le_csInf ⟨N, hN, dvd_refl N⟩ fun h hh => Nat.le_of_dvd hh.1 hh.2)

/-- The width of the cusp `1/2` for `Γ₀(8)` is `2`. -/
theorem cuspWidth_Gamma0_eight_half :
    cuspWidth (CongruenceSubgroup.Gamma0 8) ((2⁻¹ : ℚ) : OnePoint ℚ) = 2 := by
  have hd : (2⁻¹ : ℚ).den = 2 := by simp
  have key : ∀ h : ℕ, cuspMatrix ((2⁻¹ : ℚ) : OnePoint ℚ) * T ^ h *
      (cuspMatrix ((2⁻¹ : ℚ) : OnePoint ℚ))⁻¹ ∈ CongruenceSubgroup.Gamma0 8 ↔ 2 ∣ h := by
    intro h
    rw [conj_mem_Gamma0_iff, hd, show ((2 : ℕ) : ℤ) ^ 2 = 4 by norm_num,
      show ((8 : ℕ) : ℤ) = 8 by norm_num]
    omega
  unfold cuspWidth
  simp only [key]
  refine le_antisymm (Nat.sInf_le ⟨two_pos, dvd_refl 2⟩) (le_csInf ⟨2, two_pos, dvd_refl 2⟩ ?_)
  rintro h ⟨hpos, hdvd⟩
  omega

/-- `ℍ` is an open subset of `ℍ*`. -/
theorem isOpen_range_inl : IsOpen (Set.range ofUpperHalfPlane) :=
  isOpen_generateFrom_of_mem (Or.inl ⟨Set.univ, isOpen_univ, Set.image_univ.symm⟩)

/-- The points `(n + 1) i` of `ℍ` tend to the cusp `∞` in `ℍ*`: the cusps are not isolated. -/
theorem tendsto_inl_infty :
    Tendsto (fun n : ℕ => ofUpperHalfPlane (upPt n)) atTop (𝓝 (cusp ∞)) := by
  refine tendsto_nhds_generateFrom_iff.mpr ?_
  rintro s (⟨U, -, rfl⟩ | ⟨α, t, -, rfl⟩) hs
  · obtain ⟨z, -, hz⟩ := hs
    exact absurd hz Sum.inl_ne_inr
  · rcases hs with hs | ⟨z, -, hz⟩
    · obtain rfl := Sum.inr_injective hs
      obtain ⟨m, hm⟩ := exists_nat_gt t
      refine mem_atTop_sets.mpr ⟨m, fun n hn => Or.inr ⟨upPt n, ?_, rfl⟩⟩
      change t < (upPt n).im
      rw [upPt_im]
      have : (m : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    · exact absurd hz Sum.inl_ne_inr

/-- Non-instance: the points `ε + ε² i`, `ε = 1 / (n + 1)`, tend to `0` in `ℂ` but not in `ℍ*`:
they approach tangentially and avoid the horodisc at `0` of radius `1/2`. -/
theorem not_tendsto_tangential :
    ¬ Tendsto (fun n : ℕ => ofUpperHalfPlane (tanPt n)) atTop (𝓝 (cusp ((0 : ℚ) : OnePoint ℚ))) := by
  intro h
  have hU : IsOpen (insert (Sum.inr ((0 : ℚ) : OnePoint ℚ))
      (Sum.inl '' UpperHalfPlane.horoball ((0 : ℚ) : OnePoint ℚ) (1 / 2)) :
        Set ExtendedUpperHalfPlane) :=
    isOpen_generateFrom_of_mem (Or.inr ⟨((0 : ℚ) : OnePoint ℚ), 1 / 2, by norm_num, rfl⟩)
  obtain ⟨n, hn⟩ := nonempty_of_mem (mem_map.mp (h (hU.mem_nhds (Set.mem_insert _ _))))
  rcases hn with hn | ⟨z, hz, hzn⟩
  · exact Sum.inl_ne_inr hn
  · obtain rfl := Sum.inl_injective hzn
    change dist (tanPt n : ℂ) (((0 : ℚ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) < 1 / 2 at hz
    set ε : ℝ := ((n : ℝ) + 1)⁻¹ with hε
    set w : ℂ := (tanPt n : ℂ) - (((0 : ℚ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) with hw
    rw [Complex.dist_eq] at hz
    have hre : w.re = ε := by
      simp only [hw, tanPt, UpperHalfPlane.coe_mk, Complex.sub_re, Complex.add_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Rat.cast_zero, Complex.zero_re]
      ring
    have him : w.im = ε ^ 2 - 1 / 2 := by
      simp only [hw, tanPt, UpperHalfPlane.coe_mk, Complex.sub_im, Complex.add_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Rat.cast_zero, Complex.zero_im]
      ring
    have hz' : ‖w‖ < 1 / 2 := hz
    have h4 : ‖w‖ ^ 2 < (1 / 2) ^ 2 := by nlinarith [norm_nonneg w, hz']
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him] at h4
    nlinarith [sq_nonneg (ε ^ 2)]

/-- For `N > 1` the cusps `∞` and `0` give distinct points of `X₀(N)`. -/
theorem X0_infty_ne_zero {N : ℕ} (hN : 1 < N) :
    (Quotient.mk _ (cusp ∞) : ModularCurve.X0 N) ≠
      Quotient.mk _ (cusp ((0 : ℚ) : OnePoint ℚ)) := by
  intro h
  obtain ⟨⟨g, hg⟩, hg0⟩ :=
    MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
  have h2 : (Sum.inr (g • ((0 : ℚ) : OnePoint ℚ)) : ℍ ⊕ OnePoint ℚ) = Sum.inr ∞ := hg0
  exact Gamma0_smul_zero_ne_infty hN hg (Sum.inr_injective h2)

/-- `X₀(1)` has a single cusp: every cusp is identified with `∞`. -/
theorem X0_one_cusp (c : OnePoint ℚ) :
    (Quotient.mk _ (cusp c) : ModularCurve.X0 1) =
      Quotient.mk _ (cusp ∞) := by
  obtain ⟨g, hg⟩ := c.exists_mem_SL2 ℤ
  have hmem : g ∈ CongruenceSubgroup.Gamma0 1 := by
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_one]
    exact one_dvd _
  refine Quotient.sound (MulAction.orbitRel_apply.mpr
    (MulAction.mem_orbit_iff.mpr ⟨⟨g, hmem⟩, ?_⟩))
  change (Sum.inr (SpecialLinearGroup.mapGL ℚ g • ∞) : ℍ ⊕ OnePoint ℚ) = Sum.inr c
  rw [hg]

/-- The cusp `∞` of `X₀(N)` lies in the closure of the image of `ℍ`. -/
theorem X0_infty_mem_closure (N : ℕ) :
    (Quotient.mk _ (cusp ∞) : ModularCurve.X0 N) ∈
      closure (Set.range fun z : ℍ =>
        (Quotient.mk _ (ofUpperHalfPlane z) : ModularCurve.X0 N)) :=
  mem_closure_of_tendsto
    (((continuous_quotient_mk' (s := MulAction.orbitRel (CongruenceSubgroup.Gamma0 N)
      ExtendedUpperHalfPlane)).tendsto _).comp tendsto_inl_infty)
    (Eventually.of_forall fun n => ⟨upPt n, rfl⟩)

end ModularForms.CuspsSanity
