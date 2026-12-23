/-
The two sides of a lift of a pants curve, told by the ends of the other lifts.
-/
import Canon.Lemmas.Teichmuller.Penner.PantsAxes
import Canon.Lemmas.Teichmuller.Penner.WPAxes
import Canon.Lemmas.Teichmuller.Penner.RegionBoundary

/-!
# The sides of a lift and the ends of other lifts

In the coordinate of its axis a lift of a pants curve stays in a cone about the imaginary axis, so
it has a left side, which contains the points near the negative reals, and a right side.  The
iterates of another lift tend to an end of its axis; so the lift lies on the left exactly when
that end is negative.

## Main statements

* `Teichmuller.exists_sides_of_cone`: the left and the right side.
* `Teichmuller.tendsto_zpow_smul_end`: the iterates tend to the attracting end.
* `Teichmuller.subset_left_iff`: the side of another lift.
-/

open UpperHalfPlane Topology Filter Set Matrix
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

variable {S : Type*} [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} {κ : Type*}
  {c : κ → C(Circle, S)} [Finite κ] [T2Space S]

/-- **The sides of a lift.**  The left side contains the points near the negative reals, the
right side those near the positive reals. -/
theorem exists_sides_of_cone (hp : IsUniformization Δ p) (hc : IsPantsSystem c) {i : κ}
    {l : C(ℝ, ℍ)} (hl : ∀ s, p (l s) = turns (c i) s) {q : SL(2, ℝ)} {k : ℝ}
    (hk : ∀ z ∈ range l, |(q⁻¹ • z).re| ≤ k * (q⁻¹ • z).im) :
    ∃ V W : Set ℍ, IsOpen V ∧ IsOpen W ∧ Disjoint V W ∧ V ∪ W = (range l)ᶜ ∧
      range l ⊆ closure V ∧ range l ⊆ closure W ∧
      ∀ (u : ℕ → ℍ) (x : ℝ), Tendsto (fun n => ((q⁻¹ • u n : ℍ) : ℂ)) atTop (𝓝 (x : ℂ)) →
        (x < 0 → ∀ᶠ n in atTop, u n ∈ V) ∧ (0 < x → ∀ᶠ n in atTop, u n ∈ W) := by
  obtain ⟨Ψ, hΨ, hΨlim⟩ := exists_homeomorph_arc_to_axis
    (exists_isArc_of_cone hp hc (isConeCoordinate_smul Δ q) hl hk).1
  let Θ : ℍ ≃ₜ ℍ := (Homeomorph.smul q⁻¹ : ℍ ≃ₜ ℍ).trans Ψ
  have hΘ : ∀ z, Θ z = Ψ (q⁻¹ • z) := fun z => rfl
  have hmem : ∀ z, z ∈ range l ↔ (Θ z).re = 0 := fun z => by
    have h : Θ '' range l = {z | z.re = 0} := (image_comp Ψ _ (range l)).trans hΨ
    rw [← Θ.injective.mem_set_image, h]
    rfl
  have hcl : ∀ {s : Set ℂ}, IsOpen s → ∀ {z : ℍ}, (Θ z : ℂ) ∈ closure s →
      z ∈ closure (Θ ⁻¹' (UpperHalfPlane.coe ⁻¹' s)) := by
    intro s hs z h
    rw [← Θ.preimage_closure, mem_preimage]
    exact UpperHalfPlane.isOpenEmbedding_coe.isOpenMap.preimage_closure_subset_closure_preimage h
  refine ⟨Θ ⁻¹' {z | z.re < 0}, Θ ⁻¹' {z | 0 < z.re},
    (isOpen_lt UpperHalfPlane.continuous_re continuous_const).preimage Θ.continuous,
    (isOpen_lt continuous_const UpperHalfPlane.continuous_re).preimage Θ.continuous,
    disjoint_left.2 fun z h h' => lt_asymm (α := ℝ) h h', ?_, ?_, ?_, fun u x hu => ?_⟩
  · ext z
    simp only [mem_union, mem_preimage, mem_ofPred_eq, mem_compl_iff, hmem]
    exact ⟨fun h => h.elim ne_of_lt ne_of_gt, lt_or_gt_of_ne⟩
  · intro z hz
    refine hcl (s := {w : ℂ | w.re < 0}) (isOpen_lt Complex.continuous_re continuous_const) ?_
    rw [Complex.closure_setOfPred_re_lt]
    exact ((hmem z).1 hz).le
  · intro z hz
    refine hcl (s := {w : ℂ | 0 < w.re}) (isOpen_lt continuous_const Complex.continuous_re) ?_
    rw [Complex.closure_setOfPred_lt_re]
    exact ((hmem z).1 hz).ge
  -- the point at infinity stays
  set y : ℂ := ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I)
  have hne : (x : ℂ) + Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have h0 : Tendsto (fun n => horoCayley (q⁻¹ • u n)) atTop (𝓝 y) :=
    (hu.sub_const _).div (hu.add_const _) hne
  have h1 : Tendsto (fun n => horoCayley (Θ (u n))) atTop (𝓝 y) := by
    have h := hΨlim (map (fun n => q⁻¹ • u n) atTop) y (norm_div_ofReal_I x) h0
    exact h
  have hy : y.im = -(2 * x) / Complex.normSq ((x : ℂ) + Complex.I) := by
    rw [Complex.div_im, ← sub_div]
    simp
    ring
  have hsign : ∀ z : ℍ, (horoCayley z).im = -(2 * z.re) / Complex.normSq ((z : ℂ) + Complex.I) :=
    fun z => by
    rw [horoCayley, Complex.div_im, ← sub_div]
    simp
    ring
  have hpos : 0 < Complex.normSq ((x : ℂ) + Complex.I) := Complex.normSq_pos.2 hne
  have h2 := (Complex.continuous_im.tendsto y).comp h1
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · filter_upwards [h2.eventually_const_lt (show (0 : ℝ) < y.im by
      rw [hy]; exact div_pos (by linarith) hpos)] with n hn
    simp only [Function.comp_apply, hsign] at hn
    show (Θ (u n)).re < 0
    by_contra h
    exact (div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _)).not_gt hn
  · filter_upwards [h2.eventually_lt_const (show y.im < (0 : ℝ) by
      rw [hy]; exact div_neg_of_neg_of_pos (by linarith) hpos)] with n hn
    simp only [Function.comp_apply, hsign] at hn
    show 0 < (Θ (u n)).re
    by_contra h
    exact (div_nonneg (by linarith) (Complex.normSq_nonneg _)).not_gt hn

omit [TopologicalSpace S] [Finite κ] [T2Space S] in
/-- **The attracting end.**  The iterates of a point under a translation along an axis tend, in
other coordinates, to the end of the axis. -/
theorem tendsto_zpow_smul_end {N g q : SL(2, ℝ)} {t : ℝ} (ht : 0 < t)
    (hN : ∀ w : ℍ, N • g • w = g • dil t • w) (h : (q⁻¹ * g) 1 0 ≠ 0) (z : ℍ) :
    Tendsto (fun n : ℕ => ((q⁻¹ • N ^ (n : ℤ) • z : ℍ) : ℂ)) atTop
      (𝓝 (((q⁻¹ * g) 0 0 / (q⁻¹ * g) 1 0 : ℝ) : ℂ)) := by
  set H := q⁻¹ * g
  set w := g⁻¹ • z
  have e : ∀ n : ℕ, q⁻¹ • N ^ (n : ℤ) • z = H • dil (n * t) • w := fun n => by
    rw [show z = g • w from (smul_inv_smul g z).symm, zpow_smul_of_smul hN, dil_zpow, smul_smul]
    push_cast
    simp [H]
  simp only [e]
  set ζ : ℕ → ℂ := fun n => ((dil (n * t) • w : ℍ) : ℂ)
  have hnorm : Tendsto (fun n => ‖ζ n‖) atTop atTop := by
    have hexp : Tendsto (fun n : ℕ => Real.exp (2 * (n * t))) atTop atTop :=
      Real.tendsto_exp_atTop.comp
        ((tendsto_natCast_atTop_atTop.atTop_mul_const ht).const_mul_atTop two_pos)
    refine (hexp.atTop_mul_const (norm_pos_iff.2 w.ne_zero)).congr fun n => ?_
    simp only [ζ, dil_smul_coe, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  have hinv : Tendsto (fun n => (ζ n)⁻¹) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2
      ((tendsto_inv_atTop_zero.comp hnorm).congr fun n => (norm_inv _).symm)
  have hlim := ((hinv.const_mul (H 0 1 : ℂ)).const_add (H 0 0 : ℂ)).div
    ((hinv.const_mul (H 1 1 : ℂ)).const_add (H 1 0 : ℂ)) (by simpa using h)
  simp only [mul_zero, add_zero] at hlim
  rw [Complex.ofReal_div]
  refine hlim.congr fun n => ?_
  have hζ : ζ n ≠ 0 := (dil (n * t) • w).ne_zero
  show _ = ((H • dil (n * t) • w : ℍ) : ℂ)
  rw [sl2_smul_coe]
  show _ / _ = (_ * ζ n + _) / (_ * ζ n + _)
  simp only [Pi.div_apply]
  rw [← mul_div_mul_right _ _ hζ]
  congr 1 <;> field_simp

omit [Finite κ] [T2Space S] in
/-- **The side of another lift.**  A lift that does not meet `l` lies on the side of its end. -/
theorem subset_left_iff {l : C(ℝ, ℍ)} {m : C(ℝ, ℍ)} {q g N : SL(2, ℝ)} {V W : Set ℍ}
    (hV : IsOpen V) (hW : IsOpen W) (hd : Disjoint V W) (hVW : V ∪ W = (range l)ᶜ)
    (hside : ∀ (u : ℕ → ℍ) (x : ℝ), Tendsto (fun n => ((q⁻¹ • u n : ℍ) : ℂ)) atTop (𝓝 (x : ℂ)) →
      (x < 0 → ∀ᶠ n in atTop, u n ∈ V) ∧ (0 < x → ∀ᶠ n in atTop, u n ∈ W))
    (hlm : Disjoint (range m) (range l)) {t : ℝ} (ht : 0 < t)
    (hN : ∀ w : ℍ, N • g • w = g • dil t • w) (hm : ∀ (n : ℤ) (s : ℝ), m (s + n) = N ^ n • m s)
    (h : (q⁻¹ * g) 0 0 * (q⁻¹ * g) 1 0 ≠ 0) :
    range m ⊆ V ↔ (q⁻¹ * g) 0 0 * (q⁻¹ * g) 1 0 < 0 := by
  have hsub := subset_or_subset_of_sides hV hW hd hVW (isPreconnected_range m.continuous) hlm
  have hmem : ∀ n : ℕ, N ^ (n : ℤ) • m 0 ∈ range m := fun n => ⟨0 + ((n : ℤ) : ℝ), hm n 0⟩
  obtain ⟨h00, h10⟩ := mul_ne_zero_iff.1 h
  obtain ⟨hneg, hpos⟩ := hside _ _ (tendsto_zpow_smul_end ht hN h10 (m 0))
  have hiff : (q⁻¹ * g) 0 0 / (q⁻¹ * g) 1 0 < 0 ↔ (q⁻¹ * g) 0 0 * (q⁻¹ * g) 1 0 < 0 := by
    rw [div_neg_iff, mul_neg_iff]
  rcases lt_or_gt_of_ne (div_ne_zero h00 h10) with hx | hx
  · obtain ⟨n, hn⟩ := (hneg hx).exists
    exact ⟨fun _ => hiff.1 hx, fun _ => hsub.resolve_right fun hWm =>
      disjoint_left.1 hd hn (hWm (hmem n))⟩
  · obtain ⟨n, hn⟩ := (hpos hx).exists
    exact ⟨fun hVm => absurd hn fun hn => disjoint_left.1 hd (hVm (hmem n)) hn,
      fun hlt => absurd (hiff.2 hlt) hx.not_gt⟩

end Teichmuller
