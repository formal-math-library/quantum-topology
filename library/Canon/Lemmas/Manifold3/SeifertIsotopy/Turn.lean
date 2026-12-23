/-
Turning a section once around an exceptional fibre, and symbols kept by a change of orientation.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.MatchedTubes
import Canon.Lemmas.Manifold3.SeifertIsotopy.SectionSymbol

/-!
# Turns of a section

A section is turned once along the fibres around an exceptional fibre and once back around a
nearby regular fibre: the index at the first point goes up by the multiplicity and the sum over the
regular points down by one. If all multiplicities are two, this turns the negative of a normalised
section into a normalised one, so a symbol kept by a change of orientation has `2 b = -r`.

## Main results

* `Manifold3.SeifertFibration.IsTubeChart.exists_turn`
* `Manifold3.SeifertFibration.HasInvariants.two_mul_b_eq_of_neg`
-/

open Set Filter Topology Metric
open Jordan (dir)
open scoped Manifold

namespace Manifold3

/-- The direction is the exponential of the argument. -/
theorem exp_arg_eq_dir {z : ℂ} (hz : z ≠ 0) : Circle.exp z.arg = dir z := by
  refine Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)) ?_)
  rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I, Jordan.norm_mul_dir hz]

/-- The direction of a quotient. -/
theorem dir_div_eq {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) : dir (z / w) = dir z * (dir w)⁻¹ := by
  have h : z / w = ((‖z‖ / ‖w‖ : ℝ) : ℂ) * ((dir z * (dir w)⁻¹ : Circle) : ℂ) := by
    rw [Circle.coe_mul, Circle.coe_inv, Jordan.coe_dir hz, Jordan.coe_dir hw]
    have h1 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    have h2 : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
    push_cast
    field_simp
  rw [h, Jordan.dir_ofReal_mul (div_pos (norm_pos_iff.2 hz) (norm_pos_iff.2 hw))]

/-- There is a circle valued map of the plane with punctures at `0` and at `R / 2` that winds once
positively around the first, once negatively around the second, and is trivial from radius `R`
on. -/
theorem exists_turnMap {R : ℝ} (hR : 0 < R) :
    ∃ θ : ℂ → Circle, ContinuousOn θ {0, ((R / 2 : ℝ) : ℂ)}ᶜ ∧ (∀ v, R ≤ ‖v‖ → θ v = 1) ∧
      (∀ r, 0 < r → r ≤ R / 4 → Circle.winding θ 0 r = 1) ∧
      ∀ r, 0 < r → r ≤ R / 8 → Circle.winding θ ((R / 2 : ℝ) : ℂ) r = -1 := by
  set x₀ : ℂ := ((R / 2 : ℝ) : ℂ) with hx₀
  let lam : ℂ → ℝ := fun v => max 0 (min 1 ((R - ‖v‖) / (R / 4)))
  let θ : ℂ → Circle := fun v => Circle.exp (lam v * (v / (v - x₀)).arg)
  have hnorm : ‖x₀‖ = R / 2 := by rw [hx₀, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hone : ∀ v : ℂ, ‖v‖ ≤ 3 * R / 4 → v ≠ 0 → v ≠ x₀ → θ v = dir v * (dir (v - x₀))⁻¹ := by
    intro v hv h0 h1
    have hl : lam v = 1 := by
      show max 0 (min 1 ((R - ‖v‖) / (R / 4))) = 1
      have : 1 ≤ (R - ‖v‖) / (R / 4) := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      rw [min_eq_left this, max_eq_right zero_le_one]
    simp only [θ, hl, one_mul, exp_arg_eq_dir (div_ne_zero h0 (sub_ne_zero.2 h1)),
      dir_div_eq h0 (sub_ne_zero.2 h1)]
  have hquot : ContinuousOn (fun v => dir v * (dir (v - x₀))⁻¹) {0, x₀}ᶜ := by
    have h1 : ContinuousOn (fun v => dir v) {0, x₀}ᶜ :=
      Jordan.continuousOn_dir.mono fun v hv h => hv (Or.inl h)
    have h2 : ContinuousOn (fun v => dir (v - x₀)) {0, x₀}ᶜ :=
      (Circle.continuousOn_dir_sub x₀).mono fun v hv h => hv (Or.inr h)
    exact h1.mul h2.inv
  refine ⟨θ, fun v hv => ?_, fun v hv => ?_, fun r hr hr' => ?_, fun r hr hr' => ?_⟩
  · rcases lt_or_ge ‖v‖ (3 * R / 4) with hlt | hge
    · refine (((hquot.continuousAt ((Set.toFinite _).isClosed.isOpen_compl.mem_nhds hv))).congr
        ?_).continuousWithinAt
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt,
        (Set.toFinite {0, x₀}).isClosed.isOpen_compl.mem_nhds hv] with w hw hw'
      exact (hone w (le_of_lt hw) (fun h => hw' (Or.inl h)) fun h => hw' (Or.inr h)).symm
    · have hd : v - x₀ ≠ 0 := sub_ne_zero.2 fun h => hv (Or.inr h)
      have hre : 0 < (v / (v - x₀)).re := by
        rw [Complex.div_re, ← add_div, div_pos_iff]
        refine Or.inl ⟨?_, Complex.normSq_pos.2 hd⟩
        have hsq : R / 2 * ‖v‖ < ‖v‖ * ‖v‖ := by nlinarith
        have hle : R / 2 * v.re ≤ R / 2 * ‖v‖ :=
          mul_le_mul_of_nonneg_left (Complex.re_le_norm v) (by linarith)
        have hn : ‖v‖ * ‖v‖ = v.re * v.re + v.im * v.im := by
          rw [Complex.norm_mul_self_eq_normSq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, hx₀, Complex.ofReal_re, Complex.ofReal_im,
          sub_zero]
        nlinarith
      have hcont : ContinuousAt (fun w : ℂ => (w / (w - x₀)).arg) v :=
        (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl hre))).comp
          (f := fun w : ℂ => w / (w - x₀))
          (continuousAt_id.div (continuousAt_id.sub continuousAt_const) hd)
      have hlc : Continuous lam := by
        show Continuous fun v : ℂ => max 0 (min 1 ((R - ‖v‖) / (R / 4)))
        fun_prop
      exact (Circle.exp.continuous.continuousAt.comp
        (hlc.continuousAt.mul hcont)).continuousWithinAt
  · have hl : lam v = 0 := by
      show max 0 (min 1 ((R - ‖v‖) / (R / 4))) = 0
      exact max_eq_left ((min_le_right _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
    simp [θ, hl]
  · have hs : ∀ v ∈ sphere (0 : ℂ) r, v ≠ 0 ∧ v ≠ x₀ ∧ ‖v‖ ≤ 3 * R / 4 := fun v hv => by
      rw [mem_sphere_zero_iff_norm] at hv
      refine ⟨fun h => by rw [h, norm_zero] at hv; linarith, fun h => ?_, by linarith⟩
      rw [h, hnorm] at hv
      linarith
    rw [Circle.winding_congr hr.le (g' := fun v => dir (v - 0) * dir (v - x₀) ^ (-1 : ℤ))
      fun v hv => by
        simp only [hone v (hs v hv).2.2 (hs v hv).1 (hs v hv).2.1, sub_zero, zpow_neg_one],
      Circle.winding_mul_zpow hr.le ((Circle.continuousOn_dir_sub 0).mono fun v hv => (hs v hv).1)
        ((Circle.continuousOn_dir_sub x₀).mono fun v hv => (hs v hv).2.1),
      Circle.winding_dir_sub_of_mem_ball (mem_ball_self hr), Circle.winding_dir_sub_of_notMem hr.le]
    · norm_num
    · rw [mem_closedBall_zero_iff, hnorm]
      linarith
  · have hs : ∀ v ∈ sphere x₀ r, v ≠ 0 ∧ v ≠ x₀ ∧ ‖v‖ ≤ 3 * R / 4 := fun v hv => by
      rw [mem_sphere_iff_norm] at hv
      refine ⟨fun h => ?_, fun h => ?_, ?_⟩
      · rw [h, zero_sub, norm_neg, hnorm] at hv
        linarith
      · rw [h, sub_self, norm_zero] at hv
        linarith
      · linarith [norm_le_norm_add_norm_sub' v x₀]
    rw [Circle.winding_congr hr.le (g' := fun v => dir (v - 0) * dir (v - x₀) ^ (-1 : ℤ))
      fun v hv => by
        simp only [hone v (hs v hv).2.2 (hs v hv).1 (hs v hv).2.1, sub_zero, zpow_neg_one],
      Circle.winding_mul_zpow hr.le ((Circle.continuousOn_dir_sub 0).mono fun v hv => (hs v hv).1)
        ((Circle.continuousOn_dir_sub x₀).mono fun v hv => (hs v hv).2.1),
      Circle.winding_dir_sub_of_mem_ball (mem_ball_self hr), Circle.winding_dir_sub_of_notMem hr.le]
    · norm_num
    · rw [mem_closedBall, dist_eq_norm, zero_sub, norm_neg, hnorm]
      linarith

namespace SeifertFibration

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}
  {F : Set (Quotient S.fibres)} {s : Quotient S.fibres → M}

/-- **A turn around an exceptional fibre.** -/
theorem IsTubeChart.exists_turn [T2Space M] {p : ℤ} {q : ℕ} {φ : ℂ × Circle → M}
    {j : ℂ → Quotient S.fibres} (h : S.IsTubeChart p q φ j) (hpos : IsPositiveAt o φ (0, 1))
    (hexc : j 0 ∉ S.regularPart) (hs : S.IsSectionOn univ F s) {d : ℤ}
    (hd : S.HasIndex o s (j 0) d) :
    ∃ F' s', S.IsSectionOn univ F' s' ∧ S.HasIndex o s' (j 0) (d + q) ∧
      (∀ b ∉ S.regularPart, b ≠ j 0 → S.sectionIndex o s' b = S.sectionIndex o s b) ∧
      ∑ᶠ b ∈ S.regularPart, S.sectionIndex o s' b =
        (∑ᶠ b ∈ S.regularPart, S.sectionIndex o s b) - 1 := by
  classical
  have := S.t2Space_fibreSpace
  have hj := h.isOpenEmbedding
  obtain ⟨c, hc, hcs⟩ := h.exists_lift hs
  have hfin : ((j ⁻¹' F) \ {0}).Finite := (hs.finite.preimage hj.injective.injOn).sdiff
  obtain ⟨R, hR, hRF⟩ := nhds_basis_closedBall.mem_iff.1
    (hfin.isClosed.isOpen_compl.mem_nhds fun h0 => h0.2 rfl)
  have hmem : ∀ v ∈ closedBall (0 : ℂ) R, v ≠ 0 → v ∈ j ⁻¹' (univ \ F) := fun v hv h0 =>
    ⟨trivial, fun hF => hRF hv ⟨hF, h0⟩⟩
  obtain ⟨θ, hθc, hθ1, hθ0, hθx⟩ := exists_turnMap hR
  set x₀ : ℂ := ((R / 2 : ℝ) : ℂ) with hx₀
  have hnorm : ‖x₀‖ = R / 2 := by rw [hx₀, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hx0 : x₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hnorm]; linarith)
  let e := hj.toOpenPartialHomeomorph j
  have he : ∀ v, e.symm (j v) = v := fun v => hj.toOpenPartialHomeomorph_left_inv
  set D := j '' closedBall 0 R with hDdef
  have hD : IsClosed D := ((isCompact_closedBall _ _).image hj.continuous).isClosed
  let c' : ℂ → ℂ × Circle := fun v => tubeAct p q (θ v) (c v)
  let s' : Quotient S.fibres → M := fun b => if b ∈ D then φ (c' (e.symm b)) else s b
  set F' := F ∪ {j 0, j x₀} with hF'def
  have hin : ∀ v, j v ∉ F' → s' (j v) = φ (c' v) := fun v hv => by
    by_cases hvD : j v ∈ D
    · exact (if_pos hvD).trans (by rw [he])
    · refine (if_neg hvD).trans ?_
      have hv' : R ≤ ‖v‖ := by
        by_contra hlt
        exact hvD (mem_image_of_mem j (mem_closedBall_zero_iff.2 (not_le.1 hlt).le))
      rw [← (hcs v ⟨trivial, fun hF => hv (Or.inl hF)⟩).2]
      simp [c', hθ1 v hv', tubeAct_one]
  have hne : ∀ v, j v ∉ F' → v ∈ ({0, x₀}ᶜ : Set ℂ) := fun v hv h0 => hv (Or.inr (by
    rcases h0 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl))
  have hc'c : ContinuousOn c' (j ⁻¹' (univ \ F) ∩ {0, x₀}ᶜ) :=
    continuous_tubeAct.comp_continuousOn
      ((hθc.mono inter_subset_right).prodMk (hc.mono inter_subset_left))
  have hclosed : IsClosed F' := (hs.finite.union (Set.toFinite _)).isClosed
  have hs' : S.IsSectionOn univ F' s' := by
    refine ⟨hs.finite.union (Set.toFinite _), fun b hb => ?_, fun b hb => ?_⟩
    · by_cases hbj : b ∈ range j
      · obtain ⟨v, rfl⟩ := hbj
        refine ContinuousAt.continuousWithinAt ?_
        rw [← hj.continuousAt_iff]
        have hW : IsOpen (j ⁻¹' F'ᶜ) := hclosed.isOpen_compl.preimage hj.continuous
        have hWsub : j ⁻¹' F'ᶜ ⊆ j ⁻¹' (univ \ F) ∩ {0, x₀}ᶜ := fun w hw =>
          ⟨⟨trivial, fun hF => hw (Or.inl hF)⟩, hne w hw⟩
        exact ((h.isTube.isOpenEmbedding.continuous.comp_continuousOn
          (hc'c.mono hWsub)).continuousAt (hW.mem_nhds hb.2)).congr
            (eventually_of_mem (hW.mem_nhds hb.2) fun w hw => (hin w hw).symm)
      · have hbD : b ∉ D := fun hb' => hbj (image_subset_range _ _ hb')
        refine ((hs.continuousOn b ⟨trivial, fun hF => hb.2 (Or.inl hF)⟩).mono fun x hx =>
          ⟨trivial, fun hF => hx.2 (Or.inl hF)⟩).congr_of_eventuallyEq ?_ (if_neg hbD)
        exact eventually_of_mem (mem_nhdsWithin_of_mem_nhds (hD.isOpen_compl.mem_nhds hbD))
          fun x hx => if_neg hx
    · by_cases hbD : b ∈ D
      · obtain ⟨v, -, rfl⟩ := hbD
        rw [hin v hb.2, ← h.fibreMk_eq, tubeProj_tubeAct,
          (hcs v ⟨trivial, fun hF => hb.2 (Or.inl hF)⟩).1]
      · rw [show s' b = s b from if_neg hbD]
        exact hs.fibreMk_eq b ⟨trivial, fun hF => hb.2 (Or.inl hF)⟩
  have hoff : ∀ v ∈ closedBall (0 : ℂ) R, v ≠ 0 → v ≠ x₀ → j v ∉ F' := by
    rintro v hv h0 h1 (hF | hF | hF)
    · exact hRF hv ⟨hF, h0⟩
    · exact h0 (hj.injective hF)
    · exact h1 (hj.injective hF)
  -- the new index at the centre
  have h0' : S.HasIndex o s' (j 0) (d + q) := by
    have hr : 0 < R / 4 := by linarith
    have hball : ∀ v ∈ closedBall (0 : ℂ) (R / 4) \ {0}, v ∈ closedBall (0 : ℂ) R ∧ v ≠ x₀ :=
      fun v hv => by
        have := mem_closedBall_zero_iff.1 hv.1
        refine ⟨mem_closedBall_zero_iff.2 (by linarith), fun h => ?_⟩
        rw [h, hnorm] at this
        linarith
    have hsub : closedBall (0 : ℂ) (R / 4) \ {0} ⊆ j ⁻¹' (univ \ F) ∩ {0, x₀}ᶜ := fun v hv =>
      ⟨hmem v (hball v hv).1 hv.2, fun h => h.elim hv.2 (hball v hv).2⟩
    have hsub' : sphere (0 : ℂ) (R / 4) ⊆ closedBall 0 (R / 4) \ {0} := fun v hv =>
      ⟨sphere_subset_closedBall hv, ne_of_mem_sphere hv hr.ne'⟩
    have hd₀ : Circle.winding (fun v => (c v).2) 0 (R / 4) = d :=
      HasIndex.unique ⟨p, q, φ, j, R / 4, c, h, hpos, rfl, hr,
        hc.mono (hsub.trans inter_subset_left), fun v hv => hcs v (hsub hv).1, rfl⟩ hd
    refine ⟨p, q, φ, j, R / 4, c', h, hpos, rfl, hr, hc'c.mono hsub, fun v hv => ⟨?_, ?_⟩, ?_⟩
    · exact (tubeProj_tubeAct _ _).trans (hcs v (hsub hv).1).1
    · exact (hin v (hoff v (hball v hv).1 hv.2 (hball v hv).2)).symm
    · have hθs : ContinuousOn θ (sphere 0 (R / 4)) :=
        hθc.mono fun v hv => (hsub (hsub' hv)).2
      have hcs' : ContinuousOn (fun v => (c v).2) (sphere 0 (R / 4)) :=
        (hc.mono (hsub.trans inter_subset_left)).snd.mono hsub'
      rw [Circle.winding_congr hr.le (g' := fun v => (c v).2 * θ v ^ (q : ℤ)) fun v _ => by
        simp [c', tubeAct, mul_comm], Circle.winding_mul_zpow hr.le hcs' hθs, hd₀,
        hθ0 _ hr le_rfl, mul_one]
  -- the new index at the nearby regular point
  have hxball : x₀ ∈ closedBall (0 : ℂ) R := mem_closedBall_zero_iff.2 (by rw [hnorm]; linarith)
  have hxF : j x₀ ∉ F := fun hF => hRF hxball ⟨hF, hx0⟩
  have hcx := hcs x₀ (hmem x₀ hxball hx0)
  have ha₀ : (c x₀).1 ≠ 0 := fst_ne_zero_of_tubeProj_eq h.isTube.ne_zero hcx.1 hx0
  have hxreg : j x₀ ∈ S.regularPart := by
    rw [← hcx.1, h.fibreMk_eq]
    exact h.isTube.mem_regularPart_of_ne_zero ha₀
  have hx' : S.HasIndex o s' (j x₀) (-1) := by
    obtain ⟨ρ, hρ, hT, hT', hPc, hPi, hPo⟩ := h.isTube.exists_offCore hpos ha₀
    set a₀ := c x₀
    set φ₁ : ℂ × Circle → M := fun b => φ (tubeAct p q b.2 (discMap a₀.1 ρ b.1, a₀.2))
    set P : ℂ → ℂ := fun v => tubeProj p q (discMap a₀.1 ρ v, a₀.2)
    have hP0 : P 0 = x₀ := by
      show tubeProj p q (discMap a₀.1 ρ 0, a₀.2) = x₀
      rw [discMap_zero, Prod.mk.eta]
      exact hcx.1
    have hover : ∀ b, j (P b.1) = S.fibreMk (φ₁ b) := fun b => by
      rw [← h.fibreMk_eq, tubeProj_tubeAct]
    have hj₁ : IsOpenEmbedding (j ∘ P) := by
      obtain ⟨k, hk, hkφ, -⟩ := hT.exists_chart
      have hkj : k = j ∘ P := funext fun v => by
        have := hkφ (v, 1)
        rw [show tubeProj 0 1 ((v, 1) : ℂ × Circle) = v by simp [tubeProj]] at this
        rw [this, Function.comp_apply, hover (v, 1)]
      exact hkj ▸ hk
    have h₁ : S.IsTubeChart 0 1 φ₁ (j ∘ P) :=
      ⟨hT, hj₁, fun b => by simpa [tubeProj] using hover b⟩
    obtain ⟨g, hg, hgs⟩ := h₁.exists_lift hs
    obtain ⟨ε, hε, hεW⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem
      ((hj.continuous.comp hPc).continuousAt.preimage_mem_nhds (x := 0)
        (hs.finite.isClosed.isOpen_compl.mem_nhds (show j (P 0) ∈ Fᶜ by rw [hP0]; exact hxF)))
      (hPc.continuousAt.preimage_mem_nhds (x := 0)
        (closedBall_mem_nhds (P 0) (show (0 : ℝ) < R / 8 by linarith))))
    have hwx : ContinuousOn θ (closedBall (P 0) (R / 8) \ {P 0}) := hθc.mono fun v hv h0 => by
      rcases h0 with rfl | h0
      · have := mem_closedBall'.1 hv.1
        rw [hP0, dist_zero_right, hnorm] at this
        linarith
      · exact hv.2 (by rw [hP0]; exact h0)
    obtain ⟨ρ', hρ', hρw⟩ := Circle.exists_winding_comp_eq (g := θ) (G := P) (x := 0) (d := 1)
      (by linarith : (0 : ℝ) < R / 8) hwx (Eventually.of_forall fun v => hPc.continuousAt)
      (Or.inl ⟨rfl, hPo⟩)
    obtain ⟨δ, hδ, hδε, hδρ⟩ : ∃ δ, 0 < δ ∧ δ ≤ ε ∧ δ ≤ ρ' :=
      ⟨min ε ρ', lt_min hε hρ', min_le_left _ _, min_le_right _ _⟩
    have hsub : closedBall (0 : ℂ) δ ⊆ (j ∘ P) ⁻¹' (univ \ F) := fun v hv =>
      ⟨trivial, (hεW (closedBall_subset_closedBall hδε hv)).1⟩
    have hP : ∀ v ∈ closedBall (0 : ℂ) δ \ {0}, P v ∈ closedBall (0 : ℂ) R ∧ P v ≠ 0 ∧ P v ≠ x₀ :=
      fun v hv => by
        have h1 : ‖P v - x₀‖ ≤ R / 8 := by
          rw [← dist_eq_norm, ← hP0]
          exact mem_closedBall.1 (hεW (closedBall_subset_closedBall hδε hv.1)).2
        refine ⟨mem_closedBall_zero_iff.2 ?_, fun h0 => ?_,
          fun h0 => hv.2 (hPi (h0.trans hP0.symm))⟩
        · linarith [norm_le_norm_add_norm_sub' (P v) x₀]
        · rw [h0, zero_sub, norm_neg, hnorm] at h1
          linarith
    have hθP : ContinuousOn (fun v => θ (P v)) (closedBall 0 δ \ {0}) :=
      hθc.comp hPc.continuousOn fun v hv h0 => h0.elim (hP v hv).2.1 (hP v hv).2.2
    refine ⟨0, 1, φ₁, j ∘ P, δ, fun v => (v, θ (P v) * (g v).2), h₁, hT', by simp [hP0], hδ,
      continuousOn_id.prodMk (hθP.mul ((hg.mono hsub).snd.mono sdiff_subset)),
      fun v hv => ⟨by simp [tubeProj], ?_⟩, ?_⟩
    · obtain ⟨hv1, hv2⟩ := hgs v (hsub hv.1)
      have hv1' : (g v).1 = v := by simpa [tubeProj] using hv1
      have hPv := hP v hv
      have hcv : c (P v) = tubeAct p q (g v).2 (discMap a₀.1 ρ (g v).1, a₀.2) :=
        h.isTube.isOpenEmbedding.injective ((hcs _ (hmem _ hPv.1 hPv.2.1)).2.trans hv2.symm)
      show φ₁ (v, θ (P v) * (g v).2) = s' (j (P v))
      rw [hin _ (hoff _ hPv.1 hPv.2.1 hPv.2.2)]
      simp only [φ₁, c', hcv, hv1', ← tubeAct_mul]
    · have hsph : sphere (0 : ℂ) δ ⊆ closedBall 0 δ \ {0} := fun v hv =>
        ⟨sphere_subset_closedBall hv, ne_of_mem_sphere hv hδ.ne'⟩
      rw [Circle.winding_congr hδ.le (g' := fun v => θ (P v) * (g v).2 ^ (1 : ℤ))
          fun v _ => by simp,
        Circle.winding_mul_zpow hδ.le (hθP.mono hsph)
          ((hg.mono hsub).snd.mono sphere_subset_closedBall),
        (hρw δ ⟨hδ, hδρ⟩).2, hP0, hθx _ (by linarith) le_rfl,
        Circle.winding_eq_zero hδ.le (hg.mono hsub).snd]
      norm_num
  have hsame : ∀ b, b ≠ j 0 → b ≠ j x₀ → S.sectionIndex o s' b = S.sectionIndex o s b := by
    intro b h0 h1
    by_cases hbD : b ∈ D
    · obtain ⟨v, hv, rfl⟩ := hbD
      have hv0 : v ≠ 0 := fun h => h0 (h ▸ rfl)
      rw [sectionIndex_eq_zero hs (hmem v hv hv0).2, sectionIndex_eq_zero hs'
        (hoff v hv hv0 fun h => h1 (h ▸ rfl))]
    · exact sectionIndex_congr hs (eventually_of_mem (mem_nhdsWithin_of_mem_nhds
        (hD.isOpen_compl.mem_nhds hbD)) fun x hx => if_neg hx)
  refine ⟨F', s', hs', h0', fun b hb h0 => hsame b h0 fun h => hb (h ▸ hxreg), ?_⟩
  have hkey : ∀ b ∈ S.regularPart, S.sectionIndex o s' b =
      S.sectionIndex o s b + if b = j x₀ then -1 else 0 := fun b hb => by
    split_ifs with h1
    · rw [h1, hx'.sectionIndex_eq, sectionIndex_eq_zero hs hxF, zero_add]
    · rw [hsame b (fun h => hexc (h ▸ hb)) h1, add_zero]
  rw [finsum_mem_congr rfl hkey, finsum_mem_add_distrib'
    (hs.finite.subset (inter_subset_right.trans (support_sectionIndex_subset hs)))
    ((Set.finite_singleton (j x₀)).subset fun b hb => by
      by_contra hne'
      exact hb.2 (if_neg hne'))]
  rw [sub_eq_add_neg]
  congr 1
  rw [finsum_mem_eq_sum_of_subset (t := {j x₀}) _ ?_ (by simpa using hxreg)]
  · simp
  · intro b hb
    simp only [Finset.coe_singleton, mem_singleton_iff]
    by_contra hne'
    exact hb.2 (if_neg hne')

/-- **A symbol kept by a change of orientation.** If all multiplicities are two, twice `b` is
minus the number of pairs. -/
theorem HasInvariants.two_mul_b_eq_of_neg [T2Space M] [CompactSpace M] {I : SeifertSymbol}
    (h : S.HasInvariants o I) (h' : S.HasInvariants (-o) I) (hI : I.IsNormalised)
    (h2 : ∀ x ∈ I.pairs, x.1 = 2) : 2 * I.b = -(Multiset.card I.pairs : ℤ) := by
  classical
  obtain ⟨-, r, V, σ, β, hV, hpos, hσ, hβ, hb, hpairs⟩ := h'
  obtain ⟨s, hs, hidx⟩ := exists_isSectionOn_of_isSectionOff hV.1 hpos hσ hβ
  have hpair : ∀ i : Fin r, (V i.succ).α = 2 ∧ β i.succ = 1 := fun i => by
    have hm : ((V i.succ).α, β i.succ) ∈ I.pairs :=
      hpairs ▸ Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩
    obtain ⟨h1, h3, -⟩ := hI _ hm
    have hα : (V i.succ).α = 2 := h2 _ hm
    simp only [hα, Nat.cast_ofNat] at h1 h3
    exact ⟨hα, by omega⟩
  let a : Fin r → Quotient S.fibres := fun i => S.fibreMk (V i.succ).centre
  have ha : Function.Injective a := hV.injective_centre.comp (Fin.succ_injective r)
  have haexc : ∀ i, a i ∉ S.regularPart := fun i hi => hV.mem_regularPart_iff.1 hi i rfl
  have hmem : ∀ b ∉ S.regularPart, ∃ i, a i = b := fun b hb => by
    simpa [a, hV.mem_regularPart_iff, eq_comm] using hb
  have hstep : ∀ T : Finset (Fin r), ∃ F s', S.IsSectionOn univ F s' ∧
      (∀ i, S.sectionIndex (-o) s' (a i) = if i ∈ T then 1 else -1) ∧
      ∑ᶠ b ∈ S.regularPart, S.sectionIndex (-o) s' b = -I.b - T.card := by
    intro T
    induction T using Finset.induction with
    | empty =>
      refine ⟨_, s, hs, fun i => ?_, ?_⟩
      · rw [(hidx i.succ).sectionIndex_eq, (hpair i).2, if_neg (Finset.notMem_empty i)]
      · rw [Finset.card_empty, Nat.cast_zero, sub_zero, hb, hV.finsum_sectionIndex hs (hidx 0)]
    | @insert i T hiT ih =>
      obtain ⟨F, s₁, hs₁, hs₁a, hs₁b⟩ := ih
      obtain ⟨p, q, φ, j, hφ, hφpos, hj0⟩ := S.exists_positive_chart (-o) (a i)
      obtain ⟨k, hk, hk0⟩ := (V i.succ).exists_isTubeChart
      have hq : q = 2 := (hφ.multiplicity_eq hk (hj0.trans hk0.symm)).trans (hpair i).1
      obtain ⟨d, hd⟩ := exists_hasIndex (-o) hs₁ (j 0)
      have hd1 : d = -1 := by rw [← hd.sectionIndex_eq, hj0, hs₁a, if_neg hiT]
      obtain ⟨F', s₂, hs₂, hs₂0, hs₂a, hs₂b⟩ :=
        hφ.exists_turn hφpos (hj0.symm ▸ haexc i) hs₁ hd
      refine ⟨F', s₂, hs₂, fun k' => ?_, ?_⟩
      · by_cases hki : k' = i
        · subst hki
          rw [← hj0, hs₂0.sectionIndex_eq, hd1, hq, if_pos (Finset.mem_insert_self _ _)]
          norm_num
        · rw [hs₂a _ (haexc k') (hj0.symm ▸ fun h => hki (ha h)), hs₁a]
          simp [hki]
      · rw [hs₂b, hs₁b, Finset.card_insert_of_notMem hiT]
        push_cast
        ring
  obtain ⟨F, s', hs', hs'a, hs'b⟩ := hstep Finset.univ
  obtain ⟨hb', hpairs'⟩ := h.eq_of_section hI hs' fun b hb' => by
    obtain ⟨i, rfl⟩ := hmem b hb'
    obtain ⟨d, hd⟩ := exists_hasIndex (-o) hs' (a i)
    obtain ⟨k, hk, hk0⟩ := (V i.succ).exists_isTubeChart
    rw [(hpair i).1] at hk
    refine ⟨?_, _, _, k, hk, hk0⟩
    have hd1 : d = 1 := by rw [← hd.sectionIndex_eq, hs'a, if_pos (Finset.mem_univ i)]
    exact hd1 ▸ hd
  rw [hs'b, Finset.card_univ, Fintype.card_fin] at hb'
  rw [hpairs]
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  linarith

end SeifertFibration

end Manifold3
