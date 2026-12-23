import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.HandleMove
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Bands

/-!
# Thinning the handles of a filling

In the charts about the handles a radial and vertical contraction towards the filled sutures keeps
the piece and moves the closed handles to where they meet the edge of the piece in narrow bands
about the sutures.

## Main definitions

* `Canon.Sutured.shrinkPoint`, `Canon.Sutured.shrinkBox`

## Main results

* `Canon.Sutured.IsHandleChart.exists_shrink`, `Canon.Sutured.IsFilling.exists_shrink`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- The point contracted by the factor `r` towards the unit circle in the middle level. -/
def shrinkPoint (r : ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (((1 + r * (‖p.1‖ - 1)) / ‖p.1‖) • p.1, r * p.2)

/-- The part of the box in which the contraction is exact. -/
def shrinkBox (T : ℝ) : Set (ℂ × ℝ) :=
  {p | ‖p.1‖ ∈ Icc (1 / 2) (3 / 2) ∧ p.2 ∈ Icc (-T) T}

theorem norm_shrinkPoint {T r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {p : ℂ × ℝ} (hp : p ∈ shrinkBox T) :
    ‖(shrinkPoint r p).1‖ = 1 + r * (‖p.1‖ - 1) := by
  have h0 : 0 < ‖p.1‖ := lt_of_lt_of_le (by norm_num) hp.1.1
  rw [shrinkPoint, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos h0, div_mul_cancel₀ _ h0.ne',
    abs_of_pos]
  nlinarith [hr.1, hr.2, mul_le_mul_of_nonneg_left hp.1.1 hr.1]

theorem shrinkPoint_mem {T r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {p : ℂ × ℝ} (hp : p ∈ shrinkBox T) :
    shrinkPoint r p ∈ shrinkBox T := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := id hp
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_shrinkPoint hr hp]
    constructor <;> nlinarith [hr.1, hr.2]
  · show -T ≤ r * p.2
    nlinarith [hr.1, hr.2]
  · show r * p.2 ≤ T
    nlinarith [hr.1, hr.2]

theorem shrinkBox_subset {T : ℝ} (hT : T < 2) : shrinkBox T ⊆ handleBox := fun _ hp =>
  ⟨mem_ball_zero_iff.2 (hp.1.2.trans_lt (by norm_num)),
    lt_of_lt_of_le (by linarith) hp.2.1, hp.2.2.trans_lt hT⟩

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ M] [T2Space M]
variable {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {x : N} {e : ℂ × ℝ → M} {τ : ℝ → ℝ}

/-- The contraction in the chart of one handle. -/
theorem IsHandleChart.exists_shrink (h : IsHandleChart ι γ P Q x e τ) (hQ : IsFilling ι γ P Q)
    {T : ℝ} (hT : T ∈ Ioo (1 : ℝ) 2) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ∃ D : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, (∀ p ∈ shrinkBox T, D (e p) = e (shrinkPoint r p)) ∧
      (∀ y ∉ e '' handleBox, D y = y) ∧ KeepsPiece ι P D.symm := by
  set X : ℂ × ℝ → ℂ × ℝ := fun p => (-((1 - 1 / ‖p.1‖) • p.1), -p.2)
  set O : Set (ℂ × ℝ) := handleBox ∩ {p | p.1 ≠ 0}
  have hO : IsOpen O := (isOpen_ball.prod isOpen_Ioo).inter
    (isOpen_ne_fun continuous_fst continuous_const)
  have hΩ : IsCompact (shrinkBox T) := by
    have : shrinkBox T = (closedBall (0 : ℂ) (3 / 2) \ ball 0 (1 / 2)) ×ˢ Icc (-T) T := by
      ext p
      simp [shrinkBox, mem_prod, and_comm]
    rw [this]
    exact ((isCompact_closedBall _ _).diff isOpen_ball).prod isCompact_Icc
  have hΩO : shrinkBox T ⊆ O := fun p hp =>
    ⟨shrinkBox_subset hT.2 hp, fun h0 => absurd hp.1.1 (by rw [h0, norm_zero]; norm_num)⟩
  obtain ⟨χ, hχ, hχ1, hχc, hχO⟩ := exists_contDiff_bump hΩ hO hΩO
  set V : ℂ × ℝ → ℂ × ℝ := fun p => χ p • X p
  have hVs : tsupport V ⊆ tsupport χ := tsupport_smul_subset_left χ X
  have hV : ContDiff ℝ ∞ V := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ O
    · exact hχ.contDiffAt.smul ((((contDiffAt_const.sub (contDiffAt_const.div
        (contDiffAt_fst.norm ℝ hp.2) (norm_ne_zero_iff.2 hp.2))).smul contDiffAt_fst).neg).prodMk
          contDiffAt_snd.neg)
    · exact (contDiffAt_const (c := (0 : ℂ × ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h' => hp (hχO (hVs h')))
  have hVc : HasCompactSupport V := hχc.of_isClosed_subset isClosed_closure hVs
  obtain ⟨g, hgc, hg0, hgadd, hgd, hgfix, hguniq⟩ := exists_fieldFlow hV hVc
  set S := -Real.log r
  have hS : 0 ≤ S := neg_nonneg.2 (Real.log_nonpos hr.1.le hr.2)
  have hsymm : ∀ p, (g S).symm p = g (-S) p := fun p => by
    conv_lhs => rw [← hg0 p, show (0 : ℝ) = S + -S by ring, hgadd]
    exact (g S).symm_apply_apply _
  -- both signs are kept
  have hkeep : ∀ s p, ((0 < (g s p).2 ↔ 0 < p.2) ∧ ((g s p).2 = 0 ↔ p.2 = 0)) ∧
      ((0 < ‖(g s p).1‖ ^ 2 - 1 ↔ 0 < ‖p.1‖ ^ 2 - 1) ∧
        (‖(g s p).1‖ ^ 2 - 1 = 0 ↔ ‖p.1‖ ^ 2 - 1 = 0)) := fun s p => by
    have hgp : Continuous fun u => g u p :=
      hgc.continuous.comp (continuous_id.prodMk continuous_const)
    set c : ℝ → ℝ := fun u => ‖(g u p).1‖
    have hc : Continuous c := hgp.fst.norm
    constructor
    · have := sign_eq_of_hasDerivAt_mul (u := fun u => (g u p).2)
        (a := fun u => -χ (g u p)) (hχ.continuous.comp hgp).neg
        (fun u => (hasFDerivAt_snd.comp_hasDerivAt u (hgd p u)).congr_deriv (by simp [V, X]))
        s
      simpa [hg0] using this
    · have := sign_eq_of_hasDerivAt_mul (u := fun u => ‖(g u p).1‖ ^ 2 - 1)
        (a := fun u => -(2 * χ (g u p) * c u / (c u + 1)))
        (((continuous_const.mul (hχ.continuous.comp hgp)).mul hc).div (hc.add continuous_const)
          fun u => (add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos).ne').neg
        (fun u => by
          have h1 : HasDerivAt (fun v => (g v p).1) (V (g u p)).1 u :=
            (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ)).comp_hasDerivAt u (hgd p u)
          refine (h1.norm_sq.sub_const 1).congr_deriv ?_
          have hc1 : c u + 1 ≠ 0 := (add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos).ne'
          simp only [V, X, Prod.smul_fst, smul_neg, inner_neg_right, inner_smul_right,
            real_inner_self_eq_norm_sq]
          rcases eq_or_ne (c u) 0 with h0 | h0
          · simp only [c] at h0
            simp [c, h0]
          · show 2 * -(χ (g u p) * ((1 - 1 / c u) * c u ^ 2)) =
              -(2 * χ (g u p) * c u / (c u + 1)) * (c u ^ 2 - 1)
            field_simp
            ring) s
      simpa [hg0] using this
  have hcyl : ∀ s p, (1 ≤ ‖(g s p).1‖ ↔ 1 ≤ ‖p.1‖) ∧ (‖(g s p).1‖ = 1 ↔ ‖p.1‖ = 1) :=
    fun s p => by
    obtain ⟨-, h1, h2⟩ := hkeep s p
    have e : ∀ z : ℂ, (0 < ‖z‖ ^ 2 - 1 ↔ 1 < ‖z‖) ∧ (‖z‖ ^ 2 - 1 = 0 ↔ ‖z‖ = 1) := fun z =>
      ⟨by rw [sub_pos, one_lt_pow_iff_of_nonneg (norm_nonneg _) two_ne_zero],
        by rw [sub_eq_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]⟩
    rw [(e _).1, (e _).1] at h1
    rw [(e _).2, (e _).2] at h2
    refine ⟨?_, h2⟩
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h1, @eq_comm _ (1 : ℝ), @eq_comm _ (1 : ℝ), h2]
  have hVb : tsupport V ⊆ handleBox := fun p hp => (hχO (hVs hp)).1
  obtain ⟨G, hGe, hGfix, hGk⟩ := h.exists_keepsPiece hQ (g S).symm hVc hVb
    (fun p hp => by rw [hsymm]; exact hgfix _ p hp)
    (fun p _ => by rw [hsymm]; exact hcyl _ p) (fun p _ => by rw [hsymm]; exact (hkeep _ p).1)
  refine ⟨G.symm, fun p hp => ?_, fun y hy => ?_, hGk⟩
  · have hp0 : 0 < ‖p.1‖ := lt_of_lt_of_le (by norm_num) hp.1.1
    set c : ℝ → ℂ × ℝ := fun s => shrinkPoint (Real.exp (-s)) p
    have hce : ∀ s ∈ Icc (0 : ℝ) S, Real.exp (-s) ∈ Icc (0 : ℝ) 1 := fun s hs =>
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith [hs.1])⟩
    have hd : ∀ s ∈ Icc (0 : ℝ) S, HasDerivAt c (V (c s)) s := fun s hs => by
      have he : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_neg s).exp
      have hm := shrinkPoint_mem (hce s hs) hp
      refine ((((((he.mul_const (‖p.1‖ - 1)).const_add 1).div_const ‖p.1‖).smul_const p.1)).prodMk
        (he.mul_const p.2)).congr_deriv ?_
      have hn := norm_shrinkPoint (hce s hs) hp
      have hne : 1 + Real.exp (-s) * (‖p.1‖ - 1) ≠ 0 := by
        rw [← hn]
        exact (lt_of_lt_of_le (by norm_num) hm.1.1).ne'
      have h1 : χ (c s) = 1 := (eventually_nhdsSet_iff_forall.1 hχ1 _ hm).self_of_nhds
      simp only [V, h1, one_smul, X, c, hn]
      refine Prod.ext ?_ ?_
      · simp only [shrinkPoint, smul_smul, ← neg_smul]
        congr 1
        field_simp
        ring
      · simp [shrinkPoint]
    have hgp := hguniq c S hS hd
    have hc0 : c 0 = p := by simp [c, shrinkPoint, hp0.ne']
    have hcS : c S = shrinkPoint r p := by simp [c, S, Real.exp_log hr.1]
    rw [hc0, hcS] at hgp
    have hm : shrinkPoint r p ∈ handleBox :=
      shrinkBox_subset hT.2 (shrinkPoint_mem ⟨hr.1.le, hr.2⟩ hp)
    rw [← hgp] at hm ⊢
    refine G.injective (?_ : G (G.symm (e p)) = G (e (g S p)))
    rw [G.apply_symm_apply, hGe _ hm, (g S).symm_apply_apply]
  · refine G.injective (?_ : G (G.symm y) = G y)
    rw [G.apply_symm_apply, hGfix y fun hy' => hy (image_mono hVb hy')]

/-- The handles of a filling are thinned: in the charts the contraction is exact, and back from it
the handles meet the piece in narrow bands. -/
theorem IsFilling.exists_shrink [T2Space N] (hQ : IsFilling ι γ P Q) {e : N → ℂ × ℝ → M}
    {τ : N → ℝ → ℝ}
    (hch : ∀ x ∈ P.filled, IsHandleChart ι γ P Q x (e x) (τ x))
    (hconst : ∀ x ∈ P.filled, ∀ y ∈ connectedComponentIn P.filled x, e y = e x ∧ τ y = τ x)
    (hdisj : ∀ x ∈ P.filled, ∀ y ∈ P.filled, y ∉ connectedComponentIn P.filled x →
      Disjoint (e x '' handleBox) (e y '' handleBox))
    (hcov : ∀ y ∈ Q.side \ ι '' P.side, ∃ x ∈ P.filled, y ∈ e x '' handleBox) :
    ∃ T₀ T : ℝ, 1 < T₀ ∧ T₀ < T ∧ T < 2 ∧
      (∀ x ∈ P.filled, ∀ t ∈ Ioo (-2 : ℝ) 2, T₀ ≤ |t| → τ x t = 0) ∧
      ∀ r ∈ Ioc (0 : ℝ) 1, ∃ D : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, KeepsPiece ι P D.symm ∧
        (∀ x ∈ P.filled, ∀ p ∈ shrinkBox T, D (e x p) = e x (shrinkPoint r p)) ∧
        (∀ y, (∀ x ∈ P.filled, y ∉ e x '' handleBox) → D y = y) ∧
        ∀ y ∈ ι '' P.side, D.symm y ∈ closure (Q.side \ ι '' P.side) →
          ∃ x ∈ P.filled, ∃ p : ℂ × ℝ, ‖p.1‖ = 1 ∧ |p.2| ≤ r * T₀ ∧ y = e x p := by
  classical
  let κ := connectedComponentIn P.filled '' P.filled
  choose f hf hfC using fun i : κ => i.2
  have : Finite κ := (Piece.finite_filledCircles (P := P)).to_subtype
  have : Fintype κ := Fintype.ofFinite κ
  choose a ha b hb hab using fun i : κ => (hch _ (hf i)).isHandleProfile.exists_ends
  obtain ⟨T₀, hT₀1, hT₀2, hT₀⟩ : ∃ T₀ : ℝ, 1 < T₀ ∧ T₀ < 2 ∧ ∀ i, b i ≤ T₀ ∧ -a i ≤ T₀ := by
    rcases isEmpty_or_nonempty κ with h | h
    · exact ⟨3 / 2, by norm_num, by norm_num, fun i => h.elim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => max (b i) (-a i)
      exact ⟨_, (hb i₀).1.trans_le (le_max_left _ _), max_lt (hb i₀).2 (by linarith [(ha i₀).1]),
        fun i => max_le_iff.1 (hi₀ i)⟩
  let j : ∀ x ∈ P.filled, κ := fun x hx => ⟨_, mem_image_of_mem _ hx⟩
  have hje : ∀ x (hx : x ∈ P.filled), e x = e (f (j x hx)) ∧ τ x = τ (f (j x hx)) :=
    fun x hx => hconst _ (hf _) x ((hfC (j x hx)).ge (mem_connectedComponentIn hx))
  have hflat : ∀ i, ∀ t ∈ Ioo (-2 : ℝ) 2, T₀ ≤ |t| → τ (f i) t = 0 := fun i t ht h' =>
    (hab i t ht).2 <| by
      rcases le_abs.1 h' with h'' | h''
      · exact .inr ((hT₀ i).1.trans h'')
      · exact .inl (by linarith [(hT₀ i).2])
  obtain ⟨T, hTT, hT2⟩ := exists_between hT₀2
  refine ⟨T₀, T, hT₀1, hTT, hT2, fun x hx t ht h' => (hje x hx).2 ▸ hflat _ t ht h', fun r hr => ?_⟩
  choose G hGe hGfix hGk using fun i : κ =>
    (hch _ (hf i)).exists_shrink hQ ⟨hT₀1.trans hTT, hT2⟩ hr
  have hWd : ∀ i l, i ≠ l → Disjoint (e (f i) '' handleBox) (e (f l) '' handleBox) :=
    fun i l hne => hdisj _ (hf i) _ (hf l) fun hm => hne (Subtype.ext (by
      rw [← hfC i, ← hfC l]; exact connectedComponentIn_eq hm))
  have hall : ∀ s : Finset κ, ∃ D : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, KeepsPiece ι P D.symm ∧
      (∀ i ∈ s, ∀ p ∈ shrinkBox T, D (e (f i) p) = e (f i) (shrinkPoint r p)) ∧
      ∀ y, (∀ i ∈ s, y ∉ e (f i) '' handleBox) → D y = y := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨Diffeomorph.refl _ _ _, keepsPiece_id, by simp, fun y _ => rfl⟩
    | @insert i s hi ih =>
      obtain ⟨D, hDk, hDe, hDfix⟩ := ih
      have hout : ∀ p ∈ handleBox, ∀ l ∈ s, e (f i) p ∉ e (f l) '' handleBox := fun p hp l hl =>
        disjoint_left.1 (hWd i l fun h => hi (h ▸ hl)) (mem_image_of_mem _ hp)
      refine ⟨D.trans (G i), hDk.comp (hGk i), fun l hl p hp => ?_, fun y hy => ?_⟩
      · have hpb := shrinkBox_subset hT2 hp
        show G i (D _) = _
        rcases Finset.mem_insert.1 hl with rfl | hl
        · rw [hDfix _ (hout p hpb), hGe l p hp]
        · rw [hDe l hl p hp, hGfix i]
          exact disjoint_left.1 (hWd l i fun h => hi (h ▸ hl)) (mem_image_of_mem _
            (shrinkBox_subset hT2 (shrinkPoint_mem ⟨hr.1.le, hr.2⟩ hp)))
      · show G i (D y) = y
        rw [hDfix y fun l hl => hy l (Finset.mem_insert_of_mem hl),
          hGfix i y (hy i (Finset.mem_insert_self i s))]
  obtain ⟨D, hDk, hDe, hDfix⟩ := hall Finset.univ
  refine ⟨D, hDk, fun x hx p hp => by rw [(hje x hx).1]; exact hDe _ (Finset.mem_univ _) p hp,
    fun y hy => hDfix y fun i _ => hy _ (hf i), fun y hyA hy => ?_⟩
  set Z : Set (ℂ × ℝ) := closedBall 0 1 ×ˢ Icc (-T₀) T₀
  have hZb : Z ⊆ handleBox := prod_mono (closedBall_subset_ball one_lt_two)
    (Icc_subset_Ioo (by linarith) hT₀2)
  have hcl : closure (Q.side \ ι '' P.side) ⊆ ⋃ i, e (f i) '' Z := by
    refine closure_minimal (fun z hz => ?_) (isClosed_iUnion_of_finite fun i =>
      (((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn
        ((hch _ (hf i)).continuousOn.mono hZb)).isClosed)
    obtain ⟨x, hx, hzx⟩ := hcov z hz
    rw [(hje x hx).1] at hzx
    obtain ⟨p, hp, rfl⟩ := hzx
    have h := hch _ (hf (j x hx))
    have h1 : ‖p.1‖ < 1 := not_le.1 fun h1 => hz.2 ((h.mem_side p hp).2 h1)
    refine mem_iUnion.2 ⟨j x hx, p, ⟨mem_closedBall_zero_iff.2 h1.le, abs_le.1 ?_⟩, rfl⟩
    by_contra! hlt
    have hK := (h.mem_filling p hp).1 hz.1
    rw [handleHeight, hflat _ p.2 hp.2 hlt.le] at hK
    nlinarith [norm_nonneg p.1]
  obtain ⟨i, p, hp, hpy⟩ := mem_iUnion.1 (hcl hy)
  have hpb := hZb hp
  have hA : e (f i) p ∈ ι '' P.side := hpy ▸ (hDk.1 y).2 hyA
  have h1 : ‖p.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hp.1)
    (((hch _ (hf i)).mem_side p hpb).1 hA)
  have hΩ : p ∈ shrinkBox T :=
    ⟨by rw [h1]; norm_num, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  refine ⟨f i, hf i, shrinkPoint r p, ?_, ?_, ?_⟩
  · rw [norm_shrinkPoint ⟨hr.1.le, hr.2⟩ hΩ, h1]; ring
  · show |r * p.2| ≤ _
    rw [abs_mul, abs_of_pos hr.1]
    exact mul_le_mul_of_nonneg_left (abs_le.2 hp.2) hr.1.le
  · rw [← hDe i (Finset.mem_univ _) p hΩ, hpy, D.apply_symm_apply]

end Canon.Sutured

end
