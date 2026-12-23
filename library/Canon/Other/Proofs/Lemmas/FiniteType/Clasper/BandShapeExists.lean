import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.BandShape
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.RouteArcs

/-!
# A band exists for every route

The dip cuts each crossing down to a steep profile with a flat enough bottom below the tree, where
this profile is lower than the natural height.

## Main results

* `Canon.Clasper.BandShape.nonempty`
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.Clasper

open RouteData (leafPoint leafPoint_im_mem)
open Real (smoothTransition)
open ClaspModel (clamp clamp_props)

/-- A smooth function that is `|x - 9/20| - 3/4` off the middle: negative between `-3/10` and
`6/5`, with straight sides. -/
private def vee (x : ℝ) : ℝ :=
  (x - 9 / 20) * (2 * smoothTransition (x - 9 / 20 + 1 / 2) - 1) - 3 / 4

private theorem contDiff_vee : ContDiff ℝ ∞ vee :=
  ((contDiff_id.sub contDiff_const).mul ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).add contDiff_const))).sub contDiff_const)).sub contDiff_const

private theorem vee_cases (x : ℝ) :
    (x ≤ -1 / 20 ∧ vee x = -(x + 3 / 10)) ∨
      (19 / 20 ≤ x ∧ vee x = x - 6 / 5) ∨ vee x < -1 / 5 := by
  rcases le_or_gt x (-1 / 20) with h | h
  · refine .inl ⟨h, ?_⟩
    rw [vee, Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  rcases le_or_gt (19 / 20) x with h' | h'
  · refine .inr (.inl ⟨h', ?_⟩)
    rw [vee, Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  · refine .inr (.inr ?_)
    have := Real.smoothTransition.le_one (x - 9 / 20 + 1 / 2)
    have := Real.smoothTransition.nonneg (x - 9 / 20 + 1 / 2)
    rw [vee]
    rcases le_total 0 (x - 9 / 20) with hs | hs <;> nlinarith

namespace RouteData

variable {M : LeafModel} (D : RouteData M)

/-- The levels lie just above the box of the leaf. -/
lemma level_mem {a : ℝ} (ha : a ∈ D.route.I) : D.route.level a ∈ Ioo (2 : ℝ) (2 + M.δ) := by
  have hb : (0 : ℝ) ≤ 2 := by norm_num
  have hB : (2 : ℝ) < 2 + M.δ := by linarith [M.delta_mem.1]
  have hm : StrictMono (clamp 2 (2 + M.δ)) := strictMono_of_deriv_pos fun t => by
    obtain ⟨d, hd, h⟩ := ClaspModel.exists_hasDerivAt_clamp hb hB t
    rwa [h.deriv]
  rw [D.level_eq a ha]
  refine ⟨?_, (abs_lt.1 (clamp_props hb hB _).2).2⟩
  have := hm (show (2 : ℝ) < D.dist a by linarith [(D.dist_mem a ha).1])
  rwa [(clamp_props hb hB 2).1 (by norm_num)] at this

/-- Over the column a crossing runs, undone, above the foot of the route. -/
lemma zt_lt_level_add_psi {a : ℝ} (ha : a ∈ D.route.I) {x : ℝ} (hx : x ∈ Icc (-2 : ℝ) 2) :
    D.route.zt < D.route.level a + D.route.psi x := by
  obtain ⟨h1, h2⟩ := D.route.covers a ha
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc D.Za_le_Zb
    ((continuous_const (y := a)).add D.route.contDiff_phi.continuous).continuousOn
    (show x ∈ Icc (a + D.route.phi D.route.Za) (a + D.route.phi D.route.Zb) from
      ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hl := D.route.level_eq a ha u hu
  simp only [Pi.add_apply] at e
  rw [e] at hl
  linarith [(D.route.window_subset hu).1]

end RouteData

namespace BandShape

variable {M : LeafModel} {D : RouteData M}

/-- The plan of the line beside the arm: it steps aside between given heights below the tree and
below the way back. -/
private theorem exists_plan {b : ℝ} (hb : b ∈ Ioo D.Lo M.lo) :
    ∃ y : ℝ → ℝ, ContDiff ℝ ∞ y ∧ (∀ u ≤ b, y u = (leafPoint (M := M)).im) ∧
      (∀ u ∉ Ioo D.Lo D.route.top, y u = (leafPoint (M := M)).im) ∧
      (∀ u ∈ Icc M.lo M.hi, y u = -11 / 4) ∧
      (∀ u, y u ∈ Icc (-11 / 4 : ℝ) (leafPoint (M := M)).im) ∧
      AntitoneOn y (Iic M.lo) ∧ MonotoneOn y (Ici M.hi) := by
  set p := (leafPoint (M := M)).im
  have hp : (2 : ℝ) ≤ p := (leafPoint_im_mem (M := M)).1
  have hlh : M.lo < M.hi := by linarith [M.lo_lt, M.lt_hi, M.delta_mem.1]
  have h1 : 0 < M.lo - b := sub_pos.2 hb.2
  have h2 : 0 < D.route.top - M.hi := sub_pos.2 D.hi_lt_top
  set g : ℝ → ℝ := fun u => smoothTransition ((M.lo - u) / (M.lo - b))
  set g' : ℝ → ℝ := fun u => smoothTransition ((u - M.hi) / (D.route.top - M.hi))
  have hg0 : ∀ u, M.lo ≤ u → g u = 0 := fun u hu => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le)
  have hg0' : ∀ u, u ≤ M.hi → g' u = 0 := fun u hu => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le)
  have hg1 : ∀ u, u ≤ b → g u = 1 := fun u hu => Real.smoothTransition.one_of_one_le
    (by rw [le_div_iff₀ h1]; linarith)
  refine ⟨fun u => -11 / 4 + (p + 11 / 4) * (g u + g' u), ?_, fun u hu => ?_, fun u hu => ?_,
    fun u hu => ?_, fun u => ?_, fun u hu w hw huw => ?_, fun u hu w hw huw => ?_⟩
  · exact contDiff_const.add (contDiff_const.mul
      ((Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)).add
        (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))))
  · dsimp only
    rw [hg1 u hu, hg0' u (by linarith [hb.2])]
    ring
  · dsimp only
    by_cases h : u ≤ D.Lo
    · rw [hg1 u (by linarith [hb.1]), hg0' u (by linarith [hb.1, hb.2])]
      ring
    · have htop : D.route.top ≤ u := by
        by_contra hlt
        exact hu ⟨lt_of_not_ge h, lt_of_not_ge hlt⟩
      rw [hg0 u (by linarith [D.hi_lt_top]), show g' u = 1 from
        Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ h2]; linarith)]
      ring
  · dsimp only
    rw [hg0 u hu.1, hg0' u hu.2]
    ring
  · have a1 := Real.smoothTransition.nonneg ((M.lo - u) / (M.lo - b))
    have a2 := Real.smoothTransition.le_one ((M.lo - u) / (M.lo - b))
    have a3 := Real.smoothTransition.nonneg ((u - M.hi) / (D.route.top - M.hi))
    have a4 := Real.smoothTransition.le_one ((u - M.hi) / (D.route.top - M.hi))
    rcases le_total M.lo u with h | h
    · dsimp only
      rw [hg0 u h]
      constructor <;> nlinarith
    · dsimp only
      rw [hg0' u (h.trans hlh.le)]
      constructor <;> nlinarith
  · dsimp only
    rw [hg0' u (le_trans hu hlh.le), hg0' w (le_trans hw hlh.le)]
    have : g w ≤ g u := Real.smoothTransition.monotone (by gcongr)
    nlinarith
  · dsimp only
    rw [hg0 u (hlh.le.trans hu), hg0 w (hlh.le.trans hw)]
    have : g' u ≤ g' w := Real.smoothTransition.monotone (by gcongr)
    nlinarith

/-- Every route has a band. -/
theorem nonempty (D : RouteData M) : Nonempty (BandShape D) := by
  have hlo := M.lo_lt
  have hδ := M.delta_mem
  rcases D.route.I.eq_empty_or_nonempty with hI | hI
  · obtain ⟨y, hy, hyb, hout, hmid, hmem, hanti, hmono⟩ :=
      exists_plan (D := D) (b := M.lo - 1 / 2) ⟨by linarith [D.Lo_lt], by linarith⟩
    exact ⟨{
      dip := 0
      y := y
      slope := 1
      slope_pos := one_pos
      contDiff_dip := contDiff_const
      contDiff_y := hy
      dip_nonneg := fun _ => le_rfl
      dip_eq_zero := ⟨1, one_pos, fun _ _ => rfl⟩
      Lo_lt_height := by simp [hI]
      below := by simp [hI]
      legs := by simp [hI]
      bottom := by simp [hI]
      y_outside := hout
      y_foot := ⟨_, ⟨by linarith [D.Lo_lt], by linarith⟩, hyb⟩
      y_middle := hmid
      y_mem := hmem
      antitoneOn_y := hanti
      monotoneOn_y := hmono }⟩
  -- the least and the greatest level
  obtain ⟨a₀, ha₀, hmin⟩ := D.finite_I.exists_minimalFor D.route.level _ hI
  obtain ⟨a₁, ha₁, hmax⟩ := D.finite_I.exists_maximalFor D.route.level _ hI
  set l₀ := D.route.level a₀
  set l₁ := D.route.level a₁
  have hl : ∀ a ∈ D.route.I, l₀ ≤ D.route.level a ∧ D.route.level a ≤ l₁ := fun a ha =>
    ⟨by by_contra h; exact h (hmin ha (le_of_not_ge h)),
      by by_contra h; exact h (hmax ha (le_of_not_ge h))⟩
  obtain ⟨hl0, hl0'⟩ := D.level_mem ha₀
  obtain ⟨hl1, hl1'⟩ := D.level_mem ha₁
  -- where the profile is followed, and its rounded bottom
  set K₁ := M.hi - l₀
  set K₂ := D.route.zt - l₀
  have hK : K₁ < K₂ := by linarith [D.hi_lt_top, D.top_lt_zt]
  set A := M.lo - l₁
  set α := 10 * (|A| + |K₂| + 1)
  have hα : 0 < α := by positivity
  have hαA : -A < α / 10 ∧ K₂ < α / 10 := by
    constructor <;> simp only [α] <;> linarith [abs_nonneg A, abs_nonneg K₂, neg_le_abs A,
      le_abs_self K₂]
  set R : ℝ → ℝ := fun K => radiusPush (1 / 4) (K - A + 1 / 4) + (A - 1 / 4)
  have hR : ∀ K, (A ≤ K → R K = K) ∧ A - 1 / 4 < R K := fun K => by
    obtain ⟨e, -, h⟩ := radiusPush_props (δ := 1 / 4) (by norm_num) (K - A + 1 / 4)
    exact ⟨fun hK => by simp only [R]; rw [e (by linarith)]; ring, by
      simp only [R]; linarith⟩
  have hRm : StrictMono R := fun K K' h => by
    simp only [R, add_lt_add_iff_right]
    exact strictMono_radiusPush (by norm_num) (by linarith)
  set G : ℝ → ℝ := fun x => R (α * vee x)
  set σ : ℝ → ℝ := fun x => smoothTransition ((K₂ - α * vee x) / (K₂ - K₁))
  have hσ1 : ∀ x, α * vee x ≤ K₁ → σ x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (sub_pos.2 hK)]; linarith)
  have hσ0 : ∀ x, K₂ ≤ α * vee x → σ x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 hK).le)
  have hfar : ∀ x, x ≤ -2 / 5 ∨ 13 / 10 ≤ x → K₂ < α * vee x := fun x hx => by
    have : 1 / 10 ≤ vee x := by
      rcases vee_cases x with ⟨h, e⟩ | ⟨h, e⟩ | h
      · rw [e]; rcases hx with hx | hx <;> linarith
      · rw [e]; rcases hx with hx | hx <;> linarith
      · rcases hx with hx | hx
        · rw [vee, Real.smoothTransition.zero_of_nonpos (by linarith)] at h
          linarith
        · rw [vee, Real.smoothTransition.one_of_one_le (by linarith)] at h
          linarith
    nlinarith [hαA.2]
  have hψ : ∀ x ∈ Icc (-2 : ℝ) 2, K₂ < D.route.psi x := fun x hx => by
    have := D.zt_lt_level_add_psi ha₀ hx
    simp only [K₂]
    linarith
  set dip : ℝ → ℝ := fun x => σ x * (D.route.psi x - G x)
  have hK₁A : A < K₁ := by linarith [M.lt_hi]
  -- at most the height of the top, the profile is followed
  have hlow : ∀ a ∈ D.route.I, ∀ x ∈ Icc (-2 : ℝ) 2,
      D.route.level a + D.route.psi x - dip x ≤ M.hi →
        α * vee x ≤ K₁ ∧ D.route.level a + D.route.psi x - dip x = D.route.level a + G x := by
    intro a ha x hx h
    have key : α * vee x ≤ K₁ := by
      by_contra hlt
      rw [not_le] at hlt
      have hG : K₁ < G x := by
        simp only [G]
        rw [(hR _).1 (by linarith)]
        exact hlt
      have h0 := Real.smoothTransition.nonneg ((K₂ - α * vee x) / (K₂ - K₁))
      have h1 := Real.smoothTransition.le_one ((K₂ - α * vee x) / (K₂ - K₁))
      have hl' := (hl a ha).1
      have hψ' : K₁ < D.route.psi x := hK.trans (hψ x hx)
      have h' : D.route.level a + D.route.psi x - σ x * (D.route.psi x - G x) ≤ M.hi := h
      have e : K₁ = M.hi - l₀ := rfl
      change 0 ≤ σ x at h0
      change σ x ≤ 1 at h1
      rcases eq_or_lt_of_le h0 with hs | hs
      · rw [← hs, zero_mul, sub_zero] at h'
        linarith
      · linarith [mul_pos hs (sub_pos.2 hG), mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 hψ').le]
    refine ⟨key, ?_⟩
    simp only [dip, hσ1 x key]
    ring
  obtain ⟨hb0, hb1⟩ : D.Lo < l₁ + G 0 ∧ l₁ + G 0 < M.lo := by
    have hv : α * vee 0 < A := by
      have : vee 0 < -1 / 5 := by
        rcases vee_cases 0 with ⟨h, -⟩ | ⟨h, -⟩ | h <;> linarith
      nlinarith [hαA.1]
    refine ⟨by linarith [(hR (α * vee 0)).2, D.Lo_lt], ?_⟩
    have := hRm hv
    rw [(hR A).1 le_rfl] at this
    simp only [G, A] at this ⊢
    linarith
  obtain ⟨y, hy, hyb, hout, hmid, hmem, hanti, hmono⟩ := exists_plan (D := D) ⟨hb0, hb1⟩
  exact ⟨{
    dip := dip
    y := y
    slope := α
    slope_pos := hα
    contDiff_dip := by
      have hv := contDiff_const (c := α).mul contDiff_vee
      refine (Real.smoothTransition.contDiff.comp
        ((contDiff_const.sub hv).div_const _)).mul (D.route.contDiff_psi.sub ?_)
      have hp : ContDiff ℝ ∞ (radiusPush (1 / 4)) :=
        contDiff_id.add (contDiff_const.mul (ClaspModel.contDiff_pushBack.comp
          ((contDiff_const.sub contDiff_id).div_const _)))
      exact (hp.comp ((hv.sub contDiff_const).add contDiff_const)).add contDiff_const
    contDiff_y := hy
    dip_nonneg := fun x => by
      by_cases hx : K₂ ≤ α * vee x
      · simp [dip, hσ0 x hx]
      · have hx' : x ∈ Icc (-2 : ℝ) 2 := by
          by_contra hn
          refine hx (hfar x ?_).le
          rcases not_and_or.1 hn with h | h
          · exact .inl (by linarith [not_le.1 h])
          · exact .inr (by linarith [not_le.1 h])
        have hG : G x ≤ K₂ := by
          have := hRm.monotone (le_of_not_ge hx)
          rwa [(hR K₂).1 (by linarith)] at this
        exact mul_nonneg (Real.smoothTransition.nonneg _) (by linarith [hψ x hx'])
    dip_eq_zero := ⟨1 / 2, by norm_num, fun x hx => by
      have : x ≤ -2 / 5 ∨ 13 / 10 ≤ x := by
        rcases le_abs'.1 hx with h | h
        · exact .inl (by linarith)
        · exact .inr (by linarith)
      simp [dip, hσ0 x (hfar x this).le]⟩
    Lo_lt_height := fun a ha x => by
      have h0 := Real.smoothTransition.nonneg ((K₂ - α * vee x) / (K₂ - K₁))
      have h1 := Real.smoothTransition.le_one ((K₂ - α * vee x) / (K₂ - K₁))
      have hG := (hR (α * vee x)).2
      have := D.route.psi_nonneg x
      obtain ⟨e0, -⟩ := hl a ha
      have hbound : D.Lo - D.route.level a < A - 1 / 4 := by
        simp only [A]
        linarith [D.Lo_lt, hδ.2, (hl a ha).1]
      have hA0 : A - 1 / 4 < 0 := by simp only [A]; linarith
      simp only [dip, σ, G]
      linarith [mul_nonneg h0 (sub_pos.2 hG).le, mul_nonneg (sub_nonneg.2 h1) this,
        mul_le_mul_of_nonpos_right h1 hA0.le]
    below := fun a ha x hx h => by
      obtain ⟨-, e⟩ := hlow a ha x hx (by linarith [M.lo_lt, M.lt_hi])
      rw [e] at h
      have h' : G x < M.lo - D.route.level a := by linarith
      have hneg : vee x < 0 := by
        have : α * vee x < M.lo - l₀ := by
          by_contra hge
          have := hRm.monotone (not_lt.1 hge)
          rw [(hR (M.lo - l₀)).1 (by simp only [A]; linarith [(hl a₀ ha₀).2])] at this
          linarith [(hl a ha).1]
        by_contra hn
        nlinarith [mul_nonneg hα.le (not_lt.1 hn)]
      rcases vee_cases x with ⟨h1, e1⟩ | ⟨h1, e1⟩ | h1
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by
          by_contra hn
          linarith [hfar x (.inl (by linarith [not_lt.1 hn])), mul_neg_of_pos_of_neg hα hneg,
            D.hi_lt_top, D.top_lt_zt, M.lt_hi], by
          by_contra hn
          linarith [hfar x (.inr (by linarith [not_lt.1 hn])), mul_neg_of_pos_of_neg hα hneg,
            D.hi_lt_top, D.top_lt_zt, M.lt_hi]⟩
    legs := fun a ha x hx h => by
      obtain ⟨hK', e⟩ := hlow a ha x hx h.2
      have hlin : D.route.psi x - dip x = G x := by linarith
      have hA' : A ≤ α * vee x := by
        by_contra hlt
        have := hRm (lt_of_not_ge hlt)
        rw [(hR A).1 le_rfl] at this
        simp only [G, A] at e this
        linarith [(hl a ha).2, h.1]
      rw [hlin, show G x = α * vee x from (hR _).1 hA']
      have hb : |vee x| < 1 / 10 := abs_lt.2 ⟨by nlinarith [hαA.1], by nlinarith [hαA.2]⟩
      obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
      rcases vee_cases x with ⟨-, e1⟩ | ⟨-, e1⟩ | h1
      · exact .inl ⟨abs_lt.2 ⟨by linarith, by linarith⟩, by rw [e1]; ring⟩
      · exact .inr ⟨abs_lt.2 ⟨by linarith, by linarith⟩, by rw [e1]⟩
      · linarith
    bottom := fun a ha => by
      have hv : α * vee 0 ≤ K₁ := by
        have : vee 0 < -1 / 5 := by
          rcases vee_cases 0 with ⟨h, -⟩ | ⟨h, -⟩ | h <;> linarith
        nlinarith [hαA.1]
      have e : D.route.level a + D.route.psi 0 - dip 0 = D.route.level a + G 0 := by
        simp only [dip, hσ1 0 hv]; ring
      rw [e]
      exact ⟨by linarith [(hl a ha).2], fun u hu => hyb u (by linarith [(hl a ha).2])⟩
    y_outside := hout
    y_foot := ⟨_, ⟨hb0, hb1⟩, hyb⟩
    y_middle := hmid
    y_mem := hmem
    antitoneOn_y := hanti
    monotoneOn_y := hmono }⟩

end BandShape

end Canon.Clasper
