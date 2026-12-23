/-
The moves which can remove two kinks from a strand across a strip.
-/
import Canon.Lemmas.Skein.MoveModels
import Canon.Lemmas.Skein.StripLift
import Canon.Skein.MulticurveLinkMoves

/-!
# Removing two kinks from a strand across a strip

* `Skein.StripModel.kinks_of_first_move`: the first move removes only kinks which turn alike and
  are of opposite writhe.
* `Skein.StripModel.not_isReidemeisterTwo_strip`: the second move removes none.
-/

open Set
open scoped Manifold ContDiff

namespace Skein.StripModel

open HomotopicMulticurves MulticurveLink CrossingModel MoveModels

noncomputable section

attribute [local instance] Complex.finrank_real_complex_fact

/-- The turning of the strand from one passage to another. -/
def turn (P : StripPaths 1) (t u : ℝ) : ℝ :=
  (starRingEnd ℂ (deriv (P.path 0) t) * deriv (P.path 0) u).im

open Classical in
/-- The first move removes from the strand two kinks which turn alike and are of opposite
writhe. -/
theorem kinks_of_first_move {o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ} {P : StripPaths 1}
    (hP : ∀ t u, t < u → P.path 0 t = P.path 0 u → (t = 0 ∧ u = 1 / 2) ∨ (t = 1 ∧ u = 3 / 2))
    {Y : MulticurveLink 𝓘(ℝ, ℂ) stripMarked}
    (hD : ∀ e : PartialEquiv ℂ ℂ, IsDiscChart o univ e → ∀ z ∈ e.target,
      0 < (starRingEnd ℂ (StripPaths.carried e z 1) * StripPaths.carried e z Complex.I).im)
    (hm : IsModifiedReidemeisterOne o P.link Y) :
    0 < turn P 0 (1 / 2) * turn P 1 (3 / 2) ∧
      (P.height 0 0 - P.height 0 (1 / 2)) * (P.height 0 1 - P.height 0 (3 / 2)) < 0 := by
  obtain ⟨e, γ, h, he, -, -, hk, hX, -⟩ := hm
  obtain ⟨hsm, -, hfar, hin, a, a', b, b', h1, h2, h3, hza, hzb, honly, hturn, hh⟩ := hk
  have hmap : MapsTo γ (Icc (-2) 2) e.target := fun t ht =>
    he.2.2.1 ⟨mem_closedBall_zero_iff.2 (hin t (abs_le.2 ht)), mem_univ _⟩
  have hin2 : ∀ {t u}, t ≠ u → γ t = γ u → t ∈ Icc (-2 : ℝ) 2 := by
    intro t u htu heq
    by_contra ht
    replace ht : 2 < |t| := not_le.1 fun h => ht (abs_le.1 h)
    rcases le_or_gt |u| 2 with hu | hu
    · have := hin u hu
      rw [← heq, hfar t ht.le, Complex.norm_real, Real.norm_eq_abs] at this
      linarith
    · rw [hfar t ht.le, hfar u hu.le] at heq
      exact htu (Complex.ofReal_inj.1 heq)
  have hinj : ∀ t ∈ Icc (-2 : ℝ) 2, ∀ t' ∈ Icc (-2 : ℝ) 2, γ t = γ t' →
      (starRingEnd ℂ (deriv γ t) * deriv γ t').im = 0 → t = t' := by
    intro t _ t' _ hg h0
    by_contra hne
    have hq : (starRingEnd ℂ (deriv γ t') * deriv γ t).im = 0 := by
      rw [show ∀ a b : ℂ, (starRingEnd ℂ a * b).im = -(starRingEnd ℂ b * a).im from
        fun a b => by simp; ring, h0, neg_zero]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rcases honly t t' hlt hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h0] at hturn
    · rcases honly t' t hlt hg.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hq] at hturn
  obtain ⟨k, u, -, hu, hmono, hsign⟩ := StripPaths.exists_monotone_lift he
    (hD e he) hX 0 hsm (by norm_num : (0 : ℝ) ≤ 2) hmap hinj
  obtain rfl : k = 0 := Subsingleton.elim _ _
  -- at a double point the turn and the order of the heights are those of the lifts
  have key : ∀ {t t'}, t < t' → γ t = γ t' → t ∈ Icc (-2 : ℝ) 2 → t' ∈ Icc (-2 : ℝ) 2 →
      0 < (starRingEnd ℂ (deriv γ t) * deriv γ t').im * turn P (u t) (u t') ∧
        (h t' ≤ h t ↔ P.height 0 (u t') ≤ P.height 0 (u t)) ∧
        (h t ≤ h t' ↔ P.height 0 (u t) ≤ P.height 0 (u t')) ∧
        P.path 0 (u t) = P.path 0 (u t') := by
    intro t t' htt hg ht ht'
    have hl := hu t ht
    have hl' := hu t' ht'
    rw [← hg] at hl'
    obtain ⟨c, hc⟩ := StripPaths.exists_smul_of_im_eq_zero (P.immersed 0 _) hl.2.2
    obtain ⟨c', hc'⟩ := StripPaths.exists_smul_of_im_eq_zero (P.immersed 0 _) hl'.2.2
    have hcc : 0 < c * c' := by
      have hs := hsign t ht t' ht'
      rw [← hg, hc, hc'] at hs
      have hre : ∀ (r : ℝ) (w : ℂ), (starRingEnd ℂ w * (r • w)).re = r * Complex.normSq w :=
        fun r w => by simp [Complex.normSq_apply]; ring
      rw [hre, hre] at hs
      by_contra hle
      nlinarith [mul_nonneg (Complex.normSq_nonneg (deriv (P.path 0) (u t)))
        (Complex.normSq_nonneg (deriv (P.path 0) (u t'))), not_lt.1 hle]
    have hdet := StripPaths.im_conj_carried (e := e) (γ t) (deriv γ t) (deriv γ t')
    rw [hc, hc', show ∀ (r r' : ℝ) (x y : ℂ),
      (starRingEnd ℂ (r • x) * (r' • y)).im = r * r' * (starRingEnd ℂ x * y).im from
        fun r r' x y => by simp; ring] at hdet
    refine ⟨?_, StripPaths.height_le_iff hX (i := 0) (j := 0) hg (hmap ht) hl hl',
      StripPaths.height_le_iff hX (i := 0) (j := 0) hg.symm (hmap ht') (hu t' ht')
        (by rw [← hg]; exact hl), hl.2.1.trans hl'.2.1.symm⟩
    have hd := hD e he _ (hmap ht)
    have hpos : 0 < (starRingEnd ℂ (deriv γ t) * deriv γ t').im *
        (c * c' * turn P (u t) (u t')) := by
      rw [turn, hdet, ← mul_assoc]
      refine mul_pos (mul_self_pos.2 fun h0 => htt.ne (hinj t ht t' ht' hg h0)) hd
    exact pos_of_mul_pos_right (by linarith : 0 < c * c' *
      ((starRingEnd ℂ (deriv γ t) * deriv γ t').im * turn P (u t) (u t'))) hcc.le
  have hma : a ∈ Icc (-2 : ℝ) 2 := hin2 h1.ne hza
  have hma' : a' ∈ Icc (-2 : ℝ) 2 := hin2 h1.ne' hza.symm
  have hmb : b ∈ Icc (-2 : ℝ) 2 := hin2 h3.ne hzb
  have hmb' : b' ∈ Icc (-2 : ℝ) 2 := hin2 h3.ne' hzb.symm
  obtain ⟨ta, la, la', pa⟩ := key h1 hza hma hma'
  obtain ⟨tb, lb, lb', pb⟩ := key h3 hzb hmb hmb'
  have hswap : ∀ x y, turn P x y = -turn P y x := fun x y => by simp [turn]; ring
  rcases hmono with hm | hm
  · have ha := hm hma hma' h1
    have hb := hm hmb hmb' h3
    have hab := hm hma hmb (h1.trans h2)
    rcases hP _ _ ha pa with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hP _ _ hb pb with ⟨e3, e4⟩ | ⟨e3, e4⟩
    all_goals first
      | (exfalso; linarith)
      | (rw [e1, e2] at ta la la'
         rw [e3, e4] at tb lb lb'
         refine ⟨by nlinarith [mul_pos ta tb], ?_⟩
         rcases mul_neg_iff.1 hh with ⟨ga, gb⟩ | ⟨ga, gb⟩
         · exact mul_neg_of_pos_of_neg (sub_pos.2 (lt_of_not_ge fun c => by linarith [la'.2 c]))
             (sub_neg.2 (lt_of_not_ge fun c => by linarith [lb.2 c]))
         · exact mul_neg_of_neg_of_pos (sub_neg.2 (lt_of_not_ge fun c => by linarith [la.2 c]))
             (sub_pos.2 (lt_of_not_ge fun c => by linarith [lb'.2 c])))
  · have ha := hm hma hma' h1
    have hb := hm hmb hmb' h3
    have hab := hm hma hmb (h1.trans h2)
    rcases hP _ _ ha pa.symm with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      rcases hP _ _ hb pb.symm with ⟨e3, e4⟩ | ⟨e3, e4⟩
    all_goals first
      | (exfalso; linarith)
      | (rw [e1, e2, hswap] at ta
         rw [e3, e4, hswap] at tb
         rw [e1, e2] at la la'
         rw [e3, e4] at lb lb'
         refine ⟨by nlinarith [mul_pos ta tb], ?_⟩
         rcases mul_neg_iff.1 hh with ⟨ga, gb⟩ | ⟨ga, gb⟩
         · exact mul_neg_of_pos_of_neg (sub_pos.2 (lt_of_not_ge fun c => by linarith [lb.2 c]))
             (sub_neg.2 (lt_of_not_ge fun c => by linarith [la'.2 c]))
         · exact mul_neg_of_neg_of_pos (sub_neg.2 (lt_of_not_ge fun c => by linarith [lb'.2 c]))
             (sub_pos.2 (lt_of_not_ge fun c => by linarith [la.2 c])))

open Classical in
/-- The second move removes no two kinks: its two strands would be pieces of the one strand, and
both crossings of the piece which comes first with the other. -/
theorem not_isReidemeisterTwo_strip {o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ} {P : StripPaths 1}
    (hP : ∀ t u, t < u → P.path 0 t = P.path 0 u → (t = 0 ∧ u = 1 / 2) ∨ (t = 1 ∧ u = 3 / 2))
    (hD : ∀ e : PartialEquiv ℂ ℂ, IsDiscChart o univ e → ∀ z ∈ e.target,
      0 < (starRingEnd ℂ (StripPaths.carried e z 1) * StripPaths.carried e z Complex.I).im)
    {Y : MulticurveLink 𝓘(ℝ, ℂ) stripMarked} : ¬IsReidemeisterTwo o P.link Y := by
  rintro ⟨e, he, -, -, hX, -⟩
  have hb01 : ∀ t : ℝ, 0 ≤ moveBump t ∧ moveBump t ≤ 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hmap : ∀ i, MapsTo (twoCrossed i) (Icc (-(3 / 2)) (3 / 2)) e.target := by
    intro i t ht
    refine he.2.2.1 ⟨?_, mem_univ _⟩
    rw [mem_closedBall_zero_iff]
    have h := Complex.sq_norm (twoCrossed i t)
    rw [Complex.normSq_apply] at h
    have hy : -1 ≤ (twoCrossed i t).im ∧ (twoCrossed i t).im ≤ 1 := by
      simp only [twoCrossed]
      split_ifs <;> constructor <;> linarith [hb01 t]
    have hx : (twoCrossed i t).re = t := rfl
    nlinarith [norm_nonneg (twoCrossed i t), ht.1, ht.2]
  have hsm : ∀ i, ContDiff ℝ ∞ (twoCrossed i) := fun i => by
    have hb : ContDiff ℝ ∞ moveBump :=
      Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_id))
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
      exact contDiff_mk contDiff_id (by simp; fun_prop)
  have hex : ∀ i, _ := fun i => StripPaths.exists_monotone_lift he (hD e he) hX i (hsm i)
    (by norm_num : (0 : ℝ) ≤ 3 / 2) (hmap i)
    fun t _ t' _ h _ => by simpa [twoCrossed] using congrArg Complex.re h
  choose k u huc hu hmono _ using hex
  replace hu : ∀ i, ∀ t ∈ Icc (-(3 / 2) : ℝ) (3 / 2), P.LiftsTo (e.symm (twoCrossed i t))
      (StripPaths.carried e (twoCrossed i t) (deriv (twoCrossed i) t)) 0 (u i t) :=
    fun i t ht => Subsingleton.elim (k i) 0 ▸ hu i t ht
  have hne : ∀ x ∈ Icc (-(3 / 2) : ℝ) (3 / 2), ∀ y ∈ Icc (-(3 / 2) : ℝ) (3 / 2),
      u 0 x ≠ u 1 y := by
    intro x hx y hy heq
    have hp : e.symm (twoCrossed 0 x) = e.symm (twoCrossed 1 y) :=
      (hu 0 x hx).2.1.symm.trans (heq ▸ (hu 1 y hy).2.1)
    have hg := e.symm.injOn (hmap 0 hx) (hmap 1 hy) hp
    have h1 := StripPaths.height_le_iff hX hg.symm (hmap 1 hy) (hu 1 y hy)
      (by rw [← hg]; exact hu 0 x hx)
    rw [← heq] at h1
    have := h1.2 le_rfl
    norm_num at this
  obtain ⟨q, hq, hq0, hq1⟩ : ∃ q : ℝ, moveBump q = 1 / 2 ∧ 0 < q ∧ q ≤ 3 / 2 := by
    have h : Real.sqrt (3 / 2) * Real.sqrt (3 / 2) = 3 / 2 := Real.mul_self_sqrt (by norm_num)
    exact ⟨_, by rw [moveBump, h]; norm_num; exact smoothTransition_half,
      Real.sqrt_pos.2 (by norm_num), by nlinarith [Real.sqrt_nonneg (3 / 2)]⟩
  have hcross : ∀ s : ℝ, s = q ∨ s = -q →
      s ∈ Icc (-(3 / 2) : ℝ) (3 / 2) ∧ P.path 0 (u 0 s) = P.path 0 (u 1 s) := by
    intro s hs
    have hb : moveBump s = 1 / 2 := by
      rcases hs with rfl | rfl
      · exact hq
      · simpa [moveBump] using hq
    have hm : s ∈ Icc (-(3 / 2) : ℝ) (3 / 2) := by
      rcases hs with rfl | rfl <;> constructor <;> linarith
    refine ⟨hm, ?_⟩
    rw [(hu 0 s hm).2.1, (hu 1 s hm).2.1, show twoCrossed 0 s = twoCrossed 1 s by
      simp [twoCrossed, hb]]
  obtain ⟨hm, hc⟩ := hcross q (Or.inl rfl)
  obtain ⟨hm', hc'⟩ := hcross (-q) (Or.inr rfl)
  have hqq : -q ≠ q := by linarith
  have hu0 : u 0 (-q) ≠ u 0 q := fun h => hqq ((hmono 0).elim
    (fun m => m.injOn hm' hm h) fun m => m.injOn hm' hm h)
  -- the piece which comes first comes first at both crossings
  have hconn : ∀ x ∈ Icc (-(3 / 2) : ℝ) (3 / 2), ∀ y ∈ Icc (-(3 / 2) : ℝ) (3 / 2),
      0 < (u 1 q - u 0 q) * (u 1 y - u 0 x) := by
    intro x hx y hy
    set g : ℝ × ℝ → ℝ := fun z => u 1 z.2 - u 0 z.1
    have hS := (isPreconnected_Icc.prod isPreconnected_Icc).image g
      (((huc 1).comp continuousOn_snd fun z hz => hz.2).sub
        ((huc 0).comp continuousOn_fst fun z hz => hz.1))
    have hg0 : ∀ z ∈ Icc (-(3 / 2) : ℝ) (3 / 2) ×ˢ Icc (-(3 / 2) : ℝ) (3 / 2), g z ≠ 0 :=
      fun z hz h => hne z.1 hz.1 z.2 hz.2 (sub_eq_zero.1 h).symm
    have A : g (q, q) ∈ g '' _ := mem_image_of_mem g (mk_mem_prod hm hm)
    have B : g (x, y) ∈ g '' _ := mem_image_of_mem g (mk_mem_prod hx hy)
    rcases lt_or_gt_of_ne (hg0 _ (mk_mem_prod hm hm)) with h1 | h1 <;>
      rcases lt_or_gt_of_ne (hg0 _ (mk_mem_prod hx hy)) with h2 | h2
    · exact mul_pos_of_neg_of_neg h1 h2
    · obtain ⟨z, hz, hz0⟩ := hS.Icc_subset A B ⟨h1.le, h2.le⟩
      exact absurd hz0 (hg0 z hz)
    · obtain ⟨z, hz, hz0⟩ := hS.Icc_subset B A ⟨h2.le, h1.le⟩
      exact absurd hz0 (hg0 z hz)
    · exact mul_pos h1 h2
  have e1 := hconn _ hm' _ hm'
  have e2 := hconn _ hm _ hm'
  have e3 := hconn _ hm' _ hm
  rcases lt_or_gt_of_ne (hne q hm q hm) with hlt | hlt
  · have hlt' : u 0 (-q) < u 1 (-q) := by nlinarith
    rcases hP _ _ hlt hc with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hP _ _ hlt' hc' with ⟨c, d⟩ | ⟨c, d⟩ <;>
      first | exact hu0 (c.trans a.symm) | nlinarith
  · have hlt' : u 1 (-q) < u 0 (-q) := by nlinarith
    rcases hP _ _ hlt hc.symm with ⟨a, b⟩ | ⟨a, b⟩ <;>
      rcases hP _ _ hlt' hc'.symm with ⟨c, d⟩ | ⟨c, d⟩ <;>
        first | exact hu0 (d.trans b.symm) | nlinarith

end

end Skein.StripModel
