import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.Contraction
import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.HandleHomotopy

/-!
# The handles of the model are a closure of their commutators

The schedule of the commutators is drawn beside the round circle, contracted into small discs of
the blocks, joined there to the clasped loops and so carried onto the ellipses of the handles.

## Main results

* `Canon.isClosureOn_handlesBraid`.
-/

noncomputable section

open Set Function Real
open scoped ContDiff

namespace Canon

namespace BraidSchedule

/-- The angles about the circle of the points of a handle close to the axis, for the depth `L` of
the strand that rests. -/
def handleArc (L : ℝ) : Set Circle :=
  {z | 0 < (z : ℂ).im ∧ (z : ℂ).re / (z : ℂ).im ∈
    Icc (((L - 1) ^ 2 - 1) / (2 * (L - 1))) (((L + 1 / 2) ^ 2 - 1) / (2 * (L + 1 / 2)) + 1 / 8)}

theorem one_notMem_handleArc (L : ℝ) : (1 : Circle) ∉ handleArc L := fun h => by
  simpa [handleArc] using h.1

/-- Half the difference of a number and its reciprocal grows at least half as fast as it. -/
private theorem depthRatio_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (a ^ 2 - 1) / (2 * a) + (b - a) / 2 ≤ (b ^ 2 - 1) / (2 * b) := by
  have hb : 0 < b := ha.trans_le hab
  rw [div_add_div _ _ (by linarith) two_ne_zero, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos ha hb]

/-- Depths two apart have disjoint arcs. -/
theorem disjoint_handleArc {L L' : ℝ} (hL : 2 ≤ L) (h : L + 2 ≤ L') :
    Disjoint (handleArc L) (handleArc L') := by
  refine disjoint_left.2 fun z h1 h2 => ?_
  have h3 := depthRatio_le (a := L + 1 / 2) (b := L' - 1) (by linarith) (by linarith)
  linarith [h1.2.2, h2.2.1]

theorem mem_handleArc {p : ℝ × ℝ} {φ L : ℝ} (h : IsCylinderAngle p φ) (hL : 2 ≤ L)
    (h1 : 0 < p.1) (h1' : p.1 ≤ 1 / 2) (h2 : p.2 ∈ Icc (-(L + 1 / 2)) (-(L - 1))) :
    Circle.exp (π * φ) ∈ handleArc L := by
  have hz : p.2 < 0 := by linarith [h2.2]
  have hs := h.sin_pos hz
  have hc := h.cos_eq hz
  show 0 < (Circle.exp (π * φ) : ℂ).im ∧ _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, hc,
    mul_div_cancel_right₀ _ hs.ne']
  refine ⟨hs, ?_⟩
  have e : cylinderRatio p = ((-p.2) ^ 2 - 1) / (2 * -p.2) + p.1 ^ 2 / (2 * -p.2) := by
    rw [cylinderRatio, ← add_div]; congr 1 <;> ring
  have h3 := depthRatio_le (a := L - 1) (b := -p.2) (by linarith) (by linarith [h2.2])
  have h4 := depthRatio_le (a := -p.2) (b := L + 1 / 2) (by linarith) (by linarith [h2.1])
  have h5 : p.1 ^ 2 / (2 * -p.2) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [mul_le_mul h1' h1' h1.le (by norm_num), h2.2]
  have h6 : 0 ≤ p.1 ^ 2 / (2 * -p.2) := div_nonneg (sq_nonneg _) (by linarith)
  rw [e]
  constructor <;> linarith [h2.1, h2.2]

/-- In its phases a mover is close to the axis and low, or at least half way out. -/
theorem handleRegion_cases {r L : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 16) (hL : 2 ≤ L) {k : ℕ}
    (hk : k < 12) {p : ℝ × ℝ} (h : p ∈ handleRegion r L k) :
    p ≠ (1, 0) ∧ (p.1 ≤ 1 / 2 ∧ p.2 ∈ Icc (-(L + 1 / 2)) (-(L - 1)) ∨
      p.1 ∈ Icc (1 / 2 : ℝ) 2 ∧ p.2 ∈ Icc (-(L + 1 / 2)) 1) := by
  interval_cases k <;> simp only [handleRegion] at h
  all_goals first
    | (obtain ⟨h1, h2⟩ := h
       refine ⟨fun e => ?_, .inl ⟨by linarith, h2⟩⟩
       rw [e] at h1; norm_num at h1; linarith)
    | (obtain ⟨h1, h2⟩ := h
       refine ⟨fun e => ?_, .inl ⟨by linarith [h2.2], by rw [h1]; constructor <;> linarith⟩⟩
       rw [e] at h1; norm_num at h1; linarith)
    | (obtain ⟨h1, h2⟩ := h
       refine ⟨fun e => ?_, .inr ⟨by rw [h1]; norm_num, h2⟩⟩
       rw [e] at h1; norm_num at h1)
    | (obtain ⟨h1, h2, h3, h4, h5⟩ := h
       refine ⟨fun e => ?_, ?_⟩
       · rw [e] at h3; simpa using h3 rfl
       · rcases lt_or_ge p.1 (1 / 2) with e | e
         · exact .inl ⟨e.le, h2.1, h5 e⟩
         · exact .inr ⟨⟨e, h1.2⟩, h2⟩)
    | (obtain ⟨h1, h2, h3, h4⟩ := h
       refine ⟨fun e => ?_, ?_⟩
       · rw [e] at h3; simp at h3
       · rcases lt_or_ge p.1 (1 / 2) with e | e
         · exact .inl ⟨e.le, h2.1, h4 e⟩
         · exact .inr ⟨⟨e, h1.2⟩, h2⟩)

/-- A strand of a handle is low and close to the axis, or half way out within the time of the
handle; outside that time it is as close as at rest. -/
theorem handleTrack_cases {δ : ℝ} {N s h : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16)
    {t : ℝ} {q : Fin (2 * h + 1)} {p : ℝ × ℝ} (hp : HandleTrack δ N s t q p) {j : Fin h}
    (hq : q = restStrand j ∨ q = moveStrand j) :
    0 < p.1 ∧ p ≠ (1, 0) ∧
      (p.1 ≤ 1 / 2 ∧ p.2 ∈ Icc (-(-(handleState δ h (restStrand j)).2 + 1 / 2))
          (-(-(handleState δ h (restStrand j)).2 - 1)) ∨
        t ∈ Icc (handleKnot N (s + j) 0) (handleKnot N (s + j) 12) ∧
          p.1 ∈ Icc (1 / 2 : ℝ) 2 ∧ |p.2| ≤ 2 * h + 1) ∧
      (t ∈ Icc (handleKnot N (s + j) 0) (handleKnot N (s + j) 12) ∨ 4 * p.1 ≤ δ) := by
  set x := handleState δ h
  set r := (x (restStrand j)).1 with hr
  set L := -(x (restStrand j)).2 with hL
  have hsp : Spaced x := spaced_handleState hδ (hδ'.trans (by norm_num))
  have hr0 : 0 < r := hsp.pos _
  have hL2 : 2 ≤ L := two_le_depth j
  have hrd : 4 * r ≤ δ := by
    simp only [r, x, handleState_of_pos (δ := δ) (q := restStrand j) (Nat.succ_pos _)]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have : (4 : ℝ) ^ 1 ≤ 4 ^ ((restStrand j : Fin _) : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_pos _)
    nlinarith
  have hLh : L + 1 / 2 ≤ 2 * h + 1 := by
    simp only [L, x, handleState_of_pos (δ := δ) (q := restStrand j) (Nat.succ_pos _)]
    simp [restStrand]
    have : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    linarith
  rcases hq with rfl | rfl
  · obtain rfl := hp.1 fun i e => by simp [restStrand, moveStrand, Fin.ext_iff] at e; omega
    refine ⟨hr0, fun e => ?_, .inl ⟨by linarith, ?_⟩, .inr hrd⟩
    · have : (1 : ℝ) = r := by rw [hr]; exact (congrArg Prod.fst e).symm
      linarith
    · simp only [L]; constructor <;> linarith
  · obtain ⟨hrest, hreg⟩ := hp.2 j rfl
    have hat : t ≤ handleKnot N (s + j) 0 ∨ handleKnot N (s + j) 12 ≤ t →
        p = (r / 4, -(L - 1)) := fun e => by
      rw [hrest e, handleState_moveStrand]; simp [r, L, x]; ring
    have low : p = (r / 4, -(L - 1)) → 0 < p.1 ∧ p ≠ (1, 0) ∧
        (p.1 ≤ 1 / 2 ∧ p.2 ∈ Icc (-(L + 1 / 2)) (-(L - 1))) ∧ 4 * p.1 ≤ δ := by
      rintro rfl
      refine ⟨by simpa using hr0, fun e => ?_, ⟨by show r / 4 ≤ _; linarith, ?_⟩,
        by show 4 * (r / 4) ≤ δ; linarith⟩
      · have := congrArg Prod.fst e; simp at this; linarith
      · show -(L - 1) ∈ _; constructor <;> linarith
    rcases le_or_gt t (handleKnot N (s + j) 0) with e0 | e0
    · obtain ⟨a, b, c, d⟩ := low (hat (.inl e0)); exact ⟨a, b, .inl c, .inr d⟩
    rcases le_or_gt (handleKnot N (s + j) 12) t with e12 | e12
    · obtain ⟨a, b, c, d⟩ := low (hat (.inr e12)); exact ⟨a, b, .inl c, .inr d⟩
    obtain ⟨k, hk, hkt⟩ := exists_mem_Icc_knot e0.le 12 (by norm_num) e12.le
    have hm := hreg k hk hkt
    obtain ⟨hne, hc⟩ := handleRegion_cases hr0 (by linarith) hL2 hk hm
    refine ⟨?_, hne, hc.imp_right fun hh => ⟨⟨e0.le, e12.le⟩, hh.1, ?_⟩, .inl ⟨e0.le, e12.le⟩⟩
    · interval_cases k <;> simp only [handleRegion] at hm <;>
        first | linarith [hm.1] | linarith [hm.2.1] | linarith [hm.1.1]
    · exact abs_le.2 ⟨by linarith [hh.2.1], by linarith [hh.2.2]⟩

/-- The block of a loop of the handles. -/
def loopBlock {h : ℕ} (k : Fin (2 * h)) : Fin h × Fin 2 :=
  (⟨(k : ℕ) / 2, by omega⟩, ⟨(k : ℕ) % 2, Nat.mod_lt _ two_pos⟩)

theorem injective_loopBlock (h : ℕ) : Injective (loopBlock (h := h)) := fun k l e => by
  simp [loopBlock, Fin.ext_iff] at e
  exact Fin.ext (by omega)

theorem succ_eq_strand {h : ℕ} (k : Fin (2 * h)) :
    ((loopBlock k).2 = 0 ∧ k.succ = restStrand (loopBlock k).1) ∨
      ((loopBlock k).2 = 1 ∧ k.succ = moveStrand (loopBlock k).1) := by
  simp only [loopBlock, restStrand, moveStrand, Fin.ext_iff, Fin.val_succ, Fin.val_zero,
    Fin.val_one]
  omega

/-- The loops of the schedule in the coordinates beside the circle. -/
theorem exists_handle_loops {N s h : ℕ} (hs : s + h < N) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 16) :
    ∃ (φ m : Fin (2 * h) → ℝ → ℝ) (τ : Fin h → ℝ → ℝ),
      (∀ k, ContDiff ℝ ∞ (φ k)) ∧ (∀ k, Periodic (φ k) 1) ∧
      (∀ k, ContDiff ℝ ∞ (m k)) ∧ (∀ k, Periodic (m k) 1) ∧ (∀ k t, 0 < m k t ∧ m k t < 1) ∧
      (∀ j, ContDiff ℝ ∞ (τ j)) ∧ (∀ j t, τ j (t + 1) = τ j t + 1) ∧
      (BraidGroup.handlesBraid (2 * h + 1) h 0).IsClosureOn
        (Fin.cons (range roundCircle) fun k => range (chartCurve (turningCurve φ m k))) ∧
      (∀ k t, (Circle.exp (π * φ k t) ∈
            handleArc (-(handleState δ h (restStrand (loopBlock k).1)).2) ∨
          Int.fract t ∈ Icc (handleKnot N (s + (loopBlock k).1) 0)
              (handleKnot N (s + (loopBlock k).1) 12) ∧
            1 / (5 + (2 * (h : ℝ) + 1) ^ 2) ≤ m k t) ∧
        (Int.fract t ∈ Icc (handleKnot N (s + (loopBlock k).1) 0)
            (handleKnot N (s + (loopBlock k).1) 12) ∨ m k t ≤ δ / 2)) ∧
      ∀ k l, (loopBlock k).1 = (loopBlock l).1 → (loopBlock k).2 = 0 → (loopBlock l).2 = 1 →
        ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i : ℤ,
          (1 - u) * (φ l t - φ k t) + u * (HandleTarget.lift 1 (τ (loopBlock k).1 t) -
            HandleTarget.lift 0 (τ (loopBlock k).1 t)) = 2 * i →
          (1 - u) * (log (m l t) - log (m k t)) +
            u * (log (HandleTarget.modulus 1 (τ (loopBlock k).1 t)) -
              log (HandleTarget.modulus 0 (τ (loopBlock k).1 t))) ≠ 0 := by
  set x := handleState δ h
  have hδ1 : δ ≤ 1 := hδ'.trans (by norm_num)
  have hsp : Spaced x := spaced_handleState hδ hδ1
  obtain ⟨c, hc, ms, w, hst, htr, hw, hprod⟩ := exists_handles_schedule hs hδ hδ1
  have hv := hst.valid_schedule hc hsp.injective hsp.pos
  let G := graphs hv hst.final_eq
  let g : Fin (2 * h + 1) → ℝ → ℝ × ℝ := fun q t => (G.radius q t, G.height q t)
  have hgs : ∀ q, ContDiff ℝ ∞ (g q) := fun q => (G.contDiff_radius q).prodMk (G.contDiff_height q)
  have hgp : ∀ q, Periodic (g q) 1 := fun q t =>
    Prod.ext (G.periodic_radius q t) (G.periodic_height q t)
  have hge : ∀ q t, g q t = path x ms (Int.fract t) q := fun q t => graphs_position hv _ q t
  have hT : ∀ q t, HandleTrack δ N s (Int.fract t) q (g q t) := fun q t => hge q t ▸
    htr _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ q
  have hfix : ∀ q, (∀ j, q ≠ moveStrand j) → ∀ t, g q t = x q := fun q hq t => (hT q t).1 hq
  have hnm : ∀ i j : Fin h, restStrand i ≠ moveStrand j := fun i j e => by
    simp [restStrand, moveStrand, Fin.ext_iff] at e; omega
  have hcs : ∀ k t, _ := fun (k : Fin (2 * h)) t =>
    handleTrack_cases (j := (loopBlock k).1) hδ hδ' (hT k.succ t)
      ((succ_eq_strand k).imp And.right And.right)
  have hmv : ∀ j : Fin h, ∃ (φ τ : ℝ → ℝ) (φa : ℝ), ContDiff ℝ ∞ φ ∧ Periodic φ 1 ∧
      ContDiff ℝ ∞ τ ∧ (∀ t, τ (t + 1) = τ t + 1) ∧
      IsCylinderAngle (x (restStrand j)) φa ∧ (∀ t, IsCylinderAngle (g (moveStrand j) t) (φ t)) ∧
      ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, ∀ k : ℤ,
        (1 - u) * (φ t - φa) + u * (HandleTarget.lift 1 (τ t) - HandleTarget.lift 0 (τ t)) = 2 * k →
        (1 - u) * (log (cylinderModulus (g (moveStrand j) t)) -
            log (cylinderModulus (x (restStrand j)))) +
          u * (log (HandleTarget.modulus 1 (τ t)) - log (HandleTarget.modulus 0 (τ t))) ≠ 0 := by
    intro j
    have hk : (loopBlock (⟨2 * (j : ℕ) + 1, by omega⟩ : Fin (2 * h))).1 = j :=
      Fin.ext (by simp [loopBlock]; omega)
    have hc' := hcs ⟨2 * (j : ℕ) + 1, by omega⟩
    rw [hk, show Fin.succ (⟨2 * (j : ℕ) + 1, by omega⟩ : Fin (2 * h)) = moveStrand j from rfl]
      at hc'
    have hfr : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → t < 1 → Int.fract t = t := fun ht h1 =>
      Int.fract_eq_self.2 ⟨ht.1, h1⟩
    have hlt : handleKnot N (s + j) 12 < 1 := by
      have : ((s + j : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast (show s + (j : ℕ) + 1 ≤ N by omega)
      rw [handleKnot, div_lt_one (by exact_mod_cast (show 0 < N by omega))]
      push_cast at this ⊢
      linarith
    have hxt : x (moveStrand j) = ((x (restStrand j)).1 / 4, -(-(x (restStrand j)).2 - 1)) := by
      simp only [x, handleState_moveStrand]; simp; ring
    have hr : 0 < (x (restStrand j)).1 := hsp.pos _
    have hr' : (x (restStrand j)).1 ≤ 1 / 16 := by
      simp only [x, handleState_of_pos (δ := δ) (q := restStrand j) (Nat.succ_pos _)]
      exact (div_le_self hδ.le (one_le_pow₀ (by norm_num))).trans hδ'
    simpa only [neg_neg, Prod.mk.eta] using exists_handle_homotopy (g := g (moveStrand j))
      (r := (x (restStrand j)).1)
      (L := -(x (restStrand j)).2) (i := s + j) (N := N) (by omega)
      (hgs _) (hgp _) hr hr' (two_le_depth j) (fun t => (hc' t).1) (fun t => (hc' t).2.1)
      (fun t ht he => by
        rcases eq_or_lt_of_le ht.2 with rfl | h1
        · have e0 := ((hT (moveStrand j) 0).2 j rfl).1
          rw [show g (moveStrand j) 1 = g (moveStrand j) 0 by
            simpa using hgp (moveStrand j) 0, e0 (.inl ?_)]
          · exact hxt
          · rw [Int.fract_zero]; simp only [handleKnot]; positivity
        · have := ((hT (moveStrand j) t).2 j rfl).1
          rw [hfr ht h1] at this
          exact (this he).trans hxt)
      fun k hk t ht => by
        have h0 : 0 ≤ t := le_trans (by simp only [handleKnot]; positivity) ht.1
        have h1 : t < 1 := ht.2.trans_lt (lt_of_le_of_lt (by
          simp only [handleKnot]; gcongr; exact_mod_cast hk) hlt)
        have := ((hT (moveStrand j) t).2 j rfl).2 k hk
        rw [hfr ⟨h0, h1.le⟩ h1] at this
        exact this ht
  choose φb τ φa hφb hφbp hτ hτp hφa hang hdiff using hmv
  let φ : Fin (2 * h) → ℝ → ℝ := fun k =>
    if (loopBlock k).2 = 0 then fun _ => φa (loopBlock k).1 else φb (loopBlock k).1
  let m : Fin (2 * h) → ℝ → ℝ := fun k t => cylinderModulus (g k.succ t)
  have hangle : ∀ k t, IsCylinderAngle (g k.succ t) (φ k t) := fun k t => by
    rcases succ_eq_strand k with ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp only [φ, e, e']
    · rw [hfix _ (hnm _)]; simpa using hφa _
    · simpa using hang _ t
  have hexp : ∀ (k : Fin (2 * h)) t,
      chartCurve (turningCurve φ m k) t = G.spaceCurve k.succ t := fun k t => by
    show chartPoint (φ k t, _) = _
    exact chartPoint_cylinder (hcs k t).1 (hangle k t) (2 * π * t)
  refine ⟨φ, m, τ, fun k => ?_, fun k => ?_, fun k => ?_, fun k t => ?_, fun k t => ⟨?_, ?_⟩,
    hτ, hτp, ?_, fun k t => ⟨?_, ?_⟩, fun k l hkl hk hl t u hu i hi => ?_⟩
  · simp only [φ]; split_ifs
    · exact contDiff_const
    · exact hφb _
  · simp only [φ]; split_ifs
    · exact fun _ => rfl
    · exact hφbp _
  · have h1 := hgs k.succ
    exact ((contDiff_const.mul h1.fst).div (((h1.fst.pow 2).add (h1.snd.pow 2)).add contDiff_const)
      fun t => by positivity)
  · simp only [m, hgp k.succ t]
  · exact cylinderModulus_pos (hcs k t).1
  · exact cylinderModulus_lt_one (hcs k t).1 (hcs k t).2.1
  · refine (isClosureOn_of_stretch hst hc hsp hw hprod).congr fun q => ?_
    cases q using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      refine congrArg range (funext fun t => ?_)
      have e := hfix 0 (fun j e => by simp [moveStrand, Fin.ext_iff] at e) t
      simp only [g, x, handleState_zero, Prod.mk.injEq] at e
      show G.spaceCurve 0 t = _
      simp [BraidedGraphs.spaceCurve, polarPoint, roundCircle, e.1, e.2]
    | succ k =>
      rw [Fin.cons_succ]
      exact congrArg range (funext fun t => (hexp k t).symm)
  · rcases (hcs k t).2.2.1 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact .inl (mem_handleArc (hangle k t) (two_le_depth _) (hcs k t).1 h1 h2)
    · refine .inr ⟨h1, ?_⟩
      show _ ≤ cylinderModulus _
      rw [cylinderModulus, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_abs (g k.succ t).2, abs_nonneg (g k.succ t).2, h2.1, h2.2,
        mul_le_mul h3 h3 (abs_nonneg _) (by positivity)]
  · rcases (hcs k t).2.2.2 with h1 | h1
    · exact .inl h1
    · refine .inr (le_trans ?_ (by linarith : 2 * (g k.succ t).1 ≤ δ / 2))
      show cylinderModulus _ ≤ _
      rw [cylinderModulus]
      exact div_le_self (by linarith [(hcs k t).1]) (by
        nlinarith [sq_nonneg (g k.succ t).1, sq_nonneg (g k.succ t).2])
  · have ek := (succ_eq_strand k).resolve_right fun e => by rw [hk] at e; exact zero_ne_one e.1
    have el := (succ_eq_strand l).resolve_left fun e => by rw [hl] at e; exact one_ne_zero e.1
    simp only [φ, hk, hl, if_true, show (1 : Fin 2) ≠ 0 from one_ne_zero, if_false, ← hkl] at hi
    simp only [m, ek.2, el.2, ← hkl, hfix _ (hnm _)]
    exact hdiff _ t u hu i hi

end BraidSchedule

open BraidSchedule HandleTarget in
/-- Curves over small discs about their blocks, joined to the clasped loops by segments that keep
the loops of a block apart, are carried onto those loops. -/
theorem chartIsotopic_clasped {n : ℕ} {ι : Type*} {y : ι → ℂ} {ρ ε : ℝ} (hy : IsBlockPlacing y ρ)
    (hε : 0 < ε) (hερ : ε ≤ ρ) {c : Fin n → ι × Fin 2} (hc : Injective c)
    {φ m : Fin n → ℝ → ℝ} {τ : ι → ℝ → ℝ} (hφ : ∀ k, ContDiff ℝ ∞ (φ k))
    (hφp : ∀ k, Periodic (φ k) 1) (hm : ∀ k, ContDiff ℝ ∞ (m k)) (hmp : ∀ k, Periodic (m k) 1)
    (hm01 : ∀ k t, 0 < m k t ∧ m k t < 1) (hτ : ∀ i, ContDiff ℝ ∞ (τ i))
    (hτ1 : ∀ i t, τ i (t + 1) = τ i t + 1)
    (hdiff : ∀ k l, (c k).1 = (c l).1 → (c k).2 = 0 → (c l).2 = 1 →
      ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i : ℤ,
        (1 - u) * (φ l t - φ k t) + u * (lift 1 (τ (c k).1 t) - lift 0 (τ (c k).1 t)) = 2 * i →
        (1 - u) * (log (m l t) - log (m k t)) +
          u * (log (modulus 1 (τ (c k).1 t)) - log (modulus 0 (τ (c k).1 t))) ≠ 0) :
    ChartIsotopic (fun k t => (φ k t, y (c k).1 +
        (ε * m k t : ℝ) * Complex.exp ((2 * π * t : ℝ) * Complex.I)))
      fun k => HandleTarget.curve (y (c k).1) ε (τ (c k).1) (c k).2 := by
  let ang : ℝ → Fin n → ℝ → ℝ := fun u k t =>
    (1 - u) * φ k t + u * lift (c k).2 (τ (c k).1 t)
  let lg : ℝ → Fin n → ℝ → ℝ := fun u k t =>
    (1 - u) * log (m k t) + u * log (modulus (c k).2 (τ (c k).1 t))
  have hangp : ∀ u k, Periodic (ang u k) 1 := fun u k t => by
    simp only [ang, hφp k t, hτ1, lift_periodic _ _]
  have hlgp : ∀ u k, Periodic (lg u k) 1 := fun u k t => by
    simp only [lg, hmp k t, hτ1, modulus_periodic _ _]
  have hls : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => lg p.1 k p.2 := fun k =>
    ((contDiff_const.sub contDiff_fst).mul
      (((hm k).log fun t => (hm01 k t).1.ne').comp contDiff_snd)).add
      (contDiff_fst.mul ((((contDiff_modulus _).comp (hτ _)).log
        fun t => (modulus_pos _ _).ne').comp contDiff_snd))
  have hlg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k t, lg u k t ≤ 0 := fun u hu k t => by
    have h1 := log_nonpos (hm01 k t).1.le (hm01 k t).2.le
    have h2 := log_nonpos (modulus_pos (c k).2 (τ (c k).1 t)).le
      ((modulus_le _ _).trans (by norm_num))
    simp only [lg]
    nlinarith [hu.1, hu.2]
  have hrad : ∀ u k, ContDiff ℝ ∞ fun t => ε * exp (lg u k t) := fun u k =>
    contDiff_const.mul ((hls k).comp (contDiff_const.prodMk contDiff_id)).exp
  have h := chartIsotopic_loops hy (fun k => (c k).1)
    (fun u k t => (ang u k t, (ε * exp (lg u k t) : ℝ) *
      Complex.exp ((2 * π * t : ℝ) * Complex.I)))
    (fun k => ?_) (fun u k t => ?_) (fun u hu k t => ?_) (fun u _ k t h0 => ?_)
    fun u hu k l s t hb i h1 h2 => ?_
  · convert h using 1 <;> funext k t
    · simp [ang, lg, exp_log (hm01 k t).1]
    · simp [ang, lg, HandleTarget.curve, exp_log (modulus_pos _ _)]
  · exact (((contDiff_const.sub contDiff_fst).mul ((hφ k).comp contDiff_snd)).add
      (contDiff_fst.mul (((contDiff_lift _).comp (hτ _)).comp contDiff_snd))).prodMk
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hls k).exp)).mul
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul
          contDiff_const).cexp)
  · simp only [hangp u k t, hlgp u k t, periodic_exp_two_pi]
  · simp only [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_eq_abs, abs_of_pos hε, abs_of_pos (exp_pos _)]
    nlinarith [exp_le_one_iff.2 (hlg u hu k t), exp_pos (lg u k t)]
  · have hP : ContDiff ℝ ∞ fun t : ℝ => (ang u k t, (ε * exp (lg u k t) : ℝ) *
        Complex.exp ((2 * π * t : ℝ) * Complex.I)) :=
      ((contDiff_const.mul (hφ k)).add (contDiff_const.mul
        ((contDiff_lift _).comp (hτ _)))).prodMk
        ((Complex.ofRealCLM.contDiff.comp (hrad u k)).mul
          ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
            contDiff_const).cexp)
    exact deriv_mul_exp_ne_zero ((hrad u k).differentiable (by simp) t).hasDerivAt
      (mul_pos hε (exp_pos _)).ne' ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t
        (hP.differentiable (by simp) t).hasDerivAt) (by rw [h0]; simp)
  · obtain ⟨hr, j, rfl⟩ := eq_of_mul_exp_eq (mul_pos hε (exp_pos _)) (mul_pos hε (exp_pos _)) h1
    replace hr := exp_injective (mul_left_cancel₀ hε.ne' hr)
    have e1 : lg u l (s + j) = lg u l s := by simpa using (hlgp u l).int_mul j s
    have e2 : ang u l (s + j) = ang u l s := by simpa using (hangp u l).int_mul j s
    rw [e1] at hr
    simp only [e2] at h2
    refine ⟨?_, j, rfl⟩
    by_contra hkl
    simp only [lg, ang] at hr h2
    rw [hb] at hr h2
    rcases Fin.exists_fin_two.1 ⟨(c k).2, rfl⟩ with hk | hk <;>
      rcases Fin.exists_fin_two.1 ⟨(c l).2, rfl⟩ with hl | hl
    · exact hkl (hc (Prod.ext hb (hk.trans hl.symm)))
    · rw [hk, hl] at hr h2
      have := hdiff k l hb hk hl s u hu (-i)
      rw [hb] at this
      exact this (by push_cast; linarith) (by linarith)
    · rw [hk, hl] at hr h2
      exact hdiff l k hb.symm hl hk s u hu i (by linarith) (by linarith)
    · exact hkl (hc (Prod.ext hb (hk.trans hl.symm)))

open BraidSchedule in
/-- The commutators of the handles have the circle and the ellipses of the handles in blocks about
the circle of radius one half as a closure. -/
theorem isClosureOn_handlesBraid {N s h : ℕ} (hs : s + h < N) {ρ : ℝ}
    (hy : IsBlockPlacing (fun i : Fin N => blockCentre N i) ρ) :
    (BraidGroup.handlesBraid (2 * h + 1) h 0).IsClosureOn (Fin.cons (range roundCircle)
      fun q : Fin (2 * h) => handlePattern (blockCentre N (s + (q : ℕ) / 2)) ρ
        ⟨(q : ℕ) % 2, Nat.mod_lt _ two_pos⟩) := by
  obtain ⟨κ₁, hκ₁, hgap⟩ := exists_direction_gap N
  set C : ℝ := 1 / (5 + (2 * (h : ℝ) + 1) ^ 2) with hC
  have hC0 : 0 < C := by positivity
  have hC1 : C ≤ 1 / 5 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith [sq_nonneg (2 * (h : ℝ) + 1)])
  set κ := κ₁ * C
  set δ := min (1 / 16) (κ / 2)
  obtain ⟨φ, m, τ, hφ, hφp, hm, hmp, hm01, hτ, hτ1, hclos, hcases, hdiff⟩ :=
    exists_handle_loops hs (δ := δ) (lt_min (by norm_num) (half_pos (mul_pos hκ₁ hC0)))
      (min_le_left _ _)
  let θ : Fin h → ℝ := fun j => 2 * π * ((((s + (j : ℕ) : ℕ) : ℝ) + 1 / 2) / N)
  let e : Fin h → ℂ := fun j => Complex.exp ((θ j : ℝ) * Complex.I)
  let y : Fin h → ℂ := fun j => blockCentre N (s + j)
  have hye : ∀ j, y j = (1 / 2 : ℝ) * e j := fun j => by
    simp only [y, e, θ, blockCentre]; push_cast; ring
  have hyh : IsBlockPlacing y ρ :=
    ⟨hy.pos, fun i j hij => @hy.disjoint ⟨s + i, by omega⟩ ⟨s + j, by omega⟩
      (fun e => hij (Fin.ext (by simpa using e))), fun j => hy.ne_zero ⟨s + j, by omega⟩,
      fun j => hy.subset_ball ⟨s + j, by omega⟩⟩
  set ε := min ρ (1 / 4) with hε
  have hε0 : 0 < ε := lt_min hy.pos (by norm_num)
  have hε4 : ε ≤ 1 / 4 := min_le_right _ _
  let Y : Fin h → ℂ := fun j => ((1 / (1 - ε) : ℝ) : ℂ) * y j
  let b : Fin (2 * h) → Fin h := fun k => (loopBlock k).1
  have hden : 1 ≤ 1 / (1 - ε) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hje : ∀ j, leaning (e j) (e j) = 1 := fun j => by simp [e, leaning_exp]
  have hee : ∀ i j : Fin h, i ≠ j → κ₁ ≤ 1 - leaning (e j) (e i) := fun i j hij => by
    have hne : (s + i : ℕ) ≠ s + j := fun e' => hij (Fin.ext (by omega))
    have h1 := hgap (s + i) (by omega) (s + j) (by omega) hne (θ i) (by
      simp only [θ, sub_self, abs_zero]; positivity)
    simp only [θ, sub_self, Real.cos_zero] at h1
    simp only [e, leaning_exp]
    exact h1
  -- a point in the time of its handle leans to it
  have hwin : ∀ k t, Int.fract t ∈ Icc (handleKnot N (s + b k) 0) (handleKnot N (s + b k) 12) →
      1 / 2 * m k t ≤ leaning (e (b k)) (turningCurve φ m k t).2 ∧
        ∀ j, j ≠ b k → κ₁ * m k t ≤ leaning (e (b k) - e j) (turningCurve φ m k t).2 := by
    intro k t ht
    have hexp : Complex.exp ((2 * π * t : ℝ) * Complex.I) =
        Complex.exp ((2 * π * Int.fract t : ℝ) * Complex.I) := by
      rw [show (2 * π * t : ℝ) * Complex.I = (2 * π * Int.fract t : ℝ) * Complex.I +
        (⌊t⌋ : ℂ) * (2 * π * Complex.I) by
          conv_lhs => rw [← Int.fract_add_floor t]
          push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hθ : |2 * π * Int.fract t - θ (b k)| ≤ π / (3 * N) := by
      simp only [handleKnot] at ht
      push_cast at ht
      have h1 := (div_le_iff₀ hN).1 ht.1
      have h2 := (le_div_iff₀ hN).1 ht.2
      simp only [θ]
      rw [show 2 * π * Int.fract t - 2 * π * ((((s + (b k : ℕ) : ℕ) : ℝ) + 1 / 2) / N) =
        (2 * π / N) * (Int.fract t * N - ((s + (b k : ℕ) : ℕ) : ℝ) - 1 / 2) by field_simp; ring,
        show π / (3 * (N : ℝ)) = (2 * π / N) * (1 / 6) by field_simp; ring, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * π / (N : ℝ))]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (by positivity) <;> push_cast <;>
        linarith
    have hmk := (hm01 k t).1
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [turningCurve, hexp, leaning_real_mul, e, leaning_exp]
      have h3 : (1 : ℝ) / 2 ≤ cos (2 * π * Int.fract t - θ (b k)) := by
        rw [← cos_pi_div_three, ← cos_abs (2 * π * Int.fract t - θ (b k))]
        refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) (hθ.trans ?_)
        gcongr
        exact le_mul_of_one_le_right (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
      nlinarith
    · simp only [turningCurve, hexp, leaning_real_mul, e, leaning_sub, leaning_exp]
      have h4 := hgap (s + b k) (by omega) (s + j) (by omega)
        (fun e' => hj (Fin.ext (by omega))) _ hθ
      simp only [θ] at h4 ⊢
      nlinarith
  have hYn : ∀ j, ‖Y j‖ < 1 := fun j => by
    simp only [Y, hye, norm_mul, Complex.norm_real, e, Complex.norm_exp_ofReal_mul_I,
      Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hden), mul_one]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← mul_div_assoc, one_div_mul_eq_div,
      div_lt_one (by norm_num), div_lt_iff₀ (by linarith)]
    linarith
  have hAd : Pairwise fun i j : Fin h => Disjoint
      (handleArc (-(handleState δ h (restStrand i)).2))
      (handleArc (-(handleState δ h (restStrand j)).2)) := by
    intro i j hij
    have key : ∀ i j : Fin h, i < j → -(handleState δ h (restStrand j)).2 + 2 ≤
        -(handleState δ h (restStrand i)).2 := fun i j hlt => by
      rw [handleState_of_pos (δ := δ) (q := restStrand i) (Nat.succ_pos _),
        handleState_of_pos (δ := δ) (q := restStrand j) (Nat.succ_pos _)]
      simp [restStrand]
      have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hlt
      linarith
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact (disjoint_handleArc (two_le_depth j) (key _ _ hlt)).symm
    · exact disjoint_handleArc (two_le_depth i) (key _ _ hlt)
  have hYe : ∀ j, 0 < leaning (e j) (Y j) := fun j => by
    simp only [Y, hye, leaning_real_mul, hje, mul_one]; positivity
  have hYgap : ∀ i j, i ≠ j → κ ≤ leaning (e i - e j) (Y i) := fun i j hij => by
    simp only [Y, hye, leaning_real_mul, leaning_sub, hje]
    have h1 := hee i j hij
    have h2 : κ₁ * C ≤ κ₁ * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) hκ₁.le
    nlinarith [mul_le_mul_of_nonneg_right hden (hκ₁.le.trans h1)]
  have hlow : ∀ k t j, j ≠ b k → -κ < leaning (e (b k) - e j) (turningCurve φ m k t).2 :=
      fun k t j hj => by
    rcases (hcases k t).2 with hw | hw
    · linarith [(hwin k t hw).2 j hj, mul_pos hκ₁ (hm01 k t).1, mul_pos hκ₁ hC0]
    · have h1 := abs_leaning_le (e (b k) - e j) (turningCurve φ m k t).2
      have h2 : ‖e (b k) - e j‖ ≤ 2 := (norm_sub_le _ _).trans (by
        simp [e, Complex.norm_exp_ofReal_mul_I]; norm_num)
      have h3 : ‖(turningCurve φ m k t).2‖ = m k t := by
        simp [turningCurve, Complex.norm_exp_ofReal_mul_I, abs_of_pos (hm01 k t).1,
          -Complex.ofReal_mul]
      have h4 : m k t ≤ κ / 4 := hw.trans (by linarith [min_le_right (1 / 16 : ℝ) (κ / 2)])
      rw [h3] at h1
      have h5 := h1.trans (mul_le_mul_of_nonneg_left h2 (hm01 k t).1.le)
      linarith [(abs_le.1 h5).1, mul_pos hκ₁ hC0, (hm01 k t).1]
  have hcase : ∀ k t, Circle.exp (π * φ k t) ∈
        handleArc (-(handleState δ h (restStrand (b k))).2) ∨
      0 < leaning (e (b k)) (turningCurve φ m k t).2 ∧
        ∀ j, j ≠ b k → κ ≤ leaning (e (b k) - e j) (turningCurve φ m k t).2 := fun k t => by
    rcases (hcases k t).1 with ha | ⟨hw, hmc⟩
    · exact .inl ha
    · obtain ⟨h1, h2⟩ := hwin k t hw
      refine .inr ⟨lt_of_lt_of_le (by linarith [hC0.trans_le hmc]) h1, fun j hj => ?_⟩
      exact le_trans (mul_le_mul_of_nonneg_left hmc hκ₁.le) (h2 j hj)
  have hfin : ∀ k l : Fin (2 * h), b k = b l → k ≠ l →
      (loopBlock k).2 = 0 ∧ (loopBlock l).2 = 1 ∨ (loopBlock l).2 = 0 ∧ (loopBlock k).2 = 1 :=
    fun k l hb hkl => by
      rcases Fin.exists_fin_two.1 ⟨(loopBlock k).2, rfl⟩ with hk | hk <;>
        rcases Fin.exists_fin_two.1 ⟨(loopBlock l).2, rfl⟩ with hl | hl
      · exact absurd (injective_loopBlock h (Prod.ext hb (hk.trans hl.symm))) hkl
      · exact .inl ⟨hk, hl⟩
      · exact .inr ⟨hl, hk⟩
      · exact absurd (injective_loopBlock h (Prod.ext hb (hk.trans hl.symm))) hkl
  obtain ⟨ψ₁, hO₁, hψ₁⟩ := chartIsotopic_contraction (b := b) (Y := Y) (e := e)
    (A := fun j => handleArc (-(handleState δ h (restStrand j)).2)) (κ := κ) (v₁ := 1 - ε)
    hφ hφp hm hmp (fun k t => (hm01 k t).1) (fun k t => (hm01 k t).2) (by linarith) (by linarith)
    hYn hAd (fun j => one_notMem_handleArc _) hYe hYgap (mul_pos hκ₁ hC0) hlow hcase
    fun k l s' t hb hmst ⟨i, hi⟩ hφst => by
      subst hi
      rw [show m l (s' + i) = m l s' by simpa using (hmp l).int_mul i s'] at hmst
      rw [show φ l (s' + i) = φ l s' by simpa using (hφp l).int_mul i s'] at hφst
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hφst
      have hn' : φ k s' - φ l s' = 2 * n :=
        mul_left_cancel₀ pi_ne_zero (by linear_combination hn)
      by_contra hkl
      rcases hfin k l hb hkl with ⟨hk, hl⟩ | ⟨hl, hk⟩
      · exact hdiff k l hb hk hl s' 0 (by simp) (-n) (by push_cast; linarith) (by simp [hmst])
      · exact hdiff l k hb.symm hl hk s' 0 (by simp) n (by linarith) (by simp [hmst])
  obtain ⟨ψ₂, hO₂, hψ₂⟩ := chartIsotopic_clasped (c := loopBlock) hyh hε0 (min_le_left _ _)
    (injective_loopBlock h) hφ hφp hm hmp hm01 hτ hτ1 hdiff
  obtain ⟨ψ₃, hO₃, hψ₃⟩ := exists_isotopy_handlePattern y hyh hε0 (min_le_left _ _) loopBlock
    (injective_loopBlock h) hτ hτ1
  have e0 : contracted b φ m Y 0 = turningCurve φ m := by
    funext k t; simp [contracted, turningCurve]
  have e1 : contracted b φ m Y (1 - ε) = fun k t => (φ k t, y (b k) +
      (ε * m k t : ℝ) * Complex.exp ((2 * π * t : ℝ) * Complex.I)) := by
    funext k t
    have hne : (1 : ℂ) - (ε : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]; linarith
    simp only [contracted, turningCurve, Y, sub_sub_cancel, Prod.mk.injEq, true_and]
    push_cast
    field_simp
    ring
  refine (((hclos.map ψ₁).map ψ₂).map ψ₃).congr fun q => ?_
  cases q using Fin.cases with
  | zero => simp only [Fin.cons_zero, hO₁, hO₂, hO₃]
  | succ k =>
    simp only [Fin.cons_succ]
    rw [← e0, hψ₁ k, e1, hψ₂ k, hψ₃ k]
    rfl

end Canon

end
