import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Closure
import Canon.Other.Proofs.Lemmas.FiniteType.ClaspLinking
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.SnakeKnot
import Canon.Other.Proofs.Lemmas.Knot.DiffeoIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Closure.PlatRealisation
import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic

/-!
# The knot through the strands has the short-circuit diagram

Seen from the front the knot through the strands of a non-empty pure word crosses itself once for
each letter, in the middle of its layer, and it meets the crossings in the order of the passages
of the short-circuit closure. So the short-circuit diagram of the word represents it.

## Main results

* `Canon.BraidWord.Snake.represents_knot`: the short-circuit diagram represents the knot.
-/

noncomputable section

open Set Filter Function Real Topology
open scoped ContDiff

namespace Canon.BraidWord.Snake

open BraidGroup
open SnakeCurve (z)

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {k : ℕ} (w : BraidWord (2 * k + 1))

/-- The height of the crossing of a letter. -/
def crossingHeight (c : Fin w.length) : ℝ := 1 - ((c : ℕ) + 1 / 2) / w.length

theorem mul_one_sub_crossingHeight (c : Fin w.length) :
    (w.length : ℝ) * (1 - crossingHeight w c) = (c : ℕ) + 1 / 2 := by
  rw [crossingHeight, sub_sub_cancel, mul_div_cancel₀]
  exact Nat.cast_ne_zero.2 (List.length_pos_iff.2 (List.ne_nil_of_length_pos c.pos)).ne'

theorem crossingHeight_mem (c : Fin w.length) : crossingHeight w c ∈ Ioo (0 : ℝ) 1 := by
  have hc : ((c : ℕ) : ℝ) + 1 ≤ w.length := by exact_mod_cast c.isLt
  have h0 : (0 : ℝ) < w.length := by exact_mod_cast c.pos
  have h1 : ((c : ℕ) + 1 / 2 : ℝ) / w.length < 1 := by rw [div_lt_one h0]; linarith
  have h2 : (0 : ℝ) < ((c : ℕ) + 1 / 2) / w.length := by positivity
  constructor <;> rw [crossingHeight] <;> linarith

theorem crossingHeight_lt {c d : Fin w.length} (h : c < d) :
    crossingHeight w d < crossingHeight w c := by
  have h0 : (0 : ℝ) < w.length := by exact_mod_cast c.pos
  have : ((c : ℕ) : ℝ) < (d : ℕ) := by exact_mod_cast h
  simp only [crossingHeight]
  gcongr

/-- The time of a visit of a crossing. -/
def visitTime (v : Fin w.length × Bool) : ℝ :=
  (passTime (passageStrand w v) (crossingHeight w v.1) + 3 / 10) / (2 * k + 2)

theorem time_visitTime (v : Fin w.length × Bool) :
    time k (visitTime w v) = passTime (passageStrand w v) (crossingHeight w v.1) :=
  exists_time_eq (passTime_mem _ (Ioo_subset_Icc_self (crossingHeight_mem w v.1)))

theorem visitTime_mem (v : Fin w.length × Bool) : visitTime w v ∈ Ico (0 : ℝ) 1 := by
  have h := passTime_mem (passageStrand w v) (Ioo_subset_Icc_self (crossingHeight_mem w v.1))
  exact ⟨div_nonneg (by linarith [h.1]) (by positivity),
    (div_lt_one (by positivity)).2 (by linarith [h.2])⟩

theorem passageStrand_eq (c : Fin w.length) (b : Bool) :
    passageStrand w (c, b) = if b then frontStrand w c else backStrand w c := by
  have h : ∀ p, (posAbove w c).symm p = toPerm (ofWord (w.take c)) p := fun p => by
    simp [posAbove, Layer.bottom_ofWord, ← Equiv.Perm.inv_def]
  cases b <;> simp only [passageStrand, frontStrand, backStrand, h, Bool.false_eq_true, if_false,
    if_true] <;> cases (w.get c).2 <;> simp

theorem pairwise_strandPassages {n : ℕ} : ∀ (w : BraidWord n) (p : Fin n),
    (strandPassages w p).Pairwise fun a b => a.1 < b.1
  | [], _ => List.Pairwise.nil
  | l :: w, p => by
    have hm : ((strandPassages w (Equiv.swap (left l.1) (right l.1) p)).map
        (Prod.map Fin.succ id)).Pairwise fun a b => a.1 < b.1 :=
      List.pairwise_map.2 ((pairwise_strandPassages w _).imp fun h => Fin.succ_lt_succ_iff.2 h)
    rw [strandPassages]
    split_ifs <;> first
      | exact hm
      | refine List.pairwise_cons.2 ⟨fun y hy => ?_, hm⟩
        obtain ⟨y', -, rfl⟩ := List.mem_map.1 hy
        exact Fin.succ_pos _

theorem arcsin_crossingHeight_lt {c d : Fin w.length} (h : c < d) :
    arcsin ((1 / 2 - crossingHeight w c) / 2) < arcsin ((1 / 2 - crossingHeight w d) / 2) := by
  have hc := crossingHeight_mem w c
  have hd := crossingHeight_mem w d
  have := crossingHeight_lt w h
  exact arcsin_lt_arcsin (by linarith [hc.2]) (by linarith) (by linarith [hd.1])

/-- The visits come in the order of the passages of the closure. -/
theorem pairwise_closurePassages :
    (closurePassages w).Pairwise fun a b => visitTime w a < visitTime w b := by
  have hdiv : ∀ a b : Fin w.length × Bool,
      passTime (passageStrand w a) (crossingHeight w a.1) <
        passTime (passageStrand w b) (crossingHeight w b.1) → visitTime w a < visitTime w b :=
    fun a b h => div_lt_div_of_pos_right (by linarith) (by positivity)
  refine List.Pairwise.imp (hdiv _ _) ?_
  rw [closurePassages, List.pairwise_flatten]
  refine ⟨fun l hl => ?_, List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp ?_)⟩
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hl
    have hp : ∀ v ∈ strandPassages w p, passageStrand w v = p := fun v hv =>
      ((mem_strandPassages_iff w v p).1 hv).symm
    split_ifs with he
    · refine (pairwise_strandPassages w p).imp_of_mem fun {a b} ha hb h => ?_
      rw [hp a ha, hp b hb, passTime, passTime, he.neg_one_pow, one_mul, one_mul]
      linarith [div_lt_div_of_pos_right (arcsin_crossingHeight_lt w h) pi_pos]
    · refine List.pairwise_reverse.2 ((pairwise_strandPassages w p).imp_of_mem
        fun {a b} ha hb h => ?_)
      rw [hp a ha, hp b hb, passTime, passTime,
        (Nat.not_even_iff_odd.1 he).neg_one_pow, neg_one_mul, neg_one_mul, neg_div, neg_div]
      linarith [div_lt_div_of_pos_right (arcsin_crossingHeight_lt w h) pi_pos]
  · intro p q hpq a ha b hb
    have mem : ∀ (j : Fin (2 * k + 1)) (v : Fin w.length × Bool),
        v ∈ (if Even (j : ℕ) then strandPassages w j else (strandPassages w j).reverse) →
          passageStrand w v = j := fun j v h => by
      split_ifs at h <;> exact ((mem_strandPassages_iff w v j).1 (by simpa using h)).symm
    rw [mem _ _ ha, mem _ _ hb]
    have h₁ := abs_lt.1 (abs_passTime_sub_lt p (Ioo_subset_Icc_self (crossingHeight_mem w a.1)))
    have h₂ := abs_lt.1 (abs_passTime_sub_lt q (Ioo_subset_Icc_self (crossingHeight_mem w b.1)))
    have : ((p : ℕ) : ℝ) + 1 ≤ (q : ℕ) := by exact_mod_cast hpq
    linarith

variable (hw : toPerm (ofWord w) = 1)
include hw

omit hw in
theorem z_visit (v : Fin w.length × Bool) :
    z k (time k (visitTime w v)) = crossingHeight w v.1 := by
  rw [time_visitTime, z_passTime _ (Ioo_subset_Icc_self (crossingHeight_mem w v.1))]

omit hw in
theorem near_pass (v : Fin w.length × Bool) :
    |time k (visitTime w v) - ((passageStrand w v : ℕ) + 1 / 2)| < 1 / 4 := by
  rw [time_visitTime]
  exact abs_passTime_sub_lt _ (Ioo_subset_Icc_self (crossingHeight_mem w v.1))

omit hw in
theorem loop_visit (v : Fin w.length × Bool) :
    loop w (visitTime w v) = strand w (passageStrand w v) (crossingHeight w v.1) := by
  rw [loop, point_pass w (near_pass w v).le, z_visit w v]

omit hw in
/-- The height on a pass changes in the sense of the pass. -/
theorem hasDerivAt_z_pass {p : ℕ} {T : ℝ} (h : |T - (p + 1 / 2)| < 1 / 4) :
    HasDerivAt (z k) (-(2 * π * (-1) ^ p * cos (π * (T - (p + 1 / 2))))) T := by
  have hev : z k =ᶠ[𝓝 T] fun S => 1 / 2 - 2 * (-1) ^ p * sin (π * (S - (p + 1 / 2))) := by
    have hc : ContinuousAt (fun S : ℝ => |S - (p + 1 / 2)|) T := by fun_prop
    filter_upwards [hc.eventually (gt_mem_nhds h)] with S hS
    have := SnakeCurve.z_pass (k := k) (j := p) (u := S - (p + 1 / 2)) hS.le
    rwa [add_sub_cancel] at this
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  refine ((((((hasDerivAt_id T).sub_const _).const_mul π).sin).const_mul
    (2 * (-1 : ℝ) ^ p)).const_sub (1 / 2)).congr_deriv ?_
  simp
  ring

/-- The velocity of the shadow at a crossing. -/
theorem deriv_shadow_visit (v : Fin w.length × Bool) {d : ℝ}
    (hd : HasDerivAt (strandX w (passageStrand w v)) d ((v.1 : ℕ) + 1 / 2)) :
    let s := -(2 * π * (-1) ^ (passageStrand w v : ℕ) *
      cos (π * (time k (visitTime w v) - ((passageStrand w v : ℕ) + 1 / 2))))
    deriv (loop w) (visitTime w v) 0 = (2 * k + 2) * (d * -(w.length * s)) ∧
      deriv (loop w) (visitTime w v) 2 = (2 * k + 2) * s := by
  intro s
  set T := time k (visitTime w v) with hT
  have hz : HasDerivAt (z k) s T := hasDerivAt_z_pass (near_pass w v)
  have h0 : deriv (point w) T 0 = d * -(w.length * s) := by
    have hev : (fun S => point w S 0) =ᶠ[𝓝 T]
        fun S => strandX w (passageStrand w v) (w.length * (1 - z k S)) := by
      have hc : ContinuousAt (fun S : ℝ => |S - ((passageStrand w v : ℕ) + 1 / 2)|) T := by fun_prop
      filter_upwards [hc.eventually (gt_mem_nhds (near_pass w v))] with S hS
      rw [point_pass w hS.le]
      simp [strand]
    have hc := hd.comp_of_eq T ((hz.const_sub 1).const_mul (w.length : ℝ))
      (by rw [z_visit w v, mul_one_sub_crossingHeight])
    rw [← ((hasDerivAt_point w hw T 0).congr_of_eventuallyEq hev.symm).deriv]
    exact hc.deriv.trans (by ring)
  rw [deriv_loop w hw, ← hT]
  exact ⟨by simp [h0], by simp [deriv_point_two w hw, hz.deriv]⟩

/-- Two times of one period with one shadow are the visits of one crossing. -/
theorem eq_visits {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (h₀ : loop w s 0 = loop w t 0) (h₂ : loop w s 2 = loop w t 2) :
    s = t ∨ ∃ c b, s = visitTime w (c, b) ∧ t = visitTime w (c, !b) := by
  have hpos : (0 : ℝ) < 2 * k + 2 := by positivity
  have back : ∀ r ∈ Ico (0 : ℝ) 1, ∀ T, time k r = T → r = (T + 3 / 10) / (2 * k + 2) := by
    rintro r hr T rfl
    rw [time, Int.fract_eq_self.2 hr, eq_div_iff hpos.ne']
    ring
  have same : time k s = time k t → s = t := fun e =>
    (back s hs _ rfl).trans ((back t ht _ e.symm).symm)
  have hz : z k (time k s) = z k (time k t) := by rw [← point_two w, ← point_two w]; exact h₂
  have outside : ∀ T : ℝ, -3 / 10 ≤ T → T < 2 * k + 2 - 3 / 10 → point w T ∉ box (2 * k + 1) →
      z k T ∈ Icc (0 : ℝ) 1 → SnakeCurve.x k T = -1 := fun T a b hn hm => by
    obtain ⟨j, hj, hT⟩ := SnakeCurve.mem_pass_of_z_mem a b hm
    rcases lt_or_ge j (2 * k + 1) with hlt | hge
    · exact absurd (point_pass w (p := ⟨j, hlt⟩) hT.le ▸ strand_mem w ⟨j, hlt⟩ hm) hn
    · obtain rfl : j = 2 * k + 1 := le_antisymm hj hge
      rw [abs_lt] at hT
      push_cast at hT
      exact SnakeCurve.x_right (by linarith)
  simp only [loop] at h₀
  rcases point_cases w hw (time_mem k s).1 (time_mem k s).2 with
      ⟨p, hp, hzs, es⟩ | ⟨es, ns, -⟩ <;>
    rcases point_cases w hw (time_mem k t).1 (time_mem k t).2 with
      ⟨q, hq, hzt, et⟩ | ⟨et, nt, -⟩
  · rcases eq_or_ne p q with rfl | hne
    · exact Or.inl (same (eq_of_pass hp.le hq.le hz))
    rw [es, et, ← hz] at h₀
    have hx : strandX w p (w.length * (1 - z k (time k s))) =
        strandX w q (w.length * (1 - z k (time k s))) := by simpa [strand] using h₀
    obtain ⟨c, hc, hpq⟩ := strandX_eq_imp w hne hx
    have hzc : z k (time k s) = crossingHeight w c := by
      have := mul_one_sub_crossingHeight w c
      have h0 : (0 : ℝ) < w.length := by exact_mod_cast c.pos
      linarith [mul_left_cancel₀ h0.ne' (hc.trans this.symm)]
    have hmem := Ioo_subset_Icc_self (crossingHeight_mem w c)
    have find : ∀ {r : ℝ} {a : Fin (2 * k + 1)}, r ∈ Ico (0 : ℝ) 1 →
        |time k r - ((a : ℕ) + 1 / 2)| < 1 / 4 → z k (time k r) = crossingHeight w c →
        ∀ b, a = passageStrand w (c, b) → r = visitTime w (c, b) := by
      rintro r a hr hne' hzr b rfl
      exact back r hr _ (eq_of_pass hne'.le (abs_passTime_sub_lt _ hmem).le
        (hzr.trans (z_passTime _ hmem).symm))
    refine Or.inr ?_
    rcases hpq with ⟨hp', hq'⟩ | ⟨hp', hq'⟩
    · exact ⟨c, true, find hs hp hzc _ (by rw [hp', passageStrand_eq]; rfl),
        find ht hq (hz ▸ hzc) _ (by rw [hq', passageStrand_eq]; rfl)⟩
    · exact ⟨c, false, find hs hp hzc _ (by rw [hp', passageStrand_eq]; rfl),
        find ht hq (hz ▸ hzc) _ (by rw [hq', passageStrand_eq]; rfl)⟩
  · exfalso
    have hb := (es ▸ strand_mem w p hzs : point w (time k s) ∈ box _).1.1
    rw [h₀, et] at hb
    simp [outside _ (time_mem k t).1 (time_mem k t).2 nt (hz ▸ hzs)] at hb
    linarith
  · exfalso
    have hb := (et ▸ strand_mem w q hzt : point w (time k t) ∈ box _).1.1
    rw [← h₀, es] at hb
    simp [outside _ (time_mem k s).1 (time_mem k s).2 ns (hz ▸ hzt)] at hb
    linarith
  · rw [es, et] at h₀
    exact Or.inl (same (SnakeCurve.eq_of_eq (time_mem k s).1 (time_mem k s).2 (time_mem k t).1
      (time_mem k t).2 (by simpa using h₀) hz))

omit hw in
theorem det_quarterTurn : (quarterTurn : V →L[ℝ] V).det = 1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, quarterTurn_apply, EuclideanSpace.basisFun_apply]

/-- The knot with its front turned up. -/
def turnedKnot : Knot :=
  Knot.ofCurve (fun t => quarterTurn (loop w t))
    (quarterTurn.contDiff.comp (contDiff_loop w hw))
    (fun t => congrArg quarterTurn (periodic_loop w t))
    (fun t h => by
      have hd := (quarterTurn.hasFDerivAt.comp_hasDerivAt t
        ((contDiff_loop w hw).differentiable (by simp) t).hasDerivAt).deriv
      refine deriv_loop_ne_zero w hw t ?_
      have h' : quarterTurn (deriv (loop w) t) = 0 := hd.symm.trans h
      have e := fun j => congrArg (fun v : V => v j) h'
      ext j
      fin_cases j
      · simpa [quarterTurn_apply] using e 0
      · simpa [quarterTurn_apply] using e 2
      · simpa [quarterTurn_apply] using e 1)
    (fun s t h => coe_eq_of_loop_eq w hw s t (by
      have e := fun j => congrArg (fun v : V => v j) h
      ext j
      fin_cases j
      · simpa [quarterTurn_apply] using e 0
      · simpa [quarterTurn_apply] using e 2
      · simpa [quarterTurn_apply] using e 1))

/-- Turning the knot is an isotopy. -/
theorem isIsotopic_turnedKnot : (knot w hw).1.IsIsotopic (turnedKnot w hw).1 := by
  refine Link.isIsotopic_of_diffeomorphism (Φ := quarterTurn)
    (Ψ := fun v => !₂[v 0, -v 2, v 1]) quarterTurn.contDiff ?_ (fun v => ?_) (fun v => ?_) ?_
    (Equiv.refl _) (fun _ => CircleReparam.id) fun i t => rfl
  · refine contDiff_euclidean.2 fun j => ?_
    have hc := fun j => contDiff_euclidean.1 (contDiff_id (E := V) (𝕜 := ℝ) (n := ∞)) j
    fin_cases j <;> simp
    exacts [hc 0, (hc 2).neg, hc 1]
  · ext j; fin_cases j <;> simp [quarterTurn_apply]
  · ext j; fin_cases j <;> simp [quarterTurn_apply]
  · rw [quarterTurn.fderiv, det_quarterTurn]
    exact one_pos

omit hw in
/-- At a crossing the two visits are at one point of the shadow, the first one in front. -/
theorem meet_visit (c : Fin w.length) :
    loop w (visitTime w (c, true)) 0 = loop w (visitTime w (c, false)) 0 ∧
      loop w (visitTime w (c, true)) 2 = loop w (visitTime w (c, false)) 2 ∧
      loop w (visitTime w (c, true)) 1 < loop w (visitTime w (c, false)) 1 := by
  simp only [loop_visit w, passageStrand_eq]
  simp [strand]
  erw [mul_one_sub_crossingHeight w c]
  exact ⟨(strand_middle w c).1, (strand_middle w c).2.1⟩

/-- The sign of a crossing of the shadow is that of the closure. -/
theorem sign_visit (c : Fin w.length) :
    0 < (if closureSign w c then (1 : ℝ) else -1) * Link.planeCross
      (deriv (loop w) (visitTime w (c, true)) 0, deriv (loop w) (visitTime w (c, true)) 2)
      (deriv (loop w) (visitTime w (c, false)) 0, deriv (loop w) (visitTime w (c, false)) 2) := by
  obtain ⟨hf, hb⟩ := hasDerivAt_strandX_middle w c
  have h₁ := deriv_shadow_visit w hw (c, true) (by rw [passageStrand_eq]; exact hf)
  have h₂ := deriv_shadow_visit w hw (c, false) (by rw [passageStrand_eq]; exact hb)
  simp only [Link.planeCross, h₁.1, h₁.2, h₂.1, h₂.2]
  have cpos : ∀ v, 0 < cos (π * (time k (visitTime w v) - ((passageStrand w v : ℕ) + 1 / 2))) :=
    fun v => cos_pos_of_mem_Ioo
      ⟨by nlinarith [abs_lt.1 (near_pass w v), pi_pos],
        by nlinarith [abs_lt.1 (near_pass w v), pi_pos]⟩
  rw [closureSign_eq]
  set u := (passageStrand w (c, true) : ℕ)
  set l := (passageStrand w (c, false) : ℕ)
  set a := cos (π * (time k (visitTime w (c, true)) - (u + 1 / 2)))
  set b := cos (π * (time k (visitTime w (c, false)) - (l + 1 / 2)))
  have hP : (0 : ℝ) < (2 * k + 2) ^ 2 * w.length * (π ^ 2 * a * b) := by
    have := cpos (c, true)
    have := cpos (c, false)
    have : (0 : ℝ) < w.length := by exact_mod_cast c.pos
    positivity
  rcases Nat.even_or_odd (u + l) with he | he
  · have hpow : (-1 : ℝ) ^ u * (-1) ^ l = 1 := by rw [← pow_add, he.neg_one_pow]
    cases hl : (w.get c).2 <;> simp [he] <;> nlinarith [hP, hpow]
  · have hpow : (-1 : ℝ) ^ u * (-1) ^ l = -1 := by rw [← pow_add, he.neg_one_pow]
    cases hl : (w.get c).2 <;> simp [Nat.not_even_iff_odd.2 he] <;> nlinarith [hP, hpow]

/-- The short-circuit diagram of a non-empty word is the projection of the turned knot. -/
theorem isProjectionOf_turnedKnot (hne : w ≠ []) :
    (knotShortCircuitDiagram w).IsProjectionOf (turnedKnot w hw).1 := by
  have hlen : w.length ≠ 0 := fun h => hne (List.length_eq_zero_iff.1 h)
  obtain ⟨m, hm⟩ : ∃ m, (closurePassages w).length = m + 1 := by
    refine ⟨_, (Nat.succ_pred_eq_of_pos ?_).symm⟩
    exact List.length_pos_iff_exists_mem.2
      ⟨(⟨0, Nat.pos_of_ne_zero hlen⟩, true), mem_closurePassages w _⟩
  let e : Fin (m + 1) ≃ Fin w.length × Bool := (finCongr hm.symm).trans
    (List.Nodup.getEquivOfForallMemList _ (nodup_closurePassages w) (mem_closurePassages w))
  have key : ∀ v : Fin w.length × Bool, visitTime w (e (e.symm v)) = visitTime w v := fun v => by
    rw [e.apply_symm_apply]
  let γ : ℝ → ℝ × ℝ := fun t => (loop w t 0, loop w t 2)
  have hγ : ∀ t, HasDerivAt γ (deriv (loop w) t 0, deriv (loop w) t 2) t := fun t => by
    have hd := ((contDiff_loop w hw).differentiable (by simp) t).hasDerivAt
    exact ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.comp_hasDerivAt t hd).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt.comp_hasDerivAt t hd)
  refine LinkDiagram.isProjectionOf_of_shadow (if_neg hlen) (turnedKnot w hw) (γ := γ)
    (fun i => funext fun t => ?_) (fun t => ?_) (m := m) (fun i => visitTime w (e i))
    (fun i j hij => ?_) (fun i => visitTime_mem w _) e.symm (fun v => ?_) (fun c => ?_)
    (fun s hs t ht h => ?_) (fun c => ?_) (fun c => ?_)
  · rw [Link.shadow, Knot.curve_apply]
    simp [γ, turnedKnot, Knot.curve, Knot.ofCurve, quarterTurn_apply]
  · rw [(hγ t).deriv, deriv_loop w hw]
    intro h
    simp only [PiLp.smul_apply, smul_eq_mul, Prod.mk_eq_zero, mul_eq_zero] at h
    rcases deriv_point_zero_or_two w hw (time_mem k t).1 (time_mem k t).2 with h' | h'
    · exact h' (h.1.resolve_left (by positivity))
    · exact h' (h.2.resolve_left (by positivity))
  · exact List.pairwise_iff_getElem.1 (pairwise_closurePassages w) i j (by omega) (by omega) hij
  · -- the edges follow the passages
    refine ((closureGauss w).edgeFun_outEnd v).trans ?_
    set i := e.symm v with hi
    have hv : v = e i := (e.apply_symm_apply v).symm
    have hnext : (closurePassages w).formPerm v = e (i + 1) := by
      rw [hv]
      show (closurePassages w).formPerm ((closurePassages w)[(i : ℕ)]'(by omega)) =
        (closurePassages w)[((i + 1 : Fin (m + 1)) : ℕ)]'(hm.symm ▸ (i + 1).isLt)
      rw [List.formPerm_apply_getElem _ (nodup_closurePassages w)]
      congr 1
      rw [hm, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    show (closureGauss w).inEnd ((closurePassages w).formPerm v) = _
    rw [hnext]
    rfl
  · obtain ⟨h₀, h₂, -⟩ := meet_visit w c
    exact (congrArg γ (key (c, true))).trans
      ((Prod.ext h₀ h₂).trans (congrArg γ (key (c, false))).symm)
  · rcases eq_visits w hw hs ht (congrArg Prod.fst h) (congrArg Prod.snd h) with
      h' | ⟨c, b, h₁, h₂⟩
    · exact Or.inl h'
    · exact Or.inr ⟨c, b, h₁.trans (key _).symm, h₂.trans (key _).symm⟩
  · have h := sign_visit w hw c
    rw [← (hγ _).deriv, ← (hγ _).deriv, ← key (c, true), ← key (c, false)] at h
    exact h
  · have h := (meet_visit w c).2.2
    rw [← key (c, true), ← key (c, false)] at h
    have e2 : ∀ v : V, quarterTurn v 2 = -v 1 := fun v => by simp [quarterTurn_apply]
    show quarterTurn (loop w _) 2 < quarterTurn (loop w _) 2
    rw [e2, e2]
    exact neg_lt_neg h

/-- The short-circuit diagram of a non-empty word represents the knot through the strands. -/
theorem represents_knot (hne : w ≠ []) :
    (knotShortCircuitDiagram w).Represents (knot w hw).1 :=
  ⟨_, isIsotopic_turnedKnot w hw, isProjectionOf_turnedKnot w hw hne⟩

end Canon.BraidWord.Snake
