import Canon.Lemmas.StableHomotopy.SignThom.Basic
import Canon.Lemmas.StableHomotopy.LevelwiseEquivalence
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Thom spaces of the tangent bundles of the spheres and the round spheres

The tangent space of `S^n` at a point and the line through the point span `ℝ^{n+1}`, so that a
tangent vector and a number give a vector of `ℝ^{n+1}`.  This is a map from the smash product of
`Thom(S^n; TS^n)` with a circle to the sphere `S^{n+1}`; the tangent space of `S^{n+1}` at a point
gives a map back, and the two composites are the structure maps up to homotopy.

## Main definitions

* `GSpectrum.SignThom.RoundSphere n`: the sphere `S^{n+1}`, as `ℝ^{n+1}` with the vectors of
  Euclidean norm at least one collapsed; `GSpectrum.SignThom.roundSpectrum`: their spectrum.
* `GSpectrum.SignThom.eval n`: the map `((y, v), t) ↦ v + (2 t - 1) y`.
* `GSpectrum.SignThom.back n`: the map `S^{n+1} → Thom(S^{n+1}; TS^{n+1})`.
-/

open CategoryTheory Matrix SequentialSpectrum GenLoop
open scoped unitInterval Topology

noncomputable section

namespace GSpectrum.SignThom

variable {n : ℕ}

/-! ### The round spheres -/

/-- The sphere of dimension `n + 1`: the space `ℝ^{n+1}` with the vectors of Euclidean norm at least
one collapsed to a point. -/
def RoundSphere (n : ℕ) : Type :=
  Quot fun v w : Fin (n + 1) → ℝ => 1 ≤ v ⬝ᵥ v ∧ 1 ≤ w ⬝ᵥ w

instance (n : ℕ) : TopologicalSpace (RoundSphere n) := instTopologicalSpaceQuot

/-- The class of a vector. -/
def round (w : Fin (n + 1) → ℝ) : RoundSphere n := Quot.mk _ w

theorem continuous_round : Continuous (round : (Fin (n + 1) → ℝ) → RoundSphere n) :=
  continuous_quot_mk

theorem round_eq_round {v w : Fin (n + 1) → ℝ} (hv : 1 ≤ v ⬝ᵥ v) (hw : 1 ≤ w ⬝ᵥ w) :
    round v = round w :=
  Quot.sound ⟨hv, hw⟩

theorem zero_le_dotProduct_self (w : Fin n → ℝ) : 0 ≤ w ⬝ᵥ w :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem one_le_one_dotProduct : 1 ≤ (1 : Fin (n + 1) → ℝ) ⬝ᵥ 1 := by
  simp only [one_dotProduct_one, Fintype.card_fin]
  norm_cast
  exact Nat.succ_le_succ (Nat.zero_le n)

/-- The vector of the first coordinate has norm one. -/
theorem one_le_cons {a : ℝ} {w : Fin n → ℝ} (h : 1 ≤ a ^ 2 ∨ 1 ≤ w ⬝ᵥ w) :
    1 ≤ vecCons a w ⬝ᵥ vecCons a w := by
  have h1 := zero_le_dotProduct_self w
  rw [cons_dotProduct_cons]
  rcases h with h | h <;> nlinarith [sq_nonneg a]

theorem one_le_sq_of_mem {t : I} (ht : t = 0 ∨ t = 1) : 1 ≤ (2 * (t : ℝ) - 1) ^ 2 := by
  rcases ht with rfl | rfl <;> norm_num

/-- The spectrum of the round spheres `S^{n+1}`, with the new coordinate `2 t - 1` in front. -/
def roundSpectrum : SequentialSpectrum.{0} where
  space := RoundSphere
  base _ := round 1
  structMap n :=
    { toFun := fun p => Quot.lift (fun w => round (vecCons (2 * (p.1 : ℝ) - 1) w))
        (fun _ _ h => round_eq_round (one_le_cons (Or.inr h.1)) (one_le_cons (Or.inr h.2))) p.2
      continuous_toFun := isQuotientMap_quot_mk.continuous_lift_prod_right
        (continuous_round.comp (Continuous.matrixVecCons (by fun_prop) continuous_snd)) }
  structMap_zero _ := Quot.ind fun _ => round_eq_round
    (one_le_cons (Or.inl (one_le_sq_of_mem (Or.inl rfl)))) one_le_one_dotProduct
  structMap_one _ := Quot.ind fun _ => round_eq_round
    (one_le_cons (Or.inl (one_le_sq_of_mem (Or.inr rfl)))) one_le_one_dotProduct
  structMap_base _ _ := round_eq_round (one_le_cons (Or.inr one_le_one_dotProduct))
    one_le_one_dotProduct

/-! ### Large vectors -/

/-- The retraction onto the unit ball of the supremum norm. -/
def retract (v : Fin n → ℝ) : Fin n → ℝ := (max 1 ‖v‖)⁻¹ • v

theorem continuous_retract : Continuous (retract : (Fin n → ℝ) → Fin n → ℝ) :=
  ((continuous_const.max continuous_norm).inv₀ fun _ =>
    (lt_max_of_lt_left one_pos).ne').smul continuous_id

theorem retract_eq_self {v : Fin n → ℝ} (h : ‖v‖ ≤ 1) : retract v = v := by
  rw [retract, max_eq_left h, inv_one, one_smul]

theorem norm_retract_le (v : Fin n → ℝ) : ‖retract v‖ ≤ 1 := by
  have h : 0 < max 1 ‖v‖ := lt_max_of_lt_left one_pos
  rw [retract, norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_one₀ h]
  exact le_max_right _ _

theorem norm_retract_eq {v : Fin n → ℝ} (h : 1 ≤ ‖v‖) : ‖retract v‖ = 1 := by
  have h' : 0 < ‖v‖ := one_pos.trans_le h
  rw [retract, max_eq_right h, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h'.ne']

theorem exists_abs_eq_one {v : Fin n → ℝ} (h : ‖v‖ = 1) : ∃ i, |v i| = 1 := by
  by_contra! hv
  refine h.not_lt ((pi_norm_lt_iff one_pos).2 fun i => lt_of_le_of_ne ?_ (hv i))
  exact (norm_le_pi_norm v i).trans h.le

/-- The supremum norm is at most the Euclidean norm. -/
theorem one_le_dotProduct_of_norm {v : Fin n → ℝ} (h : 1 ≤ ‖v‖) : 1 ≤ v ⬝ᵥ v := by
  by_contra! hv
  refine h.not_gt ((pi_norm_lt_iff one_pos).2 fun i => ?_)
  rw [Real.norm_eq_abs, ← sq_lt_one_iff_abs_lt_one, sq]
  exact (Finset.single_le_sum (f := fun i => v i * v i) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)).trans_lt hv

/-- The Euclidean norm is at most a multiple of the supremum norm. -/
theorem one_le_norm_smul {v : Fin n → ℝ} (h : 1 ≤ v ⬝ᵥ v) {c : ℝ} (hc : n ≤ c) : 1 ≤ ‖c • v‖ := by
  have hv : v ⬝ᵥ v ≤ n * ‖v‖ ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ (‖v‖ ^ 2) fun i _ => ?_).trans_eq (by simp)
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v i) 2
  have hn : (1 : ℝ) ≤ n := by
    rcases n with _ | n
    · simp at h
      linarith
    · norm_cast
      exact Nat.succ_le_succ (Nat.zero_le n)
  rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  by_contra! hlt
  have h0 := norm_nonneg v
  nlinarith [mul_nonneg h0 h0]

theorem one_le_dotProduct_retract {v : Fin n → ℝ} (h : 1 ≤ v ⬝ᵥ v) :
    1 ≤ retract v ⬝ᵥ retract v := by
  rcases le_total ‖v‖ 1 with hv | hv
  · rwa [retract_eq_self hv]
  · exact one_le_dotProduct_of_norm (norm_retract_eq hv).ge

theorem norm_cons_zero (v : Fin n → ℝ) : ‖(vecCons 0 v : Fin (n + 1) → ℝ)‖ = ‖v‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 (Fin.cases ?_ fun i => ?_))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
  · simpa using norm_le_pi_norm (vecCons 0 v : Fin (n + 1) → ℝ) i.succ
  · simp
  · simpa using norm_le_pi_norm v i

theorem retract_cons_zero (v : Fin n → ℝ) :
    retract (vecCons 0 v : Fin (n + 1) → ℝ) = vecCons 0 (retract v) := by
  rw [retract, norm_cons_zero, smul_cons, smul_zero, retract]

/-- The tangent bundle of the sphere `S^n`. -/
def Tangent (n : ℕ) : Type :=
  {q : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) // q.1 ⬝ᵥ q.1 = 1 ∧ q.1 ⬝ᵥ q.2 = 0}

instance (n : ℕ) : TopologicalSpace (Tangent n) := instTopologicalSpaceSubtype

/-- The collapse of the tangent bundle of `S^n` onto its Thom space, which sends the vectors of
norm at least one to infinity. -/
def collapse (q : Tangent n) : Space n :=
  mk ⟨(q.1.1, retract q.1.2), q.2.1, by simp [retract, q.2.2],
    fun i => (norm_le_pi_norm (retract q.1.2) i).trans (norm_retract_le _)⟩

theorem continuous_collapse : Continuous (collapse : Tangent n → Space n) := by
  have h : Continuous fun q : Tangent n => q.1 := continuous_subtype_val
  exact continuous_mk.comp (Continuous.subtype_mk
    (h.fst.prodMk (continuous_retract.comp h.snd)) _)

theorem collapse_eq_base {q : Tangent n} (h : 1 ≤ ‖q.1.2‖) : collapse q = base :=
  mk_eq_base (exists_abs_eq_one (norm_retract_eq h))

theorem collapse_eq_mk (q : Disc n) : collapse ⟨q.1, q.2.1, q.2.2.1⟩ = mk q :=
  congrArg mk (Subtype.ext (Prod.ext rfl (retract_eq_self
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 q.2.2.2))))

/-! ### The comparison -/

/-- The squared norm of a vector of the form `v + a y`, where `v` is tangent at `y`. -/
theorem dotProduct_add_smul (q : Disc n) (a : ℝ) :
    (q.1.2 + a • q.1.1) ⬝ᵥ (q.1.2 + a • q.1.1) = q.1.2 ⬝ᵥ q.1.2 + a ^ 2 := by
  have h : q.1.2 ⬝ᵥ q.1.1 = 0 := (dotProduct_comm _ _).trans q.2.2.1
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, q.2.1, q.2.2.1, h,
    smul_eq_mul]
  ring

theorem one_le_norm_of_exists {v : Fin n → ℝ} (h : ∃ i, |v i| = 1) : 1 ≤ ‖v‖ := by
  obtain ⟨i, hi⟩ := h
  exact hi.ge.trans (norm_le_pi_norm v i)

/-- The map `Thom(S^n; TS^n) ∧ S^σ → S^{n+1}` that splits a vector of `ℝ^{n+1}` along a line:
`((y, v), t)` goes to `v + (2 t - 1) y`. -/
def eval (n : ℕ) : C(I × Space n, RoundSphere n) where
  toFun p := lift (fun q => round (q.1.2 + (2 * (p.1 : ℝ) - 1) • q.1.1)) (round 1)
    (fun q hq => round_eq_round (by
      rw [dotProduct_add_smul]
      exact (one_le_dotProduct_of_norm (one_le_norm_of_exists hq)).trans
        (le_add_of_nonneg_right (sq_nonneg _))) one_le_one_dotProduct) p.2
  continuous_toFun := continuous_of_comp_mk (by
    have h : Continuous fun p : I × Disc n => p.2.1 := continuous_subtype_val.comp continuous_snd
    exact continuous_round.comp (h.snd.add ((by fun_prop :
      Continuous fun p : I × Disc n => 2 * (p.1 : ℝ) - 1).smul h.fst))) continuous_const

theorem eval_mk (t : I) (q : Disc n) :
    eval n (t, mk q) = round (q.1.2 + (2 * (t : ℝ) - 1) • q.1.1) := rfl

theorem eval_collar (n : ℕ) : ∀ p ∈ collar base, eval n p = round 1 := by
  rintro ⟨t, z⟩ hp
  induction z using SignThom.induction with
  | hb => rfl
  | hq q =>
    rcases hp with h | h | h
    · refine round_eq_round ?_ one_le_one_dotProduct
      rw [dotProduct_add_smul]
      exact (one_le_sq_of_mem (Or.inl h)).trans (le_add_of_nonneg_left (zero_le_dotProduct_self _))
    · refine round_eq_round ?_ one_le_one_dotProduct
      rw [dotProduct_add_smul]
      exact (one_le_sq_of_mem (Or.inr h)).trans (le_add_of_nonneg_left (zero_le_dotProduct_self _))
    · exact congrArg (fun z => eval n (t, z)) h

theorem eval_structMap (s t : I) (z : Space n) :
    eval (n + 1) (t, structMap n (s, z)) = roundSpectrum.structMap n (s, eval n (t, z)) := by
  induction z using SignThom.induction with
  | hb => exact (roundSpectrum.structMap_base n s).symm
  | hq q => exact congrArg round (by simp [join, smul_cons])

/-- The map `S^{n+1} → Thom(S^{n+1}; TS^{n+1})` onto the tangent space at a point. -/
def back (n : ℕ) : C(RoundSphere n, Space (n + 1)) where
  toFun := Quot.lift (fun w => collapse ⟨(vecCons (-1) 0, vecCons 0 ((n + 2 : ℝ) • w)), by simp,
    by simp⟩) fun v w h => by
      have key {v : Fin (n + 1) → ℝ} (h : 1 ≤ v ⬝ᵥ v) :
          1 ≤ ‖(vecCons 0 ((n + 2 : ℝ) • v) : Fin (n + 2) → ℝ)‖ := by
        rw [norm_cons_zero]
        exact one_le_norm_smul h (by push_cast; linarith)
      exact (collapse_eq_base (key h.1)).trans (collapse_eq_base (key h.2)).symm
  continuous_toFun := continuous_quot_lift _ (continuous_collapse.comp (Continuous.subtype_mk
    (continuous_const.prodMk (continuous_const.matrixVecCons
      (continuous_const_smul (n + 2 : ℝ)))) _))

theorem back_base (n : ℕ) : back n (round 1) = base :=
  collapse_eq_base (by
    rw [norm_cons_zero]
    exact one_le_norm_smul one_le_one_dotProduct (by push_cast; linarith))

/-- The tangent vector `(y, v + (2 t - 1) e)` of the sphere, stretched by `l`, where the plane of
`y` and of the new coordinate `e` is turned by an angle with the cosine `s` and the sine `c`. -/
def turn {s c : ℝ} (h : s ^ 2 + c ^ 2 = 1) (l : ℝ) (t : I) (q : Disc n) : Tangent (n + 1) :=
  ⟨(vecCons (-c) (s • q.1.1), l • vecCons ((2 * (t : ℝ) - 1) * s)
    (q.1.2 + ((2 * (t : ℝ) - 1) * c) • q.1.1)), by
    constructor
    · simp [q.2.1]
      linear_combination h
    · simp [q.2.1, q.2.2.1]
      ring⟩

theorem continuous_turn {A : Type*} [TopologicalSpace A] {s c l : A → ℝ} {t : A → I}
    {q : A → Disc n} (h : ∀ a, s a ^ 2 + c a ^ 2 = 1) (hs : Continuous s) (hc : Continuous c)
    (hl : Continuous l) (ht : Continuous t) (hq : Continuous q) :
    Continuous fun a => turn (h a) (l a) (t a) (q a) := by
  have h' : Continuous fun a => (q a).1 := continuous_subtype_val.comp hq
  have h3 : Continuous fun a => 2 * (t a : ℝ) - 1 := by fun_prop
  exact Continuous.subtype_mk ((hc.neg.matrixVecCons (hs.smul h'.fst)).prodMk (hl.smul
    ((h3.mul hs).matrixVecCons (h'.snd.add ((h3.mul hc).smul h'.fst))))) _

theorem collapse_turn_eq_base {s c : ℝ} (h : s ^ 2 + c ^ 2 = 1) {l : ℝ}
    (hl : n + 2 ≤ l ∨ 1 ≤ l ∧ c = 0 ∧ s = 1) {t : I} {q : Disc n}
    (hq : (t = 0 ∨ t = 1) ∨ ∃ i, |q.1.2 i| = 1) : collapse (turn h l t q) = base := by
  refine collapse_eq_base ?_
  rcases hl with hl | ⟨hl, rfl, rfl⟩
  · refine one_le_norm_smul ?_ (by push_cast; linarith)
    rw [cons_dotProduct_cons, dotProduct_add_smul]
    have h1 := zero_le_dotProduct_self q.1.2
    have h2 : (2 * (t : ℝ) - 1) * s * ((2 * (t : ℝ) - 1) * s) + (q.1.2 ⬝ᵥ q.1.2 +
        ((2 * (t : ℝ) - 1) * c) ^ 2) = (2 * (t : ℝ) - 1) ^ 2 + q.1.2 ⬝ᵥ q.1.2 := by
      linear_combination (2 * (t : ℝ) - 1) ^ 2 * h
    rw [h2]
    rcases hq with hq | hq
    · exact (one_le_sq_of_mem hq).trans (le_add_of_nonneg_right h1)
    · exact (one_le_dotProduct_of_norm (one_le_norm_of_exists hq)).trans
        (le_add_of_nonneg_left (sq_nonneg _))
  · refine hl.trans ?_
    show l ≤ ‖l • _‖
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    refine le_mul_of_one_le_right (by linarith) ?_
    rcases hq with hq | ⟨i, hi⟩
    · refine le_trans ?_ (norm_le_pi_norm _ 0)
      have := one_le_sq_of_mem hq
      rw [Real.norm_eq_abs, ← one_le_sq_iff_one_le_abs]
      simpa using this
    · refine hi.ge.trans (le_trans ?_ (norm_le_pi_norm _ i.succ))
      simp

/-- A path of quarter turns that starts with stretching. -/
theorem exists_turns (n : ℕ) : ∃ s c l : C(I, ℝ), (∀ r, s r ^ 2 + c r ^ 2 = 1) ∧
    (∀ r, n + 2 ≤ l r ∨ 1 ≤ l r ∧ c r = 0 ∧ s r = 1) ∧ (s 0 = 1 ∧ c 0 = 0 ∧ l 0 = 1) ∧
    s 1 = 0 ∧ c 1 = 1 ∧ l 1 = n + 2 := by
  refine ⟨⟨fun r => Real.cos (Real.pi / 2 * max 0 (2 * (r : ℝ) - 1)), by fun_prop⟩,
    ⟨fun r => Real.sin (Real.pi / 2 * max 0 (2 * (r : ℝ) - 1)), by fun_prop⟩,
    ⟨fun r => 1 + (n + 1) * min 1 (2 * (r : ℝ)), by fun_prop⟩,
    fun r => Real.cos_sq_add_sin_sq _, fun r => ?_, by simp, ?_⟩
  · simp only [ContinuousMap.coe_mk]
    rcases le_total (1 / 2) (r : ℝ) with h | h
    · left
      rw [min_eq_left (by linarith)]
      linarith
    · right
      rw [max_eq_left (by linarith), mul_zero, Real.sin_zero, Real.cos_zero]
      have := r.2.1
      have h2 : 0 ≤ min 1 (2 * (r : ℝ)) := le_min zero_le_one (by linarith)
      exact ⟨le_add_of_nonneg_right (by positivity), rfl, rfl⟩
  · norm_num
    ring

/-- The structure map of the Thom spaces is homotopic to the composite of the two maps. -/
theorem structMap_homotopicRel (n : ℕ) : (structMap n).HomotopicRel ((back n).comp (eval n))
    (collar base) := by
  obtain ⟨s, c, l, h, hr, ⟨hs, hc, hl⟩, hs', hc', hl'⟩ := exists_turns n
  have hb (r t : I) (q : Disc n) (hq : (t = 0 ∨ t = 1) ∨ ∃ i, |q.1.2 i| = 1) :
      collapse (turn (h r) (l r) t q) = base := collapse_turn_eq_base _ (hr r) hq
  have hK : Continuous fun p : (I × I) × Space n => lift (fun q => collapse
      (turn (h p.1.1) (l p.1.1) p.1.2 q)) base (fun q hq => hb _ _ _ (Or.inr hq)) p.2 :=
    continuous_of_comp_mk (continuous_collapse.comp (continuous_turn _
      (s.continuous.comp (continuous_fst.comp continuous_fst))
      (c.continuous.comp (continuous_fst.comp continuous_fst))
      (l.continuous.comp (continuous_fst.comp continuous_fst)) (continuous_snd.comp continuous_fst)
      continuous_snd)) continuous_const
  refine ⟨{
    toFun := fun p => lift (fun q => collapse (turn (h p.1) (l p.1) p.2.1 q))
      base (fun q hq => hb _ _ _ (Or.inr hq)) p.2.2
    continuous_toFun := hK.comp (Homeomorph.prodAssoc I I (Space n)).symm.continuous
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · rintro ⟨t, z⟩
    induction z using SignThom.induction with
    | hb => rfl
    | hq q =>
      refine Eq.trans (congrArg collapse (Subtype.ext (Prod.ext ?_ ?_))) (collapse_eq_mk (join t q))
      · simp [turn, join, hs, hc]
      · simp [turn, join, hs, hc, hl]
  · rintro ⟨t, z⟩
    induction z using SignThom.induction with
    | hb => exact (back_base n).symm
    | hq q =>
      refine congrArg collapse (Subtype.ext (Prod.ext ?_ ?_))
      · simp [turn, hs', hc']
      · simp [turn, hs', hc', hl']
  · rintro r ⟨t, z⟩ hp
    rcases (or_assoc).2 hp with ht | hz
    · induction z using SignThom.induction with
      | hb => rfl
      | hq q =>
        refine (hb r t q (Or.inl ht)).trans (mk_eq_base ⟨0, ?_⟩).symm
        rcases ht with rfl | rfl <;> norm_num [join]
    · obtain rfl : z = base := hz
      rfl

/-- The structure map of the round spheres is homotopic to the composite of the two maps, with the
circle reversed. -/
theorem roundSpectrum_structMap_homotopicRel (n : ℕ) : (roundSpectrum.structMap n).HomotopicRel
    ((eval (n + 1)).comp ⟨fun p : I × RoundSphere n => (σ p.1, back n p.2),
      (unitInterval.continuous_symm.comp continuous_fst).prodMk
        ((back n).continuous.comp continuous_snd)⟩) (collar (round 1)) := by
  have hb (r s : I) {w : Fin (n + 1) → ℝ} (hw : (s = 0 ∨ s = 1) ∨ 1 ≤ w ⬝ᵥ w) :
      (round (vecCons (2 * (s : ℝ) - 1) (retract ((1 + (n + 1) * (r : ℝ)) • w))) :
        RoundSphere (n + 1)) = round 1 := by
    refine round_eq_round (one_le_cons (hw.imp one_le_sq_of_mem fun hw => ?_)) one_le_one_dotProduct
    refine one_le_dotProduct_retract (hw.trans ?_)
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have h1 : 1 ≤ 1 + (n + 1) * (r : ℝ) :=
      le_add_of_nonneg_right (mul_nonneg (by positivity) r.2.1)
    exact le_mul_of_one_le_left (zero_le_dotProduct_self w) (one_le_mul_of_one_le_of_one_le h1 h1)
  refine ⟨{
    toFun := fun p => Quot.lift (fun w : Fin (n + 1) → ℝ => (round (vecCons (2 * (p.2.1 : ℝ) - 1)
      (retract ((1 + (n + 1) * (p.1 : ℝ)) • w))) : RoundSphere (n + 1)))
      (fun _ _ h => (hb _ _ (Or.inr h.1)).trans (hb _ _ (Or.inr h.2)).symm) p.2.2
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · have : Continuous fun p : (I × I) × RoundSphere n => Quot.lift (fun w : Fin (n + 1) → ℝ =>
        (round (vecCons (2 * (p.1.2 : ℝ) - 1) (retract ((1 + (n + 1) * (p.1.1 : ℝ)) • w))) :
          RoundSphere (n + 1)))
        (fun _ _ h => (hb _ _ (Or.inr h.1)).trans (hb _ _ (Or.inr h.2)).symm) p.2 :=
      isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_round.comp
        (Continuous.matrixVecCons (by fun_prop) (continuous_retract.comp (by fun_prop))))
    exact this.comp (Homeomorph.prodAssoc I I (RoundSphere n)).symm.continuous
  · rintro ⟨s, z⟩
    induction z using Quot.ind with
    | _ w =>
      show round (vecCons (2 * (s : ℝ) - 1) (retract ((1 + (n + 1) * ((0 : I) : ℝ)) • w))) =
        round (vecCons (2 * (s : ℝ) - 1) w)
      by_cases hw : ‖w‖ ≤ 1
      · rw [Set.Icc.coe_zero, mul_zero, add_zero, one_smul, retract_eq_self hw]
      · have hw' := one_le_dotProduct_of_norm (not_le.1 hw).le
        exact (hb 0 s (Or.inr hw')).trans
          (round_eq_round (one_le_cons (Or.inr hw')) one_le_one_dotProduct).symm
  · rintro ⟨s, z⟩
    induction z using Quot.ind with
    | _ w =>
      show round (vecCons (2 * (s : ℝ) - 1) (retract ((1 + (n + 1) * ((1 : I) : ℝ)) • w))) =
        round (retract (vecCons 0 ((n + 2 : ℝ) • w)) + (2 * ((σ s : I) : ℝ) - 1) • vecCons (-1) 0)
      refine congrArg round ?_
      rw [retract_cons_zero, smul_cons, cons_add_cons, smul_zero, add_zero, Set.Icc.coe_one,
        mul_one, unitInterval.coe_symm_eq, show 1 + (n + 1 : ℝ) = n + 2 by ring]
      congr 1
      simp
      ring
  · rintro r ⟨s, z⟩ hp
    refine Eq.trans ?_ (roundSpectrum.structMap_collar n _ hp).symm
    rcases (or_assoc).2 hp with hs | hz
    · induction z using Quot.ind with
      | _ w => exact hb r s (Or.inl hs)
    · obtain rfl : z = round 1 := hz
      exact hb r s (Or.inr one_le_one_dotProduct)

end GSpectrum.SignThom
