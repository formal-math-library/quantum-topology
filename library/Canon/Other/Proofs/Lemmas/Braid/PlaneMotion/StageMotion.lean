import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Brunnian
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Conjugation

/-!
# The motions that trees with more and more leaves realise

Each motion is the inverse of the commutator of the one before with the next clasp. On the slots
its class is a conjugate of that of `Bₙ` or of its inverse, according to the sign of the first.

## Main definitions

* `Canon.PlaneMotion.stageMotion`
* `Canon.PlaneMotion.halfTurn`

## Main results

* `Canon.PlaneMotion.isConj_stageMotion`
-/

noncomputable section

open Set Real
open scoped commutatorElement
open scoped ContDiff
open Complex (exp I)

namespace Canon.PlaneMotion

/-- The motions of the stages: the first clasp or, when `pos` is false, its inverse; then the
inverse of the commutator with the next clasp. -/
def stageMotion (pos : Bool) : ℕ → PlaneMotion
  | 0 => if pos then claspMotion 0 else (claspMotion 0).symm
  | n + 1 => ((stageMotion pos n).commutator (claspMotion (n + 1))).symm

/-- The plane turned by half a turn about the real point `N / 2`. -/
def halfTurn (N : ℝ) : PlaneMotion where
  toFun z v := ((N / 2 : ℝ) : ℂ) + exp ((π * smoothTransition z : ℝ) * I) * (v - (N / 2 : ℝ))
  invFun z v := ((N / 2 : ℝ) : ℂ) + exp ((-(π * smoothTransition z) : ℝ) * I) * (v - (N / 2 : ℝ))
  contDiff_toFun := contDiff_const.add ((((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (smoothTransition.contDiff.comp contDiff_fst))).mul
      contDiff_const).cexp).mul (contDiff_snd.sub contDiff_const))
  contDiff_invFun := contDiff_const.add ((((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (smoothTransition.contDiff.comp contDiff_fst)).neg).mul
      contDiff_const).cexp).mul (contDiff_snd.sub contDiff_const))
  left_inv z v := by
    simp [← mul_assoc, ← Complex.exp_add]
  right_inv z v := by
    simp [← mul_assoc, ← Complex.exp_add]
  before z hz v := by simp [smoothTransition.zero_of_nonpos hz]
  after z hz v := by rw [smoothTransition.one_of_one_le hz, smoothTransition.one]

lemma halfTurn_toFun_one (N : ℝ) (v : ℂ) : (halfTurn N).toFun 1 v = (N : ℂ) - v := by
  simp [halfTurn, smoothTransition.one, Complex.exp_pi_mul_I]
  ring

lemma halfTurn_invFun_one (N : ℝ) (v : ℂ) : (halfTurn N).invFun 1 v = (N : ℂ) - v :=
  (halfTurn N).injective 1 (by rw [(halfTurn N).right_inv, halfTurn_toFun_one]; ring)

/-- The part of the plane over which the motion of a stage acts. -/
def stageArea (n : ℕ) : Set ℂ :=
  {w | w.re ∈ Icc (3 / 4 : ℝ) (n + 27 / 10) ∧ w.im ∈ Icc (-19 / 20 : ℝ) (19 / 20)}

/-- The inverse of the end of a motion fixes what the end fixes. -/
theorem invFun_one_eq_self {F : PlaneMotion} {q : ℂ} (h : F.toFun 1 q = q) : F.invFun 1 q = q :=
  F.injective 1 (by rw [F.right_inv, h])

/-- A clasp moves nothing outside a short strip about its slots. -/
theorem supportedIn_claspMotion_strip (i : ℕ) :
    (claspMotion i).SupportedIn {w | (i : ℝ) + 4 / 5 ≤ w.re ∧ w.re ≤ i + 27 / 10 ∧
      w.im ∈ Icc (-19 / 20 : ℝ) (19 / 20)} :=
  supportedIn_twist (by norm_num) 1 fun v hv => by
    rw [Complex.sq_norm, Complex.normSq_apply] at hv
    simp [middle] at hv
    have hx := abs_lt.1 (abs_lt_of_sq_lt_sq (b := 19 / 20)
      (show (v.re - ((i : ℝ) + 3 / 2 + 4⁻¹)) ^ 2 < (19 / 20 : ℝ) ^ 2 by
        nlinarith [mul_self_nonneg v.im]) (by norm_num))
    have hy := abs_lt.1 (abs_lt_of_sq_lt_sq (b := 19 / 20)
      (show v.im ^ 2 < (19 / 20 : ℝ) ^ 2 by
        nlinarith [mul_self_nonneg (v.re - ((i : ℝ) + 3 / 2 + 4⁻¹))]) (by norm_num))
    exact ⟨by linarith [hx.1], by linarith [hx.2], by linarith [hy.1], hy.2.le⟩

theorem supportedIn_claspMotion_stageArea (i : ℕ) :
    (claspMotion i).SupportedIn (stageArea i) :=
  (supportedIn_claspMotion_strip i).mono fun _ ⟨a, b, c⟩ =>
    ⟨⟨by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)], b⟩, c⟩

theorem stageArea_mono (n : ℕ) : stageArea n ⊆ stageArea (n + 1) := fun _ ⟨⟨a, b⟩, c⟩ =>
  ⟨⟨a, b.trans (by push_cast; linarith)⟩, c⟩

theorem supportedIn_stageMotion (pos : Bool) (n : ℕ) :
    (stageMotion pos n).SupportedIn (stageArea n) := by
  induction n with
  | zero =>
    have h := supportedIn_claspMotion_stageArea 0
    cases pos
    exacts [h.symm, h]
  | succ n ih =>
    exact ((ih.mono (stageArea_mono n)).commutator
      (supportedIn_claspMotion_stageArea (n + 1))).symm

theorem supportedIn_brunnian_stageArea (n : ℕ) : (brunnian n).SupportedIn (stageArea n) := by
  induction n with
  | zero => exact supportedIn_claspMotion_stageArea 0
  | succ n ih =>
    exact (ih.mono (stageArea_mono n)).commutator (supportedIn_claspMotion_stageArea (n + 1))

theorem stageMotion_toFun_one (pos : Bool) (n p : ℕ) :
    (stageMotion pos n).toFun 1 (slotPoint p) = slotPoint p := by
  induction n with
  | zero =>
    cases pos
    · rw [stageMotion, if_neg Bool.false_ne_true, symm_toFun_one,
        invFun_one_eq_self (claspMotion_toFun_one 0 p)]
    · exact claspMotion_toFun_one 0 p
  | succ n ih =>
    rw [stageMotion, symm_toFun_one]
    refine invFun_one_eq_self ?_
    rw [commutator_toFun_one, invFun_one_eq_self (claspMotion_toFun_one _ p), invFun_one_eq_self ih,
      claspMotion_toFun_one, ih]

theorem supportedIn_stageMotion_rect (pos : Bool) {m : ℕ} :
    ∀ {n : ℕ}, n + 2 ≤ m → (stageMotion pos n).SupportedIn (rect m)
  | 0, h => by
    cases pos
    exacts [(supportedIn_claspMotion h).symm, supportedIn_claspMotion h]
  | n + 1, h => ((supportedIn_stageMotion_rect pos (by omega)).commutator
      (supportedIn_claspMotion (by omega))).symm

theorem isTracks_stageMotion (pos : Bool) {m n : ℕ} (h : n + 2 ≤ m) :
    IsTracks (rect m) (slots m) (stageMotion pos n).tracks :=
  isTracks_tracks (supportedIn_stageMotion_rect pos h) slots_subset fun _ hq => by
    obtain ⟨p, rfl⟩ := hq
    exact stageMotion_toFun_one pos n p

/-- The class of the next stage is a commutator of the class of the last one with a clasp. -/
theorem mk_stageMotion_succ (pos : Bool) {m n : ℕ} (hn : n + 2 ≤ m) (h : n + 1 + 2 ≤ m) :
    (TrackGroup.mk (isTracks_stageMotion pos h) : TrackGroup (slots_subset (m := m))) =
      (⁅(TrackGroup.mk (isTracks_claspMotion h))⁻¹,
        (TrackGroup.mk (isTracks_stageMotion pos hn))⁻¹⁆)⁻¹ := by
  have hc : IsTracks (rect m) (slots m)
      ((stageMotion pos n).commutator (claspMotion (n + 1))).tracks :=
    isTracks_tracks ((supportedIn_stageMotion_rect pos hn).commutator
      (supportedIn_claspMotion h)) slots_subset fun _ hq => by
        obtain ⟨p, rfl⟩ := hq
        rw [commutator_toFun_one, invFun_one_eq_self (claspMotion_toFun_one _ p),
          invFun_one_eq_self (stageMotion_toFun_one pos n p), claspMotion_toFun_one,
          stageMotion_toFun_one]
  rw [← TrackGroup.mk_commutator (isTracks_stageMotion pos hn) (isTracks_claspMotion h) hc]
  exact TrackGroup.mk_symm hc (isTracks_stageMotion pos h)

/-- In all larger rectangles too the class of a stage is that of `Bₙ` or of its inverse conjugated
by the class of a motion that commutes with the later clasps. -/
theorem exists_conj_stageMotion : ∀ n : ℕ, ∃ s : Bool, ∀ (m : ℕ) (h : n + 2 ≤ m) (pos : Bool),
    ∃ g : TrackGroup (slots_subset (m := m)),
      (∃ (G : PlaneMotion) (hG : IsTracks (rect m) (slots m) G.tracks),
        G.SupportedIn (rect m) ∧ g = TrackGroup.mk hG) ∧
      (∀ j, n + 1 ≤ j → ∀ hj : j + 2 ≤ m, Commute g (TrackGroup.mk (isTracks_claspMotion hj))) ∧
      TrackGroup.mk (isTracks_stageMotion pos h) =
        g * (if pos = s then TrackGroup.mk (isTracks_brunnian h)
          else (TrackGroup.mk (isTracks_brunnian h))⁻¹) * g⁻¹
  | 0 => by
    refine ⟨true, fun m h pos => ⟨1, ⟨.refl, isTracks_const slots_subset, fun _ _ _ => rfl, rfl⟩,
      fun _ _ _ => Commute.one_left _, ?_⟩⟩
    cases pos
    · rw [one_mul, inv_one, mul_one, if_neg Bool.false_ne_true]
      exact TrackGroup.mk_symm (F := claspMotion 0) (isTracks_claspMotion h)
        (isTracks_stageMotion false h)
    · rw [one_mul, inv_one, mul_one, if_pos rfl]
      rfl
  | n + 1 => by
    obtain ⟨s, hs⟩ := exists_conj_stageMotion n
    refine ⟨!s, fun m h pos => ?_⟩
    have hn : n + 2 ≤ m := by omega
    obtain ⟨g, hmot, hg, e⟩ := hs m hn pos
    set a : TrackGroup (slots_subset (m := m)) := TrackGroup.mk (isTracks_claspMotion h)
    set b : TrackGroup (slots_subset (m := m)) := TrackGroup.mk (isTracks_brunnian hn)
    have ha : Commute g a := hg (n + 1) le_rfl h
    have hb : ∀ j, n + 2 ≤ j → ∀ hj : j + 2 ≤ m,
        Commute b (TrackGroup.mk (isTracks_claspMotion hj)) := fun j hj hjm =>
      TrackGroup.mk_comm_of_disjoint _ _ (supportedIn_brunnian_stageArea n)
        (supportedIn_claspMotion_strip j) (disjoint_left.2 fun w hw hw' => by
          have : (n : ℝ) + 2 ≤ j := by exact_mod_cast hj
          linarith [hw.1.2, hw'.1])
    have hB : TrackGroup.mk (isTracks_brunnian h) = ⁅a⁻¹, b⁻¹⁆ :=
      TrackGroup.mk_commutator (F := brunnian n) (G := claspMotion (n + 1))
        (isTracks_brunnian hn) (isTracks_claspMotion h) (isTracks_brunnian (n := n + 1) h)
    have hX := mk_stageMotion_succ pos hn h
    rw [e] at hX
    have key : ∀ y : TrackGroup (slots_subset (m := m)),
        (⁅a⁻¹, (g * y * g⁻¹)⁻¹⁆)⁻¹ = g * (⁅a⁻¹, y⁻¹⁆)⁻¹ * g⁻¹ := fun y => by
      have hconj : a⁻¹ = g * a⁻¹ * g⁻¹ := by
        rw [ha.inv_right.eq, mul_inv_cancel_right]
      conv_lhs => rw [hconj]
      simp only [commutatorElement_def]
      group
    rw [key] at hX
    by_cases hp : pos = s
    · have hne : pos ≠ !s := by subst hp; cases pos <;> simp
      refine ⟨g, hmot, fun j hj hjm => hg j (by omega) hjm, ?_⟩
      rw [hX, if_pos hp, if_neg hne, hB]
    · have he : pos = !s := by revert hp; cases pos <;> cases s <;> simp
      obtain ⟨G, hG, hGs, rfl⟩ := hmot
      have hsupp := hGs.trans (supportedIn_brunnian n hn)
      have hGb : IsTracks (rect m) (slots m) (G.trans (brunnian n)).tracks :=
        isTracks_tracks hsupp slots_subset fun q hq => by
          rw [trans_toFun_one, TrackGroup.toFun_one hG hq,
            TrackGroup.toFun_one (isTracks_brunnian hn) hq]
      refine ⟨TrackGroup.mk hG * b,
        ⟨_, hGb, hsupp, (TrackGroup.mk_trans hG (isTracks_brunnian hn) hGb).symm⟩,
        fun j hj hjm => (hg j (by omega) hjm).mul_left (hb j hj hjm), ?_⟩
      rw [hX, if_neg hp, if_pos he, hB]
      simp only [commutatorElement_def]
      group

/-- On the slots the class of the motion of a stage is conjugate to that of `Bₙ` or of its
inverse, and changing the first sign exchanges the two. -/
theorem isConj_stageMotion (n : ℕ) : ∃ s : Bool, ∀ pos,
    IsConj (TrackGroup.mk (isTracks_stageMotion pos (le_refl (n + 2))) :
        TrackGroup (slots_subset (m := n + 2)))
      (if pos = s then TrackGroup.mk (isTracks_brunnian le_rfl)
        else (TrackGroup.mk (isTracks_brunnian le_rfl))⁻¹) := by
  obtain ⟨s, hs⟩ := exists_conj_stageMotion n
  refine ⟨s, fun pos => ?_⟩
  obtain ⟨g, -, -, e⟩ := hs _ le_rfl pos
  exact (isConj_iff.2 ⟨g, e.symm⟩).symm

end Canon.PlaneMotion
