/-
The linking number of two strings over the disc, an invariant of link homotopy.
-/
import Canon.Knot.DiscStringLink.HomotopyClass
import Canon.Lemmas.Knot.DiscStringLink.Twist
import Canon.Models.LinkingNumber.Laws
import Canon.Models.LinkingNumber.Mirror

/-!
# The linking number of two strings

Two strings with distinct indices never meet and have fixed ends, so the number of times one
passes the other in the horizontal direction from the first end point to the second is unchanged
by link homotopy.

## Main statements

* `DiscStringLink.strandLink_eq_of_linkHomotopic`: the number is invariant under link homotopy.
* `DiscStringLink.strandLink_trivial`, `DiscStringLink.strandLink_twist`: it is `0` on the trivial
  string link and `1` on the twist, a full positive turn of the second string around the first.
* `DiscStringLink.not_linkHomotopic_twist_trivial`: the twist is not link-homotopic to the
  trivial string link.
-/

open Set Linking Linking.Laws
open scoped unitInterval ComplexConjugate

noncomputable section

namespace DiscStringLink

variable {n : ℕ}

/-- Right-handed coordinates in space: to the right of the direction `d`, along it, and the
height. -/
def alongCoords (d : ℂ) : C(ℂ × ℝ, E) :=
  ⟨fun q => (-(q.1 * conj d).im, (q.1 * conj d).re, q.2), by
    exact ((Complex.continuous_im.comp (continuous_fst.mul continuous_const)).neg.prodMk
      ((Complex.continuous_re.comp (continuous_fst.mul continuous_const)).prodMk continuous_snd))⟩

theorem alongCoords_injective {d : ℂ} (hd : d ≠ 0) : Function.Injective (alongCoords d) := by
  intro q q' h
  have h1 : (q.1 * conj d).im = (q'.1 * conj d).im := neg_injective (congrArg Prod.fst h)
  have h2 : (q.1 * conj d).re = (q'.1 * conj d).re := congrArg (fun w : E => w.2.1) h
  have h3 : q.2 = q'.2 := congrArg (fun w : E => w.2.2) h
  exact Prod.ext (mul_right_cancel₀ (by simpa using hd) (Complex.ext h2 h1)) h3

/-- The difference of two points at one height, the second standing in the direction `d` from
the first, is off the ray of the linking count. -/
theorem alongCoords_sub_not_mem_ray {d : ℂ} (hd : d ≠ 0) {q q' : ℂ × ℝ}
    (h : q.2 = q'.2 → q.1 - q'.1 = -d) : alongCoords d q - alongCoords d q' ∉ ray := by
  rintro ⟨-, h2, h3⟩
  have h3' : q.2 = q'.2 := sub_eq_zero.1 h3
  have h2' : 0 ≤ ((q.1 - q'.1) * conj d).re := by
    rw [sub_mul, Complex.sub_re]
    exact h2
  rw [h h3', neg_mul, Complex.mul_conj, Complex.neg_re, Complex.ofReal_re] at h2'
  linarith [Complex.normSq_pos.2 hd]

/-- The `i`-th string of a string link as a path in space, seen along the direction `d`. -/
def stringPath {p : Fin n ↪ openDisc} (γ : DiscStringLink p) (d : ℂ) (i : Fin n) : C(I, E) :=
  (alongCoords d).comp ⟨fun s : I => γ.curve i s, (γ.continuous_curve i).comp continuous_subtype_val⟩

/-- The linking number of the `i`-th and the `j`-th string. -/
def strandLink {p : Fin n ↪ openDisc} (γ : DiscStringLink p) (i j : Fin n) : ℤ :=
  pass theCount (γ.stringPath ((p j : ℂ) - p i) i) (γ.stringPath ((p j : ℂ) - p i) j)

/-- The linking number of two strings is invariant under link homotopy. -/
theorem strandLink_eq_of_linkHomotopic {p : Fin n ↪ openDisc} {γ γ' : DiscStringLink p}
    (h : LinkHomotopic (centres p) γ.curve γ'.curve) {i j : Fin n} (hij : i ≠ j) :
    γ.strandLink i j = γ'.strandLink i j := by
  obtain ⟨H, hc, -, he, hs, hd, hst⟩ := h.exists_strict
    (fun k s h => γ.height_mem_Ioo k h.1 h.2) (fun k s h => γ'.height_mem_Ioo k h.1 h.2)
  set d : ℂ := (p j : ℂ) - p i with hd_def
  have hd0 : d ≠ 0 := sub_ne_zero.2 fun e => hij (p.injective (Subtype.ext e.symm))
  have hcont : ∀ k, Continuous fun w : I × I => H k ((w.1 : ℝ), (w.2 : ℝ)) := fun k =>
    (hc k).comp_continuous (by fun_prop) fun w => ⟨w.1.2, w.2.2⟩
  let A : Fin n → C(I × I, E) := fun k => (alongCoords d).comp ⟨_, hcont k⟩
  have ht : ∀ t : I, (t : ℝ) ∈ Icc (0 : ℝ) 1 := fun t => t.2
  have height : ∀ k, ∀ t v : I, (H k (t, (v : ℝ))).2 = 0 → (v : ℝ) = 0 := fun k t v e => by
    by_contra hv
    rcases eq_or_lt_of_le v.2.2 with h1 | h1
    · rw [h1, (he k t (ht t)).2] at e
      exact one_ne_zero e
    · exact (hst k t (ht t) v ⟨lt_of_le_of_ne v.2.1 (Ne.symm hv), h1⟩).1.ne' e
  have height' : ∀ k, ∀ t v : I, (H k (t, (v : ℝ))).2 = 1 → (v : ℝ) = 1 := fun k t v e => by
    by_contra hv
    rcases eq_or_lt_of_le v.2.1 with h1 | h1
    · rw [← h1, (he k t (ht t)).1] at e
      exact zero_ne_one e
    · exact (hst k t (ht t) v ⟨h1, lt_of_le_of_ne v.2.2 hv⟩).2.ne e
  have key := pass_homotopy (c := theCount) isCount_theCount (A i) (A j)
    (fun t u v e => hd t (ht t) i j hij u u.2 v v.2 (alongCoords_injective hd0 e))
    (Or.inl fun t v => ⟨alongCoords_sub_not_mem_ray hd0 fun e => by
        rw [ContinuousMap.coe_mk, ContinuousMap.coe_mk] at e ⊢
        dsimp only at e ⊢
        rw [Icc.coe_zero, (he i t (ht t)).1] at e ⊢
        rw [height j t v e.symm, (he j t (ht t)).1, hd_def]
        simp [centres],
      alongCoords_sub_not_mem_ray hd0 fun e => by
        rw [ContinuousMap.coe_mk, ContinuousMap.coe_mk] at e ⊢
        dsimp only at e ⊢
        rw [Icc.coe_one, (he i t (ht t)).2] at e ⊢
        rw [height' j t v e.symm, (he j t (ht t)).2, hd_def]
        simp [centres]⟩)
    (Or.inl fun t u => ⟨alongCoords_sub_not_mem_ray hd0 fun e => by
        rw [ContinuousMap.coe_mk, ContinuousMap.coe_mk] at e ⊢
        dsimp only at e ⊢
        rw [Icc.coe_zero, (he j t (ht t)).1] at e ⊢
        rw [height i t u e, (he i t (ht t)).1, hd_def]
        simp [centres],
      alongCoords_sub_not_mem_ray hd0 fun e => by
        rw [ContinuousMap.coe_mk, ContinuousMap.coe_mk] at e ⊢
        dsimp only at e ⊢
        rw [Icc.coe_one, (he j t (ht t)).2] at e ⊢
        rw [height' i t u e, (he i t (ht t)).2, hd_def]
        simp [centres]⟩)
  have e0 : ∀ k, (A k).comp ⟨fun u => (0, u), by fun_prop⟩ = γ.stringPath d k := fun k => by
    ext u : 1
    exact congrArg (alongCoords d) (hs k u u.2).1
  have e1 : ∀ k, (A k).comp ⟨fun u => (1, u), by fun_prop⟩ = γ'.stringPath d k := fun k => by
    ext u : 1
    exact congrArg (alongCoords d) (hs k u u.2).2
  rwa [e0, e0, e1, e1] at key

/-- Two strings of the trivial string link do not link. -/
theorem strandLink_trivial (p : Fin n ↪ openDisc) {i j : Fin n} (hij : i ≠ j) :
    (trivial p).strandLink i j = 0 :=
  isCount_theCount.van _ fun w => alongCoords_sub_not_mem_ray
    (sub_ne_zero.2 fun e => hij (p.injective (Subtype.ext e.symm))) fun _ => by
      show (p i : ℂ) - p j = -((p j : ℂ) - p i)
      ring

/-- The angle of the twist stays at most half a turn up to the middle time. -/
theorem sin_twistAngle {v : ℝ} :
    (v ≤ 1 / 2 → 0 ≤ Real.sin (twistAngle v)) ∧ (1 / 2 ≤ v → Real.sin (twistAngle v) ≤ 0) := by
  have hπ := Real.pi_pos
  have mono : Monotone TorusStrand.ramp := fun a b hab =>
    Real.smoothTransition.monotone (by linarith)
  constructor <;> intro h
  · have h1 := mono h
    rw [TorusStrand.ramp_half] at h1
    refine Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by positivity) (TorusStrand.ramp_nonneg v))
      ?_
    rw [twistAngle]
    nlinarith
  · have h1 := mono h
    rw [TorusStrand.ramp_half] at h1
    have h2 := TorusStrand.ramp_le_one v
    have h3 : Real.sin (twistAngle v) = -Real.sin (2 * Real.pi - twistAngle v) := by
      rw [Real.sin_two_pi_sub, neg_neg]
    rw [h3, neg_nonpos]
    refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_ <;> rw [twistAngle] <;> nlinarith

/-- The standard square counts `1` also after a quarter turn about the ray. -/
theorem theCount_quarter :
    theCount ⟨fun w => (1 / 2 - (w.2 : ℝ), 1, (w.1 : ℝ) - 1 / 2), by fun_prop⟩ = 1 := by
  let H : C(I × I × I, E) :=
    ⟨fun w => ((1 - (w.1 : ℝ)) * ((w.2.1 : ℝ) - 1 / 2) - w.1 * ((w.2.2 : ℝ) - 1 / 2), 1,
      (w.1 : ℝ) * ((w.2.1 : ℝ) - 1 / 2) + (1 - (w.1 : ℝ)) * ((w.2.2 : ℝ) - 1 / 2)), by fun_prop⟩
  have key := isCount_theCount.cube H fun w e => one_ne_zero (congrArg (fun z : E => z.2.1) e)
  have off (w : I × I × I) (h : H w ∈ ray) : (w.2.1 : ℝ) = 1 / 2 ∧ (w.2.2 : ℝ) = 1 / 2 := by
    obtain ⟨h1, -, h3⟩ := h
    dsimp only [H, ContinuousMap.coe_mk] at h1 h3
    have hs : (w.1 : ℝ) ^ 2 + (1 - w.1) ^ 2 ≠ 0 := by
      nlinarith [sq_nonneg ((w.1 : ℝ) - 1 / 2)]
    constructor <;> refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left hs)
    · linear_combination (1 - (w.1 : ℝ)) * h1 + w.1 * h3
    · linear_combination (1 - (w.1 : ℝ)) * h3 - w.1 * h1
  rw [isCount_theCount.van (face H 1 1) fun w h => by have := (off _ h).1; norm_num at this,
    isCount_theCount.van (face H 1 0) fun w h => by have := (off _ h).1; norm_num at this,
    isCount_theCount.van (face H 2 1) fun w h => by have := (off _ h).2; norm_num at this,
    isCount_theCount.van (face H 2 0) fun w h => by have := (off _ h).2; norm_num at this] at key
  have h0 : face H 0 0 = ⟨fun u => ((u.1 : ℝ) - 1 / 2, 1, (u.2 : ℝ) - 1 / 2), by fun_prop⟩ := by
    ext w : 1
    simp [face, H]
  have h1 : face H 0 1 = ⟨fun w => (1 / 2 - (w.2 : ℝ), 1, (w.1 : ℝ) - 1 / 2), by fun_prop⟩ := by
    ext w : 1
    simp [face, H]
  rw [h0, h1, isCount_theCount.std] at key
  omega

/-- The linking number of the two strings of the twist is `1`. -/
theorem strandLink_twist : twist.strandLink 0 1 = 1 := by
  let A : C(I × I, E) :=
    ⟨fun w => (0, (w.1 : ℝ), (w.2 : ℝ) - w.1 / 2), by fun_prop⟩
  let B : C(I × I, E) :=
    ⟨fun w => (-((1 - (w.1 : ℝ)) * (Real.sin (twistAngle w.2) / 4) + w.1 * (1 / 2 - w.2)),
      (1 - (w.1 : ℝ)) * (Real.cos (twistAngle w.2) / 4), (1 - (w.1 : ℝ)) * w.2), by
      have : Continuous fun v : ℝ => twistAngle v :=
        continuous_const.mul TorusStrand.contDiff_ramp.continuous
      fun_prop⟩
  have sub : ∀ t u v : I, A (t, u) - B (t, v) =
      (0 - -((1 - (t : ℝ)) * (Real.sin (twistAngle v) / 4) + t * (1 / 2 - v)),
        (t : ℝ) - (1 - (t : ℝ)) * (Real.cos (twistAngle v) / 4),
        (u : ℝ) - t / 2 - (1 - (t : ℝ)) * v) := fun t u v => rfl
  have a0 : twistAngle 0 = 0 := by simp [twistAngle, TorusStrand.ramp_of_le]
  have a1 : twistAngle 1 = 2 * Real.pi := by
    rw [twistAngle, TorusStrand.ramp_of_ge (by norm_num), mul_one]
  have hne : ∀ t u v, A (t, u) ≠ B (t, v) := by
    intro t u v e
    obtain ⟨e1, e2, e3⟩ : (0 : ℝ) = -((1 - (t : ℝ)) * (Real.sin (twistAngle v) / 4) +
        t * (1 / 2 - v)) ∧ (t : ℝ) = (1 - (t : ℝ)) * (Real.cos (twistAngle v) / 4) ∧
        (u : ℝ) - t / 2 = (1 - (t : ℝ)) * v :=
      ⟨congrArg Prod.fst e, congrArg (fun w : E => w.2.1) e, congrArg (fun w : E => w.2.2) e⟩
    rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · rw [← h0] at e1 e2
      have := Real.sin_sq_add_cos_sq (twistAngle v)
      rw [show Real.sin (twistAngle v) = 0 by linarith,
        show Real.cos (twistAngle v) = 0 by linarith] at this
      norm_num at this
    · have h1 := sub_nonneg.2 t.2.2
      rcases lt_trichotomy (v : ℝ) (1 / 2) with hv | hv | hv
      · nlinarith [mul_nonneg h1 (sin_twistAngle.1 hv.le), mul_pos h0 (sub_pos.2 hv)]
      · rw [hv, show Real.cos (twistAngle (1 / 2)) = -1 by
          rw [twistAngle, TorusStrand.ramp_half,
            show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]] at e2
        nlinarith
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos h1 (sin_twistAngle.2 hv.le),
          mul_pos h0 (sub_pos.2 hv)]
  have key := pass_homotopy (c := theCount) isCount_theCount A B hne
    (Or.inl fun t v => by
      constructor <;> rw [sub] <;> rintro ⟨h1, h2, h3⟩ <;> dsimp only at h1 h2 h3
      · rw [Icc.coe_zero] at h3
        have ht : (t : ℝ) = 0 := by nlinarith [t.2.1, t.2.2, v.2.1]
        have hv : (v : ℝ) = 0 := by rw [ht] at h3; linarith
        rw [ht, hv, a0, Real.cos_zero] at h2
        norm_num at h2
      · rw [Icc.coe_one] at h3
        have ht : (t : ℝ) = 0 := by nlinarith [t.2.1, t.2.2, v.2.1, v.2.2]
        have hv : (v : ℝ) = 1 := by rw [ht] at h3; linarith
        rw [ht, hv, a1, Real.cos_two_pi] at h2
        norm_num at h2)
    (Or.inl fun t u => by
      constructor <;> rw [sub] <;> rintro ⟨h1, h2, h3⟩ <;> dsimp only at h1 h2 h3
      · rw [Icc.coe_zero, a0, Real.sin_zero] at h1
        have ht : (t : ℝ) = 0 := by linarith
        rw [ht, Icc.coe_zero, a0, Real.cos_zero] at h2
        norm_num at h2
      · rw [Icc.coe_one, a1, Real.sin_two_pi] at h1
        have ht : (t : ℝ) = 0 := by linarith
        rw [ht, Icc.coe_one, a1, Real.cos_two_pi] at h2
        norm_num at h2)
  have d : ((twistPts 1 : ℂ) - twistPts 0) = 1 / 2 := by simp [twistPts_zero, twistPts_one]
  have start : pass theCount (A.comp ⟨fun u => (0, u), by fun_prop⟩)
      (B.comp ⟨fun v => (0, v), by fun_prop⟩) = twist.strandLink 0 1 := by
    unfold strandLink
    rw [d]
    congr 1 <;> ext u : 1
    · simp [A, stringPath, alongCoords, curve_twist_zero]
    · simp [B, stringPath, alongCoords, curve_twist_one, twistCurve, Complex.exp_re, Complex.exp_im]
      constructor <;> ring
  rw [← start, key]
  refine Eq.trans ?_ theCount_quarter
  unfold pass
  congr 1
  ext w : 1
  simp [A, B]

/-- The twist is not link-homotopic to the trivial string link. -/
theorem not_linkHomotopic_twist_trivial :
    ¬ LinkHomotopic (centres twistPts) twist.curve (trivial twistPts).curve := fun h => by
  have e := strandLink_eq_of_linkHomotopic h (show (0 : Fin 2) ≠ 1 by decide)
  rw [strandLink_twist, strandLink_trivial _ (by decide)] at e
  exact absurd e (by decide)

/-- The class of the twist is not the unit of `H(2)`. -/
theorem mk_twist_ne_one : HomotopyClass.mk twist ≠ 1 := fun h =>
  not_linkHomotopic_twist_trivial (HomotopyClass.mk_eq_mk_iff.1 h)

end DiscStringLink

end
