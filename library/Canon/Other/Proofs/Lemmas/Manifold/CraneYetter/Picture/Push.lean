import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Sides
import Canon.Other.Proofs.Lemmas.Topology.Shrinking

/-!
# Pushing the ends of the fingers into the arches

Along a side a homeomorphism of space with compact support lifts the end of the finger of a block,
near the height `24`, to the middle of the arch of its pair: to the disc of the meridian from
below for the first side of a pair and from above, over the arch, for the second. Below the height
`23` nothing moves, and pushes along sides of different pairs commute, so a block is pushed along
all its sides at once.

## Main definitions

* `Canon.CraneYetter.pushTarget`: where the height `24` goes;
* `Canon.CraneYetter.pushShift`: the push in the coordinates of a side.

## Main results

* `Canon.CraneYetter.exists_push`: the push of the sides of different pairs;
* `Canon.CraneYetter.pushShift_of_le`, `Canon.CraneYetter.pushShift_of_mem`: its values at the
  two ends of a finger.
-/

open Set Real Topology Filter

noncomputable section

namespace Canon.CraneYetter

open ChainMail

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {β : Type*} [DecidableEq β] (L L' : List β)

/-- Where a push sends the height `24` along a side at the depth `v`: to the tilted disc in which
its pair is joined. -/
def pushTarget (x : β) (v : ℝ) : ℝ :=
  if L'.idxOf x % 2 = 0 then joinHeight L' + v / 4
  else 2 * archHeight L' - joinHeight L' - v / 4

/-- The share of a push at a height: none below `23`, all from `119/5` to `2401/100`. -/
def pushHat (T s : ℝ) : ℝ :=
  max 0 (min 1 (min ((s - 23) / (4 / 5)) ((T + 11 / 100 - s) / (T - 239 / 10))))

/-- The share of a push at a point of the disc of a side: all near the middle, none near the
edge. -/
def pushWeight (u v : ℝ) : ℝ := max 0 (min 1 ((11 / 100 - max |u| |v|) * (100 / 3)))

/-- A push in the coordinates of its side. -/
def pushShift (x : β) (p : E) : E :=
  !₂[p 0, p 1 + pushWeight (p 0) (p 2) *
    ((pushTarget L' x (p 2) - 24) * pushHat (pushTarget L' x (p 2)) (p 1)), p 2]

/-- Outside this box a push is the identity. -/
def pushBox : Set E :=
  {p | |p 0| ≤ 11 / 100 ∧ p 1 ∈ Icc 22 (stepStart L'.length + 63 / 2) ∧ |p 2| ≤ 11 / 100}

variable {L L'}

theorem pushTarget_mem (x : β) {v : ℝ} (hv : |v| ≤ 1 / 8) :
    25 ≤ pushTarget L' x v ∧ pushTarget L' x v + 11 / 100 ≤ stepStart L'.length + 63 / 2 := by
  have := twentyFive_le_stepStart L'.length
  obtain ⟨h0, h1⟩ := abs_le.1 hv
  unfold pushTarget
  simp only [archHeight, joinHeight]
  split_ifs <;> constructor <;> linarith

theorem pushHat_eq_zero {T s : ℝ} (hT : 25 ≤ T) (hs : s ≤ 23 ∨ T + 11 / 100 ≤ s) :
    pushHat T s = 0 :=
  max_eq_left ((min_le_right _ _).trans <| hs.elim
    (fun h => (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)))
    fun h => (min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))

theorem pushWeight_eq_zero {u v : ℝ} (h : 11 / 100 ≤ |u| ∨ 11 / 100 ≤ |v|) :
    pushWeight u v = 0 :=
  max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonpos_of_nonneg
    (by rcases h with h | h <;> linarith [le_max_left |u| |v|, le_max_right |u| |v|])
    (by norm_num)))

/-- A push keeps the order along the side. -/
theorem strictMono_push {T w : ℝ} (h : w = 0 ∨ 25 ≤ T) (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    StrictMono fun s => s + w * ((T - 24) * pushHat T s) := by
  rcases h with rfl | hT
  · exact fun s s' hs => by simpa using hs
  intro s s' hs
  have hd : 0 ≤ (s' - s) / (T - 239 / 10) := div_nonneg (by linarith) (by linarith)
  have key : pushHat T s ≤ pushHat T s' + (s' - s) / (T - 239 / 10) := by
    unfold pushHat
    rw [max_add, min_add, min_add]
    refine max_le_max (by linarith) (min_le_min (by linarith) (min_le_min ?_ ?_))
    · have : (s - 23) / (4 / 5) ≤ (s' - 23) / (4 / 5) :=
        div_le_div_of_nonneg_right (by linarith) (by norm_num)
      linarith
    · rw [← add_div]
      exact le_of_eq (by ring)
  have hlt : (T - 24) * ((s' - s) / (T - 239 / 10)) < s' - s := by
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left key (mul_nonneg h0 (show 0 ≤ T - 24 by linarith))
  have h5 := mul_le_mul_of_nonneg_right h1
    (mul_nonneg (show 0 ≤ T - 24 by linarith) hd)
  simp only
  nlinarith

theorem pushWeight_mem (u v : ℝ) : pushWeight u v ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem pushWeight_eq_zero_or (x : β) (u v : ℝ) :
    pushWeight u v = 0 ∨ 25 ≤ pushTarget L' x v := by
  rcases le_or_gt (11 / 100) |v| with h | h
  · exact .inl (pushWeight_eq_zero (.inr h))
  · exact .inr (pushTarget_mem x (by linarith)).1

theorem continuous_pushShift (x : β) : Continuous (pushShift L' x) := by
  have hT : Continuous (pushTarget L' x) := by
    unfold pushTarget
    split_ifs <;> fun_prop
  have hp : ∀ i, Continuous fun p : E => p i := fun i => PiLp.continuous_apply 2 _ i
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hp 0
  · refine continuous_iff_continuousAt.2 fun p => ?_
    rcases eq_or_ne (pushTarget L' x (p 2) - 239 / 10) 0 with h | h
    · have hv : 11 / 100 < |p 2| := by
        by_contra hv
        linarith [(pushTarget_mem (L' := L') x (show |p 2| ≤ 1 / 8 by linarith [not_lt.1 hv])).1]
      exact (hp 1).continuousAt.congr (Filter.eventuallyEq_of_mem
        ((isOpen_lt continuous_const (hp 2).abs).mem_nhds hv) fun q hq => by
          simp [pushWeight_eq_zero (.inr (le_of_lt hq))])
    · unfold pushWeight pushHat
      simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      fun_prop (disch := assumption)
  · exact hp 2

/-- A push fixes what is outside its box. -/
theorem pushShift_of_notMem (x : β) {p : E} (hp : p ∉ pushBox L') : pushShift L' x p = p := by
  have key : pushWeight (p 0) (p 2) *
      ((pushTarget L' x (p 2) - 24) * pushHat (pushTarget L' x (p 2)) (p 1)) = 0 := by
    rcases pushWeight_eq_zero_or (L' := L') x (p 0) (p 2) with h | h
    · rw [h, zero_mul]
    by_cases h0 : |p 0| ≤ 11 / 100 ∧ |p 2| ≤ 11 / 100
    · have hmax := (pushTarget_mem (L' := L') x (show |p 2| ≤ 1 / 8 by linarith [h0.2])).2
      rw [pushHat_eq_zero h, mul_zero, mul_zero]
      by_contra hc
      rw [not_or, not_le, not_le] at hc
      exact hp ⟨h0.1, ⟨by linarith, by linarith⟩, h0.2⟩
    · rw [pushWeight_eq_zero, zero_mul]
      rw [not_and_or, not_le, not_le] at h0
      exact h0.imp le_of_lt le_of_lt
  ext i
  fin_cases i <;> simp [pushShift, key]

/-- Below the height `23` a push fixes everything. -/
theorem pushShift_of_le (x : β) {p : E} (hs : p 1 ≤ 23) : pushShift L' x p = p := by
  ext i
  fin_cases i <;> simp [pushShift]
  rcases pushWeight_eq_zero_or (L' := L') x (p 0) (p 2) with h | h
  · exact .inl h
  · exact .inr (.inr (pushHat_eq_zero h (.inl hs)))

/-- Near the height `24` a push moves the middle of the disc of a side rigidly. -/
theorem pushShift_of_mem (x : β) {p : E} (hu : |p 0| ≤ 2 / 25) (hv : |p 2| ≤ 2 / 25)
    (hs : p 1 ∈ Icc (119 / 5) (2401 / 100)) :
    pushShift L' x p = !₂[p 0, pushTarget L' x (p 2) + (p 1 - 24), p 2] := by
  have hw : pushWeight (p 0) (p 2) = 1 := by
    rw [pushWeight, min_eq_left, max_eq_right zero_le_one]
    linarith [max_le hu hv]
  have hT := (pushTarget_mem (L' := L') x (show |p 2| ≤ 1 / 8 by linarith)).1
  have hh : pushHat (pushTarget L' x (p 2)) (p 1) = 1 := by
    rw [pushHat, min_eq_left, max_eq_right zero_le_one]
    refine le_min ?_ ?_
    · rw [one_le_div (by norm_num)]
      linarith [hs.1]
    · rw [one_le_div (by linarith)]
      linarith [hs.2]
  ext i
  fin_cases i <;> simp [pushShift, hw, hh]
  ring

/-- A push is a homeomorphism of the domain of its side. -/
theorem exists_pushHomeomorph (x : β) :
    ∃ r : sideDomain L' ≃ₜ sideDomain L', ∀ p, (r p : E) = pushShift L' x p := by
  have hmono := fun u v : ℝ => strictMono_push (pushWeight_eq_zero_or (L' := L') x u v)
    (pushWeight_mem u v).1 (pushWeight_mem u v).2
  have hc := continuous_pushShift (L' := L') x
  have hinj : Function.Injective (pushShift L' x) := fun p q e => by
    have e0 : p 0 = q 0 := by simpa [pushShift] using congrArg (fun a : E => a 0) e
    have e2 : p 2 = q 2 := by simpa [pushShift] using congrArg (fun a : E => a 2) e
    have e1 := congrArg (fun a : E => a 1) e
    simp only [pushShift, Matrix.cons_val_one, Matrix.cons_val_zero, e0, e2] at e1
    ext i
    fin_cases i
    exacts [e0, (hmono _ _).injective e1, e2]
  have hmem : ∀ p : E, pushShift L' x p ∈ sideDomain L' ↔ p ∈ sideDomain L' := fun p => by
    have hB : 2 * archHeight L' - stepStart L'.length = stepStart L'.length + 32 := by
      simp only [archHeight]
      ring
    set q : E := !₂[p 0, stepStart L'.length + 32, p 2] with hq
    have hfix := congrArg (fun a : E => a 1) (pushShift_of_notMem (L' := L') x (p := q) fun h => by
      have := h.2.1.2
      simp [hq] at this
      linarith)
    simp only [pushShift, hq, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val] at hfix
    have := (hmono (p 0) (p 2)).lt_iff_lt (a := p 1) (b := stepStart L'.length + 32)
    simp only [hfix] at this
    simp only [sideDomain, hB, mem_ofPred_eq, pushShift, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val, this]
  have hsurj : Function.Surjective (pushShift L' x) := fun q => by
    have hcs : Continuous fun s => pushShift L' x !₂[q 0, s, q 2] := hc.comp (by fun_prop)
    have hfix : ∀ᶠ s in atTop, pushShift L' x !₂[q 0, s, q 2] 1 = s := by
      filter_upwards [eventually_gt_atTop (stepStart L'.length + 63 / 2)] with s hs
      rw [pushShift_of_notMem x fun h => absurd h.2.1.2 (by simpa using hs)]
      simp
    have hfix' : ∀ᶠ s in atBot, pushShift L' x !₂[q 0, s, q 2] 1 = s := by
      filter_upwards [eventually_le_atBot 23] with s hs
      rw [pushShift_of_le x (by simpa using hs)]
      simp
    obtain ⟨s, hs⟩ := ((PiLp.continuous_apply 2 _ 1).comp hcs).surjective
      (tendsto_id.congr' (hfix.mono fun s h => h.symm))
      (tendsto_id.congr' (hfix'.mono fun s h => h.symm)) (q 1)
    refine ⟨!₂[q 0, s, q 2], ?_⟩
    ext i
    fin_cases i
    exacts [by simp [pushShift], hs, by simp [pushShift]]
  let h : E ≃ₜ E := (Equiv.ofBijective _ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hc
    fun U hU => isOpen_image_of_continuousOn_injOn hU hc.continuousOn hinj.injOn
  exact ⟨h.subtype fun p => (hmem p).symm, fun p => rfl⟩

omit [DecidableEq β] in
theorem isCompact_pushBox : IsCompact {p : sideDomain L' | (p : E) ∈ pushBox L'} := by
  have hp : ∀ i, Continuous fun p : E => p i := fun i => PiLp.continuous_apply 2 _ i
  have hsub : pushBox L' ⊆ sideDomain L' := fun p hp => ⟨by linarith [hp.1],
    by simp only [archHeight]; linarith [hp.2.1.2], by linarith [hp.2.2]⟩
  rw [show {p : sideDomain L' | (p : E) ∈ pushBox L'} = Subtype.val ⁻¹' pushBox L' from rfl,
    IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
    inter_eq_right.2 hsub]
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le (hp 0).abs continuous_const).inter ((isClosed_Icc.preimage (hp 1)).inter
      (isClosed_le (hp 2).abs continuous_const))
  · refine (Metric.isBounded_closedBall (x := (0 : E))
      (r := stepStart L'.length + 40)).subset fun p hp' => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three,
      sqrt_le_left (by linarith [twentyFive_le_stepStart L'.length])]
    obtain ⟨a, ⟨b, b'⟩, c⟩ := hp'
    have hS := twentyFive_le_stepStart L'.length
    simp only [norm_eq_abs]
    nlinarith [abs_nonneg (p 0), abs_nonneg (p 2), sq_abs (p 1)]

/-- **The push of the sides of different pairs.** -/
theorem exists_push (hp : L.Perm L') (hn : L'.Nodup) (s : Finset β) (hs : ∀ x ∈ s, x ∈ L)
    (hpairs : (s : Set β).Pairwise fun x y => L'.idxOf x / 2 ≠ L'.idxOf y / 2) :
    ∃ ψ : E ≃ₜ E,
      (∀ x ∈ s, ∀ p ∈ sideDomain L',
        ψ (sideCurve L L' x p) = sideCurve L L' x (pushShift L' x p)) ∧
      ∀ z, (∀ x ∈ s, ∀ p ∈ sideDomain L', p ∈ pushBox L' → z ≠ sideCurve L L' x p) → ψ z = z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl E, by simp, fun z _ => rfl⟩
  | insert a s ha ih =>
    obtain ⟨ψ, h1, h2⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
      (hpairs.mono (by simp))
    obtain ⟨r, hr⟩ := exists_pushHomeomorph (L' := L') a
    obtain ⟨φ, hφ, hφ'⟩ := exists_homeomorph_extend
      (isOpenEmbedding_sideCurve hp hn (hs a (Finset.mem_insert_self a s))) r
      (isCompact_pushBox (L' := L')) fun p hp' => Subtype.ext (by
        rw [hr]; exact pushShift_of_notMem a hp')
    have apart : ∀ x ∈ s, ∀ p ∈ sideDomain L', ∀ q ∈ sideDomain L',
        sideCurve L L' x p ≠ sideCurve L L' a q := fun x hx p hpd q hqd e => by
      have hne : x ≠ a := fun h => ha (h ▸ hx)
      obtain ⟨rfl, -⟩ | ⟨-, h, -⟩ := sideCurve_meet hp hn (hs x (Finset.mem_insert_of_mem hx))
        (hs a (Finset.mem_insert_self a s)) hpd hqd e
      · exact hne rfl
      · exact hpairs (by simp [hx]) (by simp) hne h
    refine ⟨φ.trans ψ, fun x hx p hpd => ?_, fun z hz => ?_⟩
    · rw [Homeomorph.trans_apply]
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · have h := hφ ⟨p, hpd⟩
        simp only [domRestrict_apply, hr] at h
        rw [h]
        exact h2 _ fun y hy q hq _ => (apart y hy q hq _ (by
          rw [← hr ⟨p, hpd⟩]; exact Subtype.prop _)).symm
      · rw [hφ', h1 x hx' p hpd]
        rintro ⟨q, -, hq⟩
        exact apart x hx' p hpd q q.2 hq.symm
    · rw [Homeomorph.trans_apply, hφ', h2 z fun x hx => hz x (Finset.mem_insert_of_mem hx)]
      rintro ⟨q, hq, rfl⟩
      exact hz a (Finset.mem_insert_self a s) q q.2 hq rfl

end Canon.CraneYetter

end
