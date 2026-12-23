/-
No polygon of a lightest surface given by chord systems meets a gap twice.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Contract
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Stacks

/-!
# A polygon meets a gap once

For two polygons between the same levels, the parity of the points of one before a point of the
other is the same at all points of the other.  So two points of one gap on one polygon that are
closest among such pairs have nothing of the surface between them, and a band at their level cuts
the polygon into two and leaves a chord inside the gap.  A lightest surface has none.

## Main results

* `LowDimensionalTopology.Matching.Sheet.countBefore_eq_of_circle`: the parity along a polygon.
* `LowDimensionalTopology.Matching.Sheet.IsMinimal.not_circle_of_gap`: two points of one gap on one side of
  a level lie on different polygons.
* `LowDimensionalTopology.Matching.Sheet.IsMinimal.eq_of_mate_succ`: the partners of an interior point
  before and after a change lie in different gaps.
-/

namespace LowDimensionalTopology.Matching

open Equiv StateCircles Finset

variable {n : ℕ} [NeZero n] {R : Rim n}

namespace Sheet

variable (S : Sheet R)

/-- The parity of the flags in a set that lie before a flag on its level and side. -/
noncomputable def countBefore (Q : R.Flag S.pts → Prop) (u : R.Flag S.pts) : ZMod 2 :=
  letI := Fintype.ofFinite (R.Flag S.pts)
  letI := Classical.decPred Q
  ∑ v, if Q v ∧ v.1.1 = u.1.1 ∧ v.1.2.2 = u.1.2.2 ∧ R.key v.1.2.1 < R.key u.1.2.1 then 1 else 0

/-- **Along a polygon outside a union of polygons the parity of that union before a point does
not change.** -/
theorem countBefore_eq_of_circle (Q : R.Flag S.pts → Prop)
    (h₁ : ∀ v, Q (R.changeSide S.pts v) ↔ Q v) (h₀ : ∀ v, Q (S.changeEnd v) ↔ Q v)
    {φ ψ : R.Flag S.pts} (h : circleSetoid (R.changeSide S.pts) S.changeEnd φ ψ) (hφ : ¬ Q φ) :
    S.countBefore Q ψ = S.countBefore Q φ := by
  classical
  let := Fintype.ofFinite (R.Flag S.pts)
  suffices hle : circleSetoid (R.changeSide S.pts) S.changeEnd ≤ Setoid.ker fun u =>
      if Q u then (none : Option (ZMod 2)) else some (S.countBefore Q u) by
    have e := Setoid.ker_def.1 (hle h)
    by_cases hψ : Q ψ <;> simp [hφ, hψ] at e
    exact e.symm
  refine circleSetoid_le (fun u => ?_) (fun u => ?_) <;> rw [Setoid.ker_def]
  · simp only [h₁]
    refine if_congr Iff.rfl rfl (congrArg some ?_)
    simp only [countBefore]
    refine Eq.trans ?_ (Equiv.sum_comp (R.changeSide S.pts) _)
    refine sum_congr rfl fun v _ => ?_
    obtain ⟨⟨k, p, b⟩, hu⟩ := u
    obtain ⟨⟨k', q, b'⟩, hv⟩ := v
    have hkey : ∀ p q : Point n, R.key (next.symm p) < R.key (next.symm q) ↔ R.key p < R.key q :=
      fun p q => by simpa using (R.key_next_lt_iff (next.symm p) (next.symm q)).symm
    cases b <;> cases b' <;>
      simp [Rim.changeSide_val, Rim.stepFlag, h₁, R.key_next_lt_iff, hkey]
  · simp only [h₀]
    by_cases hu : Q u
    · simp [hu]
    simp only [if_neg hu, Option.some.injEq]
    obtain ⟨⟨k, p, b⟩, hp, hb⟩ := u
    set m := S.mate k p with hm
    have hne : ∀ v : R.Flag S.pts, Q v → v.1.1 = k → v.1.2.2 = b →
        v.1.2.1 ≠ p ∧ v.1.2.1 ≠ m := by
      intro v hQ hk hb'
      refine ⟨fun e => hu ?_, fun e => hu ?_⟩
      · convert hQ using 1
        exact Subtype.ext (Prod.ext hk.symm (Prod.ext e.symm hb'.symm))
      · rw [← h₀]
        convert hQ using 1
        exact Subtype.ext (Prod.ext hk.symm (Prod.ext e.symm hb'.symm))
    rw [← sub_eq_zero, CharTwo.sub_eq_add]
    simp only [countBefore, changeEnd_val, ← hm, ← sum_add_distrib]
    refine (sum_congr rfl fun v _ => ?_).trans ((sum_filter (fun v : R.Flag S.pts =>
      Q v ∧ v.1.1 = k ∧ v.1.2.2 = b)
      fun v => if R.side p m v.1.2.1 = true then (1 : ZMod 2) else 0).symm.trans ?_)
    · by_cases hv : Q v ∧ v.1.1 = k ∧ v.1.2.2 = b
      · obtain ⟨hQ, rfl, rfl⟩ := hv
        obtain ⟨hne₁, hne₂⟩ := hne v hQ rfl rfl
        rcases (R.key_injective.ne hne₁).lt_or_gt with h | h <;>
          rcases (R.key_injective.ne hne₂).lt_or_gt with h' | h' <;>
            simp [Rim.side, hQ, h, h', h.not_gt, h'.not_gt, CharTwo.add_self_eq_zero]
      · rw [if_neg hv, if_neg fun e => hv ⟨e.1, e.2.1, e.2.2.1⟩,
          if_neg fun e => hv ⟨e.1, e.2.1, e.2.2.1⟩, add_zero]
    refine sum_involution (fun v _ => S.changeEnd v) (fun v hv => ?_) (fun v _ _ => ?_)
      (fun v hv => ?_) fun v _ => S.changeEnd.left_inv v
    · obtain ⟨hQ, rfl, rfl⟩ := (mem_filter.1 hv).2
      rw [changeEnd_val]
      obtain ⟨hne₁, hne₂⟩ := hne v hQ rfl rfl
      simp only [hm] at hne₂ ⊢
      rw [S.side_mate hp v.2.1 hne₁ hne₂]
      exact CharTwo.add_self_eq_zero _
    · exact S.isBorderedSurface.ne₀ v
    · simpa [h₀, changeEnd_val] using (mem_filter.1 hv).2

variable {S}

/-- **No polygon of a lightest surface meets a gap twice.**  Flags at two interior points of one
gap, on one level and side, lie on different polygons. -/
theorem IsMinimal.not_circle_of_gap (hS : S.IsMinimal) {k : ZMod n} {b : Bool} {g : Fin n}
    {i j : ℤ} (hij : i ≠ j) {φ ψ : R.Flag S.pts} (hφ : φ.1 = (k, .inl (g, i), b))
    (hψ : ψ.1 = (k, .inl (g, j), b)) :
    ¬ circleSetoid (R.changeSide S.pts) S.changeEnd φ ψ := by
  classical
  let θ := circleSetoid (R.changeSide S.pts) S.changeEnd
  intro hc
  wlog hlt : i < j generalizing i j φ ψ
  · exact this hij.symm hψ hφ (θ.symm' hc) (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  clear hij
  induction hd : (j - i).toNat using Nat.strong_induction_on generalizing i j φ ψ with
  | _ d ih =>
    have hmem : ∀ {l : ℤ} {u : R.Flag S.pts}, u.1 = (k, .inl (g, l), b) → (g, l) ∈ S.pts :=
      fun {l u} hu => (R.inl_mem_levelPts S.pts k).1 (by simpa [hu] using u.2.1)
    by_cases hgap : ∀ l, (g, l) ∈ S.pts → ¬ (i < l ∧ l < j)
    · -- a band at neighbours leaves a chord inside the gap
      have hne := hS.mate_inl_ne (k := k) (hmem hφ) j
      have hband := canBand_of_adjacent (hmem hφ) (hmem hψ) hlt hgap hne
      have hsph := isSpherical_band_of_circle hS.1 hband hφ hψ hc fun e => ?_
      · exact IsMinimal.mate_inl_ne (S := S.band _ _ _ hband) ⟨hsph, hS.2⟩ (hmem hφ) j
          hband.bandMate_apply.1
      · have hins : R.before S.pts k b (.inl (g, j)) =
            insert (.inl (g, i)) (R.before S.pts k b (.inl (g, i))) := by
          ext q
          simp only [Rim.before, mem_filter, mem_insert]
          constructor
          · rintro ⟨hq, hm, hlt'⟩
            by_cases hqi : q = .inl (g, i)
            · exact .inl hqi
            refine .inr ⟨hq, hm, (R.key_injective.ne hqi).lt_or_gt.resolve_right fun h' => ?_⟩
            obtain ⟨l, rfl, hl⟩ := R.exists_inl_of_between h' hlt'
            exact hgap l ((R.inl_mem_levelPts S.pts k).1 hq) hl
          · have hkey := (R.key_inl_lt_iff (x := (g, i)) (y := (g, j)) rfl).2 hlt
            rintro (rfl | ⟨hq, hm, h'⟩)
            exacts [⟨hband.mem_left, R.meets_inl _ _, hkey⟩, ⟨hq, hm, h'.trans hkey⟩]
        have hnot : (Sum.inl (g, i) : Point n) ∉ R.before S.pts k b (.inl (g, i)) := by
          simp [Rim.before]
        simp only [Rim.sign, hφ, hψ, hins, card_insert_of_notMem hnot, Nat.odd_add_one,
          decide_not] at e
        revert e
        cases b <;> cases decide (Odd (R.before S.pts k _ (.inl (g, i))).card) <;> simp
    -- a point between gives a closer pair or changes the parity of its polygon
    push Not at hgap
    obtain ⟨l, hl, hil, hlj⟩ := hgap
    let v : R.Flag S.pts :=
      ⟨(k, .inl (g, l), b), (R.inl_mem_levelPts S.pts k).2 hl, R.meets_inl _ _⟩
    by_cases hv : θ φ v
    · exact ih _ (by omega) hφ (ψ := v) rfl hv hil rfl
    have hQ : ∀ u w, θ u w → (θ v w ↔ θ v u) := fun u w h =>
      ⟨fun e => θ.trans' e (θ.symm' h), fun e => θ.trans' e h⟩
    have heq := S.countBefore_eq_of_circle (θ v)
      (fun u => hQ _ _ (circleSetoid_left _ _ u)) (fun u => hQ _ _ (circleSetoid_right _ _ u)) hc
      fun e => hv (θ.symm' e)
    have hsum : S.countBefore (θ v) ψ = S.countBefore (θ v) φ + 1 := by
      let := Fintype.ofFinite (R.Flag S.pts)
      rw [countBefore, countBefore, ← Fintype.sum_ite_eq' v fun _ => (1 : ZMod 2),
        ← sum_add_distrib]
      refine sum_congr rfl fun w _ => ?_
      by_cases hw : θ v w ∧ w.1.1 = k ∧ w.1.2.2 = b
      swap
      · rw [if_neg fun e => hw ⟨e.1, by simpa [hψ] using e.2.1, by simpa [hψ] using e.2.2.1⟩,
          if_neg fun e => hw ⟨e.1, by simpa [hφ] using e.2.1, by simpa [hφ] using e.2.2.1⟩,
          if_neg, add_zero]
        rintro rfl
        exact hw ⟨θ.refl' v, rfl, rfl⟩
      obtain ⟨hw, hk, hb⟩ := hw
      simp only [hφ, hψ, hw, hk, hb, true_and]
      by_cases hwv : w = v
      · subst hwv
        simp [v, R.key_inl_lt_iff, hil.not_gt, hlj]
      have hwi : w.1.2.1 ≠ .inl (g, i) := fun e => hv (by
        have : w = φ := Subtype.ext (by rw [hφ]; exact Prod.ext hk (Prod.ext e hb))
        exact θ.symm' (this ▸ hw))
      rw [if_neg hwv, add_zero]
      rcases (R.key_injective.ne hwi).lt_or_gt with h | h
      · rw [if_pos h, if_pos (h.trans ((R.key_inl_lt_iff (x := (g, i)) (y := (g, j)) rfl).2 hlt))]
      rw [if_neg h.not_gt, if_neg fun h' => ?_]
      obtain ⟨l', e, hil', hlj'⟩ := R.exists_inl_of_between h h'
      have hw' : w.1 = (k, .inl (g, l'), b) := Prod.ext hk (Prod.ext e hb)
      rcases lt_trichotomy l l' with hll | rfl | hll
      · exact ih _ (by omega) (φ := v) (ψ := w) rfl hw' hw hll rfl
      · exact hwv (Subtype.ext hw')
      · exact ih _ (by omega) (φ := w) (ψ := v) hw' rfl (θ.symm' hw) hll rfl
    rw [heq] at hsum
    exact one_ne_zero (add_eq_left.1 hsum.symm)

/-- **A change leads to another gap.**  If the partners of an interior point on two successive
levels lie in one gap, they are equal. -/
theorem IsMinimal.eq_of_mate_succ (hS : S.IsMinimal) {k : ZMod n} {x : Fin n × ℤ} (hx : x ∈ S.pts)
    {g : Fin n} {i j : ℤ} (h₁ : S.mate k (.inl x) = .inl (g, i))
    (h₂ : S.mate (k + 1) (.inl x) = .inl (g, j)) : i = j := by
  by_contra hij
  let θ := circleSetoid (R.changeSide S.pts) S.changeEnd
  let u : R.Flag S.pts := ⟨(k, .inl x, true), (R.inl_mem_levelPts S.pts k).2 hx, R.meets_inl _ _⟩
  let φ : R.Flag S.pts := S.changeEnd u
  let ψ : R.Flag S.pts := R.changeSide S.pts (S.changeEnd (R.changeSide S.pts u))
  refine hS.not_circle_of_gap (φ := φ) (ψ := ψ) (k := k) (b := true) (g := g) hij ?_ ?_ ?_
  · simp [φ, u, changeEnd_val, h₁]
  · simp [ψ, u, changeEnd_val, Rim.changeSide_val, Rim.stepFlag, h₂]
  · exact θ.trans' (θ.symm' (circleSetoid_right _ _ u)) (θ.trans' (circleSetoid_left _ _ u)
      (θ.trans' (circleSetoid_right _ _ _) (circleSetoid_left _ _ _)))

end Sheet

end LowDimensionalTopology.Matching
