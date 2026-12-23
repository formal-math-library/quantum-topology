import Canon.Lemmas.StateCircles.CableDelete
import Canon.Lemmas.StateCircles.TwoCycles
import Canon.Lemmas.Perm.FirstReturn
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting the curves of a cable with deleted copies

In the setting of `Canon.Lemmas.StateCircles.CableDelete`, the closed curves of the smoothing by
`a` of the cable in which the strand through `d` is drawn `w d` times are compared with those of
the `N`-th cable: their number is at most that of the `N`-th cable plus half the number of
crossings of kept strands with deleted ones, and smaller when some strand has lost copies.

* `StateCircles.Cable.card_cycles_delete_le`, `StateCircles.Cable.card_cycles_delete_lt`: the
  count, for darts embedded in the `N`-th cable.
* `StateCircles.Cable.card_cycles_weighted_le`, `StateCircles.Cable.card_cycles_weighted_lt`: the
  count, for darts named by a dart of the base diagram and two positions.
-/

namespace StateCircles

namespace Cable

open Equiv

section Count

variable {H : Type*} {a : H → H} {w : H → ℕ} {N : ℕ}

/-- A strand without copies has no kept copy. -/
theorem not_kept_of_eq_zero {d : H} (h0 : w d = 0) (r : Fin N) : ¬ Kept w N d r := by
  rintro ⟨h1, h2⟩
  omega

/-- The positions in a window of length `k` starting at `m`, among `N` positions, number `k`. -/
theorem card_filter_window (m k : ℕ) (hmk : m + k ≤ N) :
    (Finset.univ.filter fun r : Fin N => m ≤ (r : ℕ) ∧ (r : ℕ) < m + k).card = k := by
  have h1 : (Finset.univ.filter fun r : Fin N => m ≤ (r : ℕ) ∧ (r : ℕ) < m + k) =
      (Finset.Ico m (m + k)).attachFin (fun i hi => by
        rw [Finset.mem_Ico] at hi
        omega) := by
    ext r
    rw [Finset.mem_filter, Finset.mem_attachFin, Finset.mem_Ico]
    exact ⟨fun hr => hr.2, fun hr => ⟨Finset.mem_univ _, hr⟩⟩
  rw [h1, Finset.card_attachFin, Nat.card_Ico]
  omega

/-- A pair of conditions on the row and on the column of the darts at each base dart is met by
as many darts of the cable as the sum over the base darts of the products of the numbers of rows
and of columns that meet them. -/
theorem card_filter_row_col [Fintype H] (p q : H → Fin N → Prop) [∀ d, DecidablePred (p d)]
    [∀ d, DecidablePred (q d)] :
    (Finset.univ.filter fun x : H × Fin N × Fin N => p x.1 x.2.1 ∧ q x.1 x.2.2).card =
      ∑ d, (Finset.univ.filter (p d)).card * (Finset.univ.filter (q d)).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_prod_type, Finset.card_filter, Finset.card_filter, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases hp : p d r <;> by_cases hq : q d s <;> simp [hp, hq]

end Count

section Delete

variable {H : Type*} {α a b : H → H} {t : H → Bool} {w : H → ℕ} {N : ℕ} (h : IsBase α a b t)
  (hw : IsWeight α a b w N)

include hw in
/-- The strand through `d` has `w d` kept copies. -/
theorem card_filter_kept (d : H) :
    (Finset.univ.filter fun r : Fin N => Kept w N d r).card = w d := by
  have h1 := hw.two_mul_margin d
  exact card_filter_window (margin w N d) (w d) (by omega)

include hw in
/-- The strand through `d` has `N - w d` deleted copies. -/
theorem card_filter_not_kept (d : H) :
    (Finset.univ.filter fun r : Fin N => ¬ Kept w N d r).card = N - w d := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (fun r : Fin N => Kept w N d r)
  rw [card_filter_kept hw d, Finset.card_univ, Fintype.card_fin] at h1
  omega

include hw in
/-- The darts on a kept row and a deleted column number `w d * (N - w (a d))`, summed over the
base darts `d`. -/
theorem card_filter_kept_not_kept [Fintype H] :
    (Finset.univ.filter fun x : H × Fin N × Fin N =>
        Kept w N x.1 x.2.1 ∧ ¬ Kept w N (a x.1) x.2.2).card = ∑ d, w d * (N - w (a d)) := by
  rw [card_filter_row_col (fun d r => Kept w N d r) (fun d s => ¬ Kept w N (a d) s)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [card_filter_kept hw d, card_filter_not_kept hw (a d)]

include hw in
/-- The darts on a kept row at base darts singled out by `P` number `N` times the number of
copies of the strands through these base darts. -/
theorem card_filter_kept_and [Fintype H] (P : H → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x : H × Fin N × Fin N => Kept w N x.1 x.2.1 ∧ P x.1).card =
      (∑ d ∈ Finset.univ.filter P, w d) * N := by
  have h1 : (Finset.univ.filter fun x : H × Fin N × Fin N => Kept w N x.1 x.2.1 ∧ P x.1) =
      Finset.univ.filter fun x : H × Fin N × Fin N =>
        (P x.1 ∧ Kept w N x.1 x.2.1) ∧ (fun (_ : H) (_ : Fin N) => True) x.1 x.2.2 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact and_comm
  rw [h1, card_filter_row_col (fun d r => P d ∧ Kept w N d r) (fun _ _ => True),
    Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ, Fintype.card_fin]
  by_cases hP : P d
  · rw [if_pos hP]
    have h2 : (Finset.univ.filter fun r : Fin N => P d ∧ Kept w N d r) =
        Finset.univ.filter fun r : Fin N => Kept w N d r := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hr => hr.2, fun hr => ⟨hP, hr⟩⟩
    rw [h2, card_filter_kept hw d]
  · rw [if_neg hP]
    have h2 : (Finset.univ.filter fun r : Fin N => P d ∧ Kept w N d r) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun hr => hP hr.1
    rw [h2, Finset.card_empty]

include h hw in
/-- At a base dart whose other strand has no copies, and likewise along its strand, the arc of a
dart of the cable leads to a dart that is not live. -/
theorem not_live_edge_of_forall (P : H → Prop) (hPα : ∀ d, P (α d) ↔ P d)
    (hPw : ∀ d, P d → w (a d) = 0) (x : H × Fin N × Fin N) (hx : P x.1) :
    ¬ Live a w N (edge α a b t N x) := by
  obtain ⟨d, r, s⟩ := x
  by_cases hs : (s : ℕ) = 0
  · have e1 : edge α a b t N (d, r, s) = (α d, flip α t N d r, s) := dif_pos hs
    rw [e1]
    exact fun hl => not_kept_of_eq_zero (hPw (α d) ((hPα d).2 hx)) s hl.2
  · have e1 : edge α a b t N (d, r, s) =
        (a (b d), r.rev, ⟨N - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩) := dif_neg hs
    rw [e1]
    intro hl
    have h2 : Kept w N (a (a (b d))) ⟨N - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩ := hl.2
    rw [h.a_a] at h2
    exact not_kept_of_eq_zero ((hw.w_b h d).trans (hPw d hx)) _ h2

include h hw in
/-- A step after the deletion from a base dart singled out by `P` leads to such a base dart. -/
theorem forall_delStepPerm (P : H → Prop) (hPα : ∀ d, P (α d) ↔ P d)
    (hPab : ∀ d, P (a (b d)) ↔ P d) (hPw : ∀ d, P d → w (a d) = 0) (x : H × Fin N × Fin N)
    (hx : P x.1) : P (delStepPerm h hw x).1 := by
  rw [delStepPerm_of_not_live h hw x (not_live_edge_of_forall h hw P hPα hPw x hx)]
  obtain ⟨d, r, s⟩ := x
  by_cases hs : (s : ℕ) = 0
  · rw [strandPerm_of_eq_zero h N d r s hs]
    exact (hPab (α d)).2 ((hPα d).2 hx)
  · rw [strandPerm_of_ne_zero h N d r s hs]
    exact hx

/-- **The hypotheses of the count.**  In the situation of
`StateCircles.Cable.card_cycles_delete_le`, the curves after the deletion return to the live
darts as `pG * eG` prescribes; the darts `W` on kept rows are stable; outside the set `Z` of
darts of `W` whose arc leads to a crossing with a deleted strand the step after the deletion is
the step of the `N`-th cable; the parity changes exactly on `Z`; the curves through the darts
`Z₂` of `Z` at base darts in `P` meet no live dart; and `Z`, `Z₂` have the stated numbers of
elements. -/
theorem exists_first_return_data [Fintype H] [DecidableEq H] {G : Type*}
    (eG pG : Perm G) (Ψ : G → H × Fin N × Fin N) (next : H → H)
    (hΨ : ∀ x, Live a w N (Ψ x))
    (hΨsurj : ∀ y, Live a w N y → ∃ x, Ψ x = y)
    (hp : ∀ x, Ψ (pG x) = pairA a N (Ψ x))
    (he : ∀ x, ((Ψ x).2.2 : ℕ) ≠ margin w N (a (Ψ x).1) → Ψ (eG x) = edge α a b t N (Ψ x))
    (he' : ∀ x, ((Ψ x).2.2 : ℕ) = margin w N (a (Ψ x).1) →
      (Ψ (eG x)).1 = next (Ψ x).1 ∧
      (Ψ (eG x)).2.1 = (if t (Ψ x).1 = t (next (Ψ x).1) then (Ψ x).2.1.rev else (Ψ x).2.1) ∧
      ((Ψ (eG x)).2.2 : ℕ) = margin w N (a (next (Ψ x).1)))
    (hnext : ∀ d, 0 < w d → 0 < w (a d) →
      ∃ j, (∀ i < j, w (a (α ((fun e => a (b (α e)))^[i] d))) = 0) ∧
        0 < w (a (α ((fun e => a (b (α e)))^[j] d))) ∧
        next d = α ((fun e => a (b (α e)))^[j] d))
    (P : H → Prop) [DecidablePred P] (hPα : ∀ d, P (α d) ↔ P d)
    (hPab : ∀ d, P (a (b d)) ↔ P d) (hPw : ∀ d, P d → w (a d) = 0) :
    ∃ W Z Z₂ : Finset (H × Fin N × Fin N),
      (∀ x, ∃ n : ℕ, 0 < n ∧ (delStepPerm h hw ^ n) (Ψ x) = Ψ ((pG * eG) x) ∧
        ∀ i : ℕ, 0 < i → i < n → (delStepPerm h hw ^ i) (Ψ x) ∉ Set.range Ψ) ∧
      (∀ u ∈ W, delStepPerm h hw u ∈ W) ∧ (∀ x, Ψ x ∈ W) ∧
      (∀ u ∈ Set.range Ψ, u ∉ Z → delStepPerm h hw u = stepPerm h N u ∧
        delStepPerm h hw u ∈ Set.range Ψ) ∧
      (∀ u ∈ W, delParity a w N (delStepPerm h hw u) =
        delParity a w N u + if u ∈ Z then 1 else 0) ∧
      Z₂ ⊆ Z ∧ (∀ u ∈ Z₂, ∀ v, (delStepPerm h hw).SameCycle u v → v ∉ Set.range Ψ) ∧
      Z.card = ∑ d, w d * (N - w (a d)) ∧
      Z₂.card = (∑ d ∈ Finset.univ.filter P, w d) * N := by
  have hrange : ∀ u, u ∈ Set.range Ψ → Live a w N u := by
    rintro u ⟨x, rfl⟩
    exact hΨ x
  refine ⟨Finset.univ.filter fun x => Kept w N x.1 x.2.1,
    Finset.univ.filter fun x => Kept w N x.1 x.2.1 ∧ ¬ Live a w N (edge α a b t N x),
    Finset.univ.filter fun x =>
      (Kept w N x.1 x.2.1 ∧ ¬ Live a w N (edge α a b t N x)) ∧ P x.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro x
    obtain ⟨n, hn, he1, hlt⟩ := first_return h hw Ψ eG pG next hΨ hp he he' hnext x
    exact ⟨n, hn, he1, fun i hi0 hin hmem => hlt i hi0 hin (hrange _ hmem)⟩
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨Finset.mem_univ _, (kept_delStepPerm h hw u).2 hu.2⟩
  · intro x
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (hΨ x).1⟩
  · intro u hu huZ
    have hl : Live a w N (edge α a b t N u) := by
      by_contra hl
      exact huZ (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hrange u hu).1, hl⟩)
    rw [delStepPerm_of_live h hw u hl]
    refine ⟨rfl, ?_⟩
    obtain ⟨y, hy⟩ := hΨsurj (stepPerm h N u) (by
      rw [stepPerm_apply]
      exact (live_pairA (w := w) h _).2 hl)
    exact ⟨y, hy⟩
  · intro u hu
    rw [Finset.mem_filter] at hu
    rw [delParity_delStepPerm h hw u hu.2]
    by_cases hl : Live a w N (edge α a b t N u)
    · have hZ : u ∉ Finset.univ.filter fun x =>
          Kept w N x.1 x.2.1 ∧ ¬ Live a w N (edge α a b t N x) := by
        rw [Finset.mem_filter]
        exact fun h' => h'.2.2 hl
      rw [if_pos hl, if_neg hZ]
    · have hZ : u ∈ Finset.univ.filter fun x =>
          Kept w N x.1 x.2.1 ∧ ¬ Live a w N (edge α a b t N x) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hu.2, hl⟩
      rw [if_neg hl, if_pos hZ]
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, hx.2.1⟩
  · intro u hu v huv
    rw [Finset.mem_filter] at hu
    have hS : ∀ x ∈ Finset.univ.filter fun x : H × Fin N × Fin N => Kept w N x.1 x.2.1 ∧ P x.1,
        delStepPerm h hw x ∈
          Finset.univ.filter fun x : H × Fin N × Fin N => Kept w N x.1 x.2.1 ∧ P x.1 := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, (kept_delStepPerm h hw x).2 hx.2.1,
        forall_delStepPerm h hw P hPα hPab hPw x hx.2.2⟩
    obtain ⟨k, hk⟩ := huv.exists_nat_pow_eq
    have hv := Perm.pow_apply_mem_of_forall_apply_mem (delStepPerm h hw) _ hS
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu.2.1.1, hu.2.2⟩) k
    rw [hk, Finset.mem_filter] at hv
    exact fun hmem => not_kept_of_eq_zero (hPw v.1 hv.2.2) v.2.2 (hrange v hmem).2
  · rw [← card_filter_kept_not_kept hw]
    refine Finset.card_equiv (edgePerm h N) fun x => ?_
    rw [Finset.mem_filter, Finset.mem_filter]
    have hk := kept_edge (α := α) (a := a) (b := b) (t := t) hw x
    have hl : Live a w N (edge α a b t N x) ↔
        Kept w N (edge α a b t N x).1 (edge α a b t N x).2.1 ∧
          Kept w N (a (edge α a b t N x).1) (edge α a b t N x).2.2 := Iff.rfl
    change _ ∧ _ ∧ ¬ Live a w N (edge α a b t N x) ↔
      _ ∧ Kept w N (edge α a b t N x).1 (edge α a b t N x).2.1 ∧
        ¬ Kept w N (a (edge α a b t N x).1) (edge α a b t N x).2.2
    rw [hl]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨Finset.mem_univ _, hk.2 h1, fun h3 => h2 ⟨hk.2 h1, h3⟩⟩
    · rintro ⟨-, h1, h2⟩
      exact ⟨Finset.mem_univ _, hk.1 h1, fun h3 => h2 h3.2⟩
  · rw [← card_filter_kept_and hw P]
    congr 1
    ext x
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨Finset.mem_univ _, h1.1, h2⟩
    · rintro ⟨-, h1, h2⟩
      exact ⟨Finset.mem_univ _, ⟨h1, not_live_edge_of_forall h hw P hPα hPw x h2⟩, h2⟩

include hw in
/-- **Curves after the deletion, embedded form.**  Let the live darts of the `N`-th cable be the
image of a finite set `G` under an injection `Ψ`, let the permutation `pG` of `G` correspond to
the smoothing by `a` and the permutation `eG` to the arcs of the cable after the deletion, as in
`StateCircles.Cable.first_return`.  Let `P` single out strands of the base diagram that meet only
strands without copies.  Then twice the number of cycles of `pG * eG`, plus `N` times the number
of copies on the strands in `P`, is at most twice the number of cycles of the smoothing by `a` of
the `N`-th cable plus the number of darts on kept rows and deleted columns. -/
theorem card_cycles_delete_le [Fintype H] [DecidableEq H] {G : Type*} [Finite G]
    (eG pG : Perm G) (Ψ : G → H × Fin N × Fin N) (next : H → H)
    (hΨinj : Function.Injective Ψ) (hΨ : ∀ x, Live a w N (Ψ x))
    (hΨsurj : ∀ y, Live a w N y → ∃ x, Ψ x = y)
    (hp : ∀ x, Ψ (pG x) = pairA a N (Ψ x))
    (he : ∀ x, ((Ψ x).2.2 : ℕ) ≠ margin w N (a (Ψ x).1) → Ψ (eG x) = edge α a b t N (Ψ x))
    (he' : ∀ x, ((Ψ x).2.2 : ℕ) = margin w N (a (Ψ x).1) →
      (Ψ (eG x)).1 = next (Ψ x).1 ∧
      (Ψ (eG x)).2.1 = (if t (Ψ x).1 = t (next (Ψ x).1) then (Ψ x).2.1.rev else (Ψ x).2.1) ∧
      ((Ψ (eG x)).2.2 : ℕ) = margin w N (a (next (Ψ x).1)))
    (hnext : ∀ d, 0 < w d → 0 < w (a d) →
      ∃ j, (∀ i < j, w (a (α ((fun e => a (b (α e)))^[i] d))) = 0) ∧
        0 < w (a (α ((fun e => a (b (α e)))^[j] d))) ∧
        next d = α ((fun e => a (b (α e)))^[j] d))
    (P : H → Prop) [DecidablePred P] (hPα : ∀ d, P (α d) ↔ P d)
    (hPab : ∀ d, P (a (b d)) ↔ P d) (hPw : ∀ d, P d → w (a d) = 0) :
    2 * Nat.card (Quotient (Perm.SameCycle.setoid (pG * eG))) +
        (∑ d ∈ Finset.univ.filter P, w d) * N ≤
      2 * (Nat.card (Quotient (Perm.SameCycle.setoid (baseStepPerm h))) * N) +
        ∑ d, w d * (N - w (a d)) := by
  obtain ⟨W, Z, Z₂, hfr, hW, hΨW, hs, hφ, hZ₂, hZ₂', hZ, hZ₂c⟩ :=
    exists_first_return_data h hw eG pG Ψ next hΨ hΨsurj hp he he' hnext P hPα hPab hPw
  have key := Perm.card_cycles_le_of_first_return (pG * eG) (delStepPerm h hw) (stepPerm h N) Ψ
    hΨinj hfr W Z Z₂ hW hΨW hs (delParity a w N) hφ hZ₂ hZ₂'
  rw [card_cycles h N, hZ, hZ₂c] at key
  exact key

include hw in
/-- **Curves after the deletion, embedded form, strict.**  In the situation of
`StateCircles.Cable.card_cycles_delete_le`, if some strand has fewer than `N` copies the bound
improves by `4`. -/
theorem card_cycles_delete_lt [Fintype H] [DecidableEq H] {G : Type*} [Finite G]
    (eG pG : Perm G) (Ψ : G → H × Fin N × Fin N) (next : H → H)
    (hΨinj : Function.Injective Ψ) (hΨ : ∀ x, Live a w N (Ψ x))
    (hΨsurj : ∀ y, Live a w N y → ∃ x, Ψ x = y)
    (hp : ∀ x, Ψ (pG x) = pairA a N (Ψ x))
    (he : ∀ x, ((Ψ x).2.2 : ℕ) ≠ margin w N (a (Ψ x).1) → Ψ (eG x) = edge α a b t N (Ψ x))
    (he' : ∀ x, ((Ψ x).2.2 : ℕ) = margin w N (a (Ψ x).1) →
      (Ψ (eG x)).1 = next (Ψ x).1 ∧
      (Ψ (eG x)).2.1 = (if t (Ψ x).1 = t (next (Ψ x).1) then (Ψ x).2.1.rev else (Ψ x).2.1) ∧
      ((Ψ (eG x)).2.2 : ℕ) = margin w N (a (next (Ψ x).1)))
    (hnext : ∀ d, 0 < w d → 0 < w (a d) →
      ∃ j, (∀ i < j, w (a (α ((fun e => a (b (α e)))^[i] d))) = 0) ∧
        0 < w (a (α ((fun e => a (b (α e)))^[j] d))) ∧
        next d = α ((fun e => a (b (α e)))^[j] d))
    (P : H → Prop) [DecidablePred P] (hPα : ∀ d, P (α d) ↔ P d)
    (hPab : ∀ d, P (a (b d)) ↔ P d) (hPw : ∀ d, P d → w (a d) = 0)
    (hlt : ∃ d, w d < N) :
    2 * Nat.card (Quotient (Perm.SameCycle.setoid (pG * eG))) +
        (∑ d ∈ Finset.univ.filter P, w d) * N + 4 ≤
      2 * (Nat.card (Quotient (Perm.SameCycle.setoid (baseStepPerm h))) * N) +
        ∑ d, w d * (N - w (a d)) := by
  obtain ⟨W, Z, Z₂, hfr, hW, hΨW, hs, hφ, hZ₂, hZ₂', hZ, hZ₂c⟩ :=
    exists_first_return_data h hw eG pG Ψ next hΨ hΨsurj hp he he' hnext P hPα hPab hPw
  obtain ⟨d, hd⟩ := hlt
  have hN : 0 < N := by omega
  have hm := hw.two_mul_margin d
  have hz₁ : ¬ Kept w N d (⟨0, hN⟩ : Fin N) := by
    rintro ⟨h1, -⟩
    simp only at h1
    omega
  have hrange : ∀ u, u ∈ Set.range Ψ → Live a w N u := by
    rintro u ⟨x, rfl⟩
    exact hΨ x
  have key := Perm.card_cycles_lt_of_first_return (pG * eG) (delStepPerm h hw) (stepPerm h N) Ψ
    hΨinj hfr W Z Z₂ hW hΨW hs (delParity a w N) hφ hZ₂ hZ₂'
    (d, ⟨0, hN⟩, ⟨0, hN⟩) (edge α a b t N (d, ⟨0, hN⟩, ⟨0, hN⟩))
    (fun hmem => hz₁ (hrange _ hmem).1)
    (fun hmem => hz₁ ((kept_edge (α := α) (a := a) (b := b) (t := t) hw _).1 (hrange _ hmem).1))
    (not_sameCycle_alpha (α := edgePerm h N) (τ := pairAPerm h N) (edge_edge h N) (edge_ne h N)
      (pairA_pairA h N) (pairA_ne h N) _)
  rw [card_cycles h N, hZ, hZ₂c] at key
  exact key

include hw in
/-- The number of copies is constant along a strand of the base diagram. -/
theorem IsWeight.w_iterate (j : ℕ) (d : H) : w ((fun e => a (b (α e)))^[j] d) = w d := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', hw.w_ab, hw.w_α, ih]

include h hw in
/-- **Embedding a cable with prescribed numbers of copies.**  In the situation of
`StateCircles.Cable.card_cycles_weighted_le`, shifting the two positions of every dart by the
numbers of deleted copies embeds the darts into the `N`-th cable, onto the live darts, and turns
the hypotheses on `pG` and `eG` into those of `StateCircles.Cable.card_cycles_delete_le`. -/
theorem exists_embedding {G : Type*} (eG pG : Perm G) (Φ : G → H × ℕ × ℕ) (next : H → H)
    (hΦinj : Function.Injective Φ)
    (hΦ : ∀ x, (Φ x).2.1 < w (Φ x).1 ∧ (Φ x).2.2 < w (a (Φ x).1))
    (hΦsurj : ∀ d r s, r < w d → s < w (a d) → ∃ x, Φ x = (d, r, s))
    (hp : ∀ x, Φ (pG x) = (a (Φ x).1, (Φ x).2.2, (Φ x).2.1))
    (he : ∀ x, (Φ x).2.2 ≠ 0 →
      Φ (eG x) = (a (b (Φ x).1), w (Φ x).1 - 1 - (Φ x).2.1, w (a (Φ x).1) - (Φ x).2.2))
    (he' : ∀ x, (Φ x).2.2 = 0 →
      Φ (eG x) = (next (Φ x).1,
        (if t (Φ x).1 = t (next (Φ x).1) then w (Φ x).1 - 1 - (Φ x).2.1 else (Φ x).2.1), 0))
    (hnext : ∀ d, 0 < w d → 0 < w (a d) →
      ∃ j, (∀ i < j, w (a (α ((fun e => a (b (α e)))^[i] d))) = 0) ∧
        0 < w (a (α ((fun e => a (b (α e)))^[j] d))) ∧
        next d = α ((fun e => a (b (α e)))^[j] d)) :
    ∃ Ψ : G → H × Fin N × Fin N, Function.Injective Ψ ∧ (∀ x, Live a w N (Ψ x)) ∧
      (∀ y, Live a w N y → ∃ x, Ψ x = y) ∧ (∀ x, Ψ (pG x) = pairA a N (Ψ x)) ∧
      (∀ x, ((Ψ x).2.2 : ℕ) ≠ margin w N (a (Ψ x).1) → Ψ (eG x) = edge α a b t N (Ψ x)) ∧
      ∀ x, ((Ψ x).2.2 : ℕ) = margin w N (a (Ψ x).1) →
        (Ψ (eG x)).1 = next (Ψ x).1 ∧
        (Ψ (eG x)).2.1 = (if t (Ψ x).1 = t (next (Ψ x).1) then (Ψ x).2.1.rev else (Ψ x).2.1) ∧
        ((Ψ (eG x)).2.2 : ℕ) = margin w N (a (next (Ψ x).1)) := by
  have hb : ∀ d r, r < w d → r + margin w N d < N := by
    intro d r hr
    have := hw.two_mul_margin d
    omega
  have hmargin : ∀ {d d' : H}, w d' = w d → margin w N d' = margin w N d := by
    intro d d' e
    unfold margin
    rw [e]
  obtain ⟨Ψ, hΨ1, hΨ2, hΨ3⟩ : ∃ Ψ : G → H × Fin N × Fin N, (∀ x, (Ψ x).1 = (Φ x).1) ∧
      (∀ x, ((Ψ x).2.1 : ℕ) = (Φ x).2.1 + margin w N (Φ x).1) ∧
      ∀ x, ((Ψ x).2.2 : ℕ) = (Φ x).2.2 + margin w N (a (Φ x).1) :=
    ⟨fun x => ((Φ x).1, ⟨(Φ x).2.1 + margin w N (Φ x).1, hb _ _ (hΦ x).1⟩,
      ⟨(Φ x).2.2 + margin w N (a (Φ x).1), hb _ _ (hΦ x).2⟩), fun _ => rfl, fun _ => rfl,
      fun _ => rfl⟩
  refine ⟨Ψ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have h1 : (Φ x).1 = (Φ y).1 := by rw [← hΨ1, ← hΨ1, hxy]
    have h2 : (Φ x).2.1 + margin w N (Φ x).1 = (Φ y).2.1 + margin w N (Φ y).1 := by
      rw [← hΨ2, ← hΨ2, hxy]
    have h3 : (Φ x).2.2 + margin w N (a (Φ x).1) = (Φ y).2.2 + margin w N (a (Φ y).1) := by
      rw [← hΨ3, ← hΨ3, hxy]
    rw [h1] at h2 h3
    exact hΦinj (Prod.ext h1 (Prod.ext (by omega) (by omega)))
  · intro x
    have h1 := (hΦ x).1
    have h2 := (hΦ x).2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [hΨ2, hΨ1]
      omega
    · rw [hΨ2, hΨ1]
      omega
    · rw [hΨ3, hΨ1]
      omega
    · rw [hΨ3, hΨ1]
      omega
  · rintro ⟨d, R, S⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    simp only at h1 h2 h3 h4
    obtain ⟨x, hx⟩ := hΦsurj d ((R : ℕ) - margin w N d) ((S : ℕ) - margin w N (a d)) (by omega)
      (by omega)
    refine ⟨x, Prod.ext ?_ (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩
    · rw [hΨ1, hx]
    · rw [hΨ2, hx]
      simp only
      omega
    · rw [hΨ3, hx]
      simp only
      omega
  · intro x
    refine Prod.ext ?_ (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · rw [hΨ1, hp]
      exact congrArg a (hΨ1 x).symm
    · rw [hΨ2, hp]
      exact (hΨ3 x).symm
    · rw [hΨ3, hp]
      simp only
      rw [h.a_a]
      exact (hΨ2 x).symm
  · intro x hx
    rw [hΨ3, hΨ1] at hx
    have hs : (Φ x).2.2 ≠ 0 := fun h0 => hx (by rw [h0, zero_add])
    have h1 := (hΦ x).1
    have h2 := (hΦ x).2
    have hS : ((Ψ x).2.2 : ℕ) ≠ 0 := by
      rw [hΨ3]
      omega
    have e1 : edge α a b t N (Ψ x) = (a (b (Ψ x).1), (Ψ x).2.1.rev,
        ⟨N - (Ψ x).2.2, Nat.sub_lt (Ψ x).2.2.pos (Nat.pos_of_ne_zero hS)⟩) := dif_neg hS
    rw [e1]
    have hm1 := hw.two_mul_margin (Φ x).1
    have hm2 := hw.two_mul_margin (a (Φ x).1)
    refine Prod.ext ?_ (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · rw [hΨ1, he x hs, hΨ1]
    · rw [hΨ2, he x hs, Fin.val_rev, hΨ2]
      simp only
      rw [hmargin (hw.w_ab (Φ x).1)]
      omega
    · rw [hΨ3, he x hs]
      simp only
      rw [hΨ3, h.a_a, hmargin (hw.w_b h (Φ x).1)]
      omega
  · intro x hx
    rw [hΨ3, hΨ1] at hx
    have hs : (Φ x).2.2 = 0 := by omega
    have h1 := (hΦ x).1
    have h2 := (hΦ x).2
    obtain ⟨j, -, -, hj⟩ := hnext (Φ x).1 (by omega) (by omega)
    have hwn : w (next (Φ x).1) = w (Φ x).1 := by
      rw [hj, hw.w_α, hw.w_iterate]
    have hm1 := hw.two_mul_margin (Φ x).1
    refine ⟨?_, ?_, ?_⟩
    · rw [hΨ1, he' x hs, hΨ1]
    · rw [hΨ1]
      by_cases ht : t (Φ x).1 = t (next (Φ x).1)
      · rw [if_pos ht]
        refine Fin.ext ?_
        rw [hΨ2, he' x hs, Fin.val_rev, hΨ2]
        simp only
        rw [if_pos ht, hmargin hwn]
        omega
      · rw [if_neg ht]
        refine Fin.ext ?_
        rw [hΨ2, he' x hs, hΨ2]
        simp only
        rw [if_neg ht, hmargin hwn]
    · rw [hΨ3, he' x hs, hΨ1]
      simp only
      rw [zero_add]

include hw in
/-- **Curves of a cable with prescribed numbers of copies.**  Let the darts of a cable in which
the strand through `d` is drawn `w d` times be named, through an injection `Φ`, by the triples
`(d, r, s)` with `r < w d` and `s < w (a d)`: the dart pointing in the direction of `d` at the
crossing of the copy `r` of the strand through `d` with the copy `s` of the strand through `a d`,
both counted from the corner between `d` and `a d`.  Let `pG` be the smoothing by `a` and `eG`
the arcs of this cable: inside a grid as in the `N`-th cable, and from the side of a grid to the
side of the grid at `next d`, the next crossing along the strand at which the other strand has a
copy.  Then the number of cycles of `pG * eG` satisfies the bound of
`StateCircles.Cable.card_cycles_delete_le`. -/
theorem card_cycles_weighted_le [Fintype H] [DecidableEq H] {G : Type*} [Finite G]
    (eG pG : Perm G) (Φ : G → H × ℕ × ℕ) (next : H → H)
    (hΦinj : Function.Injective Φ)
    (hΦ : ∀ x, (Φ x).2.1 < w (Φ x).1 ∧ (Φ x).2.2 < w (a (Φ x).1))
    (hΦsurj : ∀ d r s, r < w d → s < w (a d) → ∃ x, Φ x = (d, r, s))
    (hp : ∀ x, Φ (pG x) = (a (Φ x).1, (Φ x).2.2, (Φ x).2.1))
    (he : ∀ x, (Φ x).2.2 ≠ 0 →
      Φ (eG x) = (a (b (Φ x).1), w (Φ x).1 - 1 - (Φ x).2.1, w (a (Φ x).1) - (Φ x).2.2))
    (he' : ∀ x, (Φ x).2.2 = 0 →
      Φ (eG x) = (next (Φ x).1,
        (if t (Φ x).1 = t (next (Φ x).1) then w (Φ x).1 - 1 - (Φ x).2.1 else (Φ x).2.1), 0))
    (hnext : ∀ d, 0 < w d → 0 < w (a d) →
      ∃ j, (∀ i < j, w (a (α ((fun e => a (b (α e)))^[i] d))) = 0) ∧
        0 < w (a (α ((fun e => a (b (α e)))^[j] d))) ∧
        next d = α ((fun e => a (b (α e)))^[j] d))
    (P : H → Prop) [DecidablePred P] (hPα : ∀ d, P (α d) ↔ P d)
    (hPab : ∀ d, P (a (b d)) ↔ P d) (hPw : ∀ d, P d → w (a d) = 0) :
    2 * Nat.card (Quotient (Perm.SameCycle.setoid (pG * eG))) +
        (∑ d ∈ Finset.univ.filter P, w d) * N ≤
      2 * (Nat.card (Quotient (Perm.SameCycle.setoid (baseStepPerm h))) * N) +
        ∑ d, w d * (N - w (a d)) := by
  obtain ⟨Ψ, hΨinj, hΨ, hΨsurj, hp', he1, he2⟩ :=
    exists_embedding h hw eG pG Φ next hΦinj hΦ hΦsurj hp he he' hnext
  exact card_cycles_delete_le h hw eG pG Ψ next hΨinj hΨ hΨsurj hp' he1 he2 hnext P hPα hPab hPw

include hw in
/-- **Curves of a cable with prescribed numbers of copies, strict form.**  In the situation of
`StateCircles.Cable.card_cycles_weighted_le`, if some strand has fewer than `N` copies the bound
improves by `4`. -/
theorem card_cycles_weighted_lt [Fintype H] [DecidableEq H] {G : Type*} [Finite G]
    (eG pG : Perm G) (Φ : G → H × ℕ × ℕ) (next : H → H)
    (hΦinj : Function.Injective Φ)
    (hΦ : ∀ x, (Φ x).2.1 < w (Φ x).1 ∧ (Φ x).2.2 < w (a (Φ x).1))
    (hΦsurj : ∀ d r s, r < w d → s < w (a d) → ∃ x, Φ x = (d, r, s))
    (hp : ∀ x, Φ (pG x) = (a (Φ x).1, (Φ x).2.2, (Φ x).2.1))
    (he : ∀ x, (Φ x).2.2 ≠ 0 →
      Φ (eG x) = (a (b (Φ x).1), w (Φ x).1 - 1 - (Φ x).2.1, w (a (Φ x).1) - (Φ x).2.2))
    (he' : ∀ x, (Φ x).2.2 = 0 →
      Φ (eG x) = (next (Φ x).1,
        (if t (Φ x).1 = t (next (Φ x).1) then w (Φ x).1 - 1 - (Φ x).2.1 else (Φ x).2.1), 0))
    (hnext : ∀ d, 0 < w d → 0 < w (a d) →
      ∃ j, (∀ i < j, w (a (α ((fun e => a (b (α e)))^[i] d))) = 0) ∧
        0 < w (a (α ((fun e => a (b (α e)))^[j] d))) ∧
        next d = α ((fun e => a (b (α e)))^[j] d))
    (P : H → Prop) [DecidablePred P] (hPα : ∀ d, P (α d) ↔ P d)
    (hPab : ∀ d, P (a (b d)) ↔ P d) (hPw : ∀ d, P d → w (a d) = 0)
    (hlt : ∃ d, w d < N) :
    2 * Nat.card (Quotient (Perm.SameCycle.setoid (pG * eG))) +
        (∑ d ∈ Finset.univ.filter P, w d) * N + 4 ≤
      2 * (Nat.card (Quotient (Perm.SameCycle.setoid (baseStepPerm h))) * N) +
        ∑ d, w d * (N - w (a d)) := by
  obtain ⟨Ψ, hΨinj, hΨ, hΨsurj, hp', he1, he2⟩ :=
    exists_embedding h hw eG pG Φ next hΦinj hΦ hΦsurj hp he he' hnext
  exact card_cycles_delete_lt h hw eG pG Ψ next hΨinj hΨ hΨsurj hp' he1 he2 hnext P hPα hPab hPw
    hlt

end Delete

end Cable

end StateCircles
