import Canon.Other.Proofs.Lemmas.Knot.Flyping.PushedColour
import Mathlib.Algebra.BigOperators.Pi

/-!
# Colours carried along the runs of a flip

A colour without switches gives one value to each run, that of the survivors at its ends, and
zero outside the runs. The chords of the curve of the leaf then jump by the difference of the
values at their ends. These jumps are cycles among the ties of the flip, and when all vanish the
colour is that of components of the old state.

## Main definitions

* `Canon.Flyping.Leaf.runColour`: the value at an event on the curve.
* `Canon.Flyping.Leaf.colourJump`: the jumps along the chords.

## Main results

* `Canon.Flyping.Leaf.colourBelow_eq_zero`: outside the runs and at the under point the colour
  below is zero.
* `Canon.Flyping.Leaf.runColour_of_isRunEnd`: at the end of a run it is that of the survivor.
-/

namespace Canon.Flyping.Leaf

open Classical

variable {C : Type} {F : Frame C} {S : State F} (L : Leaf S)

/-- The colour at a height of a vertical arc: the sum of the colours of the events below it. -/
noncomputable def colourBelow (c : C) (i : Fin (S.numEvents c + 1)) :
    L.colours →ₗ[ZMod 2] ZMod 2 where
  toFun g := ∑ l ∈ Finset.univ.filter fun l : Fin (S.numEvents c) => l.castSucc < i,
    (g.1.1 (.inr ⟨(c, false), l⟩) + g.1.1 (.inr ⟨(c, true), l⟩))
  map_add' g g' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by simp; abel
  map_smul' t g := by
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by simp [mul_add]

/-- The colour of the run at an event. -/
noncomputable def runColour (c : C) (j : Fin (S.numEvents c)) : L.colours →ₗ[ZMod 2] ZMod 2 :=
  L.colourBelow c (if L.InRun c j.castSucc then j.castSucc else j.succ)

/-- The colour at an item on the curve, zero at the link. -/
noncomputable def itemColour : S.FaceItem ⊕ S.HoleItem → L.colours →ₗ[ZMod 2] ZMod 2
  | .inl (.inl _) | .inr (.inl _) => 0
  | .inl (.inr v) | .inr (.inr v) => L.runColour v.1.1 v.2

/-- The jumps of the colours along the chords of the curve, zero off it. -/
noncomputable def colourJump : L.colours →ₗ[ZMod 2] (S.FaceItem ⊕ S.HoleItem → ZMod 2) :=
  LinearMap.pi fun x => if L.Curve (Sum.elim Sum.inl S.holeTop x) then
    L.itemColour x + L.itemColour (Sum.map S.faceMate S.holeMate x) else 0

/-- The colour below rises at each event by the colours of its two sides. -/
theorem colourBelow_succ (c : C) (j : Fin (S.numEvents c)) (g : L.colours) :
    L.colourBelow c j.succ g = L.colourBelow c j.castSucc g +
      (g.1.1 (.inr ⟨(c, false), j⟩) + g.1.1 (.inr ⟨(c, true), j⟩)) := by
  show ∑ l ∈ Finset.univ.filter (fun l : Fin (S.numEvents c) => l.castSucc < j.succ), _ =
    (∑ l ∈ Finset.univ.filter (fun l : Fin (S.numEvents c) => l.castSucc < j.castSucc), _) + _
  rw [show Finset.univ.filter (fun l : Fin (S.numEvents c) => l.castSucc < j.succ) =
      insert j (Finset.univ.filter fun l : Fin (S.numEvents c) => l.castSucc < j.castSucc) by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
    exact le_iff_eq_or_lt, Finset.sum_insert (by simp), add_comm]

theorem colourBelow_zero (c : C) (g : L.colours) : L.colourBelow c 0 g = 0 := by
  simp [colourBelow]

/-- An event that ends no run has the same colour on both sides. -/
theorem colour_add_of_not_isRunEnd (g : L.colours) {c : C} {j : Fin (S.numEvents c)}
    (h : ¬ L.IsRunEnd c j) :
    g.1.1 (.inr ⟨(c, false), j⟩) + g.1.1 (.inr ⟨(c, true), j⟩) = 0 := by
  obtain ⟨-, -, h₃, -, -, -, -, h₈⟩ := g.2
  by_cases hc : L.OnCurve (c, false) j
  · have ht : L.OnCurve (c, true) j := (not_not.1 h).1 hc
    rw [h₃ _ hc, h₃ _ ht, add_zero]
  · have ht : ¬ L.OnCurve (c, true) j := fun ht => hc ((not_not.1 h).2 ht)
    obtain ⟨i, hi⟩ := L.exists_stayingEvent (.inl ⟨hc, ht⟩ : L.StaysEvent c j)
    have ho : ∀ b, L.origin (.inr ⟨(c, b), i⟩) = .inr ⟨(c, b), j⟩ := fun b => by
      simp [origin, eventOrigin, hi, show ¬ L.IsRunStart c j from fun hs => h hs.1]
    have : g.1.1 (L.origin (.inr ⟨(c, true), i⟩)) = g.1.1 (L.origin (.inr ⟨(c, false), i⟩)) :=
      h₈ ⟨(c, false), i⟩
    rw [ho, ho] at this
    rw [this, CharTwo.add_self_eq_zero]

/-- An event that ends a run has the colour of its side off the curve. -/
theorem colour_add_of_isRunEnd (g : L.colours) {c : C} {j : Fin (S.numEvents c)}
    (h : L.IsRunEnd c j) :
    g.1.1 (.inr ⟨(c, false), j⟩) + g.1.1 (.inr ⟨(c, true), j⟩) =
      g.1.1 (.inr ⟨(c, L.survivor c j), j⟩) := by
  have h₀ := g.2.2.2.1 (.inr ⟨(c, !L.survivor c j), j⟩) (L.not_onCurve_survivor h).2
  generalize L.survivor c j = b at h₀ ⊢
  cases b
  · rw [show g.1.1 (.inr ⟨(c, true), j⟩) = 0 from h₀, add_zero]
  · rw [show g.1.1 (.inr ⟨(c, false), j⟩) = 0 from h₀, zero_add]

/-- The survivor of a run from the over point has no colour. -/
theorem colour_firstEnd (g : L.colours) {c : C} {j : Fin (S.numEvents c)}
    (hj : L.firstEnd c = some j) (hr : L.InRun c 0) :
    g.1.1 (.inr ⟨(c, L.survivor c j), j⟩) = 0 := by
  obtain ⟨i, hi⟩ := L.exists_place (e := (c, !L.survivor c j)) (n := 0)
    (.inl ⟨rfl, j, hj, hr, (Bool.not_not _).symm⟩)
  have ho : L.origin (.inl ⟨(c, !L.survivor c j), i⟩) = .inr ⟨(c, L.survivor c j), j⟩ := by
    simp [origin, hi, hj, Sigma.ext_iff]
  exact ho ▸ g.2.2.2.2.2.1 _

/-- The survivor of a run to the under point has no colour. -/
theorem colour_lastEnd (g : L.colours) {k : C × Bool} {j : Fin (S.numEvents k.1)}
    (hj : L.lastEnd k.1 = some j) (hr : L.InRun k.1 (Fin.last _))
    (hk : L.survivor k.1 j = k.2) : g.1.1 (.inr ⟨k, j⟩) = 0 := by
  obtain ⟨e, rfl⟩ := F.under.surjective k
  obtain ⟨i, hi⟩ := L.exists_place (e := e) (n := Fin.last _) (.inr (.inl ⟨rfl, j, hj, hr, hk⟩))
  have ho : L.origin (.inl ⟨e, i⟩) = .inr ⟨F.under e, j⟩ := by
    simp [origin, hi, hj]
  exact ho ▸ g.2.2.2.2.2.1 _

/-- The survivors at the two ends of a run have one colour. -/
theorem colour_nextEnd (g : L.colours) {c : C} {j j' : Fin (S.numEvents c)}
    (hs : L.IsRunStart c j) (hn : L.nextEnd c j = some j') :
    g.1.1 (.inr ⟨(c, L.survivor c j), j⟩) = g.1.1 (.inr ⟨(c, L.survivor c j'), j'⟩) := by
  obtain ⟨h₁, -, -, -, -, -, -, h₈⟩ := g.2
  by_cases he : L.survivor c j = L.survivor c j'
  · have hjoin : L.Joined (.inr ⟨(c, L.survivor c j), j⟩) (.inr ⟨(c, L.survivor c j), j'⟩) :=
      .inl ⟨(c, L.survivor c j), j, j', rfl, rfl, hs, hn, rfl, he.symm⟩
    have := (h₁ (.inr ⟨(c, L.survivor c j), j⟩)).2
    rw [L.partner_eq hjoin] at this
    rw [← he, this]
  · obtain ⟨i, hi⟩ := L.exists_stayingEvent (.inr ⟨hs, j', hn, he⟩ : L.StaysEvent c j)
    have ho : L.origin (.inr ⟨(c, L.survivor c j), i⟩) = .inr ⟨(c, L.survivor c j), j⟩ := by
      simp [origin, eventOrigin, hi]
    have ho' : L.origin (.inr ⟨(c, L.survivor c j'), i⟩) = .inr ⟨(c, L.survivor c j'), j'⟩ := by
      simp [origin, eventOrigin, hi, hs, hn, he]
    rw [← ho, ← ho']
    revert he
    generalize L.survivor c j = b
    generalize L.survivor c j' = b'
    cases b <;> cases b' <;> intro he
    exacts [absurd rfl he, (h₈ ⟨(c, false), i⟩).symm, (h₈ ⟨(c, true), i⟩).symm, absurd rfl he]

/-- Outside the runs the colour below is zero; in a run it is that of the survivor at the next
end, zero without one. -/
theorem colourBelow_cases (g : L.colours) (c : C) (i : Fin (S.numEvents c + 1)) :
    (¬ L.InRun c i → L.colourBelow c i g = 0) ∧ (L.InRun c i →
      (∀ j, L.IsRunEnd c j → i ≤ j.castSucc →
        (∀ m, L.IsRunEnd c m → i ≤ m.castSucc → j ≤ m) →
          L.colourBelow c i g = g.1.1 (.inr ⟨(c, L.survivor c j), j⟩)) ∧
      ((∀ m, L.IsRunEnd c m → ¬ i ≤ m.castSucc) → L.colourBelow c i g = 0)) := by
  induction i using Fin.induction with
  | zero =>
    rw [L.colourBelow_zero]
    refine ⟨fun _ => rfl, fun hr => ⟨fun j hj _ hmin => ?_, fun _ => rfl⟩⟩
    obtain ⟨j₀, hj₀⟩ := L.exists_firstEnd hj
    obtain ⟨he, hle⟩ := L.firstEnd_spec hj₀
    obtain rfl : j = j₀ := le_antisymm (hmin _ he (Fin.zero_le _)) (hle _ hj)
    exact (L.colour_firstEnd g hj₀ hr).symm
  | succ l ih =>
    rw [L.colourBelow_succ]
    obtain ⟨hout, hin⟩ := ih
    have hiff := L.inRun_succ_iff c l
    have hup : ∀ m : Fin (S.numEvents c), l.succ ≤ m.castSucc ↔ l < m := fun _ =>
      Fin.succ_le_castSucc_iff
    by_cases he : L.IsRunEnd c l
    · rw [L.colour_add_of_isRunEnd g he]
      by_cases hr : L.InRun c l.castSucc
      · rw [(hin hr).1 l he le_rfl fun m _ hm => Fin.castSucc_le_castSucc_iff.1 hm,
          CharTwo.add_self_eq_zero]
        exact ⟨fun _ => rfl, fun h => absurd h (by tauto)⟩
      · rw [hout hr, zero_add]
        refine ⟨fun h => absurd h (by tauto), fun h => ⟨fun j hj hlj hmin => ?_, fun hnone => ?_⟩⟩
        · rw [hup] at hlj
          obtain ⟨i, hi⟩ := L.exists_nextEnd hj hlj
          obtain ⟨hie, hli, hle⟩ := L.nextEnd_spec hi
          obtain rfl : j = i := le_antisymm (hmin i hie ((hup i).2 hli)) (hle j hj hlj)
          exact L.colour_nextEnd g ⟨he, h⟩ hi
        · have hn : L.nextEnd c l = none := Option.eq_none_iff_forall_not_mem.2 fun i hi =>
            hnone i (L.nextEnd_spec hi).1 ((hup i).2 (L.nextEnd_spec hi).2.1)
          obtain ⟨hl, hlast⟩ := L.lastEnd_of_isRunStart ⟨he, h⟩ hn
          exact L.colour_lastEnd g (k := (c, L.survivor c l)) hl hlast rfl
    · rw [L.colour_add_of_not_isRunEnd g he, add_zero]
      have hnext : ∀ m, L.IsRunEnd c m → (l.castSucc ≤ m.castSucc ↔ l.succ ≤ m.castSucc) :=
        fun m hm => by
          rw [hup, Fin.castSucc_le_castSucc_iff]
          exact ⟨fun h => h.lt_of_ne fun e => he (e ▸ hm), le_of_lt⟩
      refine ⟨fun h => hout (by tauto), fun h => ?_⟩
      obtain ⟨hone, hnone⟩ := hin (by_contra fun hc => hiff.1 h (iff_of_false hc he))
      exact ⟨fun j hj hlj hmin => hone j hj ((hnext j hj).2 hlj)
          fun m hm hlm => hmin m hm ((hnext m hm).1 hlm),
        fun hno => hnone fun m hm hlm => hno m hm ((hnext m hm).1 hlm)⟩

/-- Outside the runs and at the under point the colour below is zero. -/
theorem colourBelow_eq_zero (g : L.colours) (c : C) (i : Fin (S.numEvents c + 1))
    (h : ¬ L.InRun c i ∨ i = Fin.last _) : L.colourBelow c i g = 0 := by
  obtain ⟨hout, hin⟩ := L.colourBelow_cases g c i
  by_cases hr : L.InRun c i
  · obtain rfl := h.resolve_left (not_not_intro hr)
    exact (hin hr).2 fun m _ hm => absurd (Fin.castSucc_lt_last m) (not_lt.2 hm)
  · exact hout hr

/-- At the end of a run the colour of the run is that of the survivor. -/
theorem runColour_of_isRunEnd (g : L.colours) {c : C} {j : Fin (S.numEvents c)}
    (h : L.IsRunEnd c j) : L.runColour c j g = g.1.1 (.inr ⟨(c, L.survivor c j), j⟩) := by
  obtain ⟨hout, hin⟩ := L.colourBelow_cases g c j.castSucc
  unfold runColour
  by_cases hr : L.InRun c j.castSucc
  · rw [if_pos hr]
    exact (hin hr).1 j h le_rfl fun m _ hm => Fin.castSucc_le_castSucc_iff.1 hm
  · rw [if_neg hr, L.colourBelow_succ, hout hr, zero_add, L.colour_add_of_isRunEnd g h]

end Canon.Flyping.Leaf
