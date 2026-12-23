import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Gluing
import Mathlib.Algebra.CharP.Two

/-!
# The two ends of a path of two pairings

Walk from an end of a path made by a pairing `p` and a partial pairing `q`, alternately by `p` and
`q`, until `q` stops. This reaches the other end, and a quantity that changes by the same amount
at every step has changed by that amount there.
-/

namespace Canon.Gluing

open Function Relation

variable {V : Type*} {p q : V → V}

/-- The other end of the path through a fixed point of `q`, and the change up to it of a quantity
that each step changes by the same amount. -/
theorem exists_path_end [Finite V] (hp : Involutive p) (hne : ∀ x, p x ≠ x) (hq : Involutive q)
    {a : V} (ha : q a = a) :
    ∃ b, b ≠ a ∧ q b = b ∧ EqvGen (fun x y => p x = y ∨ q x = y) a b ∧
      ∀ (F : V → ZMod 2) (c : ZMod 2),
        (∀ x, EqvGen (fun x y => p x = y ∨ q x = y) a x → F (p x) = F x + c) →
        (∀ x, EqvGen (fun x y => p x = y ∨ q x = y) a x → q x ≠ x → F (q x) = F x + c) →
        F b = F a + c := by
  classical
  set π : V → V := fun x => q (p x) with hπ
  have hinj : Injective π := hq.injective.comp hp.injective
  have hex : ∃ m, q (p (π^[m] a)) = p (π^[m] a) := by
    have hpos := minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts a)
    refine ⟨minimalPeriod π a - 1, ?_⟩
    have h : q (p (π^[minimalPeriod π a - 1] a)) = a := by
      change π (π^[minimalPeriod π a - 1] a) = a
      rw [← iterate_succ_apply' (f := π), Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
      exact iterate_minimalPeriod
    rw [h]
    have := congrArg q h
    rw [hq] at this
    exact (this.trans ha).symm
  set M := Nat.find hex with hM
  have hmin : ∀ m < M, q (p (π^[m] a)) ≠ p (π^[m] a) := fun m hm => Nat.find_min hex hm
  have hR : ∀ m, EqvGen (fun x y => p x = y ∨ q x = y) a (π^[m] a) := by
    intro m
    induction m with
    | zero => exact .refl _
    | succ m ih =>
      rw [iterate_succ_apply']
      exact .trans _ _ _ ih
        (.trans _ (p (π^[m] a)) _ (.rel _ _ (.inl rfl)) (.rel _ _ (.inr rfl)))
  refine ⟨p (π^[M] a), fun h => ?_, Nat.find_spec hex,
    .trans _ _ _ (hR M) (.rel _ _ (.inl rfl)), fun F c hFp hFq => ?_⟩
  · -- a path that came back would have its middle at a fixed point
    have hpal : ∀ m ≤ M, π^[M - m] a = p (π^[m] a) := by
      intro m
      induction m with
      | zero =>
        intro _
        have h' := congrArg p h
        rwa [hp (π^[M] a)] at h'
      | succ m ih =>
        intro hm
        have h' := ih (by omega)
        rw [show M - m = (M - (m + 1)) + 1 by omega, iterate_succ_apply'] at h'
        apply hinj
        rw [h', iterate_succ_apply']
        simp only [hπ, hp _, hq _]
    rcases Nat.even_or_odd' M with ⟨t, ht | ht⟩
    · have := hpal t (by omega)
      rw [show M - t = t by omega] at this
      exact hne _ this.symm
    · have := hpal (t + 1) (by omega)
      rw [show M - (t + 1) = t by omega, iterate_succ_apply'] at this
      have h2 := congrArg p this
      simp only [hπ, hp _] at h2
      exact hmin t (by omega) h2.symm
  · have hF : ∀ m ≤ M, F (π^[m] a) = F a := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        rw [iterate_succ_apply',
          hFq _ (.trans _ _ _ (hR m) (.rel _ _ (.inl rfl))) (hmin m (by omega)),
          hFp _ (hR m), ih (by omega), add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [hFp _ (hR M), hF M le_rfl]

end Canon.Gluing
