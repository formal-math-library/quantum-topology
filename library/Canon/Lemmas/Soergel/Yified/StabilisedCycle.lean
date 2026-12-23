import Canon.Lemmas.Soergel.Yified.CycleContraction

/-!
# The correction of a cycle with one point inserted

When a point is inserted in a cycle, between the last point `a` before the base point and the base
point, with homotopies `β` at `a` and `ξ a - β` at the new point, the correction of the cycle
gains one term.

## Main results

* `Soergel.hThree_comm_outer`: `hThree` is symmetric in its outer variables.
* `Soergel.cycleCorrection_stabilised`.
-/

namespace Soergel

/-- For commuting elements `hThree` is symmetric in the outer two. -/
theorem hThree_comm_outer {A : Type*} [Ring A] {x y z : A} (hxy : Commute x y)
    (hxz : Commute x z) (hyz : Commute y z) : ∀ l : ℕ, hThree l z y x = hThree l x y z
  | 0 => rfl
  | l + 1 => by
    have hH : ∀ a, Commute a x → Commute a y → Commute a z → Commute a (hThree l x y z) :=
      fun a hx hy hz => commute_hThree hx hy hz l
    have h := hThree_mul_sub hxy hxz hyz l
    rw [mul_sub, ← (hH x (Commute.refl x) hxy hxz).eq,
      ← (hH z hxz.symm hyz.symm (Commute.refl z)).eq, hTwo_comm hxy] at h
    rw [hThree, hThree, hThree_comm_outer hxy hxz hyz l, add_comm (hTwo l y x),
      add_comm (hTwo l y z), ← sub_eq_sub_iff_add_eq_add]
    rw [sub_eq_sub_iff_sub_eq_sub, ← neg_sub (x * hThree l x y z), h, neg_sub]

section Ring

variable {A : Type*} [Ring A]

/-- The correction of a cycle depends on the homotopies only through their products. -/
theorem cycleCorrection_congr {ι : Type*} [Fintype ι] {σ : Equiv.Perm ι} {x ξ η : ι → A}
    (h : ∀ i j, ξ i * ξ j = η i * η j) (r : ι) (l : ℕ) :
    cycleCorrection σ x ξ r l = cycleCorrection σ x η r l :=
  Finset.sum_congr rfl fun _ _ => congrArg _ (by simp only [Finset.mul_sum, h])

/-- The correction of a cycle with one point inserted, for the base point after it. -/
theorem cycleCorrection_stabilised {m : ℕ} {τ : Equiv.Perm (Fin (m + 1))}
    {σ : Equiv.Perm (Fin (m + 2))}
    (hσ : ∀ i, i ≠ Fin.last m → σ i.castSucc = (τ i).castSucc)
    (hσa : σ (Fin.last m).castSucc = Fin.last (m + 1))
    (hτ : ∀ i, τ.SameCycle (τ (Fin.last m)) i) (x η : Fin (m + 2) → A) {ξ : Fin (m + 1) → A}
    {β : A} (hβ : β * β = 0) (hη : ∀ i, i ≠ Fin.last m → η i.castSucc = ξ i)
    (hηa : η (Fin.last m).castSucc = β) (hηb : η (Fin.last (m + 1)) = -β + ξ (Fin.last m))
    (l : ℕ) :
    cycleCorrection σ x η (τ (Fin.last m)).castSucc l =
      cycleCorrection τ (fun i => x i.castSucc) ξ (τ (Fin.last m)) l +
        hThree l (x (τ (Fin.last m)).castSucc) (x (Fin.last m).castSucc) (x (Fin.last (m + 1))) *
          (β * ξ (Fin.last m)) := by
  set r := τ (Fin.last m)
  have hc : τ.IsCycleOn ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))) :=
    ⟨by simp, fun a _ b _ => (hτ a).symm.trans (hτ b)⟩
  have hm : (τ ^ m) r = Fin.last m := τ.injective <| by
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
    simpa using hc.pow_card_apply (Finset.mem_univ r)
  have hne : ∀ t < m, (τ ^ t) r ≠ Fin.last m := fun t ht h => by
    have := ((hc.pow_apply_eq_pow_apply (Finset.mem_univ r)).mp (h.trans hm.symm)).eq_of_lt_of_lt
      (by rw [Finset.card_univ, Fintype.card_fin]; omega)
      (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    omega
  have hq : ∀ t ≤ m, (σ ^ t) r.castSucc = ((τ ^ t) r).castSucc := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), hσ _ (hne t (by omega)), pow_succ',
        Equiv.Perm.mul_apply]
  have hb : (σ ^ (m + 1)) r.castSucc = Fin.last (m + 1) := by
    rw [pow_succ', Equiv.Perm.mul_apply, hq m le_rfl, hm, hσa]
  have htail : ∀ t < m, ∑ s ∈ Finset.Ico (t + 1) (m + 2), η ((σ ^ s) r.castSucc) =
      ∑ s ∈ Finset.Ico (t + 1) (m + 1), ξ ((τ ^ s) r) := by
    intro t ht
    rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega),
      Finset.sum_Ico_succ_top (by omega), hq m le_rfl, hm, hb, hηa, hηb, add_assoc,
      add_neg_cancel_left]
    refine congrArg (· + _) (Finset.sum_congr rfl fun s hs => ?_)
    rw [Finset.mem_Ico] at hs
    rw [hq s (by omega), hη _ (hne s hs.2)]
  simp only [cycleCorrection, Fintype.card_fin, show m + 2 - 1 = m + 1 from rfl,
    Nat.add_sub_cancel]
  rw [Finset.sum_range_succ]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun t ht => ?_) ?_
  · rw [Finset.mem_range] at ht
    rw [htail t ht, hq t ht.le, hq (t + 1) ht, hη _ (hne t ht)]
  · rw [hq m le_rfl, hm, hb, hηa, Finset.sum_Ico_succ_top (le_refl _), Finset.Ico_self,
      Finset.sum_empty, zero_add, hb, hηb, mul_add β, mul_neg, hβ, neg_zero, zero_add]

end Ring

end Soergel
