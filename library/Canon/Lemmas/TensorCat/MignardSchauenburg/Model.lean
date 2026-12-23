/-
Frames of semidirect products of two cyclic groups.
-/
import Canon.Lemmas.TensorCat.MignardSchauenburg.Objects
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# Frames of semidirect products of two cyclic groups

* `Frame.ofSemidirect`: a semidirect product of `ZMod q` by `ZMod p` in which `t` multiplies by
  `n ^ t` has a frame.
* `exists_frame`: for every bound there are primes `p`, `q` with `p` beyond the bound and a
  finite group with a frame for them.
-/

noncomputable section

namespace TensorCat

namespace MignardSchauenburg

/-- The action of `ZMod p` on `ZMod q` by the powers of a unit `n` with `n ^ p = 1`, as
automorphisms of the multiplicative version of `ZMod q`. -/
def powerAut {p q : ℕ} [NeZero p] (n : (ZMod q)ˣ) (hn : n ^ p = 1) :
    Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod q)) where
  toFun t := AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv (ZMod q)
    (AddChar.zmodChar p hn t.toAdd))
  map_one' := by
    refine MulEquiv.ext fun z => Multiplicative.toAdd.injective ?_
    change ((AddChar.zmodChar p hn 0 : (ZMod q)ˣ) : ZMod q) * z.toAdd = z.toAdd
    rw [AddChar.map_zero_eq_one, Units.val_one, one_mul]
  map_mul' s t := by
    refine MulEquiv.ext fun z => Multiplicative.toAdd.injective ?_
    change ((AddChar.zmodChar p hn (s.toAdd + t.toAdd) : (ZMod q)ˣ) : ZMod q) * z.toAdd =
      ((AddChar.zmodChar p hn s.toAdd : (ZMod q)ˣ) : ZMod q) *
        (((AddChar.zmodChar p hn t.toAdd : (ZMod q)ˣ) : ZMod q) * z.toAdd)
    rw [AddChar.map_add_eq_mul, Units.val_mul, mul_assoc]

/-- The value of `powerAut`. -/
theorem toAdd_powerAut {p q : ℕ} [NeZero p] (n : (ZMod q)ˣ) (hn : n ^ p = 1)
    (t : Multiplicative (ZMod p)) (z : Multiplicative (ZMod q)) :
    (powerAut n hn t z).toAdd = ((n ^ t.toAdd.val : (ZMod q)ˣ) : ZMod q) * z.toAdd :=
  rfl

/-- The coordinates of a semidirect product of two cyclic groups. -/
def semidirectCoord {p q : ℕ} (φ : Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod q))) :
    Multiplicative (ZMod q) ⋊[φ] Multiplicative (ZMod p) ≃ ZMod q × ZMod p where
  toFun g := (g.left.toAdd, g.right.toAdd)
  invFun x := ⟨Multiplicative.ofAdd x.1, Multiplicative.ofAdd x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The frame of a semidirect product in which `t` multiplies by `n ^ t`. -/
def Frame.ofSemidirect {p q : ℕ}
    (φ : Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod q))) (n : (ZMod q)ˣ)
    (hn : n ^ p = 1) (hn1 : n ≠ 1)
    (hφ : ∀ t z, (φ t z).toAdd = ((n ^ t.toAdd.val : (ZMod q)ˣ) : ZMod q) * z.toAdd) :
    Frame (Multiplicative (ZMod q) ⋊[φ] Multiplicative (ZMod p)) p q where
  n := n
  coord := semidirectCoord φ
  coord_mul g h := Prod.ext
    (show g.left.toAdd + (φ g.right h.left).toAdd = _ by rw [hφ]; rfl) rfl
  pow_eq_one := hn
  ne_one := hn1

/-- For every bound there are primes `p` and `q`, with `p` beyond the bound, and a finite group
with a frame for them. -/
theorem exists_frame (b : ℕ) :
    ∃ (p q : ℕ) (G : Type) (_ : Group G) (_ : Finite G),
      p.Prime ∧ q.Prime ∧ b < p ∧ Nonempty (Frame G p q) := by
  obtain ⟨p, hbp, hp⟩ := Nat.exists_infinite_primes (b + 1)
  obtain ⟨q, hq, -, hqp⟩ := Nat.exists_prime_gt_modEq_one (k := p) 0 hp.ne_zero
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hdvd : p ∣ Fintype.card (ZMod q)ˣ := by
    rw [ZMod.card_units]
    exact (Nat.modEq_iff_dvd' hq.one_le).1 hqp.symm
  obtain ⟨n, hn⟩ := exists_prime_orderOf_dvd_card p hdvd
  have hpow : n ^ p = 1 := by rw [← hn]; exact pow_orderOf_eq_one n
  refine ⟨p, q, Multiplicative (ZMod q) ⋊[powerAut n hpow] Multiplicative (ZMod p),
    inferInstance, Finite.of_equiv _ (semidirectCoord _).symm, hp, hq, hbp,
    ⟨Frame.ofSemidirect _ n hpow ?_ (toAdd_powerAut n hpow)⟩⟩
  rintro rfl
  rw [orderOf_one] at hn
  exact hp.one_lt.ne hn

end MignardSchauenburg

end TensorCat
