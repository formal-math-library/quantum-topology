/-
The ranks of the blocks of an algebra over a point of a torus.
-/
import Canon.Lemmas.StatementNotions.GenusOne.TorusOrbits
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Roots of a point of a torus, and the ranks of blocks

Lemmas only: a point of a torus of rank `r` has `l ^ r` roots of order `l`. If the factors of an
algebra of finite rank belong to the orbits of these roots under a finite group, and their ranks are
large enough, then these are known.

## Main results

* `StatementNotions.GenusOne.natCard_pow_eq`: the number of the roots.
* `StatementNotions.GenusOne.mul_finrank_le_of_powers`: the ranks of the factors.
-/

open Module Multiplicative

namespace StatementNotions.GenusOne

variable {k Λ : Type*} [Field k] [IsAlgClosed k] [CharZero k] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

/-- The number of the `l`-th roots of a point of a torus. -/
theorem natCard_pow_eq {l : ℕ} (hl : l ≠ 0) (s : Multiplicative Λ →* kˣ) :
    Nat.card {d : Multiplicative Λ →* kˣ // d ^ l = s} = l ^ finrank ℤ Λ := by
  have : NeZero l := ⟨hl⟩
  let β := Module.Free.chooseBasis ℤ Λ
  let E : (Multiplicative Λ →* kˣ) ≃ (Module.Free.ChooseBasisIndex ℤ Λ → kˣ) :=
    { toFun := fun d i => d (ofAdd (β i))
      invFun := fun y => AddMonoidHom.toMultiplicativeLeft
        (β.constr ℤ fun i => Additive.ofMul (y i) : Λ →ₗ[ℤ] Additive kˣ).toAddMonoidHom
      left_inv := fun d => by
        have h : β.constr ℤ (fun i => Additive.ofMul (d (ofAdd (β i)))) =
            (AddMonoidHom.toMultiplicativeLeft.symm d).toIntLinearMap :=
          β.ext fun i => β.constr_basis ℤ _ i
        exact congrArg (fun f : Λ →ₗ[ℤ] Additive kˣ =>
          AddMonoidHom.toMultiplicativeLeft f.toAddMonoidHom) h
      right_inv := fun y => funext fun i => congrArg Additive.toMul (β.constr_basis ℤ _ i) }
  have h1 (a : kˣ) : Nat.card {x : kˣ // x ^ l = a} = l := by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (a : k) (Nat.pos_of_ne_zero hl)
    obtain ⟨u, rfl⟩ : IsUnit x := (isUnit_pow_iff hl).1 (hx ▸ a.isUnit)
    have hu : u ^ l = a := Units.ext hx
    refine (Nat.card_congr ((Equiv.divRight u).subtypeEquiv fun x => ?_)).trans
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity k l)
    rw [Equiv.divRight_apply, mem_rootsOfUnity, div_pow, hu, div_eq_one]
  have h2 : {d : Multiplicative Λ →* kˣ // d ^ l = s} ≃ ∀ i, {x : kˣ // x ^ l = E s i} :=
    (E.subtypeEquiv fun d => ⟨fun h i => h ▸ rfl, fun h => E.injective (funext h)⟩).trans
      (Equiv.subtypePiEquivPi (p := fun i x => x ^ l = E s i))
  rw [Nat.card_congr h2, Nat.card_pi, Finset.prod_congr rfl fun i _ => h1 _, Finset.prod_const,
    Finset.card_univ, ← finrank_eq_card_chooseBasisIndex]

/-- The orbits of the `l`-th roots of a point of a torus under its stabiliser. -/
theorem pow_finrank_le_sum {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} [Finite W] {l : ℕ} (hl : l ≠ 0)
    {s : Multiplicative Λ →* kˣ} {ι : Type*} [Fintype ι] {c : ι → Multiplicative Λ →* kˣ}
    (hc : ∀ i, c i ^ l = s)
    (hsurj : ∀ d, d ^ l = s → ∃ i, ∃ w ∈ pointStabiliser W s, movePoint w (c i) = d) :
    l ^ finrank ℤ Λ ≤
      ∑ i, Nat.card (pointStabiliser W s) / Nat.card (pointStabiliser W (c i)) := by
  let _ : MulAction (Λ ≃ₗ[ℤ] Λ) (Multiplicative Λ →* kˣ) :=
    { smul := movePoint
      one_smul := movePoint_one
      mul_smul := movePoint_mul }
  let G := pointStabiliser W s
  have h (i : ι) : Nat.card (MulAction.orbit G (c i)) =
      Nat.card (pointStabiliser W s) / Nat.card (pointStabiliser W (c i)) := by
    have e : MulAction.stabilizer G (c i) ≃ pointStabiliser W (c i) :=
      { toFun := fun w => ⟨w.1.1, w.1.2.1, w.2⟩
        invFun := fun w => ⟨⟨w.1, w.2.1, by rw [← hc i, movePoint_pow, w.2.2]⟩, w.2.2⟩
        left_inv := fun w => rfl
        right_inv := fun w => rfl }
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G (c i)), ← Nat.card_congr e,
      (MulAction.stabilizer G (c i)).card_eq_card_quotient_mul_card_subgroup,
      Nat.mul_div_cancel _ Nat.card_pos]
  have (i : ι) : Finite (MulAction.orbit G (c i)) :=
    (Set.finite_range fun w : pointStabiliser W s => movePoint w.1 (c i)).to_subtype
  rw [← natCard_pow_eq hl s, ← Finset.sum_congr rfl fun i _ => h i, ← Nat.card_sigma]
  refine Nat.card_le_card_of_surjective (fun d => ⟨d.2.1, ?_⟩) fun d => ?_
  · obtain ⟨w, hw⟩ := d.2.2
    rw [← hw]
    exact (movePoint_pow _ _ _).symm.trans ((congrArg _ (hc _)).trans w.2.2)
  · obtain ⟨i, w, hw, h⟩ := hsurj d.1 d.2
    exact ⟨⟨i, _, ⟨w, hw⟩, rfl⟩, Subtype.ext h⟩

/-- **The ranks of the blocks over a point of a torus.** Let `B i` be the factors of a module `F`
over `R` that belong to the orbits of the `l`-th roots `c i` of `s` under its stabiliser. If the
rank of `F` is at most `N ^ 2 * l ^ rank Λ`, and the rank of each `B i` is at least `N ^ 2` times
the number of points in its orbit, then it is this number. -/
theorem mul_finrank_le_of_powers {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} [Finite W] {l : ℕ} (hl : l ≠ 0)
    {s : Multiplicative Λ →* kˣ} {ι : Type*} [Fintype ι] {c : ι → Multiplicative Λ →* kˣ}
    (hc : ∀ i, c i ^ l = s)
    (hsurj : ∀ d, d ^ l = s → ∃ i, ∃ w ∈ pointStabiliser W s, movePoint w (c i) = d)
    {R F : Type*} [CommRing R] [Nontrivial R] [AddCommGroup F] [Module R F] {B : ι → Type*}
    [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)] [∀ i, Module.Free R (B i)]
    [∀ i, Module.Finite R (B i)] (Φ : F ≃ₗ[R] ∀ i, B i) {N : ℕ}
    (hF : finrank R F ≤ N ^ 2 * l ^ finrank ℤ Λ)
    (hB : ∀ i, N ^ 2 * Nat.card (pointStabiliser W s) ≤
      Nat.card (pointStabiliser W (c i)) * finrank R (B i)) (i : ι) :
    Nat.card (pointStabiliser W (c i)) * finrank R (B i) ≤
      N ^ 2 * Nat.card (pointStabiliser W s) := by
  have hm (i : ι) : Nat.card (pointStabiliser W (c i)) * (N ^ 2 * (Nat.card (pointStabiliser W s) /
      Nat.card (pointStabiliser W (c i)))) = N ^ 2 * Nat.card (pointStabiliser W s) := by
    have hle : pointStabiliser W (c i) ≤ pointStabiliser W s := fun w hw =>
      ⟨hw.1, by rw [← hc i, movePoint_pow, hw.2]⟩
    rw [mul_left_comm, Nat.mul_div_cancel' (Subgroup.card_dvd_of_le hle)]
  have h (i : ι) := Nat.le_of_mul_le_mul_left ((hm i).trans_le (hB i)) Nat.card_pos
  have hle := hF.trans (Nat.mul_le_mul_left _ (pow_finrank_le_sum hl hc hsurj))
  rw [Φ.finrank_eq, finrank_pi_fintype, Finset.mul_sum] at hle
  rw [← hm, (Finset.sum_eq_sum_iff_of_le fun i _ => h i).1
    ((Finset.sum_le_sum fun i _ => h i).antisymm hle) i (Finset.mem_univ i)]

end StatementNotions.GenusOne
