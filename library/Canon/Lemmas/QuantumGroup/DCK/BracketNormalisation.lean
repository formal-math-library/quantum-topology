/-
The bracket of central elements in the normalisation of De Concini, Kac and Procesi.
-/
import Canon.Lemmas.QuantumGroup.DeConciniKacSpecialization
import Canon.QuantumGroup.DeConciniKacBracket

/-!
# The normalisation of De Concini, Kac and Procesi

At a root of unity `ζ` of order dividing `l` they divide the commutator of lifts of two central
elements by `l (v ^ l - v ^ (-l))`. The bracket defined through `v - ζ` is `2 l² / ζ` times theirs,
the value at `ζ` of the derivative of this function of `v`.

## Main results

* `QuantumGroup.Uq.deConciniKacSpecialization.isBracket_iff_eq_smul`
-/

open Polynomial (aeval)

namespace QuantumGroup.Uq.deConciniKacSpecialization

variable {I : Type*} {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ} {l : ℕ}
  {x y z : deConciniKacFormBase k (RootDatum.rootLattice C)}

/-- **The bracket is that of De Concini, Kac and Procesi** up to the constant `2 l² / ζ`: where the
commutator of lifts of two central elements is `l (v ^ l - v ^ (-l))` times `z`, their bracket is
this constant times the class of `z`, and nothing else. -/
theorem isBracket_iff_eq_smul (hl : (ζ : k) ^ l = 1)
    (hx : mk k C ζ x ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ))
    (hy : mk k C ζ y ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ))
    (h : ((x * y - y * x : deConciniKacFormBase k (RootDatum.rootLattice C)) :
        Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
      ((l : RatFunc k) * (RatFunc.X ^ l - (RatFunc.X ^ l)⁻¹)) • (z : Uq (RatFunc k) _ _))
    {c : deConciniKacSpecialization k C ζ} :
    IsBracket k (RootDatum.rootLattice C) ζ (mk k C ζ x) (mk k C ζ y) c ↔
      c = (2 * (l : k) ^ 2 / ζ) • mk k C ζ z := by
  let v := deConciniKacParameter k (RootDatum.rootLattice C)
  obtain ⟨q, hq⟩ : (Polynomial.X - Polynomial.C (ζ : k)) ∣ Polynomial.X ^ (l * 2) - 1 :=
    Polynomial.dvd_iff_isRoot.2 (by simp [pow_mul, hl])
  have hqζ : (l : k) * q.eval (ζ : k) = 2 * (l : k) ^ 2 / ζ := by
    have h₁ := congrArg (fun p => (Polynomial.derivative p).eval (ζ : k)) hq
    have h₂ : (ζ : k) ^ (l * 2 - 1) * ζ = 1 ∨ l = 0 := by
      rcases l.eq_zero_or_pos with h | h
      · exact .inr h
      · rw [← pow_succ, Nat.sub_add_cancel (by omega), pow_mul, hl, one_pow]
        exact .inl rfl
    rcases h₂ with h₂ | rfl
    · simp [Polynomial.derivative_X_pow] at h₁
      rw [← h₁, eq_div_iff ζ.ne_zero]
      linear_combination (2 * (l : k) ^ 2) * h₂
    · simp
  have hq' : v ^ (l * 2) - 1 = (v - algebraMap k _ (ζ : k)) * aeval v q := by
    simpa using congrArg (aeval v) hq
  have hz : mk k C ζ (l * aeval v q * z) = (2 * (l : k) ^ 2 / ζ) • mk k C ζ z := by
    rw [← hqζ, Algebra.smul_def, map_mul, map_mul, map_natCast, ← Polynomial.aeval_algHom_apply,
      mk_parameter, Polynomial.aeval_algebraMap_apply, map_mul, map_natCast]
    rfl
  have hx' : mk k C ζ (v ^ l * x) = mk k C ζ x := by
    rw [map_mul, map_pow, mk_parameter, ← map_pow, hl, map_one, one_mul]
  have key : v ^ l * x * y - y * (v ^ l * x) =
      (v - algebraMap k _ (ζ : k)) * (l * aeval v q * z) := by
    have hv (w : deConciniKacFormBase k (RootDatum.rootLattice C)) : v * w = w * v :=
      Subtype.ext (Algebra.commutes _ _)
    have h₁ : v ^ l * (x * y - y * x) = l * (v ^ (l * 2) - 1) * z := by
      have e : (RatFunc.X : RatFunc k) ^ l *
          ((l : RatFunc k) * (RatFunc.X ^ l - (RatFunc.X ^ l)⁻¹)) =
            (l : RatFunc k) * (RatFunc.X ^ (l * 2) - 1) := by
        have := pow_ne_zero l (RatFunc.X_ne_zero (K := k))
        field_simp
        ring
      refine Subtype.ext ?_
      change algebraMap (RatFunc k) _ RatFunc.X ^ l * ((x * y - y * x : deConciniKacFormBase k _) :
        Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) = _
      rw [h, Algebra.smul_def, ← mul_assoc, ← map_pow, ← map_mul, e, map_mul, map_natCast, map_sub,
        map_pow, map_one]
      rfl
    have h₂ : y * (v ^ l * x) = v ^ l * (y * x) := by
      rw [← mul_assoc, ← (Commute.pow_left (hv y) l).eq, mul_assoc]
    rw [h₂, mul_assoc, ← mul_sub, h₁, hq', ← mul_assoc, ← mul_assoc, ← mul_assoc, Nat.cast_comm]
  refine ⟨fun ⟨x₁, y₁, z₁, h₁, h₂, h₃, h₄⟩ => ?_,
    fun h' => ⟨_, y, _, hx', rfl, hz.trans h'.symm, key⟩⟩
  exact h₃.symm.trans ((mk_commutatorQuotient_unique k C ζ (h₁.trans hx'.symm) h₂
    (fun a => h₁ ▸ (Subalgebra.mem_center_iff.1 hx a).symm)
    (fun a => h₂ ▸ (Subalgebra.mem_center_iff.1 hy a).symm) h₄ key).trans hz)

end QuantumGroup.Uq.deConciniKacSpecialization
