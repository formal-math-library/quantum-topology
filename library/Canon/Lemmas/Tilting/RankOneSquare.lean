/-
The tensor square of the natural module in rank one at a parameter with `ζ_i ^ 2 = -1`.
-/
import Canon.Lemmas.Tilting.RankOneMonoidal
import Canon.Lemmas.Tilting.NaturalSquare

/-!
# The tensor square of the natural module, in rank one

Let `U` be the restricted quantum group of a Cartan datum of rank one at a unit `ζ` of a field of
characteristic zero, `q = ζ_i`, and let `W` be the natural module, the Weyl module of highest
weight `1`, with basis `x_0`, `x_1 = F x_0`.  The tensor square `W ⊗ W` has the basis
`x_a ⊗ x_b`, of weights `2, 0, 0, -2` (see `Canon.Lemmas.Tilting.NaturalSquare`).

* `Tilting.isIndecomposableTilting_tensorSquare`: when `q ^ 2 = -1` the tensor square `W ⊗ W`
  is an indecomposable tilting module of highest weight `2`.
-/

namespace Tilting

open QuantumGroup Module Finset
open scoped TensorProduct

section Object

universe u

variable {I : Type} [Unique I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

open CategoryTheory MonoidalCategory

/-- In rank one, at a parameter with `ζ_i ^ 2 = -1`, the tensor square of the natural module is
an indecomposable tilting module of highest weight `2`: it is a tilting module, its only
idempotent endomorphisms are `0` and the identity, and its weights are `2`, `0` and `-2`. -/
theorem isIndecomposableTilting_tensorSquare (hq : ((ζ ^ C.d default : kˣ) : k) ^ 2 = -1) :
    IsIndecomposableTilting C ζ (fun _ => 2) (rankOneWeyl C ζ 1 ⊗ rankOneWeyl C ζ 1) := by
  have h1 : isTilting C ζ (rankOneWeyl C ζ 1) :=
    ⟨isTypeOne_weylModule_of_unique C k ζ _ 1 rfl, isTilting_natural C k ζ _ Nat.cast_one⟩
  refine ⟨isTilting_tensorObj C ζ h1 h1, ⟨?_, fun e he => ?_⟩, ?_, fun y hy => ?_⟩
  · exact ⟨⟨weylTmul C ζ _ _ 0 0, 0, weylTmul_zero_zero_ne_zero C ζ _ rfl⟩⟩
  · rcases eq_zero_or_eq_id_of_idempotent_tensorSquare C ζ _ rfl hq e.1
      (fun a t => e.2.apply a t) (fun t => congrArg (fun g => g.1 t) he) with h | h
    · exact Or.inl (Hopf.FDRep.hom_ext h)
    · exact Or.inr (Hopf.FDRep.hom_ext h)
  · exact weightSpace_tensorSquare_two_ne_bot C ζ _ rfl
  · obtain ⟨p, rfl⟩ := exists_eq_of_weightSpace_tensorSquare_ne_bot C ζ _ rfl hy
    have e : ((fun _ => 2 : I → ℤ) - fun _ => 2 - 2 * ((p.1 : ℕ) : ℤ) - 2 * ((p.2 : ℕ) : ℤ)) =
        ((p.1 : ℕ) + (p.2 : ℕ)) • C.simpleRoot default := by
      rw [simpleRoot_of_unique]
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_add]
      ring
    rw [e]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self _)) _

/-- In rank one the tensor square of the natural module, of dimension four, is not isomorphic
to the Weyl module of highest weight `2`, of dimension three. -/
theorem not_nonempty_iso_tensorSquare_rankOneWeyl_two :
    ¬ Nonempty (rankOneWeyl C ζ 1 ⊗ rankOneWeyl C ζ 1 ≅ rankOneWeyl C ζ 2) := by
  rintro ⟨e⟩
  have h := (Hopf.FDRep.linearEquivOfIso e).finrank_eq
  have h1 : finrank k (rankOneWeyl C ζ 1 ⊗ rankOneWeyl C ζ 1).V = (1 + 1) * (1 + 1) :=
    finrank_tensorModule_weylModule C ζ _ _ 1 1 rfl rfl
  have h2 : finrank k (rankOneWeyl C ζ 2).V = 2 + 1 := finrank_weylModule_of_unique C ζ _ 2 rfl
  omega

end Object

end Tilting
