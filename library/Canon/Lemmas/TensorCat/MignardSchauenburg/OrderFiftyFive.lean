/-
The two inflated cocycles on the group of order 55.
-/
import Canon.GroupCohomology.Cocycle3OnProd
import Canon.Lemmas.TensorCat.MignardSchauenburg.Inequivalent
import Canon.Lemmas.TensorCat.MignardSchauenburg.Model
import Canon.Lemmas.TensorCat.MignardSchauenburg.ModularData
import Canon.TensorCat.GaussSum
import Canon.TensorCat.ModularTensorCategory

/-!
# The centres of the two twisted groups of order 55

* `isModularTensorCategory_centerTwist`, `isPositiveTwist_centerTwist`: the centre of a twisted
  finite group is modular and its inherited twist is positive.
* `isNormalizedMulCocycle₃_inflCocycle`: the inflated cocycles are normalised.
* `exists_cocycles_order55`: on `ℤ/11 ⋊ ℤ/5`, with the generator multiplying by `3`, there are
  two normalised cocycles whose centres have `49` classes of simple objects, the same modular
  data and no braided equivalence.
-/

open CategoryTheory MonoidalCategory groupCohomology
open scoped SemidirectProduct

namespace TensorCat

namespace VecG

variable {G : Type} [Group G] [Finite G] (ω : mulCocycles₃ G ℂˣ)

/-- The centre of a twisted finite group is a modular tensor category. -/
theorem isModularTensorCategory_centerTwist :
    IsModularTensorCategory ℂ (centerTwist ℂ ω) := by
  classical
  obtain ⟨hpre, hfin, hS⟩ :=
    isModular_pivotalTwist_drinfeldCenter ℂ ω (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  let _ := Fintype.ofFinite (SimpleClass (DrinfeldCenter (VecG ℂ ω)))
  exact ⟨hpre, inferInstance, (Matrix.isUnit_iff_isUnit_det _).2
    (isUnit_iff_ne_zero.2 (Matrix.nondegenerate_iff_det_ne_zero.1 hS))⟩

/-- The dimensions of the simple objects of the centre are positive. -/
theorem isPositiveTwist_centerTwist : IsPositiveTwist (RingHom.id ℂ) (centerTwist ℂ ω) := by
  refine ⟨(isModular_pivotalTwist_drinfeldCenter ℂ ω
    (Nat.cast_ne_zero.2 Nat.card_pos.ne')).1, fun a => ⟨Fintype.card (centerι a.out), ?_, ?_⟩⟩
  · exact Nat.cast_pos.2 (Fintype.card_pos_iff.2 (nonempty_centerι_of_simple a.out))
  · rw [ribbonScalarDim_center, RingHom.id_apply]
    exact (Complex.ofReal_natCast _).symm

end VecG

namespace MignardSchauenburg

open VecG

/-- The inflated cocycles are normalised. -/
theorem isNormalizedMulCocycle₃_inflCocycle {G : Type} [Group G] {p : ℕ} [NeZero p]
    (π : G →* Multiplicative (ZMod p)) (u : ℕ) :
    IsNormalizedMulCocycle₃ fun a b c => (inflCocycle π u).1 a b c :=
  ⟨mem_mulCocycles₃.1 (inflCocycle π u).2,
    fun _ _ => inflatedCocycle_of_map_eq_one_mid π _ _ (map_one π) _ _⟩

/-- For a frame with `p = 5` and `q = 11` the cocycles of `1` and `4` have `49` classes each, the
same modular data and no braided equivalence. -/
theorem Frame.inflCocycle_one_four {G : Type} [Group G] [Finite G] [Fact (Nat.Prime 5)]
    [Fact (Nat.Prime 11)] (F : Frame G 5 11) :
    (rank (DrinfeldCenter (VecG ℂ (inflCocycle F.proj (1 ^ 2)))) = 49 ∧
      rank (DrinfeldCenter (VecG ℂ (inflCocycle F.proj (2 ^ 2)))) = 49) ∧
    HaveSameModularData ℂ (centerTwist ℂ (inflCocycle F.proj (1 ^ 2)))
      (centerTwist ℂ (inflCocycle F.proj (2 ^ 2))) ∧
    ¬IsBraidedEquivalent ℂ (DrinfeldCenter (VecG ℂ (inflCocycle F.proj (1 ^ 2))))
      (DrinfeldCenter (VecG ℂ (inflCocycle F.proj (2 ^ 2)))) := by
  have hp : (5 : ℕ) ≠ 2 := by decide
  have h1 : ((1 : ℕ) : ZMod 5) ≠ 0 := of_decide_eq_true rfl
  have h2 : ((2 : ℕ) : ZMod 5) ≠ 0 := of_decide_eq_true rfl
  have h14 : ((1 ^ 2 : ℕ) : ZMod 5) ≠ ((2 ^ 2 : ℕ) : ZMod 5) := of_decide_eq_true rfl
  have c1 := F.card_simpleClass hp h1
  have c2 := F.card_simpleClass hp h2
  refine ⟨⟨?_, ?_⟩, F.haveSameModularData hp h1 h2, F.not_isBraidedEquivalent hp h2 h14⟩
  · rw [rank]
    omega
  · rw [rank]
    omega

/-- The two cocycles on the group of order 55. -/
theorem exists_cocycles_order55 :
    ∃ φ : Multiplicative (ZMod 5) →* MulAut (Multiplicative (ZMod 11)),
      (∀ a : ZMod 11,
        φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd a) = Multiplicative.ofAdd (3 * a)) ∧
      ∃ (_ : Fintype (Multiplicative (ZMod 11) ⋊[φ] Multiplicative (ZMod 5)))
        (ω ω' : mulCocycles₃ (Multiplicative (ZMod 11) ⋊[φ] Multiplicative (ZMod 5)) ℂˣ),
        IsNormalizedMulCocycle₃ (fun a b c => ω.1 a b c) ∧
        IsNormalizedMulCocycle₃ (fun a b c => ω'.1 a b c) ∧
        (rank (DrinfeldCenter (VecG ℂ ω)) = 49 ∧ rank (DrinfeldCenter (VecG ℂ ω')) = 49) ∧
        HaveSameModularData ℂ (centerTwist ℂ ω) (centerTwist ℂ ω') ∧
        ¬IsBraidedEquivalent ℂ (DrinfeldCenter (VecG ℂ ω)) (DrinfeldCenter (VecG ℂ ω')) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let n : (ZMod 11)ˣ := Units.mk ((3 : ℕ) : ZMod 11) ((4 : ℕ) : ZMod 11) (by decide) (by decide)
  have hn : n ^ 5 = 1 := by decide
  have hn1 : n ≠ 1 := by decide
  let _ : Finite (Multiplicative (ZMod 11) ⋊[powerAut n hn] Multiplicative (ZMod 5)) :=
    Finite.of_equiv _ (semidirectCoord _).symm
  refine ⟨powerAut n hn, fun a => Multiplicative.toAdd.injective ?_,
    Fintype.ofEquiv _ (semidirectCoord _).symm, _, _, isNormalizedMulCocycle₃_inflCocycle _ _,
    isNormalizedMulCocycle₃_inflCocycle _ _,
    Frame.inflCocycle_one_four (Frame.ofSemidirect (powerAut n hn) n hn hn1
      (toAdd_powerAut n hn))⟩
  rw [toAdd_powerAut, toAdd_ofAdd, ZMod.val_one, pow_one, toAdd_ofAdd, toAdd_ofAdd]
  rfl

end MignardSchauenburg

end TensorCat
