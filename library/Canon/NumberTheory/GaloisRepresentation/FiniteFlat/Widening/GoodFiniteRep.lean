import Canon.NumberTheory.GaloisRepresentation.FiniteFlat
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra


noncomputable section

open CategoryTheory WithConv

namespace FiniteFlatWidening.GoodFinite

theorem two_cases : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by
  decide

theorem ofAdd_one_mul_self :
    (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by
  decide

theorem ofAdd_one_ne_one : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by
  decide

theorem neg_one_ne_one_padicAlgCl : (-1 : PadicAlgCl 2) ≠ 1 := by
  intro h
  have h2 : (2 : PadicAlgCl 2) = 0 := by
    rw [show (2 : PadicAlgCl 2) = 1 - (-1) by ring, h, sub_self]
  exact two_ne_zero h2

def sign : Multiplicative (ZMod 2) →* PadicAlgCl 2 where
  toFun x := if x = 1 then 1 else -1
  map_one' := if_pos rfl
  map_mul' x y := by
    rcases two_cases x with rfl | rfl <;> rcases two_cases y with rfl | rfl <;>
      simp [ofAdd_one_mul_self]

theorem hom_apply_eq (f : Multiplicative (ZMod 2) →* PadicAlgCl 2) :
    f (Multiplicative.ofAdd 1) = 1 ∨ f (Multiplicative.ofAdd 1) = -1 := by
  rw [← mul_self_eq_one_iff, ← map_mul, ofAdd_one_mul_self, map_one]

open scoped Classical in
def charEquiv : Multiplicative (ZMod 2) ≃* (Multiplicative (ZMod 2) →* PadicAlgCl 2) where
  toFun x := if x = 1 then 1 else sign
  invFun f := if f (Multiplicative.ofAdd 1) = 1 then 1 else Multiplicative.ofAdd 1
  left_inv x := by
    rcases two_cases x with rfl | rfl
    · simp
    · simp [sign, neg_one_ne_one_padicAlgCl]
  right_inv f := by
    rcases hom_apply_eq f with h | h
    · simp only [h, if_true]
      refine MonoidHom.ext fun x => ?_
      rcases two_cases x with rfl | rfl
      · simp
      · simp [h]
    · simp only [h, neg_one_ne_one_padicAlgCl, if_false, ofAdd_one_ne_one]
      refine MonoidHom.ext fun x => ?_
      rcases two_cases x with rfl | rfl
      · simp
      · simp [h, sign]
  map_mul' x y := by
    rcases two_cases x with rfl | rfl <;> rcases two_cases y with rfl | rfl
    · simp
    · simp
    · simp
    · simp only [ofAdd_one_mul_self, ofAdd_one_ne_one, if_false, if_true]
      refine MonoidHom.ext fun z => ?_
      rcases two_cases z with rfl | rfl <;> simp [sign]

theorem algHom_single_eq (φ : AddMonoidAlgebra ℤ_[2] (ZMod 2) →ₐ[ℤ_[2]] PadicAlgCl 2)
    (k : ZMod 2) :
    φ (AddMonoidAlgebra.single k 1) = 1 ∨ φ (AddMonoidAlgebra.single k 1) = -1 := by
  rw [← mul_self_eq_one_iff, ← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]
  have hk : k + k = 0 := by revert k; decide
  rw [hk]
  exact map_one φ

theorem comp_algHom_eq (τ : PadicAlgCl 2 →ₐ[ℚ_[2]] PadicAlgCl 2)
    (φ : AddMonoidAlgebra ℤ_[2] (ZMod 2) →ₐ[ℤ_[2]] PadicAlgCl 2) :
    (τ.restrictScalars ℤ_[2]).comp φ = φ :=
  AddMonoidAlgebra.algHom_ext (fun k => by
    rcases algHom_single_eq φ k with h | h <;> simp [h])
    (AlgHom.ext fun x => (AlgHom.commutes _ x).trans (AlgHom.commutes _ x).symm)

theorem isGood_zmodTwo :
    letI : TopologicalSpace (ZMod 2) := ⊥
    (Representation.trivial (ZMod 2) Gal(PadicAlgCl 2/ℚ_[2]) (ZMod 2)).IsGood := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  intro U _ _
  rcases Ideal.eq_bot_or_top U with rfl | rfl
  · refine ⟨AddMonoidAlgebra ℤ_[2] (ZMod 2), inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance,
      ((Submodule.quotEquivOfEqBot (⊥ : Submodule (ZMod 2) (ZMod 2))
        rfl).toAddEquiv.toMultiplicative.trans
          (charEquiv.trans (AddMonoidAlgebra.liftMulEquiv ℤ_[2] (PadicAlgCl 2) (ZMod 2)))),
      fun σ x => ?_⟩
    rw [comp_algHom_eq]
    simp
  · have : Subsingleton (Multiplicative (ZMod 2 ⧸ (⊤ : Submodule (ZMod 2) (ZMod 2)))) :=
      ⟨fun a b => Multiplicative.toAdd.injective (Subsingleton.elim _ _)⟩
    have : Subsingleton (ℤ_[2] →ₐ[ℤ_[2]] PadicAlgCl 2) :=
      ⟨fun f g => AlgHom.ext fun x => (f.commutes x).trans (g.commutes x).symm⟩
    have : Subsingleton (WithConv (ℤ_[2] →ₐ[ℤ_[2]] PadicAlgCl 2)) :=
      ⟨fun a b => WithConv.ofConv_injective (Subsingleton.elim _ _)⟩
    exact ⟨ℤ_[2], inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      { toFun := fun _ => 1, invFun := fun _ => 1, left_inv := fun _ => Subsingleton.elim _ _,
        right_inv := fun _ => Subsingleton.elim _ _,
        map_mul' := fun _ _ => Subsingleton.elim _ _ },
      fun _ _ => Subsingleton.elim _ _⟩

def zmodTwoAtTwo : PadicAlgCl.GoodFiniteRep.{0} 2 (ZMod 2) :=
  ⟨Rep.of (Representation.trivial (ZMod 2) Gal(PadicAlgCl 2/ℚ_[2]) (ZMod 2)),
    ⟨inferInstance, fun x y => by by_cases hxy : x = y <;> simp [hxy]⟩, isGood_zmodTwo⟩

theorem card_zmodTwoAtTwo : Nat.card zmodTwoAtTwo.obj = 2 :=
  Nat.card_zmod 2

theorem not_odd_two : ¬ Odd 2 := by
  decide

end FiniteFlatWidening.GoodFinite
