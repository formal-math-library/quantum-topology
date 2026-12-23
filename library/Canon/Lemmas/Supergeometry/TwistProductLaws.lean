/-
The laws of the products of sections of the twists of dimension 0|1.
-/
import Canon.Lemmas.Supergeometry.Frames
import Canon.Lemmas.Supergeometry.FunctionsSheaf.Universal
import Canon.Lemmas.Supergeometry.TwistUnion

/-!
# The laws of products of sections of the twist

The products of sections of the twist on disjoint unions are bilinear and respect the grading.

## Main results

* `Supermanifold.OddFamily.TwistSection.IsProduct.smul_right`: a function that passes the first
  factor.
* `Supermanifold.OddFamily.TwistSection.IsProduct.parity`: the grading of a product.
-/

open TopologicalSpace

noncomputable section

universe u

namespace Supermanifold

section Parity

variable {A : SuperCommAlgebra.{u}}

theorem evenPart_iterate_parity (m : ℕ) (a : A) : evenPart (A.parity^[m] a) = evenPart a := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => exact (ih _).trans (by simp only [evenPart, A.parity_parity, add_comm])

theorem oddComponent_iterate_parity (m : ℕ) (a : A) :
    oddComponent (A.parity^[m] a) = (-1) ^ m * oddComponent a := by
  induction m generalizing a with
  | zero =>
    rw [pow_zero, one_mul]
    rfl
  | succ m ih =>
    refine (ih _).trans ?_
    rw [pow_succ, mul_assoc, neg_one_mul]
    refine congrArg _ ?_
    rw [oddComponent, oddComponent, A.parity_parity, ← smul_neg, neg_sub]

/-- The sign rule for a factor that passes others and is flipped `m` times. -/
theorem mul_iterate_parity_mul (m : ℕ) (a b c : A) : c * A.parity^[m] (a * b) =
    evenPart a * (c * A.parity^[m] b) +
      oddComponent a * ((-1) ^ m * A.parity c * A.parity^[m] b) := by
  rw [iterate_map_mul, ← mul_assoc, mul_eq_evenPart_mul_add c, evenPart_iterate_parity,
    oddComponent_iterate_parity, add_mul, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
    ((Commute.neg_one_left _).pow_left _).left_comm]

theorem parity_mul_iterate_parity (l m : ℕ) (b c : A) :
    (-1) ^ (m + l) * A.parity (c * A.parity^[m] b) =
      (-1) ^ m * A.parity c * A.parity^[m] ((-1) ^ l * A.parity b) := by
  have h : A.parity^[m] ((-1) ^ l) = (-1) ^ l :=
    Function.iterate_fixed (by rw [map_pow, map_neg, map_one]) m
  have h' : A.parity (A.parity^[m] b) = A.parity^[m] (A.parity b) :=
    (Function.iterate_succ_apply' _ _ _).symm
  rw [iterate_map_mul, h, map_mul, h', pow_add]
  exact ((Commute.neg_one_left _).pow_left _).mul_mul_mul_comm _ _

end Parity

namespace OddFamily.TwistSection

variable {S T : Supermanifold.{u}} {Y₁ Y₂ Y : OddFamily S} {i₁ : Isometry (.id S) Y₁ Y}
  {i₂ : Isometry (.id S) Y₂ Y} {U V : Opens S.space} {n : ℤ} {s₁ s₁' : Y₁.TwistSection n U}
  {s₂ s₂' : Y₂.TwistSection n U} {s s' : Y.TwistSection n U}

namespace IsProduct

theorem add_left (h : IsProduct i₁ i₂ s₁ s₂ s) (h' : IsProduct i₁ i₂ s₁' s₂ s') :
    IsProduct i₁ i₂ (s₁ + s₁') s₂ (s + s') := fun φ₁ φ₂ φ hU₁ hU₂ hU e₁ e₂ =>
  (congrArg₂ (· + ·) (h φ₁ φ₂ φ hU₁ hU₂ hU e₁ e₂) (h' φ₁ φ₂ φ hU₁ hU₂ hU e₁ e₂)).trans
    (add_mul _ _ _).symm

theorem add_right (h : IsProduct i₁ i₂ s₁ s₂ s) (h' : IsProduct i₁ i₂ s₁ s₂' s') :
    IsProduct i₁ i₂ s₁ (s₂ + s₂') (s + s') := fun φ₁ φ₂ φ hU₁ hU₂ hU e₁ e₂ =>
  (congrArg₂ (· + ·) (h φ₁ φ₂ φ hU₁ hU₂ hU e₁ e₂) (h' φ₁ φ₂ φ hU₁ hU₂ hU e₁ e₂)).trans
    ((mul_add _ _ _).symm.trans (congrArg _ (iterate_map_add _ _ _ _).symm))

theorem smul_left (a : S.functions U) (h : IsProduct i₁ i₂ s₁ s₂ s) :
    IsProduct i₁ i₂ (a • s₁) s₂ (a • s) := fun φ₁ φ₂ φ hU₁ hU₂ hU e₁ e₂ => by
  have e : φ.base.pullTo hU a = φ₁.base.pullTo hU₁ a :=
    congrArg (fun r : SuperCommAlgebra.Hom _ _ => r a) (Hom.pullTo_congr e₁.1 _ _)
  exact (congrArg₂ (· * ·) e (h φ₁ φ₂ φ hU₁ hU₂ hU e₁ e₂)).trans (mul_assoc _ _ _).symm

theorem restrict (hUV : U ≤ V) {s₁ : Y₁.TwistSection n V} {s₂ : Y₂.TwistSection n V}
    {s : Y.TwistSection n V} (h : IsProduct i₁ i₂ s₁ s₂ s) :
    IsProduct i₁ i₂ (s₁.restrict hUV) (s₂.restrict hUV) (s.restrict hUV) :=
  fun φ₁ φ₂ φ _ _ _ => h φ₁ φ₂ φ _ _ _

theorem parity (h : IsProduct i₁ i₂ s₁ s₂ s) :
    IsProduct i₁ i₂ s₁.parity s₂.parity s.parity := fun {T k₁ k₂} φ₁ φ₂ φ hU₁ hU₂ hU e₁ e₂ => by
  have hs : s.parity.coeff φ hU = (-1) ^ (n.natAbs * (k₁ + k₂)) *
    (T.functions ⊤).parity (s.coeff φ hU) := rfl
  have h₁ : s₁.parity.coeff φ₁ hU₁ = (-1) ^ (n.natAbs * k₁) *
    (T.functions ⊤).parity (s₁.coeff φ₁ hU₁) := rfl
  have h₂ : s₂.parity.coeff φ₂ hU₂ = (-1) ^ (n.natAbs * k₂) *
    (T.functions ⊤).parity (s₂.coeff φ₂ hU₂) := rfl
  rw [hs, h₁, h₂, h φ₁ φ₂ φ hU₁ hU₂ hU e₁ e₂, mul_add, parity_mul_iterate_parity]

theorem smul_right (a : S.functions U) (h : IsProduct i₁ i₂ s₁ s₂ s)
    (h' : IsProduct i₁ i₂ s₁.parity s₂ s') :
    IsProduct i₁ i₂ s₁ (a • s₂) (evenPart a • s + oddComponent a • s') :=
  fun {T k₁ k₂} φ₁ φ₂ φ hU₁ hU₂ hU e₁ e₂ => by
    let A := T.functions ⊤
    have e : φ.base.pullTo hU a = φ₂.base.pullTo hU₂ a :=
      congrArg (fun r : SuperCommAlgebra.Hom _ _ => r a) (Hom.pullTo_congr e₂.1 _ _)
    have hs : (evenPart a • s + oddComponent a • s').coeff φ hU =
        φ.base.pullTo hU (evenPart a) * s.coeff φ hU +
          φ.base.pullTo hU (oddComponent a) * s'.coeff φ hU := rfl
    have h₁ : s₁.parity.coeff φ₁ hU₁ = (-1) ^ (n.natAbs * k₁) * A.parity (s₁.coeff φ₁ hU₁) := rfl
    have h₂ : (a • s₂).coeff φ₂ hU₂ = φ₂.base.pullTo hU₂ a * s₂.coeff φ₂ hU₂ := rfl
    rw [hs, h φ₁ φ₂ φ hU₁ hU₂ hU e₁ e₂, h' φ₁ φ₂ φ hU₁ hU₂ hU e₁ e₂, h₁, h₂, map_evenPart,
      map_oddComponent, e, mul_iterate_parity_mul]

end IsProduct

end OddFamily.TwistSection

end Supermanifold

end
