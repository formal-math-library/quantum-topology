import Canon.Lemmas.Supergeometry.Line.Untwisted
import Canon.Supergeometry.EuclideanLine.Twist.Fermionic

/-!
# Powers of the constant twist

The constant twist is a unit for the tensor product of twists.

## Main results

* `Supermanifold.FermionicPowers.isProduct_constantTwist`: the constant twist is a unit.
* `Supermanifold.FermionicPowers.isPower_constantTwist`: its powers are constant.
* `Supermanifold.FermionicPowers.exists_twist_zero_eq`: the constant twist is the twist of degree
  zero.
-/

open TopologicalSpace Set
open scoped Manifold

noncomputable section

universe u

namespace Supermanifold

namespace ModuleSheaf

variable {S : Supermanifold.{u}}

/-- Multiplication of sections by functions. -/
def smulBilinear (V : ModuleSheaf S) : Bilinear (functionsSheaf S) V V :=
  (Operator.id V).smulBilinear

/-- The functions are a unit for the tensor product. -/
theorem isTensor_smulBilinear (V : ModuleSheaf S) : (smulBilinear V).IsTensor := fun W b => by
  have h : (functionsSheaf S).parity ⊤ (1 : S.functions ⊤) = (1 : S.functions ⊤) :=
    map_one (S.functions ⊤).parity
  have hb := (b.applyLeft h).map_smul
  have e : ∀ U x, (b.applyLeft h).app U x = b.app U (1 : S.functions U) x :=
    fun U x => congrArg (b.app U · x) (restrict_one U)
  refine ⟨b.applyLeft h, fun U a x => ?_, fun L hL =>
    Operator.ext (funext fun U => LinearMap.ext fun x => ?_)⟩
  · refine (hb U (show S.functions U from a) x).trans ((congrArg ((show S.functions U from a) • ·)
      (e U x)).trans ((b.app_smul_left U a _ x).symm.trans ?_))
    exact congrArg (b.app U · x) (mul_one (show S.functions U from a))
  · exact (congrArg (L.app U) (one_smul (S.functions U) x)).symm.trans
      ((hL U (1 : S.functions U) x).trans (e U x).symm)

theorem Bilinear.app_smul_smul_of_degree {V V' W : ModuleSheaf S} (b : Bilinear V V' W)
    {U : Opens S.space} (a : S.functions U) {c : S.functions U} {x : V.sections U} {p q : ℕ}
    (hx : V.HasDegree x p) (hc : (functionsSheaf S).HasDegree c q) (y : V'.sections U) :
    b.app U (a • x) (c • y) = (-1 : ℤ) ^ (p * q) • (a * c) • b.app U x y := by
  rw [b.app_smul_left, b.app_smul_right_of_degree hc hx, smul_comm a, smul_smul, mul_comm q]

end ModuleSheaf

namespace FermionicPowers

open ModuleSheaf

theorem isConstant_constantTwist :
    IsConstant (constantTwist 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}) :=
  ⟨fun {S} _ _ _ => (1 : S.functions ⊤),
    fun {S} _ _ _ => ⟨(map_one (S.functions ⊤).parity).trans (one_smul ℤ (1 : S.functions ⊤)).symm,
      isFreeOn_functionsSheaf S⟩,
    fun {_ _ f} _ _ _ _ _ _ _ => map_one (f.pullback ⊤).toAlgHom,
    fun {S} _ _ _ _ _ _ _ => one_mul (1 : S.functions ⊤),
    fun {S} _ _ _ _ _ _ _ _ _ _ => one_mul (1 : S.functions ⊤)⟩

/-- The constant twist is a unit for the tensor product. -/
theorem isProduct_constantTwist (T : LineTwist 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}) :
    IsProduct (constantTwist 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}) T T := by
  refine ⟨fun B => smulBilinear (T.obj B), fun B => isTensor_smulBilinear _,
    fun φ U x y => (T.map φ).app_smul U x y,
    fun {S} _ _ _ _ _ _ g U x₂ y₂ x₁ y₁ p q hp hq => ?_,
    fun {S} A => one_smul (S.functions ⊤) (T.one A),
    fun {S} _ _ _ _ _ _ _ _ _ w U x y x' y' p q hp hq => ?_⟩
  · exact (T.glue g).app_smul_smul_of_degree (show S.functions U from x₂) hp hq y₁
  · exact (T.union w).app_smul_smul_of_degree (show S.functions U from x) hp hq y'

theorem isPower_constantTwist :
    ∀ n : ℕ, IsPower (constantTwist 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}) n (constantTwist _ _)
  | 0 => isConstant_constantTwist
  | n + 1 => ⟨constantTwist _ _, isPower_constantTwist n, isProduct_constantTwist _⟩

/-- Every constant twist is the power of the fermionic twist of degree zero. -/
theorem exists_twist_zero_eq (P : FermionicPowers.{u})
    {T : LineTwist 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}} (h : IsConstant T) :
    ∃ P' : FermionicPowers.{u}, P'.twist 0 = T := by
  have e {k : ℤ} (hk : k ≠ 0) : Function.update P.twist 0 T k = P.twist k :=
    Function.update_of_ne hk T P.twist
  have e₁ := e one_ne_zero
  have e₂ := e (neg_ne_zero.2 one_ne_zero)
  refine ⟨⟨Function.update P.twist 0 T, e₂ ▸ P.isFermionic, fun n => ?_, fun n => ?_,
    e₁ ▸ e₂ ▸ P.exists_isEquivalence⟩, Function.update_self 0 T P.twist⟩
  all_goals
    rcases n with _ | n
    · exact h
  · exact e₂ ▸ e (neg_ne_zero.2 (Int.natCast_ne_zero.2 n.succ_ne_zero)) ▸ P.isPower_neg _
  · exact e₁ ▸ e (Int.natCast_ne_zero.2 n.succ_ne_zero) ▸ P.isPower _

end FermionicPowers

end Supermanifold

end
