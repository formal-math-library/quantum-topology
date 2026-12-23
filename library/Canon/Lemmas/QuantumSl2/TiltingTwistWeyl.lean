/-
The twist of the Weyl modules of quantum `sl₂` with their divided powers, and of their images in
the quotient of the tilting modules by the negligible morphisms.
-/
import Canon.QuantumSl2.Verlinde
import Canon.Lemmas.QuantumSl2.TiltingBasic
import Canon.Lemmas.QuantumSl2.TwistWeyl

/-!
# The twist of the Weyl modules with their divided powers

The twist of a tilting module is the twist of its underlying weight module, and the Weyl module
`V_n` with the divided powers `E ^ r / [r]!`, `F ^ r / [r]!` has the Weyl module of highest weight
`n` as underlying weight module.  So the twist of `V_n`, when it is tilting, is the scalar
`s ^ (n (n + 2))`, that is `q ^ (n (n + 2) / 2)` for `q = s ^ 2`
(`QuantumSl2.TiltingCat.twist_hom_app_weyl`), and so is the twist of its image in the quotient by
the negligible morphisms (`QuantumSl2.VerlindeCat.twist_hom_app_functor_obj_weyl`).  At the
parameter `s⁻¹` the scalar is the inverse one, `s ^ (-n (n + 2))`
(`QuantumSl2.VerlindeCat.twist_inv_hom_app_functor_obj_weyl`).
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory WeightModuleB

universe u

variable {k : Type u} [Field k]

namespace TiltingCat

variable (s : kˣ)

/-- The functor forgetting the divided powers takes the twist of a tilting module to the twist of
its underlying weight module. -/
theorem toFundamental_map_twist_hom_app (X : TiltingCat (s ^ 2)) :
    (toFundamental (s ^ 2)).map ((twist s).hom.app X) =
      (FundamentalCat.twist s).hom.app ((toFundamental (s ^ 2)).obj X) :=
  rfl

/-- **The twist of a Weyl module with its divided powers.** When the Weyl module `V_n` with its
divided powers is tilting, its twist is the scalar `s ^ (n (n + 2))`, that is
`q ^ (n (n + 2) / 2)`. -/
theorem twist_hom_app_weyl {n : ℕ} (h : IsTilting (s ^ 2) (LusztigModule.weyl (s ^ 2) n)) :
    (twist s).hom.app (⟨LusztigModule.weyl (s ^ 2) n, h⟩ : TiltingCat (s ^ 2)) =
      (s : k) ^ (n * (n + 2)) • 𝟙 (⟨LusztigModule.weyl (s ^ 2) n, h⟩ : TiltingCat (s ^ 2)) := by
  apply (toFundamental (s ^ 2)).map_injective
  have h1 : (toFundamental (s ^ 2)).map ((s : k) ^ (n * (n + 2)) •
        𝟙 (⟨LusztigModule.weyl (s ^ 2) n, h⟩ : TiltingCat (s ^ 2))) =
      (s : k) ^ (n * (n + 2)) •
        𝟙 (⟨weylModule (s ^ 2) n, h.isFundamentalSummand⟩ : FundamentalCat (s ^ 2)) :=
    ((toFundamental (s ^ 2)).map_smul _ _).trans
      (congrArg _ ((toFundamental (s ^ 2)).map_id _))
  exact (FundamentalCat.twist_hom_app_weylModule s h.isFundamentalSummand).trans h1.symm

/-- The twist of a Weyl module with its divided powers at the parameter `s⁻¹`: the scalar
`s ^ (-n (n + 2))`, the inverse of the one at `s`. -/
theorem twist_inv_hom_app_weyl {n : ℕ}
    (h : IsTilting (s⁻¹ ^ 2) (LusztigModule.weyl (s⁻¹ ^ 2) n)) :
    (twist s⁻¹).hom.app (⟨LusztigModule.weyl (s⁻¹ ^ 2) n, h⟩ : TiltingCat (s⁻¹ ^ 2)) =
      ((s : k) ^ (n * (n + 2)))⁻¹ •
        𝟙 (⟨LusztigModule.weyl (s⁻¹ ^ 2) n, h⟩ : TiltingCat (s⁻¹ ^ 2)) := by
  rw [twist_hom_app_weyl, Units.val_inv_eq_inv_val, inv_pow (s : k) (n * (n + 2))]

end TiltingCat

namespace VerlindeCat

variable (s : kˣ)

/-- The twist of the class of a tilting module in the quotient by the negligible morphisms is
the class of its twist. -/
theorem twist_hom_app_functor_obj (X : TiltingCat (s ^ 2)) :
    (twist s).hom.app ((functor s).obj X) = (functor s).map ((TiltingCat.twist s).hom.app X) :=
  rfl

/-- **The twist of the image of a Weyl module with its divided powers.** On the image `W_n` of
the Weyl module `V_n` in the quotient of the tilting modules by the negligible morphisms the
twist is the scalar `s ^ (n (n + 2))`, that is `q ^ (n (n + 2) / 2)`. -/
theorem twist_hom_app_functor_obj_weyl {n : ℕ}
    (h : IsTilting (s ^ 2) (LusztigModule.weyl (s ^ 2) n)) :
    (twist s).hom.app ((functor s).obj ⟨LusztigModule.weyl (s ^ 2) n, h⟩) =
      (s : k) ^ (n * (n + 2)) • 𝟙 ((functor s).obj ⟨LusztigModule.weyl (s ^ 2) n, h⟩) := by
  have h1 := congrArg (tiltingNegligibleIdeal s).quotientFunctor.map
    (TiltingCat.twist_hom_app_weyl s h)
  exact h1.trans (((tiltingNegligibleIdeal s).quotientFunctor.map_smul _ _).trans
    (congrArg _ ((tiltingNegligibleIdeal s).quotientFunctor.map_id _)))

/-- The twist of the image of a Weyl module with its divided powers at the parameter `s⁻¹`: the
scalar `s ^ (-n (n + 2))`, the inverse of the one at `s`. -/
theorem twist_inv_hom_app_functor_obj_weyl {n : ℕ}
    (h : IsTilting (s⁻¹ ^ 2) (LusztigModule.weyl (s⁻¹ ^ 2) n)) :
    (twist s⁻¹).hom.app ((functor s⁻¹).obj ⟨LusztigModule.weyl (s⁻¹ ^ 2) n, h⟩) =
      ((s : k) ^ (n * (n + 2)))⁻¹ •
        𝟙 ((functor s⁻¹).obj ⟨LusztigModule.weyl (s⁻¹ ^ 2) n, h⟩) := by
  rw [twist_hom_app_functor_obj_weyl, Units.val_inv_eq_inv_val, inv_pow (s : k) (n * (n + 2))]

end VerlindeCat

end QuantumSl2
