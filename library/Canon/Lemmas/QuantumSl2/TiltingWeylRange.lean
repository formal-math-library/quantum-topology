/-
The first two Weyl modules of quantum `sl₂` are tilting modules for every parameter.
-/
import Canon.Lemmas.QuantumSl2.TiltingWeyl
import Canon.Lemmas.QuantumSl2.TiltingFundamental

/-!
# The first two Weyl modules with their divided powers

For every `q` the Weyl modules `V_0` and `V_1` of quantum `sl₂` with their divided powers are
tilting: they are the unit and the fundamental module.  Their images in the quotient of the tilting
modules by the negligible morphisms are the unit object and the fundamental object.
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory WeightModuleB

universe u

variable {k : Type u} [Field k]

namespace LusztigModule

variable {q : kˣ}

/-- An isomorphism of the underlying weight modules of two weight modules with divided powers is
an isomorphism of these, when on both the divided powers are the powers divided by the quantum
factorials. -/
def isoOfIsSmall {X Y : LusztigModule q} (hX : IsSmall X) (hY : IsSmall Y) (e : X.obj ≅ Y.obj) :
    X ≅ Y where
  hom := homOfIsSmall hX hY e.hom
  inv := homOfIsSmall hY hX e.inv
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

end LusztigModule

/-- The quantum integers `[1], …, [n]` do not vanish for `n ≤ 1`. -/
theorem qInt_ne_zero_of_le_one (q : kˣ) {n : ℕ} (hn : n ≤ 1) (j : ℕ) (h1 : 1 ≤ j) (hj : j ≤ n) :
    QuantumGroup.qInt q (j : ℤ) ≠ 0 := by
  rw [show j = 1 by omega, Nat.cast_one, QuantumGroup.qInt_one]
  exact one_ne_zero

/-- For every `q` the Weyl module of highest weight `0` with its divided powers is a tilting
module: it is the unit. -/
theorem isTilting_weyl_zero (q : kˣ) : IsTilting q (LusztigModule.weyl q 0) :=
  isTilting_weyl_of_qInt_ne_zero (qInt_ne_zero_of_le_one q zero_le_one)

/-- For every `q` the Weyl module of highest weight `1` with its divided powers is a tilting
module: it is the fundamental module. -/
theorem isTilting_weyl_one (q : kˣ) : IsTilting q (LusztigModule.weyl q 1) :=
  isTilting_weyl_of_qInt_ne_zero (qInt_ne_zero_of_le_one q le_rfl)

namespace VerlindeCat

variable (s : kˣ)

/-- For every `s` the image of the Weyl module of highest weight `0` in the quotient of the
tilting modules by the negligible morphisms is the unit object. -/
theorem nonempty_functor_obj_weyl_zero_iso_unit
    (h : IsTilting (s ^ 2) (LusztigModule.weyl (s ^ 2) 0)) :
    Nonempty ((VerlindeCat.functor s).obj ⟨LusztigModule.weyl (s ^ 2) 0, h⟩ ≅
      𝟙_ (VerlindeCat s)) := by
  obtain ⟨e⟩ := nonempty_weylModule_zero_iso (s ^ 2)
  let f : (⟨LusztigModule.weyl (s ^ 2) 0, h⟩ : TiltingCat (s ^ 2)) ≅ 𝟙_ (TiltingCat (s ^ 2)) :=
    (IsTilting (s ^ 2)).isoMk (LusztigModule.isoOfIsSmall
      (LusztigModule.isSmall_weyl (qInt_ne_zero_of_le_one _ zero_le_one))
      (LusztigModule.isSmall_unit _) e)
  exact ⟨(VerlindeCat.functor s).mapIso f⟩

/-- For every `s` the image of the Weyl module of highest weight `1` in the quotient of the
tilting modules by the negligible morphisms is the fundamental object. -/
theorem nonempty_fundamental_iso_functor_obj_weyl_one
    (h : IsTilting (s ^ 2) (LusztigModule.weyl (s ^ 2) 1)) :
    Nonempty (fundamental s ≅
      (VerlindeCat.functor s).obj ⟨LusztigModule.weyl (s ^ 2) 1, h⟩) := by
  obtain ⟨e⟩ := nonempty_weylModule_one_iso (s ^ 2)
  let f : (⟨LusztigModule.weyl (s ^ 2) 1, h⟩ : TiltingCat (s ^ 2)) ≅
      ⟨LusztigModule.std (s ^ 2), isTilting_std⟩ :=
    (IsTilting (s ^ 2)).isoMk (LusztigModule.isoOfIsSmall
      (LusztigModule.isSmall_weyl (qInt_ne_zero_of_le_one _ le_rfl))
      (LusztigModule.isSmall_std _) e)
  exact ⟨(VerlindeCat.functor s).mapIso f.symm⟩

end VerlindeCat

end QuantumSl2
