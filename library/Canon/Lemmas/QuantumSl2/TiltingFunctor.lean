/-
The quotient functor from the tilting modules of quantum `sl₂` to their quotient by the
negligible morphisms.
-/
import Canon.QuantumSl2.Verlinde

/-!
# The quotient functor from the tilting modules

The quotient functor `QuantumSl2.VerlindeCat.functor s` from the tilting modules to their
quotient by the negligible morphisms is additive, linear, monoidal and braided, surjective on
objects and on morphisms, and it kills exactly the negligible morphisms, those `f : X ⟶ Y` for
which the quantum trace `Tr(f g K)` vanishes for every morphism `g : Y ⟶ X` of tilting modules
(`QuantumSl2.VerlindeCat.functor_map_eq_zero_iff`).  In particular the class of an endomorphism
of quantum trace different from zero is not zero
(`QuantumSl2.VerlindeCat.functor_map_ne_zero_of_qTrace_ne_zero`), and the class of a tilting
module is a zero object exactly when all its endomorphisms have quantum trace zero
(`QuantumSl2.VerlindeCat.isZero_functor_obj_iff`).
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory

universe u

variable {k : Type u} [Field k]

namespace VerlindeCat

variable (s : kˣ)

/-- The quotient functor from the tilting modules is additive. -/
instance functor_additive : (functor (k := k) s).Additive :=
  (tiltingNegligibleIdeal s).quotientFunctor_additive

/-- The quotient functor from the tilting modules is linear. -/
instance functor_linear : (functor (k := k) s).Linear k :=
  (tiltingNegligibleIdeal s).quotientFunctor_linear

/-- The quotient functor from the tilting modules is monoidal, with identities as structure
isomorphisms. -/
instance functor_monoidal : (functor (k := k) s).Monoidal :=
  (tiltingNegligibleIdeal s).quotientFunctor_monoidal

/-- The quotient functor from the tilting modules is braided. -/
noncomputable instance functor_braided : (functor (k := k) s).Braided :=
  (tiltingNegligibleIdeal s).quotientFunctor_braided

variable {s}

/-- The quotient functor from the tilting modules is surjective on objects. -/
theorem functor_obj_surjective : Function.Surjective (functor (k := k) s).obj :=
  (tiltingNegligibleIdeal s).quotientFunctor_obj_surjective

/-- The quotient functor from the tilting modules is surjective on morphisms. -/
theorem functor_map_surjective (X Y : TiltingCat (s ^ 2)) :
    Function.Surjective ((functor s).map : (X ⟶ Y) → _) :=
  (tiltingNegligibleIdeal s).quotientFunctor_map_surjective X Y

/-- The quotient functor from the tilting modules is full. -/
instance functor_full : (functor (k := k) s).Full :=
  ⟨fun {X Y} f => functor_map_surjective X Y f⟩

/-- The quotient functor from the tilting modules is essentially surjective. -/
instance functor_essSurj : (functor (k := k) s).EssSurj :=
  ⟨fun Y => by
    obtain ⟨X, rfl⟩ := functor_obj_surjective Y
    exact ⟨X, ⟨Iso.refl _⟩⟩⟩

/-- **The kernel of the quotient functor.** The quotient functor kills a morphism `f : X ⟶ Y` of
tilting modules exactly when `f` is negligible: the quantum trace `Tr(f g K)` of the composite of
`f` with every morphism `g : Y ⟶ X` of tilting modules vanishes. -/
theorem functor_map_eq_zero_iff {X Y : TiltingCat (s ^ 2)} (f : X ⟶ Y) :
    (functor s).map f = 0 ↔ ∀ g : Y ⟶ X, TiltingCat.qTrace X (f ≫ g) = 0 :=
  (tiltingNegligibleIdeal s).quotientFunctor_map_eq_zero_iff f

/-- The quotient functor identifies two morphisms of tilting modules exactly when their
difference is negligible. -/
theorem functor_map_eq_iff {X Y : TiltingCat (s ^ 2)} (f f' : X ⟶ Y) :
    (functor s).map f = (functor s).map f' ↔
      ∀ g : Y ⟶ X, TiltingCat.qTrace X ((f - f') ≫ g) = 0 :=
  (tiltingNegligibleIdeal s).quotientFunctor_map_eq_iff f f'

/-- The class of an endomorphism of a tilting module with quantum trace different from zero is
not zero. -/
theorem functor_map_ne_zero_of_qTrace_ne_zero {X : TiltingCat (s ^ 2)} (f : X ⟶ X)
    (h : TiltingCat.qTrace X f ≠ 0) : (functor s).map f ≠ 0 := fun h0 =>
  h (by simpa using (functor_map_eq_zero_iff f).1 h0 (𝟙 X))

/-- The class of a tilting module is a zero object of the quotient exactly when its identity is
negligible: the quantum trace of every endomorphism of the module vanishes. -/
theorem isZero_functor_obj_iff (X : TiltingCat (s ^ 2)) :
    Limits.IsZero ((functor s).obj X) ↔ ∀ g : X ⟶ X, TiltingCat.qTrace X g = 0 := by
  rw [Limits.IsZero.iff_id_eq_zero, ← (functor s).map_id, functor_map_eq_zero_iff]
  exact forall_congr' fun g => by rw [Category.id_comp]

end VerlindeCat

end QuantumSl2
