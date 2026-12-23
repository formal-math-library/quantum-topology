import Canon.Other.Proofs.Category.Fusion.Braided
import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Other.Proofs.Category.Ribbon.Equivalence
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Modular categories, bundled

A modular category is a braided fusion category with a ribbon structure whose S-matrix is
invertible. The bundled notion serves to speak of the collection of all modular categories over a
field, up to equivalence.
-/

universe w v u

namespace Canon

open CategoryTheory

/-- A modular category over `k`, bundled with all of its structure.


-/
structure ModularCat (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] extends
    BraidedFusionCat.{w, v, u} k where
  /-- The ribbon structure. -/
  [ribbon : RibbonCategory toBraidedFusionCat.carrier]
  /-- The category is modular. -/
  [isModular : IsModularCategory k toBraidedFusionCat.carrier]

instance ModularCat.ribbonCategory (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (S : ModularCat.{w, v, u} k) :
    RibbonCategory S.carrier :=
  S.ribbon

instance (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (S : ModularCat.{w, v, u} k) : IsModularCategory k S.carrier :=
  S.isModular

/-- Two bundled modular categories are equivalent if they are ribbon tensor equivalent: some
linear monoidal functor that respects braidings and twists is an equivalence between them.

-/
def ModularCat.Equivalent {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    (S T : ModularCat.{w, v, u} k) : Prop :=
  RibbonTensorEquivalent k S.carrier T.carrier

end Canon
