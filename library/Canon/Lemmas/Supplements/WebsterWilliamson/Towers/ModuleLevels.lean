import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.TowerMembers
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.WeilModules
import Canon.StatementNotions.WebsterWilliamson.Adic.ConstructibleComplex.ModuleSystem

/-!
# The members of a system of modules

-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson.Adic

open Supplements FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

/-- The Weil sheaves of modules over `O / ℓ ^ m`, for the ring `O` of integers of `E`: the sheaves
of modules over `O` that `ℓ ^ m` kills. -/
def reducedSheaf (m : ℕ) : ObjectProperty (WeilModule S F (IntegerRing E)) := fun V ↦
  ℓ ^ m • 𝟙 V = 0

variable {S F E} in
theorem reducedSheaf_iff (m : ℕ) (V : WeilModule S F (IntegerRing E)) : reducedSheaf S F E m V ↔
    ((ℓ ^ m • 𝟙 (𝟭 (WeilModule S F (IntegerRing E))) : 𝟭 _ ⟶ 𝟭 _)).app V = 0 :=
  Iff.rfl

instance (m : ℕ) : (reducedSheaf S F E m).IsClosedUnderSubobjects :=
  isClosedUnderSubobjects_of_app (reducedSheaf_iff m)

instance (m : ℕ) : (reducedSheaf S F E m).IsClosedUnderQuotients :=
  isClosedUnderQuotients_of_app (reducedSheaf_iff m)

instance (m : ℕ) : (reducedSheaf S F E m).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape _ _ := isClosedUnderLimitsOfShape_of_app (reducedSheaf_iff m) _

instance (m : ℕ) : (reducedSheaf S F E m).ContainsZero where
  exists_zero := ⟨_, isZero_zero _, (isZero_zero _).eq_of_src _ _⟩

theorem monotone_reducedSheaf : Monotone (reducedSheaf S F E) :=
  monotone_nat_of_le_succ fun m V (hV : _ = 0) ↦ by
    change ℓ ^ (m + 1) • 𝟙 V = 0
    rw [pow_succ', mul_smul, hV, smul_zero]

/-- The systems of modules are the projective systems of such sheaves. -/
def moduleSystemEquivalence : ModuleSystem S F E ≌ Towers.System (reducedSheaf S F E) :=
  (WeilModule.systemEquivalence S F (IntegerRing E)).congrFullSubcategory (by
    ext V
    exact ⟨fun h m ↦ congr(($(h (op m))).hom.f), fun h m ↦ WeilModule.hom_ext (h m.unop)⟩)

instance : (moduleSystemEquivalence S F E).functor.Additive where

end WebsterWilliamson.Adic
