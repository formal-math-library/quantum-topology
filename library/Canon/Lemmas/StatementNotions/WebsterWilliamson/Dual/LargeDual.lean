import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.DualHomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LatticeStalks

/-!
# The stalks of the dual complex, with coefficients in the algebraic closure

The stalks of the cohomology sheaves of the dual of a complex extend to the complexes of Weil
sheaves with coefficients in the algebraic closure of the `ℓ`-adic numbers.

## Main definitions

* `WebsterWilliamson.largeDual E f j`: the stalks in degree `j`.
* `WebsterWilliamson.HasDualBounds P a v X`: the degrees and weights of the stalks at a point.

## Main results

* `WebsterWilliamson.nonempty_shift_largeDual_iso`: the dual of a shift.
-/

open CategoryTheory Limits DerivedCategory Idempotents Opposite

noncomputable section

namespace WebsterWilliamson

/-- The opposite of a linear category is linear. -/
abbrev linearOpposite {R C : Type*} [Semiring R] [Category* C] [Preadditive C] [Linear R C] :
    Linear R Cᵒᵖ where
  homModule X Y := Equiv.module R (opEquiv X Y)
  smul_comp _ _ _ r f g := Quiver.Hom.unop_inj (Linear.comp_smul _ _ _ g.unop r f.unop)
  comp_smul _ _ _ f r g := Quiver.Hom.unop_inj (Linear.smul_comp _ _ _ r g.unop f.unop)

attribute [local instance] linearOpposite

open QuotientStack Weil

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E]
  {P : (lisseEtaleTopology S F).Point} {n : ℕ} (f : frobeniusPoint^[n] P ≅ P)

variable {E} in
/-- The stalks of the cohomology sheaf in degree `j` of the dual of a complex of Weil sheaves, with
coefficients in the algebraic closure. -/
abbrev dualStalk (j : ℤ) : (Plus (WeilSystem S F (IntegerRing E)))ᵒᵖ ⥤
    Rep.{1} (AlgebraicClosure ℚ_[ℓ]) (Multiplicative ℕ × Multiplicative ℕ) :=
  dualHomology S F (IntegerRing E) ℓ j ⋙ (systemStalk f ⋙ productRep _) ⋙ extendRep _ _ _

/-- The stalks of the cohomology sheaf in degree `j` of the dual of a complex. -/
def largeDual (j : ℤ) : LargeComplex S F E ⥤
    (Rep.{1} (AlgebraicClosure ℚ_[ℓ]) (Multiplicative ℕ × Multiplicative ℕ))ᵒᵖ :=
  (functorExtension _ _).obj <| ScalarExtension.lift (dualStalk f j).rightOp fun _ _ r g ↦
    congrArg Quiver.Hom.op ((congrArg ((systemStalk f ⋙ productRep _) ⋙ extendRep _ _ _).map
      (dualHomology_map_smul r g)).trans (extendRep_map_smul (systemStalk f ⋙ productRep _) r _))

instance (j : ℤ) : (largeDual E f j).Additive :=
  inferInstanceAs ((functorExtension _ _).obj _).Additive

instance (j : ℤ) : (largeDual E f j).Linear (AlgebraicClosure ℚ_[ℓ]) :=
  inferInstanceAs (((functorExtension _ _).obj _).Linear _)

/-- The stalks of the dual of a complex that has coefficients in a finite extension. -/
def largeDualIso (j : ℤ) : (ScalarExtension.of _ _ _ ⋙ toKaroubi _) ⋙ largeDual E f j ≅
    (dualStalk f j).rightOp :=
  ScalarExtension.extensionIso _ _

instance (j : ℤ) : (largeDual E f j).IsHomological := by
  have := flat_algebraicClosure (E := E)
  have : (dualStalk f j : (Plus (WeilSystem S F (IntegerRing E)))ᵒᵖ ⥤ _).rightOp.IsHomological :=
    isHomological_comp (dualHomology S F (IntegerRing E) ℓ j).rightOp
      ((systemStalk f ⋙ productRep _) ⋙ extendRep _ _ _).op fun X hX ↦
        (exact_map_extendRep _ (exact_map_productRep f X.unop hX.unop)).op
  have := Functor.IsHomological.of_iso (largeDualIso E f j).symm
  exact ScalarExtension.isHomological_of_comp _

omit [FiniteDimensional ℚ_[ℓ] E] in
/-- The stalks of the dual of a shift. -/
theorem nonempty_shift_largeDual_iso {a b j : ℤ} (h : b + a = j) :
    Nonempty (shiftFunctor _ a ⋙ largeDual E f j ≅ largeDual E f b) := by
  obtain ⟨i⟩ := nonempty_shift_dualHomology_iso (S := S) (F := F) (R := IntegerRing E) (ℓ := ℓ) h
  let i' := Functor.isoWhiskerRight i ((systemStalk f ⋙ productRep _) ⋙
    extendRep _ (AlgebraicClosure ℚ_[ℓ]) _)
  exact ⟨ScalarExtension.karoubiShiftIso (largeDualIso E f j) (largeDualIso E f b)
    (NatIso.ofComponents (fun X ↦ (i'.app (op X)).op.symm) fun g ↦
      congrArg Quiver.Hom.op (i'.inv.naturality g.op).symm)⟩

end

instance {C : Type*} [Category* C] (A : ObjectProperty C) [A.IsStableUnderRetracts] :
    A.op.IsStableUnderRetracts where
  of_retract r h := A.prop_of_retract
    { i := r.r.unop, r := r.i.unop, retract := congrArg Quiver.Hom.unop r.retract } h

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The stalks of the dual of a direct summand of a lattice. -/
theorem prop_largeDual {A : ObjectProperty
      (Rep.{1} (AlgebraicClosure ℚ_[ℓ]) (Multiplicative ℕ × Multiplicative ℕ))}
    [A.IsStableUnderRetracts] {X : RationalComplex S F E}
    {L : (latticeComplex S F E).FullSubcategory} (s : Retract X ((ofLattice S F E).obj L))
    {P : (lisseEtaleTopology S F).Point} {r : ℕ} (f : frobeniusPoint^[r] P ≅ P) {j : ℤ}
    (h : A ((dualStalk f j).obj (op L.obj))) :
    A ((largeDual E f j).obj ((toLarge S F E).obj X)).unop :=
  prop_of_retract (P := A.op) (toLargeIso S F E) (largeDualIso E f j) s h

/-- The stalks of the dual of the complex `X` at the point `P` vanish in degrees larger than `a`,
and in degree `j` they have weights at most `-v + j`. -/
structure HasDualBounds (P : GeometricPoint S F) (a v : ℤ) (X : RationalComplex S F E) : Prop where
  isZero {r : ℕ} (φ : frobeniusPoint^[r] P.toPoint ≅ P.toPoint) {j : ℤ} (hj : a < j) :
    IsZero ((largeDual E φ j).obj ((toLarge S F E).obj X)).unop
  isKilledBy {r : ℕ} (φ : frobeniusPoint^[r] P.toPoint ≅ P.toPoint) (hr : r ≠ 0) (j : ℤ) :
    IsKilledBy {α | ∃ u ≤ -v + j, IsWeilNumber (Nat.card k ^ r) u α}
      ((largeDual E φ j).obj ((toLarge S F E).obj X)).unop

end WebsterWilliamson
