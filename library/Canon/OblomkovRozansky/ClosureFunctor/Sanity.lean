import Canon.Lemmas.FurtherTheory.OblomkovRozansky.ClosureBridge
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.CoordinateSupport
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.CrossingTwist
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.TwoStrandTwists
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.TwoStrandWeights
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.UnitParity
import Canon.Lemmas.OblomkovRozansky.ClosureCech
import Canon.Lemmas.OblomkovRozansky.ExteriorMoves
import Canon.Lemmas.OblomkovRozansky.HyperTensorIso
import Canon.Lemmas.OblomkovRozansky.KnorrerSwitch
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.CochainDescent
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.KnorrerEquivalence
import Canon.Lemmas.StatementNotions.OblomkovRozansky.Markov.KinkHomology
import Canon.Lemmas.StatementNotions.OblomkovRozansky.MatrixStabilisation
import Canon.Lemmas.StatementNotions.OblomkovRozansky.UnitClass
import Canon.OblomkovRozansky.ClosureFunctor
import Canon.OblomkovRozansky.ClosureInvariants.Sanity
import Canon.OblomkovRozansky.ClosureRestriction.Sanity
import Canon.OblomkovRozansky.FreeHilbertBundle.Sanity
import Canon.OblomkovRozansky.FreeHilbertCohomology.Sanity
import Canon.OblomkovRozansky.FreeHilbertComplex.Sanity
import Canon.OblomkovRozansky.SheafFunctor
import Mathlib.LinearAlgebra.Lagrange

/-!
# Tests of the closure functor

The functor is the Knörrer reduction, followed by the plain pullback along the closure map
`(X, Y, v) ↦ (X, 1, Y)`, for which the group is restricted from `B²` to the diagonal, and the
descent to the quotient by `B`.

Its value on `Φ(C̄)`, for a factorization `C̄` on the reduced space and the Knörrer functor `Φ`, is
the pullback `j_e^* C̄`, and every factorization is of this form up to isomorphism.

For `GL₁` the functor sends the unit of convolution to the structure sheaf of the stable triples,
which is not zero, and sends the character of a copy of `B` to the character `λ⁻¹`: the two agree
only after restriction to the stable triples, where the coordinate of the vector is invertible.

In every rank the complex of the unit has a class of the kind of the unit section of the structure
sheaf: an even cycle on which `B` acts trivially and `T_sc` through `λ` alone, no multiple of which
by a function not vanishing at a stable triple with `Y = 0` is a boundary.

In every rank the hypercohomology of the value is the Čech homology of the unreduced factorization
on the framed section `g₁ = g₂ = 1`, `Y₁ = Y₂` with `X` arbitrary, where there is neither twist nor
second `Y`: the twist, the forgotten `Y'` and upper triangular `X` make up that section.

The hypercohomology has both Markov moves: it does not depend on the order of the factors of a
convolution, and a crossing with a further strand shifts its degrees.

On two strands the value on the unit is the Koszul complex of the entry of `[X, Y]`, and the values
on the crossings are the Koszul complex of the difference of the eigenvalues of `X` and its product
with the determinant of `ℬ`.
-/

noncomputable section

open CategoryTheory MatrixFactorization
open FurtherTheory (minusDegree)
open LinearAlgebraicGroup (regularFunctions)

namespace OblomkovRozansky.ClosureFunctorSanity

open ClosureInvariantsSanity FreeTriple

/-- The complex of a factorization is its Knörrer reduction, pulled back along the closure map
`(X, Y, v) ↦ (X, 1, Y)` without any twist and descended to the quotient by `B`. -/
theorem closureComplex_iso_pullback {n : ℕ}
    (X : MixedFactorization (configurationSpace n 2) (potential n)) :
    Nonempty (closureComplex X ≅ (FurtherTheory.descent n).obj ((FurtherTheory.closurePullback
      fun p => neg_eq_zero.2 (FurtherTheory.reducedPotential_unitPoint p)).obj
        ((FurtherTheory.knorrerReduction n).obj X))) :=
  (FurtherTheory.nonempty_closure_iso X).map Iso.symm

/-- In the derived category the complex of a factorization is the pullback `j_e^*` of what the
inverse of the Knörrer functor makes of it, descended to the quotient by `B`. -/
theorem closureComplex_represents {n : ℕ}
    (X : MixedFactorization (configurationSpace n 2) (potential n)) :
    Nonempty ((stableQuasiIsos n).Q.obj (closureComplex X) ≅
      ((FurtherTheory.knorrerFunctor n).rightAdjoint ⋙
        EquivariantHomotopyCategory.restrictGroup (FurtherTheory.closingCopies 0) ⋙
          FurtherTheory.DiagonalMorphism.pullbackHomotopy (closureMorphism n)
            potential_closureMorphism ⋙ derivedDescent n).obj
              ((CategoryTheory.Quotient.functor _).obj X)) :=
  (closureFunctor_obj X).map Iso.symm

/-- The functor is the composite of the Knörrer reduction, the pullback along the closure map, in
one step with the restriction of the group to the diagonal, and the descent. -/
theorem closureFunctor_iso_sheafFunctor (n : ℕ) :
    Nonempty (closureFunctor n ≅ FurtherTheory.sheafFunctor n) := by
  obtain ⟨adj⟩ := FurtherTheory.nonempty_knorrerAdjunction n
  let φ : FurtherTheory.DiagonalMorphism (freeTripleSpace n) (FurtherTheory.reducedSpace n) :=
    { toFun := FurtherTheory.unitPoint
      hom := 1
      regular := fun _ => FurtherTheory.comp_unitPoint_mem
      regular_hom := fun a _ => Subalgebra.algebraMap_mem _ (a 1)
      map_smul := FurtherTheory.unitPoint_smul }
  have h := φ.restrictGroup_comp_pullback (F := fun z => -FurtherTheory.reducedPotential n z)
    (F' := fun _ => 0) (fun _ => rfl) potential_closureMorphism
  refine ⟨Functor.isoWhiskerRight
    ((Adjunction.ofIsLeftAdjoint (FurtherTheory.knorrerFunctor n)).rightAdjointUniq adj) _ ≪≫
      Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
        (Functor.isoWhiskerLeft _ (FurtherNotions.derivedDescentIso n)))) ≪≫
          eqToIso (CategoryTheory.Quotient.lift_unique' _ _ _ ?_)⟩
  exact congrArg (fun H => FurtherTheory.knorrerReduction n ⋙ H ⋙ FurtherTheory.descent n ⋙
    (stableQuasiIsos n).Q) h

/-- The value on `C = Φ(C̄)`, for any factorization `C̄` on the reduced
space, is the pullback `j_e^* C̄`, descended to the quotient by `B`; and every `C` is such a value of
the Knörrer functor `Φ`. -/
theorem closureFunctor_knorrerFunctor (n : ℕ) :
    Nonempty (FurtherTheory.knorrerFunctor n ⋙ closureFunctor n ≅
      EquivariantHomotopyCategory.restrictGroup (FurtherTheory.closingCopies 0) ⋙
        (closureMorphism n).pullbackHomotopy ⋙
          EquivariantHomotopyCategory.ofPotentialEq potential_closureMorphism ⋙
            derivedDescent n) ∧
      (FurtherTheory.knorrerFunctor n).EssSurj := by
  obtain ⟨e, he, -⟩ := FurtherNotions.OblomkovRozansky.exists_equivalence_knorrerFunctor n
  have : (FurtherTheory.knorrerFunctor n).IsEquivalence := he ▸ e.isEquivalence_functor
  let H := EquivariantHomotopyCategory.restrictGroup
      (F := fun z => -FurtherTheory.reducedPotential n z) (FurtherTheory.closingCopies 0) ⋙
    (closureMorphism n).pullbackHomotopy ⋙
      EquivariantHomotopyCategory.ofPotentialEq potential_closureMorphism ⋙ derivedDescent n
  exact ⟨⟨(Functor.associator _ _ H).symm ≪≫ Functor.isoWhiskerRight
    (asIso (Adjunction.ofIsLeftAdjoint (FurtherTheory.knorrerFunctor n)).unit).symm H ≪≫
      H.leftUnitor⟩, inferInstance⟩

theorem potential_one (z : (configurationSpace 1 2).Point) : potential 1 z = 0 := by
  have hY : ∀ k, z.Y k = 0 := fun k => by
    ext i j
    rw [Subsingleton.elim i j]
    exact z.Y_strict k j j le_rfl
  simp [potential, hY]

/-- The factorization for `GL₁` given by a character. -/
def rankOneObj (χ : EquivGroup (GL (Fin 1) ℂ) 1 2 →* ℂˣ)
    (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing (regularFunctions (Fin 1) ℂ) 1 2) :
    MixedFactorization (configurationSpace 1 2) (potential 1) :=
  EquivariantFactorization.ofStrict (configurationSpace 1 2) _
    (W := ℂ) { toFun := fun h => (χ h : ℂ) • LinearMap.id
               map_one' := by simp [Module.End.one_eq_id]
               map_mul' := fun g h => LinearMap.ext fun v => by simp; ring }
    (fun v => smul_vec_mem_regularMaps hχ v) LinearMap.id (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => 0) (fun _ => Submodule.zero_mem _) (fun _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ _ => by simp) (fun z w => by simp [potential_one z])

/-- The trivial character. -/
abbrev unitObj : MixedFactorization (configurationSpace 1 2) (potential 1) :=
  rankOneObj 1 (Subalgebra.one_mem _)

theorem isEmpty_root (ℓ : ℕ) : IsEmpty (Root 1 ℓ) :=
  ⟨fun a => absurd a.row_lt_col (by simp [Subsingleton.elim a.row a.col])⟩

/-- It is the unit of convolution. -/
theorem isUnit_unitObj : IsUnitFactorization unitObj := by
  have := isEmpty_root 2
  have := isEmpty_root 1
  let e : Module.Basis (Finset (Root 1 2)) ℂ unitObj.carrier :=
    (Module.Basis.singleton (Finset (Root 1 2)) ℂ)
  refine ⟨e, fun s A => ?_, fun A => ?_, fun z A A' h => ?_, fun T hT => ?_⟩
  · obtain rfl := Finset.eq_empty_of_isEmpty A
    show ((1 : ℂˣ) : ℂ) • e ∅ = _
    simp [unitBottom, lowerCount]
  · obtain rfl := Finset.eq_empty_of_isEmpty A
    show e ∅ = _
    simp [lowerCount]
  · obtain rfl := Finset.eq_empty_of_isEmpty A
    exact absurd h (Nat.not_lt_zero _)
  · exact absurd (Finset.eq_empty_of_isEmpty T) hT

/-- The character seen on the diagonal. -/
abbrev diagonalCharacter (χ : EquivGroup (GL (Fin 1) ℂ) 1 2 →* ℂˣ) : EquivGroup Unit 1 1 →* ℂˣ :=
  χ.comp (closureHom 1)

theorem diagonalCharacter_mem {χ : EquivGroup (GL (Fin 1) ℂ) 1 2 →* ℂˣ}
    (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing (regularFunctions (Fin 1) ℂ) 1 2) :
    (fun h => (diagonalCharacter χ h : ℂ)) ∈ equivGroupRing unitFunctions 1 1 :=
  comp_closureHom_mem hχ

theorem restrict_rankOne (χ : EquivGroup (GL (Fin 1) ℂ) 1 2 →* ℂˣ) (hχ) :
    restrictToClosureObj (rankOneObj χ hχ) = characterObj (diagonalCharacter χ)
      (diagonalCharacter_mem hχ) (fun a _ => (isEmpty_root 1).elim a) := by
  have := isEmpty_root 1
  have hr : closureRep (rankOneObj χ hχ) = characterRep (diagonalCharacter χ) := by
    refine MonoidHom.ext fun h => ?_
    show (closureCharacter 1 h : ℂ) • ((χ (closureHom 1 h) : ℂ) • LinearMap.id) =
      (χ (closureHom 1 h) : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
    simp [closureCharacter, lowerCount]
  have hs : closureSign (rankOneObj χ hχ) = (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
    show (-1 : ℂ) ^ lowerCount 1 • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) = _
    simp [lowerCount]
  have hd : restrictField (rankOneObj χ hχ).diff =
      (Forms.single ∅ (fun _ => 0) : (restrictedSpace 1).Field ℂ ℂ) := by
    funext T z
    obtain rfl := Finset.eq_empty_of_isEmpty T
    show ∑ A ∈ (∅ : Finset (Root 1 1)).powerset, Forms.shuffle A (∅ \ A) •
      Forms.single ∅ (fun _ => (0 : ℂ →ₗ[ℂ] ℂ)) (splitRoots A ∅) (closurePoint z) = _
    simp [Forms.single, splitRoots]
  rw [restrictToClosureObj_eq]
  unfold characterObj EquivariantFactorization.ofStrict
  congr 1

/-- The functor on a character. -/
theorem closureFunctor_rankOne (χ : EquivGroup (GL (Fin 1) ℂ) 1 2 →* ℂˣ) (hχ) :
    Nonempty ((closureFunctor 1).obj ((CategoryTheory.Quotient.functor _).obj (rankOneObj χ hχ)) ≅
      (stableQuasiIsos 1).Q.obj
        (twistedSheaf (diagonalCharacter χ) (diagonalCharacter_mem hχ))) := by
  have e : closureComplex (rankOneObj χ hχ) = _ := congrArg invariantComplex (restrict_rankOne χ hχ)
  obtain ⟨i⟩ := closureFunctor_obj (rankOneObj χ hχ)
  exact ⟨i ≪≫ (stableQuasiIsos 1).Q.mapIso (eqToIso e ≪≫ characterIso _ _ _)⟩

theorem unit_to_structureSheaf :
    Nonempty ((closureFunctor 1).obj ((CategoryTheory.Quotient.functor _).obj unitObj) ≅
      (stableQuasiIsos 1).Q.obj (FreeHilbertComplexSanity.structureSheaf 1)) := by
  obtain ⟨e⟩ := closureFunctor_rankOne 1 (Subalgebra.one_mem _)
  refine ⟨e ≪≫ (stableQuasiIsos 1).Q.mapIso
    { hom := { linear := LinearMap.id
               map_rep := fun h f => one_smul ℂ (functionRep 1 h f)
               map_sign := fun _ => rfl
               map_differential := fun _ => rfl }
      inv := { linear := LinearMap.id
               map_rep := fun h f => (one_smul ℂ (functionRep 1 h f)).symm
               map_sign := fun _ => rfl
               map_differential := fun _ => rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }⟩

/-- The value on the unit is not zero. -/
theorem unit_not_zero :
    ¬Nonempty ((closureFunctor 1).obj ((CategoryTheory.Quotient.functor _).obj unitObj) ≅
      (stableQuasiIsos 1).Q.obj (FreeHilbertComplexSanity.zero 1)) := fun ⟨e⟩ =>
  FreeHilbertComplexSanity.structureSheaf_not_iso_zero
    ⟨(unit_to_structureSheaf).some.symm ≪≫ e⟩

/-- The value on the unit is no complex with zero module. -/
theorem unit_not_vanishing :
    ∀ Z : PeriodicComplex 1, Subsingleton Z.carrier →
      ¬Nonempty ((closureFunctor 1).obj ((CategoryTheory.Quotient.functor _).obj unitObj) ≅
        (stableQuasiIsos 1).Q.obj Z) := fun Z _ ⟨e⟩ =>
  unit_not_zero ⟨e ≪≫ (stableQuasiIsos 1).Q.mapIso
    { hom := FreeHilbertComplexSanity.toZero Z
      inv :=
        { linear := 0
          map_rep := fun _ _ => Subsingleton.elim _ _
          map_sign := fun _ => Subsingleton.elim _ _
          map_differential := fun _ => Subsingleton.elim _ _ }
      hom_inv_id := PeriodicComplex.Hom.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)
      inv_hom_id := PeriodicComplex.Hom.ext (LinearMap.ext fun _ => rfl) }⟩

/-- The complex of the unit is not zero. -/
theorem closureComplex_nontrivial : Nontrivial (closureComplex unitObj).carrier :=
  not_subsingleton_iff_nontrivial.1 fun h =>
    unit_not_vanishing _ h (closureFunctor_obj unitObj)

/-- A factorization with zero module goes to zero, so the functor is not constant. -/
theorem zero_to_zero : ∀ (n : ℕ)
    (X : MixedFactorization (configurationSpace n 2) (potential n)), Subsingleton X.carrier →
      ∃ Z : PeriodicComplex n, Subsingleton Z.carrier ∧
        Nonempty ((closureFunctor n).obj ((CategoryTheory.Quotient.functor _).obj X) ≅
          (stableQuasiIsos n).Q.obj Z) := fun n X hX =>
  ⟨closureComplex X,
    ⟨fun _ _ => Subtype.ext (funext fun _ => funext fun _ => hX.elim _ _)⟩,
    closureFunctor_obj X⟩

/-- The character `λ⁻¹`. -/
def scalingCharacter : EquivGroup (GL (Fin 1) ℂ) 1 2 →* ℂˣ where
  toFun h := h.2.2.1⁻¹
  map_one' := inv_one
  map_mul' _ _ := by simp [mul_comm]

theorem scalingCharacter_mem : (fun h => (scalingCharacter h : ℂ)) ∈
    equivGroupRing (regularFunctions (Fin 1) ℂ) 1 2 := by
  have e : (fun h => (scalingCharacter h : ℂ)) = fun h => (h.2.2.1 : ℂ)⁻¹ :=
    funext fun h => Units.val_inv_eq_inv_val _
  rw [e]
  exact Algebra.subset_adjoin (Or.inr (by simp))

/-- The character of the first copy of `B`. -/
def copyCharacter : EquivGroup (GL (Fin 1) ℂ) 1 2 →* ℂˣ where
  toFun h := borelEntry 0 (h.2.1 0)
  map_one' := map_one _
  map_mul' _ _ := map_mul (borelEntry 0) _ _

/-- The factorization of the character `λ⁻¹`. -/
def scalingObj : MixedFactorization (configurationSpace 1 2) (potential 1) :=
  rankOneObj scalingCharacter scalingCharacter_mem

/-- The factorization of the character of the first copy of `B`. -/
def copyObj : MixedFactorization (configurationSpace 1 2) (potential 1) :=
  rankOneObj copyCharacter
    (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, 0, 0), rfl⟩))))

theorem bijective_map_smul {A : Type} [CommRing A] {M : Type} [AddCommGroup M] [Module A M]
    (S : Submonoid A) {c : A} (hc : c ∈ S) (g : M →ₗ[A] M) (hg : ∀ a, g a = c • a) :
    Function.Bijective (LocalizedModule.map S g) := by
  have key : ∀ z, LocalizedModule.map S g z = c • z := fun z => by
    induction z using LocalizedModule.induction_on with
    | h a s => rw [LocalizedModule.map_mk, hg, LocalizedModule.smul'_mk]
  rw [show ⇑(LocalizedModule.map S g) = fun z => c • z from funext key]
  exact (Module.End.isUnit_iff _).1
    (IsLocalizedModule.map_units (LocalizedModule.mkLinearMap S M) ⟨c, hc⟩)

theorem functionRep_vecEntry (h : EquivGroup Unit 1 1) :
    functionRep 1 h (vecEntry 0) =
      ((h.2.2.1 : ℂ)⁻¹ * ((borelEntry 0 (h.2.1 0) : ℂˣ) : ℂ)⁻¹) • vecEntry 0 := by
  refine Subtype.ext (funext fun p => ?_)
  show (h⁻¹ • p).v 0 = _ * p.v 0
  rw [v_smul]
  show ((h.2.2.1⁻¹ : ℂˣ) : ℂ) *
    (((h.2.1 0)⁻¹ : borelSubgroup 1) : GL (Fin 1) ℂ).val.mulVec p.v 0 = _
  have hb : (((h.2.1 0)⁻¹ : borelSubgroup 1) : GL (Fin 1) ℂ).val 0 0 =
      ((borelEntry 0 (h.2.1 0) : ℂˣ) : ℂ)⁻¹ :=
    (inv_eq_of_mul_eq_one_right (borel_diag_mul_inv (h.2.1 0) 0)).symm
  simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, hb, Units.val_inv_eq_inv_val]
  ring

/-- Characters that differ by the weight of the vector have the same image. -/
theorem copy_iso_scaling :
    Nonempty ((closureFunctor 1).obj ((CategoryTheory.Quotient.functor _).obj scalingObj) ≅
      (closureFunctor 1).obj ((CategoryTheory.Quotient.functor _).obj copyObj)) := by
  obtain ⟨e₁⟩ := closureFunctor_rankOne scalingCharacter scalingCharacter_mem
  obtain ⟨e₂⟩ := closureFunctor_rankOne copyCharacter
    (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, 0, 0), rfl⟩))))
  refine ⟨e₁ ≪≫ ?_ ≪≫ e₂.symm⟩
  let f : twistedSheaf (diagonalCharacter scalingCharacter)
      (diagonalCharacter_mem scalingCharacter_mem) ⟶ twistedSheaf (diagonalCharacter copyCharacter)
      (diagonalCharacter_mem (χ := copyCharacter)
        (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, 0, 0), rfl⟩))))) :=
    { linear := (vecEntry (0 : Fin 1)) • (LinearMap.id : functions 1 →ₗ[functions 1] functions 1)
      map_rep := fun h (F : functions 1) => ?_
      map_sign := fun _ => rfl
      map_differential := fun _ => smul_zero (vecEntry (0 : Fin 1)) }
  · have hq : stableQuasiIsos 1 f := fun p hp => by
      have hv : vecEntry (0 : Fin 1) ∈ nonvanishing p := by
        show IsUnit (p.v 0)
        refine isUnit_iff_ne_zero.2 fun h0 => ?_
        obtain ⟨g, -, hg⟩ := (mem_stableLocus_iff_adjoin p).1 hp ![1]
        have : p.v = 0 := funext fun i => by rw [Subsingleton.elim i 0]; exact h0
        simpa [this] using congrFun hg 0
      refine bijective_map_smul (nonvanishing p) hv _ fun a => ?_
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      rfl
    have := Localization.inverts (stableQuasiIsos 1).Q (stableQuasiIsos 1) f hq
    exact asIso ((stableQuasiIsos 1).Q.map f)
  show (vecEntry 0 : functions 1) *
      ((diagonalCharacter scalingCharacter h : ℂ) • functionRep 1 h (F : functions 1)) =
    (diagonalCharacter copyCharacter h : ℂ) •
      functionRep 1 h ((vecEntry 0 : functions 1) * (F : functions 1))
  rw [functionRep_mul, functionRep_vecEntry, mul_smul_comm, smul_mul_assoc, smul_smul]
  congr 1
  show ((h.2.2.1⁻¹ : ℂˣ) : ℂ) =
    ((borelEntry 0 (h.2.1 0) : ℂˣ) : ℂ) * ((h.2.2.1 : ℂ)⁻¹ * _)
  rw [Units.val_inv_eq_inv_val, mul_left_comm, mul_inv_cancel₀ (Units.ne_zero _), mul_one]

/-- The hypercohomology of the value on the unit, with the coefficients of the zeroth power, is that
of the structure sheaf. -/
theorem unit_hypercohomology (q t : ℤ) (ε : ZMod 2) :
    Nonempty (((closureComplex unitObj).tensorExteriorDual 0).Hypercohomology
        q t ε ≃ₗ[ℂ] (FreeHilbertCohomologySanity.structureSheaf 1).Hypercohomology q t ε) := by
  obtain ⟨d⟩ := unit_to_structureSheaf
  obtain ⟨c⟩ := closureFunctor_obj unitObj
  obtain ⟨e₁⟩ := nonempty_hypercohomology_of_iso (c.symm ≪≫ d) 0 q t ε
  obtain ⟨i⟩ := FreeHilbertBundleSanity.tensor_zero_iso (FreeHilbertComplexSanity.structureSheaf 1)
  let e₂ : ((FreeHilbertComplexSanity.structureSheaf 1).tensorExteriorDual 0).Hypercohomology q t ε
      ≃ₗ[ℂ] (FreeHilbertComplexSanity.structureSheaf 1).Hypercohomology q t ε :=
    LinearEquiv.ofLinearMap (PeriodicComplex.hypercohomologyMap i.hom q t ε)
      (PeriodicComplex.hypercohomologyMap i.inv q t ε)
      (by rw [← PeriodicComplex.hypercohomologyMap_comp, i.inv_hom_id,
        PeriodicComplex.hypercohomologyMap_id])
      (by rw [← PeriodicComplex.hypercohomologyMap_comp, i.hom_inv_id,
        PeriodicComplex.hypercohomologyMap_id])
  exact ⟨e₁.trans e₂⟩

/-- The hypercohomology of the closure, with coefficients in an exterior power of the dual
tautological bundle, is computed by the untwisted pullback of the factorization to the framed
section `g₁ = g₂ = 1`, `Y₁ = Y₂`, on which `X` is any matrix. -/
theorem closure_on_diagonal_section {n : ℕ}
    (X : MixedFactorization (configurationSpace n 2) (potential n)) (k : ℕ) (q t : ℤ)
    (ε : ZMod 2) :
    Nonempty (((closureComplex X).tensorExteriorDual k).Hypercohomology q t ε ≃ₗ[ℂ]
      ((gaugeObj (exteriorTwist k X) isNarrowClosed_univ isWideClosed_empty).cechModule
        (diagonalCover n)).Homology Finset.univ (cochainDegree n 1 q t ε)) := by
  obtain ⟨e₁⟩ := nonempty_hypercohomology_tensorExteriorDual_equiv
    (P := restrictToClosureObj X) (q := q) (t := t) (ε := ε) k
  obtain ⟨e₂⟩ := nonempty_exteriorDual_twist X k (cochainDegree n 1 q t ε)
  obtain ⟨e₃⟩ := nonempty_closureSwitch (exteriorTwist k X) (frameCover 1) q t ε
  exact ⟨(e₁.trans e₂).trans e₃⟩

/-- The closure is a trace: the hypercohomology of the closure of a convolution does not depend on
the order of the two factors. -/
theorem closure_convolution_comm {n : ℕ}
    (X Y : MixedFactorization (configurationSpace n 2) (potential n)) (k : ℕ) (q t : ℤ)
    (ε : ZMod 2) :
    Nonempty
      (((closureComplex (convolutionObj X Y)).tensorExteriorDual k).Hypercohomology q t ε ≃ₗ[ℂ]
        ((closureComplex (convolutionObj Y X)).tensorExteriorDual k).Hypercohomology q t ε) :=
  nonempty_closureHomology_convolution_comm X Y k q t ε

/-- **The second Markov move.** After the word of a braid on `m + 1` strands, one of the two
crossings with a further strand keeps the hypercohomology of the closure, and the other moves it to
the next exterior power. -/
theorem closure_markov (m : ℕ) : ∃ s : Bool, ∀ w : List (Fin m × Bool),
    let C : PeriodicComplex (m + 1) := closureComplex (braidFactorization (n := m + 1)
      (unitMatrixFactorization (m + 1)) positiveCrossingFactorization
      negativeCrossingFactorization w)
    let C' : Bool → PeriodicComplex (m + 2) := fun b => closureComplex (braidFactorization
      (n := m + 2) (unitMatrixFactorization (m + 2)) positiveCrossingFactorization
      negativeCrossingFactorization (w.map (fun a => (a.1.castSucc, a.2)) ++ [(Fin.last m, b)]))
    ∀ (q t : ℤ) (ε : ZMod 2),
      (∀ k, Nonempty (((C' s).tensorExteriorDual k).Hypercohomology (q + (2 * m + 3)) (t + 1) ε
        ≃ₗ[ℂ] (C.tensorExteriorDual k).Hypercohomology q t ε)) ∧
      (∀ k, Nonempty (((C' !s).tensorExteriorDual (k + 1)).Hypercohomology (q + (2 * m + 3)) t
        (ε + 1) ≃ₗ[ℂ] (C.tensorExteriorDual k).Hypercohomology q t ε)) ∧
      Subsingleton (((C' !s).tensorExteriorDual 0).Hypercohomology q t ε) := by
  have hU := isUnitFactorization_unitMatrixFactorization
  have hP := fun n => isPositiveCrossing_positiveCrossingFactorization (n := n)
  have hN := fun n => isNegativeCrossing_negativeCrossingFactorization (n := n)
  refine ⟨true, fun w => ?_⟩
  intro C C' q t ε
  have hneg := Markov.homology_negativeKink (hU (m + 1)) (hP (m + 1)) (hN (m + 1)) (hU (m + 2))
    (hP (m + 2)) (hN (m + 2)) w
  refine ⟨fun k => ?_, fun k => ?_, hneg.2 0 one_pos q t ε⟩
  · have h := Markov.homology_positiveKink (hU (m + 1)) (hP (m + 1)) (hN (m + 1)) (hU (m + 2))
      (hP (m + 2)) (hN (m + 2)) w k q t ε
    rw [add_zero k, add_zero ε] at h
    exact h
  · have h := hneg.1 k q t ε
    rw [add_zero t] at h
    exact h

/-- **The two crossings of two strands.** The characters that turn the negative crossing into the
positive one change the complex of the closure by the line bundle `Λ²ℬ`. -/
theorem closure_crossing_twist
    (X : MixedFactorization (configurationSpace 2 2) (potential 2)) :
    Nonempty ((stableQuasiIsos 2).Q.obj
        ((closureComplex (X.twist (positiveCharacter (n := 2) 0))).tensorExteriorDual 2) ≅
      (closureFunctor 2).obj ((CategoryTheory.Quotient.functor _).obj X)) :=
  (closureFunctor_obj X).elim fun i =>
    (FurtherTheory.CrossingTwist.nonempty_closureComplex_twist X).map (· ≪≫ i.symm)

/-- In every rank some stable triple has `Y = 0`. -/
theorem exists_stable_Y_eq_zero (n : ℕ) : ∃ p ∈ stableLocus n, p.Y = 0 := by
  classical
  let d : Fin n → ℂ := fun i => ((i : ℕ) : ℂ)
  refine ⟨⟨Matrix.diagonal d, 0, 1, Matrix.blockTriangular_diagonal d, fun _ _ _ => rfl⟩, ?_, rfl⟩
  rw [mem_stableLocus_iff_adjoin]
  intro w
  let P : Polynomial ℂ := Lagrange.interpolate Finset.univ d w
  refine ⟨Polynomial.aeval (Matrix.diagonal d) P,
    Algebra.adjoin_mono (by simp) (Polynomial.aeval_mem_adjoin_singleton ℂ _), ?_⟩
  have hP : Polynomial.aeval (Matrix.diagonal d) P =
      Matrix.diagonal fun i => P.eval (d i) := by
    show Polynomial.aeval (Matrix.diagonalAlgHom ℂ d) P = _
    rw [Polynomial.aeval_algHom_apply]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    simp
  funext i
  rw [hP, Matrix.mulVec_diagonal]
  have hd : Set.InjOn d (Finset.univ : Finset (Fin n)) := fun a _ b _ h =>
    Fin.ext (Nat.cast_injective h)
  show P.eval (d i) * 1 = w i
  rw [mul_one]
  exact Lagrange.eval_interpolate_at_node w hd (Finset.mem_univ i)

/-- The complex of the unit in every rank: a cycle that is even, is fixed by `B` and has the
scaling weight `λ^(-2L)`, `L = lowerCount n`, with no character of `B` and no power of `μ`, and is
not a boundary near some stable triple. -/
theorem unit_class {n : ℕ} {U : MixedFactorization (configurationSpace n 2) (potential n)}
    (hU : IsUnitFactorization U) :
    ∃ m : (closureComplex U).carrier,
      (closureComplex U).differential m = 0 ∧ (closureComplex U).sign m = m ∧
      (∀ h, (closureComplex U).rep h m =
        ((h.2.2.1⁻¹ ^ (2 * lowerCount n) : ℂˣ) : ℂ) • m) ∧
      ∃ p ∈ stableLocus n, ∀ (f : functions n) (m' : (closureComplex U).carrier),
        (f : FreeTriple n → ℂ) p ≠ 0 → (closureComplex U).differential m' ≠ f • m := by
  obtain ⟨e, he, hs, hd, hT⟩ := hU
  have hS : IsSplitBasis unitRow unitRowWeight unitBottom (lowerCount n) (framedRoots n) e :=
    ⟨he, hs, hd, fun T hT' z A => hT T hT' z A ∅ (Or.inr rfl), unitRowWeight_scalingPair⟩
  have hG : ∀ g, U.rep (BorelSpace.groupIncl g) (e Finset.univ) = e Finset.univ := fun g => by
    rw [show BorelSpace.groupIncl g = strongIncl (GL (Fin n) ℂ) n 2 (g, 1, 1) from
      Prod.ext rfl (Prod.ext (funext fun _ => (map_one borelDiag).symm) rfl), he]
    simp [unitBottom, unitRowWeight]
  have hroot : ∀ a t, closureRep U (rootSubgroup a t) (e Finset.univ) = e Finset.univ :=
    fun a t => by
      rw [closureRep_rootSubgroup, closureHom_rootSubgroup, map_mul, map_mul,
        Module.End.mul_apply, Module.End.mul_apply, rep_rootSubgroup_top hS,
        rep_rootSubgroup_top hS, hG]
  have hstr : ∀ s : StrongGroup Unit n 1, closureRep U (strongIncl Unit n 1 s) (e Finset.univ) =
      ((s.2.2.1⁻¹ ^ (2 * lowerCount n) : ℂˣ) : ℂ) • e Finset.univ := fun s => by
    rw [closureRep_apply, closureHom_strongIncl, he, closureCharacter_strongIncl, smul_smul,
      ← Units.val_mul, ClosureRestrictionSanity.closureCharacter_unitBottom]
  have hsign : closureSign U (e Finset.univ) = e Finset.univ := by
    show (-1 : ℂ) ^ lowerCount n • U.sign (e Finset.univ) = _
    rw [hs, smul_smul, ← pow_add, ← add_assoc, ← two_mul, pow_add, Finset.card_univ,
      Fintype.card_congr (⟨fun a => (a.copy, a.moveTo 0), fun p => p.2.moveTo p.1,
        fun a => Root.moveTo_copy a,
        fun p => Prod.ext rfl (Root.ext' (Subsingleton.elim _ _) rfl rfl)⟩ :
          Root n 2 ≃ Fin 2 × Root n 1), Fintype.card_prod, Fintype.card_fin,
      GeneratorsSanity.card_root]
    simp [pow_mul]
  let ρ : Representation ℂ (EquivGroup Unit n 1) U.carrier :=
    (closureRep U).comp (restrictHom Unit n (forgetElement n).copies)
  let c : Finset (Root n 1) → (closureSpace n).Point → U.carrier :=
    Forms.single ∅ fun _ => e Finset.univ
  have hc0 : ∀ z, c ∅ z = e Finset.univ := fun z => congrFun (Forms.single_apply_self ∅ _) z
  have hc1 : ∀ T, T ≠ ∅ → ∀ z, c T z = 0 := fun T hT z =>
    congrFun (Forms.single_apply_ne hT _) z
  have hform : ∀ s, (closureSpace n).formRep ρ s c =
      ((s.2.2.1⁻¹ ^ (2 * lowerCount n) : ℂˣ) : ℂ) • c := fun s => by
    funext T z
    show (monomialWeight Unit T s : ℂ) • closureRep U (strongIncl Unit n 1 s)
      (c T ((strongIncl Unit n 1 s)⁻¹ • z)) =
      ((s.2.2.1⁻¹ ^ (2 * lowerCount n) : ℂˣ) : ℂ) • c T z
    by_cases hT : T = ∅
    · subst hT
      rw [hc0, hc0, monomialWeight_empty, hstr]
      simp
    · rw [hc1 T hT, hc1 T hT]
      simp
  have hc : (c : Finset (Root n 1) → (closureSpace n).Point →
      (elementPullback (restrictToClosureObj U)).carrier) ∈
        invariantSections (restrictToClosureObj U) := by
    refine ⟨BorelSpace.single_mem_cochains _ (const_mem_regularMaps _), fun t => ?_⟩
    refine (hform ((), t, 1)).trans ?_
    simp
  refine ⟨⟨c, hc⟩, Subtype.ext ?_, Subtype.ext ?_, fun h => Subtype.ext ?_, ?_⟩
  · show (closureSpace n).ce ρ c + (closureSpace n).act (closureSign U) (closureSign U)
      ((forgetElement n).comap (restrictField U.diff)) c = 0
    have h1 : (closureSpace n).ce ρ c = 0 := by
      refine (BorelSpace.ceOn_single_empty _).trans (Finset.sum_eq_zero fun a _ => ?_)
      have hl : (closureSpace n).lie ρ a (fun _ => e Finset.univ) = 0 :=
        (congrArg curveDeriv (funext fun t => funext fun z => hroot a t :
          (fun t => (closureSpace n).mapRep ρ (rootSubgroup a t) fun _ => e Finset.univ) =
            fun _ _ => e Finset.univ)).trans (curveDeriv_const _)
      rw [hl]
      funext T z
      simp [Forms.ext_apply, Forms.single]
    have h2 : (closureSpace n).act (closureSign U) (closureSign U)
        ((forgetElement n).comap (restrictField U.diff)) c = 0 := by
      funext T z
      refine (BorelSpace.act_single_const _ T z).trans ?_
      by_cases hT' : ∃ A : Finset (Root n 1), T = A.map (Root.mapCopy (forgetElement n).copies)
      · obtain ⟨A, rfl⟩ := hT'
        simp only [BorelSpace.Morphism.comap, Forms.comap_apply_map]
        show (∑ B ∈ A.powerset, Forms.shuffle B (A \ B) •
          U.diff (splitRoots B A) (closurePoint z.point)) (e Finset.univ) = 0
        rw [LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun B _ => ?_
        rw [LinearMap.smul_apply, diff_top_closurePoint hS hT, smul_zero]
      · push Not at hT'
        simp only [BorelSpace.Morphism.comap, Forms.comap_apply_of_forall_ne _ _ hT']
        rfl
    rw [h1, h2, add_zero]
  · funext T z
    show (-1 : ℂ) ^ T.card • closureSign U (c T z) = c T z
    by_cases hT' : T = ∅
    · subst hT'
      rw [show c ∅ z = e Finset.univ from hc0 z, hsign]
      simp
    · rw [show c T z = 0 from hc1 T hT' z]
      simp
  · refine (congrArg ((closureSpace n).formRep ρ (scalingStrong n h)) ?_).trans (hform _)
    funext T z
    by_cases hT' : T = ∅
    · subst hT'
      exact (hc0 ((h.2.1 0)⁻¹ * z.1, z.2)).trans (hc0 z).symm
    · exact (hc1 T hT' ((h.2.1 0)⁻¹ * z.1, z.2)).trans (hc1 T hT' z).symm
  · obtain ⟨p, hp, hpY⟩ := exists_stable_Y_eq_zero n
    refine ⟨p, hp, fun f m' hf h => hf ?_⟩
    let M : Finset (Root n 1) → (closureSpace n).Point → U.carrier := m'.1
    let z : (closureSpace n).Point := ClosureInvariantsSanity.unitPoint p
    have hval : ((closureSpace n).ce ρ M + (closureSpace n).act (closureSign U) (closureSign U)
        ((forgetElement n).comap (restrictField U.diff)) M) ∅ z =
        (f : FreeTriple n → ℂ) (moved z) • c ∅ z :=
      congrFun (congrFun (congrArg Subtype.val h) ∅) z
    have hce : (closureSpace n).ce ρ M ∅ z = 0 := by
      simp [BorelSpace.ce, BorelSpace.ceOn, BorelSpace.bracketForm, Forms.ext_apply,
        Finset.sum_apply]
    have hdiff : (forgetElement n).comap (restrictField U.diff) ∅ z =
        U.diff ∅ (closurePoint z.point) := by
      refine (congrFun (Forms.comap_apply_map (e := Root.mapCopy (forgetElement n).copies)
        (forgetElement n).toFun (restrictField U.diff) ∅) z).trans ?_
      show (∑ B ∈ (∅ : Finset (Root n 1)).powerset, Forms.shuffle B (∅ \ B) •
        U.diff (splitRoots B ∅) (closurePoint z.point)) = _
      simp [splitRoots]
    have hact : (closureSpace n).act (closureSign U) (closureSign U)
        ((forgetElement n).comap (restrictField U.diff)) M ∅ z =
          U.diff ∅ (closurePoint z.point) (M ∅ z) := by
      rw [← hdiff]
      simp [BorelSpace.act, Forms.mul]
    rw [Pi.add_apply, Pi.add_apply, hce, zero_add, hact, hc0,
      show moved z = p from one_smul _ p] at hval
    have h0 := coord_top_diff_eq_zero hS z.point hpY rfl (M ∅ z)
    rw [hval, map_smul] at h0
    simpa using h0

/-- The operator induced on homology by an operator that anticommutes with the differential. -/
def homologyOp {n : ℕ} (P : PeriodicComplex n) (σ : P.carrier →ₗ[functions n] P.carrier)
    (hσ : ∀ m, σ (P.differential m) = -P.differential (σ m)) :
    P.Homology →ₗ[functions n] P.Homology :=
  Submodule.mapQ _ _ (σ.restrict fun m hm => by
      rw [LinearMap.mem_ker] at hm ⊢
      rw [← neg_eq_zero, ← hσ, hm, map_zero])
    fun m ⟨x, hx⟩ => ⟨-σ x, by
      rw [map_neg, ← hσ, hx]
      rfl⟩

/-- An operator on every complex that anticommutes with the differential and commutes with every
map. -/
structure Operator (n : ℕ) where
  /-- The operator on a complex. -/
  op : ∀ P : PeriodicComplex n, P.carrier →ₗ[functions n] P.carrier
  anticomm : ∀ P m, op P (P.differential m) = -P.differential (op P m)
  natural : ∀ {P Q : PeriodicComplex n} (f : P ⟶ Q) m, f.linear (op P m) = op Q (f.linear m)

variable {n : ℕ} (σ : Operator n)

/-- The operator on homology. -/
abbrev Operator.onHomology (P : PeriodicComplex n) : P.Homology →ₗ[functions n] P.Homology :=
  homologyOp P (σ.op P) (σ.anticomm P)

/-- The operator on the homology at a triple. -/
abbrev Operator.onStalk (p : FreeTriple n) (P : PeriodicComplex n) :
    LocalizedModule (nonvanishing p) P.Homology →ₗ[Localization (nonvanishing p)]
      LocalizedModule (nonvanishing p) P.Homology :=
  LocalizedModule.map (nonvanishing p) (σ.onHomology P)

/-- The operator on the homology at a triple is natural. -/
def Operator.onStalkHomology (p : FreeTriple n) :
    FreeHilbertComplexSanity.stalkHomology p ⟶ FreeHilbertComplexSanity.stalkHomology p where
  app P := ↾(fun z => σ.onStalk p P z)
  naturality P Q f := by
    ext z
    have h : ∀ a, PeriodicComplex.homologyMap f (σ.onHomology P a) =
        σ.onHomology Q (PeriodicComplex.homologyMap f a) := fun a => by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      exact congrArg Submodule.Quotient.mk (Subtype.ext (σ.natural f m.1))
    exact (FreeHilbertComplexSanity.map_localised_comp _ _ _
      ((σ.onHomology Q).comp (PeriodicComplex.homologyMap f)) (fun _ => rfl) z).symm.trans
      (FreeHilbertComplexSanity.map_localised_comp _ _ _ _ (fun a => (h a).symm) z)

/-- An isomorphism in the derived category is, at a stable triple, a bijection of the homologies
that commutes with every operator. -/
theorem exists_stalk_equiv {P Z : PeriodicComplex n} (h : P.IsDerivedIso Z) {p : FreeTriple n}
    (hp : p ∈ stableLocus n) :
    ∃ e : LocalizedModule (nonvanishing p) P.Homology ≃ LocalizedModule (nonvanishing p) Z.Homology,
      ∀ (σ : Operator n) x, e (σ.onStalk p P x) = σ.onStalk p Z (e x) := by
  obtain ⟨i⟩ := h
  have hinv : (stableQuasiIsos n).IsInvertedBy (FreeHilbertComplexSanity.stalkHomology p) :=
    fun _ _ f hf => (isIso_iff_bijective _).2 (hf p hp)
  let F := CategoryTheory.Localization.lift _ hinv (stableQuasiIsos n).Q
  let c := CategoryTheory.Localization.fac _ hinv (stableQuasiIsos n).Q
  let e := (c.app P).symm ≪≫ F.mapIso i ≪≫ c.app Z
  refine ⟨e.toEquiv, fun σ x => ?_⟩
  let τ : F ⟶ F := CategoryTheory.Localization.liftNatTrans (stableQuasiIsos n).Q
    (stableQuasiIsos n) _ _ F F (σ.onStalkHomology p)
  have hτ : ∀ R, τ.app ((stableQuasiIsos n).Q.obj R) =
      c.hom.app R ≫ (σ.onStalkHomology p).app R ≫ c.inv.app R := fun R =>
    CategoryTheory.Localization.liftNatTrans_app _ _ _ _ _ _ _ R
  have h := c.inv.app P ≫= τ.naturality i.hom =≫ c.hom.app Z
  rw [hτ, hτ] at h
  have h' : (σ.onStalkHomology p).app P ≫ e.hom = e.hom ≫ (σ.onStalkHomology p).app Z := by
    simpa [e] using h.symm
  exact ConcreteCategory.congr_hom h' x

theorem boundary_of_localised_eq {A : Type} [CommRing A] (S : Submonoid A) {M : Type}
    [AddCommGroup M] [Module A M] (d : M →ₗ[A] M) (a : LinearMap.ker d)
    (h : LocalizedModule.mk (Submodule.Quotient.mk a : EndomorphismHomology d) (1 : S) = 0) :
    ∃ u ∈ S, ∃ x, d x = u • a.1 := by
  obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.1 (h.trans (LocalizedModule.zero_mk 1).symm)
  simp only [one_smul, smul_zero] at hu
  obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1
    (show (Submodule.Quotient.mk ((u : A) • a) : EndomorphismHomology d) = 0 from hu)
  exact ⟨u, u.2, x, hx⟩

/-- A cycle that is no boundary near a stable triple has a nonzero image in the homology of an
isomorphic complex, fixed by every operator that fixes the cycle. -/
theorem exists_class {P Z : PeriodicComplex n} (h : P.IsDerivedIso Z) {m : P.carrier}
    (hd : P.differential m = 0) {p : FreeTriple n} (hp : p ∈ stableLocus n)
    (hf : ∀ (f : functions n) (m' : P.carrier),
      (f : FreeTriple n → ℂ) p ≠ 0 → P.differential m' ≠ f • m) :
    ∃ y : LocalizedModule (nonvanishing p) Z.Homology, y ≠ 0 ∧
      ∀ σ : Operator n, σ.op P m = m → σ.onStalk p Z y = y := by
  obtain ⟨e, he⟩ := exists_stalk_equiv h hp
  let a : P.Homology := Submodule.Quotient.mk ⟨m, LinearMap.mem_ker.2 hd⟩
  let x : LocalizedModule (nonvanishing p) P.Homology := LocalizedModule.mk a 1
  let o : Operator n := ⟨fun _ => 0, fun _ _ => by simp, fun _ _ => map_zero _⟩
  have ho : ∀ (R : PeriodicComplex n) (z : LocalizedModule (nonvanishing p) R.Homology),
      o.onStalk p R z = 0 := fun R z => by
    induction z using LocalizedModule.induction_on with
    | h b s =>
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      exact (LocalizedModule.map_mk _ _ _ _).trans (LocalizedModule.zero_mk s)
  refine ⟨e x, fun h0 => ?_, fun σ hs => ?_⟩
  · have hx : x = 0 := e.injective (h0.trans ((congrArg e (ho P x)).symm.trans
      ((he o x).trans (ho Z _))).symm)
    obtain ⟨u, hu, x', hx'⟩ := boundary_of_localised_eq (nonvanishing p) P.differential
      ⟨m, LinearMap.mem_ker.2 hd⟩ hx
    exact hf u x' hu.ne_zero hx'
  · rw [← he]
    exact congrArg e ((LocalizedModule.map_mk _ _ _ _).trans
      (congrArg (fun b => LocalizedModule.mk b 1)
        (congrArg Submodule.Quotient.mk (Subtype.ext hs) : σ.onHomology P a = a)))

theorem eq_zero_of_eq_neg {A : Type} [CommRing A] [Algebra ℂ A] {S : Submonoid A} {M : Type}
    [AddCommGroup M] [Module A M] {w : LocalizedModule S M} (h : w = -w) : w = 0 := by
  have h2 : IsUnit (2 : A) := by
    rw [← map_ofNat (algebraMap ℂ A) 2]
    exact (isUnit_iff_ne_zero.2 (two_ne_zero (α := ℂ))).map _
  refine h2.smul_eq_zero.1 ?_
  rw [two_smul]
  nth_rw 1 [h]
  exact neg_add_cancel w

theorem onStalk_eq_neg {Z : PeriodicComplex n} (hZ : ∀ m, σ.op Z m = -m) {p : FreeTriple n}
    (y : LocalizedModule (nonvanishing p) Z.Homology) : σ.onStalk p Z y = -y := by
  induction y using LocalizedModule.induction_on with
  | h b s =>
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Operator.onStalk, LocalizedModule.map_mk, ← LocalizedModule.mk_neg,
      ← Submodule.Quotient.mk_neg]
    exact congrArg (fun b => LocalizedModule.mk b s)
      (congrArg Submodule.Quotient.mk (Subtype.ext (hZ m.1)))

/-- A complex with a fixed cycle that is no boundary near a stable triple is not isomorphic in the
derived category to one on which the operator is `-1`. -/
theorem not_derivedIso_of_eq_neg {P Z : PeriodicComplex n} (hZ : ∀ m, σ.op Z m = -m)
    {m : P.carrier} (hd : P.differential m = 0) (hs : σ.op P m = m) {p : FreeTriple n}
    (hp : p ∈ stableLocus n) (hf : ∀ (f : functions n) (m' : P.carrier),
      (f : FreeTriple n → ℂ) p ≠ 0 → P.differential m' ≠ f • m) :
    ¬P.IsDerivedIso Z := fun h => by
  obtain ⟨y, hy, hσ⟩ := exists_class h hd hp hf
  exact hy (eq_zero_of_eq_neg ((hσ σ hs).symm.trans (onStalk_eq_neg σ hZ y)))

/-- The sign of the parity. -/
def parityOperator : Operator n where
  op P := P.sign
  anticomm P := P.sign_differential
  natural f := f.map_sign

theorem minusDegree_smul (p : FreeTriple n) : (minusDegree n)⁻¹ • p = p :=
  congrArg Prod.fst (FurtherTheory.minusDegree_smul (p, ⟨0, fun _ _ _ => rfl⟩))

theorem functionRep_minusDegree (f : functions n) : functionRep n (minusDegree n) f = f :=
  Subtype.ext (funext fun p => congrArg (f : FreeTriple n → ℂ) (minusDegree_smul p))

/-- The action of `-1` in the degree `t`, linear over the functions as it fixes every triple. -/
def degreeOperator : Operator n where
  op P :=
    { toFun := P.rep (minusDegree n)
      map_add' := map_add _
      map_smul' := fun f m => by
        rw [P.rep_smul, functionRep_minusDegree, RingHom.id_apply] }
  anticomm P m := by
    show P.rep (minusDegree n) (P.differential m) = -P.differential (P.rep (minusDegree n) m)
    rw [P.differential_rep]
    simp [minusDegree]
  natural f := f.map_rep (minusDegree n)

/-- In every rank the value on the unit of convolution is not in odd parity: the class of the unit
section is even. -/
theorem unit_not_odd : ∀ {n : ℕ}
    {U : MixedFactorization (configurationSpace n 2) (potential n)},
    IsUnitFactorization U → ∀ Z : PeriodicComplex n, (∀ m, Z.sign m = -m) →
      ¬Nonempty ((closureFunctor n).obj ((CategoryTheory.Quotient.functor _).obj U) ≅
        (stableQuasiIsos n).Q.obj Z) := by
  rintro n U hU Z hZ ⟨i⟩
  obtain ⟨m, hd, hs, -, p, hp, hf⟩ := unit_class hU
  exact not_derivedIso_of_eq_neg parityOperator hZ hd hs hp hf
    ((closureFunctor_obj U).map (·.symm ≪≫ i))

/-- In every rank the value on the unit of convolution is not in odd degree `t`: the class of the
unit section has weight `λ^(-2L)` alone. -/
theorem unit_not_odd_degree : ∀ {n : ℕ}
    {U : MixedFactorization (configurationSpace n 2) (potential n)},
    IsUnitFactorization U → ∀ Z : PeriodicComplex n,
      (∀ m, Z.rep ((), fun _ => 1, 1, -1) m = -m) →
      ¬Nonempty ((closureFunctor n).obj ((CategoryTheory.Quotient.functor _).obj U) ≅
        (stableQuasiIsos n).Q.obj Z) := by
  rintro n U hU Z hZ ⟨i⟩
  obtain ⟨m, hd, -, hw, p, hp, hf⟩ := unit_class hU
  have hm : (degreeOperator.op (closureComplex U)) m = m := (hw (minusDegree n)).trans (by
    simp [minusDegree])
  exact not_derivedIso_of_eq_neg degreeOperator hZ hd hm hp hf
    ((closureFunctor_obj U).map (·.symm ≪≫ i))

/-- In every rank the parity of the value on the unit of convolution is that of the degree `t`, and
not the other one. -/
theorem unit_not_mixed : ∀ {n : ℕ}
    {U : MixedFactorization (configurationSpace n 2) (potential n)},
    IsUnitFactorization U → ∀ Z : PeriodicComplex n,
      (∀ m, Z.sign (Z.rep ((), fun _ => 1, 1, -1) m) = -m) →
      ¬Nonempty ((closureFunctor n).obj ((CategoryTheory.Quotient.functor _).obj U) ≅
        (stableQuasiIsos n).Q.obj Z) := by
  rintro n U hU Z hZ ⟨i⟩
  obtain ⟨m, hd, hs, hw, p, hp, hf⟩ := unit_class hU
  obtain ⟨y, hy, hσ⟩ := exists_class ((closureFunctor_obj U).map (·.symm ≪≫ i)) hd hp hf
  have h : parityOperator.onStalk p Z (degreeOperator.onStalk p Z y) = -y := by
    induction y using LocalizedModule.induction_on with
    | h b s =>
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      rw [Operator.onStalk, Operator.onStalk, LocalizedModule.map_mk, LocalizedModule.map_mk,
        ← LocalizedModule.mk_neg, ← Submodule.Quotient.mk_neg]
      exact congrArg (fun b => LocalizedModule.mk b s)
        (congrArg Submodule.Quotient.mk (Subtype.ext (hZ m.1)))
  rw [hσ degreeOperator ((hw (minusDegree n)).trans (by simp [minusDegree])),
    hσ parityOperator hs] at h
  exact hy (eq_zero_of_eq_neg h)

/-- The closure of the trivial braid on `n` strands has the class of the unit section. -/
theorem trivialBraid_class (n : ℕ) : ∃ m : (closureComplex (unitMatrixFactorization n)).carrier,
    (closureComplex (unitMatrixFactorization n)).differential m = 0 ∧
      (closureComplex (unitMatrixFactorization n)).sign m = m ∧
      (∀ h, (closureComplex (unitMatrixFactorization n)).rep h m =
        ((h.2.2.1⁻¹ ^ (2 * lowerCount n) : ℂˣ) : ℂ) • m) ∧
      ∃ p ∈ stableLocus n, ∀ (f : functions n) (m' : (closureComplex
        (unitMatrixFactorization n)).carrier), (f : FreeTriple n → ℂ) p ≠ 0 →
          (closureComplex (unitMatrixFactorization n)).differential m' ≠ f • m :=
  unit_class (isUnitFactorization_unitMatrixFactorization n)

/-- The value on the trivial braid is not in odd parity; in particular it is not zero. -/
theorem trivialBraid_not_odd (n : ℕ) (Z : PeriodicComplex n) (hZ : ∀ m, Z.sign m = -m) :
    ¬Nonempty ((closureFunctor n).obj
      ((CategoryTheory.Quotient.functor _).obj (unitMatrixFactorization n)) ≅
        (stableQuasiIsos n).Q.obj Z) :=
  unit_not_odd (isUnitFactorization_unitMatrixFactorization n) Z hZ

/-! ### One and two strands -/

/-- On one strand the value on the factorization given by the multiplication with the coordinate of
`X` has the triples with `X = 0` as support: the closure map keeps `X`. -/
theorem coordinate_support : ∀ Z : PeriodicComplex 1,
    Nonempty ((closureFunctor 1).obj
        ((CategoryTheory.Quotient.functor _).obj FurtherTheory.coordinateKoszul) ≅
      (stableQuasiIsos 1).Q.obj Z) → ∀ p ∈ stableLocus 1,
        (∀ x : LocalizedModule (nonvanishing p) Z.Homology, x = 0) ↔ p.X ≠ 0 := by
  rintro Z ⟨i⟩ p hp
  obtain ⟨e, -⟩ := exists_stalk_equiv
    ((closureFunctor_obj FurtherTheory.coordinateKoszul).map (·.symm ≪≫ i)) hp
  rw [← FurtherTheory.CoordinateSupport.stalk_eq_zero_iff p]
  refine ⟨fun h x => e.injective ((h _).trans (h _).symm), fun h x => ?_⟩
  exact e.symm.injective ((h _).trans (h _).symm)

/-- On two strands the value on the unit is the Koszul complex of the entry of the commutator of `X`
and `Y` above the diagonal. -/
theorem unit_two_strands : Nonempty ((closureFunctor 2).obj
    ((CategoryTheory.Quotient.functor _).obj (unitMatrixFactorization 2)) ≅
      (stableQuasiIsos 2).Q.obj FurtherTheory.TwoStrands.commutatorComplex) :=
  (closureFunctor_obj _).elim fun i => FurtherTheory.TwoStrands.nonempty_closure_unit.map (i ≪≫ ·)

/-- On two strands the value on the positive crossing is the Koszul complex of the difference of the
eigenvalues of `X`, and that on the negative crossing is its product with the determinant of the
dual `ℬ` of the tautological bundle. -/
theorem crossings_two_strands :
    Nonempty ((closureFunctor 2).obj
      ((CategoryTheory.Quotient.functor _).obj (positiveCrossingFactorization (n := 2) 0)) ≅
        (stableQuasiIsos 2).Q.obj (FurtherTheory.TwoStrands.eigenvalueComplex 0)) ∧
    Nonempty ((closureFunctor 2).obj
      ((CategoryTheory.Quotient.functor _).obj (negativeCrossingFactorization (n := 2) 0)) ≅
        (stableQuasiIsos 2).Q.obj
          ((FurtherTheory.TwoStrands.eigenvalueComplex 0).tensorExteriorDual 2)) :=
  ⟨FurtherTheory.TwoStrands.nonempty_closureFunctor_positiveCrossing,
    FurtherTheory.TwoStrands.nonempty_closureFunctor_negativeCrossing⟩

/-- These are the complexes of the three shortest braids on two strands. -/
theorem closureComplex_two_strands :
    (closureComplex (unitMatrixFactorization 2)).IsDerivedIso
        FurtherTheory.TwoStrands.commutatorComplex ∧
      (closureComplex (positiveCrossingFactorization (n := 2) 0)).IsDerivedIso
        (FurtherTheory.TwoStrands.eigenvalueComplex 0) ∧
      (closureComplex (negativeCrossingFactorization (n := 2) 0)).IsDerivedIso
        ((FurtherTheory.TwoStrands.eigenvalueComplex 0).tensorExteriorDual 2) :=
  ⟨(closureFunctor_obj _).elim fun i => unit_two_strands.map (i.symm ≪≫ ·),
    (closureFunctor_obj _).elim fun i => crossings_two_strands.1.map (i.symm ≪≫ ·),
    (closureFunctor_obj _).elim fun i => crossings_two_strands.2.map (i.symm ≪≫ ·)⟩

/-- The three values are different. -/
theorem values_ne :
    IsEmpty ((closureFunctor 2).obj
        ((CategoryTheory.Quotient.functor _).obj (positiveCrossingFactorization (n := 2) 0)) ≅
      (closureFunctor 2).obj
        ((CategoryTheory.Quotient.functor _).obj (negativeCrossingFactorization (n := 2) 0))) ∧
    IsEmpty ((closureFunctor 2).obj
        ((CategoryTheory.Quotient.functor _).obj (unitMatrixFactorization 2)) ≅
      (closureFunctor 2).obj
        ((CategoryTheory.Quotient.functor _).obj (negativeCrossingFactorization (n := 2) 0))) := by
  obtain ⟨e⟩ := crossings_two_strands.2
  obtain ⟨s⟩ := FurtherTheory.TwoStrands.nonempty_eigenvalueComplex_succ 0
  obtain ⟨u⟩ := unit_two_strands
  obtain ⟨a⟩ := closureFunctor_obj (positiveCrossingFactorization (n := 2) 0)
  obtain ⟨b⟩ := closureFunctor_obj (negativeCrossingFactorization (n := 2) 0)
  exact ⟨⟨fun i => FurtherTheory.TwoStrands.isEmpty_iso_crossings.false (b.symm ≪≫ i.symm ≪≫ a)⟩,
    ⟨fun i => (FurtherTheory.TwoStrands.isEmpty_iso_commutatorComplex _).false
      (u.symm ≪≫ i ≪≫ e ≪≫ s)⟩⟩

end OblomkovRozansky.ClosureFunctorSanity

end
