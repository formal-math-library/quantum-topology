import Canon.Lemmas.FurtherTheory.OblomkovRozansky.ClosureBridge
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.KnorrerPair
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.StrictDescent
import Canon.Lemmas.OblomkovRozansky.GeneratorExistence
import Canon.Lemmas.OblomkovRozansky.UnitLaw
import Canon.Lemmas.StatementNotions.OblomkovRozansky.Markov.KinkHomology
import Canon.OblomkovRozansky.ClosureFunctor.Sanity
import Canon.OblomkovRozansky.SheafFunctor

/-!
# Tests of the functor from factorizations to complexes on the free flag Hilbert scheme

* The value is that of the functor which restricts to the closure without reducing.
* On one strand the value on `𝒪` is the structure sheaf.
* On two strands the value on `[x̃₁, y₁] ⊗ [-y₂, x̃₂]` is the structure sheaf of `Y = 0`, and the
  value on a crossing, whose closure is the unknot, has the homology of the unknot.
* In every rank the value on the unit of convolution has a global section like `1` in the structure
  sheaf, so it is neither in odd parity nor in odd degree `t`, and carries no weight of the vector.
* In every rank the hypercohomology of a value is that of the factorization itself on the framed
  points with `g₁ = g₂ = 1` and `Y₁ = Y₂`.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky
open LinearAlgebraicGroup (regularFunctions)
open OblomkovRozansky.FreeTriple (functions)
open OblomkovRozansky.PairFactorization (strandCharacter upperEntry_smul)

namespace FurtherTheory.SheafFunctorSanity

variable {n : ℕ}

/-- The value without the reduction: `Y₁` is a free coordinate `Y'`, and the factorization is
restricted to the points `(X, 1, Y', 1, Y)`. -/
theorem nonempty_iso_restriction
    (X : MixedFactorization (configurationSpace n 2) (potential n)) :
    Nonempty ((sheafComplex n).obj X ≅ invariantComplex (restrictToClosureObj X)) :=
  nonempty_closure_iso X

/-- The value is that of the functor that restricts without reducing. -/
theorem nonempty_iso_closureFunctor
    (X : MixedFactorization (configurationSpace n 2) (potential n)) :
    Nonempty ((sheafFunctor n).obj ((CategoryTheory.Quotient.functor _).obj X) ≅
      (closureFunctor n).obj ((CategoryTheory.Quotient.functor _).obj X)) :=
  (closureFunctor_obj X).elim fun c => (nonempty_iso_restriction X).map fun i =>
    (stableQuasiIsos n).Q.mapIso i ≪≫ c.symm

/-- The constant factorization `𝒪` of the potential of `GL₁`, which is zero. -/
def constants : MixedFactorization (configurationSpace 1 2) (potential 1) :=
  EquivariantFactorization.ofStrict (configurationSpace 1 2) _ (W := ℂ) 1
    (fun v => const_mem_regularMaps v) LinearMap.id (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => 0) (fun _ => Submodule.zero_mem _) (fun _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ _ => by simp) (fun z w => by simp [ClosureFunctorSanity.potential_one z])

/-- On one strand the value on `𝒪` is the structure sheaf. -/
theorem constants_to_structureSheaf :
    Nonempty ((sheafFunctor 1).obj ((CategoryTheory.Quotient.functor _).obj constants) ≅
      (stableQuasiIsos 1).Q.obj (FreeHilbertComplexSanity.structureSheaf 1)) := by
  obtain ⟨e⟩ := nonempty_iso_closureFunctor constants
  obtain ⟨e'⟩ := ClosureFunctorSanity.unit_to_structureSheaf
  have h : constants = ClosureFunctorSanity.unitObj := by
    unfold constants ClosureFunctorSanity.unitObj ClosureFunctorSanity.rankOneObj
      EquivariantFactorization.ofStrict
    congr 1
    exact MonoidHom.ext fun h => by simp [Module.End.one_eq_id]
  rw [h] at e ⊢
  exact ⟨e ≪≫ e'⟩

/-! ### Two strands -/

/-- The Koszul complex `[-y, 0]` of the equation `y = 0` of the triples with `Y = 0`. -/
abbrev closedPair : MixedFactorization (freeTripleSpace 2) fun _ => 0 :=
  (closurePullback fun p => neg_eq_zero.2 (reducedPotential_unitPoint p)).obj
    KnorrerPair.reducedPair

theorem closedPair_diff (p : FreeTriple 2) (w : ℂ × ℂ) :
    closedPair.diff ∅ p w = (-p.Y 0 1 * w.2, 0) := by
  have e : closedPair.diff ∅ p w = KnorrerPair.reducedPair.diff ∅ (unitPoint p) w := by
    refine (closureField_apply KnorrerPair.reducedPair.diff ∅ p w).trans ?_
    simp [splitRoots]
  refine e.trans ((KnorrerPair.reducedPair_diff (unitPoint p) w).trans (Prod.ext rfl ?_))
  have hX : p.X 1 0 = 0 := p.upper (by decide)
  show KnorrerPair.conjEntry (unitPoint p) * w.1 = 0
  simp [KnorrerPair.conjEntry, unitPoint, hX]

theorem closedPair_diff_ne (T : Finset (Root 2 1)) (hT : T ≠ ∅) : closedPair.diff T = 0 := by
  refine funext fun p => LinearMap.ext fun w =>
    (closureField_apply KnorrerPair.reducedPair.diff T p w).trans ?_
  refine Finset.sum_eq_zero fun A hA => ?_
  rw [KnorrerPair.reducedPair_diff_ne _ fun h => hT ?_]
  · exact smul_zero _
  · have := card_splitRoots (Finset.mem_powerset.1 hA)
    rw [h, Finset.card_empty] at this
    exact Finset.card_eq_zero.1 this.symm

theorem isStrict_closedPair : IsStrict closedPair.rep closedPair.rep 1 closedPair.diff := by
  intro h p w
  let χ : ℂ := strandCharacter 1 (sliceHom 2 (diagonalHom 2 h))
  have e : χ * (h • p : FreeTriple 2).Y 0 1 = (h.2.2.2 : ℂ) * p.Y 0 1 :=
    (congrArg (fun z => χ * PairFactorization.upperEntry 1 z)
      ((congrArg KnorrerPair.zeroPoint (unitPoint_smul h p)).trans
        (KnorrerPair.zeroPoint_smul (diagonalHom 2 h) (unitPoint p)))).trans
      (upperEntry_smul 1 (sliceHom 2 (diagonalHom 2 h)) (KnorrerPair.zeroPoint (unitPoint p)))
  refine (closedPair_diff (h • p) (w.1, χ * w.2)).trans (Eq.trans ?_
    (congrArg (fun v => (h.2.2.2 : ℂ) ^ (1 : ℤ) • closedPair.rep h v) (closedPair_diff p w)).symm)
  refine Prod.ext ?_ ?_
  · show -(h • p : FreeTriple 2).Y 0 1 * (χ * w.2) = (h.2.2.2 : ℂ) ^ (1 : ℤ) * (-p.Y 0 1 * w.2)
    rw [zpow_one]
    linear_combination -w.2 * e
  · show (0 : ℂ) = (h.2.2.2 : ℂ) ^ (1 : ℤ) * (χ * 0)
    simp

/-- On two strands the value on `[x̃₁, y₁] ⊗ [-y₂, x̃₂]` is the structure sheaf of `Y = 0`, given by
its Koszul complex. -/
theorem value_two_strands : Nonempty
    ((sheafFunctor 2).obj ((CategoryTheory.Quotient.functor _).obj KnorrerPair.tensorPair) ≅
      (stableQuasiIsos 2).Q.obj (sectionsComplex closedPair isStrict_closedPair)) := by
  obtain ⟨e⟩ := KnorrerPair.nonempty_iso
  obtain ⟨e'⟩ := nonempty_sectionsComplex_iso closedPair_diff_ne isStrict_closedPair
  exact ⟨(CategoryTheory.Quotient.lift _ (closurePullback (fun p : FreeTriple 2 =>
    neg_eq_zero.2 (reducedPotential_unitPoint p)) ⋙ descent 2 ⋙ (stableQuasiIsos 2).Q)
    fun _ _ _ _ h => map_descent_of_homotopic (homotopic_closurePullback _ h)).mapIso e ≪≫ e'.symm⟩

/-- The homology of the value on `C` is that of a word whose factorization is the product of `C` and
the unit. -/
theorem nonempty_homology_of_eq
    {U C : MixedFactorization (configurationSpace 2 2) (potential 2)}
    {P N : Fin (2 - 1) → MixedFactorization (configurationSpace 2 2) (potential 2)}
    {w : List (Fin (2 - 1) × Bool)} (hU : IsUnitFactorization U)
    (hw : braidFactorization (n := 2) U P N w = convolutionObj C U)
    (k : ℕ) (q t : ℤ) (ε : ZMod 2) :
    Nonempty ((((sheafComplex 2).obj C).tensorExteriorDual k).Hypercohomology q t ε ≃ₗ[ℂ]
      BraidHomology (n := 2) U P N w k q t ε) := by
  obtain ⟨e⟩ := nonempty_iso_closureFunctor C
  obtain ⟨r⟩ := hU.nonempty_rightUnitor
  obtain ⟨c⟩ := closureFunctor_obj (braidFactorization (n := 2) U P N w)
  exact nonempty_hypercohomology_of_iso (P := (sheafComplex 2).obj C)
    (e ≪≫ (closureFunctor 2).mapIso ((r.app ((CategoryTheory.Quotient.functor _).obj C)).symm ≪≫
      (CategoryTheory.Quotient.functor _).mapIso (eqToIso hw.symm)) ≪≫ c) k q t ε

/-- The homology of the value on a crossing is that of the word of one letter. -/
theorem nonempty_homology_letter
    {U C N : MixedFactorization (configurationSpace 2 2) (potential 2)}
    (hU : IsUnitFactorization U) (k : ℕ) (q t : ℤ) (ε : ZMod 2) :
    Nonempty ((((sheafComplex 2).obj C).tensorExteriorDual k).Hypercohomology q t ε ≃ₗ[ℂ]
      BraidHomology (n := 2) U (fun _ => C) (fun _ => N) [(0, true)] k q t ε) := by
  have hw : braidFactorization (n := 2) U (fun _ => C) (fun _ => N) [(0, true)] =
      convolutionObj C U := by
    simp [braidFactorization]
  exact nonempty_homology_of_eq hU hw k q t ε

/-- The homology of the structure sheaf of one point, in the degrees of the unknot. -/
theorem finrank_unknot (j : ℕ) : Module.finrank ℂ (BraidHomology ClosureFunctorSanity.unitObj
    (fun i => i.elim0) (fun i => i.elim0) [] 0 (-2 * (j : ℤ)) 0 0) = 1 := by
  obtain ⟨e⟩ := ClosureFunctorSanity.unit_hypercohomology (-2 * (j : ℤ)) 0 0
  exact e.finrank_eq.trans (FreeHilbertCohomologySanity.structureSheaf_rank_one j)

/-- Two strands: the closure of the negative crossing is the unknot, whose homology its value has in
exterior degree one, in the degrees `q^(3 - 2 j)` and odd parity, and nothing in exterior degree
zero. -/
theorem crossing_homology :
    ∃ C : MixedFactorization (configurationSpace 2 2) (potential 2),
      IsNegativeCrossing (n := 2) (0 : Fin 1) C ∧
      (∀ j : ℕ, Module.finrank ℂ ((((sheafComplex 2).obj C).tensorExteriorDual 1).Hypercohomology
        (3 - 2 * (j : ℤ)) 0 1) = 1) ∧
      ∀ (q t : ℤ) (ε : ZMod 2),
        Subsingleton ((((sheafComplex 2).obj C).tensorExteriorDual 0).Hypercohomology q t ε) := by
  obtain ⟨C, hC⟩ := exists_isPositiveCrossing (n := 2) (0 : Fin 1)
  obtain ⟨N, hN⟩ := exists_isNegativeCrossing (n := 2) (0 : Fin 1)
  obtain ⟨U, hU⟩ := exists_isUnitFactorization 2
  have hi : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim i 0
  have hw : braidFactorization (n := 2) U (fun _ => C) (fun _ => N) [(0, false)] =
      convolutionObj N U := by
    simp [braidFactorization]
  have h := Markov.homology_negativeKink (m := 0) ClosureFunctorSanity.isUnit_unitObj
    (P := fun i => i.elim0) (N := fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) hU
    (P' := fun _ => C) (N' := fun _ => N) (fun i => hi i ▸ hC) (fun i => hi i ▸ hN) []
  have h₁ : ∀ (k : ℕ) (q t : ℤ) (ε : ZMod 2),
      Nonempty (BraidHomology (n := 2) U (fun _ => C) (fun _ => N) [(0, false)] (k + 1)
        (q + (2 * ((0 : ℕ) : ℤ) + 3)) (t + 0) (ε + 1) ≃ₗ[ℂ]
        BraidHomology ClosureFunctorSanity.unitObj (fun i => i.elim0) (fun i => i.elim0) []
          k q t ε) := h.1
  have h₀ : ∀ k < 1, ∀ (q t : ℤ) (ε : ZMod 2),
      Subsingleton (BraidHomology (n := 2) U (fun _ => C) (fun _ => N) [(0, false)] k q t ε) := h.2
  refine ⟨N, hN, fun j => ?_, fun q t ε => ?_⟩
  · obtain ⟨a⟩ := nonempty_homology_of_eq hU hw 1 (3 - 2 * (j : ℤ)) 0 1
    obtain ⟨b⟩ := h₁ 0 (-2 * (j : ℤ)) 0 0
    rw [show -2 * (j : ℤ) + (2 * ((0 : ℕ) : ℤ) + 3) = 3 - 2 * (j : ℤ) by push_cast; ring, zero_add,
      zero_add] at b
    exact (a.trans b).finrank_eq.trans (finrank_unknot j)
  · obtain ⟨a⟩ := nonempty_homology_of_eq hU hw 0 q t ε
    have := h₀ 0 zero_lt_one q t ε
    exact a.toEquiv.subsingleton

/-! ### Every rank -/

/-- A factorization with zero module goes to zero. -/
theorem zero_to_zero (X : MixedFactorization (configurationSpace n 2) (potential n))
    (hX : Subsingleton X.carrier) : ∃ Z : PeriodicComplex n, Subsingleton Z.carrier ∧
      Nonempty ((sheafFunctor n).obj ((CategoryTheory.Quotient.functor _).obj X) ≅
        (stableQuasiIsos n).Q.obj Z) := by
  obtain ⟨e⟩ := nonempty_iso_closureFunctor X
  obtain ⟨Z, hZ, ⟨e'⟩⟩ := ClosureFunctorSanity.zero_to_zero n X hX
  exact ⟨Z, hZ, ⟨e ≪≫ e'⟩⟩

/-- In every rank the value on the unit of convolution has a global section like `1` in the
structure sheaf: an even cycle fixed by `B` and by the factor of `T_sc` that counts the degree `t`,
which is no boundary near some stable triple. -/
theorem unit_class {U : MixedFactorization (configurationSpace n 2) (potential n)}
    (hU : IsUnitFactorization U) : ∃ m : ((sheafComplex n).obj U).carrier,
      ((sheafComplex n).obj U).differential m = 0 ∧ ((sheafComplex n).obj U).sign m = m ∧
      (∀ h, ((sheafComplex n).obj U).rep h m =
        ((h.2.2.1⁻¹ ^ (2 * lowerCount n) : ℂˣ) : ℂ) • m) ∧
      ∃ p ∈ stableLocus n, ∀ (f : functions n) (m' : ((sheafComplex n).obj U).carrier),
        (f : FreeTriple n → ℂ) p ≠ 0 → ((sheafComplex n).obj U).differential m' ≠ f • m := by
  obtain ⟨e⟩ := nonempty_iso_restriction U
  obtain ⟨m, hd, hs, hr, p, hp, hf⟩ := ClosureFunctorSanity.unit_class hU
  refine ⟨e.inv.linear m, ?_, ?_, fun h => ?_, p, hp, fun f m' hfp h => ?_⟩
  · exact (e.inv.map_differential m).symm.trans ((congrArg _ hd).trans (map_zero _))
  · exact (e.inv.map_sign m).symm.trans (congrArg _ hs)
  · exact (e.inv.map_rep h m).symm.trans ((congrArg _ (hr h)).trans
      (LinearMap.map_smul_of_tower e.inv.linear _ m))
  · refine hf f (e.hom.linear m') hfp ((e.hom.map_differential m').symm.trans ?_)
    rw [h, map_smul]
    exact congrArg _ (LinearMap.congr_fun (congrArg PeriodicComplex.Hom.linear e.inv_hom_id) m)

/-- In every rank the value on the unit of convolution is not in odd parity. -/
theorem unit_not_odd : ∀ {n : ℕ}
    {U : MixedFactorization (configurationSpace n 2) (potential n)},
    IsUnitFactorization U → ∀ Z : PeriodicComplex n, (∀ m, Z.sign m = -m) →
      ¬Nonempty ((sheafFunctor n).obj ((CategoryTheory.Quotient.functor _).obj U) ≅
        (stableQuasiIsos n).Q.obj Z) := fun hU Z hZ ⟨i⟩ =>
  (nonempty_iso_closureFunctor _).elim fun e =>
    ClosureFunctorSanity.unit_not_odd hU Z hZ ⟨e.symm ≪≫ i⟩

/-- In every rank the value on the unit of convolution is not in odd degree `t`. -/
theorem unit_not_odd_degree : ∀ {n : ℕ}
    {U : MixedFactorization (configurationSpace n 2) (potential n)},
    IsUnitFactorization U → ∀ Z : PeriodicComplex n,
      (∀ m, Z.rep ((), fun _ => 1, 1, -1) m = -m) →
      ¬Nonempty ((sheafFunctor n).obj ((CategoryTheory.Quotient.functor _).obj U) ≅
        (stableQuasiIsos n).Q.obj Z) := fun hU Z hZ ⟨i⟩ =>
  (nonempty_iso_closureFunctor _).elim fun e =>
    ClosureFunctorSanity.unit_not_odd_degree hU Z hZ ⟨e.symm ≪≫ i⟩

/-- The scalar `-1` of `B` and of both factors of `T_sc`. -/
abbrev minusScalar (n : ℕ) : EquivGroup Unit n 1 :=
  ((), fun _ => borelDiag fun _ => -1, -1, -1)

/-- It fixes every triple. -/
theorem minusScalar_smul (p : FreeTriple n) : (minusScalar n)⁻¹ • p = p := by
  have hm : (FreeTriple.matrixPart (minusScalar n) : Matrix (Fin n) (Fin n) ℂ) = -1 := by
    ext i j
    by_cases h : i = j <;> simp [FreeTriple.matrixPart, h]
  have hi : (-1 : Matrix (Fin n) (Fin n) ℂ)⁻¹ = -1 := Matrix.inv_eq_right_inv (by simp)
  refine inv_smul_eq_iff.2 (FreeTriple.ext ?_ ?_ ?_)
  · show _ = FreeTriple.pairFactor _ 0 • conj _ p.pair 0
    simp [FreeTriple.pairFactor, conj, FreeTriple.pair, hm, hi]
  · show _ = FreeTriple.pairFactor _ 1 • conj _ p.pair 1
    simp [FreeTriple.pairFactor, conj, FreeTriple.pair, hm, hi]
  · rw [FreeTriple.v_smul, hm]
    simp [Matrix.neg_mulVec]

/-- Its action, linear over the functions. -/
def scalarOperator : ClosureFunctorSanity.Operator n where
  op P :=
    { toFun := P.rep (minusScalar n)
      map_add' := map_add _
      map_smul' := fun f m => by
        rw [P.rep_smul, show functionRep n (minusScalar n) f = f from Subtype.ext (funext fun p =>
          congrArg (f : FreeTriple n → ℂ) (minusScalar_smul p)), RingHom.id_apply] }
  anticomm P m := by
    show P.rep (minusScalar n) (P.differential m) = -P.differential (P.rep (minusScalar n) m)
    rw [P.differential_rep]
    simp
  natural f := f.map_rep (minusScalar n)

/-- In every rank the scalar `-1`, which fixes the triples, does not act by `-1` on the value on the
unit of convolution: the values do not carry the weight of the vector. -/
theorem unit_not_odd_weight : ∀ {n : ℕ}
    {U : MixedFactorization (configurationSpace n 2) (potential n)},
    IsUnitFactorization U → ∀ Z : PeriodicComplex n,
      (∀ m, Z.rep ((), fun _ => borelDiag fun _ => -1, -1, -1) m = -m) →
      ¬Nonempty ((sheafFunctor n).obj ((CategoryTheory.Quotient.functor _).obj U) ≅
        (stableQuasiIsos n).Q.obj Z) := by
  rintro n U hU Z hZ ⟨i⟩
  obtain ⟨e⟩ := nonempty_iso_closureFunctor U
  obtain ⟨m, hd, -, hw, p, hp, hf⟩ := ClosureFunctorSanity.unit_class hU
  have hm : scalarOperator.op (closureComplex U) m = m :=
    (hw (minusScalar n)).trans (by simp [pow_mul])
  exact ClosureFunctorSanity.not_derivedIso_of_eq_neg scalarOperator hZ hd hm hp hf
    ((closureFunctor_obj U).map (·.symm ≪≫ e.symm ≪≫ i))

/-- The hypercohomology of the value, with coefficients in an exterior power of the dual
tautological bundle, is that of the untwisted pullback of the factorization to the framed points
with `g₁ = g₂ = 1` and `Y₁ = Y₂`, where `X` is any matrix. -/
theorem value_on_diagonal_section
    (X : MixedFactorization (configurationSpace n 2) (potential n)) (k : ℕ) (q t : ℤ)
    (ε : ZMod 2) :
    Nonempty ((((sheafComplex n).obj X).tensorExteriorDual k).Hypercohomology q t ε ≃ₗ[ℂ]
      ((gaugeObj (exteriorTwist k X) isNarrowClosed_univ isWideClosed_empty).cechModule
        (diagonalCover n)).Homology Finset.univ (cochainDegree n 1 q t ε)) := by
  obtain ⟨e⟩ := nonempty_iso_restriction X
  obtain ⟨e₁⟩ := nonempty_hypercohomology_of_iso ((stableQuasiIsos n).Q.mapIso e) k q t ε
  obtain ⟨e₂⟩ := ClosureFunctorSanity.closure_on_diagonal_section X k q t ε
  exact ⟨e₁.trans e₂⟩

end FurtherTheory.SheafFunctorSanity

end
