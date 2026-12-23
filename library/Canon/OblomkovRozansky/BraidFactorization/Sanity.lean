import Canon.Lemmas.OblomkovRozansky.TraceInvariance
import Canon.MatrixFactorization.Equivariant.Strict
import Canon.OblomkovRozansky.BraidFactorization
import Canon.OblomkovRozansky.ClosureFunctor.Sanity
import Canon.OblomkovRozansky.FreeHilbertCohomology.Sanity
import Canon.OblomkovRozansky.Generators.Sanity
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Tests for the factorizations and the homology of braid words

* The zero factorization annihilates every word in which it stands for a letter, wherever the
  letter stands, and the contractible factorization `(1, W)` of rank two gives a word a non-zero
  factorization.
* Any choices of the unit and of the crossings that satisfy their predicates give isomorphic
  factorizations and the same homology.
* The factorization of a word is the value of the convolution functor at its first letter and the
  rest, so the first copy of the Borel subgroup acts through the first letter.
* For the empty set of strands the constants are the unit; the homology of the empty word is
  non-zero in degree zero and vanishes for `k` above the rank.
* The twist of no strand by `λ^(-j)` has its class in degree `q^j`.
* For one strand the homology of the empty word has the coordinate of `X` in degree `q^(-2)` and
  is zero outside `t = 0`, even parity and even non-positive `q`.
-/

noncomputable section

open CategoryTheory MatrixFactorization
open scoped TensorProduct
open LinearAlgebraicGroup (regularFunctions)

namespace OblomkovRozansky.BraidFactorizationSanity

open FreeHilbertCohomologySanity

variable {n : ℕ}

/-- The zero factorization. -/
def nullObj (n : ℕ) : MixedFactorization (configurationSpace n 2) (potential n) :=
  EquivariantFactorization.ofStrict (configurationSpace n 2) _ (W := PUnit) 1
    (fun _ => by
      convert Submodule.zero_mem (regularMaps (equivGroupRing (regularFunctions (Fin n) ℂ) n 2)
        PUnit) using 1)
    LinearMap.id (fun _ => rfl) (fun _ _ => rfl) (fun _ => 0) (fun _ => Submodule.zero_mem _)
    (fun _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ _ _ _ => Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _)

instance : Subsingleton (nullObj n).carrier := inferInstanceAs (Subsingleton PUnit)

/-- The action of `μ⁻¹` on the second of two basis vectors. -/
def coneRep (n : ℕ) : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) (Fin 2 → ℂ) where
  toFun h :=
    { toFun := fun v => ![v 0, (h.2.2.2 : ℂ)⁻¹ * v 1]
      map_add' := fun v w => by funext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c v => by funext i; fin_cases i <;> simp [mul_left_comm] }
  map_one' := LinearMap.ext fun v => funext fun i => by fin_cases i <;> simp
  map_mul' g h := LinearMap.ext fun v => funext fun i => by
    fin_cases i <;> simp [mul_assoc, mul_comm]

/-- The contractible factorization `(1, W)`. -/
def coneObj (n : ℕ) : MixedFactorization (configurationSpace n 2) (potential n) :=
  EquivariantFactorization.ofStrict (configurationSpace n 2) _ (W := Fin 2 → ℂ) (coneRep n)
    (fun v => by
      have hm : (fun h : EquivGroup (GL (Fin n) ℂ) n 2 => (h.2.2.2 : ℂ)⁻¹) ∈
          equivGroupRing (regularFunctions (Fin n) ℂ) n 2 :=
        Algebra.subset_adjoin (Or.inr (by simp))
      convert add_mem (const_mem_regularMaps (R := equivGroupRing (regularFunctions (Fin n) ℂ) n 2)
        (![v 0, 0] : Fin 2 → ℂ)) (smul_vec_mem_regularMaps hm (![0, v 1] : Fin 2 → ℂ)) using 1
      funext h i
      fin_cases i <;> simp [coneRep])
    { toFun := fun v => ![v 0, -v 1]
      map_add' := fun v w => by funext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c v => by funext i; fin_cases i <;> simp }
    (fun v => funext fun i => by fin_cases i <;> simp)
    (fun h v => funext fun i => by fin_cases i <;> simp [coneRep])
    (fun z =>
      { toFun := fun v => ![potential n z * v 1, v 0]
        map_add' := fun v w => by funext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun c v => by funext i; fin_cases i <;> simp [mul_left_comm] })
    (fun v => by
      convert add_mem (smul_vec_mem_regularMaps (potential_mem n) (![v 1, 0] : Fin 2 → ℂ))
        (const_mem_regularMaps (R := (configurationSpace n 2).ring) (![0, v 0] : Fin 2 → ℂ)) using 1
      funext z i
      fin_cases i <;> simp)
    (fun z v => funext fun i => by fin_cases i <;> simp)
    (fun s z v => funext fun i => by
      fin_cases i
      · show potential n (strongIncl (GL (Fin n) ℂ) n 2 s • z) * ((s.2.2.2 : ℂ)⁻¹ * v 1) =
          (s.2.2.2 : ℂ) * (potential n z * v 1)
        erw [potential_smul]
        show ((s.2.2.2 : ℂ) ^ 2 * potential n z) * ((s.2.2.2 : ℂ)⁻¹ * v 1) = _
        field_simp
      · show v 0 = (s.2.2.2 : ℂ) * ((s.2.2.2 : ℂ)⁻¹ * v 0)
        rw [mul_inv_cancel_left₀ (Units.ne_zero _)])
    (fun a t z v => funext fun i => by
      fin_cases i
      · show potential n (rootSubgroup (G := GL (Fin n) ℂ) a t • z) *
          (((rootSubgroup (G := GL (Fin n) ℂ) a t).2.2.2 : ℂ)⁻¹ * v 1) = potential n z * v 1
        erw [potential_smul]
        simp [rootSubgroup]
      · show v 0 = ((rootSubgroup (G := GL (Fin n) ℂ) a t).2.2.2 : ℂ)⁻¹ * v 0
        simp [rootSubgroup])
    (fun z v => funext fun i => by fin_cases i <;> simp)

theorem subsingleton_convolution (X Y : MixedFactorization (configurationSpace n 2) (potential n))
    (h : Subsingleton X.carrier ∨ Subsingleton Y.carrier) :
    Subsingleton (convolutionObj X Y).carrier := by
  have hK : Subsingleton (convolutionKernel X Y).carrier := by
    rcases h with h | h <;> exact inferInstanceAs (Subsingleton (X.carrier ⊗[ℂ] Y.carrier))
  exact ⟨fun a b => Subtype.ext (funext fun V => funext fun y => Subsingleton.elim _ _)⟩

theorem nontrivial_convolution_cone :
    Nontrivial (convolutionObj (coneObj n) (coneObj n)).carrier := by
  classical
  let e : (coneObj n).carrier := (![1, 0] : Fin 2 → ℂ)
  let u : (convolutionKernel (coneObj n) (coneObj n)).carrier := TensorProduct.tmul ℂ e e
  have he : ∀ h, (coneObj n).rep h e = e := fun h => funext fun i => by
    show coneRep n h (![1, 0] : Fin 2 → ℂ) i = (![1, 0] : Fin 2 → ℂ) i
    fin_cases i <;> simp [coneRep]
  let u₀ : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) := (![1, 0] : Fin 2 → ℂ) ⊗ₜ[ℂ] (![1, 0] : Fin 2 → ℂ)
  have hu₀ : u₀ ≠ 0 := fun h => by
    have := congrArg (TensorProduct.lift (LinearMap.mk₂ ℂ (fun v w : Fin 2 → ℂ => v 0 * w 0)
      (fun v v' w => add_mul _ _ _) (fun c v w => mul_assoc _ _ _) (fun v w w' => mul_add _ _ _)
      (fun c v w => mul_left_comm _ _ _))) h
    simp [u₀] at this
  have hu : u ≠ 0 := hu₀
  let w : Finset (Root n 1) → (proj13 n).fibre.Point →
      (convolutionKernel (coneObj n) (coneObj n)).carrier := fun V _ => if V = ∅ then u else 0
  refine ⟨⟨w, fun _ => const_mem_regularMaps _, fun c => ?_⟩, 0, fun h => hu ?_⟩
  · funext V y
    by_cases hV : V = ∅
    · subst hV
      simp only [BorelSpace.Projection.torusAction, w, if_pos, Finset.map_empty,
        monomialWeight_empty, MonoidHom.one_apply, Units.val_one, one_smul]
      exact (TensorProduct.map_tmul _ _ _ _).trans (congrArg₂ (TensorProduct.tmul ℂ) (he _) (he _))
    · simp [BorelSpace.Projection.torusAction, w, hV]
  · have := congrFun (congrFun (congrArg Subtype.val h) ∅)
      ⟨⟨0, fun _ => 1, fun _ => 0, fun _ _ _ _ => rfl⟩, rfl⟩
    exact (if_pos rfl : (if (∅ : Finset (Root n 1)) = ∅ then u else 0) = u).symm.trans this

variable (U : MixedFactorization (configurationSpace n 2) (potential n))
  (P N : Fin (n - 1) → MixedFactorization (configurationSpace n 2) (potential n))

/-- The empty word has the unit. -/
theorem empty_word : braidFactorization U P N [] = U :=
  rfl

/-- A word is the value of the convolution functor at its first letter, positive or not, and the
rest. -/
theorem cons_eq_convolution (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) :
    (CategoryTheory.Quotient.functor _).obj (braidFactorization U P N ((i, true) :: w)) =
        (convolution n).obj ((CategoryTheory.Quotient.functor _).obj (P i),
          (CategoryTheory.Quotient.functor _).obj (braidFactorization U P N w)) ∧
      (CategoryTheory.Quotient.functor _).obj (braidFactorization U P N ((i, false) :: w)) =
        (convolution n).obj ((CategoryTheory.Quotient.functor _).obj (N i),
          (CategoryTheory.Quotient.functor _).obj (braidFactorization U P N w)) :=
  ⟨rfl, rfl⟩

/-- An element of the first of the two copies of the Borel subgroup. -/
def firstCopy (b : borelSubgroup n) : EquivGroup (GL (Fin n) ℂ) n 2 := (1, ![b, 1], 1)

/-- The first copy of the Borel subgroup acts on a convolution through the first factor. -/
theorem rep_convolution_firstCopy
    {X Y : MixedFactorization (configurationSpace n 2) (potential n)} {b : borelSubgroup n}
    (hb : ∀ v, X.rep (firstCopy b) v = v) (v : (convolutionObj X Y).carrier) :
    (convolutionObj X Y).rep (firstCopy b) v = v := by
  let G := GL (Fin n) ℂ
  let g : EquivGroup G n 3 := extendHom G n 1 (firstCopy b)
  have h1 : ∀ y : (proj13 n).fibre.Point, g⁻¹ • y = y := fun y => by
    have e : restrictHom G n (innerCopy 1) g⁻¹ = 1 :=
      Prod.ext inv_one (Prod.ext (funext fun k => by simp [g, extendHom, innerCopy]) inv_one)
    exact (congrArg (fun h : EquivGroup G n 1 => h • (show flagFibre n from y)) e).trans
      (one_smul _ _)
  have h2 : (convolutionKernel X Y).rep g = LinearMap.id := by
    have e1 : restrictHom G n (Fin.succAboveOrderEmb 2) g = firstCopy b :=
      Prod.ext rfl (Prod.ext (funext fun k => by fin_cases k <;> rfl) rfl)
    have e2 : restrictHom G n (Fin.succAboveOrderEmb 0) g = 1 :=
      Prod.ext rfl (Prod.ext (funext fun k => by fin_cases k <;> rfl) rfl)
    show TensorProduct.map (X.rep (restrictHom G n (Fin.succAboveOrderEmb 2) g))
      (Y.rep (restrictHom G n (Fin.succAboveOrderEmb 0) g)) = LinearMap.id
    rw [e1, e2, map_one, show X.rep (firstCopy b) = LinearMap.id from LinearMap.ext hb]
    exact TensorProduct.map_id
  refine Subtype.ext (funext fun V => funext fun y => ?_)
  show ((1 : ℂ)⁻¹ ^ V.card) • (convolutionKernel X Y).rep g (v.1 V (g⁻¹ • y)) = v.1 V y
  rw [h1, h2, inv_one, one_pow, one_smul, LinearMap.id_apply]

/-- The first copy of the Borel subgroup acts on the factorization of a word through its first
letter. -/
theorem rep_firstCopy (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) (b : borelSubgroup n)
    (hb : ∀ v, (if a.2 then P a.1 else N a.1).rep (firstCopy b) v = v)
    (v : (braidFactorization U P N (a :: w)).carrier) :
    (braidFactorization U P N (a :: w)).rep (firstCopy b) v = v :=
  rep_convolution_firstCopy hb v

/-- The letter `σ i` reads `P i`. -/
theorem generator_reads_positive :
    ∀ (U : MixedFactorization (configurationSpace 2 2) (potential 2))
      (P N : Fin (2 - 1) → MixedFactorization (configurationSpace 2 2) (potential 2)),
      Subsingleton (P 0).carrier →
        Subsingleton (braidFactorization U P N [(0, true)]).carrier :=
  fun _ _ _ h => subsingleton_convolution _ _ (Or.inl h)

/-- Every letter is a factor. -/
theorem later_letter_counts :
    ∀ (U : MixedFactorization (configurationSpace 2 2) (potential 2))
      (P N : Fin (2 - 1) → MixedFactorization (configurationSpace 2 2) (potential 2)),
      Subsingleton (P 0).carrier →
        Subsingleton (braidFactorization U P N [(0, false), (0, true)]).carrier :=
  fun _ _ _ h => subsingleton_convolution _ _ (Or.inr (subsingleton_convolution _ _ (Or.inl h)))

/-- The inverse of `σ i` reads `N i`, and can give a non-zero factorization. -/
theorem inverse_reads_negative :
    Nontrivial (braidFactorization (coneObj 2) (fun _ => nullObj 2) (fun _ => coneObj 2)
      [(0, false)]).carrier :=
  nontrivial_convolution_cone

/-- A complex with no non-zero element has no hypercohomology. -/
theorem subsingleton_hypercohomology (Q : PeriodicComplex n) [Subsingleton Q.carrier] (q t : ℤ)
    (ε : ZMod 2) : Subsingleton (Q.Hypercohomology q t ε) := by
  have : ∀ J, Subsingleton (Q.Local J) := fun J => ⟨fun x y => by
    induction x using LocalizedModule.induction_on with
    | h m s =>
      induction y using LocalizedModule.induction_on with
      | h m' s' => exact (LocalizedModule.mk_eq).2 ⟨1, Subsingleton.elim _ _⟩⟩
  exact (Submodule.Quotient.mk_surjective _).subsingleton

/-- There is no homology above the rank. -/
theorem homology_above_rank :
    ∀ (n : ℕ) (U : MixedFactorization (configurationSpace n 2) (potential n))
      (P N : Fin (n - 1) → MixedFactorization (configurationSpace n 2) (potential n))
      (w : List (Fin (n - 1) × Bool)) (k : ℕ), n < k → ∀ (q t : ℤ) (ε : ZMod 2),
      Subsingleton (BraidHomology U P N w k q t ε) := by
  intro n U P N w k hk q t ε
  have : Subsingleton (⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ))) :=
    Module.finrank_zero_iff.1 (by
      rw [exteriorPower.finrank_eq, Subspace.dual_finrank_eq, Module.finrank_fin_fun]
      exact Nat.choose_eq_zero_of_lt hk)
  have : Subsingleton ((invariantComplex (restrictToClosureObj
      (braidFactorization U P N w))).tensorExteriorDual k).carrier :=
    inferInstanceAs (Subsingleton ((invariantComplex (restrictToClosureObj
      (braidFactorization U P N w))).carrier ⊗[ℂ] _))
  exact subsingleton_hypercohomology _ q t ε

/-! ### The choices of the unit and of the crossings -/

/-- Choices of the unit and of the crossings that satisfy their predicates give every word
isomorphic factorizations and the same homology. -/
theorem choices_harmless
    {U U' : MixedFactorization (configurationSpace n 2) (potential n)}
    {P P' N N' : Fin (n - 1) → MixedFactorization (configurationSpace n 2) (potential n)}
    (hU : IsUnitFactorization U) (hU' : IsUnitFactorization U')
    (hP : ∀ i, IsPositiveCrossing i (P i)) (hP' : ∀ i, IsPositiveCrossing i (P' i))
    (hN : ∀ i, IsNegativeCrossing i (N i)) (hN' : ∀ i, IsNegativeCrossing i (N' i))
    (w : List (Fin (n - 1) × Bool)) :
    Nonempty ((homotopyClass n).obj (braidFactorization U P N w) ≅
        (homotopyClass n).obj (braidFactorization U' P' N' w)) ∧
      ∀ (k : ℕ) (q t : ℤ) (ε : ZMod 2),
        Nonempty (BraidHomology U P N w k q t ε ≃ₗ[ℂ] BraidHomology U' P' N' w k q t ε) := by
  have h : Nonempty ((homotopyClass n).obj (braidFactorization U P N w) ≅
      (homotopyClass n).obj (braidFactorization U' P' N' w)) := by
    induction w with
    | nil => exact GeneratorsSanity.unit_unique hU hU'
    | cons a w ih =>
      obtain ⟨e⟩ := ih
      obtain ⟨f⟩ : Nonempty ((homotopyClass n).obj (if a.2 then P a.1 else N a.1) ≅
          (homotopyClass n).obj (if a.2 then P' a.1 else N' a.1)) := by
        cases a.2
        · exact GeneratorsSanity.negative_unique a.1 (hN a.1) (hN' a.1)
        · exact GeneratorsSanity.positive_unique a.1 (hP a.1) (hP' a.1)
      exact ⟨(convolution n).mapIso (f.prod e)⟩
  exact ⟨h, fun k q t ε => h.elim fun e => nonempty_closureHomology_of_iso e k q t ε⟩

/-! ### The empty set of strands -/

instance : IsEmpty (Root 0 2) := ⟨fun a => a.row.elim0⟩

/-- The constants on `𝒳_2` for no strand. -/
def pointUnit : MixedFactorization (configurationSpace 0 2) (potential 0) :=
  EquivariantFactorization.ofStrict (configurationSpace 0 2) _ (W := ℂ) 1
    (fun v => const_mem_regularMaps v) LinearMap.id (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => 0) (fun _ => Submodule.zero_mem _) (fun _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ _ => by simp) (fun z w => by simp [potential, Matrix.trace])

/-- For no strand the constants are the unit. -/
theorem isUnitFactorization_point : IsUnitFactorization pointUnit := by
  have hA : ∀ A : Finset (Root 0 2), A = ∅ := fun A => A.eq_empty_of_forall_notMem fun a _ =>
    isEmptyElim a
  refine ⟨(Module.Basis.singleton (Finset (Root 0 2)) ℂ :), fun s A => ?_, fun A => ?_,
    fun z A A' h => ?_, fun T hT => absurd (hA T) hT⟩
  · obtain rfl := hA A
    simp [pointUnit, EquivariantFactorization.ofStrict, unitBottom, lowerCount]
    exact (one_smul ℂ _).symm
  · obtain rfl := hA A
    simp [pointUnit, EquivariantFactorization.ofStrict, lowerCount]
    exact (one_smul ℂ _).symm
  · obtain rfl := hA A
    exact absurd h (Nat.not_lt_zero _)

/-- The constants on `𝒳_2` for no strand, twisted by the character `λ^(-j)`. -/
def scaledPoint (j : ℕ) : MixedFactorization (configurationSpace 0 2) (potential 0) :=
  EquivariantFactorization.ofStrict (configurationSpace 0 2) _ (W := ℂ)
    { toFun := fun h => ((h.2.2.1 : ℂ)⁻¹ ^ j) • LinearMap.id
      map_one' := by simp [Module.End.one_eq_id]
      map_mul' := fun g h => LinearMap.ext fun v => by simp [mul_pow]; ring }
    (fun v => smul_vec_mem_regularMaps
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Or.inr (by simp)) :
        (fun h : EquivGroup (GL (Fin 0) ℂ) 0 2 => (h.2.2.1 : ℂ)⁻¹) ∈
          equivGroupRing (regularFunctions (Fin 0) ℂ) 0 2) j) v)
    LinearMap.id (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => 0) (fun _ => Submodule.zero_mem _) (fun _ _ => by simp) (fun _ _ _ => by simp)
    (fun a _ _ _ => isEmptyElim a) (fun z w => by simp [potential, Matrix.trace])

theorem scaledPoint_zero : scaledPoint 0 = pointUnit := by
  unfold scaledPoint pointUnit EquivariantFactorization.ofStrict
  congr 1
  exact MonoidHom.ext fun h => by simp [Module.End.one_eq_id]

/-- The twist by `λ^(-j)` moves the class of no strand to the degree `q^j`. -/
theorem homology_scaledPoint (j : ℕ) :
    ∀ P N : Fin (0 - 1) → MixedFactorization (configurationSpace 0 2) (potential 0),
      Nontrivial (BraidHomology (scaledPoint j) P N [] 0 j 0 0) := by
  intro P N
  let Q := invariantComplex (restrictToClosureObj (scaledPoint j))
  let one : invariantSections (restrictToClosureObj (scaledPoint j)) :=
    ⟨fun _ _ => (1 : ℂ), fun _ => const_mem_regularMaps (1 : ℂ), fun t => funext fun T => by
      obtain rfl : T = ∅ := T.eq_empty_of_forall_notMem fun a _ => isEmptyElim a
      funext z
      show ((monomialWeight Unit (∅ : Finset (Root 0 1)) _ : ℂˣ) : ℂ) •
        ((closureCharacter 0 _ : ℂ) • ((_ : ℂ)⁻¹ ^ j • (1 : ℂ))) = (1 : ℂ)
      simp [closureCharacter, lowerCount, closureHom, strongIncl]⟩
  have hfix : ∀ h, Q.rep h one = ((h.2.2.1 : ℂ)⁻¹ ^ j) • one := fun h => Subtype.ext (funext fun T => by
    obtain rfl : T = ∅ := T.eq_empty_of_forall_notMem fun a _ => isEmptyElim a
    funext z
    show ((monomialWeight Unit (∅ : Finset (Root 0 1)) _ : ℂˣ) : ℂ) •
      ((closureCharacter 0 _ : ℂ) • ((_ : ℂ)⁻¹ ^ j • (1 : ℂ))) = _
    simp [closureCharacter, lowerCount, one, closureHom, strongIncl, scalingStrong]
    exact (mul_one _).symm)
  have hsign : Q.sign one = one := Subtype.ext (funext fun T => by
    obtain rfl : T = ∅ := T.eq_empty_of_forall_notMem fun a _ => isEmptyElim a
    funext z
    show (-1 : ℂ) ^ (∅ : Finset (Root 0 1)).card • ((-1 : ℂ) ^ lowerCount 0 • (1 : ℂ)) = (1 : ℂ)
    simp [lowerCount])
  have hdiff : (elementPullback (restrictToClosureObj (scaledPoint j))).diff = 0 := by
    show (forgetElement 0).comap (mergeForms _ (scaledPoint j).diff) = 0
    rw [show (scaledPoint j).diff = 0 from funext fun T => funext fun z => LinearMap.ext fun w => by
      by_cases hT : T = ∅ <;> simp [scaledPoint, EquivariantFactorization.ofStrict, Forms.single, hT] <;> rfl,
      map_zero]
    exact funext fun T => funext fun z => by
      simp only [BorelSpace.Morphism.comap, Forms.comap]
      simp [Forms.single]
      split_ifs <;> rfl
  have hzero : ∀ y, Q.differential y = 0 := fun y => Subtype.ext (by
    show (elementPullback (restrictToClosureObj (scaledPoint j))).total y.1 = 0
    rw [EquivariantFactorization.total, BorelSpace.totalOp, hdiff, BorelSpace.zero_act, add_zero,
      BorelSpace.ce, BorelSpace.ceOn]
    exact Finset.sum_eq_zero fun a _ => isEmptyElim a)
  let x : ⋀[ℂ]^0 (Module.Dual ℂ (Fin 0 → ℂ)) :=
    exteriorPower.ιMulti ℂ 0 (fun i => i.elim0)
  have hx : ∀ h, exteriorDualRep 0 0 h x = x := fun h => by
    show exteriorPower.map 0 _ (exteriorPower.ιMulti ℂ 0 _) = _
    rw [exteriorPower.map_apply_ιMulti]
    exact congrArg _ (funext fun i => i.elim0)
  let z₀ : (closureSpace 0).Point :=
    ⟨1, (⟨0, 0, 0, fun i => i.elim0, fun i => i.elim0⟩, ⟨0, fun i => i.elim0⟩)⟩
  have hne : (one : Q.carrier) ⊗ₜ[ℂ] x ≠ 0 := fun h => by
    let e := exteriorPower.zeroEquiv ℂ (Module.Dual ℂ (Fin 0 → ℂ))
    have h1 := congrArg (TensorProduct.lift (LinearMap.mk₂ ℂ
      (fun (m : invariantSections (restrictToClosureObj (scaledPoint j)))
        (v : ⋀[ℂ]^0 (Module.Dual ℂ (Fin 0 → ℂ))) => (show ℂ from m.1 ∅ z₀) * e v)
      (fun m m' v => add_mul _ _ _) (fun c m v => mul_assoc _ _ _)
      (fun m v v' => by rw [map_add]; exact mul_add _ _ _)
      (fun c m v => by rw [map_smul]; exact mul_left_comm _ _ _))) h
    rw [map_zero] at h1
    have h2 : e x = 1 := exteriorPower.zeroEquiv_ιMulti _
    have h3 : (1 : ℂ) * e x = 0 := h1
    rw [h2, one_mul] at h3
    exact one_ne_zero h3
  have hd : ∀ y, (Q.tensorExteriorDual 0).differential y = 0 := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul m v => exact (TensorProduct.AlgebraTensorModule.map_tmul _ _ _ _).trans ((congrArg (· ⊗ₜ[ℂ] _) (hzero m)).trans (TensorProduct.zero_tmul _ _))
    | add a b ha hb => exact (map_add _ _ _).trans (by rw [ha, hb, add_zero])
  refine class_survives _ ((one : Q.carrier) ⊗ₜ[ℂ] x) (j : ℤ) 0 0 hne ?_ (hd _) (fun h => ?_)
    fun y e => hne ((e.symm.trans (hd y)))
  · refine (TensorProduct.AlgebraTensorModule.map_tmul _ _ _ _).trans ?_
    show Q.sign one ⊗ₜ[ℂ] x = _
    rw [hsign]
    simp
    exact (one_smul ℂ _).symm
  · refine (TensorProduct.map_tmul _ _ _ _).trans ?_
    show Q.rep h one ⊗ₜ[ℂ] exteriorDualRep 0 0 h x = _
    rw [hfix, hx]
    exact (TensorProduct.smul_tmul' _ _ _).symm.trans
      (congrArg (fun c : ℂ => c • ((one : Q.carrier) ⊗ₜ[ℂ] x)) (by simp))

/-- The unit of no strand has a class of degree zero. -/
theorem homology_point :
    ∀ P N : Fin (0 - 1) → MixedFactorization (configurationSpace 0 2) (potential 0),
      Nontrivial (BraidHomology pointUnit P N [] 0 0 0 0) := fun P N =>
  scaledPoint_zero ▸ homology_scaledPoint 0 P N

/-! ### The unknot on one strand -/

/-- The unknot on one strand has the class of the coordinate of `X` in degree `q^(-2)`. -/
theorem homology_unknot :
    ∀ P N : Fin (1 - 1) → MixedFactorization (configurationSpace 1 2) (potential 1),
      Nontrivial (BraidHomology ClosureFunctorSanity.unitObj P N [] 0 (-2) 0 0) := by
  intro P N
  obtain ⟨e⟩ := ClosureFunctorSanity.unit_hypercohomology (-2) 0 0
  exact e.toEquiv.nontrivial_congr.2 coordinate_class

/-- The unknot on one strand has no homology for `t` non-zero, odd parity, odd or positive `q`. -/
theorem homology_unknot_vanishes :
    ∀ (P N : Fin (1 - 1) → MixedFactorization (configurationSpace 1 2) (potential 1))
      (q t : ℤ) (ε : ZMod 2), (t ≠ 0 ∨ ε = 1 ∨ Odd q ∨ 0 < q) →
      Subsingleton (BraidHomology ClosureFunctorSanity.unitObj P N [] 0 q t ε) := by
  intro P N q t ε h
  obtain ⟨e⟩ := ClosureFunctorSanity.unit_hypercohomology q t ε
  exact e.toEquiv.subsingleton_congr.2 (structureSheaf_degrees h)

end OblomkovRozansky.BraidFactorizationSanity

end
