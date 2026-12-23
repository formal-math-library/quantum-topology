import Canon.Lemmas.Braid.Dehornoy.SigmaWord
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.ClosureBridge
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.ComplementaryPowers
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.CrossingExchange
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.FewStrands
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.TwoStrandTwists
import Canon.Lemmas.OblomkovRozansky.TraceInvariance
import Canon.Lemmas.StatementNotions.OblomkovRozansky.FactorizationRelations
import Canon.Lemmas.StatementNotions.OblomkovRozansky.Markov.KinkHomology
import Canon.OblomkovRozansky.BraidComplex
import Canon.OblomkovRozansky.BraidComplex.Word.Sanity
import Canon.OblomkovRozansky.BraidFactorization.Sanity
import Canon.OblomkovRozansky.ClosureFunctor.Sanity
import Canon.OblomkovRozansky.FreeHilbertBundle.Sanity
import Canon.OblomkovRozansky.FreeHilbertCohomology.Sanity
import Canon.OblomkovRozansky.Generators.Sanity
import Canon.OblomkovRozansky.SheafFunctor

/-!
# Tests of the complex of a braid

* The complex of a braid is, up to isomorphism, the closure of every word of the braid, and the
  pullback of the Knörrer reduction of the word along the closure map; the one of the braid on one
  strand is the structure sheaf.
* Conjugate braids have the same homology.
* On two strands the complex of the trivial braid is the Koszul complex of the commutator of `X` and
  `Y`, that of `σ` is the one of the difference of the eigenvalues of `X`, and that of `σ⁻¹` is its
  product with the determinant of the bundle: the effect of an inverse full twist.  These are the
  values of p.8.
* The bundle of the exterior powers has the fibres dual to those of `V`, on which the scalars of
  `T_sc` act by the inverse powers.  The homology vanishes for `k` above the number of strands.
* The braid on one strand has the powers of the coordinate of `X` in two exterior degrees, with
  nothing in `t ≠ 0`, odd parity, or odd or positive degree `q`.
* The braid `σ_1^{±1} ⋯ σ_m^{±1}` of `m + 1` strands, whose closure is the torus knot
  `T(m + 1, ±1)`, has all its homology: one line in each degree of two exterior powers, `0` and `1`
  for the positive sign and `m` and `m + 1` for the negative one, and nothing else.  So a positive
  kink keeps the exterior degree and a negative one raises it by one, as p.18 displays it.
* For the exterior powers of the bundle with fibre `V` and the complex times `det ℬ` it is the
  positive kink that raises the degree.
* An inverse full twist of two strands multiplies the complex of a braid by `det ℬ`, as far as the
  homology sees it.  So the trefoil `σ³` has one line in the highest exterior degree and the trefoil
  `σ⁻³` one in the lowest.  By the skein relation of p.22 it would be the other way round: there the
  positive trefoil has the polynomial `a⁻² (q² + q⁻²) - a⁻⁴`, with one term in the lowest power of
  `a`, and the negative one `a² (q² + q⁻²) - a⁴`, with one term in the highest.
* The trivial braid of every rank has a class in exterior degree zero.  So on two strands the
  complexes of `σ`, `σ⁻¹` and `1` are three different objects of the derived category, and no
  braid with a negative kink at the end has the complex of the trivial braid.
* The crossings of neighbouring strands do not commute: the order of the letters matters.
* Without the line of the unit the homology is no invariant of the closure: for `σ` it has classes
  in the exterior degrees zero and two, and for the braid on one strand none in degree two.
-/

noncomputable section

open CategoryTheory MatrixFactorization Braid
open FurtherTheory FurtherTheory.ComplementaryPowers FurtherTheory.CrossingTwist
open FurtherTheory.FewStrands FurtherTheory.TwoStrands
open scoped TensorProduct

namespace OblomkovRozansky.BraidComplexSanity

variable {n : ℕ}

/-- The complex of a braid is given by the restriction to the closure of the product of the letters
of any word of the braid. -/
theorem braidComplex_closure (w : List (Fin (n - 1) × Bool)) :
    Nonempty ((stableQuasiIsos n).Q.obj (braidComplex (BraidGroup.mk n (FreeGroup.mk w))) ≅
      (stableQuasiIsos n).Q.obj (closureComplex (wordFactorization w))) :=
  nonempty_closure_word (W := wordFactorization) rfl (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ => rfl) (exists_braidWord (BraidGroup.mk n (FreeGroup.mk w))).choose_spec

/-- The chosen word does not matter: the complex of a braid is, up to isomorphism, the closure of
every word of the braid. -/
theorem braidComplex_any_word (w : List (Fin (n - 1) × Bool)) :
    Nonempty ((stableQuasiIsos n).Q.obj (braidComplex (BraidGroup.mk n (FreeGroup.mk w))) ≅
      (closureFunctor n).obj ((homotopyClass n).obj (wordFactorization w))) :=
  (braidComplex_closure w).elim fun e => (closureFunctor_obj _).map (e ≪≫ ·.symm)

/-- The homology of a braid is computed by any of its words, with any unit and crossings. -/
theorem homology_of_word
    {U : MixedFactorization (configurationSpace n 2) (potential n)}
    {P N : Fin (n - 1) → MixedFactorization (configurationSpace n 2) (potential n)}
    (hU : IsUnitFactorization U) (hP : ∀ i, IsPositiveCrossing i (P i))
    (hN : ∀ i, IsNegativeCrossing i (N i)) (w : List (Fin (n - 1) × Bool)) (k : ℕ) (q t : ℤ)
    (ε : ZMod 2) :
    Nonempty (braidHypercohomology (BraidGroup.mk n (FreeGroup.mk w)) k q t ε ≃ₗ[ℂ]
      BraidHomology U P N w k q t ε) := by
  obtain ⟨e⟩ := braidComplex_closure w
  obtain ⟨f⟩ := WordFactorizationSanity.word_eq_braidFactorization hU hP hN w
  obtain ⟨f⟩ := nonempty_closureComplex_iso f
  exact nonempty_hypercohomology_of_iso (e ≪≫ f) k q t ε

/-- So it is the pullback along the closure map `(X, Y, v) ↦ (X, 1, Y)` of the Knörrer reduction `Ψ`
of the product of the letters of any word.  Here `Ψ` is inverse to the functor `Φ` of p.50 with the
push-forward of p.44, so it carries the line of the unit. -/
theorem braidComplex_pullback (w : List (Fin (n - 1) × Bool)) :
    Nonempty ((stableQuasiIsos n).Q.obj (braidComplex (BraidGroup.mk n (FreeGroup.mk w))) ≅
      (FurtherTheory.sheafFunctor n).obj ((homotopyClass n).obj (wordFactorization w))) := by
  obtain ⟨e⟩ := braidComplex_closure w
  obtain ⟨f⟩ := FurtherTheory.nonempty_closure_iso (wordFactorization w)
  exact ⟨e ≪≫ ((stableQuasiIsos n).Q.mapIso f).symm⟩

/-- Conjugate braids have the same homology, degree by degree. -/
theorem homology_conjugate (β γ : BraidGroup n) (k : ℕ) (hk : k ≤ n) (q t : ℤ) (ε : ZMod 2) :
    Nonempty (braidHypercohomology β k q t ε ≃ₗ[ℂ]
      braidHypercohomology (γ * β * γ⁻¹) k q t ε) := by
  obtain ⟨w, rfl⟩ := exists_braidWord β
  obtain ⟨w', hw'⟩ := exists_braidWord (γ * BraidGroup.mk n (FreeGroup.mk w) * γ⁻¹)
  have hU := isUnitFactorization_unitMatrixFactorization n
  have hP := isPositiveCrossing_positiveCrossingFactorization (n := n)
  have hN := isNegativeCrossing_negativeCrossingFactorization (n := n)
  obtain ⟨-, -, -, -, happ, hwd⟩ := braidFactorization_relations hU hP hN
  obtain ⟨hiso, -⟩ :=
    braidHomology_conj_of_multiplicative happ (fun v v' h => (hwd v v' h).1) rfl hw'
  obtain ⟨a⟩ := homology_of_word hU hP hN w k q t ε
  obtain ⟨b⟩ := hiso k hk q t ε
  obtain ⟨c⟩ := homology_of_word hU hP hN w' k q t ε
  rw [← hw']
  exact ⟨(a.trans b).trans c.symm⟩

/-- A generator has the homology of the closure of its crossing. -/
theorem homology_generator (i : Fin (n - 1)) (k : ℕ) (q t : ℤ) (ε : ZMod 2) :
    Nonempty (braidHypercohomology (BraidGroup.σ i) k q t ε ≃ₗ[ℂ]
      ((closureComplex (positiveCrossingFactorization i)).tensorExteriorDual k).Hypercohomology
        q t ε) := by
  obtain ⟨e⟩ := braidComplex_closure [(i, true)]
  exact nonempty_hypercohomology_of_iso e k q t ε

/-- The inverse of a generator has the homology of the closure of its negative crossing. -/
theorem homology_inverse_generator (i : Fin (n - 1)) (k : ℕ) (q t : ℤ) (ε : ZMod 2) :
    Nonempty (braidHypercohomology (BraidGroup.σ i)⁻¹ k q t ε ≃ₗ[ℂ]
      ((closureComplex (negativeCrossingFactorization i)).tensorExteriorDual k).Hypercohomology
        q t ε) := by
  obtain ⟨e⟩ := braidComplex_closure [(i, false)]
  exact nonempty_hypercohomology_of_iso e k q t ε

/-- The complex of the braid on one strand is the structure sheaf. -/
theorem braidComplex_one_strand :
    Nonempty ((stableQuasiIsos 1).Q.obj (braidComplex (1 : BraidGroup 1)) ≅
      (stableQuasiIsos 1).Q.obj (FreeHilbertComplexSanity.structureSheaf 1)) := by
  obtain ⟨d⟩ := braidComplex_any_word ([] : List (Fin (1 - 1) × Bool))
  obtain ⟨e⟩ := GeneratorsSanity.unit_unique (isUnitFactorization_unitMatrixFactorization 1)
    ClosureFunctorSanity.isUnit_unitObj
  obtain ⟨f⟩ := ClosureFunctorSanity.unit_to_structureSheaf
  rw [← map_one (BraidGroup.mk 1)]
  exact ⟨d ≪≫ (closureFunctor 1).mapIso e ≪≫ f⟩

/-- The homology is that of the product of the letters of any word, with the exterior powers of the
bundle, on the framed points with `g₁ = g₂ = 1` and `Y₁ = Y₂`, where `X` is any matrix. -/
theorem homology_on_diagonal_section (w : List (Fin (n - 1) × Bool)) (k : ℕ) (q t : ℤ)
    (ε : ZMod 2) :
    Nonempty (braidHypercohomology (BraidGroup.mk n (FreeGroup.mk w)) k q t ε ≃ₗ[ℂ]
      ((gaugeObj (exteriorTwist k (wordFactorization w)) isNarrowClosed_univ
        isWideClosed_empty).cechModule (diagonalCover n)).Homology Finset.univ
          (cochainDegree n 1 q t ε)) := by
  obtain ⟨e⟩ := braidComplex_closure w
  obtain ⟨a⟩ := nonempty_hypercohomology_of_iso e k q t ε
  obtain ⟨b⟩ := ClosureFunctorSanity.closure_on_diagonal_section (wordFactorization w) k q t ε
  exact ⟨a.trans b⟩

/-- On two strands an inverse full twist of `σ` multiplies the complex by the determinant of the
dual of the tautological bundle. -/
theorem full_twist :
    Nonempty ((stableQuasiIsos 2).Q.obj (braidComplex (BraidGroup.σ (n := 2) (0 : Fin 1))⁻¹) ≅
      (stableQuasiIsos 2).Q.obj
        ((braidComplex (BraidGroup.σ (n := 2) (0 : Fin 1))).tensorExteriorDual 2)) := by
  obtain ⟨a⟩ := braidComplex_closure (n := 2) [((0 : Fin 1), false)]
  obtain ⟨b⟩ := braidComplex_closure (n := 2) [((0 : Fin 1), true)]
  obtain ⟨t⟩ := nonempty_full_twist b
  exact ⟨a ≪≫ t.symm⟩

/-- The complex of the trivial braid on two strands is the Koszul complex of the commutator of `X`
and `Y`. -/
theorem trivial_koszul : Nonempty ((stableQuasiIsos 2).Q.obj (braidComplex (1 : BraidGroup 2)) ≅
    (stableQuasiIsos 2).Q.obj commutatorComplex) := by
  obtain ⟨a⟩ := braidComplex_closure (n := 2) []
  obtain ⟨b⟩ := nonempty_closure_unit
  rw [← map_one (BraidGroup.mk 2)]
  exact ⟨a ≪≫ b⟩

/-- The complex of `σ` on two strands is the Koszul complex of the difference of the eigenvalues
of `X`.  Up to translations of `X` by scalars this cuts out the punctual Hilbert scheme. -/
theorem generator_koszul :
    Nonempty ((stableQuasiIsos 2).Q.obj (braidComplex (BraidGroup.σ (n := 2) (0 : Fin 1))) ≅
      (stableQuasiIsos 2).Q.obj (eigenvalueComplex 0)) := by
  obtain ⟨a⟩ := braidComplex_closure (n := 2) [((0 : Fin 1), true)]
  obtain ⟨b⟩ := nonempty_closure_positiveCrossing
  exact ⟨a ≪≫ b⟩

/-- The complex of `σ⁻¹` is the same one times `det ℬ`. -/
theorem inverse_generator_koszul :
    Nonempty ((stableQuasiIsos 2).Q.obj (braidComplex (BraidGroup.σ (n := 2) (0 : Fin 1))⁻¹) ≅
      (stableQuasiIsos 2).Q.obj
        ((eigenvalueComplex 0).tensorExteriorDual 2)) := by
  obtain ⟨a⟩ := braidComplex_closure (n := 2) [((0 : Fin 1), false)]
  obtain ⟨b⟩ := nonempty_closure_positiveCrossing
  obtain ⟨t⟩ := nonempty_full_twist b.symm
  exact ⟨a ≪≫ t.symm⟩

/-- The values of p.8 for the torus knots `T(2, 2 k + 1)`, here with `k = 0` and `k = -1`: the
Koszul complex times the `k`-th power of `det V`. -/
theorem torus_values :
    Nonempty ((stableQuasiIsos 2).Q.obj (braidComplex (BraidGroup.σ (n := 2) (0 : Fin 1))) ≅
        (stableQuasiIsos 2).Q.obj (eigenvalueComplex 0)) ∧
      Nonempty ((stableQuasiIsos 2).Q.obj (braidComplex (BraidGroup.σ (n := 2) (0 : Fin 1))⁻¹) ≅
        (stableQuasiIsos 2).Q.obj ((eigenvalueComplex 0).tensorExteriorDual 2)) :=
  ⟨generator_koszul, inverse_generator_koszul⟩

/-- The fibres of the bundle pair invariantly with the exterior powers of the fibre `V` of the
tautological bundle: the bundle is the dual one. -/
theorem bundle_dual_to_fibre (k : ℕ) (h : EquivGroup Unit n 1)
    (x : ⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ))) (y : ⋀[ℂ]^k (Fin n → ℂ)) :
    exteriorPower.pairingDual ℂ (Fin n → ℂ) k (exteriorDualRep n k h x)
        (exteriorPower.map k (tautologicalRep n h) y) =
      exteriorPower.pairingDual ℂ (Fin n → ℂ) k x y :=
  pairingDual_exteriorDualRep k h x y

/-- The scalar `2` of `T_sc` halves each covector, so it is not the action on the fibre `V`. -/
theorem bundle_scalar (k : ℕ) (x : ⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ))) :
    exteriorDualRep n k
        (FreeHilbertBundleSanity.element (1 : borelSubgroup n) (Units.mk0 2 two_ne_zero) 1) x =
      ((2 : ℂ)⁻¹) ^ k • x := by
  simpa using FreeHilbertBundleSanity.exteriorDualRep_scalar (n := n) (Units.mk0 2 two_ne_zero) 1 x

/-- There is no homology above the rank of the bundle. -/
theorem subsingleton_above_rank (P : PeriodicComplex n) {k : ℕ} (hk : n < k) (q t : ℤ)
    (ε : ZMod 2) : Subsingleton ((P.tensorExteriorDual k).Hypercohomology q t ε) := by
  have : Subsingleton (⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ))) :=
    Module.finrank_zero_iff.1 (by
      rw [exteriorPower.finrank_eq, Subspace.dual_finrank_eq, Module.finrank_fin_fun]
      exact Nat.choose_eq_zero_of_lt hk)
  have : Subsingleton (P.tensorExteriorDual k).carrier :=
    inferInstanceAs (Subsingleton (P.carrier ⊗[ℂ] _))
  exact BraidFactorizationSanity.subsingleton_hypercohomology _ q t ε

/-- There is no homology above the number of strands. -/
theorem homology_above_rank :
    ∀ (n : ℕ) (β : BraidGroup n) (k : ℕ), n < k → ∀ (q t : ℤ) (ε : ZMod 2),
      Subsingleton (braidHypercohomology β k q t ε) :=
  fun _ β _ => subsingleton_above_rank (braidComplex β)

/-- The closure of no strand has a class of degree zero. -/
theorem no_strand : Nontrivial (braidHypercohomology (1 : BraidGroup 0) 0 0 0 0) := by
  obtain ⟨f⟩ := homology_of_word (n := 0) BraidFactorizationSanity.isUnitFactorization_point
    (P := fun i => i.elim0) (N := fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) [] 0 0 0 0
  rw [← map_one (BraidGroup.mk 0)]
  exact @Equiv.nontrivial _ _ f.toEquiv
    (BraidFactorizationSanity.homology_point (fun i => i.elim0) (fun i => i.elim0))

/-! ### The unknot in all degrees -/

section Values

open FreeTriple

/-- The homology of the braid on one strand is that of the structure sheaf, for both exterior
powers: the dual of the tautological bundle is trivial, without a shift of degrees. -/
theorem unknot_structureSheaf {k : ℕ} (hk : k ≤ 1) (q t : ℤ) (ε : ZMod 2) :
    Nonempty (braidHypercohomology (1 : BraidGroup 1) k q t ε ≃ₗ[ℂ]
      (FreeHilbertComplexSanity.structureSheaf 1).Hypercohomology q t ε) := by
  obtain ⟨e⟩ := braidComplex_one_strand
  obtain ⟨a⟩ := nonempty_tensorRep_of_iso (exteriorDualRep 1 k) (isRationalRep_exteriorDualRep k) e
  interval_cases k
  · obtain ⟨i⟩ :=
      FreeHilbertBundleSanity.tensor_zero_iso (FreeHilbertComplexSanity.structureSheaf 1)
    exact nonempty_hypercohomology_iso (a ≪≫ (stableQuasiIsos 1).Q.mapIso i) q t ε
  · obtain ⟨b⟩ := nonempty_one_strand_bundle (FreeHilbertComplexSanity.structureSheaf 1)
    exact nonempty_hypercohomology_iso (a ≪≫ b) q t ε

/-- The unknot: in the exterior degrees `0` and `1` one line for each power of the coordinate of
`X`, of degree `q^(-2 j)`. -/
theorem unknot_line {k : ℕ} (hk : k ≤ 1) (j : ℕ) :
    Module.finrank ℂ (braidHypercohomology (1 : BraidGroup 1) k (-2 * (j : ℤ)) 0 0) = 1 := by
  obtain ⟨e⟩ := unknot_structureSheaf hk (-2 * (j : ℤ)) 0 0
  exact e.finrank_eq.trans (FreeHilbertCohomologySanity.structureSheaf_rank_one j)

/-- So the closure of one strand has the class of the coordinate of `X`. -/
theorem unknot : Nontrivial (braidHypercohomology (1 : BraidGroup 1) 0 (-2) 0 0) :=
  Module.nontrivial_of_finrank_eq_succ (R := ℂ) (n := 0) (unknot_line zero_le_one 1)

/-- The unknot has nothing in other degrees. -/
theorem unknot_other_degrees (k : ℕ) (q t : ℤ) (ε : ZMod 2)
    (h : 1 < k ∨ t ≠ 0 ∨ ε = 1 ∨ Odd q ∨ 0 < q) :
    Subsingleton (braidHypercohomology (1 : BraidGroup 1) k q t ε) := by
  rcases Nat.lt_or_ge 1 k with hk | hk
  · exact homology_above_rank 1 1 k hk q t ε
  obtain ⟨e⟩ := unknot_structureSheaf hk q t ε
  have : Subsingleton ((FreeHilbertComplexSanity.structureSheaf 1).Hypercohomology q t ε) :=
    FreeHilbertCohomologySanity.structureSheaf_degrees (h.resolve_left (by omega))
  exact e.toEquiv.subsingleton

/-! ### Kinks -/

variable {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool))

/-- A word of `m + 1` strands followed by the crossing of the sign `s` of the last two of `m + 2`
strands. -/
def kinkWord (s : Bool) : List (Fin (m + 1) × Bool) :=
  w.map (fun a => (⟨a.1, by omega⟩, a.2)) ++ [(⟨m, by omega⟩, s)]

/-- The braid of a word with a kink. -/
def kinkBraid (s : Bool) : BraidGroup (m + 1 + 1) :=
  BraidGroup.mk (m + 1 + 1) (FreeGroup.mk (kinkWord w s))

/-- A negative kink moves the homology one exterior degree up, with `q^(2 m + 3)` and odd parity. -/
theorem negative_kink (k : ℕ) (q t : ℤ) (ε : ZMod 2) :
    Nonempty (braidHypercohomology (kinkBraid w false) (k + 1) (q + (2 * m + 3)) t (ε + 1) ≃ₗ[ℂ]
      braidHypercohomology (BraidGroup.mk (m + 1) (FreeGroup.mk w)) k q t ε) := by
  have hU := isUnitFactorization_unitMatrixFactorization
  have hP := fun n => isPositiveCrossing_positiveCrossingFactorization (n := n)
  have hN := fun n => isNegativeCrossing_negativeCrossingFactorization (n := n)
  obtain ⟨a⟩ := homology_of_word (n := m + 1 + 1) (hU _) (hP _) (hN _) (kinkWord w false) (k + 1)
    (q + (2 * m + 3)) t (ε + 1)
  obtain ⟨b⟩ := (Markov.homology_negativeKink (hU _) (hP _) (hN _) (hU _) (hP _) (hN _) w).1 k q t ε
  rw [add_zero] at b
  obtain ⟨c⟩ := homology_of_word (hU _) (hP _) (hN _) w k q t ε
  exact ⟨(a.trans b).trans c.symm⟩

/-- After a negative kink nothing is left in exterior degree zero. -/
theorem negative_kink_zero (q t : ℤ) (ε : ZMod 2) :
    Subsingleton (braidHypercohomology (kinkBraid w false) 0 q t ε) := by
  have hU := isUnitFactorization_unitMatrixFactorization
  have hP := fun n => isPositiveCrossing_positiveCrossingFactorization (n := n)
  have hN := fun n => isNegativeCrossing_negativeCrossingFactorization (n := n)
  obtain ⟨a⟩ := homology_of_word (n := m + 1 + 1) (hU _) (hP _) (hN _) (kinkWord w false) 0 q t ε
  have : Subsingleton (BraidHomology (n := m + 1 + 1) (unitMatrixFactorization (m + 1 + 1))
      positiveCrossingFactorization negativeCrossingFactorization (kinkWord w false) 0 q t ε) :=
    (Markov.homology_negativeKink (hU _) (hP _) (hN _) (hU _) (hP _) (hN _) w).2 0
      zero_lt_one q t ε
  exact a.toEquiv.subsingleton

/-- A positive kink keeps the exterior degree and the parity, with `q^(2 m + 3) t`. -/
theorem positive_kink (k : ℕ) (q t : ℤ) (ε : ZMod 2) :
    Nonempty (braidHypercohomology (kinkBraid w true) k (q + (2 * m + 3)) (t + 1) ε ≃ₗ[ℂ]
      braidHypercohomology (BraidGroup.mk (m + 1) (FreeGroup.mk w)) k q t ε) := by
  have hU := isUnitFactorization_unitMatrixFactorization
  have hP := fun n => isPositiveCrossing_positiveCrossingFactorization (n := n)
  have hN := fun n => isNegativeCrossing_negativeCrossingFactorization (n := n)
  obtain ⟨a⟩ := homology_of_word (n := m + 1 + 1) (hU _) (hP _) (hN _) (kinkWord w true) k
    (q + (2 * m + 3)) (t + 1) ε
  obtain ⟨b⟩ := Markov.homology_positiveKink (hU _) (hP _) (hN _) (hU _) (hP _) (hN _) w k q t ε
  rw [add_zero, add_zero] at b
  obtain ⟨c⟩ := homology_of_word (hU _) (hP _) (hN _) w k q t ε
  exact ⟨(a.trans b).trans c.symm⟩

/-- This is the display of p.18, up to the degrees: a positive kink keeps the exterior degree, and a
negative one raises it by one. -/
theorem markov_display :
    (∀ (k : ℕ) (q t : ℤ) (ε : ZMod 2), Nonempty
      (braidHypercohomology (kinkBraid w true) k (q + (2 * m + 3)) (t + 1) ε ≃ₗ[ℂ]
        braidHypercohomology (BraidGroup.mk (m + 1) (FreeGroup.mk w)) k q t ε)) ∧
    (∀ (k : ℕ) (q t : ℤ) (ε : ZMod 2), Nonempty
      (braidHypercohomology (kinkBraid w false) (k + 1) (q + (2 * m + 3)) t (ε + 1) ≃ₗ[ℂ]
        braidHypercohomology (BraidGroup.mk (m + 1) (FreeGroup.mk w)) k q t ε)) ∧
    ∀ (q t : ℤ) (ε : ZMod 2), Subsingleton (braidHypercohomology (kinkBraid w false) 0 q t ε) :=
  ⟨positive_kink w, negative_kink w, negative_kink_zero w⟩

/-! ### The two readings of the bundle -/

/-- The homology with the exterior powers of the bundle with fibre `V` itself, of the complex times
the determinant of the dual bundle. -/
def fibreHomology (β : BraidGroup n) (k : ℕ) (q t : ℤ) (ε : ZMod 2) : ModuleCat ℂ :=
  ModuleCat.of ℂ ((((braidComplex β).tensorExteriorDual n).tensorRep (fibrePowerRep n k)
    (isRationalRep_fibrePowerRep n k)).Hypercohomology q t ε)

/-- It is the homology in the complementary exterior degree. -/
theorem fibreHomology_complement (β : BraidGroup n) {k l : ℕ} (h : k + l = n) (q t : ℤ)
    (ε : ZMod 2) :
    Nonempty (fibreHomology β k q t ε ≃ₗ[ℂ] braidHypercohomology β l q t ε) := by
  obtain ⟨i⟩ := nonempty_complement_iso (braidComplex β) h
  exact nonempty_hypercohomology_iso ((stableQuasiIsos n).Q.mapIso i) q t ε

/-- It vanishes above the number of strands. -/
theorem fibreHomology_above_rank (β : BraidGroup n) {k : ℕ} (h : n < k) (q t : ℤ) (ε : ZMod 2) :
    Subsingleton (fibreHomology β k q t ε) := by
  have : Subsingleton (⋀[ℂ]^k (Fin n → ℂ)) := Module.finrank_zero_iff.1 (by
    rw [exteriorPower.finrank_eq, Module.finrank_fin_fun]
    exact Nat.choose_eq_zero_of_lt h)
  have : Subsingleton (((braidComplex β).tensorExteriorDual n).tensorRep (fibrePowerRep n k)
      (isRationalRep_fibrePowerRep n k)).carrier :=
    inferInstanceAs (Subsingleton (((braidComplex β).tensorExteriorDual n).carrier ⊗[ℂ] _))
  exact BraidFactorizationSanity.subsingleton_hypercohomology _ q t ε

/-- So the display of p.18 does not hold for the bundle with fibre `V`, which the proof there names:
a negative kink keeps the exterior degree and a positive one raises it by one. -/
theorem fibreHomology_kink :
    (∀ (k : ℕ) (q t : ℤ) (ε : ZMod 2), Nonempty
      (fibreHomology (kinkBraid w false) k (q + (2 * m + 3)) t (ε + 1) ≃ₗ[ℂ]
        fibreHomology (BraidGroup.mk (m + 1) (FreeGroup.mk w)) k q t ε)) ∧
    (∀ (k : ℕ) (q t : ℤ) (ε : ZMod 2), Nonempty
      (fibreHomology (kinkBraid w true) (k + 1) (q + (2 * m + 3)) (t + 1) ε ≃ₗ[ℂ]
        fibreHomology (BraidGroup.mk (m + 1) (FreeGroup.mk w)) k q t ε)) ∧
    ∀ (q t : ℤ) (ε : ZMod 2), Subsingleton (fibreHomology (kinkBraid w true) 0 q t ε) := by
  refine ⟨fun k q t ε => ?_, fun k q t ε => ?_, fun q t ε => ?_⟩
  · rcases Nat.lt_or_ge (m + 1) k with hk | hk
    · have := fibreHomology_above_rank (BraidGroup.mk (m + 1) (FreeGroup.mk w)) hk q t ε
      have : Subsingleton (fibreHomology (kinkBraid w false) k (q + (2 * m + 3)) t (ε + 1)) := by
        rcases Nat.lt_or_ge (m + 1 + 1) k with hk' | hk'
        · exact fibreHomology_above_rank _ hk' _ _ _
        · obtain ⟨a⟩ := fibreHomology_complement (kinkBraid w false) (k := k) (l := 0) (by omega)
            (q + (2 * m + 3)) t (ε + 1)
          have := negative_kink_zero w (q + (2 * m + 3)) t (ε + 1)
          exact a.toEquiv.subsingleton
      exact ⟨0⟩
    · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hk
      obtain ⟨a⟩ := fibreHomology_complement (kinkBraid w false) (k := k) (l := l + 1) (by omega)
        (q + (2 * m + 3)) t (ε + 1)
      obtain ⟨b⟩ := negative_kink w l q t ε
      obtain ⟨c⟩ := fibreHomology_complement (BraidGroup.mk (m + 1) (FreeGroup.mk w)) hl.symm q t ε
      exact ⟨(a.trans b).trans c.symm⟩
  · rcases Nat.lt_or_ge (m + 1) k with hk | hk
    · have := fibreHomology_above_rank (BraidGroup.mk (m + 1) (FreeGroup.mk w)) hk q t ε
      have := fibreHomology_above_rank (kinkBraid w true) (Nat.succ_lt_succ hk)
        (q + (2 * m + 3)) (t + 1) ε
      exact ⟨0⟩
    · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hk
      obtain ⟨a⟩ := fibreHomology_complement (kinkBraid w true) (k := k + 1) (l := l) (by omega)
        (q + (2 * m + 3)) (t + 1) ε
      obtain ⟨b⟩ := positive_kink w l q t ε
      obtain ⟨c⟩ := fibreHomology_complement (BraidGroup.mk (m + 1) (FreeGroup.mk w)) hl.symm q t ε
      exact ⟨(a.trans b).trans c.symm⟩
  · obtain ⟨a⟩ := fibreHomology_complement (kinkBraid w true) (zero_add _) q t ε
    obtain ⟨b⟩ := positive_kink w (m + 1 + 1) (q - (2 * m + 3)) (t - 1) ε
    rw [sub_add_cancel, sub_add_cancel] at b
    have := homology_above_rank _ (BraidGroup.mk (m + 1) (FreeGroup.mk w)) (m + 1 + 1)
      (Nat.lt_succ_self _) (q - (2 * m + 3)) (t - 1) ε
    exact (a.trans b).toEquiv.subsingleton

/-! ### The torus knots with one full strand -/

/-- The word `σ_1^{±1} ⋯ σ_m^{±1}` on `m + 1` strands. -/
def torusWord (s : Bool) : (m : ℕ) → List (Fin (m + 1 - 1) × Bool)
  | 0 => []
  | m + 1 => kinkWord (torusWord s m) s

/-- The braid of `T(m + 1, ±1)`. -/
def torusBraid (s : Bool) (m : ℕ) : BraidGroup (m + 1) :=
  BraidGroup.mk (m + 1) (FreeGroup.mk (torusWord s m))

/-- Equal braids and equal degrees have the same piece. -/
theorem nonempty_of_eq {β β' : BraidGroup n} {k k' : ℕ} {q q' t t' : ℤ} {ε ε' : ZMod 2}
    (hβ : β' = β) (hk : k' = k) (hq : q' = q) (ht : t' = t) (hε : ε' = ε) :
    Nonempty (braidHypercohomology β' k' q' t' ε' ≃ₗ[ℂ] braidHypercohomology β k q t ε) := by
  subst hβ hk hq ht hε
  exact ⟨LinearEquiv.refl ℂ _⟩

theorem torusBraid_zero (s : Bool) : torusBraid s 0 = 1 := map_one (BraidGroup.mk 1)

theorem torusBraid_one (s : Bool) :
    torusBraid s 1 = if s then BraidGroup.σ (0 : Fin 1) else (BraidGroup.σ (0 : Fin 1))⁻¹ := by
  cases s <;> rfl

theorem torusBraid_succ (s : Bool) (m : ℕ) :
    torusBraid s (m + 1) = kinkBraid (torusWord s m) s := rfl

/-- `T(m + 1, -1)`: the unknot in the exterior degrees from `m` on. -/
theorem negative_torus (m : ℕ) (k : ℕ) (q t : ℤ) (ε : ZMod 2) :
    Nonempty (braidHypercohomology (torusBraid false m) (k + m) (q + m * (m + 2)) t (ε + m) ≃ₗ[ℂ]
      braidHypercohomology (1 : BraidGroup 1) k q t ε) := by
  induction m with
  | zero => exact nonempty_of_eq (torusBraid_zero false) rfl (by simp) rfl (by simp)
  | succ m ih =>
    obtain ⟨a⟩ := negative_kink (torusWord false m) (k + m) (q + m * (m + 2)) t (ε + m)
    obtain ⟨b⟩ := ih
    have hq : q + ((m + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) + 2) = q + m * (m + 2) + (2 * m + 3) := by
      push_cast; ring
    have hε : ε + ((m + 1 : ℕ) : ZMod 2) = ε + m + 1 := by push_cast; ring
    obtain ⟨c⟩ := nonempty_of_eq (torusBraid_succ false m) (add_assoc k m 1).symm hq (Eq.refl t) hε
    exact ⟨c.trans (a.trans b)⟩

/-- `T(m + 1, -1)` has nothing in the exterior degrees below `m`. -/
theorem negative_torus_below :
    ∀ (m k : ℕ), k < m → ∀ (q t : ℤ) (ε : ZMod 2),
      Subsingleton (braidHypercohomology (torusBraid false m) k q t ε)
  | 0, k, h => absurd h (Nat.not_lt_zero k)
  | m + 1, 0, _ => negative_kink_zero (torusWord false m)
  | m + 1, k + 1, h => fun q t ε => by
    obtain ⟨a⟩ := negative_kink (torusWord false m) k (q - (2 * m + 3)) t (ε - 1)
    rw [sub_add_cancel, sub_add_cancel] at a
    have : Subsingleton (braidHypercohomology
        (BraidGroup.mk (m + 1) (FreeGroup.mk (torusWord false m))) k (q - (2 * m + 3)) t (ε - 1)) :=
      negative_torus_below m k (Nat.succ_lt_succ_iff.1 h) _ _ _
    exact a.toEquiv.subsingleton

/-- `T(m + 1, 1)`: the unknot in the exterior degrees from `0` on. -/
theorem positive_torus (m : ℕ) (k : ℕ) (q t : ℤ) (ε : ZMod 2) :
    Nonempty (braidHypercohomology (torusBraid true m) k (q + m * (m + 2)) (t + m) ε ≃ₗ[ℂ]
      braidHypercohomology (1 : BraidGroup 1) k q t ε) := by
  induction m with
  | zero => exact nonempty_of_eq (torusBraid_zero true) rfl (by simp) (by simp) rfl
  | succ m ih =>
    obtain ⟨a⟩ := positive_kink (torusWord true m) k (q + m * (m + 2)) (t + m) ε
    obtain ⟨b⟩ := ih
    have hq : q + ((m + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) + 2) = q + m * (m + 2) + (2 * m + 3) := by
      push_cast; ring
    have ht : t + ((m + 1 : ℕ) : ℤ) = t + m + 1 := by push_cast; ring
    obtain ⟨c⟩ := nonempty_of_eq (torusBraid_succ true m) (Eq.refl k) hq ht (Eq.refl ε)
    exact ⟨c.trans (a.trans b)⟩

/-- The inverse of the generator of two strands: a line in `ℍ^1` and in `ℍ^2` in each degree
`q^(3 - 2 j)`, odd. -/
theorem inverse_generator_line (i : Fin 2) (j : ℕ) :
    Module.finrank ℂ (braidHypercohomology (BraidGroup.σ (n := 2) (0 : Fin 1))⁻¹ (i.val + 1)
      (3 - 2 * (j : ℤ)) 0 1) = 1 := by
  obtain ⟨e⟩ := negative_torus 1 i.val (-2 * (j : ℤ)) 0 0
  have hq : 3 - 2 * (j : ℤ) = -2 * (j : ℤ) + ((1 : ℕ) : ℤ) * ((1 : ℕ) + 2) := by push_cast; ring
  have hε : (1 : ZMod 2) = 0 + ((1 : ℕ) : ZMod 2) := by simp
  obtain ⟨c⟩ := nonempty_of_eq (torusBraid_one false).symm (Eq.refl (i.val + 1)) hq (Eq.refl 0) hε
  exact (c.trans e).finrank_eq.trans (unknot_line (by omega) j)

/-- It has nothing in exterior degree zero. -/
theorem inverse_generator_degree_zero (q t : ℤ) (ε : ZMod 2) :
    Subsingleton (braidHypercohomology (BraidGroup.σ (n := 2) (0 : Fin 1))⁻¹ 0 q t ε) :=
  negative_torus_below 1 0 zero_lt_one q t ε

/-- The generator: a line in `ℍ^0` and in `ℍ^1` in each degree `q^(3 - 2 j) t`, even. -/
theorem generator_line (i : Fin 2) (j : ℕ) :
    Module.finrank ℂ (braidHypercohomology (BraidGroup.σ (n := 2) (0 : Fin 1)) i.val
      (3 - 2 * (j : ℤ)) 1 0) = 1 := by
  obtain ⟨e⟩ := positive_torus 1 i.val (-2 * (j : ℤ)) 0 0
  have hq : 3 - 2 * (j : ℤ) = -2 * (j : ℤ) + ((1 : ℕ) : ℤ) * ((1 : ℕ) + 2) := by push_cast; ring
  have ht : (1 : ℤ) = 0 + ((1 : ℕ) : ℤ) := by simp
  obtain ⟨c⟩ := nonempty_of_eq (torusBraid_one true).symm (Eq.refl i.val) hq ht (Eq.refl 0)
  exact (c.trans e).finrank_eq.trans (unknot_line (by omega) j)

/-- It has nothing in exterior degree two, where there is room on two strands. -/
theorem generator_degree_two (q t : ℤ) (ε : ZMod 2) :
    Subsingleton (braidHypercohomology (BraidGroup.σ (n := 2) (0 : Fin 1)) 2 q t ε) := by
  obtain ⟨e⟩ := positive_torus 1 2 (q - 3) (t - 1) ε
  rw [show q - 3 + ((1 : ℕ) : ℤ) * ((1 : ℕ) + 2) = q by push_cast; ring,
    show t - 1 + ((1 : ℕ) : ℤ) = t by simp] at e
  have := unknot_other_degrees 2 (q - 3) (t - 1) ε (Or.inl one_lt_two)
  exact e.toEquiv.subsingleton

/-- Its exterior degree zero lives in `t`-degree one only. -/
theorem generator_t (q t : ℤ) (ε : ZMod 2) (ht : t ≠ 1) :
    Subsingleton (braidHypercohomology (BraidGroup.σ (n := 2) (0 : Fin 1)) 0 q t ε) := by
  obtain ⟨e⟩ := positive_torus 1 0 (q - 3) (t - 1) ε
  rw [show q - 3 + ((1 : ℕ) : ℤ) * ((1 : ℕ) + 2) = q by push_cast; ring,
    show t - 1 + ((1 : ℕ) : ℤ) = t by simp] at e
  have := unknot_other_degrees 0 (q - 3) (t - 1) ε (Or.inr (Or.inl (sub_ne_zero.2 ht)))
  exact e.toEquiv.subsingleton

end Values

/-! ### Full twists of two strands, and the trefoils -/

section Trefoils

/-- The braid of a word on two strands with one more letter in front. -/
theorem mk_cons_two (s : Bool) (w : List (Fin (2 - 1) × Bool)) :
    BraidGroup.mk 2 (FreeGroup.mk ((0, s) :: w)) =
      (if s then BraidGroup.σ (0 : Fin 1) else (BraidGroup.σ (0 : Fin 1))⁻¹) *
        BraidGroup.mk 2 (FreeGroup.mk w) := by
  rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul]
  cases s <;> rfl

/-- An inverse full twist of two strands multiplies the complex of a braid by `det ℬ`, as far as the
homology sees it. -/
theorem homology_full_twist (β : BraidGroup 2) (k : ℕ) (q t : ℤ) (ε : ZMod 2) :
    Nonempty (braidHypercohomology ((BraidGroup.σ (0 : Fin 1))⁻¹ ^ 2 * β) k q t ε ≃ₗ[ℂ]
      (((braidComplex β).tensorExteriorDual 2).tensorExteriorDual k).Hypercohomology q t ε) := by
  obtain ⟨w, hw⟩ := exists_braidWord ((BraidGroup.σ (0 : Fin 1))⁻¹ * β)
  have hU := isUnitFactorization_unitMatrixFactorization 2
  have hN := isNegativeCrossing_negativeCrossingFactorization (n := 2)
  have hP := fun i => (hN i).twist_positiveCharacter
  let N := negativeCrossingFactorization (0 : Fin (2 - 1))
  let X := braidFactorization (unitMatrixFactorization 2)
    (fun i => (negativeCrossingFactorization i).twist (positiveCharacter i))
    negativeCrossingFactorization w
  have hβ : BraidGroup.mk 2 (FreeGroup.mk ((0, true) :: w)) = β := by
    rw [mk_cons_two, hw, if_pos rfl, mul_inv_cancel_left]
  have hβ' : BraidGroup.mk 2 (FreeGroup.mk ((0, false) :: w)) =
      (BraidGroup.σ (0 : Fin 1))⁻¹ ^ 2 * β := by
    rw [mk_cons_two, hw, if_neg Bool.false_ne_true, pow_two, mul_assoc]
  have c : Nonempty ((stableQuasiIsos 2).Q.obj (braidComplex β) ≅ (stableQuasiIsos 2).Q.obj
      (closureComplex (convolutionObj (N.twist (positiveCharacter (n := 2) 0)) X))) := by
    obtain ⟨a⟩ := braidComplex_closure ((0, true) :: w)
    obtain ⟨b⟩ := WordFactorizationSanity.word_eq_braidFactorization hU hP hN ((0, true) :: w)
    rw [hβ] at a
    exact (nonempty_closureComplex_iso b).map (a ≪≫ ·)
  obtain ⟨c⟩ := c
  obtain ⟨d⟩ := nonempty_tensorRep_of_iso (exteriorDualRep 2 2) (isRationalRep_exteriorDualRep 2) c
  obtain ⟨d⟩ := nonempty_hypercohomology_of_iso d k q t ε
  obtain ⟨e⟩ := CrossingExchange.nonempty_exchange N X k q t ε
  obtain ⟨f⟩ := homology_of_word hU hP hN ((0, false) :: w) k q t ε
  rw [hβ'] at f
  exact ⟨(f.trans e.symm).trans d.symm⟩

/-- So it moves exterior degree two to degree zero. -/
theorem full_twist_degree_zero (β : BraidGroup 2) (q t : ℤ) (ε : ZMod 2) :
    Nonempty (braidHypercohomology ((BraidGroup.σ (0 : Fin 1))⁻¹ ^ 2 * β) 0 q t ε ≃ₗ[ℂ]
      braidHypercohomology β 2 q t ε) := by
  obtain ⟨a⟩ := homology_full_twist β 0 q t ε
  obtain ⟨i⟩ := FreeHilbertBundleSanity.tensor_zero_iso ((braidComplex β).tensorExteriorDual 2)
  obtain ⟨b⟩ := nonempty_hypercohomology_iso ((stableQuasiIsos 2).Q.mapIso i) q t ε
  exact ⟨a.trans b⟩

/-- The trefoil `σ⁻³` has one line in exterior degree zero for each degree `q^(3 - 2 j)`, odd. -/
theorem mirror_trefoil_line (j : ℕ) :
    Module.finrank ℂ (braidHypercohomology ((BraidGroup.σ (n := 2) (0 : Fin 1))⁻¹ ^ 3) 0
      (3 - 2 * (j : ℤ)) 0 1) = 1 := by
  obtain ⟨a⟩ := full_twist_degree_zero (BraidGroup.σ (0 : Fin 1))⁻¹ (3 - 2 * (j : ℤ)) 0 1
  exact a.finrank_eq.trans (inverse_generator_line 1 j)

/-- The trefoil `σ³` has one line in exterior degree two for each degree `q^(3 - 2 j) t`, even. -/
theorem trefoil_line (j : ℕ) :
    Module.finrank ℂ (braidHypercohomology (BraidGroup.σ (n := 2) (0 : Fin 1) ^ 3) 2
      (3 - 2 * (j : ℤ)) 1 0) = 1 := by
  obtain ⟨a⟩ := full_twist_degree_zero (BraidGroup.σ (0 : Fin 1) ^ 3) (3 - 2 * (j : ℤ)) 1 0
  rw [pow_two, pow_three, mul_assoc, inv_mul_cancel_left, inv_mul_cancel_left] at a
  rw [pow_three]
  exact a.symm.finrank_eq.trans (generator_line 0 j)

/-- The trefoil `σ⁻³` has nothing else in exterior degree zero. -/
theorem mirror_trefoil_other_degrees (q t : ℤ) (ε : ZMod 2) (h : t ≠ 0 ∨ ε = 0 ∨ Even q ∨ 3 < q) :
    Subsingleton (braidHypercohomology ((BraidGroup.σ (n := 2) (0 : Fin 1))⁻¹ ^ 3) 0 q t ε) := by
  obtain ⟨a⟩ := full_twist_degree_zero (BraidGroup.σ (0 : Fin 1))⁻¹ q t ε
  obtain ⟨e⟩ := negative_torus 1 1 (q - 3) t (ε - 1)
  rw [show q - 3 + ((1 : ℕ) : ℤ) * ((1 : ℕ) + 2) = q by push_cast; ring,
    show ε - 1 + ((1 : ℕ) : ZMod 2) = ε by simp] at e
  have := unknot_other_degrees 1 (q - 3) t (ε - 1) (Or.inr (h.imp_right fun h => h.imp
    (fun h => by rw [h]; rfl) fun h => h.imp (fun h => h.sub_odd (by decide)) fun h => by omega))
  exact (a.trans e).toEquiv.subsingleton

end Trefoils

/-! ### The trivial braid and the three braids of two strands -/

section Distinct

open FreeTriple PeriodicComplex FreeHilbertCohomologySanity

/-- The differential of the forms kills a vector in degree zero that is fixed by the roots. -/
theorem ceMap_fixed {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup Unit n 1) W} (hρ : IsRationalRep unitFunctions ρ) (y : W)
    (hy : ∀ a t, ρ (rootSubgroup a t) y = y) :
    ceMap hρ (fun T => if T = ∅ then y else 0) = 0 := by
  have hlie : ∀ a, (trivialSpace n).lie ρ a (fun _ => y) = 0 := fun a => by
    refine curveDeriv_quadratic (fun _ => y) (0 : (trivialSpace n).Point → W) 0 fun t =>
      funext fun z => ?_
    show ρ (rootSubgroup a t) y = _
    simp [hy]
  funext T
  have e : (fun U (_ : (trivialSpace n).Point) => if U = ∅ then y else (0 : W)) =
      Forms.single (∅ : Finset (Root n 1)) (fun _ => y) := by
    funext U z
    by_cases hU : U = ∅
    · subst hU
      rw [if_pos rfl, Forms.single_apply_self]
    · rw [if_neg hU, Forms.single_apply_ne hU]
      rfl
  show (trivialSpace n).ce ρ (fun U _ => if U = ∅ then y else 0) T () = 0
  rw [e]
  have hl : ∀ a, (trivialSpace n).lieForm ρ a
      (Forms.single (∅ : Finset (Root n 1)) fun _ => y) = 0 := fun a => funext fun U => by
    show (trivialSpace n).lie ρ a (Forms.single (∅ : Finset (Root n 1)) (fun _ => y) U) = 0
    by_cases hU : U = ∅
    · subst hU
      rw [Forms.single_apply_self, hlie]
    · rw [Forms.single_apply_ne hU, BorelSpace.lie_zero]
  have hb : ∀ a, (trivialSpace n).bracketForm a
      (Forms.single (∅ : Finset (Root n 1)) fun _ => y) = 0 := fun a => by
    simp [BorelSpace.bracketForm, Forms.int_single, Forms.ext_apply, funext_iff]
  simp [BorelSpace.ce, BorelSpace.ceOn, hl, hb, Forms.ext]
  rfl

/-- An even cycle of degree `q^q t^t` fixed by `B` that is no boundary near a stable triple is a
class. -/
theorem nontrivial_of_cycle (P : PeriodicComplex n) {m : P.carrier} {q t : ℤ}
    (hd : P.differential m = 0) (hs : P.sign m = m)
    (hrep : ∀ h : EquivGroup Unit n 1,
      P.rep h m = ((h.2.2.1 : ℂ) ^ (-q) * (h.2.2.2 : ℂ) ^ (-t)) • m)
    (hp : ∃ p ∈ stableLocus n, ∀ (f : functions n) (m' : P.carrier),
      (f : FreeTriple n → ℂ) p ≠ 0 → P.differential m' ≠ f • m) :
    Nontrivial (P.Hypercohomology q t 0) := by
  obtain ⟨p, hp, hbd⟩ := hp
  obtain ⟨c, hc⟩ := (mem_stableLocus_iff_exists_chart p).1 hp
  have hfix : ∀ J a t, P.localRep J (rootSubgroup a t) (P.toLocal J m) = P.toLocal J m :=
    fun J a t => by
    rw [localRep_toLocal, hrep]
    simp [rootSubgroup]
  let x : P.Cochain := onEachChart P m
  have hce : ∀ J, ceMap (P.isRationalRep_localRep J) (x J) = 0 := fun J => by
    by_cases hJ : J.card = 1
    · rw [show x J = fun T => if T = ∅ then P.toLocal J m else 0 from
        funext fun T => by simp [x, onEachChart, hJ]]
      exact ceMap_fixed _ _ (hfix J)
    · rw [show x J = 0 from funext fun T => if_neg fun e => hJ e.1, map_zero]
  have hgraded : x ∈ P.gradedCochains q t 0 := fun J T => by
    by_cases h : J.card = 1 ∧ T = ∅
    · obtain ⟨hJ, rfl⟩ := h
      simp only [x, onEachChart, hJ, and_self, if_true]
      refine ⟨fun e => absurd hJ (by simp [e]), ?_, fun s => ?_⟩
      · rw [sign_at_chart P J (c := 1) (by rw [hs, one_smul])]
        simp
      · rw [localRep_toLocal, hrep, LinearMap.map_smul_of_tower, monomialWeight,
          Finset.prod_empty, MonoidHom.one_apply, Units.val_one, one_smul]
        simp [strongIncl]
    · rw [show x J T = 0 from if_neg h]
      exact ⟨fun _ => rfl, by simp, fun s => by simp⟩
  have hx : x ∈ P.hyperCycles q t 0 := by
    refine ⟨hgraded, ?_⟩
    show (P.coverProjection * P.hyperDifferential) x = 0
    funext J T
    by_cases hJ : J = ∅
    · simp [coverProjection, hJ]
    show (if J = ∅ then (0 : P.Cochain →ₗ[ℂ] _) else LinearMap.proj J)
      (P.hyperDifferential x) T = 0
    rw [if_neg hJ, LinearMap.proj_apply]
    have hloc : P.localMap J P.differential (x J T) = 0 := by
      by_cases h : J.card = 1 ∧ T = ∅
      · rw [show x J T = P.toLocal J m from if_pos h, differential_at_chart, hd, map_zero]
      · rw [show x J T = 0 from if_neg h, map_zero]
    by_cases h2 : J.card = 2 ∧ T = ∅
    · obtain ⟨h2, rfl⟩ := h2
      obtain ⟨a, b, hne, rfl⟩ := Finset.card_eq_two.1 h2
      rcases lt_or_gt_of_ne hne with h | h
      · exact onEachChart_pair P m h
      · rw [Finset.pair_comm]
        exact onEachChart_pair P m h
    · have hsum : ∀ i ∈ J, x (J.erase i) T = 0 := fun i hi =>
        if_neg fun e => h2 ⟨by
          have := Finset.card_erase_add_one hi
          omega, e.2⟩
      rw [hyperDifferential_apply, hloc, smul_zero, zero_add,
        Finset.sum_eq_zero fun i hi => by rw [hsum i hi, map_zero, smul_zero], zero_add, hce J]
      simp
  refine ⟨⟨Submodule.Quotient.mk ⟨x, hx⟩, 0, fun e => ?_⟩⟩
  obtain ⟨y, hy, e'⟩ := (Submodule.Quotient.mk_eq_zero _).1 e
  have h : (if ({c} : Finset _) = ∅ then (0 : P.Cochain →ₗ[ℂ] _) else LinearMap.proj {c})
      (P.hyperDifferential y) ∅ = P.toLocal {c} m :=
    (congrFun (congrFun e' {c}) ∅).trans
      (show onEachChart P m {c} ∅ = _ from if_pos ⟨Finset.card_singleton _, rfl⟩)
  rw [if_neg (Finset.singleton_ne_empty _), LinearMap.proj_apply, hyperDifferential_apply,
    ceMap_empty, smul_zero, add_zero, Finset.sum_singleton, Finset.erase_singleton,
    (hy ∅ ∅).1 rfl, map_zero, smul_zero, add_zero, Finset.card_singleton, Finset.card_empty,
    add_zero, pow_one] at h
  induction hz : y {c} ∅ using LocalizedModule.induction_on with
  | h m₀ s =>
    rw [hz] at h
    have h' : LocalizedModule.mk (-(P.differential m₀)) s = LocalizedModule.mk m 1 := by
      refine Eq.trans ?_ h
      rw [neg_one_smul, LocalizedModule.mk_neg]
      exact congrArg Neg.neg (LocalizedModule.map_mk _ _ m₀ s).symm
    obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.1 h'
    simp only [Submonoid.smul_def, one_smul] at hu
    refine hbd ((u : functions n) * (s : functions n)) (-((u : functions n) • m₀)) ?_ ?_
    · have hne : ∀ v : Submonoid.powers (coverFunction ({c} : Finset (ChartIndex n))),
          evalAt p (v : functions n) ≠ 0 := fun v => by
        obtain ⟨d, hd⟩ := v.2
        rw [← hd, map_pow, coverFunction, Finset.prod_singleton]
        exact pow_ne_zero _ hc
      show evalAt p ((u : functions n) * (s : functions n)) ≠ 0
      rw [map_mul]
      exact mul_ne_zero (hne u) (hne s)
    · rw [map_neg, map_smul, mul_smul, ← smul_neg]
      exact hu

/-- The trivial braid of every rank has an even class in exterior degree zero, in degree
`q^(2 L) t^0` for `L = n (n - 1) / 2`. -/
theorem trivial_braid_class (n : ℕ) :
    Nontrivial (braidHypercohomology (1 : BraidGroup n) 0 (2 * lowerCount n) 0 0) := by
  have hU := isUnitFactorization_unitMatrixFactorization n
  obtain ⟨d⟩ := braidComplex_closure ([] : List (Fin (n - 1) × Bool))
  obtain ⟨m, hd, hs, hrep, hp⟩ := ClosureFunctorSanity.unit_class hU
  have := nontrivial_of_cycle (closureComplex (unitMatrixFactorization n))
    (q := 2 * lowerCount n) (t := 0) hd hs (fun h => by
      rw [hrep h, neg_zero, zpow_zero, mul_one]
      congr 1
      rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, zpow_neg, inv_pow, ← zpow_natCast]
      push_cast
      rfl) hp
  obtain ⟨a⟩ := nonempty_hypercohomology_of_iso d 0 (2 * lowerCount n) 0 0
  obtain ⟨i⟩ := FreeHilbertBundleSanity.tensor_zero_iso
    (closureComplex (unitMatrixFactorization n))
  obtain ⟨b⟩ := nonempty_hypercohomology_iso ((stableQuasiIsos n).Q.mapIso i) (2 * lowerCount n) 0 0
  have h1 : BraidGroup.mk n (FreeGroup.mk ([] : List (Fin (n - 1) × Bool))) = 1 :=
    map_one (BraidGroup.mk n)
  rw [← h1]
  exact (a.trans b).toEquiv.nontrivial

/-- Homology that is zero for one braid and not for another tells their complexes apart. -/
theorem isEmpty_iso_of_homology {β β' : BraidGroup n} {k : ℕ} {q t : ℤ} {ε : ZMod 2}
    (h : Nontrivial (braidHypercohomology β k q t ε))
    (h' : Subsingleton (braidHypercohomology β' k q t ε)) :
    IsEmpty ((stableQuasiIsos n).Q.obj (braidComplex β) ≅
      (stableQuasiIsos n).Q.obj (braidComplex β')) :=
  ⟨fun e => by
    obtain ⟨a⟩ := nonempty_hypercohomology_of_iso e k q t ε
    have : Subsingleton (((braidComplex β').tensorExteriorDual k).Hypercohomology q t ε) := h'
    exact not_subsingleton_iff_nontrivial.2 h a.toEquiv.subsingleton⟩

/-- A braid that ends with a negative kink has not the complex of the trivial braid. -/
theorem negative_kink_not_trivial {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool)) :
    IsEmpty ((stableQuasiIsos (m + 1 + 1)).Q.obj (braidComplex (1 : BraidGroup (m + 1 + 1))) ≅
      (stableQuasiIsos (m + 1 + 1)).Q.obj (braidComplex (kinkBraid w false))) :=
  isEmpty_iso_of_homology (trivial_braid_class _) (negative_kink_zero w _ _ _)

/-- On two strands the complexes of `σ`, of `σ⁻¹` and of `1` are different objects. -/
theorem two_strands_distinct :
    IsEmpty ((stableQuasiIsos 2).Q.obj (braidComplex (1 : BraidGroup 2)) ≅
        (stableQuasiIsos 2).Q.obj (braidComplex (BraidGroup.σ (n := 2) (0 : Fin 1))⁻¹)) ∧
      IsEmpty ((stableQuasiIsos 2).Q.obj (braidComplex (1 : BraidGroup 2)) ≅
        (stableQuasiIsos 2).Q.obj (braidComplex (BraidGroup.σ (n := 2) (0 : Fin 1)))) ∧
      IsEmpty ((stableQuasiIsos 2).Q.obj (braidComplex (BraidGroup.σ (n := 2) (0 : Fin 1))) ≅
        (stableQuasiIsos 2).Q.obj (braidComplex (BraidGroup.σ (n := 2) (0 : Fin 1))⁻¹)) :=
  ⟨isEmpty_iso_of_homology (trivial_braid_class 2) (inverse_generator_degree_zero _ _ _),
    isEmpty_iso_of_homology (trivial_braid_class 2) (generator_t _ _ _ zero_ne_one),
    isEmpty_iso_of_homology
      (Module.nontrivial_of_finrank_eq_succ (R := ℂ) (n := 0) (generator_line 0 0))
      (inverse_generator_degree_zero _ _ _)⟩

/-- **Order.**  The crossings of neighbouring strands do not commute. -/
theorem crossing_order :
    IsEmpty ((homotopyClass 3).obj (wordFactorization (n := 3) [(0, true), (1, true)]) ≅
      (homotopyClass 3).obj (wordFactorization (n := 3) [(1, true), (0, true)])) := by
  refine ⟨fun e => ?_⟩
  let s : Fin 2 → BraidGroup 3 := BraidGroup.σ (n := 3)
  let u : List (Fin (3 - 1) × Bool) := [(1, false), (0, false)]
  have h₁ : BraidGroup.mk 3 (FreeGroup.mk (u ++ [(0, true), (1, true)])) = 1 := by
    rw [BraidGroup.mk_mk_eq_prod]
    show (s 1)⁻¹ * ((s 0)⁻¹ * (s 0 * (s 1 * 1))) = 1
    group
  have h₂ : BraidGroup.mk 3 (FreeGroup.mk (u ++ [(1, true), (0, true)])) =
      kinkBraid (m := 1) [(0, true)] false := by
    rw [BraidGroup.mk_mk_eq_prod, kinkBraid, BraidGroup.mk_mk_eq_prod]
    show (s 1)⁻¹ * ((s 0)⁻¹ * (s 1 * (s 0 * 1))) = s 0 * ((s 1)⁻¹ * 1)
    have hb : s 0 * s 1 * s 0 = s 1 * s 0 * s 1 := BraidGroup.σ_braid (n := 3) rfl
    rw [mul_one, mul_one, inv_mul_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc,
      hb, mul_inv_cancel_right]
  obtain ⟨a⟩ := nonempty_wordFactorization_append u [(0, true), (1, true)]
  obtain ⟨b⟩ := nonempty_wordFactorization_append u [(1, true), (0, true)]
  obtain ⟨k⟩ := braidComplex_any_word (u ++ [(0, true), (1, true)])
  obtain ⟨l⟩ := braidComplex_any_word (u ++ [(1, true), (0, true)])
  rw [h₁] at k
  rw [h₂] at l
  exact (negative_kink_not_trivial (m := 1) [(0, true)]).false (k ≪≫ (closureFunctor 3).mapIso
    (a ≪≫ (convolution 3).mapIso ((Iso.refl _).prod e) ≪≫ b.symm) ≪≫ l.symm)

end Distinct

/-! ### The line of the unit -/

section Line

open FreeTriple PeriodicComplex
open ClosureInvariantsSanity (characterRep)

theorem isRationalRep_unitLine :
    IsRationalRep unitFunctions (characterRep (closureCharacter n)⁻¹) := fun v => by
  have h := inv_mem_equivGroupRing (closureCharacter_mem (n := n))
  refine smul_vec_mem_regularMaps (?_ : (fun h => (((closureCharacter n)⁻¹ h : ℂˣ) : ℂ)) ∈ _) v
  convert h using 1
  exact funext fun h => congrArg Units.val (map_inv (closureCharacter n) h).symm

/-- The homology of the complex of a braid without the line of the unit. -/
def unlinedHomology (β : BraidGroup n) (k : ℕ) (q t : ℤ) (ε : ZMod 2) : ModuleCat ℂ :=
  ModuleCat.of ℂ ((((braidComplex β).tensorRep (characterRep (closureCharacter n)⁻¹)
    isRationalRep_unitLine).tensorExteriorDual k).Hypercohomology q t ε)

theorem eigenvalueDifference_smul (a b k : ℤ) (h : EquivGroup Unit 2 1) (p : FreeTriple 2) :
    (weightCharacter (a + 2) (b + 1) k h : ℂ) * eigenvalueDifference.1 (h • p) =
      (h.2.2.2 : ℂ) * (weightCharacter a b k h : ℂ) * eigenvalueDifference.1 p := by
  show _ * ((h • p).X 0 0 - (h • p).X 1 1) = _ * (p.X 0 0 - p.X 1 1)
  have hl := h.2.2.1.ne_zero
  have hm := h.2.2.2.ne_zero
  rw [X_smul_diag, X_smul_diag, weightCharacter_apply, weightCharacter_apply,
    zpow_add, zpow_add]
  push_cast
  field_simp

/-- The Koszul complex of the difference of the eigenvalues of `X`, with any character. -/
def eigenvalueLine (a b k : ℤ) : PeriodicComplex 2 :=
  koszulComplex eigenvalueDifference (weightCharacter_mem a b k)
    (weightCharacter_mem (a + 2) (b + 1) k) (eigenvalueDifference_smul a b k)

/-- The triple of `X = 0`, a nilpotent block `Y` and the last basis vector. -/
def nilpotentTriple : FreeTriple 2 where
  X := 0
  Y := !![0, 1; 0, 0]
  v := ![0, 1]
  upper _ _ _ := rfl
  strictlyUpper i j h := by fin_cases i <;> fin_cases j <;> simp at h ⊢

theorem nilpotentTriple_mem : nilpotentTriple ∈ stableLocus 2 :=
  (mem_stableLocus_iff_adjoin _).2 fun u => by
    have hY : nilpotentTriple.Y ∈ Algebra.adjoin ℂ {nilpotentTriple.X, nilpotentTriple.Y} :=
      Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
    refine ⟨algebraMap ℂ _ (u 1) + u 0 • nilpotentTriple.Y,
      add_mem (Subalgebra.algebraMap_mem _ _) (Subalgebra.smul_mem _ hY _), ?_⟩
    ext i
    fin_cases i <;> simp [nilpotentTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.algebraMap_matrix_apply]

/-- The product of the complex of `σ` with the inverse of the line of the unit. -/
theorem nonempty_unlined : Nonempty ((stableQuasiIsos 2).Q.obj
    ((braidComplex (BraidGroup.σ (n := 2) (0 : Fin 1))).tensorRep
      (characterRep (closureCharacter 2)⁻¹) isRationalRep_unitLine) ≅
        (stableQuasiIsos 2).Q.obj (eigenvalueLine (-1) 0 (-1))) := by
  obtain ⟨e⟩ := generator_koszul
  obtain ⟨a⟩ := nonempty_tensorRep_of_iso (characterRep (closureCharacter 2)⁻¹)
    isRationalRep_unitLine e
  have hχ : ∀ a b k h, (weightCharacter (a + 2) (b + 1) (k - 1) h : ℂ) =
      (((closureCharacter 2)⁻¹ h : ℂˣ) : ℂ) * (weightCharacter a b k h : ℂ) := fun a b k h => by
    have hl := h.2.2.1.ne_zero
    have hm := h.2.2.2.ne_zero
    have h₀ := (OblomkovRozansky.borelEntry 0 (h.2.1 0)).ne_zero
    have h₁ := (OblomkovRozansky.borelEntry 1 (h.2.1 0)).ne_zero
    rw [MonoidHom.inv_apply, closureCharacter_two, weightCharacter_apply, weightCharacter_apply,
      weightCharacter_apply, zpow_add, zpow_add, zpow_sub]
    push_cast
    field_simp
  refine (nonempty_line_iso (P := eigenvalueComplex 0) (Q := eigenvalueLine (-1) 0 (-1))
    (characterRep (closureCharacter 2)⁻¹) isRationalRep_unitLine (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
    (u₀ := 1) ?_ ?_ (LinearMap.id : functions 2 × functions 2 →ₗ[functions 2] _)
    (fun h => (((closureCharacter 2)⁻¹ h : ℂˣ) : ℂ)) ?_ ?_ ?_ ?_ (c := 1) ?_
    (LinearMap.id : functions 2 × functions 2 →ₗ[functions 2] _) ?_ ?_ ?_).map (a ≪≫ ·)
  · rfl
  · exact fun u => mul_one u
  · exact fun _ _ => rfl
  · intro h m
    refine Prod.ext ?_ ?_
    · show (weightCharacter (-1) 0 (-1) h : ℂ) • functionRep 2 h m.1 =
        (((closureCharacter 2)⁻¹ h : ℂˣ) : ℂ) • (weightCharacter (-3) (-1) 0 h : ℂ) •
          functionRep 2 h m.1
      rw [smul_smul, ← hχ]
      rfl
    · show (weightCharacter 1 1 (-1) h : ℂ) • functionRep 2 h m.2 =
        (((closureCharacter 2)⁻¹ h : ℂˣ) : ℂ) • (weightCharacter (-1) 0 0 h : ℂ) •
          functionRep 2 h m.2
      rw [smul_smul, ← hχ]
      rfl
  · exact fun _ => rfl
  · exact fun _ => rfl
  · exact fun p _ => by rw [map_one]; exact one_ne_zero
  · exact fun _ => rfl
  · exact fun m => (one_smul _ m).symm
  · exact fun m => (one_smul _ m).symm

/-- The determinant of the dual bundle adds one to the power of the character. -/
theorem nonempty_eigenvalueLine_succ (a b k : ℤ) : Nonempty ((stableQuasiIsos 2).Q.obj
    ((eigenvalueLine a b k).tensorExteriorDual 2) ≅
      (stableQuasiIsos 2).Q.obj (eigenvalueLine a b (k + 1))) := by
  let M : functions 2 × functions 2 →ₗ[functions 2] functions 2 × functions 2 :=
    LinearMap.lsmul (functions 2) (functions 2 × functions 2) volume
  let s : (eigenvalueLine a b k).carrier →ₗ[functions 2] (eigenvalueLine a b (k + 1)).carrier := M
  let s' : (eigenvalueLine a b (k + 1)).carrier →ₗ[functions 2] (eigenvalueLine a b k).carrier :=
    (LinearMap.id : functions 2 × functions 2 →ₗ[functions 2] functions 2 × functions 2)
  exact nonempty_line_iso (exteriorDualRep 2 2) (isRationalRep_exteriorDualRep 2) (topValue 2)
    topValue_volumeForm topValue_smul_volumeForm s _ topValue_exteriorDualRep
    (fun h m => Prod.ext (weightCharacter_succ _ _ k h m.1) (weightCharacter_succ _ _ k h m.2))
    (fun m => Prod.ext rfl (smul_neg volume m.2))
    (fun m => Prod.ext (mul_left_comm volume eigenvalueDifference m.2) (mul_zero volume))
    (c := volume) (fun p hp => by
      rw [volume, map_pow]
      exact pow_ne_zero 2 (v_last_ne_zero hp)) s' (fun _ => rfl) (fun _ => rfl) fun _ => rfl

/-- An even section of such a Koszul complex that does not vanish where `Y ≠ 0` and `X = 0`. -/
theorem nontrivial_eigenvalueLine {a b k q t : ℤ} {g : functions 2}
    (hg : g.1 nilpotentTriple ≠ 0) (hw : ∀ h, (weightCharacter a b k h : ℂ) • functionRep 2 h g =
      ((h.2.2.1 : ℂ) ^ (-q) * (h.2.2.2 : ℂ) ^ (-t)) • g) :
    Nontrivial ((eigenvalueLine a b k).Hypercohomology q t 0) := by
  refine nontrivial_of_cycle (eigenvalueLine a b k) (m := ((g, 0) : functions 2 × functions 2))
    (Prod.ext (mul_zero eigenvalueDifference) rfl) (Prod.ext rfl neg_zero)
    (fun h => Prod.ext (hw h) ?_) ⟨nilpotentTriple, nilpotentTriple_mem, fun f m' hf e => ?_⟩
  · show (weightCharacter (a + 2) (b + 1) k h : ℂ) • functionRep 2 h 0 = _ • (0 : functions 2)
    simp
  · have h : eigenvalueDifference.1 nilpotentTriple * m'.2.1 nilpotentTriple =
        f.1 nilpotentTriple * g.1 nilpotentTriple :=
      congrFun (congrArg (fun x : functions 2 × functions 2 => x.1.1) e) nilpotentTriple
    have h0 : eigenvalueDifference.1 nilpotentTriple = 0 := sub_self (0 : ℂ)
    rw [h0, zero_mul] at h
    exact mul_ne_zero hf hg h.symm

/-- Without the line of the unit the homology of `σ` has a class in exterior degree zero, and one
in exterior degree two. -/
theorem unlined_classes :
    Nontrivial (unlinedHomology (BraidGroup.σ (n := 2) (0 : Fin 1)) 0 3 2 0) ∧
      Nontrivial (unlinedHomology (BraidGroup.σ (n := 2) (0 : Fin 1)) 2 1 0 0) := by
  obtain ⟨e⟩ := nonempty_unlined
  constructor
  · obtain ⟨i⟩ := FreeHilbertBundleSanity.tensor_zero_iso (eigenvalueLine (-1) 0 (-1))
    obtain ⟨a⟩ := nonempty_tensorRep_of_iso (exteriorDualRep 2 0)
      (isRationalRep_exteriorDualRep 0) e
    obtain ⟨b⟩ := nonempty_hypercohomology_iso (a ≪≫ (stableQuasiIsos 2).Q.mapIso i) 3 2 0
    have : Nontrivial ((eigenvalueLine (-1) 0 (-1)).Hypercohomology 3 2 0) :=
      nontrivial_eigenvalueLine (g := entry 1 0 1) one_ne_zero fun h =>
        Subtype.ext (funext fun p => by
          have hY : (h⁻¹ • p).Y 0 1 = ((differenceCharacter h⁻¹ * h⁻¹.2.2.2 : ℂˣ) : ℂ) * p.Y 0 1 :=
            (congrArg (fun A : strictUpper 2 => A.1 0 1) (lastStrict_smul h⁻¹ p)).trans
              (diagonalHom_smul_apply h⁻¹ (lastStrict p))
          show (weightCharacter (-1) 0 (-1) h : ℂ) * (h⁻¹ • p).Y 0 1 =
            ((h.2.2.1 : ℂ) ^ (-3 : ℤ) * (h.2.2.2 : ℂ) ^ (-2 : ℤ)) * p.Y 0 1
          have h₀ := (OblomkovRozansky.borelEntry 0 (h.2.1 0)).ne_zero
          have h₁ := (OblomkovRozansky.borelEntry 1 (h.2.1 0)).ne_zero
          have hl := h.2.2.1.ne_zero
          have hm := h.2.2.2.ne_zero
          rw [hY, map_inv, weightCharacter_apply]
          simp only [differenceCharacter, MonoidHom.coe_mk, OneHom.coe_mk, Prod.snd_inv]
          push_cast
          field_simp)
    exact b.toEquiv.nontrivial
  · obtain ⟨i⟩ := nonempty_eigenvalueLine_succ (-1) 0 (-1)
    obtain ⟨a⟩ := nonempty_tensorRep_of_iso (exteriorDualRep 2 2)
      (isRationalRep_exteriorDualRep 2) e
    obtain ⟨b⟩ := nonempty_hypercohomology_iso (a ≪≫ i) 1 0 0
    have : Nontrivial ((eigenvalueLine (-1) 0 (-1 + 1)).Hypercohomology 1 0 0) :=
      nontrivial_eigenvalueLine (g := 1) one_ne_zero fun h =>
        Subtype.ext (funext fun p => by
          show (weightCharacter (-1) 0 0 h : ℂ) * 1 =
            ((h.2.2.1 : ℂ) ^ (-1 : ℤ) * (h.2.2.2 : ℂ) ^ (-0 : ℤ)) * 1
          rw [weightCharacter_apply]
          simp)
    exact b.toEquiv.nontrivial

/-- So it is no invariant of the closure: the braids `σ` on two strands and `1` on one both have
the unknot as closure. -/
theorem unlined_not_invariant :
    ¬ ∃ (dk : ℕ) (dq dt : ℤ) (dε : ZMod 2),
      (∀ (k : ℕ) (q t : ℤ) (ε : ZMod 2), Nonempty
        (unlinedHomology (BraidGroup.σ (n := 2) (0 : Fin 1)) (k + dk) (q + dq) (t + dt)
          (ε + dε) ≃ₗ[ℂ] unlinedHomology (1 : BraidGroup 1) k q t ε)) ∧
      ∀ k < dk, ∀ (q t : ℤ) (ε : ZMod 2),
        Subsingleton (unlinedHomology (BraidGroup.σ (n := 2) (0 : Fin 1)) k q t ε) := by
  rintro ⟨dk, dq, dt, dε, h, h'⟩
  obtain ⟨h₀, h₂⟩ := unlined_classes
  rcases Nat.eq_zero_or_pos dk with rfl | hk
  · obtain ⟨e⟩ := h 2 (1 - dq) (0 - dt) (0 - dε)
    rw [sub_add_cancel, sub_add_cancel, sub_add_cancel] at e
    have : Subsingleton (unlinedHomology (1 : BraidGroup 1) 2 (1 - dq) (0 - dt) (0 - dε)) :=
      subsingleton_above_rank _ one_lt_two _ _ _
    exact not_subsingleton_iff_nontrivial.2 h₂ e.toEquiv.subsingleton
  · exact not_subsingleton_iff_nontrivial.2 h₀ (h' 0 hk _ _ _)

end Line

end OblomkovRozansky.BraidComplexSanity

end
