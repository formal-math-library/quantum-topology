import Canon.Other.Proofs.Lemmas.CharacterVariety.ConjugationInvariance
import Canon.Other.Proofs.Lemmas.CharacterVariety.TraceDetermined
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.Integral

/-!
# Characters have three parameters fewer than representations

If the representation algebra of a group is a domain in which some pair of elements has an
invertible commutator determinant, conjugation moves three entries of the pair freely and the
traces determine everything else algebraically over them. So the transcendence degree of the
character ring is less by three than that of the representation algebra.

## Main results

* `trdeg_characterRing_add_three`: the dimension of the fibres of the trace map is three.
-/

noncomputable section

open Matrix MvPolynomial
open scoped MatrixGroups

namespace Canon.CharacterVariety

universe u

variable {G : Type u} [Group G] [IsDomain (representationRing G)] {g h : G}

/-- Traces of products are kept by conjugation. -/
private lemma trace_conj_mul {R : Type*} [CommRing R] (A : SL(2, R))
    (M N : Matrix (Fin 2) (Fin 2) R) :
    ((A * M * ((A⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)) *
        (A * N * ((A⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R))).trace = (M * N).trace := by
  have hA : ((A⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) * A = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
  calc _ = ((A : Matrix (Fin 2) (Fin 2) R) * (M * (((A⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *
      A) * N) * ((A⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)).trace := by simp only [mul_assoc]
    _ = _ := by rw [hA, mul_one, Matrix.trace_mul_comm, ← mul_assoc, hA, one_mul]

/-- The upper right entry of a conjugate. -/
private lemma conj_apply_zero_one {R : Type*} [CommRing R] (A : SL(2, R))
    (M : Matrix (Fin 2) (Fin 2) R) :
    ((A : Matrix (Fin 2) (Fin 2) R) * M * ((A⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)) 0 1 =
      M 0 1 * A 0 0 * A 0 0 + (M 1 1 - M 0 0) * A 0 0 * A 0 1 - M 1 0 * A 0 1 * A 0 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
  ring

/-- The conjugates of the matrix units are products of entries. -/
private lemma conj_single_apply {R : Type*} [CommRing R] (A : SL(2, R)) (k l i i' : Fin 2) :
    ((A : Matrix (Fin 2) (Fin 2) R) * Matrix.single k l (1 : R) *
        ((A⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)) i i' =
      A i k * ((A⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) l i' := by
  fin_cases k <;> fin_cases l <;> fin_cases i' <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]

/-- A field containing the conjugates of the matrix units by `A` contains the first row and
column of `A` if it is relatively algebraically closed. -/
private lemma first_entries_mem {k L : Type*} [Field k] [Field L] [Algebra k L] {S : Set L}
    (A : SL(2, L)) (h0 : A 0 0 ≠ 0)
    (h : ∀ k' l i i' : Fin 2, A i k' * ((A⁻¹ : SL(2, L)) : Matrix (Fin 2) (Fin 2) L) l i' ∈
      algebraicHull k S) :
    A 0 0 ∈ algebraicHull k S ∧ A 0 1 ∈ algebraicHull k S ∧ A 1 0 ∈ algebraicHull k S := by
  set F := algebraicHull k S
  have a2 : A 0 0 * A 0 0 ∈ F := by simpa [Matrix.adjugate_fin_two] using h 0 1 0 1
  have ac : A 0 0 * A 1 0 ∈ F := by simpa [Matrix.adjugate_fin_two] using h 0 1 0 0
  have ab : A 0 0 * A 0 1 ∈ F := by simpa [Matrix.adjugate_fin_two] using h 0 0 0 1
  have a : A 0 0 ∈ F := mem_algebraicHull_of_isRoot
    (p := Polynomial.X ^ 2 - Polynomial.C (A 0 0 * A 0 0))
    (Polynomial.X_pow_sub_C_ne_zero two_pos _) (fun n => by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      refine sub_mem ?_ ?_
      · split_ifs
        exacts [one_mem _, zero_mem _]
      · split_ifs
        exacts [a2, zero_mem _])
    (by simp [Polynomial.IsRoot, pow_two])
  exact ⟨a, by simpa [h0] using div_mem ab a, by simpa [h0] using div_mem ac a⟩

/-- As many elements of a field of rational functions as there are variables, over which all
variables are algebraic, are algebraically independent. -/
private lemma algebraicIndependent_of_variables_mem {K L : Type u} [Field K] [Field L] {n : ℕ}
    [Algebra (MvPolynomial (Fin n) K) L] [IsFractionRing (MvPolynomial (Fin n) K) L] [Algebra K L]
    [IsScalarTower K (MvPolynomial (Fin n) K) L] (x : Fin n → L)
    (h : ∀ i, algebraMap (MvPolynomial (Fin n) K) L (X i) ∈ algebraicHull K (Set.range x)) :
    AlgebraicIndependent K x := by
  have htop : algebraicHull K (Set.range x) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) K) z
    suffices hm : ∀ p, algebraMap (MvPolynomial (Fin n) K) L p ∈ algebraicHull K (Set.range x) from
      div_mem (hm a) (hm b)
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      exact (algebraicHull K (Set.range x)).algebraMap_mem c
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (h i)
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) L := by
    rw [← AlgebraicIndependent.matroid_spanning_iff, Matroid.spanning_iff, ← coe_algebraicHull,
      htop]
    simp
  refine (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K x ?_).1
  exact ((algebraicIndependent_X (Fin n) K).map'
    (f := IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) L)
    (IsFractionRing.injective _ _)).lift_cardinalMk_le_trdeg

/-- In the conjugate by `A` of an irreducible pair with entries in the ground field, three
entries have the first row and column of `A` in their hull. -/
private lemma first_entries_mem_of_conj {k L : Type*} [Field k] [Field L] [Algebra k L]
    (A : SL(2, L)) (X Y : SL(2, k))
    (hXY : ((X : Matrix (Fin 2) (Fin 2) k) * Y - Y * X).det ≠ 0) (h0 : A 0 0 ≠ 0)
    (h01 : (A * Matrix.SpecialLinearGroup.map (algebraMap k L) X * A⁻¹ : SL(2, L)).1 0 1 ≠ 0)
    {S : Set L}
    (hS : {(A * Matrix.SpecialLinearGroup.map (algebraMap k L) X * A⁻¹ : SL(2, L)).1 0 0,
      (A * Matrix.SpecialLinearGroup.map (algebraMap k L) X * A⁻¹ : SL(2, L)).1 0 1,
      (A * Matrix.SpecialLinearGroup.map (algebraMap k L) Y * A⁻¹ : SL(2, L)).1 0 0} ⊆ S) :
    A 0 0 ∈ algebraicHull k S ∧ A 0 1 ∈ algebraicHull k S ∧ A 1 0 ∈ algebraicHull k S := by
  set F := algebraicHull k S
  set X' := A * Matrix.SpecialLinearGroup.map (algebraMap k L) X * A⁻¹
  set Y' := A * Matrix.SpecialLinearGroup.map (algebraMap k L) Y * A⁻¹
  have hA : ((A⁻¹ : SL(2, L)) : Matrix (Fin 2) (Fin 2) L) * A = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
  have htrace : ∀ N : Matrix (Fin 2) (Fin 2) k, (N.map (algebraMap k L)).trace ∈ F := fun N => by
    rw [show (N.map (algebraMap k L)).trace = algebraMap k L N.trace from
      (AddMonoidHom.map_trace (algebraMap k L) N).symm]
    exact F.algebraMap_mem _
  have hconj : ∀ N : Matrix (Fin 2) (Fin 2) L,
      ((A : Matrix (Fin 2) (Fin 2) L) * N * ((A⁻¹ : SL(2, L)) : Matrix (Fin 2) (Fin 2) L)).trace =
        N.trace := fun N => by
    rw [Matrix.trace_mul_comm, ← mul_assoc, hA, one_mul]
  have hX : (X' : Matrix (Fin 2) (Fin 2) L) = A * (X.1.map (algebraMap k L)) *
      ((A⁻¹ : SL(2, L)) : Matrix (Fin 2) (Fin 2) L) := rfl
  have hY : (Y' : Matrix (Fin 2) (Fin 2) L) = A * (Y.1.map (algebraMap k L)) *
      ((A⁻¹ : SL(2, L)) : Matrix (Fin 2) (Fin 2) L) := rfl
  have hdet : ((X' : Matrix (Fin 2) (Fin 2) L) * Y' - Y' * X').det ≠ 0 := by
    have e : (X' : Matrix (Fin 2) (Fin 2) L) * Y' - Y' * X' = A *
        (algebraMap k L).mapMatrix (X.1 * Y.1 - Y.1 * X.1) *
          ((A⁻¹ : SL(2, L)) : Matrix (Fin 2) (Fin 2) L) := by
      rw [hX, hY, map_sub, map_mul, map_mul]
      simp only [RingHom.mapMatrix_apply, mul_sub, sub_mul, mul_assoc]
      simp only [← mul_assoc ((A⁻¹ : SL(2, L)) : Matrix (Fin 2) (Fin 2) L) _ _, hA, one_mul]
    rw [e, Matrix.det_mul, Matrix.det_mul, A.2, (A⁻¹).2, one_mul, mul_one, ← RingHom.map_det]
    exact (map_ne_zero _).2 hXY
  obtain ⟨hXF, hYF⟩ := entries_mem_algebraicHull_of_traces (k := k) (X := X') (Y := Y') hdet h01
    hS (by rw [hX, hconj]; exact htrace _) (by rw [hY, hconj]; exact htrace _)
    (by rw [hX, hY, trace_conj_mul, ← Matrix.map_mul]; exact htrace _)
  refine first_entries_mem A h0 fun j l i i' => ?_
  rw [← conj_single_apply]
  have hE : Matrix.single j l (1 : L) = (Matrix.single j l (1 : k)).map (algebraMap k L) := by
    ext a b; simp [Matrix.single_apply, apply_ite (algebraMap k L)]
  refine entry_mem_of_trace_mul_mem hXF hYF hdet (by rw [hconj, hE]; exact htrace _) ?_ ?_ ?_ i i'
  · rw [hX, trace_conj_mul, hE, ← Matrix.map_mul]; exact htrace _
  · rw [hY, trace_conj_mul, hE, ← Matrix.map_mul]; exact htrace _
  · rw [show (X' : Matrix (Fin 2) (Fin 2) L) * Y' = A * ((X.1 * Y.1).map (algebraMap k L)) *
        ((A⁻¹ : SL(2, L)) : Matrix (Fin 2) (Fin 2) L) by
      rw [hX, hY, Matrix.map_mul]
      simp only [mul_assoc]
      simp only [← mul_assoc ((A⁻¹ : SL(2, L)) : Matrix (Fin 2) (Fin 2) L) _ _, hA, one_mul],
      trace_conj_mul, hE, ← Matrix.map_mul]
    exact htrace _

/-- Over a field, three entries of a conjugate of an irreducible pair by a matrix with three free
entries are algebraically independent, and the second is not zero. -/
private lemma algebraicIndependent_genericConjugate {K L : Type u} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin 3) K) L] [IsFractionRing (MvPolynomial (Fin 3) K) L] [Algebra K L]
    [IsScalarTower K (MvPolynomial (Fin 3) K) L] (X Y : SL(2, K))
    (hXY : ((X : Matrix (Fin 2) (Fin 2) K) * Y - Y * X).det ≠ 0) (A : SL(2, L))
    (h0 : A 0 0 = algebraMap (MvPolynomial (Fin 3) K) L (MvPolynomial.X 0))
    (h1 : A 0 1 = algebraMap (MvPolynomial (Fin 3) K) L (MvPolynomial.X 1))
    (h2 : A 1 0 = algebraMap (MvPolynomial (Fin 3) K) L (MvPolynomial.X 2)) :
    AlgebraicIndependent K ![(A * Matrix.SpecialLinearGroup.map (algebraMap K L) X * A⁻¹).1 0 0,
      (A * Matrix.SpecialLinearGroup.map (algebraMap K L) X * A⁻¹).1 0 1,
      (A * Matrix.SpecialLinearGroup.map (algebraMap K L) Y * A⁻¹).1 0 0] ∧
      (A * Matrix.SpecialLinearGroup.map (algebraMap K L) X * A⁻¹).1 0 1 ≠ 0 := by
  set e := algebraMap (MvPolynomial (Fin 3) K) L
  have hA0 : A 0 0 ≠ 0 := h0 ▸ (map_ne_zero_iff e (IsFractionRing.injective _ _)).2 (X_ne_zero _)
  have h01 : (A * Matrix.SpecialLinearGroup.map (algebraMap K L) X * A⁻¹).1 0 1 ≠ 0 := by
    have hp : (A * Matrix.SpecialLinearGroup.map (algebraMap K L) X * A⁻¹).1 0 1 =
        e (C (X 0 1) * MvPolynomial.X 0 * MvPolynomial.X 0 +
          C (X 1 1 - X 0 0) * MvPolynomial.X 0 * MvPolynomial.X 1 -
          C (X 1 0) * MvPolynomial.X 1 * MvPolynomial.X 1) := by
      refine (conj_apply_zero_one A (X.1.map (algebraMap K L))).trans ?_
      have hf : ∀ c, algebraMap K L c = e (C c) := fun c =>
        IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 3) K) L c
      simp only [Matrix.map_apply, hf, map_sub, map_add, map_mul, h0, h1]
    rw [hp, map_ne_zero_iff _ (IsFractionRing.injective _ _)]
    intro h
    have e' : ∀ a b : K,
        X 0 1 * a * a + (X 1 1 - X 0 0) * a * b - X 1 0 * b * b = 0 := fun a b => by
      simpa using congrArg (MvPolynomial.eval (![a, b, 0] : Fin 3 → K)) h
    have e01 : X 0 1 = 0 := by simpa using e' 1 0
    have e10 : X 1 0 = 0 := by simpa using e' 0 1
    have e11 : X 1 1 = X 0 0 := by simpa [e01, e10, sub_eq_zero] using e' 1 1
    refine hXY ?_
    simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, e01, e10,
      e11]
    ring
  refine ⟨algebraicIndependent_of_variables_mem _ fun i => ?_, h01⟩
  obtain ⟨a, b, c⟩ := first_entries_mem_of_conj A X Y hXY hA0 h01 (S := Set.range
    ![(A * Matrix.SpecialLinearGroup.map (algebraMap K L) X * A⁻¹).1 0 0,
      (A * Matrix.SpecialLinearGroup.map (algebraMap K L) X * A⁻¹).1 0 1,
      (A * Matrix.SpecialLinearGroup.map (algebraMap K L) Y * A⁻¹).1 0 0]) (by
    rintro z (rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩])
  fin_cases i
  exacts [h0 ▸ a, h1 ▸ b, h2 ▸ c]

omit [IsDomain (representationRing G)] in
/-- Over a field, a representation with an irreducible pair has a conjugate over a larger field,
with the same values of all invariants, in which three entries of the pair are independent. -/
private lemma exists_conjugate_independent {K : Type u} [Field K] [Algebra ℂ K] (ρ : G →* SL(2, K))
    (hdet : ((ρ g : Matrix (Fin 2) (Fin 2) K) * ρ h - ρ h * ρ g).det ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra ℂ L) (_ : Algebra K L) (σ : G →* SL(2, L)),
      (∀ f ∈ characterRing G,
        evalRepresentation σ f = algebraMap K L (evalRepresentation ρ f)) ∧
      AlgebraicIndependent K ![(σ g).1 0 0, (σ g).1 0 1, (σ h).1 0 0] ∧ (σ g).1 0 1 ≠ 0 := by
  let L := FractionRing (MvPolynomial (Fin 3) K)
  let v : Fin 3 → L := fun i => algebraMap (MvPolynomial (Fin 3) K) L (X i)
  have hv : v 0 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero _)
  let A : SL(2, L) := ⟨!![v 0, v 1; v 2, (1 + v 1 * v 2) / v 0], by
    rw [Matrix.det_fin_two_of, mul_div_cancel₀ _ hv]; ring⟩
  obtain ⟨hind, h01⟩ :=
    algebraicIndependent_genericConjugate (L := L) (ρ g) (ρ h) hdet A rfl rfl rfl
  let κ := IsScalarTower.toAlgHom ℂ K L
  let ρL : G →* SL(2, L) := (Matrix.SpecialLinearGroup.map (algebraMap K L)).comp ρ
  have hκ : κ.comp (evalRepresentation ρ) = evalRepresentation ρL := comp_evalRepresentation κ ρ
  refine ⟨L, inferInstance, inferInstance, inferInstance,
    (MulAut.conj A).toMonoidHom.comp ρL, fun f hf => ?_, hind, h01⟩
  exact (evalRepresentation_conj_eq hf A ρL).trans (DFunLike.congr_fun hκ f).symm

/-- Conjugation moves three entries of an irreducible pair independently of all invariants. -/
theorem algebraicIndependent_pairEntries
    (hgh : (universalMatrix G g * universalMatrix G h -
      universalMatrix G h * universalMatrix G g).det ≠ 0) :
    AlgebraicIndependent (characterRing G)
        ![universalMatrix G g 0 0, universalMatrix G g 0 1, universalMatrix G h 0 0] ∧
      universalMatrix G g 0 1 ≠ 0 := by
  let ι : representationRing G →+* FractionRing (representationRing G) := algebraMap _ _
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  let ι' := IsScalarTower.toAlgHom ℂ (representationRing G) (FractionRing (representationRing G))
  let ρ : G →* SL(2, FractionRing (representationRing G)) :=
    (Matrix.SpecialLinearGroup.map ι).comp (universalRepresentation G)
  obtain ⟨L, _, _, _, σ, hσ, hind, h01⟩ := exists_conjugate_independent (g := g) (h := h) ρ (by
    have e : ι.mapMatrix (universalMatrix G g * universalMatrix G h -
        universalMatrix G h * universalMatrix G g) = ι.mapMatrix (universalMatrix G g) *
          ι.mapMatrix (universalMatrix G h) -
          ι.mapMatrix (universalMatrix G h) * ι.mapMatrix (universalMatrix G g) := by
      rw [map_sub, map_mul, map_mul]
    show (ι.mapMatrix (universalMatrix G g) * ι.mapMatrix (universalMatrix G h) -
      ι.mapMatrix (universalMatrix G h) * ι.mapMatrix (universalMatrix G g)).det ≠ 0
    rw [← e, ← RingHom.map_det]
    exact (map_ne_zero_iff _ hι).2 hgh)
  have hρ : evalRepresentation ρ = ι' :=
    map_universalRepresentation_injective fun x => map_evalRepresentation ρ x
  let ψ := evalRepresentation σ
  have hψ : ∀ x k l, ψ (universalMatrix G x k l) = (σ x).1 k l :=
    evalRepresentation_universalMatrix σ
  refine ⟨?_, fun h0 => h01 ((hψ g 0 1).symm.trans ((congrArg ψ h0).trans (map_zero ψ)))⟩
  refine AlgebraicIndependent.of_ringHom_of_comp_eq
    (ι.comp (characterRing G).val.toRingHom) ψ ?_ (hι.comp Subtype.val_injective)
    (RingHom.ext fun c => ((hσ _ c.2).trans (by rw [hρ]; rfl)).symm)
  have e : ψ ∘ ![universalMatrix G g 0 0, universalMatrix G g 0 1, universalMatrix G h 0 0] =
      ![(σ g).1 0 0, (σ g).1 0 1, (σ h).1 0 0] := by
    funext i
    fin_cases i
    exacts [hψ g 0 0, hψ g 0 1, hψ h 0 0]
  rw [e]
  exact hind

/-- The degree of an extension of domains is at most the number of elements over which the
fraction field is algebraic. -/
private lemma trdeg_le_of_algebraicHull_eq_top {C R : Type u} [CommRing C] [IsDomain C] [CommRing R]
    [IsDomain R] [Algebra C R] [FaithfulSMul C R] {S : Finset (FractionRing R)}
    (h : let := FractionRing.liftAlgebra C (FractionRing R)
      algebraicHull (FractionRing C) (S : Set (FractionRing R)) = ⊤) :
    Algebra.trdeg C R ≤ S.card := by
  let := FractionRing.liftAlgebra C (FractionRing R)
  have := FractionRing.isScalarTower_liftAlgebra C (FractionRing R)
  refine (trdeg_le_of_injective (IsScalarTower.toAlgHom C R (FractionRing R))
    (IsFractionRing.injective _ _)).trans ?_
  have : FaithfulSMul (FractionRing C) (FractionRing R) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (algebraMap (FractionRing C) (FractionRing R)).injective
  have := IsLocalization.isAlgebraic (FractionRing C) (nonZeroDivisors C)
  rw [← trdeg_add_eq C (FractionRing C) (A := FractionRing R), trdeg_eq_zero, zero_add]
  exact trdeg_le_card_of_algebraicHull_eq_top h

omit [IsDomain (representationRing G)] in
/-- All entries are algebraic over three of them and the traces. -/
private lemma entries_mem_of_traces {k K : Type*} [Field k] [Field K] [Algebra k K]
    (ρ : G →* SL(2, K)) (htr : ∀ x, (ρ x : Matrix (Fin 2) (Fin 2) K).trace ∈ (algebraMap k K).range)
    (hdet : ((ρ g : Matrix (Fin 2) (Fin 2) K) * ρ h - ρ h * ρ g).det ≠ 0)
    (h01 : (ρ g : Matrix (Fin 2) (Fin 2) K) 0 1 ≠ 0) {S : Set K}
    (hS : {(ρ g).1 0 0, (ρ g).1 0 1, (ρ h).1 0 0} ⊆ S) (x : G) (i j : Fin 2) :
    (ρ x : Matrix (Fin 2) (Fin 2) K) i j ∈ algebraicHull k S := by
  have htr₁ : ∀ x, (ρ x : Matrix (Fin 2) (Fin 2) K).trace ∈ algebraicHull k S := fun x => by
    obtain ⟨c, hc⟩ := htr x
    exact hc ▸ (algebraicHull k S).algebraMap_mem c
  have htr₂ : ∀ x y, ((ρ x : Matrix (Fin 2) (Fin 2) K) * ρ y).trace ∈ algebraicHull k S :=
    fun x y => by rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul]; exact htr₁ _
  obtain ⟨hX, hY⟩ := entries_mem_algebraicHull_of_traces (k := k) hdet h01 hS (htr₁ g) (htr₁ h)
    (htr₂ g h)
  exact entry_mem_of_trace_mul_mem hX hY hdet (htr₁ x) (htr₂ x g) (htr₂ x h) (by
    rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul]; exact htr₂ x (g * h)) i j

/-- If the representation algebra is a domain with a pair of invertible commutator determinant,
the transcendence degree of the character ring is less by three. -/
theorem trdeg_characterRing_add_three
    (hgh : (universalMatrix G g * universalMatrix G h -
      universalMatrix G h * universalMatrix G g).det ≠ 0) :
    Algebra.trdeg ℂ (characterRing G) + 3 = Algebra.trdeg ℂ (representationRing G) := by
  classical
  obtain ⟨hind, h01⟩ := algebraicIndependent_pairEntries hgh
  have : FaithfulSMul (characterRing G) (representationRing G) :=
    ⟨fun h => Subtype.ext (by simpa [Subalgebra.smul_def] using h 1)⟩
  let ι : representationRing G →+* FractionRing (representationRing G) := algebraMap _ _
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  let S : Finset (FractionRing (representationRing G)) := {ι (universalMatrix G g 0 0),
    ι (universalMatrix G g 0 1), ι (universalMatrix G h 0 0)}
  have hC : Algebra.trdeg (characterRing G) (representationRing G) = 3 := by
    refine le_antisymm ((trdeg_le_of_algebraicHull_eq_top (S := S) ?_).trans
      (by exact_mod_cast Finset.card_le_three)) (by simpa using hind.lift_cardinalMk_le_trdeg)
    let := FractionRing.liftAlgebra (characterRing G) (FractionRing (representationRing G))
    have := FractionRing.isScalarTower_liftAlgebra (characterRing G)
      (FractionRing (representationRing G))
    have hrange : ∀ c : characterRing G, ι c ∈
        (algebraMap (FractionRing (characterRing G))
          (FractionRing (representationRing G))).range :=
      fun c => ⟨algebraMap (characterRing G) _ c,
        (IsScalarTower.algebraMap_apply (characterRing G) (FractionRing (characterRing G))
          (FractionRing (representationRing G)) c).symm⟩
    have hall := entries_mem_of_traces (k := FractionRing (characterRing G)) (g := g) (h := h)
      ((Matrix.SpecialLinearGroup.map ι).comp (universalRepresentation G))
      (fun x => by
        rw [show ((Matrix.SpecialLinearGroup.map ι).comp (universalRepresentation G) x).1.trace =
          ι (traceElement G x) from (AddMonoidHom.map_trace ι (universalMatrix G x)).symm]
        exact hrange _)
      (by
        have e : ι.mapMatrix (universalMatrix G g * universalMatrix G h -
            universalMatrix G h * universalMatrix G g) = ι.mapMatrix (universalMatrix G g) *
            ι.mapMatrix (universalMatrix G h) -
            ι.mapMatrix (universalMatrix G h) * ι.mapMatrix (universalMatrix G g) := by
          rw [map_sub, map_mul, map_mul]
        show (ι.mapMatrix (universalMatrix G g) * ι.mapMatrix (universalMatrix G h) -
          ι.mapMatrix (universalMatrix G h) * ι.mapMatrix (universalMatrix G g)).det ≠ 0
        rw [← e, ← RingHom.map_det]
        exact (map_ne_zero_iff _ hι).2 hgh)
      ((map_ne_zero_iff _ hι).2 h01) (S := (S : Set _)) (by
        simp only [S, Finset.coe_insert, Finset.coe_singleton]
        exact subset_rfl)
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := representationRing G) z
    suffices hm : ∀ p, ι p ∈ algebraicHull (FractionRing (characterRing G))
      (S : Set (FractionRing (representationRing G))) from div_mem (hm a) (hm b)
    intro p
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
    induction p using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨d, hd⟩ := hrange (algebraMap ℂ _ c)
      exact hd ▸ (algebraicHull _ _).algebraMap_mem d
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | mul_X p x hp => rw [map_mul, map_mul]; exact mul_mem hp (hall x.1 x.2.1 x.2.2)
  rw [← trdeg_add_eq ℂ (characterRing G) (A := representationRing G), hC]

end Canon.CharacterVariety

end
