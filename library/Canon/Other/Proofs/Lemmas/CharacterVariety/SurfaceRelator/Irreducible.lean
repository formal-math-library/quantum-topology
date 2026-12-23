import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.GenericPoint
import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.Reduced
import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.SurfaceWord
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# The representation ring of a surface group is a domain

Every minimal prime of the representations of a handle word is the kernel of evaluation at one
generic point, so there is only one: over every field the representations form an irreducible
variety. Over `ℂ` the ring is also reduced, so it is a domain. In particular this holds for closed
orientable surfaces of genus at least two.
-/

open Matrix Set Polynomial
open scoped MatrixGroups

namespace Canon.CharacterVariety.Relator

open Canon.SurfaceWord (orientableWord)

universe u v w

variable {k : Type w} [Field k] {τ : Type u} [Fintype τ] {s : FreeGroup τ} {N : ℕ}

variable (k) in
omit [Fintype τ] in
/-- The universal parameters: the variables, in the field of rational functions. -/
noncomputable def universalParams (x : (τ × Fin 3) ⊕ Fin 3) :
    FractionRing (MvPolynomial ((τ × Fin 3) ⊕ Fin 3) k) :=
  algebraMap (MvPolynomial ((τ × Fin 3) ⊕ Fin 3) k) _ (MvPolynomial.X x)

variable (k) in
omit [Fintype τ] in
/-- The prime of the generic point of the representations of a handle word. -/
noncomputable def genericIdeal (s : FreeGroup τ) : Ideal (EntryRing k (Fin 2 ⊕ τ)) :=
  Ideal.comap (MvPolynomial.aeval (R := k) fun x => genericEntry s (universalParams k) x)
    (Ideal.span {quadric s (universalParams k (τ := τ))})

/-- Evaluation at a point with the full number of parameters has the generic prime as kernel. -/
theorem IsFullPoint.ker_evalTuple {K : Type v} [Field K] [Algebra k K]
    {ρ : Fin 2 ⊕ τ → SL(2, K)} (h : IsFullPoint k s ρ) (hD : restDet s (restParams ρ) ≠ 0) :
    RingHom.ker (evalTuple k ρ) = genericIdeal k s := by
  have hinj := algebraicIndependent_iff_injective_aeval.1 (h.algebraicIndependent_pointParams hD)
  let φ : FractionRing (MvPolynomial ((τ × Fin 3) ⊕ Fin 3) k) →ₐ[k] K :=
    IsFractionRing.liftAlgHom hinj
  have hφv : φ.toRingHom ∘ universalParams k =
      pointParams s ρ := funext fun x => by
    simp [φ, universalParams]
  have hrange : ∀ z, φ z ∈ IntermediateField.adjoin k (Set.range (pointParams s ρ)) := fun z => by
    obtain ⟨a, b, -, rfl⟩ :=
      IsFractionRing.div_surjective (A := MvPolynomial ((τ × Fin 3) ⊕ Fin 3) k) z
    suffices hm : ∀ f, φ (algebraMap (MvPolynomial ((τ × Fin 3) ⊕ Fin 3) k) _ f) ∈
        IntermediateField.adjoin k (Set.range (pointParams s ρ)) by
      rw [map_div₀]
      exact div_mem (hm a) (hm b)
    intro f
    rw [show φ (algebraMap (MvPolynomial ((τ × Fin 3) ⊕ Fin 3) k) _ f) =
      MvPolynomial.aeval (pointParams s ρ) f by simp [φ, IsFractionRing.liftAlgHom_apply]]
    exact IntermediateField.algebra_adjoin_le_adjoin k _
      (Algebra.adjoin_range_eq_range_aeval k (pointParams s ρ) ▸ ⟨f, rfl⟩)
  set Q := quadric s (universalParams k (τ := τ)) with hQ
  have hmap : Q.map φ.toRingHom = quadric s (pointParams s ρ) := by
    rw [hQ, map_quadric, hφv]
  obtain ⟨hq, hent⟩ := h.eval_genericEntry hD
  have hmonic : Q.Monic := by rw [hQ, quadric]; monicity!
  have hdeg : Q.natDegree = 2 := by rw [hQ, quadric]; compute_degree!
  have hirr : Irreducible Q :=
    (hmonic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).2
      (Multiset.eq_zero_of_forall_notMem fun z hz => by
        have h0 : Q.IsRoot z := (mem_roots hmonic.ne_zero).1 hz
        refine h.eval_quadric_ne_zero hD (hrange z) ?_
        have h1 : φ (Q.eval z) = 0 := by rw [h0, map_zero]
        rw [← hmap, eval_map, show φ z = φ.toRingHom z from rfl, eval₂_at_apply]
        exact h1)
  let ψ : (FractionRing (MvPolynomial ((τ × Fin 3) ⊕ Fin 3) k))[X] →+* K :=
    eval₂RingHom φ.toRingHom ((ρ (Sum.inl 0) : Matrix (Fin 2) (Fin 2) K) 1 0)
  have hψ : RingHom.ker ψ = Ideal.span {Q} := by
    refine ((PrincipalIdealRing.isMaximal_of_irreducible hirr).eq_of_le
      (RingHom.ker_ne_top ψ) ?_).symm
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    change eval₂ φ.toRingHom _ Q = 0
    rw [← eval_map, hmap]
    exact hq
  have heval : ∀ f, evalTuple k ρ f =
      ψ (MvPolynomial.aeval (R := k) (fun x => genericEntry s (universalParams k) x) f) :=
    fun f => by
    induction f using MvPolynomial.induction_on with
    | C c =>
      simp [ψ, evalTuple, Polynomial.algebraMap_apply]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p x hp =>
      simp only [map_mul, hp, MvPolynomial.aeval_X]
      refine congrArg _ ?_
      change evalTuple k ρ (MvPolynomial.X (x.1, x.2.1, x.2.2)) = eval₂ φ.toRingHom _ _
      rw [evalTuple_X, ← eval_map, map_genericEntry, hφv]
      exact (hent x).symm
  ext f
  rw [RingHom.mem_ker, heval, ← RingHom.mem_ker, hψ, genericIdeal, Ideal.mem_comap]

omit [Fintype τ] in
/-- A set over which the entries of the point of a prime are algebraic spans the fraction field. -/
theorem algebraicHull_eq_top_of_primePoint {σ : Type u} {P : Ideal (EntryRing k σ)} [P.IsPrime]
    {S : Set (FractionRing (EntryRing k σ ⧸ P))}
    (h : ∀ x, primePoint P (MvPolynomial.X x) ∈ algebraicHull k S) : algebraicHull k S = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := EntryRing k σ ⧸ P) z
  suffices hmem : ∀ f : EntryRing k σ, primePoint P f ∈ algebraicHull k S by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact div_mem (hmem a) (hmem b)
  intro f
  induction f using MvPolynomial.induction_on with
  | C c => simp [-MvPolynomial.algebraMap_eq]
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (h i)

/-- If some tuple over the field gives `s` a trace other than `2`, the representations of the
handle word on `s` have only one minimal prime. -/
theorem eq_genericIdeal_of_mem_minimalPrimes (hs : HasParameterBound k s N)
    (hN : N + 4 < 3 * Fintype.card τ + 3) {ρ₀ : τ → SL(2, k)}
    (h00 : ∀ i, (ρ₀ i : Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0)
    (htr : (FreeGroup.lift ρ₀ s : Matrix (Fin 2) (Fin 2) k).trace ≠ 2)
    {P : Ideal (EntryRing k (Fin 2 ⊕ τ))} (hP : P ∈ (relatorIdeal k (handleWord s)).minimalPrimes) :
    P = genericIdeal k s := by
  have := hP.1.1
  have hdet := le_ker_primePoint ((detIdeal_le_relatorIdeal _).trans hP.1.2)
  have htrdeg := trdeg_quotient_minimalPrime hs hN hP
  have hfull : IsFullPoint k s (pointTuple (primePoint P) hdet) :=
    { relation := lift_pointTuple_eq_one _ (le_ker_primePoint hP.1.2)
      rest_ne_one := (trdeg_quotient_handle hs hN hP.1.2).2 htrdeg
      hull_eq_top := fun S hS => algebraicHull_eq_top_of_primePoint fun x => hS x.1 x.2.1 x.2.2
      le_trdeg := htrdeg.ge.trans (trdeg_le_of_injective
        (IsScalarTower.toAlgHom k (EntryRing k (Fin 2 ⊕ τ) ⧸ P) _)
        (IsFractionRing.injective _ _)) }
  rw [← hfull.ker_evalTuple (hfull.restDet_ne_zero h00 htr), evalTuple_pointTuple,
    ker_primePoint]

omit [Fintype τ] in
/-- Representations of a handle word exist: the trivial one. -/
theorem relatorIdeal_handle_ne_top : relatorIdeal k (handleWord s) ≠ ⊤ := fun htop => by
  have h := relatorIdeal_le_ker (k := k) (r := handleWord s) (R := k) (ρ := fun _ => 1)
    (by simp [lift_handleWord, show FreeGroup.lift (fun _ : τ => (1 : SL(2, k))) s = 1 from
      DFunLike.congr_fun (FreeGroup.ext_hom _ (1 : FreeGroup τ →* SL(2, k)) fun i => by simp) s])
  exact RingHom.ker_ne_top _ (top_le_iff.1 (htop.symm.le.trans h))

/-- If some tuple over the field gives `s` a trace other than `2`, the representations of the
handle word on `s` form an irreducible variety: their ideal has prime radical. -/
theorem isPrime_radical_relatorIdeal_handle (hs : HasParameterBound k s N)
    (hN : N + 4 < 3 * Fintype.card τ + 3) {ρ₀ : τ → SL(2, k)}
    (h00 : ∀ i, (ρ₀ i : Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0)
    (htr : (FreeGroup.lift ρ₀ s : Matrix (Fin 2) (Fin 2) k).trace ≠ 2) :
    (relatorIdeal k (handleWord s)).radical.IsPrime := by
  obtain ⟨⟨P, hP⟩⟩ := Ideal.nonempty_minimalPrimes (relatorIdeal_handle_ne_top (k := k) (s := s))
  have h : ∀ {Q}, Q ∈ (relatorIdeal k (handleWord s)).minimalPrimes → Q = genericIdeal k s :=
    fun hQ => eq_genericIdeal_of_mem_minimalPrimes hs hN h00 htr hQ
  have hall : (relatorIdeal k (handleWord s)).minimalPrimes = {P} :=
    Set.Subset.antisymm (fun Q hQ => (h hQ).trans (h hP).symm)
      (Set.singleton_subset_iff.2 hP)
  rw [← Ideal.sInf_minimalPrimes, hall, sInf_singleton]
  exact hP.1.1

/-- If some complex tuple gives `s` a trace other than `2`, the representations of the handle word
on `s` form an irreducible reduced variety. -/
theorem isPrime_relatorIdeal_handle (hs : HasParameterBound ℂ s N)
    (hN : N + 4 < 3 * Fintype.card τ + 3) {ρ₀ : τ → SL(2, ℂ)}
    (h00 : ∀ i, (ρ₀ i : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0)
    (htr : (FreeGroup.lift ρ₀ s : Matrix (Fin 2) (Fin 2) ℂ).trace ≠ 2) :
    (relatorIdeal ℂ (handleWord s)).IsPrime := by
  have hrad : (relatorIdeal ℂ (handleWord s)).IsRadical :=
    (Ideal.isRadical_iff_quotient_reduced _).2 (isReduced_quotient_handle hs hN)
  rw [← hrad.radical]
  exact isPrime_radical_relatorIdeal_handle hs hN h00 htr

omit [Fintype τ] in
/-- Relabelling the generators of a handle word gives an isomorphic group. -/
noncomputable def mapHandleGroupEquiv {σ' : Type u} (s : FreeGroup τ) (e : Fin 2 ⊕ τ ≃ σ') :
    PresentedGroup {handleWord s} ≃* PresentedGroup {FreeGroup.map e (handleWord s)} :=
  (PresentedGroup.equivPresentedGroup {handleWord s} e).trans
    (QuotientGroup.quotientMulEquivOfEq (by rw [Set.image_singleton]; rfl))

omit [Fintype τ] in
/-- In genus at least one some tuple over the field gives the surface relator a trace other
than `2`. -/
theorem exists_trace_orientableWord_ne_two (n : ℕ) :
    ∃ ρ₀ : Fin (n + 1) × Fin 2 → SL(2, k), (∀ i, (ρ₀ i : Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0) ∧
      (FreeGroup.lift ρ₀ (orientableWord (n + 1)) : Matrix (Fin 2) (Fin 2) k).trace ≠ 2 := by
  let A : SL(2, k) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let B : SL(2, k) := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  refine ⟨fun i => if i.1 = 0 then (if i.2 = 0 then A else B) else 1, fun i => ?_, ?_⟩
  · show ((if i.1 = 0 then (if i.2 = 0 then A else B) else 1 : SL(2, k)) :
      Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0
    split_ifs <;> simp [A, B]
  · have h : FreeGroup.lift (fun i : Fin (n + 1) × Fin 2 =>
        if i.1 = 0 then (if i.2 = 0 then A else B) else 1) (orientableWord (n + 1)) =
        A * B * A⁻¹ * B⁻¹ := by
      simp [orientableWord, List.ofFn_succ, commutatorElement_def, map_list_prod, List.map_ofFn,
        Function.comp_def, Fin.succ_ne_zero, List.prod_eq_one]
    have hA : (A : Matrix (Fin 2) (Fin 2) k) = !![1, 1; 0, 1] := rfl
    have hB : (B : Matrix (Fin 2) (Fin 2) k) = !![1, 0; 1, 1] := rfl
    rw [h, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
      SpecialLinearGroup.coe_inv, SpecialLinearGroup.coe_inv, hA, hB, Matrix.adjugate_fin_two_of,
      Matrix.adjugate_fin_two_of, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two,
      Matrix.trace_fin_two_of]
    intro h3
    exact one_ne_zero (α := k) (by linear_combination h3)

/-- The representation ring of the group of a handle word, relabelled, is a domain. -/
theorem isDomain_representationRing_map {σ' : Type u} (hs : HasParameterBound ℂ s N)
    (hN : N + 4 < 3 * Fintype.card τ + 3) {ρ₀ : τ → SL(2, ℂ)}
    (h00 : ∀ i, (ρ₀ i : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0)
    (htr : (FreeGroup.lift ρ₀ s : Matrix (Fin 2) (Fin 2) ℂ).trace ≠ 2) (e : Fin 2 ⊕ τ ≃ σ') :
    IsDomain (representationRing (PresentedGroup {FreeGroup.map e (handleWord s)})) := by
  have := isPrime_relatorIdeal_handle hs hN h00 htr
  exact ((representationRingCongr (mapHandleGroupEquiv s e)).symm.trans
    (representationRingEquiv (handleWord s))).toMulEquiv.isDomain _

/-- The representation ring of the group of a closed orientable surface of genus at least two is a
domain. -/
theorem isDomain_representationRing_orientableWord {g : ℕ} (hg : 2 ≤ g) :
    IsDomain (representationRing (PresentedGroup {orientableWord g})) := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 + 1 := ⟨g - 2, by omega⟩
  rw [← map_firstHandleEquiv]
  obtain ⟨ρ₀, h00, htr⟩ := exists_trace_orientableWord_ne_two (k := ℂ) k
  exact isDomain_representationRing_map (hasParameterBound_orientableWord (k + 1))
    (by simp only [Fintype.card_prod, Fintype.card_fin]; omega) h00 htr _

end Canon.CharacterVariety.Relator
