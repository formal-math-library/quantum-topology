import Canon.Other.Proofs.Lemmas.Algebra.CompleteIntersection.Criterion
import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.Jacobian

/-!
# The representation ring of a handle relator is reduced

If the solutions of `s = 1` in `m` variables have fewer than `3 m - 1` parameters, the equations
of the representations of `⟨x, y, rest | x y x⁻¹ y⁻¹ s⟩` are locally a complete intersection with
independent differentials at the generic points, so the representation ring is reduced.
-/

open Matrix MvPolynomial
open scoped MatrixGroups

namespace Canon.CharacterVariety.Relator

universe u w

variable {k : Type w} [Field k] {σ : Type u}

/-- The representation at the point of a prime, with values in the fraction field. -/
noncomputable def primePoint (P : Ideal (EntryRing k σ)) [P.IsPrime] :
    EntryRing k σ →ₐ[k] FractionRing (EntryRing k σ ⧸ P) :=
  (IsScalarTower.toAlgHom k (EntryRing k σ ⧸ P) _).comp (Ideal.Quotient.mkₐ k P)

theorem ker_primePoint (P : Ideal (EntryRing k σ)) [P.IsPrime] :
    RingHom.ker (primePoint P) = P := by
  ext f
  simp [primePoint, Ideal.Quotient.eq_zero_iff_mem]

/-- A prime containing an ideal has it in the kernel of its point. -/
theorem le_ker_primePoint {I P : Ideal (EntryRing k σ)} [P.IsPrime] (h : I ≤ P) :
    I ≤ RingHom.ker (primePoint P) :=
  h.trans (ker_primePoint P).ge

/-- If the entries of the point of a prime are algebraic over a finite set, the quotient by the
prime has at most that transcendence degree. -/
theorem trdeg_quotient_le {P : Ideal (EntryRing k σ)} [P.IsPrime]
    {S : Finset (FractionRing (EntryRing k σ ⧸ P))}
    (h : ∀ x, primePoint P (X x) ∈ algebraicHull k
      (S : Set (FractionRing (EntryRing k σ ⧸ P)))) :
    Algebra.trdeg k (EntryRing k σ ⧸ P) ≤ S.card := by
  have htop : algebraicHull k (S : Set (FractionRing (EntryRing k σ ⧸ P))) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := EntryRing k σ ⧸ P) z
    suffices hmem : ∀ f : EntryRing k σ, primePoint P f ∈ algebraicHull k
        (S : Set (FractionRing (EntryRing k σ ⧸ P))) by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact div_mem (hmem a) (hmem b)
    intro f
    induction f using MvPolynomial.induction_on with
    | C c => simp [-MvPolynomial.algebraMap_eq]
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p i hp => simpa using mul_mem hp (h i)
  exact (trdeg_le_of_injective (IsScalarTower.toAlgHom k (EntryRing k σ ⧸ P) _)
    (IsFractionRing.injective _ _)).trans (trdeg_le_card_of_algebraicHull_eq_top htop)

variable {τ : Type u} [Fintype τ] (s : FreeGroup τ)

variable (k) in
/-- The equations of a handle relator that generate the relator ideal near every zero: the
determinants and three entries of the relator. -/
noncomputable def handleEquations : (Fin 2 ⊕ τ) ⊕ Fin 3 → EntryRing k (Fin 2 ⊕ τ) :=
  Sum.elim (fun i => (entryMatrix k i).det - 1)
    ![wordLift k (handleWord s) 0 0 - 1, wordLift k (handleWord s) 0 1,
      wordLift k (handleWord s) 1 0]

omit [Fintype τ] in
theorem handleEquations_mem (i : (Fin 2 ⊕ τ) ⊕ Fin 3) :
    handleEquations k s i ∈ relatorIdeal k (handleWord s) := by
  rcases i with i | i
  · exact detIdeal_le_relatorIdeal _ (Ideal.subset_span ⟨i, rfl⟩)
  · refine Ideal.mem_sup_right ?_
    fin_cases i
    · exact Ideal.subset_span ⟨(0, 0), by simp [handleEquations]⟩
    · exact Ideal.subset_span ⟨(0, 1), by simp [handleEquations]⟩
    · exact Ideal.subset_span ⟨(1, 0), by simp [handleEquations]⟩

omit [Fintype τ] in
/-- The lifted relator matrix has determinant `1` modulo the determinant equations. -/
theorem det_wordLift_mem {σ : Type u} (r : FreeGroup σ) :
    wordLift k r 0 0 * wordLift k r 1 1 - wordLift k r 0 1 * wordLift k r 1 0 - 1 ∈
      detIdeal k σ := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have h := (FreeGroup.lift (genericTuple k) r).2
  rw [Matrix.det_fin_two] at h
  simp only [map_sub, map_mul, map_one, wordLift, Function.surjInv_eq Ideal.Quotient.mk_surjective,
    h, sub_self]

omit [Fintype τ] in
/-- Near every zero the equations generate the relator ideal. -/
theorem exists_notMem_mul_mem_span {m : Ideal (EntryRing k (Fin 2 ⊕ τ))} (hm : m.IsMaximal)
    (hle : relatorIdeal k (handleWord s) ≤ m) {g : EntryRing k (Fin 2 ⊕ τ)}
    (hg : g ∈ relatorIdeal k (handleWord s)) :
    ∃ u ∉ m, u * g ∈ Ideal.span (Set.range (handleEquations k s)) := by
  set J := Ideal.span (Set.range (handleEquations k s))
  set w := wordLift k (handleWord s) 0 0
  have hdet : detIdeal k (Fin 2 ⊕ τ) ≤ J := Ideal.span_le.2 fun _ ⟨i, hi⟩ =>
    hi ▸ Ideal.subset_span ⟨Sum.inl i, rfl⟩
  have h0 : w - 1 ∈ J := Ideal.subset_span ⟨Sum.inr 0, rfl⟩
  have h1 : wordLift k (handleWord s) 0 1 ∈ J := Ideal.subset_span ⟨Sum.inr 1, rfl⟩
  have h2 : wordLift k (handleWord s) 1 0 ∈ J := Ideal.subset_span ⟨Sum.inr 2, rfl⟩
  have hwm : w ∉ m := fun hw => hm.ne_top <| (Ideal.eq_top_iff_one m).2 <| by
    have h : w - 1 ∈ m := hle (handleEquations_mem s (Sum.inr 0))
    simpa using m.sub_mem hw h
  refine ⟨w, hwm, ?_⟩
  suffices relatorIdeal k (handleWord s) ≤ Submodule.comap (LinearMap.mulLeft _ w) J from this hg
  refine sup_le (fun x hx => J.mul_mem_left w (hdet hx)) (Ideal.span_le.2 ?_)
  rintro _ ⟨⟨a, b⟩, rfl⟩
  change w * _ ∈ J
  fin_cases a <;> fin_cases b
  · exact J.mul_mem_left w (by simpa using h0)
  · exact J.mul_mem_left w (by simpa using h1)
  · exact J.mul_mem_left w (by simpa using h2)
  · have e : w * (wordLift k (handleWord s) 1 1 - 1) =
        (w * wordLift k (handleWord s) 1 1 -
          wordLift k (handleWord s) 0 1 * wordLift k (handleWord s) 1 0 - 1) +
        wordLift k (handleWord s) 0 1 * wordLift k (handleWord s) 1 0 - (w - 1) := by ring
    simpa [e] using J.sub_mem (J.add_mem (hdet (det_wordLift_mem _)) (J.mul_mem_left _ h2)) h0

variable {s} {N : ℕ}

/-- A prime of the representations of a handle word has quotient of transcendence degree at most
`3 m + 3`; at equality the rest of the relator is not `1` at its point. -/
theorem trdeg_quotient_handle (hs : HasParameterBound k s N) (hN : N + 4 < 3 * Fintype.card τ + 3)
    {P : Ideal (EntryRing k (Fin 2 ⊕ τ))} [P.IsPrime] (hP : relatorIdeal k (handleWord s) ≤ P) :
    Algebra.trdeg k (EntryRing k (Fin 2 ⊕ τ) ⧸ P) ≤ (3 * Fintype.card τ + 3 : ℕ) ∧
      (Algebra.trdeg k (EntryRing k (Fin 2 ⊕ τ) ⧸ P) = (3 * Fintype.card τ + 3 : ℕ) →
        FreeGroup.lift (fun t => pointTuple (primePoint P)
          (le_ker_primePoint ((detIdeal_le_relatorIdeal _).trans hP)) (Sum.inr t)) s ≠ 1) := by
  classical
  have hker := le_ker_primePoint hP
  obtain ⟨S, hS, hcases⟩ := exists_tupleIn_handleWord hs (lift_pointTuple_eq_one _ hker)
  have hle : Algebra.trdeg k (EntryRing k (Fin 2 ⊕ τ) ⧸ P) ≤ (S.card : Cardinal) :=
    trdeg_quotient_le fun x => hS x.1 x.2.1 x.2.2
  refine ⟨?_, fun heq hone => ?_⟩
  · rcases hcases with ⟨-, hc⟩ | ⟨-, hc⟩
    · exact hle.trans (Nat.cast_le.2 (hc.trans hN.le))
    · exact hle.trans (Nat.cast_le.2 hc)
  · rcases hcases with ⟨-, hc⟩ | ⟨hne, -⟩
    · exact absurd (Nat.cast_le.1 (heq ▸ hle)) (by omega)
    · exact hne hone

theorem card_entries_eq :
    Fintype.card ((Fin 2 ⊕ τ) × Fin 2 × Fin 2) =
      3 * Fintype.card τ + 3 + Fintype.card ((Fin 2 ⊕ τ) ⊕ Fin 3) := by
  simp
  omega

/-- The quotient of the ring of entries by the relator ideal of a handle word satisfies the
dimension hypothesis of the criterion for complete intersections. -/
theorem trdeg_add_card_le (hs : HasParameterBound k s N) (hN : N + 4 < 3 * Fintype.card τ + 3)
    (P : Ideal (EntryRing k (Fin 2 ⊕ τ))) (hP : P.IsPrime)
    (hle : relatorIdeal k (handleWord s) ≤ P) :
    Algebra.trdeg k (EntryRing k (Fin 2 ⊕ τ) ⧸ P) + Fintype.card ((Fin 2 ⊕ τ) ⊕ Fin 3) ≤
      Fintype.card ((Fin 2 ⊕ τ) × Fin 2 × Fin 2) := by
  rw [card_entries_eq, Nat.cast_add]
  exact add_le_add (trdeg_quotient_handle hs hN hle).1 le_rfl

/-- The ring of representations of a handle relator is reduced. -/
theorem isReduced_quotient_handle (hs : HasParameterBound ℂ s N)
    (hN : N + 4 < 3 * Fintype.card τ + 3) :
    IsReduced (EntryRing ℂ (Fin 2 ⊕ τ) ⧸ relatorIdeal ℂ (handleWord s)) := by
  classical
  refine Canon.Lemmas.CompleteIntersection.isReduced_quotient_of_jacobian
    (f := handleEquations ℂ s) (handleEquations_mem s)
    (fun m hm hle g hg => exists_notMem_mul_mem_span s hm hle hg)
    (trdeg_add_card_le hs hN) fun P hP hle heq a ha => ?_
  have htr : Algebra.trdeg ℂ (EntryRing ℂ (Fin 2 ⊕ τ) ⧸ P) = (3 * Fintype.card τ + 3 : ℕ) := by
    rw [card_entries_eq, Nat.cast_add] at heq
    exact Cardinal.eq_of_add_eq_add_right heq Cardinal.natCast_lt_aleph0
  have hne := (trdeg_quotient_handle hs hN hle).2 htr
  have hdet := le_ker_primePoint ((detIdeal_le_relatorIdeal _).trans hle)
  set ρ := pointTuple (primePoint P) hdet
  have hρ : evalTuple ℂ ρ = primePoint P := evalTuple_pointTuple _ hdet
  have h1 : FreeGroup.lift ρ (handleWord s) = 1 :=
    lift_pointTuple_eq_one _ (le_ker_primePoint hle)
  have hxy : ρ (Sum.inl 0) * ρ (Sum.inl 1) ≠ ρ (Sum.inl 1) * ρ (Sum.inl 0) := fun e => hne <| by
    rw [lift_handleWord, e] at h1
    simpa using h1
  have hz := eq_zero_of_forall_differential h1 hxy (fun i => primePoint P (a (Sum.inl i)))
    (primePoint P (a (Sum.inr 0))) (primePoint P (a (Sum.inr 1))) (primePoint P (a (Sum.inr 2)))
    fun j => by
      have hj := (ker_primePoint P).ge (ha j)
      rw [RingHom.mem_ker, Fintype.sum_sum_type, Fin.sum_univ_three] at hj
      simp only [handleEquations, Sum.elim_inl, Sum.elim_inr, map_add, map_sum, map_mul,
        Matrix.cons_val] at hj
      rw [hρ]
      simp only [add_assoc] at hj ⊢
      exact hj
  intro i
  rw [← ker_primePoint P, RingHom.mem_ker]
  rcases i with i | i
  · exact hz.1 i
  · fin_cases i
    exacts [hz.2.1, hz.2.2.1, hz.2.2.2]

/-- The representation ring of the group of a handle relator is reduced. -/
theorem isReduced_representationRing_handle (hs : HasParameterBound ℂ s N)
    (hN : N + 4 < 3 * Fintype.card τ + 3) :
    IsReduced (representationRing (PresentedGroup {handleWord s})) := by
  have := isReduced_quotient_handle hs hN
  exact isReduced_of_injective (representationRingEquiv (handleWord s))
    (representationRingEquiv (handleWord s)).injective

/-- Every minimal prime of the representations of a handle relator has the full number of
parameters. -/
theorem trdeg_quotient_minimalPrime (hs : HasParameterBound k s N)
    (hN : N + 4 < 3 * Fintype.card τ + 3) {P : Ideal (EntryRing k (Fin 2 ⊕ τ))}
    (hP : P ∈ (relatorIdeal k (handleWord s)).minimalPrimes) :
    Algebra.trdeg k (EntryRing k (Fin 2 ⊕ τ) ⧸ P) = (3 * Fintype.card τ + 3 : ℕ) := by
  have h := Canon.Lemmas.CompleteIntersection.trdeg_add_card_eq_of_mem_minimalPrimes
    (f := handleEquations k s) (handleEquations_mem s)
    (fun m hm hle g hg => exists_notMem_mul_mem_span s hm hle hg) (trdeg_add_card_le hs hN) hP
  rw [card_entries_eq, Nat.cast_add] at h
  exact Cardinal.eq_of_add_eq_add_right h Cardinal.natCast_lt_aleph0

end Canon.CharacterVariety.Relator
