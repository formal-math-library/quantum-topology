/-
The faces with a mark and no fields are absent in BF theory.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.MarkedPathSeries
import Canon.FieldTheory.BVBFV.Interaction

/-!
# No constants in BF theory

An internal edge joins an `A` to a `B`.  In BF theory every vertex has two `A` and one `B`, so no
collapsed graph without fields has all its insertions joined: the constants of the faces with a
mark vanish.  Then the constant series of the collapses along a path vanish too.

## Main results

* `QuantisationTheory.BVBFV.markedVacuum_bf`: **the constants vanish.**
* `QuantisationTheory.BVBFV.constantSeries_eq_zero_of_markedVacuum`: so do the constant series.
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n q : ℕ} {P : PolarisedManifold n} {ι : Type}

section Joined

variable {V : Interaction n P.M ι} {G : GaugeData n P.M P.N} {k : ℕ} {τ : Fin k → V.Monomial}
  {S : List (G.variables ι).Point} {Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)}

/-- When every insertion is joined, the fields `A` and `B` among them are equally many. -/
theorem sum_field_sign_eq_zero (hQ : IsJoining V G τ S Q) (hall : ∀ h, (Q h).isSome = true) :
    ∑ h : HalfEdge V G τ S, (if h.field.isLeft then (1 : ℤ) else -1) = 0 := by
  refine Finset.sum_involution (fun h _ => (Q h).get (hall h)) (fun h _ => ?_) (fun h _ hne => ?_)
    (fun _ _ => Finset.mem_univ _) fun h _ => ?_
  · obtain ⟨-, ⟨i, hi, hi'⟩ | ⟨i, hi, hi'⟩, -⟩ := hQ h _ (Option.some_get (hall h)).symm <;>
      simp [hi, hi']
  · intro heq
    obtain ⟨-, ⟨i, hi, hi'⟩ | ⟨i, hi, hi'⟩, -⟩ := hQ h _ (Option.some_get (hall h)).symm <;>
      simp [heq, hi] at hi'
  · exact Option.get_of_mem _ (hQ h _ (Option.some_get (hall h)).symm).1

end Joined

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (b : Module.Basis ι ℝ 𝔤)
  (G : GaugeData n P.M P.N) (lam : P.PairForm q) (oN : Manifold.Orientation (𝓡 n) P.N)

/-- **The constants of the faces with a mark and no fields vanish in BF theory.** -/
theorem markedVacuum_bf [Fintype ι] (k' : ℕ) :
    markedVacuum (Interaction.bf n P.M b) G lam oN k' = 0 := by
  classical
  refine Finset.sum_eq_zero fun inA _ => Finset.sum_eq_zero fun τ _ =>
    Finset.sum_eq_zero fun Q hQ => Finset.sum_eq_zero fun h _ => if_neg fun hw => ?_
  have hall : ∀ g, (Q g).isSome = true := fun g => Option.ne_none_iff_isSome.1 fun hg => by
    have hmem : g ∈ externalInsertions (Interaction.bf n P.M b) G τ [] Q :=
      List.mem_filter.2 ⟨mem_insertionList g, by rw [hg]; rfl⟩
    rw [externalWord, List.map_eq_nil_iff] at hw
    rw [hw] at hmem
    exact List.not_mem_nil hmem
  have hsum := sum_field_sign_eq_zero (Finset.mem_filter.1 hQ).2.1 hall
  have : IsEmpty (Σ c : Fin (boundaryCount G ([] : List (G.variables ι).Point)),
      Fin (blockAt G ([] : List (G.variables ι).Point) c).2.length) :=
    ⟨fun c => absurd c.1.isLt (by simp [boundaryCount, boundaryPositions])⟩
  rw [Fintype.sum_sum_type, Finset.univ_eq_empty (α := Σ c : Fin (boundaryCount G
      ([] : List (G.variables ι).Point)),
      Fin (blockAt G ([] : List (G.variables ι).Point) c).2.length), Finset.sum_empty, add_zero,
    Fintype.sum_sigma] at hsum
  have hone : ∀ v, (∑ j, if (HalfEdge.field (G := G) (l := ([] : List (G.variables ι).Point))
      (τ := τ) (Sum.inl ⟨v, j⟩)).isLeft then (1 : ℤ) else -1) = 1 := fun v => by
    show (∑ j : Fin 3, if ((Interaction.bf n P.M b).field (τ v) j).isLeft then (1 : ℤ) else -1) = 1
    simp [Fin.sum_univ_three, Interaction.bf]
  rw [Finset.sum_congr rfl fun v _ => hone v] at hsum
  simp at hsum
  omega

variable {b G lam oN} {V : Interaction n P.M ι} [Fintype ι]
  (τ : ℕ → ℕ → List ((G.boundaryData G.eta).variables ι).Point →
    List (StateRing × List ((G.boundaryData G.eta).variables ι).Point))
  {η : ℝ → P.PairForm n} {mτ : ℕ → List ((G.boundaryData G.eta).variables ι).Point → ℕ}
  (hτ : ∀ (K : ℕ) (S : List ((G.boundaryData G.eta).variables ι).Point),
    (∀ i, mτ K S ≤ i → τ K i S = []) ∧
      ∀ g ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing, ∀ t : ℝ,
        listKernelValue (markedKernel V (G.boundaryData (η t)) lam oN K S) g =
          ∑ i ∈ Finset.range (mτ K S), t ^ i • listKernelValue (τ K i S) g)

include hτ in
/-- **Without constants at every parameter the constant series along the path vanish.** -/
theorem constantSeries_eq_zero_of_markedVacuum (hn : n ≠ 0) (h3 : ∀ t, 3 ≤ V.arity t)
    (hincl : G.incl = P.incl) (heta : ∀ t, IsSmoothOnTwoPoints P (η t)) (hA : IsClopen G.aPart)
    (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n)
    (hwords : ∀ t, HasBoundedWords V { G with eta := η t })
    {L : ℕ → OperatorCoefficients n P.N ι} (hL : IsPolynomialGenerator G.aPart L)
    (hLt : ∀ t, timeCoefficient L t = markedCoefficient V { G with eta := η t } hA lam oN)
    (hvac : ∀ t k, markedVacuum V { G with eta := η t } lam oN k = 0)
    {z : ℕ → LaurentSeries ℂ}
    (himage : ∀ i, ∀ F ∈ boundedSymmetricFunctionals n P.N ι G.Res G.aPart G.deg,
      IsFormalImage (markedPathSeries G τ i) F
        (functionalOfValues (seriesOperator oN (L i) F) + z i • F)) (i : ℕ) :
    z i = 0 := by
  classical
  ext e
  set u := unitFunctional (G.variables ι) with hu
  have hmem := unitFunctional_mem (ι := ι) G
  obtain ⟨c, hc⟩ := hmem.1.2
  obtain ⟨Q, B₁, hQ, hev⟩ :=
    exists_finset_markedPathSeries G τ V hτ hn h3 hmem.1.1 hc (lam := lam) (oN := oN) [] e
  obtain ⟨B₂, hB₂⟩ :=
    (seriesOperator_timeCoefficient (oN := oN) hL hmem.1.1 hc 1 [] e).1.bddAbove
  set B := max (i + 1) (max B₁ (B₂ + 1))
  set x : ℕ → ℂ := fun k => (∑ p ∈ Q, (PowerSeries.coeff p.2
    (markedPathSeries G τ k (orderPart u p.1) [])).coeff e) - seriesOperator oN (L k) u [] e
  have hx : (z i).coeff e = x i := by
    have h := (himage i u hmem [] e).2
    rw [finsum_eq_finsetSum_of_support_subset (s := Q) _ fun p hp =>
        Finset.mem_coe.2 (hQ i p hp).1,
      Pi.add_apply, HahnSeries.coeff_add, Pi.smul_apply, smul_eq_mul,
      coeff_functionalOfValues_seriesOperator (hL.simple i) hmem.1.1 hc] at h
    simp only [hu, unitFunctional, if_true, mul_one] at h
    simp only [x]
    rw [← h, hu]
    ring_nf
  rw [HahnSeries.coeff_zero, hx]
  refine eq_zero_of_forall_sum_pow (B := B) (fun t => ?_) (lt_of_lt_of_le (Nat.lt_succ_self i)
    (le_max_left _ _))
  have h := (isFormalImage_markedSeries (V := V) (oN := oN) (G := { G with eta := η t })
    hincl (heta t) hA hlam hq h3 (hwords t) hn (z := 0)
    (fun e => by simp [hvac t]) hmem [] e).2
  rw [zero_smul, add_zero,
    coeff_functionalOfValues_seriesOperator (isSimpleGenerator_markedCoefficient (G :=
      { G with eta := η t }) hincl (heta t) hA hlam hq h3 (hwords t)) hmem.1.1 hc, ← hLt t,
    (seriesOperator_timeCoefficient (oN := oN) hL hmem.1.1 hc t [] e).2,
    finsum_eq_finsetSum_of_support_subset (s := Q) _ (hev t).1,
    finsum_eq_finsetSum_of_support_subset (s := Finset.range B)
      (fun k => (t : ℂ) ^ k * seriesOperator oN (L k) u [] e) fun k hk =>
        Finset.mem_coe.2 (Finset.mem_range.2 (lt_of_le_of_lt (hB₂ (by
          simpa [Function.mem_support] using right_ne_zero_of_mul hk)) (by omega))),
    Finset.sum_congr rfl fun p _ => (hev t).2 p, Finset.sum_comm,
    Finset.sum_subset (Finset.range_mono (show B₁ ≤ B by omega)) fun k _ hk =>
      Finset.sum_eq_zero fun p _ => by
        by_contra hne
        exact hk (Finset.mem_range.2 (hQ k p (right_ne_zero_of_mul hne)).2)] at h
  simp only [x, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [h, sub_self]

end QuantisationTheory.BVBFV
