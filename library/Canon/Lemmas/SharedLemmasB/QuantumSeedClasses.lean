/-
Quantum seeds of Muller and quantum seeds of Berenstein and Zelevinsky have the same mutation
classes and the same quantum cluster algebras.
-/
import Canon.Cluster.ToricSeedAlgebra
import Canon.Lemmas.Cluster.ToricSeedClass

/-!
# Mutation classes of quantum seeds

A quantum seed of skew-symmetric type consists of an exchange matrix, a compatibility matrix and a
toric frame, `Cluster.QuantumSeed`. A quantum seed of Berenstein and Zelevinsky is a pair of a
toric frame and an exchange matrix up to relabelling, `Cluster.ToricSeed`. In the skew field of
fractions of a quantum torus the first kind gives the second one, with the same toric frame and the
opposite exchange matrix. Mutation equivalence and quantum cluster algebras are then the same.

## Main results

* `SharedLemmasB.IsPair.mutationEquiv_iff`: two quantum seeds of the first kind are mutation
  equivalent exactly when those of the second kind are.
* `SharedLemmasB.IsPair.clusterAlgebra_eq`: the quantum cluster algebras agree.
-/

open Cluster Cluster.ToricSeed Skein Matrix

namespace SharedLemmasB

variable {L : Type*} [AddCommGroup L] [UniqueSums L] {ω : L →+ L →+ ℤ} {ι : Type*} [Fintype ι]
  [DecidableEq ι] {ex : Finset ι}
  {T T' : QuantumSeed qHalf (QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω) ex}
  {S S' : Labelling ω ι}

/-- The pair `S` of a toric frame and an exchange matrix has the toric frame of the quantum seed
`T` of skew-symmetric type, the same exchangeable indices and the opposite exchange matrix. -/
structure IsPair
    (T : QuantumSeed qHalf (QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω) ex)
    (S : Labelling ω ι) : Prop where
  /-- The toric frames agree. -/
  M_eq : S.M = T.M
  /-- The exchangeable indices agree. -/
  ex_eq : S.ex = ex
  /-- The exchange matrices are opposite. -/
  B_eq : ∀ (i : ι) (j : S.ex) (j' : ex), (j : ι) = j' → S.B i j = -T.B i j'

namespace IsPair

/-- The compatibility matrix is the matrix of the form of the toric frame. -/
theorem frameMatrix_eq (h : IsPair T S) : S.frameMatrix = T.Λ := by
  refine (S.frameMatrix_eq (isFrameMatrix_of_mul T.Λ_skew fun c d => ?_)).symm
  rw [h.M_eq]
  exact T.M_mul c d

/-- A quantum seed determines its pair. -/
theorem unique (h : IsPair T S) (h' : IsPair T S') : S = S' :=
  Labelling.ext' (h.M_eq.trans h'.M_eq.symm) (h.ex_eq.trans h'.ex_eq.symm) fun i j j' hj => by
    have hj' : (j : ι) ∈ ex := by rw [← h.ex_eq]; exact j.2
    rw [h.B_eq i j ⟨j, hj'⟩ rfl, h'.B_eq i j' ⟨j, hj'⟩ hj.symm]

/-- Mutation keeps the correspondence. -/
theorem mutate (h : IsPair T S) (k : S.ex) (k' : ex) (hk : (k : ι) = k') :
    IsPair (T.mutate k') (S.mutate k) := by
  have hΛ := h.frameMatrix_eq
  obtain ⟨hM, rfl, hB⟩ := h
  obtain rfl : k = k' := Subtype.ext hk
  have hcol (i : ι) (j : S.ex) : S.B i j = -T.B i j := hB i j j rfl
  have hmut (i : ι) (j : S.ex) : matrixMutation (fun l : S.ex => (l : ι)) S.B k i j =
      -matrixMutation (fun l : S.ex => (l : ι)) T.B k i j := by
    by_cases hij : i = (k : ι) ∨ j = k
    · rw [matrixMutation_of_eq _ _ _ _ _ hij, matrixMutation_of_eq _ _ _ _ _ hij, hcol]
    · rw [not_or] at hij
      rw [matrixMutation_of_ne _ _ _ _ _ hij.1 hij.2, matrixMutation_of_ne _ _ _ _ _ hij.1 hij.2]
      simp only [hcol, neg_neg]
      linear_combination T.B k j * max_zero_sub_max_neg_zero (T.B i k) -
        T.B i k * max_zero_sub_max_neg_zero (T.B k j)
  refine ⟨(S.mutationFrame_eq k 1).trans (funext fun α => ?_), rfl, fun i j j' hj => ?_⟩
  · have h₁ : (S.seedAt k).ePlus (S.idx k) = T.ePlus k :=
      funext fun i => by simp [QuantumSeed.ePlus, Labelling.seedAt, hcol, Labelling.idx]
    have h₂ : (S.seedAt k).eMinus (S.idx k) = T.eMinus k :=
      funext fun i => by simp [QuantumSeed.eMinus, Labelling.seedAt, hcol, Labelling.idx]
    have h₃ : (S.seedAt k).M = T.M := hM
    have h₄ : (S.seedAt k).Λ = T.Λ := hΛ
    change (S.seedAt k).mutM (S.idx k) α = T.mutM k α
    simp only [QuantumSeed.mutM, QuantumSeed.form, QuantumSeed.exch, h₁, h₂, h₃, h₄]
    rfl
  · obtain rfl : j = j' := Subtype.ext hj
    exact hmut i j

/-- A relabelling of pairs is a reordering of the quantum seeds. -/
theorem isReordering (h : IsPair T S) (h' : IsPair T' S') {σ : Equiv.Perm ι}
    (hσ : S.IsRelabelling σ S') : T.IsReordering σ T' := by
  refine QuantumSeed.isReordering_of_M_eq qHalf_zpow_eq_one (fun j => ?_) (fun i l l' hl => ?_)
    fun α => ?_
  · have := hσ.2.1 j
    rwa [h.ex_eq, h'.ex_eq] at this
  · have hl₁ : (l : ι) ∈ S.ex := by rw [h.ex_eq]; exact l.2
    have hl₂ : (l' : ι) ∈ S'.ex := by rw [h'.ex_eq]; exact l'.2
    have := hσ.2.2 i ⟨l, hl₁⟩ ⟨l', hl₂⟩ hl
    rw [h.B_eq i ⟨l, hl₁⟩ l rfl, h'.B_eq (σ i) ⟨l', hl₂⟩ l' rfl] at this
    exact neg_injective this
  · rw [← h.M_eq, ← h'.M_eq]
    exact hσ.1 α

/-- A pair given by a reordering of a quantum seed gives the same quantum seed of Berenstein and
Zelevinsky. -/
theorem exists_of_isReordering (h : IsPair T S) {σ : Equiv.Perm ι} (hσ : T.IsReordering σ T') :
    ∃ S' : Labelling ω ι, IsPair T' S' ∧ S'.toSeed = S.toSeed := by
  obtain ⟨S', hS'⟩ := S.exists_isRelabelling σ
  refine ⟨S', ⟨funext fun α => ?_, ?_, fun i j j' hj => ?_⟩,
    (Labelling.toSeed_eq_iff.2 ⟨σ, hS'⟩).symm⟩
  · rw [hS'.1, h.M_eq]
    exact (hσ.2.2.2 α).symm
  · ext j
    obtain ⟨i, rfl⟩ := σ.surjective j
    rw [hS'.2.1, hσ.1, h.ex_eq]
  · obtain ⟨i, rfl⟩ := σ.surjective i
    obtain ⟨l, hl⟩ := σ.surjective (j : ι)
    have hl₁ : l ∈ S.ex := (hS'.2.1 l).1 (hl ▸ j.2)
    have hl₂ : l ∈ ex := (hσ.1 l).1 (by rw [hl, hj]; exact j'.2)
    rw [hS'.2.2 i ⟨l, hl₁⟩ j hl.symm, h.B_eq i ⟨l, hl₁⟩ ⟨l, hl₂⟩ rfl,
      hσ.2.1 i ⟨l, hl₂⟩ j' (hj.symm.trans hl.symm)]

/-- A chain of mutations of quantum seeds is one of the pairs. -/
theorem exists_of_reachable (h : IsPair T S) (hT : T.Reachable T') :
    ∃ S' : Labelling ω ι, IsPair T' S' ∧ MutationEquiv S.toSeed S'.toSeed := by
  induction hT with
  | refl => exact ⟨S, h, .refl⟩
  | tail _ hk ih =>
    obtain ⟨k, hk⟩ := hk
    obtain ⟨S', h', hS'⟩ := ih
    have hk' : (k : ι) ∈ S'.ex := by rw [h'.ex_eq]; exact k.2
    refine ⟨S'.mutate ⟨k, hk'⟩, hk.eq_mutate ▸ h'.mutate _ _ rfl, hS'.tail ?_⟩
    exact ⟨S', _, ⟨k, hk'⟩, rfl, rfl, rfl⟩

/-- A chain of mutations of the pairs is one of the quantum seeds. -/
theorem exists_of_mutationEquiv (h : IsPair T S) {s : ToricSeed ω ι}
    (hs : MutationEquiv S.toSeed s) :
    ∃ (T' : QuantumSeed qHalf (QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω) ex)
      (S' : Labelling ω ι), IsPair T' S' ∧ T.Reachable T' ∧ S'.toSeed = s := by
  induction hs with
  | refl => exact ⟨T, S, h, .refl T, rfl⟩
  | tail _ hk ih =>
    obtain ⟨S₁, S₂, k, rfl, rfl, hk⟩ := hk
    obtain ⟨T', S', h', hT', hS'⟩ := ih
    obtain ⟨l, hl⟩ := Labelling.exists_mutate_toSeed_eq hS'.symm k
    have hl' : (l : ι) ∈ ex := by rw [← h'.ex_eq]; exact l.2
    refine ⟨T'.mutate ⟨l, hl'⟩, S'.mutate l, h'.mutate l _ rfl,
      hT'.trans (T'.isMutation_mutate _).reachable, ?_⟩
    rw [← hl, Labelling.eq_mutate_of_val_eq hk]

/-- **Mutation classes agree.**  Two quantum seeds of skew-symmetric type are mutation equivalent
exactly when the quantum seeds of Berenstein and Zelevinsky with the same toric frames and the
opposite exchange matrices are. -/
theorem mutationEquiv_iff (h : IsPair T S) (h' : IsPair T' S') :
    T.MutationEquiv T' ↔ MutationEquiv S.toSeed S'.toSeed := by
  rw [QuantumSeed.mutationEquiv_iff]
  refine ⟨fun ⟨T₁, σ, hT₁, hσ⟩ => ?_, fun hs => ?_⟩
  · obtain ⟨S₁, h₁, hS₁⟩ := h.exists_of_reachable hT₁
    obtain ⟨S₂, h₂, hS₂⟩ := h₁.exists_of_isReordering hσ
    rwa [h'.unique h₂, hS₂]
  · obtain ⟨T₁, S₁, h₁, hT₁, hS₁⟩ := h.exists_of_mutationEquiv hs
    obtain ⟨σ, hσ⟩ := Labelling.toSeed_eq_iff.1 hS₁
    exact ⟨T₁, σ, hT₁, h₁.isReordering h' hσ⟩

/-- **Quantum cluster algebras agree.**  The quantum cluster algebra of a quantum seed of
skew-symmetric type is that of the quantum seed of Berenstein and Zelevinsky with the same toric
frame and the opposite exchange matrix. -/
theorem clusterAlgebra_eq (h : IsPair T S) : T.clusterAlgebra = clusterAlgebra S.toSeed := by
  have hvar {T S} (h : IsPair (ω := ω) (ex := ex) T S) (j : ι) : T.M (Pi.single j 1) = S.var j :=
    (congrFun h.M_eq _).symm
  have hcoeff {T S} (h : IsPair (ω := ω) (ex := ex) T S) :
      coefficients S.toSeed = S.var '' {j | j ∉ ex} := by
    rw [S.coefficients_toSeed, h.ex_eq]
  rw [T.clusterAlgebra_eq_adjoin_clusterVariables]
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro x (⟨T', hT', j, rfl⟩ | ⟨j, hj, rfl⟩)
    · obtain ⟨T₁, σ, hT₁, hσ⟩ := QuantumSeed.mutationEquiv_iff.1 hT'
      obtain ⟨S₁, h₁, hS₁⟩ := h.exists_of_reachable hT₁
      obtain ⟨S', h', hS'⟩ := h₁.exists_of_isReordering hσ
      rw [hvar h']
      rw [← hS'] at hS₁
      by_cases hj : j ∈ ex
      · exact Algebra.subset_adjoin (.inl (.inl ⟨_, hS₁, j, by rw [h'.ex_eq]; exact hj, rfl⟩))
      · refine Algebra.subset_adjoin (.inl (.inr ?_))
        rw [← coefficients_eq_of_reflTransGen (fun s s' hs => ?_) hS₁, hcoeff h']
        · exact ⟨j, hj, rfl⟩
        · obtain ⟨S₁, S₂, k, rfl, rfl, hk⟩ := hs
          exact ⟨S₁, k, rfl, by rw [Labelling.eq_mutate_of_val_eq hk]⟩
    · refine Algebra.subset_adjoin (.inr ?_)
      rw [Set.mem_ofPred_eq, inv_inv, hvar h, hcoeff h]
      exact ⟨j, hj, rfl⟩
  · rintro x ((⟨s, hs, hx⟩ | hx) | hx)
    · obtain ⟨T', S', h', hT', rfl⟩ := h.exists_of_mutationEquiv hs
      obtain ⟨j, -, rfl⟩ := hx
      exact Algebra.subset_adjoin (.inl ⟨T', hT'.mutationEquiv, j, (hvar h' j).symm⟩)
    · rw [hcoeff h] at hx
      obtain ⟨j, -, rfl⟩ := hx
      exact Algebra.subset_adjoin (.inl ⟨T, .refl T, j, (hvar h j).symm⟩)
    · rw [Set.mem_ofPred_eq, hcoeff h] at hx
      obtain ⟨j, hj, hx⟩ := hx
      exact Algebra.subset_adjoin (.inr ⟨j, hj, by rw [hvar h, hx, inv_inv]⟩)

end IsPair

end SharedLemmasB
