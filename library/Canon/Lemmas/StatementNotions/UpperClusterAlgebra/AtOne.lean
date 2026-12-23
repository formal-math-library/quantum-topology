/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.SemifieldClusterComplex
import Canon.Cluster.TropicalSemifield
import Canon.Lemmas.Cluster.CoefficientTransfer.Monomials
import Canon.Lemmas.Cluster.PoissonPairExists
import Canon.Lemmas.Cluster.Reordering

/-!
# Seeds of geometric type as quantum seeds at `q = 1`

A seed with coefficients in the tropical semifield on finitely many frozen variables and with an
extended exchange matrix of full rank is a quantum seed over the integers for the parameter `1`:
its toric frame consists of the Laurent monomials in the cluster and the frozen variables. The
mutations correspond, so the cluster algebras and the upper cluster algebras agree.

## Main definitions

* `StatementNotions.UpperClusterAlgebra.IsSeedAtOne`: a quantum seed for the parameter `1` is the
  given seed.

## Main results

* `StatementNotions.UpperClusterAlgebra.exists_isSeedAtOne`: full rank gives such a quantum seed.
* `StatementNotions.UpperClusterAlgebra.IsSeedAtOne.mem_clusterAlgebra_iff`,
  `StatementNotions.UpperClusterAlgebra.IsSeedAtOne.mem_upperClusterAlgebra_iff`: the algebras agree.
-/

noncomputable section

namespace StatementNotions.UpperClusterAlgebra

open Cluster ClusterAlgebra Function

variable {P F ι J : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  [Fintype ι] [Fintype J]

/-- The labels of the cluster variables among the labels of the extended cluster. -/
def clusterLabels (ι J : Type*) [Fintype ι] : Finset (ι ⊕ J) :=
  Finset.univ.map Embedding.inl

/-- The label of a cluster variable. -/
def clusterLabel (J : Type*) (i : ι) : clusterLabels ι J :=
  ⟨Sum.inl i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩

omit [Fintype J] in
/-- Every label of a cluster variable comes from one. -/
theorem clusterLabel_bijective : Bijective (clusterLabel (ι := ι) J) := by
  refine ⟨fun i j h => Sum.inl_injective (congrArg Subtype.val h), fun ⟨l, hl⟩ => ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hl
  exact ⟨i, rfl⟩

/-- The Laurent monomials in the cluster and the frozen variables. -/
def extendedMonomial (S : SemifieldSeed P F ι) (u : J → P) (α : ι ⊕ J → ℤ) : F :=
  S.monomial (α ∘ Sum.inl, ∏ r, u r ^ α (Sum.inr r))

/-- The Laurent monomials multiply by adding exponents. -/
theorem extendedMonomial_add (S : SemifieldSeed P F ι) (u : J → P) (α β : ι ⊕ J → ℤ) :
    extendedMonomial S u (α + β) = extendedMonomial S u α * extendedMonomial S u β := by
  simp only [extendedMonomial, S.monomial_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
  rfl

/-- The exponents of the elements of the tropical semifield on a finite family. -/
theorem exists_exponents {u : J → P} (hu : IsTropicalSemifield u) :
    ∃ e : P → J → ℤ, (∀ p, ∏ r, u r ^ e p r = p) ∧ (∀ a, e (∏ r, u r ^ a r) = a) ∧
      ∀ p q, e (p + q) = e p ⊓ e q := by
  classical
  obtain ⟨e, he, hadd⟩ := hu
  have key : ∀ a : J → ℤ, ⇑(e (∏ r, u r ^ a r)).toAdd = a := fun a => by
    funext i
    simp [he, toAdd_prod, Finsupp.single_apply]
  exact ⟨fun p => (e p).toAdd, fun p => e.injective (Multiplicative.toAdd.injective
    (DFunLike.coe_injective (key _))), key, fun p q => congrArg _ (hadd p q)⟩

/-- In the tropical semifield on `u` the auxiliary sum of a monomial and `1` keeps the negative
exponents. -/
theorem prod_zpow_add_one {u : J → P} (hu : IsTropicalSemifield u) (a : J → ℤ) :
    ∏ r, u r ^ a r + 1 = ∏ r, u r ^ min (a r) 0 := by
  obtain ⟨e, he, he', hadd⟩ := exists_exponents hu
  have h1 : e 1 = 0 := by simpa using he' 0
  rw [← he (_ + 1), hadd, he', h1]
  rfl

variable [DecidableEq ι] [DecidableEq J]

/-- A cluster variable as a Laurent monomial. -/
theorem zpow_eq_monomial (S : SemifieldSeed P F ι) (i : ι) (n : ℤ) :
    S.x i ^ n = S.monomial (Pi.single i n, 1) := by
  rw [SemifieldSeed.monomial, Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- A subring with the coefficients contains the group ring. -/
theorem algebraMap_mem {A : Subalgebra ℤ F} (hA : ∀ p : P, SemifieldSeed.coeff p ∈ A)
    (r : MonoidAlgebra ℤ P) : algebraMap (MonoidAlgebra ℤ P) F r ∈ A := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | single p z =>
    rw [show MonoidAlgebra.single p z = z • MonoidAlgebra.of ℤ P p by simp, map_zsmul]
    exact A.smul_mem (hA p) z

/-- The quantum seed `Q` for the parameter `1` *is* the seed `S` with frozen variables `u`: its
exchange matrix is the opposite of the extended exchange matrix of `S`, which has the same exchange
relations, and its toric frame consists of the Laurent monomials in the cluster and the frozen
variables. -/
structure IsSeedAtOne (u : J → P) (Q : QuantumSeed (1 : ℤˣ) F (clusterLabels ι J))
    (S : SemifieldSeed P F ι) : Prop where
  /-- The rows of the cluster variables are the opposite of the exchange matrix. -/
  B_inl : ∀ i j, Q.B (Sum.inl i) (clusterLabel J j) = -S.B i j
  /-- The rows of the frozen variables are the opposite of the exponents of the coefficients. -/
  y_eq : ∀ j, S.y j = ∏ r, u r ^ (-Q.B (Sum.inr r) (clusterLabel J j))
  /-- The toric frame consists of the Laurent monomials. -/
  M_eq : ∀ α, Q.M α = extendedMonomial S u α

namespace IsSeedAtOne

variable {u : J → P} {Q : QuantumSeed (1 : ℤˣ) F (clusterLabels ι J)} {S : SemifieldSeed P F ι}

/-- The new cluster variable is the exchange binomial. -/
theorem exch_eq (h : IsSeedAtOne u Q S) (hu : IsTropicalSemifield u) (k : ι) :
    Q.exch (clusterLabel J k) = S.exchangeVariable k := by
  have hx := fun i => S.algebraicIndependent.ne_zero i
  have hc : ∀ p : P, SemifieldSeed.coeff (F := F) p ≠ 0 := fun p => ((Group.isUnit p).map _).ne_zero
  have hM : ∀ b : ι ⊕ J → ℤ,
      extendedMonomial S u (fun l => max (b l) 0 - (Pi.single (Sum.inl k) 1 : ι ⊕ J → ℤ) l) *
        S.x k = SemifieldSeed.coeff (∏ r, u r ^ max (b (Sum.inr r)) 0) *
          ∏ i, S.x i ^ (b (Sum.inl i)).toNat := fun b => by
    have h1 : S.x k = ∏ i, S.x i ^ (Pi.single (Sum.inl k) 1 : ι ⊕ J → ℤ) (Sum.inl i) := by
      rw [Finset.prod_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
      simp
    rw [extendedMonomial, SemifieldSeed.monomial, mul_assoc]
    conv_lhs => rw [h1, ← Finset.prod_mul_distrib]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_add₀ (hx i), ← zpow_natCast]
      simp
  have hcoeff : ∀ a b c : J → ℤ, a + b = c → SemifieldSeed.coeff (F := F) (∏ r, u r ^ a r) *
      SemifieldSeed.coeff (∏ r, u r ^ b r) = SemifieldSeed.coeff (∏ r, u r ^ c r) := by
    rintro a b _ rfl
    simp only [← map_mul, ← Finset.prod_mul_distrib, ← zpow_add, Pi.add_apply]
  set c : J → ℤ := fun r => Q.B (Sum.inr r) (clusterLabel J k)
  have hB : ∀ i, S.B i k = -Q.B (Sum.inl i) (clusterLabel J k) := fun i => by
    rw [h.B_inl, neg_neg]
  have hplus : extendedMonomial S u (Q.ePlus (clusterLabel J k)) * S.x k =
      SemifieldSeed.coeff (∏ r, u r ^ max (c r) 0) * ∏ i, S.x i ^ (-S.B i k).toNat := by
    simp only [← h.B_inl]
    exact hM (Q.col (clusterLabel J k))
  have hminus : extendedMonomial S u (Q.eMinus (clusterLabel J k)) * S.x k =
      SemifieldSeed.coeff (∏ r, u r ^ max (-c r) 0) * ∏ i, S.x i ^ (S.B i k).toNat := by
    simp only [hB]
    exact hM (-Q.col (clusterLabel J k))
  have h1 := hcoeff (fun r => max (c r) 0) (fun r => min (-c r) 0) 0 (funext fun r => by
    simp only [Pi.add_apply, Pi.zero_apply]; omega)
  have h2 := hcoeff (fun r => max (-c r) 0) (fun r => min (-c r) 0) (-c) (funext fun r => by simp)
  rw [show SemifieldSeed.coeff (F := F) (∏ r, u r ^ (0 : J → ℤ) r) = 1 by simp] at h1
  rw [SemifieldSeed.exchangeVariable, eq_div_iff (mul_ne_zero (hc _) (hx k)), QuantumSeed.exch,
    h.M_eq, h.M_eq, h.y_eq, prod_zpow_add_one hu]
  simp only [Pi.neg_apply] at h2
  linear_combination SemifieldSeed.coeff (∏ r, u r ^ min (-c r) 0) * (hplus + hminus) +
    (∏ i, S.x i ^ (-S.B i k).toNat) * h1 + (∏ i, S.x i ^ (S.B i k).toNat) * h2

/-- The entries of the mutated exchange matrix. -/
theorem mutate_B (h : IsSeedAtOne u Q S) (k j : ι) (l : ι ⊕ J) :
    (Q.mutate (clusterLabel J k)).B l (clusterLabel J j) =
      if l = Sum.inl k ∨ j = k then -Q.B l (clusterLabel J j)
      else Q.B l (clusterLabel J j) +
        (|Q.B l (clusterLabel J k)| * -S.B k j + Q.B l (clusterLabel J k) * |S.B k j|) / 2 := by
  simp only [← abs_neg (S.B k j), ← h.B_inl]
  change (if l = Sum.inl k ∨ clusterLabel J j = clusterLabel J k then _ else _) = _
  simp only [clusterLabel_bijective.1.eq_iff]
  rfl

/-- **Mutations correspond.** -/
theorem mutate (h : IsSeedAtOne u Q S) (hu : IsTropicalSemifield u) (k : ι) :
    IsSeedAtOne u (Q.mutate (clusterLabel J k)) (S.mutate k) where
  B_inl i j := by
    have h2 : (-(|S.B i k| * S.B k j) + -(S.B i k * |S.B k j|)) / 2 =
        -((|S.B i k| * S.B k j + S.B i k * |S.B k j|) / 2) := by
      rw [← neg_add, Int.neg_ediv_of_dvd (two_dvd_exchangeTerm _ _)]
    simp only [h.mutate_B, SemifieldSeed.mutate, matrixMutation, h.B_inl, Matrix.of_apply,
      abs_neg, mul_neg, neg_mul, h2, id_eq, Sum.inl.injEq]
    split_ifs <;> ring
  y_eq j := by
    simp only [h.mutate_B, SemifieldSeed.mutate, h.y_eq, prod_zpow_add_one hu]
    by_cases hj : j = k
    · simp [hj]
    · simp only [hj, reduceCtorEq, or_self, if_false]
      rw [← Finset.prod_zpow, ← Finset.prod_zpow, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add]
      congr 1
      obtain ⟨c, hc⟩ : ∃ c, Q.B (Sum.inr r) (clusterLabel J k) = -c := ⟨_, (neg_neg _).symm⟩
      rw [hc, neg_neg, abs_neg]
      rcases le_total 0 c with hc | hc <;> rcases le_total 0 (S.B k j) with hb | hb <;>
        simp only [abs_of_nonneg, abs_of_nonpos, max_eq_left, max_eq_right, min_eq_left,
          min_eq_right, hc, hb] <;> ring_nf <;> omega
  M_eq α := by
    have hx : ∏ i, (S.mutate k).x i ^ α (Sum.inl i) =
        (∏ i, S.x i ^ update α (Sum.inl k) 0 (Sum.inl i)) *
          S.exchangeVariable k ^ α (Sum.inl k) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ (fun i => S.x i ^ _) (Finset.mem_univ k), mul_comm]
      congr 1
      · simp only [update_self, zpow_zero, one_mul]
        exact Finset.prod_congr rfl fun i hi => by
          simp [SemifieldSeed.mutate, Finset.ne_of_mem_erase hi]
      · simp [SemifieldSeed.mutate]
    change Q.mutM _ α = _
    rw [QuantumSeed.mutM, one_zpow, one_smul, h.exch_eq hu, h.M_eq]
    simp only [extendedMonomial, SemifieldSeed.monomial, comp_apply, hx, ← mul_assoc]
    simp [clusterLabel]

/-- The seeds reached from a seed and from its quantum seed correspond. -/
theorem exists_of_reachable (h : IsSeedAtOne u Q S) (hu : IsTropicalSemifield u)
    {S' : SemifieldSeed P F ι} (hS : S.Reachable S') :
    ∃ Q' : QuantumSeed (1 : ℤˣ) F (clusterLabels ι J), Q.Reachable Q' ∧ IsSeedAtOne u Q' S' := by
  induction hS with
  | refl => exact ⟨Q, .refl Q, h⟩
  | tail _ hstep ih =>
    obtain ⟨k, rfl⟩ := hstep
    obtain ⟨Q', hQ, h'⟩ := ih
    exact ⟨_, hQ.trans (Q'.isMutation_mutate _).reachable, h'.mutate hu k⟩

/-- The quantum seeds reached from that of a seed are those of seeds reached from it. -/
theorem exists_of_quantumReachable (h : IsSeedAtOne u Q S) (hu : IsTropicalSemifield u)
    {Q' : QuantumSeed (1 : ℤˣ) F (clusterLabels ι J)} (hQ : Q.Reachable Q') :
    ∃ S' : SemifieldSeed P F ι, S.Reachable S' ∧ IsSeedAtOne u Q' S' := by
  induction hQ with
  | refl => exact ⟨S, .refl, h⟩
  | tail _ hstep ih =>
    obtain ⟨c, hc⟩ := hstep
    obtain ⟨S', hS, h'⟩ := ih
    obtain ⟨k, rfl⟩ := clusterLabel_bijective.2 c
    exact ⟨_, hS.tail ⟨k, rfl⟩, hc.eq_mutate ▸ h'.mutate hu k⟩

/-- The Laurent monomials with a coefficient are the monomials of the toric frame. -/
theorem exists_M_eq (h : IsSeedAtOne u Q S) (hu : IsTropicalSemifield u) (a : ι → ℤ) (p : P) :
    ∃ α, α ∘ Sum.inl = a ∧ Q.M α = S.monomial (a, p) := by
  obtain ⟨e, he, -⟩ := exists_exponents hu
  exact ⟨Sum.elim a (e p), rfl, by simp [h.M_eq, extendedMonomial, he]⟩

/-- The based quantum torus consists of the Laurent polynomials in the cluster. -/
theorem mem_torus_iff (h : IsSeedAtOne u Q S) (hu : IsTropicalSemifield u) {z : F} :
    z ∈ Q.torus ↔ z ∈ S.laurentRing := by
  have hM : ∀ a p, S.monomial (a, p) ∈ Q.torus := fun a p => by
    obtain ⟨α, -, hα⟩ := h.exists_M_eq hu a p
    exact hα ▸ Submodule.subset_span ⟨α, rfl⟩
  constructor
  · intro hz
    refine Submodule.span_induction (p := fun z _ => z ∈ S.laurentRing) ?_ (zero_mem _)
      (fun _ _ _ _ => add_mem) (fun n x _ hx => zsmul_mem hx n) hz
    rintro _ ⟨α, rfl⟩
    rw [h.M_eq]
    refine mul_mem (S.laurentRing.algebraMap_mem _) (prod_mem fun i _ => ?_)
    change S.x i ^ α (Sum.inl i) ∈ S.laurentRing
    obtain ⟨n, hn | hn⟩ := (α (Sum.inl i)).eq_nat_or_neg
    · rw [hn, zpow_natCast]
      exact pow_mem (Algebra.subset_adjoin (.inl ⟨i, rfl⟩)) n
    · rw [hn, zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_mem (Algebra.subset_adjoin (.inr ⟨i, rfl⟩)) n
  · intro hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hz
      · simpa [← zpow_eq_monomial] using hM (Pi.single i 1) 1
      · simpa [← zpow_eq_monomial] using hM (Pi.single i (-1)) 1
    | algebraMap r =>
      exact algebraMap_mem (fun p => by simpa [SemifieldSeed.monomial] using hM 0 p) r
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2

/-- The upper cluster algebras agree. -/
theorem mem_upperClusterAlgebra_iff (h : IsSeedAtOne u Q S) (hu : IsTropicalSemifield u) {z : F} :
    z ∈ Q.upperClusterAlgebra ↔ ∀ S', S.Reachable S' → z ∈ S'.laurentRing := by
  rw [QuantumSeed.mem_upperClusterAlgebra_iff]
  refine ⟨fun hz S' hS => ?_, fun hz Q' hQ => ?_⟩
  · obtain ⟨Q', hQ, h'⟩ := h.exists_of_reachable hu hS
    exact (h'.mem_torus_iff hu).1 (hz Q' hQ)
  · obtain ⟨S', hS, h'⟩ := h.exists_of_quantumReachable hu hQ
    exact (h'.mem_torus_iff hu).2 (hz S' hS)

/-- The cluster algebras agree. -/
theorem mem_clusterAlgebra_iff (h : IsSeedAtOne u Q S) (hu : IsTropicalSemifield u) {z : F} :
    z ∈ Q.clusterAlgebra ↔ z ∈ S.clusterAlgebra := by
  rw [Q.clusterAlgebra_eq_adjoin_reachable]
  constructor
  · intro hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨Q', hQ, α, hα, rfl⟩ := hz
      obtain ⟨S', hS, h'⟩ := h.exists_of_quantumReachable hu hQ
      rw [h'.M_eq]
      refine mul_mem (S.clusterAlgebra.algebraMap_mem _) (prod_mem fun i _ => ?_)
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hα (Sum.inl i) (clusterLabel J i).2)
      change S'.x i ^ α (Sum.inl i) ∈ S.clusterAlgebra
      rw [hn, zpow_natCast]
      have hi : S'.x i ∈ S.clusterVariables := Set.mem_iUnion₂.2 ⟨S', hS, i, rfl⟩
      exact pow_mem (Algebra.subset_adjoin hi) n
    | algebraMap n => exact intCast_mem _ n
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
  · intro hz
    have hM : ∀ {Q' S'}, Q.Reachable Q' → IsSeedAtOne u Q' S' → ∀ a p, 0 ≤ a →
        S'.monomial (a, p) ∈ Algebra.adjoin ℤ {x | ∃ Q', Q.Reachable Q' ∧
          ∃ α : ι ⊕ J → ℤ, (∀ i ∈ clusterLabels ι J, 0 ≤ α i) ∧ x = Q'.M α} := by
      intro Q' S' hQ h' a p ha
      obtain ⟨α, rfl, hα⟩ := h'.exists_M_eq hu a p
      refine Algebra.subset_adjoin ⟨Q', hQ, α, fun l hl => ?_, hα.symm⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hl
      exact ha i
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨S', hS, i, rfl⟩ := Set.mem_iUnion₂.1 hz
      obtain ⟨Q', hQ, h'⟩ := h.exists_of_reachable hu hS
      simpa [← zpow_eq_monomial] using hM hQ h' (Pi.single i 1) 1 (by simp)
    | algebraMap r =>
      exact algebraMap_mem (fun p => by
        simpa [SemifieldSeed.monomial] using hM (.refl Q) h 0 p le_rfl) r
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2

end IsSeedAtOne

/-- A rational matrix has an integral multiple. -/
theorem exists_mul_eq_intCast {σ : Type*} [Fintype σ] (Ω : σ → σ → ℚ) :
    ∃ N : ℤ, 0 < N ∧ ∃ Z : σ → σ → ℤ, ∀ i j, (Z i j : ℚ) = N * Ω i j := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : σ × σ => Ω p.1 p.2
  choose z hz using hb
  refine ⟨b * b, mul_self_pos.2 (nonZeroDivisors.ne_zero b.2), fun i j => b * z (i, j),
    fun i j => ?_⟩
  have h : (z (i, j) : ℚ) = b * Ω i j := by simpa using hz (i, j)
  rw [Int.cast_mul, Int.cast_mul, h, mul_assoc]

/-- **A seed of geometric type and full rank is a quantum seed for the parameter `1`.** -/
theorem exists_isSeedAtOne {u : J → P} (hu : IsTropicalSemifield u) (S : SemifieldSeed P F ι)
    (hB : ∀ i j, S.B i j = -S.B j i) {C : Matrix J ι ℤ} (hy : ∀ j, S.y j = ∏ r, u r ^ C r j)
    (hrank : ((Matrix.fromRows S.B C).map (fun z : ℤ => (z : ℚ))).rank = Fintype.card ι) :
    ∃ Q : QuantumSeed (1 : ℤˣ) F (clusterLabels ι J), IsSeedAtOne u Q S := by
  obtain ⟨Ω, hΩ, -, hpair⟩ := exists_isPoissonPair (f := Sum.inl) (Matrix.fromRows S.B C) hrank 1
    fun l m => by simpa using congrArg (Int.cast : ℤ → ℚ) (hB l m)
  obtain ⟨N, hN, Z, hZ⟩ := exists_mul_eq_intCast Ω
  obtain ⟨e, he, he', -⟩ := exists_exponents hu
  let c : ι ≃ clusterLabels ι J := Equiv.ofBijective _ clusterLabel_bijective
  have hcB : ∀ l j, (-Matrix.fromRows S.B C).submatrix id c.symm l (clusterLabel J j) =
      -Matrix.fromRows S.B C l j := fun l j =>
    congrArg (fun j => -Matrix.fromRows S.B C l j) (c.symm_apply_apply j)
  let Q : QuantumSeed (1 : ℤˣ) F (clusterLabels ι J) :=
    { B := (-Matrix.fromRows S.B C).submatrix id c.symm
      Λ := Matrix.of Z
      M := extendedMonomial S u
      principal_skew := fun i j => by
        obtain ⟨i, rfl⟩ := clusterLabel_bijective.2 i
        obtain ⟨j, rfl⟩ := clusterLabel_bijective.2 j
        rw [hcB, hcB]
        exact congrArg Neg.neg (hB i j)
      Λ_skew := fun i j => by
        have h : (Z i j : ℚ) = -Z j i := by rw [hZ, hZ, hΩ]; ring
        exact_mod_cast h
      compatible := by
        refine ⟨fun _ => N, fun _ => hN, ?_⟩
        ext i j
        obtain ⟨j, rfl⟩ := clusterLabel_bijective.2 j
        have h : ((∑ l, Z i l * -Matrix.fromRows S.B C l j : ℤ) : ℚ) =
            N * ∑ l, ((Matrix.fromRows S.B C l j : ℤ) : ℚ) * Ω l i := by
          rw [Finset.mul_sum, Int.cast_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Int.cast_mul, Int.cast_neg, hZ, hΩ i l]
          ring
        rw [hpair j i] at h
        rw [Matrix.mul_apply, Matrix.diagonal_mul, ← Int.cast_inj (α := ℚ)]
        simp only [Matrix.of_apply, hcB]
        rw [h]
        rcases eq_or_ne i (Sum.inl j) with rfl | hij
        · simp [clusterLabel]
        · simp [clusterLabel, hij, hij.symm]
      M_mul := fun α β => by
        rw [one_zpow, one_smul, extendedMonomial_add]
      M_linearIndependent := S.linearIndependent_monomial.comp
        (fun α => (α ∘ Sum.inl, ∏ r, u r ^ α (Sum.inr r))) fun α β h => by
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          have h3 := congrArg e h2
          rw [he' fun r => α (Sum.inr r), he' fun r => β (Sum.inr r)] at h3
          exact funext (Sum.rec (congrFun h1) (congrFun h3))
      M_fractions := fun x => by
        let m : Multiplicative (ι ⊕ J → ℤ) →* F :=
          { toFun := fun α => extendedMonomial S u α.toAdd
            map_one' := by simp [extendedMonomial, SemifieldSeed.monomial]
            map_mul' := fun α β => extendedMonomial_add S u _ _ }
        have hA : Submodule.span ℤ (Set.range (extendedMonomial S u)) =
            (Algebra.adjoin ℤ (MonoidHom.mrange m : Set F)).toSubmodule := by
          rw [Algebra.adjoin_eq_span, Submonoid.closure_eq]
          rfl
        have hm : ∀ a p, S.monomial (a, p) ∈ Algebra.adjoin ℤ (MonoidHom.mrange m : Set F) :=
          fun a p => Algebra.subset_adjoin ⟨Multiplicative.ofAdd (Sum.elim a (e p)), by
            simp [m, extendedMonomial, he]⟩
        have hle : Subring.closure (Set.range (algebraMap (MonoidAlgebra ℤ P) F) ∪ Set.range S.x) ≤
            (Algebra.adjoin ℤ (MonoidHom.mrange m : Set F)).toSubring := by
          refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
          · rintro _ ⟨r, rfl⟩
            exact algebraMap_mem (fun p => by simpa [SemifieldSeed.monomial] using hm 0 p) r
          · rintro _ ⟨i, rfl⟩
            simpa [← zpow_eq_monomial] using hm (Pi.single i 1) 1
        obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1
          (S.generates ▸ Subfield.mem_top x :
            x ∈ Subfield.closure (Set.range (algebraMap (MonoidAlgebra ℤ P) F) ∪ Set.range S.x))
        rw [hA]
        by_cases hz0 : z = 0
        · exact ⟨1, one_mem (Algebra.adjoin ℤ _), 0, zero_mem _, one_ne_zero, by simp [hz0]⟩
        · exact ⟨z, hle hz, y, hle hy, hz0, div_eq_inv_mul y z⟩ }
  exact ⟨Q, fun i j => hcB _ j, fun j => by simp only [Q, hcB, hy, neg_neg]; rfl, fun _ => rfl⟩

end StatementNotions.UpperClusterAlgebra

end
