/-
The matrix of the R-matrix on highest weight vectors.
-/
import Canon.Lemmas.StatementNotions.GenusOne.LowestEntries
import Canon.Lemmas.StatementNotions.GenusOne.TorusMatrixLaws

/-!
# The R-matrix with one leg in the quantum group on highest weight vectors

In a basis of weight vectors the matrix of `R₂₁ R` is triangular modulo the left ideal that the
`E_i` generate, with the `K_(-2 x)` on the diagonal.

* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.exists_triangular`: the triangular form;
* `StatementNotions.GenusOne.HalfRMatrix.IsQuasi.commute_matrix`: `R₂₁ R` commutes with the
  coproducts.
-/

open CategoryTheory MonoidalCategory TensorProduct
open QuantumGroup ChainFactorization
open FurtherTheory.CharacterVariety
open Uq.latticeSpecialization (K_mul_K)

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- A vector of one weight has no coordinates at basis vectors of other weights. -/
theorem coord_eq_zero {V : LusztigRep G ℂ q} {κ : Type*} {b : Module.Basis κ ℂ V.V} {wt : κ → Λ}
    (hb : ∀ i, b i ∈ V.weight (wt i)) {i : κ} {z : Λ} (hz : z ≠ wt i) {w : V.V}
    (hw : w ∈ V.weight z) : b.coord i w = 0 := by
  classical
  have h : b.coord i ∘ₗ V.proj (wt i) = b.coord i := b.ext fun k => by
    by_cases hk : wt k = wt i
    · rw [LinearMap.comp_apply, V.proj_of_mem (hk ▸ hb k)]
    · rw [LinearMap.comp_apply, V.proj_of_mem_of_ne (hb k) hk, map_zero,
        Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_of_ne fun h => hk (by rw [h])]
  rw [← h, LinearMap.comp_apply, V.proj_of_mem_of_ne hw hz, map_zero]

namespace HalfRMatrix

variable {P : HalfRMatrix G q}

/-- The coproducts of `E_i` and of `F_i` with the first leg on `V`. -/
private def comulMatrix (V : FreeLusztigRep G ℂ q) : I ⊕ I →
    Module.End ℂ V.obj.V ⊗[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q :=
  Sum.elim
    (fun i => V.obj.ρ (RestrictedUq.E _ ℂ q i 1) ⊗ₜ Uq.latticeSpecialization.K ℂ _ q (G.root i) +
      1 ⊗ₜ Uq.latticeSpecialization.E ℂ _ q i)
    fun i => V.obj.ρ (RestrictedUq.F _ ℂ q i 1) ⊗ₜ 1 +
      V.obj.ρ (RestrictedUq.K _ ℂ q (-G.latticeDatum.root i)) ⊗ₜ Uq.latticeSpecialization.F ℂ _ q i

/-- The opposite coproducts of `E_i` and of `F_i` with the first leg on `V`. -/
private def comulOpMatrix (V : FreeLusztigRep G ℂ q) : I ⊕ I →
    Module.End ℂ V.obj.V ⊗[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q :=
  Sum.elim
    (fun i => V.obj.ρ (RestrictedUq.K _ ℂ q (G.latticeDatum.root i)) ⊗ₜ
      Uq.latticeSpecialization.E ℂ _ q i + V.obj.ρ (RestrictedUq.E _ ℂ q i 1) ⊗ₜ 1)
    fun i => 1 ⊗ₜ Uq.latticeSpecialization.F ℂ _ q i +
      V.obj.ρ (RestrictedUq.F _ ℂ q i 1) ⊗ₜ Uq.latticeSpecialization.K ℂ _ q (-G.root i)

/-- The matrix of `R₂₁ R` commutes with the coproducts of the `E_i` and of the `F_i`. -/
theorem IsQuasi.commute_matrix (hP : P.IsQuasi) (V : FreeLusztigRep G ℂ q) (s : I ⊕ I) :
    Commute (P.matrix V) (comulMatrix V s) := by
  have h₁ : P.lowerMatrix V * comulMatrix V s = comulOpMatrix V s * P.lowerMatrix V :=
    hP.lowerMatrix_mul_comulMatrix V s
  have h₂ : P.upperMatrix V * comulOpMatrix V s = comulMatrix V s * P.upperMatrix V :=
    hP.upperMatrix_mul_comulOpMatrix V s
  rw [Commute, SemiconjBy, matrix, mul_assoc, h₁, ← mul_assoc, h₂, mul_assoc]

variable (P) in
/-- The elements of positive degree in the `E_i` lie in the left ideal of the `E_i`. -/
theorem e_mul_K_mem_span {n : P.ι} (hn : P.deg n ≠ 0) (y : Λ) :
    P.e n * Uq.latticeSpecialization.K ℂ G.weightDatum q y ∈
      Ideal.span (Set.range (Uq.latticeSpecialization.E ℂ G.weightDatum q)) := by
  have h : P.e n ∈ Submodule.span ℂ (P.e '' {j | P.deg j = P.deg n}) :=
    Submodule.subset_span ⟨n, rfl, rfl⟩
  rw [P.span_e] at h
  have hK := Uq.latticeSpecialization.K_mul_of_mem_span_E y h
  rw [← inv_smul_eq_iff₀ (Units.ne_zero _)] at hK
  rw [← hK]
  refine Submodule.smul_of_tower_mem _ _ (Ideal.mul_mem_left _ _ ?_)
  refine (Submodule.span_le (p := (Ideal.span (Set.range
    (Uq.latticeSpecialization.E ℂ G.weightDatum q))).restrictScalars ℂ)).2 ?_ h
  rintro _ ⟨w, hw, rfl⟩
  rcases List.eq_nil_or_concat w with rfl | ⟨w, i, rfl⟩
  · exact absurd hw.symm hn
  · rw [List.concat_eq_append, List.map_append, List.prod_append]
    exact Ideal.mul_mem_left _ _ (by
      rw [List.map_singleton, List.prod_singleton]
      exact Ideal.subset_span ⟨i, rfl⟩)

/-- **The matrix of `R₂₁ R` is triangular** in a basis of weight vectors, modulo the left ideal of
the `E_i`: below the diagonal are words in the `F_i`. -/
theorem IsRMatrix.exists_triangular (hP : P.IsRMatrix) {V : FreeLusztigRep G ℂ q} {κ : Type*}
    [DecidableEq κ] (b : Module.Basis κ ℂ V.obj.V) {wt : κ → Λ}
    (hb : ∀ i, b i ∈ V.obj.weight (wt i)) :
    ∃ x : κ → κ → Uq.latticeSpecialization ℂ G.weightDatum q,
      (∀ i j, entriesOf (P.matrix V) (b.coord i ∘ₗ LinearMap.applyₗ (R := ℂ) (b j)) -
        x i j * Uq.latticeSpecialization.K ℂ G.weightDatum q (-(2 • wt j)) ∈
          Ideal.span (Set.range (Uq.latticeSpecialization.E ℂ G.weightDatum q))) ∧
      (∀ i j, x i j ∈ Submodule.span ℂ {u | ∃ w : List I, wt j + (w.map G.root).sum = wt i ∧
        (w.map (Uq.latticeSpecialization.F ℂ G.weightDatum q)).prod = u}) ∧
      ∀ i j, wt i = wt j → x i j = if i = j then 1 else 0 := by
  classical
  obtain ⟨n₀, hn₀, ⟨l, a, hla, hl, he⟩, r, a', hra, hr, hf⟩ := hP.exists_index_zero
  obtain ⟨S, hS0, hS⟩ := P.exists_entriesOf_matrix V
  let c (i j : κ) (p : (P.ι × Λ) × P.ι × Λ) : ℂ :=
    b.coord i (P.entryOperator V p.1.1 p.1.2 p.2.1 p.2.2 (b j))
  have hc : ∀ {i j p}, c i j p ≠ 0 → p.2.2 = wt j ∧
      p.1.2 = wt j - Finsupp.linearCombination ℕ G.root (P.deg p.2.1) ∧
      wt i = p.1.2 + Finsupp.linearCombination ℕ G.root (P.deg p.1.1) := fun {i j p} h => by
    obtain ⟨h1, h2, h3, -⟩ := entryOperator_ne_zero (hb j) (fun _ hz _ => coord_eq_zero hb hz) h
    exact ⟨h1, h2, h3⟩
  refine ⟨fun i j => ∑ p ∈ S, if p.2.1 = n₀ then (c i j p * a) • P.f p.1.1 else 0,
    fun i j => ?_, fun i j => ?_, fun i j hij => ?_⟩
  · rw [hS, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun p _ => ?_
    change c i j p • _ - _ ∈ _
    by_cases h0 : c i j p = 0
    · simp [h0]
    · obtain ⟨h1, h2, -⟩ := hc h0
      split_ifs with h
      · rw [h, (hn₀ n₀).2 rfl, map_zero, sub_zero] at h2
        rw [h, h1, h2, he, smul_one_mul, mul_smul_comm, mul_assoc, K_mul_K, smul_smul,
          smul_mul_assoc, two_nsmul, neg_add, sub_self]
        exact zero_mem _
      · rw [zero_mul, sub_zero]
        exact Submodule.smul_of_tower_mem _ _
          (Ideal.mul_mem_left _ _ (P.e_mul_K_mem_span (fun h' => h ((hn₀ _).1 h')) _))
  · refine Submodule.sum_mem _ fun p _ => ?_
    split_ifs with h
    · by_cases h0 : c i j p = 0
      · simp [h0]
      · obtain ⟨-, h2, h3⟩ := hc h0
        refine Submodule.smul_mem _ _ ?_
        have h4 : P.f p.1.1 ∈ Submodule.span ℂ (P.f '' {m | P.deg m = P.deg p.1.1}) :=
          Submodule.subset_span ⟨_, rfl, rfl⟩
        rw [P.span_f] at h4
        refine Submodule.span_mono ?_ h4
        rintro _ ⟨w, hw, rfl⟩
        refine ⟨w, ?_, rfl⟩
        rw [h3, h2, h, (hn₀ n₀).2 rfl, map_zero, sub_zero, ← hw, map_list_sum, List.map_map]
        congr 3
        funext i
        simp
    · exact zero_mem _
  · refine (Finset.sum_eq_single ((n₀, wt j), n₀, wt j) (fun p _ hp => ?_) fun hp => ?_).trans ?_
    · refine ite_eq_right_iff.2 fun h => ?_
      have h0 : c i j p = 0 := by
        by_contra h0
        obtain ⟨h1, h2, h3⟩ := hc h0
        rw [h, (hn₀ n₀).2 rfl, map_zero, sub_zero] at h2
        rw [h2, hij, left_eq_add] at h3
        have h4 := (hn₀ _).1 (linearCombination_root_injective G (h3.trans (map_zero _).symm))
        exact hp (Prod.ext (Prod.ext h4 h2) (Prod.ext h h1))
      rw [h0, zero_mul, zero_smul]
    · have h0 : c i j ((n₀, wt j), n₀, wt j) = 0 := by
        change b.coord i (P.entryOperator V n₀ (wt j) n₀ (wt j) (b j)) = 0
        rw [hS0 _ hp, LinearMap.zero_apply, map_zero]
      rw [h0, zero_mul, zero_smul, ite_self]
    · have h0 : c i j ((n₀, wt j), n₀, wt j) = r * l * if i = j then 1 else 0 := by
        change b.coord i (V.obj.ρ _ (V.obj.proj _ (V.obj.ρ _ (V.obj.proj _ (b j))))) = _
        rw [V.obj.proj_of_mem (hb j), hl, hr]
        simp only [map_smul, map_one, LinearMap.smul_apply, Module.End.one_apply,
          V.obj.proj_of_mem (hb j)]
        rw [Module.Basis.coord_apply, b.repr_self_apply, smul_smul, mul_comm l, smul_eq_mul]
        simp only [eq_comm]
      rw [if_pos rfl, h0, hf, smul_smul]
      split_ifs
      · rw [mul_one, mul_assoc r, hla, mul_one, hra, one_smul]
      · rw [mul_zero, zero_mul, zero_mul, zero_smul]

end HalfRMatrix

end StatementNotions.GenusOne

end
