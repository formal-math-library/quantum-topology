/-
The enhanced Yang–Baxter operator of an irreducible module of a quantum group.
-/
import Canon.Lemmas.MelvinMorton.MarkovInvariance
import Canon.Lemmas.QuantumInvariant.HighestWeightUnique
import Canon.Lemmas.QuantumInvariant.KnotValueUnique
import Canon.Lemmas.YangBaxter.ColoredJones

/-!
# The enhanced Yang–Baxter operator of an irreducible module of a quantum group

Let `ρ` be an irreducible highest weight module of finite dimension of the quantum group of a
Cartan datum of finite type, given by matrices, at a parameter that is not a root of unity. Its
braiding `c` (the action of the universal `R`-matrix followed by the flip) and the action `G` of
`K_{-2ρ}` are the first two entries of an enhanced Yang–Baxter operator `(R, μ, a, 1)` on `ℂ^N`,
and `a` is the twist of the module. The invariant that this operator attaches to a braid is a
state sum of the module on a braid word, and it depends neither on the module, nor on the reduced
word of the longest element that enters the braiding, nor on the braid, but only on the highest
weight and on the oriented link that the braid closes to.

## Main results

* `YangBaxter.map_toLin'_toLin'`, `YangBaxter.partialTraceRight_ofPairMatrix_toLin'`,
  `YangBaxter.piTensorProduct_map_toLin'`: tensor products, partial traces and tensor powers of
  endomorphisms of `ℂ^N` in terms of matrices.
* `YangBaxter.wordMatrix_eq_wordOp_reverse`: the matrix of a braid word, in which the last letter
  acts first, is the operator of the reversed word in the state sums of the quantum invariants.
* `YangBaxter.EnhancedYangBaxterOperator.invariant_mk_eq`: the invariant of the braid of a word
  as a trace of matrices.
* `QuantumInvariant.exists_enhancedOperator`: the enhanced Yang–Baxter operator of an irreducible
  module.
* `QuantumInvariant.enhancedOperator_a_eq`: its first scalar is the twist `s ^ (D c)`.
* `QuantumInvariant.enhancedOperator_invariant_mk`: its invariant on the braid of a word is the
  deframed state sum of the module on the reversed word.
* `QuantumInvariant.enhancedOperator_invariant_eq`: the invariant only depends on the highest
  weight and on the closure of the braid.
-/

open TensorProduct

open scoped Kronecker Manifold

namespace YangBaxter

open QuantumInvariant QuantumInvariant.IsLinkValue

section Matrices

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The tensor product of the endomorphisms of `I → ℂ` with matrices `A` and `B` has the
Kronecker product `A ⊗ₖ B` as its matrix in the basis `e_a ⊗ e_b`. -/
theorem map_toLin'_toLin' (A B : Matrix I I ℂ) :
    TensorProduct.map (Matrix.toLin' A) (Matrix.toLin' B) = ofPairMatrix (A ⊗ₖ B) := by
  have h := TensorProduct.toMatrix_map (Pi.basisFun ℂ I) (Pi.basisFun ℂ I) (Pi.basisFun ℂ I)
    (Pi.basisFun ℂ I) (Matrix.toLin' A) (Matrix.toLin' B)
  rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin']
    at h
  rw [← h]
  exact (Matrix.toLin_toMatrix _ _ _).symm

/-- The partial trace over the second factor of `X (id ⊗ μ)`, for the endomorphism `X` with
matrix `M` and the endomorphism `μ` with matrix `G`. -/
theorem partialTraceRight_ofPairMatrix_toLin' {M : Matrix (I × I) (I × I) ℂ} (G : Matrix I I ℂ)
    (t : ℂ) (h : ∀ a b, ∑ x, ∑ y, G y x * M (a, x) (b, y) = t * (1 : Matrix I I ℂ) a b) :
    partialTraceRight ℂ (I → ℂ) (I → ℂ)
        (ofPairMatrix M ∘ₗ LinearMap.lTensor (I → ℂ) (Matrix.toLin' G)) =
      t • LinearMap.id := by
  have h1 : LinearMap.lTensor (I → ℂ) (Matrix.toLin' G) =
      ofPairMatrix ((1 : Matrix I I ℂ) ⊗ₖ G) := by
    rw [← map_toLin'_toLin', Matrix.toLin'_one]
    rfl
  rw [h1, ← Module.End.mul_eq_comp, ← map_mul]
  apply (LinearMap.toMatrix (Pi.basisFun ℂ I) (Pi.basisFun ℂ I)).injective
  ext a b
  rw [toMatrix_partialTraceRight (Pi.basisFun ℂ I) (Pi.basisFun ℂ I), map_smul,
    LinearMap.toMatrix_id, Matrix.smul_apply, smul_eq_mul, ← h a b]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h2 : LinearMap.toMatrix ((Pi.basisFun ℂ I).tensorProduct (Pi.basisFun ℂ I))
      ((Pi.basisFun ℂ I).tensorProduct (Pi.basisFun ℂ I))
      (ofPairMatrix (M * ((1 : Matrix I I ℂ) ⊗ₖ G))) = M * ((1 : Matrix I I ℂ) ⊗ₖ G) :=
    LinearMap.toMatrix_toLin _ _ _
  rw [h2, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, mul_comm]
  · intro p _ hp
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hp, zero_mul, mul_zero]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

end Matrices

section Words

variable {N : ℕ}

/-- The tensor power of the endomorphism of `ℂ^N` with matrix `G` has the tensor power of `G` as
its matrix in the basis of pure tensors of basis vectors. -/
theorem piTensorProduct_map_toLin' (m : ℕ) (G : Matrix (Fin N) (Fin N) ℂ) :
    (PiTensorProduct.map fun _ : Fin m => Matrix.toLin' G) =
      Matrix.toLin (Basis.piTensorProduct fun _ : Fin m => Pi.basisFun ℂ (Fin N))
        (Basis.piTensorProduct fun _ : Fin m => Pi.basisFun ℂ (Fin N)) (powOp G) := by
  refine (Basis.piTensorProduct fun _ : Fin m => Pi.basisFun ℂ (Fin N)).ext fun g => ?_
  rw [Matrix.toLin_self, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod]
  have h1 : (fun j : Fin m => Matrix.toLin' G (Pi.basisFun ℂ (Fin N) (g j))) =
      fun j => ∑ a : Fin N, G a (g j) • Pi.basisFun ℂ (Fin N) a := by
    funext j
    rw [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]
    funext a
    simp [Pi.basisFun_apply, Finset.sum_apply, Pi.single_apply]
  rw [h1, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [MultilinearMap.map_smul_univ, powOp_apply, Basis.piTensorProduct_apply]

/-- The matrix of a letter of a braid word is the matrix of the braiding or of its inverse on two
neighbouring slots. -/
theorem letterMatrix_eq_siteOp (M M' : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (m : ℕ)
    (x : Fin (m - 1) × Bool) :
    letterMatrix M M' m x = siteOp x.1 (if x.2 then M else M') := by
  obtain ⟨i, b⟩ := x
  ext f g
  cases b <;> rfl

/-- A letter appended to a word acts last. -/
theorem wordOp_append_singleton {m : ℕ} (c : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)
    (w : List (Fin (m - 1) × Bool)) (l : Fin (m - 1) × Bool) :
    wordOp c (w ++ [l]) = siteOp l.1 (if l.2 then c else c⁻¹) * wordOp c w := by
  induction w with
  | nil => simp [wordOp]
  | cons x w ih => rw [List.cons_append, wordOp, ih, wordOp, mul_assoc]

/-- The matrix of a braid word, in which the last letter acts first, is the operator of the
reversed word in the state sums of the quantum invariants, in which the first letter acts
first. -/
theorem wordMatrix_eq_wordOp_reverse (c : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (m : ℕ)
    (w : List (Fin (m - 1) × Bool)) : wordMatrix c c⁻¹ m w = wordOp c w.reverse := by
  induction w with
  | nil => rw [wordMatrix_nil]; rfl
  | cons x w ih =>
    rw [wordMatrix_cons, ih, List.reverse_cons, wordOp_append_singleton, letterMatrix_eq_siteOp]

end Words

namespace EnhancedYangBaxterOperator

variable {N : ℕ} (E : EnhancedYangBaxterOperator (Fin N → ℂ))

/-- The inverse of the `R`-matrix has the inverse matrix. -/
theorem R_symm_toLinearMap {c : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ}
    (hR : E.R.toLinearMap = ofPairMatrix c) : E.R.symm.toLinearMap = ofPairMatrix c⁻¹ := by
  have h1 : ofPairMatrix c * E.R.symm.toLinearMap = 1 := by
    rw [← hR]
    exact LinearMap.ext fun x => E.R.apply_symm_apply x
  have h2 : c * ofPairMatrix.symm E.R.symm.toLinearMap = 1 := by
    have := congrArg ofPairMatrix.symm h1
    rwa [map_mul, AlgEquiv.symm_apply_apply, map_one] at this
  rw [Matrix.inv_eq_right_inv h2, AlgEquiv.apply_symm_apply]

/-- **The invariant of a braid word as a state sum.** For an enhanced Yang–Baxter operator on
`ℂ^N` whose `R`-matrix has the matrix `c` and whose `μ` has the matrix `G`, the invariant of the
braid of a word is the trace of the tensor power of `G` times the operator of the reversed word,
with the two normalising factors. -/
theorem invariant_mk_eq {c : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ}
    {G : Matrix (Fin N) (Fin N) ℂ} (hR : E.R.toLinearMap = ofPairMatrix c)
    (hμ : E.μ.toLinearMap = Matrix.toLin' G) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    E.invariant (Braid.BraidGroup.mk n (FreeGroup.mk w)) =
      (E.a : ℂ) ^ (-wordWrithe w) * (E.b : ℂ) ^ (-(n : ℤ)) *
        (powOp G * wordOp c w.reverse).trace := by
  unfold invariant
  rw [E.braidRep_mk (Pi.basisFun ℂ (Fin N)) c c⁻¹ hR (E.R_symm_toLinearMap hR) n w, hμ,
    piTensorProduct_map_toLin', ← Matrix.toLin_mul,
    LinearMap.trace_eq_matrix_trace ℂ
      (Basis.piTensorProduct fun _ : Fin n => Pi.basisFun ℂ (Fin N)),
    LinearMap.toMatrix_toLin, wordMatrix_eq_wordOp_reverse, Matrix.trace_mul_comm]
  rfl

end EnhancedYangBaxterOperator

end YangBaxter

namespace QuantumInvariant

open QuantumGroup YangBaxter IsLinkValue SiteMatrix

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (s : ℂˣ)

/-- **The enhanced Yang–Baxter operator of an irreducible module.** -/
theorem exists_enhancedOperator (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (wt : I → ℤ)
    {N : ℕ} (ρ : Uq ℂ (s ^ C.index) (RootDatum.rootLattice C) →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (hρ : IsHighestWeightSum C s ρ fun _ => wt) (w₀ : List I) (hw₀ : C.IsLongestWord w₀) :
    ∃ E : EnhancedYangBaxterOperator (Fin N → ℂ),
      E.R.toLinearMap = ofPairMatrix (braiding C s ρ ρ w₀) ∧
        E.μ.toLinearMap = Matrix.toLin'
          (ρ (Uq.K ℂ (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) ∧
          E.a = s ^ IsKnotValue.scaledCasimir C wt ∧ E.b = 1 := by
  have hbr := isBraiding_braiding C s hq ρ _ hρ w₀ hw₀
  have hdet := isUnit_det_braiding C s ρ hq _ hρ w₀ hw₀
  have hGG' : ρ (Uq.K ℂ (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) *
      ρ (Uq.K ℂ (s ^ C.index) (RootDatum.rootLattice C) C.twoRho) = 1 := by
    rw [← map_mul, Uq.K_mul_K, neg_add_cancel, Uq.K_zero, map_one]
  have hG'G : ρ (Uq.K ℂ (s ^ C.index) (RootDatum.rootLattice C) C.twoRho) *
      ρ (Uq.K ℂ (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) = 1 := by
    rw [← map_mul, Uq.K_mul_K, add_neg_cancel, Uq.K_zero, map_one]
  refine ⟨{
    R := LinearEquiv.ofLinearMap (ofPairMatrix (braiding C s ρ ρ w₀))
      (ofPairMatrix (braiding C s ρ ρ w₀)⁻¹)
      (by rw [← Module.End.mul_eq_comp, ← map_mul, Matrix.mul_nonsing_inv _ hdet, map_one]; rfl)
      (by rw [← Module.End.mul_eq_comp, ← map_mul, Matrix.nonsing_inv_mul _ hdet, map_one]; rfl)
    μ := LinearEquiv.ofLinearMap
      (Matrix.toLin' (ρ (Uq.K ℂ (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))))
      (Matrix.toLin' (ρ (Uq.K ℂ (s ^ C.index) (RootDatum.rootLattice C) C.twoRho)))
      (by rw [← Matrix.toLin'_mul, hGG', Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hG'G, Matrix.toLin'_one])
    a := s ^ IsKnotValue.scaledCasimir C wt
    b := 1
    yang_baxter := yang_baxter_ofPairMatrix (by
      have h := hbr.yangBaxter C s ρ hq _ hρ
      rwa [siteOp_eq_pair, siteOp_eq_pair] at h)
    comm := by
      change ofPairMatrix (braiding C s ρ ρ w₀) ∘ₗ TensorProduct.map (Matrix.toLin' _)
        (Matrix.toLin' _) = TensorProduct.map (Matrix.toLin' _) (Matrix.toLin' _) ∘ₗ
          ofPairMatrix (braiding C s ρ ρ w₀)
      rw [map_toLin'_toLin', ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul,
        ← map_mul]
      exact congrArg _ (hbr.2.2.1 (-C.twoRho))
    trace_R := by
      change partialTraceRight ℂ _ _ (ofPairMatrix (braiding C s ρ ρ w₀) ∘ₗ
        LinearMap.lTensor _ (Matrix.toLin' _)) = _
      rw [partialTraceRight_ofPairMatrix_toLin' _ _
        (partialTrace_braiding C s ρ hq wt hρ w₀ hw₀), Units.val_one, mul_one]
    trace_R_symm := by
      change partialTraceRight ℂ _ _ (ofPairMatrix (braiding C s ρ ρ w₀)⁻¹ ∘ₗ
        LinearMap.lTensor _ (Matrix.toLin' _)) = _
      rw [partialTraceRight_ofPairMatrix_toLin' _ _
        (hbr.partialTrace_inv C s ρ hq hw₀.isFiniteType wt hρ hdet), Units.val_one, mul_one,
        zpow_neg, Units.val_inv_eq_inv_val] }, rfl, rfl, rfl, rfl⟩

/-- The product of the two scalars of an enhanced Yang–Baxter operator is determined. -/
theorem EnhancedYangBaxterOperator.a_mul_b_eq {N : ℕ} (hN : 0 < N)
    (E : EnhancedYangBaxterOperator (Fin N → ℂ)) {c : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ}
    {G : Matrix (Fin N) (Fin N) ℂ} (hR : E.R.toLinearMap = ofPairMatrix c)
    (hμ : E.μ.toLinearMap = Matrix.toLin' G) {t : ℂ}
    (h : ∀ a b, ∑ x, ∑ y, G y x * c (a, x) (b, y) = t * (1 : Matrix (Fin N) (Fin N) ℂ) a b) :
    (E.a : ℂ) * (E.b : ℂ) = t := by
  have h1 := E.trace_R
  rw [hR, hμ, partialTraceRight_ofPairMatrix_toLin' G t h] at h1
  have h2 := congrFun (LinearMap.congr_fun h1 (Pi.single ⟨0, hN⟩ 1)) ⟨0, hN⟩
  simpa using h2.symm

/-- The first scalar of the enhanced Yang–Baxter operator of an irreducible module with
`b = 1` is the twist `q ^ (c / 2) = s ^ (D c)` of the module. -/
theorem enhancedOperator_a_eq (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (wt : I → ℤ)
    {N : ℕ} (hN : 0 < N)
    (ρ : Uq ℂ (s ^ C.index) (RootDatum.rootLattice C) →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (hρ : IsHighestWeightSum C s ρ fun _ => wt) (w₀ : List I) (hw₀ : C.IsLongestWord w₀)
    (E : EnhancedYangBaxterOperator (Fin N → ℂ))
    (hR : E.R.toLinearMap = ofPairMatrix (braiding C s ρ ρ w₀))
    (hμ : E.μ.toLinearMap = Matrix.toLin'
      (ρ (Uq.K ℂ (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))))
    (hb : E.b = 1) : E.a = s ^ IsKnotValue.scaledCasimir C wt := by
  have h := EnhancedYangBaxterOperator.a_mul_b_eq hN E hR hμ
    (partialTrace_braiding C s ρ hq wt hρ w₀ hw₀)
  rw [hb, Units.val_one, mul_one] at h
  exact Units.ext h

/-- **The invariant of a braid word for an irreducible module.** -/
theorem enhancedOperator_invariant_mk (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (wt : I → ℤ) {N : ℕ} (hN : 0 < N)
    (ρ : Uq ℂ (s ^ C.index) (RootDatum.rootLattice C) →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (hρ : IsHighestWeightSum C s ρ fun _ => wt) (w₀ : List I) (hw₀ : C.IsLongestWord w₀)
    (E : EnhancedYangBaxterOperator (Fin N → ℂ))
    (hR : E.R.toLinearMap = ofPairMatrix (braiding C s ρ ρ w₀))
    (hμ : E.μ.toLinearMap = Matrix.toLin'
      (ρ (Uq.K ℂ (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))))
    (hb : E.b = 1) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    E.invariant (Braid.BraidGroup.mk n (FreeGroup.mk w)) =
      IsKnotValue.deframe C s wt (wordWrithe w) (wordTrace C s ρ w₀ w.reverse) := by
  rw [E.invariant_mk_eq hR hμ w, enhancedOperator_a_eq C s hq wt hN ρ hρ w₀ hw₀ E hR hμ hb, hb,
    Units.val_one, one_zpow, mul_one, IsKnotValue.deframe, ← Units.val_zpow_eq_zpow_val,
    ← zpow_mul, mul_neg, mul_comm (IsKnotValue.scaledCasimir C wt)]
  rfl

/-- **The invariant does not depend on the module, the longest word or the braid.** -/
theorem enhancedOperator_invariant_eq (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (wt : I → ℤ) {N N' : ℕ} (hN : 0 < N) (hN' : 0 < N')
    (ρ : Uq ℂ (s ^ C.index) (RootDatum.rootLattice C) →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (ρ' : Uq ℂ (s ^ C.index) (RootDatum.rootLattice C) →ₐ[ℂ] Matrix (Fin N') (Fin N') ℂ)
    (hρ : IsHighestWeightSum C s ρ fun _ => wt) (hρ' : IsHighestWeightSum C s ρ' fun _ => wt)
    (w₀ w₀' : List I) (hw₀ : C.IsLongestWord w₀) (hw₀' : C.IsLongestWord w₀')
    (E : EnhancedYangBaxterOperator (Fin N → ℂ)) (E' : EnhancedYangBaxterOperator (Fin N' → ℂ))
    (hR : E.R.toLinearMap = ofPairMatrix (braiding C s ρ ρ w₀))
    (hμ : E.μ.toLinearMap = Matrix.toLin'
      (ρ (Uq.K ℂ (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))))
    (hb : E.b = 1)
    (hR' : E'.R.toLinearMap = ofPairMatrix (braiding C s ρ' ρ' w₀'))
    (hμ' : E'.μ.toLinearMap = Matrix.toLin'
      (ρ' (Uq.K ℂ (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))))
    (hb' : E'.b = 1) {n n' m : ℕ} {β : Braid.BraidGroup n} {β' : Braid.BraidGroup n'}
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hL : Braid.IsClosure β L)
    (hL' : Braid.IsClosure β' L') (h : L.Equivalent L') :
    E.invariant β = E'.invariant β' := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have hn : n = 0 := by
      obtain ⟨w, L₀, -, ⟨f, hf, -⟩, -⟩ := hL
      by_contra h0
      obtain ⟨c, -, -⟩ := hf ⟨0, Nat.pos_of_ne_zero h0⟩
      exact c.elim0
    have hn' : n' = 0 := by
      obtain ⟨w, L₀, -, ⟨f, hf, -⟩, -⟩ := hL'
      by_contra h0
      obtain ⟨c, -, -⟩ := hf ⟨0, Nat.pos_of_ne_zero h0⟩
      exact c.elim0
    subst hn hn'
    have h0 : Subsingleton (Braid.BraidGroup 0) :=
      Braid.BraidGroup.subsingleton_of_le_one (Nat.zero_le 1)
    rw [Subsingleton.elim β 1, Subsingleton.elim β' 1, E.invariant_one, E'.invariant_one,
      pow_zero, pow_zero]
  · have hn : 1 ≤ n := hL.one_le_of_one_le hm
    have hn' : 1 ≤ n' := hL'.one_le_of_one_le hm
    have h1 : E.invariant β = E.invariant β' :=
      E.invariant_eq_of_markovEquiv (x := ⟨n, β⟩) (y := ⟨n', β'⟩)
        (Braid.markovEquiv_of_equivalent_closures hn hn' hL hL' h)
    obtain ⟨u, rfl⟩ := Braid.exists_mk_eq β'
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have : Nonempty (Fin N') := ⟨⟨0, hN'⟩⟩
    rw [h1, enhancedOperator_invariant_mk C s hq wt hN ρ hρ w₀ hw₀ E hR hμ hb,
      enhancedOperator_invariant_mk C s hq wt hN' ρ' hρ' w₀' hw₀' E' hR' hμ' hb',
      wordTrace_eq_of_isHighestWeightSum C s ρ hq wt ρ' hρ hρ' w₀ w₀' hw₀ hw₀']

end QuantumInvariant
