/-
The R-matrix of the h-adic quantum group on finite free modules as the braiding.
-/
import Canon.Lemmas.QuantumGroup.RMatrix.OppositeForm
import Canon.Lemmas.QuantumGroup.RootVectorKernel
import Canon.Lemmas.QuantumGroup.UhIntegral.RootVector
import Canon.Lemmas.QuantumGroup.UhWeightVector
import Canon.Lemmas.QuantumInvariant.BraidingWord
import Canon.Lemmas.QuantumInvariant.GenericFibre
import Canon.Lemmas.QuantumInvariant.TensorLatticeOps
import Canon.Lemmas.QuantumInvariant.WeightFormRing
import Canon.QuantumGroup.UhUniversalRMatrix

/-!
# The universal R-matrix on finite free modules and the braiding

Let `U_h(𝔤)` act on two modules that are free of finite rank over `k⟦X⟧`.  The universal R-matrix
acts on their tensor product, and followed by the exchange of the factors it is an isomorphism of
modules.  Over the field of fractions of `k⟦X⟧` this is the braiding `QuantumGroup.braiding` of the
generic fibres, which is written with divided powers and projections to weight spaces.

## Main results

* `Hadic.IsUniversalRMatrix.submatrix_tensorRep_mul`: an R-matrix gives a map of modules.
* `QuantumGroup.UhB.tensorRep_rMatrixOp_mulVec`: the value of the R-matrix on the tensor of a weight
  vector and a singular weight vector.
* `QuantumGroup.braiding_eq_map_tensorRep_universalRMatrix`: the universal R-matrix gives the
  braiding.
-/

open PowerSeries

open scoped Matrix Kronecker

namespace Hadic

/-- The R-matrix followed by the exchange of the factors commutes with the action through the
coproduct on the tensor products of two modules. -/
theorem IsUniversalRMatrix.submatrix_tensorRep_mul {k : Type*} [CommRing k] {A : Type*} [Ring A]
    [Algebra k⟦X⟧ A] {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {R : completedTensor k A A}
    (hR : IsUniversalRMatrix k Δ R) {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (f : A →ₐ[k⟦X⟧] Matrix m m k⟦X⟧) (g : A →ₐ[k⟦X⟧] Matrix n n k⟦X⟧) (x : A) :
    (tensorRep k f g R).submatrix Prod.swap id * tensorRep k f g (Δ x) =
      tensorRep k g f (Δ x) * (tensorRep k f g R).submatrix Prod.swap id := by
  have hflip : (tensorRep k f g (completedTensorComm k A A (Δ x))).submatrix Prod.swap Prod.swap =
      tensorRep k g f (Δ x) :=
    Matrix.ext fun p q => tensorRep_completedTensorComm k g f (Δ x) p.swap q.swap
  calc (tensorRep k f g R).submatrix Prod.swap id * tensorRep k f g (Δ x)
      = (tensorRep k f g R * tensorRep k f g (Δ x)).submatrix Prod.swap id := by
        rw [Matrix.submatrix_mul _ _ Prod.swap id id Function.bijective_id,
          Matrix.submatrix_id_id]
    _ = _ := by
        rw [← map_mul, hR.mul_comul, map_mul, ← hflip,
          Matrix.submatrix_mul _ _ Prod.swap Prod.swap id Prod.swap_bijective]

end Hadic

namespace QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The form of the Cartan part of the R-matrix is the form of weights, up to the index. -/
theorem UhB.rMatrix.sum_invPairing_mul (x y : I → ℤ) :
    ∑ i, ∑ j, (C.d i : ℚ) * UhB.rMatrix.invPairing C i j * C.d j * ((x i : ℚ) * (y j : ℚ)) =
      (C.scaledWeightForm x y : ℚ) / C.index := by
  set D : Matrix I I ℚ := Matrix.diagonal fun i => (C.d i : ℚ) with hD
  set A : Matrix I I ℚ := C.cartan.map ((↑) : ℤ → ℚ) with hA
  have hP : Matrix.of (fun i j => (C.pairing i j : ℚ)) = D * A := by
    ext i j
    simp [hD, hA, Matrix.diagonal_mul, CartanDatum.pairing]
  have hDinv : IsUnit D.det := by
    rw [hD, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have hAdet : A.det = (C.index : ℚ) := by
    rw [hA, CartanDatum.index]
    exact ((Int.castRingHom ℚ).map_det C.cartan).symm
  have hinv : UhB.rMatrix.invPairing C * D = A⁻¹ := by
    rw [UhB.rMatrix.invPairing, hP, Matrix.mul_inv_rev, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hDinv, Matrix.mul_one]
  have hAinv : ∀ i j, A⁻¹ i j = (C.cartan.adjugate i j : ℚ) / C.index := fun i j => by
    rw [Matrix.inv_def, Matrix.smul_apply, hAdet, Ring.inverse_eq_inv', smul_eq_mul,
      show A = (Int.castRingHom ℚ).mapMatrix C.cartan from rfl, ← RingHom.map_adjugate,
      RingHom.mapMatrix_apply, Matrix.map_apply, div_eq_inv_mul]
    rfl
  have hij : ∀ i j, UhB.rMatrix.invPairing C i j * C.d j =
      (C.cartan.adjugate i j : ℚ) / C.index := fun i j => by
    rw [← hAinv, ← hinv, hD, Matrix.mul_diagonal]
  rw [CartanDatum.scaledWeightForm]
  simp only [mul_assoc, Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Finset.mul_sum,
    Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc (UhB.rMatrix.invPairing C i j), hij]
  ring

variable {k : Type*} [Field k] [Algebra ℚ k] {t : k⟦X⟧} {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι'] (Φ : UhB k C t →ₐ[k⟦X⟧] Matrix ι ι k⟦X⟧)
  (Φ' : UhB k C t →ₐ[k⟦X⟧] Matrix ι' ι' k⟦X⟧)

/-- The Cartan part of the R-matrix multiplies a tensor of weight vectors by the exponential of the
form of their weights. -/
theorem UhB.tensorRep_cartan_mulVec (hC : C.IsFiniteType) {t' : k⟦X⟧}
    (hu : t' * PowerSeries.C (C.index : k) = t) {x y : I → ℤ} {m : ι → k⟦X⟧} {m' : ι' → k⟦X⟧}
    (hm : ∀ i, Φ (UhB.H k C t i) *ᵥ m = ((x i : ℤ) : k⟦X⟧) • m)
    (hm' : ∀ i, Φ' (UhB.H k C t i) *ᵥ m' = ((y i : ℤ) : k⟦X⟧) • m') :
    Hadic.tensorRep k Φ Φ' (UhB.rMatrix.cartan k C t t) *ᵥ (fun p => m p.1 * m' p.2) =
      ((UhB.q k t' ^ C.scaledWeightForm x y : k⟦X⟧ˣ) : k⟦X⟧) • fun p => m p.1 * m' p.2 := by
  have : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (ι × ι' → k⟦X⟧) := Hadic.isAdicComplete_pi X _
  set f : k⟦X⟧ := PowerSeries.C (algebraMap ℚ k ((C.scaledWeightForm x y : ℚ) / C.index)) with hf
  have h0 : Hadic.tensorRep k Φ Φ' (UhB.rMatrix.cartanExponent k C t) *ᵥ
      (fun p => m p.1 * m' p.2) = f • fun p => m p.1 * m' p.2 := by
    simp only [UhB.rMatrix.cartanExponent, map_sum, map_smul, Hadic.tensorRep_tmul,
      Matrix.sum_mulVec, Matrix.smul_mulVec, QuantumInvariant.kronecker_mulVec_pure, hm, hm']
    rw [hf, ← UhB.rMatrix.sum_invPairing_mul]
    simp only [map_sum, map_mul, map_intCast, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => funext fun p => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have key := Hadic.exp_apply_eq_smul (Matrix.toLinAlgEquiv'.toAlgHom.comp
    (Hadic.tensorRep k Φ Φ')) (a := (X * t : k⟦X⟧) • UhB.rMatrix.cartanExponent k C t)
    ⟨t • UhB.rMatrix.cartanExponent k C t, mul_smul _ _ _⟩
    (c := X * t * f) (by simp) (v := fun p => m p.1 * m' p.2) (by
      rw [map_smul, LinearMap.smul_apply, mul_smul (X * t)]
      exact congrArg ((X * t : k⟦X⟧) • ·) h0)
  rw [← UhB.rMatrix.cartan_eq] at key
  refine key.trans ?_
  congr 1
  rw [UhB.q_zpow_val]
  congr 1
  have hi : (C.index : ℚ) ≠ 0 := Int.cast_ne_zero.2 (CartanDatum.index_ne_zero C hC)
  rw [← hu, hf]
  have h1 : PowerSeries.C (C.index : k) *
      PowerSeries.C (algebraMap ℚ k ((C.scaledWeightForm x y : ℚ) / C.index)) =
      PowerSeries.C ((C.scaledWeightForm x y : ℤ) : k) := by
    rw [← map_mul, ← map_intCast (algebraMap ℚ k) C.index, ← map_mul, mul_div_cancel₀ _ hi,
      map_intCast]
  rw [mul_assoc, mul_assoc, h1]
  ring

omit [Fintype I] in
/-- The counit vanishes on the root vectors `E_γ` of every word. -/
theorem UhB.counit_posRootVector (w : List I) (r : Fin w.length) :
    UhB.counit k C t (UhB.posRootVector k C t w r) = 0 := by
  rw [UhB.posRootVector, map_rootVectorE]
  simp only [UhB.counit_E, UhB.counit_F]
  exact rootVectorE_zero_zero _ C _ _ w r

omit [Fintype I] [DecidableEq I] in
/-- An element of the algebra of the `E i` acts on a vector killed by them as its counit. -/
theorem UhB.mulVec_of_mem_adjoin_E {u : UhB k C t}
    (hu : u ∈ Algebra.adjoin k⟦X⟧ (Set.range (UhB.E k C t))) {m : ι → k⟦X⟧}
    (hm : ∀ i, Φ (UhB.E k C t i) *ᵥ m = 0) : Φ u *ᵥ m = UhB.counit k C t u • m := by
  induction hu using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [hm i, UhB.counit_E, zero_smul]
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, Algebra.algebraMap_self, RingHom.id_apply]
  | add x z _ _ hx hz => rw [map_add, map_add, Matrix.add_mulVec, hx, hz, add_smul]
  | mul x z _ _ hx hz =>
    rw [map_mul, map_mul, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_smul, hx, smul_smul, mul_comm]

/-- **The R-matrix on the tensor of a weight vector and a singular weight vector** multiplies it by
the exponential of the form of the two weights. -/
theorem UhB.tensorRep_rMatrixOp_mulVec (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)
    {t' : k⟦X⟧} (hu : t' * PowerSeries.C (C.index : k) = t) {w : List I} (hw : C.IsReducedWord w)
    {x y : I → ℤ} {m : ι → k⟦X⟧} {m' : ι' → k⟦X⟧}
    (hm : ∀ i, Φ (UhB.H k C t i) *ᵥ m = ((x i : ℤ) : k⟦X⟧) • m)
    (hm' : ∀ i, Φ' (UhB.H k C t i) *ᵥ m' = ((y i : ℤ) : k⟦X⟧) • m')
    (hE : ∀ i, Φ' (UhB.E k C t i) *ᵥ m' = 0) :
    Hadic.tensorRep k Φ Φ' (UhB.rMatrixOp k C t hC w) *ᵥ (fun p => m p.1 * m' p.2) =
      ((UhB.q k t' ^ C.scaledWeightForm x y : k⟦X⟧ˣ) : k⟦X⟧) • fun p => m p.1 * m' p.2 := by
  have : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (ι × ι' → k⟦X⟧) := Hadic.isAdicComplete_pi X _
  rw [UhB.rMatrixOp_eq_mul_completedTensorComm_map_quasi, UhB.completedTensorComm_map_quasi,
    map_mul, ← Matrix.mulVec_mulVec, map_list_prod, List.map_ofFn]
  have hprod : ∀ l : List (Matrix (ι × ι') (ι × ι') k⟦X⟧),
      (∀ M ∈ l, M *ᵥ (fun p => m p.1 * m' p.2) = fun p => m p.1 * m' p.2) →
        l.prod *ᵥ (fun p => m p.1 * m' p.2) = fun p => m p.1 * m' p.2 := fun l => by
    induction l with
    | nil => intro _; rw [List.prod_nil, Matrix.one_mulVec]
    | cons M l ih =>
      intro h
      rw [List.prod_cons, ← Matrix.mulVec_mulVec, ih fun N hN => h N (List.mem_cons_of_mem _ hN),
        h M List.mem_cons_self]
  rw [hprod, UhB.tensorRep_cartan_mulVec Φ Φ' hC hu hm hm']
  intro M hM
  obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).1 hM
  refine Hadic.qExp_apply_eq_self (Matrix.toLinAlgEquiv'.toAlgHom.comp (Hadic.tensorRep k Φ Φ')) _
    (UhB.exists_q_pow_sub_inv_smul_eq k t _ _) ?_
  have h0 : Hadic.tensorRep k Φ Φ' (Hadic.tmul k (UhB.negRootVector k C t w r)
      (UhB.posRootVector k C t w r)) *ᵥ (fun p => m p.1 * m' p.2) = 0 := by
    rw [Hadic.tensorRep_tmul, QuantumInvariant.kronecker_mulVec_pure,
      UhB.mulVec_of_mem_adjoin_E Φ' (UhB.posRootVector_mem_adjoin_E hC ht hw r) hE,
      UhB.counit_posRootVector, zero_smul]
    exact funext fun p => mul_zero _
  rw [map_smul, LinearMap.smul_apply]
  exact (congrArg (_ • ·) h0).trans (smul_zero _)

omit [Fintype I] [DecidableEq I] in
variable {Φ Φ'} in
/-- The action of `F_i` on a tensor product of finite free modules, over a field. -/
theorem UhB.IsGenericFibre.map_tensorRep_comul_F {L : Type*} [Field L] [Algebra k⟦X⟧ L] {q : Lˣ}
    {ρ : Uq L q (RootDatum.rootLattice C) →ₐ[L] Matrix ι ι L}
    {ρ' : Uq L q (RootDatum.rootLattice C) →ₐ[L] Matrix ι' ι' L}
    (h : UhB.IsGenericFibre Φ ρ) (h' : UhB.IsGenericFibre Φ' ρ') (i : I) :
    (Hadic.tensorRep k Φ Φ' (UhB.comul k C t (UhB.F k C t i))).map (algebraMap k⟦X⟧ L) =
      ρ (Uq.F L q (RootDatum.rootLattice C) i) ⊗ₖ
          ρ' (Uq.K L q (RootDatum.rootLattice C) (-Finsupp.single i 1)) +
        (1 : Matrix ι ι L) ⊗ₖ ρ' (Uq.F L q (RootDatum.rootLattice C) i) := by
  rw [UhB.comul_F, map_add, Hadic.tensorRep_tmul, Hadic.tensorRep_tmul, map_one, h.F, h'.F,
    h'.K_neg, ← Matrix.map_one (algebraMap k⟦X⟧ L) (map_zero _) (map_one _)]
  exact Matrix.ext fun p r => by
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, map_add, map_mul]

/-- **The R-matrix is the braiding.**  For two finite free modules of `U_h(𝔤)`, the R-matrix along a
reduced word of the longest element followed by the exchange of the factors is, over the field of
fractions, the braiding of the generic fibres. -/
theorem braiding_eq_map_tensorRep_rMatrixOp {L : Type*} [Field L] [Algebra k⟦X⟧ L]
    [IsFractionRing k⟦X⟧ L] {s : Lˣ}
    {ρ : Uq L (s ^ C.index) (RootDatum.rootLattice C) →ₐ[L] Matrix ι ι L}
    {ρ' : Uq L (s ^ C.index) (RootDatum.rootLattice C) →ₐ[L] Matrix ι' ι' L}
    (h : UhB.IsGenericFibre Φ ρ) (h' : UhB.IsGenericFibre Φ' ρ') (hC : C.IsFiniteType)
    (ht : constantCoeff t ≠ 0) {t' : k⟦X⟧} (hu : t' * PowerSeries.C (C.index : k) = t)
    (hs : s = Units.map (algebraMap k⟦X⟧ L : k⟦X⟧ →* L) (UhB.q k t')) {w : List I}
    (hw : C.IsLongestWord w) :
    braiding C s ρ ρ' w =
      ((Hadic.tensorRep k Φ Φ' (UhB.rMatrixOp k C t hC w)).submatrix Prod.swap id).map
        (algebraMap k⟦X⟧ L) := by
  have := algebraRat.charZero k
  have hL : CharZero L :=
    charZero_of_injective_ringHom ((algebraMap k⟦X⟧ L).comp PowerSeries.C).injective
  have hst : s ^ C.index = Units.map (algebraMap k⟦X⟧ L : k⟦X⟧ →* L) (UhB.q k t) := by
    rw [← hu, UhB.q_mul_C_intCast, map_zpow, hs]
  have hq := UhB.pow_ne_one_of_eq_map_q ht hst
  have hW := h.iSup_weightVectors hC ht hst
  have hW' := h'.iSup_weightVectors hC ht hst
  refine eq_of_mul_tensorF_of_mulVec_of_singularSpan hW (singularSpan_eq_top two_ne_zero hC hq hW')
    (braiding_mul_tensorF hq hW hW' hw) (fun i => ?_) fun κ ν z y hz hy hys => ?_
  · rw [← h.map_tensorRep_comul_F h', ← h'.map_tensorRep_comul_F h, ← Matrix.map_mul,
      ← Matrix.map_mul,
      (UhB.isUniversalRMatrix_rMatrixOp k C t hC ht hw).submatrix_tensorRep_mul Φ Φ']
  · rw [braiding_mulVec_of_isSingular hq hW hW' hw hz hy hys]
    obtain ⟨a, m, ha, hm⟩ := exists_smul_eq_algebraMap_comp k z
    obtain ⟨a', m', ha', hm'⟩ := exists_smul_eq_algebraMap_comp k y
    have hqi : ∀ (i : I) (n : ℤ), (((s ^ C.index) ^ ((C.d i : ℤ) * n) : Lˣ) : L) =
        algebraMap k⟦X⟧ L (((UhB.q k t ^ C.d i) ^ n : k⟦X⟧ˣ) : k⟦X⟧) := fun i n => by
      rw [hst, zpow_mul, zpow_natCast _ (C.d i), ← map_pow, ← map_zpow]
      rfl
    have hH : ∀ i, Φ (UhB.H k C t i) *ᵥ m = ((κ i : ℤ) : k⟦X⟧) • m := fun i =>
      UhB.map_H_mulVec_of_map_K_mulVec Φ ht ((mulVec_eq_smul_iff_map ha hm).2
        (by rw [← h.K, ← hqi]; exact hz i))
    have hH' : ∀ i, Φ' (UhB.H k C t i) *ᵥ m' = ((ν i : ℤ) : k⟦X⟧) • m' := fun i =>
      UhB.map_H_mulVec_of_map_K_mulVec Φ' ht ((mulVec_eq_smul_iff_map ha' hm').2
        (by rw [← h'.K, ← hqi]; exact hy i))
    have hE : ∀ i, Φ' (UhB.E k C t i) *ᵥ m' = 0 := fun i => by
      rw [← zero_smul k⟦X⟧ m', mulVec_eq_smul_iff_map ha' hm', ← h'.E, map_zero, zero_smul]
      exact hys i
    have hmm : (algebraMap k⟦X⟧ L ∘ fun p : ι × ι' => m p.1 * m' p.2) =
        algebraMap k⟦X⟧ L (a * a') • fun p : ι × ι' => z p.1 * y p.2 := funext fun p => by
      have e := congrArg₂ (· * ·) (congrFun hm p.1) (congrFun hm' p.2)
      rw [map_mul]
      exact (map_mul _ _ _).trans (e.trans (mul_mul_mul_comm _ _ _ _))
    have hv := (mulVec_eq_smul_iff_map (mul_ne_zero ha ha') hmm).1
      (UhB.tensorRep_rMatrixOp_mulVec Φ Φ' hC ht hu hw.1 hH hH' hE)
    refine funext fun p => Eq.trans ?_ (congrFun hv p.swap).symm
    rw [hs, ← map_zpow]
    exact congrArg (algebraMap k⟦X⟧ L _ * ·) (mul_comm (y p.1) (z p.2))

/-- **The universal R-matrix is the braiding.**  For two finite free modules of `U_h(𝔤)` at the
parameter `v = e^{h/2}` of Habiro and Lê, the universal R-matrix followed by the exchange of the
factors is, over the field of fractions, the braiding of the generic fibres. -/
theorem braiding_eq_map_tensorRep_universalRMatrix
    {Φ : UhB k C (UhB.halfParameter k) →ₐ[k⟦X⟧] Matrix ι ι k⟦X⟧}
    {Φ' : UhB k C (UhB.halfParameter k) →ₐ[k⟦X⟧] Matrix ι' ι' k⟦X⟧} {L : Type*} [Field L]
    [Algebra k⟦X⟧ L] [IsFractionRing k⟦X⟧ L] {s : Lˣ}
    {ρ : Uq L (s ^ C.index) (RootDatum.rootLattice C) →ₐ[L] Matrix ι ι L}
    {ρ' : Uq L (s ^ C.index) (RootDatum.rootLattice C) →ₐ[L] Matrix ι' ι' L}
    (h : UhB.IsGenericFibre Φ ρ) (h' : UhB.IsGenericFibre Φ' ρ') (hC : C.IsFiniteType) {t' : k⟦X⟧}
    (hu : t' * PowerSeries.C (C.index : k) = UhB.halfParameter k)
    (hs : s = Units.map (algebraMap k⟦X⟧ L : k⟦X⟧ →* L) (UhB.q k t'))
    (w : {w : List I // C.IsLongestWord w}) :
    braiding C s ρ ρ' w =
      ((Hadic.tensorRep k Φ Φ' (UhB.universalRMatrix k C hC w)).submatrix Prod.swap id).map
        (algebraMap k⟦X⟧ L) :=
  have := algebraRat.charZero k
  braiding_eq_map_tensorRep_rMatrixOp Φ Φ' h h' hC (by simp [UhB.halfParameter]) hu hs w.2

end QuantumGroup
