/-
The product formula of a matrix module of a quantum group of finite type is its braiding.
-/
import Canon.Lemmas.QuantumGroup.RMatrix.WordInduction
import Canon.Lemmas.QuantumGroup.RMatrix.LaurentEval
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiDivided
import Canon.Lemmas.QuantumInvariant.BraidConj
import Canon.Lemmas.QuantumInvariant.DiagFactor
import Canon.Lemmas.QuantumInvariant.SingularFactor
import Canon.Lemmas.QuantumInvariant.WeightForm

/-!
# The braiding of a module commutes with the quantum group

Let `C` be a Cartan datum of finite type, `v = s ^ D` a parameter that is not a root of unity and
`ρ` a matrix module of the quantum group `Uq K v (RootDatum.rootLattice C)` that is the sum of
its weight spaces.  The braiding `QuantumGroup.braiding C s ρ ρ w` along a reduced word `w` of the
longest element of the Weyl group is the matrix `R = D Ψ` of the product formula, composed with
the exchange of the two factors, where `D = diagFactor C s ρ` and `Ψ = expFactor C s ρ w`.

## Main results

* `expFactor_mul_map_comul`: `Ψ (ρ ⊗ ρ)(Δ u) = (ρ ⊗ ρ)(Δ̄ u) Ψ` for every `u`.  The identity
  `Δ̄(u) Ψ_w = Ψ_w Δ(u)` holds in the Laurent series over `U ⊗ U`
  (`Uq.gradedHom_comulBar_mul_wordFactor`); its image in the module is an identity of Laurent
  polynomials, because the divided powers of the root vectors act by zero from some exponent on,
  and it is evaluated at `z = 1`.  The root vectors of the module, conjugates by the braid
  elements, are the images of the root vectors of the quantum group (`braidConj_map`).
* `diagFactor_mul_expFactor_mul_map_comul`: `R (ρ ⊗ ρ)(Δ u) = ((ρ ⊗ ρ)(Δ u))^op R`.
* `isBraiding_braiding_of_iSup_weightVectors`: the braiding commutes with the action of the
  quantum group on the tensor square and has the triangular values on `z ⊗ y` for `y` singular;
  `braiding_mulVec_of_forall_F_eq_zero_of_iSup_weightVectors`: its values on `z ⊗ y` for `z`
  killed by every `F_i`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

open HahnSeries

section General

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- The image of the degree map of `U ⊗ U` under an algebra map applied to the
coefficients is a Laurent polynomial, whose value at `z = 1` is the image of the element. -/
theorem exists_polyToSeries_mapCoeff_gradedHom {B : Type*} [Ring B] [Algebra k B]
    (φ : Uq k q R →ₐ[k] B) (ℓ : Λ →+ ℤ) (X : Uq k q R ⊗[k] Uq k q R) :
    ∃ P : AddMonoidAlgebra (B ⊗[k] B) ℤ,
      mapCoeff (Algebra.TensorProduct.map φ φ) (gradedHom k q R ℓ X) =
          polyToSeries (B ⊗[k] B) P ∧
        polyEval (B ⊗[k] B) P = Algebra.TensorProduct.map φ φ X := by
  induction X using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp, by simp⟩
  | add X Y hX hY =>
    obtain ⟨P, hP, hP'⟩ := hX
    obtain ⟨Q, hQ, hQ'⟩ := hY
    exact ⟨P + Q, by rw [map_add, map_add, hP, hQ, map_add], by rw [map_add, hP', hQ', map_add]⟩
  | tmul x y =>
    have hx : x ∈ (⨆ μ, gradedPart k q R μ) := by
      rw [iSup_gradedPart_eq_top]
      exact Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | mem μ x hx =>
      refine ⟨AddMonoidAlgebra.single (ℓ μ) (Algebra.TensorProduct.map φ φ (x ⊗ₜ[k] y)), ?_, ?_⟩
      · rw [gradedHom_tmul ℓ hx, mapCoeff_single, polyToSeries_single]
      · rw [polyEval_single]
    | zero => exact ⟨0, by simp, by simp⟩
    | add x x' _ _ hX hY =>
      obtain ⟨P, hP, hP'⟩ := hX
      obtain ⟨Q, hQ, hQ'⟩ := hY
      exact ⟨P + Q, by rw [TensorProduct.add_tmul, map_add, map_add, hP, hQ, map_add],
        by rw [map_add, hP', hQ', TensorProduct.add_tmul, map_add]⟩

end General

section Word

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {q : kˣ}

omit [DecidableEq I] in
/-- The roots of a reduced word have positive height. -/
theorem height_wordRoot_pos {w : List I} (hw : C.IsReducedWord w) (r : Fin w.length) :
    0 < height (C.wordRoot w r) := by
  have h0 := CartanDatum.IsReducedWord.wordRoot_nonneg C hw r
  have h1 := C.wordRoot_ne_zero w r
  obtain ⟨i, hi⟩ : ∃ i, C.wordRoot w r i ≠ 0 := by
    by_contra h
    exact h1 (Finsupp.ext fun i => by_contra fun hi => h ⟨i, hi⟩)
  have hpos : 0 < C.wordRoot w r i := lt_of_le_of_ne (h0 i) (Ne.symm hi)
  have hh : height (C.wordRoot w r) = ∑ j, C.wordRoot w r j := by
    simp [height, Finsupp.sum_fintype]
  rw [hh]
  exact Finset.sum_pos' (fun j _ => h0 j) ⟨i, Finset.mem_univ i, hpos⟩

end Word

end Uq

open QuantumInvariant HahnSeries

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}

/-- **The second factor of the product formula along a longest word intertwines the
coproduct with the twisted coproduct**, in the module:
`Ψ (ρ ⊗ ρ)(Δ u) = (ρ ⊗ ρ)(Δ̄ u) Ψ` for every element `u` of the quantum group. -/
theorem expFactor_mul_map_comul (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {w : List I} (hw : C.IsLongestWord w)
    (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)) :
    expFactor C s ρ w * Algebra.TensorProduct.map ρ ρ
        (Uq.comul K (s ^ C.index) (RootDatum.rootLattice C) u) =
      Algebra.TensorProduct.map ρ ρ
        (Uq.comulBar K (s ^ C.index) (RootDatum.rootLattice C) u) * expFactor C s ρ w := by
  have hC := hw.isFiniteType
  have hℓ : ∀ r : Fin w.length, 0 < Uq.height (C.wordRoot w r) :=
    fun r => Uq.height_wordRoot_pos hw.1 r
  have h := Uq.gradedHom_comulBar_mul_wordFactor hC hq hw Uq.height hℓ u
  obtain ⟨P, hP, hP1⟩ := Uq.exists_polyToSeries_mapCoeff_gradedHom ρ Uq.height
    (Uq.comulBar K (s ^ C.index) (RootDatum.rootLattice C) u)
  obtain ⟨P', hP', hP1'⟩ := Uq.exists_polyToSeries_mapCoeff_gradedHom ρ Uq.height
    (Uq.comul K (s ^ C.index) (RootDatum.rootLattice C) u)
  have h' := congrArg (mapCoeff (Algebra.TensorProduct.map ρ ρ)) h
  rw [map_mul, map_mul, hP, hP'] at h'
  obtain ⟨N, hN⟩ := exists_dividedPower_eq_zero (ρ := ρ) hq hW
  set t : Fin w.length → ℕ → Matrix ι ι K ⊗[K] Matrix ι ι K := fun r n =>
    Algebra.TensorProduct.map ρ ρ (Uq.quasiTerm ((s ^ C.index) ^ C.d (w.get r))
      (Uq.braidWord K (s ^ C.index) hC hq (w.take r)
        (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) (w.get r)))
      (Uq.braidWord K (s ^ C.index) hC hq (w.take r)
        (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) (w.get r))) n) with ht
  have hwf : mapCoeff (Algebra.TensorProduct.map ρ ρ)
      (Uq.wordFactor K (s ^ C.index) hC hq Uq.height w) =
      (List.ofFn fun r => scaledSeries (Uq.height (C.wordRoot w r)) (t r)).prod := by
    unfold Uq.wordFactor
    rw [map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun r => ?_))
    rw [Function.comp_apply, Uq.quasiFactor, mapCoeff_scaledSeries]
  have ht' : ∀ r n, t r n =
      (((((s ^ C.index) ^ C.d (w.get r)) ^ (n * (n + 1) / 2) : Kˣ) : K) *
        (1 - ((((s ^ C.index) ^ C.d (w.get r)) ^ (-2 : ℤ) : Kˣ) : K)) ^ n *
          qFactorial ((s ^ C.index) ^ C.d (w.get r)) n) •
      (braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
          (w.take r) (eDiv C s ρ (w.get r) n) ⊗ₜ[K]
        braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
          (w.take r) (fDiv C s ρ (w.get r) n)) := by
    intro r n
    rw [ht]
    simp only []
    rw [Uq.quasiTerm_eq_smul_dividedPower (pow_d_pow_ne_one hq (w.get r)), map_smul,
      Algebra.TensorProduct.map_tmul, ← braidConj_map_dividedPower hC hq hW,
      ← braidConj_map_dividedPower hC hq hW]
    rfl
  have ht0 : ∀ r n, N ≤ n → t r n = 0 := by
    intro r n hn
    have h1 : eDiv C s ρ (w.get r) n = 0 := (hN (w.get r) n hn).1
    rw [ht' r n, h1, braidConj_zero, TensorProduct.zero_tmul, smul_zero]
  have key := list_prod_sum_mul_eq_of_scaledSeries (fun r => Uq.height (C.wordRoot w r)) hℓ t N
    ht0 P P' (by rw [← hwf]; exact h')
  rw [hP1, hP1'] at key
  have hexp : expFactor C s ρ w = (List.ofFn fun r => ∑ n ∈ Finset.range N, t r n).prod := by
    unfold expFactor
    refine congrArg List.prod (congrArg List.ofFn (funext fun r => ?_))
    rw [finsum_eq_sum_of_support_subset (s := Finset.range N)]
    · exact Finset.sum_congr rfl fun n _ => (ht' r n).symm
    · intro n hn
      rw [Function.mem_support] at hn
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hlt
      exact hn (by rw [← ht' r n]; exact ht0 r n (not_lt.mp hlt))
  rw [hexp]
  exact key.symm


omit [Fintype I] [DecidableEq I] [DecidableEq ι] in
/-- The matrix on pairs of the flip of a two-tensor is the matrix of the two-tensor with the two
factors of both indices exchanged. -/
theorem kroneckerAlgEquiv_comm [DecidableEq ι] (X : Matrix ι ι K ⊗[K] Matrix ι ι K) :
    Matrix.kroneckerAlgEquiv ι ι K (Algebra.TensorProduct.comm K (Matrix ι ι K) (Matrix ι ι K) X) =
      (Matrix.kroneckerAlgEquiv ι ι K X).submatrix Prod.swap Prod.swap := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y hX hY =>
    rw [map_add, map_add, map_add, hX, hY]
    rfl
  | tmul a b =>
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp [Matrix.kroneckerAlgEquiv_apply, mul_comm]

omit [Fintype I] [DecidableEq I] in
/-- A two-tensor that intertwines an element with its flip gives, after the exchange
of the two factors, a matrix commuting with the flipped element. -/
theorem submatrix_swap_mul_comm {R X : Matrix ι ι K ⊗[K] Matrix ι ι K}
    (h : R * X = Algebra.TensorProduct.comm K (Matrix ι ι K) (Matrix ι ι K) X * R) :
    (Matrix.kroneckerAlgEquiv ι ι K R).submatrix id Prod.swap *
        Matrix.kroneckerAlgEquiv ι ι K
          (Algebra.TensorProduct.comm K (Matrix ι ι K) (Matrix ι ι K) X) =
      Matrix.kroneckerAlgEquiv ι ι K
          (Algebra.TensorProduct.comm K (Matrix ι ι K) (Matrix ι ι K) X) *
        (Matrix.kroneckerAlgEquiv ι ι K R).submatrix id Prod.swap := by
  have h1 := Matrix.submatrix_mul_equiv (Matrix.kroneckerAlgEquiv ι ι K R)
    (Matrix.kroneckerAlgEquiv ι ι K X) id (Equiv.prodComm ι ι) Prod.swap
  have h2 := Matrix.submatrix_mul_equiv (Matrix.kroneckerAlgEquiv ι ι K
    (Algebra.TensorProduct.comm K (Matrix ι ι K) (Matrix ι ι K) X))
    (Matrix.kroneckerAlgEquiv ι ι K R) id (Equiv.refl (ι × ι)) Prod.swap
  rw [Equiv.coe_prodComm] at h1
  rw [Equiv.coe_refl, Matrix.submatrix_id_id] at h2
  calc (Matrix.kroneckerAlgEquiv ι ι K R).submatrix id Prod.swap *
        Matrix.kroneckerAlgEquiv ι ι K
          (Algebra.TensorProduct.comm K (Matrix ι ι K) (Matrix ι ι K) X)
      = (Matrix.kroneckerAlgEquiv ι ι K R).submatrix id Prod.swap *
          (Matrix.kroneckerAlgEquiv ι ι K X).submatrix Prod.swap Prod.swap := by
        rw [kroneckerAlgEquiv_comm]
    _ = (Matrix.kroneckerAlgEquiv ι ι K R *
          Matrix.kroneckerAlgEquiv ι ι K X).submatrix id Prod.swap := h1
    _ = (Matrix.kroneckerAlgEquiv ι ι K
          (Algebra.TensorProduct.comm K (Matrix ι ι K) (Matrix ι ι K) X) *
            Matrix.kroneckerAlgEquiv ι ι K R).submatrix id Prod.swap := by
        rw [← map_mul, h, map_mul]
    _ = _ := h2.symm

/-- The product formula of the module along a longest word intertwines the coproduct with the
opposite coproduct. -/
theorem diagFactor_mul_expFactor_mul_map_comul (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {w : List I} (hw : C.IsLongestWord w)
    (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)) :
    diagFactor C s ρ * expFactor C s ρ w * Algebra.TensorProduct.map ρ ρ
        (Uq.comul K (s ^ C.index) (RootDatum.rootLattice C) u) =
      Algebra.TensorProduct.comm K (Matrix ι ι K) (Matrix ι ι K)
          (Algebra.TensorProduct.map ρ ρ
            (Uq.comul K (s ^ C.index) (RootDatum.rootLattice C) u)) *
        (diagFactor C s ρ * expFactor C s ρ w) := by
  rw [mul_assoc, expFactor_mul_map_comul hq hW hw, ← mul_assoc,
    diagFactor_mul_map_comulBar hq hW, mul_assoc]

/-- The braiding of the module along a longest word commutes with the matrix on pairs of the
opposite coproduct of every element of the quantum group. -/
theorem braiding_mul_comm_map_comul (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {w : List I} (hw : C.IsLongestWord w)
    (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)) :
    braiding C s ρ ρ w * Matrix.kroneckerAlgEquiv ι ι K
        (Algebra.TensorProduct.comm K (Matrix ι ι K) (Matrix ι ι K)
          (Algebra.TensorProduct.map ρ ρ
            (Uq.comul K (s ^ C.index) (RootDatum.rootLattice C) u))) =
      Matrix.kroneckerAlgEquiv ι ι K
          (Algebra.TensorProduct.comm K (Matrix ι ι K) (Matrix ι ι K)
            (Algebra.TensorProduct.map ρ ρ
              (Uq.comul K (s ^ C.index) (RootDatum.rootLattice C) u))) *
        braiding C s ρ ρ w := by
  rw [braiding_eq_submatrix hw]
  exact submatrix_swap_mul_comm (diagFactor_mul_expFactor_mul_map_comul hq hW hw u)

/-- The matrix of `E_i` on the tensor square is the matrix on pairs of its opposite coproduct. -/
theorem tensorE_eq (i : I) :
    tensorE C s ρ i = Matrix.kroneckerAlgEquiv ι ι K
      (Algebra.TensorProduct.comm K (Matrix ι ι K) (Matrix ι ι K)
        (Algebra.TensorProduct.map ρ ρ (Uq.comul K (s ^ C.index) (RootDatum.rootLattice C)
          (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i)))) := by
  rw [Uq.comul_E, map_add, map_add, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.comm_tmul,
    Algebra.TensorProduct.comm_tmul, map_one, LatticeDatum.rootLattice_root, add_comm]
  simp [tensorE, Matrix.kroneckerAlgEquiv_apply]

/-- The matrix of `F_i` on the tensor square is the matrix on pairs of its opposite coproduct. -/
theorem tensorF_eq (i : I) :
    tensorF C s ρ i = Matrix.kroneckerAlgEquiv ι ι K
      (Algebra.TensorProduct.comm K (Matrix ι ι K) (Matrix ι ι K)
        (Algebra.TensorProduct.map ρ ρ (Uq.comul K (s ^ C.index) (RootDatum.rootLattice C)
          (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)))) := by
  rw [Uq.comul_F, map_add, map_add, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.comm_tmul,
    Algebra.TensorProduct.comm_tmul, map_one, LatticeDatum.rootLattice_root, add_comm]
  simp [tensorF, Matrix.kroneckerAlgEquiv_apply]

/-- The matrix of `K_γ` on the tensor square is the matrix on pairs of its opposite
coproduct. -/
theorem tensorK_eq (γ : I →₀ ℤ) :
    tensorK C s ρ γ = Matrix.kroneckerAlgEquiv ι ι K
      (Algebra.TensorProduct.comm K (Matrix ι ι K) (Matrix ι ι K)
        (Algebra.TensorProduct.map ρ ρ (Uq.comul K (s ^ C.index) (RootDatum.rootLattice C)
          (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ)))) := by
  rw [Uq.comul_K, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.comm_tmul]
  simp [tensorK, Matrix.kroneckerAlgEquiv_apply]

/-- The value of the braiding of the module along a reduced word of the longest element on
`z ⊗ y`, when the second factor of the product formula fixes `y ⊗ z`. -/
theorem braiding_mulVec_of_expFactor_mulVec (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {w : List I} (hw : C.IsLongestWord w)
    {κ ν : I → ℤ} {z y : ι → K}
    (hz : IsWeightVector C s ρ κ z) (hy : IsWeightVector C s ρ ν y)
    (h : (Matrix.kroneckerAlgEquiv ι ι K (expFactor C s ρ w)).mulVec (fun p => y p.1 * z p.2) =
      fun p : ι × ι => y p.1 * z p.2) :
    (braiding C s ρ ρ w).mulVec (fun p => z p.1 * y p.2) =
      ((s ^ C.scaledWeightForm κ ν : Kˣ) : K) • fun p : ι × ι => y p.1 * z p.2 := by
  rw [braiding_eq_submatrix hw, submatrix_id_swap_mulVec, map_mul, ← Matrix.mulVec_mulVec]
  have e : (fun p : ι × ι => z p.swap.1 * y p.swap.2) = fun p : ι × ι => y p.1 * z p.2 :=
    funext fun p => mul_comm _ _
  rw [e, h, diagFactor_mulVec hq hW hy hz, CartanDatum.scaledWeightForm_comm]

/-- **The braiding of a module commutes with the quantum group.**  For a Cartan datum of finite
type, a parameter that is not a root of unity and a matrix module that is the sum of its weight
spaces, the braiding along a reduced word of the longest element is a braiding. -/
theorem isBraiding_braiding_of_iSup_weightVectors
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    {w₀ : List I} (hw₀ : C.IsLongestWord w₀) : IsBraiding C s ρ (braiding C s ρ ρ w₀) := by
  refine ⟨fun i => ?_, fun i => ?_, fun γ => ?_, fun κ ν z y hz hy hys => ?_⟩
  · rw [tensorE_eq]
    exact braiding_mul_comm_map_comul hq hW hw₀ _
  · rw [tensorF_eq]
    exact braiding_mul_comm_map_comul hq hW hw₀ _
  · rw [tensorK_eq]
    exact braiding_mul_comm_map_comul hq hW hw₀ _
  · exact braiding_mulVec_of_expFactor_mulVec hq hW hw₀ hz hy
      (expFactor_mulVec_of_isSingular hq hW hw₀.isFiniteType hw₀.1 hys z)

/-- The value of the braiding on `z ⊗ y` when `z` is killed by every `F_i`, in a module that is
the sum of its weight spaces. -/
theorem braiding_mulVec_of_forall_F_eq_zero_of_iSup_weightVectors
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    {w₀ : List I} (hw₀ : C.IsLongestWord w₀) {κ ν : I → ℤ} {z y : ι → K}
    (hz : IsWeightVector C s ρ κ z) (hy : IsWeightVector C s ρ ν y)
    (hzF : ∀ i, (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec z = 0) :
    (braiding C s ρ ρ w₀).mulVec (fun p => z p.1 * y p.2) =
      ((s ^ C.scaledWeightForm κ ν : Kˣ) : K) • fun p : ι × ι => y p.1 * z p.2 :=
  braiding_mulVec_of_expFactor_mulVec hq hW hw₀ hz hy
    (expFactor_mulVec_of_forall_F_eq_zero hq hW hw₀.isFiniteType hw₀.1 y hzF)

end QuantumGroup
