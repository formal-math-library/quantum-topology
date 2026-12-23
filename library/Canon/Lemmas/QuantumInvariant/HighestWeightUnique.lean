/-
Irreducible modules of the same highest weight have the same state sums.
-/
import Canon.Lemmas.QuantumInvariant.WordTrace
import Canon.Lemmas.QuantumInvariant.BraidingHighestWeight
import Canon.Lemmas.QuantumInvariant.TensorGeneration
import Canon.Lemmas.QuantumInvariant.TensorLatticeOps
import Canon.Lemmas.QuantumGroup.HighestWeight.Classification
import Canon.Lemmas.RootSystem.WordPositivity

/-!
# Independence of the module and of the longest word

Two irreducible modules of the quantum group with the same highest weight are isomorphic, an
isomorphism carries the braiding of one to a matrix with the two properties of the braiding of
the other, and the braiding is unique; so the framed state sums of the two modules, along any
two reduced words of the longest element, agree on every braid word.

## Main results

* `QuantumInvariant.tensorPow n T`: the `n`-fold tensor power of a matrix that need not be
  square; `QuantumInvariant.tensorPow_mul_wordOp`: the tensor power of an invertible matrix
  carries the operator of a braid word to the operator of the word for the transported matrix.
* `QuantumInvariant.exists_intertwiner_of_isHighestWeightSum`: two irreducible modules given by
  matrices, with singular vectors of the same weight, are isomorphic.
* `QuantumGroup.IsBraiding.conj`: an isomorphism of modules carries a braiding to a braiding.
* `QuantumInvariant.wordTrace_eq_of_isHighestWeightSum`: the framed state sums of two
  irreducible modules of the same highest weight agree.
-/

open scoped Kronecker

namespace QuantumInvariant

open QuantumGroup IsLinkValue

section TensorPower

variable {K : Type*} [Field K] {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] {n : ℕ}

/-- The `n`-fold tensor power of a matrix that need not be square: its entry at two states is
the product, over the slots, of the entries of the matrix. -/
def tensorPow (n : ℕ) (T : Matrix α β K) : Matrix (Fin n → α) (Fin n → β) K :=
  Matrix.of fun f g => ∏ j, T (f j) (g j)

omit [Fintype α] [Fintype γ] in
/-- The tensor power of a product of two matrices is the product of their tensor powers. -/
theorem tensorPow_mul (A : Matrix α β K) (B : Matrix β γ K) :
    (tensorPow n A * tensorPow n B : Matrix (Fin n → α) (Fin n → γ) K) = tensorPow n (A * B) := by
  ext f g
  change ∑ k : Fin n → β, (∏ j, A (f j) (k j)) * ∏ j, B (k j) (g j) =
    ∏ j, ∑ b, A (f j) b * B b (g j)
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.prod_mul_distrib.symm

omit [Fintype α] in
/-- The tensor power of the identity matrix is the identity matrix. -/
theorem tensorPow_one [DecidableEq α] :
    (tensorPow n (1 : Matrix α α K) : Matrix (Fin n → α) (Fin n → α) K) = 1 := by
  ext f g
  change (∏ j, (1 : Matrix α α K) (f j) (g j)) = (1 : Matrix (Fin n → α) (Fin n → α) K) f g
  simp only [Matrix.one_apply]
  rw [Fintype.prod_boole]
  by_cases h : f = g
  · rw [if_pos h, if_pos fun j => congrFun h j]
  · rw [if_neg h, if_neg fun h' => h (funext h')]

omit [Fintype α] in
/-- The transpose of an operator on two neighbouring slots is the operator of the transpose. -/
theorem siteOp_transpose [DecidableEq α] (i : Fin (n - 1)) (X : Matrix (α × α) (α × α) K) :
    (siteOp i X).transpose = siteOp i X.transpose := by
  ext f g
  simp only [Matrix.transpose_apply, siteOp, Matrix.of_apply]
  by_cases h : ∀ j : Fin n, j.val ≠ i.val → j.val ≠ i.val.succ → f j = g j
  · rw [if_pos h, if_pos fun j h1 h2 => (h j h1 h2).symm]
  · rw [if_neg h, if_neg fun h' => h fun j h1 h2 => (h' j h1 h2).symm]

/-- The tensor power of a matrix `T` carries an operator on two neighbouring slots to the
operator of the matrix that `T ⊗ T` carries the given one to. -/
theorem tensorPow_mul_siteOp [DecidableEq α] [DecidableEq β] (T : Matrix α β K)
    {X : Matrix (β × β) (β × β) K} {X' : Matrix (α × α) (α × α) K}
    (h : (T ⊗ₖ T) * X = X' * (T ⊗ₖ T)) (i : Fin (n - 1)) :
    (tensorPow n T * siteOp i X : Matrix (Fin n → α) (Fin n → β) K) =
      siteOp i X' * tensorPow n T := by
  have hne : (⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ : Fin n) ≠
      ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ := fun h =>
    (Nat.lt_succ_self _).ne (congrArg Fin.val h)
  ext f g
  set p : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ with hp
  set p' : Fin n := ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ with hp'
  have hr : (siteOp i X' * tensorPow n T : Matrix (Fin n → α) (Fin n → β) K) f g =
      (X' * (T ⊗ₖ T)) (f p, f p') (g p, g p') *
        ∏ j ∈ (Finset.univ.erase p).erase p', T (f j) (g j) := by
    have h1 := siteOp_mulVec_apply i X' (fun k => tensorPow n T k g) f (p := p) (p' := p') rfl rfl
    have h2 : (siteOp i X' * tensorPow n T : Matrix (Fin n → α) (Fin n → β) K) f g =
        (siteOp i X').mulVec (fun k => tensorPow n T k g) f := rfl
    rw [h2, h1, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h3 := prod_update_update (fun j a => T a (g j)) f hne q.1 q.2
    simp only [tensorPow, Matrix.of_apply, Matrix.kroneckerMap_apply]
    rw [h3]
    ring
  have hl : (tensorPow n T * siteOp i X : Matrix (Fin n → α) (Fin n → β) K) f g =
      ((T ⊗ₖ T) * X) (f p, f p') (g p, g p') *
        ∏ j ∈ (Finset.univ.erase p).erase p', T (f j) (g j) := by
    have h1 := siteOp_mulVec_apply i X.transpose (fun k => tensorPow n T f k) g (p := p)
      (p' := p') rfl rfl
    have h2 : (tensorPow n T * siteOp i X : Matrix (Fin n → α) (Fin n → β) K) f g =
        (siteOp i X.transpose).mulVec (fun k => tensorPow n T f k) g := by
      rw [← siteOp_transpose]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [h2, h1, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h3 := prod_update_update (fun j b => T (f j) b) g hne q.1 q.2
    simp only [tensorPow, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
    rw [h3]
    ring
  rw [hl, hr, h]

omit [Fintype γ] in
/-- A matrix `P` with a two-sided inverse `Q` that carries `A` to `B` carries the inverse of `A`
to the inverse of `B`, also when `A` is not invertible and both inverses are zero. -/
theorem mul_inv_eq_inv_mul_of_mul_eq_mul [DecidableEq α] [DecidableEq β] {P : Matrix α β K}
    {Q : Matrix β α K} (hQP : Q * P = 1) (hPQ : P * Q = 1) {A : Matrix β β K}
    {B : Matrix α α K} (h : P * A = B * P) : P * A⁻¹ = B⁻¹ * P := by
  have hB : B = P * A * Q := by rw [h, Matrix.mul_assoc, hPQ, Matrix.mul_one]
  have hA : A = Q * B * P := by
    rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
  by_cases hu : IsUnit A.det
  · have hinv : B * (P * A⁻¹ * Q) = 1 := by
      calc B * (P * A⁻¹ * Q) = P * (A * (Q * P) * A⁻¹) * Q := by
            rw [hB]
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hQP, Matrix.mul_one, Matrix.mul_nonsing_inv A hu, Matrix.mul_one, hPQ]
    rw [Matrix.inv_eq_right_inv hinv, Matrix.mul_assoc, hQP, Matrix.mul_one]
  · have hu' : ¬ IsUnit B.det := fun hB' => hu <| by
      have hinv : A * (Q * B⁻¹ * P) = 1 := by
        calc A * (Q * B⁻¹ * P) = Q * (B * (P * Q) * B⁻¹) * P := by
              rw [hA]
              simp only [Matrix.mul_assoc]
          _ = 1 := by
              rw [hPQ, Matrix.mul_one, Matrix.mul_nonsing_inv B hB', Matrix.mul_one, hQP]
      exact Matrix.isUnit_det_of_right_inverse hinv
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hu, Matrix.nonsing_inv_apply_not_isUnit _ hu',
      Matrix.mul_zero, Matrix.zero_mul]

omit [Fintype β] [Fintype γ] in
/-- The Kronecker square of a matrix with a left inverse has the Kronecker square of the left
inverse as a left inverse. -/
theorem kronecker_mul_kronecker_eq_one [DecidableEq β] {T : Matrix α β K} {T' : Matrix β α K}
    (h : T' * T = 1) : (T' ⊗ₖ T') * (T ⊗ₖ T) = (1 : Matrix (β × β) (β × β) K) := by
  rw [← Matrix.mul_kronecker_mul, h, Matrix.one_kronecker_one]

omit [Fintype γ] in
/-- The tensor power of an invertible matrix `T` carries the operator of a braid word built on a
matrix `c` to the operator of the same word built on the matrix that `T ⊗ T` carries `c` to. -/
theorem tensorPow_mul_wordOp [DecidableEq α] [DecidableEq β] {T : Matrix α β K}
    {T' : Matrix β α K} (h1 : T' * T = 1) (h2 : T * T' = 1) {c : Matrix (β × β) (β × β) K}
    {c' : Matrix (α × α) (α × α) K} (h : (T ⊗ₖ T) * c = c' * (T ⊗ₖ T))
    (w : List (Fin (n - 1) × Bool)) :
    (tensorPow n T * wordOp c w : Matrix (Fin n → α) (Fin n → β) K) =
      wordOp c' w * tensorPow n T := by
  induction w with
  | nil =>
    change (tensorPow n T * (1 : Matrix (Fin n → β) (Fin n → β) K) :
      Matrix (Fin n → α) (Fin n → β) K) = (1 : Matrix (Fin n → α) (Fin n → α) K) * tensorPow n T
    rw [Matrix.mul_one, Matrix.one_mul]
  | cons l w ih =>
    have hl : (T ⊗ₖ T) * (if l.2 then c else c⁻¹) = (if l.2 then c' else c'⁻¹) * (T ⊗ₖ T) := by
      by_cases hb : l.2 = true
      · rw [if_pos hb, if_pos hb, h]
      · rw [if_neg hb, if_neg hb]
        exact mul_inv_eq_inv_mul_of_mul_eq_mul (kronecker_mul_kronecker_eq_one h1)
          (kronecker_mul_kronecker_eq_one h2) h
    change (tensorPow n T * (wordOp c w * siteOp l.1 (if l.2 then c else c⁻¹)) :
      Matrix (Fin n → α) (Fin n → β) K) =
      wordOp c' w * siteOp l.1 (if l.2 then c' else c'⁻¹) * tensorPow n T
    rw [← Matrix.mul_assoc, ih, Matrix.mul_assoc, tensorPow_mul_siteOp T hl, Matrix.mul_assoc]

omit [Fintype γ] in
/-- Two square matrices that are carried to each other by a matrix with a two-sided inverse
have the same trace. -/
theorem trace_eq_of_mul_eq_mul [DecidableEq α] [DecidableEq β] {P : Matrix α β K}
    {Q : Matrix β α K} (hQP : Q * P = 1) (hPQ : P * Q = 1) {A : Matrix β β K}
    {B : Matrix α α K} (h : P * A = B * P) : A.trace = B.trace := by
  calc A.trace = (Q * (P * A)).trace := by rw [← Matrix.mul_assoc, hQP, Matrix.one_mul]
    _ = (Q * (B * P)).trace := by rw [h]
    _ = ((B * P) * Q).trace := Matrix.trace_mul_comm _ _
    _ = B.trace := by rw [Matrix.mul_assoc, hPQ, Matrix.mul_one]

end TensorPower

section Isomorphism

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- An irreducible module given by matrices, with a singular vector of weight `wt`, is
isomorphic to the simple quotient of the Verma module of `wt`: there is a linear equivalence
from the space of vectors that carries the action of the matrices to the action of the quantum
group. -/
theorem exists_linearEquiv_simpleModule (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (wt : I → ℤ) [Nonempty ι]
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ fun _ => wt) :
    ∃ e : (ι → K) ≃ₗ[K] SimpleModule (s ^ C.index) (RootDatum.rootLattice C) (C.weight wt),
      ∀ (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)) (x : ι → K),
        e ((ρ u).mulVec x) = u • e x := by
  classical
  let _ : Module (Uq K (s ^ C.index) (RootDatum.rootLattice C)) (ι → K) :=
    Module.compHom (ι → K)
      (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →+* Matrix ι ι K)
  have hsmul : ∀ (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)) (x : ι → K),
      u • x = (ρ u).mulVec x := fun _ _ => rfl
  have : IsScalarTower K (Uq K (s ^ C.index) (RootDatum.rootLattice C)) (ι → K) :=
    ⟨fun c u x => by
      rw [hsmul, hsmul, map_smul]
      exact Matrix.smul_mulVec c (ρ u) x⟩
  obtain ⟨⟨z, hz0, -, hzwt, hzsing⟩, hirr⟩ := hρ.2 (Classical.arbitrary ι)
  have : IsSimpleModule (Uq K (s ^ C.index) (RootDatum.rootLattice C)) (ι → K) :=
    { toNontrivial := (Submodule.nontrivial_iff _).2 inferInstance
      eq_bot_or_eq_top := fun N => by
        by_cases hN : N = ⊥
        · exact Or.inl hN
        · right
          obtain ⟨y, hyN, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
          rw [eq_top_iff]
          intro t _
          obtain ⟨u, hu⟩ := hirr y hy0 (fun b hb => absurd rfl hb) t fun b hb => absurd rfl hb
          rw [← hu]
          exact N.smul_mem u hyN }
  have hv : IsHighestWeightVector (s ^ C.index) (RootDatum.rootLattice C) (ι → K) (C.weight wt)
      z := by
    refine ⟨hz0, fun μ => ?_, fun i => hzsing i⟩
    rw [hsmul, K_mulVec_of_mem_weightVectors (ρ := ρ) (μ := wt) hzwt μ, CartanDatum.weight_apply,
      Finsupp.sum_fintype _ _ fun i => zero_mul _]
  obtain ⟨e⟩ := nonempty_equiv_simpleModule
    (Uq.serreDatum_wt_ne_one (k := K) hq (LatticeDatum.separates_rootLattice C hC)) hv
  exact ⟨e.restrictScalars K, fun u x => e.map_smul u x⟩

/-- Two irreducible modules given by matrices, with singular vectors of the same weight, are
isomorphic: there are mutually inverse matrices that carry the matrices of the first module to
those of the second. -/
theorem exists_intertwiner_of_isHighestWeightSum (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (wt : I → ℤ) {ι' : Type*} [Fintype ι']
    [DecidableEq ι'] [Nonempty ι] [Nonempty ι']
    (ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι' ι' K)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ fun _ => wt)
    (hρ' : IsLinkValue.IsHighestWeightSum C s ρ' fun _ => wt) :
    ∃ (T : Matrix ι' ι K) (T' : Matrix ι ι' K), T' * T = 1 ∧ T * T' = 1 ∧
      ∀ u, T * ρ u = ρ' u * T := by
  obtain ⟨e, he⟩ := exists_linearEquiv_simpleModule C s ρ hC hq wt hρ
  obtain ⟨e', he'⟩ := exists_linearEquiv_simpleModule C s ρ' hC hq wt hρ'
  refine ⟨LinearMap.toMatrix' ((e.trans e'.symm : (ι → K) ≃ₗ[K] (ι' → K)) : (ι → K) →ₗ[K] _),
    LinearMap.toMatrix' ((e'.trans e.symm : (ι' → K) ≃ₗ[K] (ι → K)) : (ι' → K) →ₗ[K] _),
    ?_, ?_, fun u => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    refine LinearMap.ext fun x => ?_
    simp
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    refine LinearMap.ext fun x => ?_
    simp
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', LinearMap.comp_apply,
      LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.toLin'_apply]
    change e'.symm (e ((ρ u).mulVec x)) = (ρ' u).mulVec (e'.symm (e x))
    rw [he, ← e'.symm_apply_apply ((ρ' u).mulVec (e'.symm (e x))), he', e'.apply_symm_apply]

end Isomorphism

section Transport

variable {K : Type*} [Field K] {α β : Type*} [Fintype α] [Fintype β]

omit [Fintype α] in
/-- The Kronecker product of two matrices that need not be square acts on a product of two
vectors factor by factor. -/
theorem kronecker_mulVec_mul (S T : Matrix α β K) (x y : β → K) :
    (S ⊗ₖ T).mulVec (fun p : β × β => x p.1 * y p.2) =
      fun p : α × α => S.mulVec x p.1 * T.mulVec y p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- If `T` carries `A` to `A'` and `B` to `B'`, then `T ⊗ T` carries `A ⊗ B` to `A' ⊗ B'`. -/
theorem kronecker_mul_kronecker_of_mul_eq_mul {T : Matrix α β K} {A B : Matrix β β K}
    {A' B' : Matrix α α K} (hA : T * A = A' * T) (hB : T * B = B' * T) :
    (T ⊗ₖ T) * (A ⊗ₖ B) = (A' ⊗ₖ B') * (T ⊗ₖ T) := by
  rw [← Matrix.mul_kronecker_mul, hA, hB, Matrix.mul_kronecker_mul]

end Transport

section Braiding

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
variable {ι' : Type*} [Fintype ι'] [DecidableEq ι']
variable (ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι' ι' K)

variable {C s ρ ρ'} in
/-- An isomorphism of modules given by matrices carries the braiding of the first module to a
matrix with the two properties of the braiding of the second. -/
theorem _root_.QuantumGroup.IsBraiding.conj {T : Matrix ι' ι K} {T' : Matrix ι ι' K}
    (h1 : T' * T = 1) (h2 : T * T' = 1) (hT : ∀ u, T * ρ u = ρ' u * T)
    {c : Matrix (ι × ι) (ι × ι) K} (hc : IsBraiding C s ρ c) :
    IsBraiding C s ρ' ((T ⊗ₖ T) * c * (T' ⊗ₖ T')) := by
  have hT' : ∀ u, T' * ρ' u = ρ u * T' := fun u => by
    calc T' * ρ' u = T' * (ρ' u * T) * T' := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
      _ = ρ u * T' := by rw [← hT, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hone : T * (1 : Matrix ι ι K) = (1 : Matrix ι' ι' K) * T := by
    rw [Matrix.mul_one, Matrix.one_mul]
  have hone' : T' * (1 : Matrix ι' ι' K) = (1 : Matrix ι ι K) * T' := by
    rw [Matrix.mul_one, Matrix.one_mul]
  -- a matrix commuting with `X` is carried to a matrix commuting with the image of `X`
  have key : ∀ (X : Matrix (ι × ι) (ι × ι) K) (X' : Matrix (ι' × ι') (ι' × ι') K),
      (T ⊗ₖ T) * X = X' * (T ⊗ₖ T) → (T' ⊗ₖ T') * X' = X * (T' ⊗ₖ T') → c * X = X * c →
      (T ⊗ₖ T) * c * (T' ⊗ₖ T') * X' = X' * ((T ⊗ₖ T) * c * (T' ⊗ₖ T')) := by
    intro X X' hX hX' hcX
    calc (T ⊗ₖ T) * c * (T' ⊗ₖ T') * X' = (T ⊗ₖ T) * (c * X) * (T' ⊗ₖ T') := by
          rw [Matrix.mul_assoc ((T ⊗ₖ T) * c), hX']
          simp only [Matrix.mul_assoc]
      _ = X' * ((T ⊗ₖ T) * c * (T' ⊗ₖ T')) := by
          rw [hcX, ← Matrix.mul_assoc (T ⊗ₖ T), hX]
          simp only [Matrix.mul_assoc]
  refine ⟨fun i => key _ _ ?_ ?_ (hc.1 i), fun i => key _ _ ?_ ?_ (hc.2.1 i),
    fun γ => key _ _ ?_ ?_ (hc.2.2.1 γ), fun κ ν z y hz hy hy' => ?_⟩
  · rw [tensorE, tensorE, Matrix.mul_add, Matrix.add_mul,
      kronecker_mul_kronecker_of_mul_eq_mul (hT _) hone,
      kronecker_mul_kronecker_of_mul_eq_mul (hT _) (hT _)]
  · rw [tensorE, tensorE, Matrix.mul_add, Matrix.add_mul,
      kronecker_mul_kronecker_of_mul_eq_mul (hT' _) hone',
      kronecker_mul_kronecker_of_mul_eq_mul (hT' _) (hT' _)]
  · rw [tensorF, tensorF, Matrix.mul_add, Matrix.add_mul,
      kronecker_mul_kronecker_of_mul_eq_mul (hT _) (hT _),
      kronecker_mul_kronecker_of_mul_eq_mul hone (hT _)]
  · rw [tensorF, tensorF, Matrix.mul_add, Matrix.add_mul,
      kronecker_mul_kronecker_of_mul_eq_mul (hT' _) (hT' _),
      kronecker_mul_kronecker_of_mul_eq_mul hone' (hT' _)]
  · rw [tensorK, tensorK, kronecker_mul_kronecker_of_mul_eq_mul (hT _) (hT _)]
  · rw [tensorK, tensorK, kronecker_mul_kronecker_of_mul_eq_mul (hT' _) (hT' _)]
  · have hwt : ∀ (μ : I → ℤ) (x : ι' → K), IsWeightVector C s ρ' μ x →
        IsWeightVector C s ρ μ (T'.mulVec x) := by
      intro μ x hx i
      rw [Matrix.mulVec_mulVec, ← hT', ← Matrix.mulVec_mulVec, hx i, Matrix.mulVec_smul]
    have hsing : IsSingular C s ρ (T'.mulVec y) := by
      intro i
      rw [Matrix.mulVec_mulVec, ← hT', ← Matrix.mulVec_mulVec, hy' i, Matrix.mulVec_zero]
    have hTT' : ∀ x : ι' → K, T.mulVec (T'.mulVec x) = x := fun x => by
      rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kronecker_mulVec_mul,
      hc.2.2.2 κ ν _ _ (hwt κ z hz) (hwt ν y hy) hsing, Matrix.mulVec_smul, kronecker_mulVec_mul]
    simp only [hTT']

end Braiding

section StateSum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- **Independence of the module and of the longest word.** Two irreducible modules of the
same highest weight have the same framed state sums. -/
theorem wordTrace_eq_of_isHighestWeightSum (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (wt : I → ℤ) {ι' : Type*} [Fintype ι'] [DecidableEq ι'] [Nonempty ι] [Nonempty ι']
    (ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι' ι' K)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ fun _ => wt)
    (hρ' : IsLinkValue.IsHighestWeightSum C s ρ' fun _ => wt) (w₀ w₀' : List I)
    (hw₀ : C.IsLongestWord w₀) (hw₀' : C.IsLongestWord w₀') {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    wordTrace C s ρ w₀ w = wordTrace C s ρ' w₀' w := by
  have hC : C.IsFiniteType := CartanDatum.IsLongestWord.isFiniteType C hw₀
  obtain ⟨T, T', h1, h2, hT⟩ :=
    exists_intertwiner_of_isHighestWeightSum C s ρ hC hq wt ρ' hρ hρ'
  have heq : (T ⊗ₖ T) * braiding C s ρ ρ w₀ * (T' ⊗ₖ T') = braiding C s ρ' ρ' w₀' :=
    IsBraiding.unique C s ρ' hq (fun _ => wt) hρ'
      ((isBraiding_braiding C s hq ρ (fun _ => wt) hρ w₀ hw₀).conj h1 h2 hT)
      (isBraiding_braiding C s hq ρ' (fun _ => wt) hρ' w₀' hw₀')
  have hint : (T ⊗ₖ T) * braiding C s ρ ρ w₀ = braiding C s ρ' ρ' w₀' * (T ⊗ₖ T) := by
    rw [← heq, Matrix.mul_assoc, kronecker_mul_kronecker_eq_one h1, Matrix.mul_one]
  have hP : (tensorPow n T' * tensorPow n T : Matrix (Fin n → ι) (Fin n → ι) K) = 1 := by
    rw [tensorPow_mul, h1, tensorPow_one]
  have hP' : (tensorPow n T * tensorPow n T' : Matrix (Fin n → ι') (Fin n → ι') K) = 1 := by
    rw [tensorPow_mul, h2, tensorPow_one]
  have hG : (tensorPow n T *
      powOp (n := n) (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) :
      Matrix (Fin n → ι') (Fin n → ι) K) =
      powOp (n := n) (ρ' (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) *
        tensorPow n T := by
    change (tensorPow n T *
      tensorPow n (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) :
      Matrix (Fin n → ι') (Fin n → ι) K) =
      tensorPow n (ρ' (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) *
        tensorPow n T
    rw [tensorPow_mul, tensorPow_mul, hT]
  refine trace_eq_of_mul_eq_mul hP hP' ?_
  rw [← Matrix.mul_assoc, hG, Matrix.mul_assoc, tensorPow_mul_wordOp h1 h2 hint,
    Matrix.mul_assoc]

end StateSum

end QuantumInvariant
