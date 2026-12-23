/-
Linear maps on the entries of the matrix of a handle.
-/
import Canon.Lemmas.FurtherTheory.CharacterVariety.LoopSubalgebra

/-!
# Linear maps on the entries of a handle

The entries of the matrix of a handle are products of entries of its loops `b` and `a`.  As the
moduli algebra is the ordered product of the algebras of its loops, linear maps on the entries of
the two loops give one on these products, and a linear map that is multiplicative on the ordered
products of the handles takes the boundary matrix to the product of the values of its handles.

* `StatementNotions.SmallHopf.entriesOf_handleMatrix_mem`: the entries of a handle.
* `StatementNotions.SmallHopf.exists_linearMap_handle`: the linear map of a handle.
* `StatementNotions.SmallHopf.lTensor_momentMatrix`: the values of the boundary matrix.
-/

open TensorProduct QuantumGroup ChainFactorization FurtherTheory.CharacterVariety
open ShortProofs.CharacterVariety.Model
open ShortProofs.CharacterVariety.Vacuum

noncomputable section

namespace StatementNotions.SmallHopf

section General

/-- An ordered product with two factors that are not `1`. -/
theorem prod_ofFn_mulSingle_mul_mulSingle {M : Type*} [Monoid M] {n : ℕ} {i j : Fin n} (h : i < j)
    (x y : M) : (List.ofFn (Pi.mulSingle i x * Pi.mulSingle j y : Fin n → M)).prod = x * y := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt h)
    rw [List.ofFn_succ, List.prod_cons]
    induction i using Fin.cases with
    | zero =>
      refine congrArg₂ (· * ·) (by simp [(Fin.succ_ne_zero j).symm]) ?_
      refine Eq.trans ?_ (prod_ofFn_mulSingle j y)
      congr 2
      funext k
      simp [Pi.mulSingle_apply]
    | succ i =>
      refine Eq.trans ?_ (ih (Fin.succ_lt_succ_iff.1 h))
      rw [show (Pi.mulSingle i.succ x * Pi.mulSingle j.succ y : Fin (n + 1) → M) 0 = 1 by
        simp [(Fin.succ_ne_zero _).symm], one_mul]
      congr 2
      funext k
      simp [Pi.mulSingle_apply]

variable {k E A B : Type*} [Field k] [Ring E] [Algebra k E] [Ring A] [Algebra k A]

theorem prod_ofFn_tmul {n : ℕ} (e : Fin n → E) (u : Fin n → A) :
    (List.ofFn fun i => e i ⊗ₜ[k] u i).prod = (List.ofFn e).prod ⊗ₜ (List.ofFn u).prod := by
  induction n with
  | zero => simp [Algebra.TensorProduct.one_def]
  | succ n ih => simp [List.ofFn_succ, ih, Algebra.TensorProduct.tmul_mul_tmul]

/-- A matrix is the sum of its entries in a basis. -/
theorem sum_tmul_entriesOf {ι : Type*} [Fintype ι] (b : Module.Basis ι k E) (X : E ⊗[k] A) :
    ∑ i, b i ⊗ₜ[k] entriesOf X (b.coord i) = X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul e a =>
    simp only [entriesOf_tmul, Module.Basis.coord_apply, ← TensorProduct.smul_tmul,
      ← TensorProduct.sum_tmul, b.sum_repr]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]

/-- A linear map that is multiplicative on the ordered products of elements of subspaces is so on
the ordered products of matrices with entries in them. -/
theorem lTensor_prod_ofFn [FiniteDimensional k E] [CommRing B] [Algebra k B] {n : ℕ}
    {S : Fin n → Submodule k A} {T : A →ₗ[k] B} {τ : Fin n → A →ₗ[k] B}
    (h : ∀ u : Fin n → A, (∀ i, u i ∈ S i) → T (List.ofFn u).prod = ∏ i, τ i (u i))
    {X : Fin n → E ⊗[k] A} (hX : ∀ i ξ, entriesOf (X i) ξ ∈ S i) :
    T.lTensor E (List.ofFn X).prod = (List.ofFn fun i => (τ i).lTensor E (X i)).prod := by
  classical
  let b := Module.finBasis k E
  have h1 := (MultilinearMap.mkPiAlgebraFin k n (E ⊗[k] A)).map_sum
    fun i j => b j ⊗ₜ[k] entriesOf (X i) (b.coord j)
  have h2 := (MultilinearMap.mkPiAlgebraFin k n (E ⊗[k] B)).map_sum
    fun i j => (τ i).lTensor E (b j ⊗ₜ[k] entriesOf (X i) (b.coord j))
  simp only [MultilinearMap.mkPiAlgebraFin_apply, ← map_sum, sum_tmul_entriesOf] at h1 h2
  rw [h1, h2, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [prod_ofFn_tmul, LinearMap.lTensor_tmul]
  rw [h _ fun i => hX i _, List.prod_ofFn]

/-- Multilinear maps that agree on elements of some sets agree on their spans. -/
theorem multilinearMap_eq_of_mem_span {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] {F F' : MultilinearMap k (fun _ : ι => M) N} {s : ι → Set M}
    (h : ∀ x, (∀ i, x i ∈ s i) → F x = F' x) {u : ι → M}
    (hu : ∀ i, u i ∈ Submodule.span k (s i)) : F u = F' u := by
  classical
  suffices H : ∀ (t : Finset ι) (v : ι → M), (∀ i, v i ∈ Submodule.span k (s i)) →
      (∀ i ∉ t, v i ∈ s i) → F v = F' v from H Finset.univ u hu (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun v _ hv => h v fun i => hv i (by simp)
  | insert i t _ ih =>
    intro v hv hv'
    suffices H : ∀ c ∈ Submodule.span k (s i),
        F (Function.update v i c) = F' (Function.update v i c) by simpa using H _ (hv i)
    intro c hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      refine ih _ (fun j => ?_) fun j hj => ?_ <;> obtain rfl | hji := eq_or_ne j i
      · simpa using Submodule.subset_span hc
      · simpa [hji] using hv j
      · simpa using hc
      · simpa [hji] using hv' j (by simp [hji, hj])
    | zero => simp
    | add x y _ _ hx hy => rw [F.map_update_add, F'.map_update_add, hx, hy]
    | smul r x _ hx => rw [F.map_update_smul, F'.map_update_smul, hx]

end General

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

/-- The entries of a handle are products of entries of its two loops. -/
theorem entriesOf_handleMatrix_mem (i : Fin g) (V : FreeLusztigRep G ℂ q)
    (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)) :
    entriesOf (handleMatrix D g i V) ξ ∈ loopEntries D g (.b i) * loopEntries D g (.a i) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  set P := loopEntries D g (.b i)
  set Q := loopEntries D g (.a i)
  have hP : P * P ≤ P := loopEntries_mul_self_le ⟨i, .inr rfl⟩
  have hQ : Q * Q ≤ Q := loopEntries_mul_self_le ⟨i, .inl rfl⟩
  have hQP : Q * P ≤ P * Q := by
    simp only [P, Q, loopEntries, Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
    exact fun V W => (entrySpan_handle_le i _ _).trans (le_iSup₂_of_le W V le_rfl)
  have hA : entrySpan (loopMatrix D g (.aInv i) V) ≤ Q :=
    (entrySpan_loopMatrix_inv_le (l := .a i) ⟨i, .inl rfl⟩ V).trans (entrySpan_le_loopEntries _ _)
  have hB : entrySpan (loopMatrix D g (.bInv i) V) ≤ P :=
    (entrySpan_loopMatrix_inv_le (l := .b i) ⟨i, .inr rfl⟩ V).trans (entrySpan_le_loopEntries _ _)
  have h : entrySpan (handleMatrix D g i V) ≤ P * Q * P * Q := by
    refine (entrySpan_mul_le _ _).trans (mul_le_mul' ?_ (entrySpan_le_loopEntries _ _))
    refine (entrySpan_mul_le _ _).trans (mul_le_mul' ?_ hB)
    refine (entrySpan_mul_le _ _).trans (mul_le_mul' ?_ hA)
    exact (entrySpan_const_mul_le _ _).trans (entrySpan_le_loopEntries _ _)
  refine (h.trans ?_) ⟨ξ, rfl⟩
  calc P * Q * P * Q = P * (Q * P) * Q := by rw [mul_assoc P]
    _ ≤ P * (P * Q) * Q := by gcongr
    _ = P * P * (Q * Q) := by simp only [mul_assoc]
    _ ≤ P * Q := mul_le_mul' hP hQ

/-- **Linear maps on the entries of the two loops of a handle** give one on their products. -/
theorem exists_linearMap_handle (i : Fin g) {B : Type*} [Ring B] [Algebra ℂ B]
    (β α : moduliAlgebra D g →ₗ[ℂ] B) :
    ∃ τ : moduliAlgebra D g →ₗ[ℂ] B, ∀ x ∈ loopEntries D g (.b i),
      ∀ y ∈ loopEntries D g (.a i), τ (x * y) = β x * α y := by
  classical
  let p := loopPosition (.b i)
  let r := loopPosition (.a i)
  have hpr : p < r := Nat.lt_succ_self (2 * i.val)
  have hp : orderedLoop p = .b i := orderedLoop_loopPosition ⟨i, .inr rfl⟩
  have hr : orderedLoop r = .a i := orderedLoop_loopPosition ⟨i, .inl rfl⟩
  obtain ⟨χ, hχ⟩ := exists_functional_loopMatrix (D := D) (l := .b i) ⟨i, .inr rfl⟩ (fun _ => 1)
    fun _ _ _ => rfl
  have hχ1 : χ 1 = 1 := by
    have h := hχ (trivialFree G q) (unitFunctional G q)
    rwa [entriesOf_unitFunctional (loopMatrix_trivialFree _)] at h
  let ψ : Fin (2 * g) → moduliAlgebra D g →ₗ[ℂ] B :=
    Function.update (Function.update (fun _ => Algebra.linearMap ℂ B ∘ₗ χ) r α) p β
  let e := LinearEquiv.ofBijective (orderedProduct D g) bijective_orderedProduct
  let T : (⨂[ℂ] p : Fin (2 * g), loopEntries D g (orderedLoop p)) →ₗ[ℂ] B :=
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebraFin ℂ (2 * g) B).compLinearMap
      fun p => ψ p ∘ₗ (loopEntries D g (orderedLoop p)).subtype)
  refine ⟨T ∘ₗ e.symm.toLinearMap, fun x hx y hy => ?_⟩
  let z : Fin (2 * g) → moduliAlgebra D g := Pi.mulSingle p x * Pi.mulSingle r y
  have hz (s) : z s ∈ loopEntries D g (orderedLoop s) := by
    obtain rfl | hsp := eq_or_ne s p
    · simpa [z, hpr.ne, hp] using hx
    obtain rfl | hsr := eq_or_ne s r
    · simpa [z, hpr.ne', hr] using hy
    · simpa [z, hsp, hsr] using Submodule.one_le.1 (one_le_loopEntries _)
  have h1 : e (⨂ₜ[ℂ] s, ⟨z s, hz s⟩) = x * y :=
    (orderedProduct_tprod _).trans (prod_ofFn_mulSingle_mul_mulSingle hpr x y)
  have h2 : (fun s => ψ s (z s)) = Pi.mulSingle p (β x) * Pi.mulSingle r (α y) := by
    funext s
    obtain rfl | hsp := eq_or_ne s p
    · simp [ψ, z, hpr.ne]
    obtain rfl | hsr := eq_or_ne s r
    · simp [ψ, z, hpr.ne']
    · simp [ψ, z, hsp, hsr, hχ1]
  rw [← h1, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
  refine Eq.trans ?_ (prod_ofFn_mulSingle_mul_mulSingle hpr _ _)
  rw [← h2]
  simp [T]

/-- **The values of the boundary matrix** under a linear map that is multiplicative on the ordered
products of the handles. -/
theorem lTensor_momentMatrix {B : Type*} [CommRing B] [Algebra ℂ B]
    {T : moduliAlgebra D g →ₗ[ℂ] B} {τ : Fin g → moduliAlgebra D g →ₗ[ℂ] B}
    (h : ∀ x y : Fin g → moduliAlgebra D g, (∀ i, x i ∈ loopEntries D g (.b i)) →
      (∀ i, y i ∈ loopEntries D g (.a i)) →
        T (List.ofFn fun i => x i * y i).prod = ∏ i, τ i (x i * y i))
    (V : FreeLusztigRep G ℂ q) :
    T.lTensor _ (momentMatrix D g V) =
      (List.ofFn fun i => (τ i).lTensor _ (handleMatrix D g i V)).prod := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  refine lTensor_prod_ofFn (S := fun i => loopEntries D g (.b i) * loopEntries D g (.a i))
    (fun u hu => ?_) fun i ξ => entriesOf_handleMatrix_mem i V ξ
  refine multilinearMap_eq_of_mem_span (F := T.compMultilinearMap (.mkPiAlgebraFin ℂ g _))
    (F' := (MultilinearMap.mkPiAlgebra ℂ (Fin g) B).compLinearMap τ) (fun x hx => ?_) fun i =>
      (Submodule.mul_eq_span_mul_set _ _).le (hu i)
  choose y hy z hz hyz using hx
  obtain rfl : (fun i => y i * z i) = x := funext hyz
  simpa using h y z hy hz

end StatementNotions.SmallHopf

end
