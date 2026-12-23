import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Open conditions on a pair of check matrices

For check matrices `H` and `G` we consider two conditions: that given columns are independent, and
that the pair is rigid relative to two sets of lines and a set of cells `S`, that is, a matrix `c`
with `H c Gᵀ = 0` supported on these lines and on `S` vanishes off the lines. Both are open in the
entries: if they hold at one point of a parameter space, they hold off the zero set of a nonzero
polynomial.

## Main results

* `Quantum.NLTS.exists_eval_forall_ne_zero`: finitely many nonzero polynomials over an infinite
  field have a common point at which none vanishes.
* `Quantum.NLTS.exists_polynomial_linesRigid`: rigidity is an open condition.
-/

open Finset Matrix MvPolynomial

namespace Quantum.NLTS

variable {K : Type*} [Field K] {σ : Type*}

/-- The columns of `H` indexed by the set `X` are linearly independent. -/
def ColsIndep {ρ ι : Type*} [Fintype ι] (H : Matrix ρ ι K) (X : Finset ι) : Prop :=
  ∀ c : ι → K, (∀ i, i ∉ X → c i = 0) → H *ᵥ c = 0 → c = 0

/-- A matrix `c` with `H c Gᵀ = 0` that is supported on the cells `S`, on the rows in `A` and on
the columns in `B` vanishes off these rows and columns. -/
def LinesRigid {ρ₁ ρ₂ ι : Type*} [Fintype ι] (H : Matrix ρ₁ ι K) (G : Matrix ρ₂ ι K)
    (A B : Finset ι) (S : Finset (ι × ι)) : Prop :=
  ∀ c : Matrix ι ι K, (∀ i j, c i j ≠ 0 → (i, j) ∈ S ∨ i ∈ A ∨ j ∈ B) →
    H * c * Gᵀ = 0 → ∀ i, i ∉ A → ∀ j, j ∉ B → c i j = 0

/-- Column independence passes to subsets. -/
theorem ColsIndep.mono {ρ ι : Type*} [Fintype ι] {H : Matrix ρ ι K} {X Y : Finset ι}
    (h : ColsIndep H Y) (hXY : X ⊆ Y) : ColsIndep H X :=
  fun c hc => h c fun i hi => hc i fun hiX => hi (hXY hiX)

/-- Finitely many nonzero polynomials over an infinite field have a common point at which none of
them vanishes. -/
theorem exists_eval_forall_ne_zero [Infinite K] {κ : Type*} [Fintype κ]
    (p : κ → MvPolynomial σ K) (hp : ∀ k, p k ≠ 0) : ∃ x : σ → K, ∀ k, eval x (p k) ≠ 0 := by
  have h : ∏ k, p k ≠ 0 := prod_ne_zero_iff.2 fun k _ => hp k
  by_contra hx
  push Not at hx
  refine h (MvPolynomial.funext fun x => ?_)
  obtain ⟨k, hk⟩ := hx x
  rw [map_zero, map_prod]
  exact prod_eq_zero (mem_univ k) hk

/-- Injectivity of a matrix with polynomial entries is an open condition. -/
theorem exists_polynomial_mulVec_injective {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial σ K)) (x₀ : σ → K)
    (h : ∀ c : J → K, M.map (eval x₀) *ᵥ c = 0 → c = 0) :
    ∃ p : MvPolynomial σ K, p ≠ 0 ∧
      ∀ x, eval x p ≠ 0 → ∀ c : J → K, M.map (eval x) *ᵥ c = 0 → c = 0 := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (M.map (eval x₀)).mulVecLin
    (LinearMap.ker_eq_bot'.2 fun c hc => h c hc)
  set L : Matrix J I K := LinearMap.toMatrix' g with hL
  have hLM : L * M.map (eval x₀) = 1 := by
    rw [← LinearMap.toMatrix'_toLin' (M.map (eval x₀)), Matrix.toLin'_apply', hL,
      ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  have hev : ∀ x : σ → K,
      eval x (L.map MvPolynomial.C * M).det = (L * M.map (eval x)).det := fun x => by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_map]
    congr 2
    ext i j
    simp
  refine ⟨(L.map MvPolynomial.C * M).det, fun h0 => ?_, fun x hx c hc => ?_⟩
  · have := hev x₀
    rw [h0, map_zero, hLM, det_one] at this
    exact zero_ne_one this
  · refine eq_zero_of_mulVec_eq_zero (hev x ▸ hx) ?_
    rw [← mulVec_mulVec, hc, mulVec_zero]

variable {ρ ρ₁ ρ₂ ι : Type*} [Fintype ι]

/-- Independence of given columns is an open condition. -/
theorem exists_polynomial_colsIndep [Fintype ρ] (H : Matrix ρ ι (MvPolynomial σ K)) (x₀ : σ → K)
    (X : Finset ι) (h : ColsIndep (H.map (eval x₀)) X) :
    ∃ p : MvPolynomial σ K, p ≠ 0 ∧
      ∀ x, eval x p ≠ 0 → ColsIndep (H.map (eval x)) X := by
  classical
  let M : Matrix ρ X (MvPolynomial σ K) := H.submatrix id fun i => (i : ι)
  have hsum : ∀ (x : σ → K) (c : ι → K), (∀ i, i ∉ X → c i = 0) →
      M.map (eval x) *ᵥ (fun i : X => c i) = H.map (eval x) *ᵥ c := by
    intro x c hc
    ext q
    simp only [mulVec, dotProduct, M, map_apply, submatrix_apply, id]
    rw [univ_eq_attach, sum_attach X fun i => eval x (H q i) * c i]
    exact sum_subset (subset_univ X) fun i _ hi => by rw [hc i hi, mul_zero]
  obtain ⟨p, hp, hp'⟩ := exists_polynomial_mulVec_injective M x₀ fun c hc => by
    let c' : ι → K := fun i => if hi : i ∈ X then c ⟨i, hi⟩ else 0
    have hc' : ∀ i, i ∉ X → c' i = 0 := fun i hi => dif_neg hi
    have hrestr : (fun i : X => c' i) = c := funext fun i => dif_pos i.2
    have := h c' hc' (by rw [← hsum x₀ c' hc', hrestr, hc])
    rw [← hrestr, this]
    rfl
  refine ⟨p, hp, fun x hx c hc hHc => funext fun i => ?_⟩
  by_cases hi : i ∈ X
  · exact congrFun (hp' x hx (fun i : X => c i) (by rw [hsum x c hc, hHc])) ⟨i, hi⟩
  · exact hc i hi

/-- As many independent columns as there are rows span all columns. -/
theorem ColsIndep.exists_supported_eq [Fintype ρ] {H : Matrix ρ ι K} {X : Finset ι}
    (h : ColsIndep H X) (hX : X.card = Fintype.card ρ) (v : ρ → K) :
    ∃ w : ι → K, (∀ i, i ∉ X → w i = 0) ∧ H *ᵥ w = v := by
  classical
  let ext : (X → K) →ₗ[K] (ι → K) :=
    { toFun := fun c i => if hi : i ∈ X then c ⟨i, hi⟩ else 0
      map_add' := fun c d => by ext i; by_cases hi : i ∈ X <;> simp [hi]
      map_smul' := fun a c => by ext i; by_cases hi : i ∈ X <;> simp [hi] }
  have hext : ∀ c i, i ∉ X → ext c i = 0 := fun c i hi => dif_neg hi
  have hinj : Function.Injective (H.mulVecLin ∘ₗ ext) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    ext i
    simpa [ext, i.2] using congrFun (h _ (hext c) hc) i
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hX])).1
    hinj v
  exact ⟨ext c, hext c, hc⟩

/-- Rigidity is an open condition: it holds off the zero set of a nonzero polynomial as soon as it
holds at one point, at which some square sets of columns containing the lines are independent. -/
theorem exists_polynomial_linesRigid [Fintype ρ₁] [Fintype ρ₂]
    (H : Matrix ρ₁ ι (MvPolynomial σ K)) (G : Matrix ρ₂ ι (MvPolynomial σ K))
    (x₀ : σ → K) {A B I J : Finset ι} (hAI : A ⊆ I) (hBJ : B ⊆ J)
    (hI : I.card = Fintype.card ρ₁) (hJ : J.card = Fintype.card ρ₂) (S : Finset (ι × ι))
    (hH : ColsIndep (H.map (eval x₀)) I) (hG : ColsIndep (G.map (eval x₀)) J)
    (hS : LinesRigid (H.map (eval x₀)) (G.map (eval x₀)) A B S) :
    ∃ p : MvPolynomial σ K, p ≠ 0 ∧ ∀ x, eval x p ≠ 0 →
      ColsIndep (H.map (eval x)) A ∧ ColsIndep (G.map (eval x)) B ∧
        LinesRigid (H.map (eval x)) (G.map (eval x)) A B S := by
  classical
  let T : Finset (ι × ι) :=
    {s ∈ S | s.1 ∉ A ∧ s.2 ∉ B} ∪ A ×ˢ J ∪ I ×ˢ B
  have hT : ∀ {i j}, (i, j) ∈ T → ((i, j) ∈ S ∧ i ∉ A ∧ j ∉ B) ∨ (i ∈ I ∧ j ∈ J) := by
    intro i j hij
    simp only [T, mem_union, mem_filter, mem_product] at hij
    rcases hij with ((h | h) | h)
    · exact .inl h
    · exact .inr ⟨hAI h.1, h.2⟩
    · exact .inr ⟨h.1, hBJ h.2⟩
  let M : Matrix (ρ₁ × ρ₂) T (MvPolynomial σ K) :=
    Matrix.of fun pq s => H pq.1 s.1.1 * G pq.2 s.1.2
  have hM : ∀ (x : σ → K) (c : Matrix ι ι K), (∀ i j, (i, j) ∉ T → c i j = 0) → ∀ p q,
      (M.map (eval x) *ᵥ fun s : T => c s.1.1 s.1.2) (p, q) =
        (H.map (eval x) * c * (G.map (eval x))ᵀ) p q := by
    intro x c hc p q
    simp only [mulVec, dotProduct, M, map_apply, of_apply, map_mul, Matrix.mul_apply,
      transpose_apply, sum_mul]
    rw [univ_eq_attach, sum_attach T fun s => eval x (H p s.1) * eval x (G q s.2) * c s.1 s.2,
      sum_comm, ← Fintype.sum_prod_type']
    rw [sum_subset (subset_univ T) fun s _ hs => by rw [hc s.1 s.2 hs, mul_zero]]
    exact Fintype.sum_equiv (Equiv.refl _) _ _ fun s => by simp only [Equiv.refl_apply]; ring
  obtain ⟨pI, hpI, hpI'⟩ := exists_polynomial_colsIndep H x₀ I hH
  obtain ⟨pJ, hpJ, hpJ'⟩ := exists_polynomial_colsIndep G x₀ J hG
  obtain ⟨pT, hpT, hpT'⟩ := exists_polynomial_mulVec_injective M x₀ fun c hc => by
    let c' : Matrix ι ι K := Matrix.of fun i j => if h : (i, j) ∈ T then c ⟨_, h⟩ else 0
    have hc' : ∀ i j, (i, j) ∉ T → c' i j = 0 := fun i j h => dif_neg h
    have hrestr : (fun s : T => c' s.1.1 s.1.2) = c := funext fun s => dif_pos s.2
    have hzero : H.map (eval x₀) * c' * (G.map (eval x₀))ᵀ = 0 := by
      ext p q
      rw [← hM x₀ c' hc', hrestr, hc]
      rfl
    have hoff := hS c' (fun i j hij => by
      by_contra hn
      push Not at hn
      refine hij (hc' i j fun hTij => ?_)
      simp only [T, mem_union, mem_filter, mem_product] at hTij
      tauto) hzero
    have hbox : ∀ i j, c' i j ≠ 0 → i ∈ I ∧ j ∈ J := fun i j hij =>
      (hT (by by_contra h; exact hij (hc' i j h))).resolve_left fun h =>
        hij (hoff i h.2.1 j h.2.2)
    have hz : c' * (G.map (eval x₀))ᵀ = 0 := by
      ext i q
      refine congrFun (hH (fun i => (c' * (G.map (eval x₀))ᵀ) i q) (fun i hi => ?_) ?_) i
      · simp only [Matrix.mul_apply]
        exact sum_eq_zero fun j _ => by
          rw [show c' i j = 0 from by_contra fun h => hi (hbox i j h).1, zero_mul]
      · ext p
        have := congrFun (congrFun hzero p) q
        rw [Matrix.mul_assoc, Matrix.mul_apply] at this
        exact this
    rw [← hrestr]
    funext s
    refine congrFun (hG (c' s.1.1) (fun j hj => by_contra fun h => hj (hbox _ j h).2) ?_) s.1.2
    ext q
    simpa [Matrix.mul_apply, mulVec, dotProduct, mul_comm] using congrFun (congrFun hz s.1.1) q
  refine ⟨pI * pJ * pT, mul_ne_zero (mul_ne_zero hpI hpJ) hpT, fun x hx => ?_⟩
  simp only [map_mul, mul_ne_zero_iff] at hx
  have hHx := hpI' x hx.1.1
  have hGx := hpJ' x hx.1.2
  refine ⟨hHx.mono hAI, hGx.mono hBJ, fun c hc hzero => ?_⟩
  choose wJ hwJ0 hwJ using fun i : ι =>
    hGx.exists_supported_eq hJ (G.map (eval x) *ᵥ fun j => if i ∈ A then c i j else 0)
  choose wI hwI0 hwI using fun j : ι =>
    hHx.exists_supported_eq hI (H.map (eval x) *ᵥ fun i => if i ∉ A ∧ j ∈ B then c i j else 0)
  let c₀ : Matrix ι ι K := Matrix.of fun i j => if i ∉ A ∧ j ∉ B then c i j else 0
  let R : Matrix ι ι K := Matrix.of fun i j => if i ∈ A then wJ i j else 0
  let C' : Matrix ι ι K := Matrix.of fun i j => if j ∈ B then wI j i else 0
  let Ra : Matrix ι ι K := Matrix.of fun i j => if i ∈ A then c i j else 0
  let Cb : Matrix ι ι K := Matrix.of fun i j => if i ∉ A ∧ j ∈ B then c i j else 0
  have hsplit : c = c₀ + Ra + Cb := by
    ext i j
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ B <;> simp [c₀, Ra, Cb, hi, hj]
  have hR : R * (G.map (eval x))ᵀ = Ra * (G.map (eval x))ᵀ := by
    ext i q
    by_cases hi : i ∈ A
    · simpa [R, Ra, hi, Matrix.mul_apply, mulVec, dotProduct, mul_comm] using congrFun (hwJ i) q
    · simp [R, Ra, hi, Matrix.mul_apply]
  have hC : H.map (eval x) * C' = H.map (eval x) * Cb := by
    ext p j
    by_cases hj : j ∈ B
    · simpa [C', Cb, hj, Matrix.mul_apply, mulVec, dotProduct] using congrFun (hwI j) p
    · simp [C', Cb, hj, Matrix.mul_apply]
  have hsupp : ∀ i j, (i, j) ∉ T → (c₀ + R + C') i j = 0 := by
    intro i j hij
    simp only [T, mem_union, mem_filter, mem_product, not_or, not_and] at hij
    obtain ⟨⟨h1, h2⟩, h3⟩ := hij
    have e1 : c₀ i j = 0 := by
      by_contra h
      simp only [c₀, of_apply, ite_eq_right_iff, Classical.not_imp] at h
      rcases hc i j h.2 with hS' | hA' | hB'
      · exact h1 hS' h.1.1 h.1.2
      · exact h.1.1 hA'
      · exact h.1.2 hB'
    have e2 : R i j = 0 := by
      by_cases hi : i ∈ A
      · simp [R, hi, hwJ0 i j (h2 hi)]
      · simp [R, hi]
    have e3 : C' i j = 0 := by
      by_cases hj : j ∈ B
      · simp [C', hj, hwI0 j i fun hi => h3 hi hj]
      · simp [C', hj]
    simp [Matrix.add_apply, e1, e2, e3]
  have hzero' : H.map (eval x) * (c₀ + R + C') * (G.map (eval x))ᵀ = 0 := by
    rw [← hzero, hsplit, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hC,
      Matrix.mul_assoc _ R, hR, ← Matrix.mul_assoc]
  have hall := hpT' x hx.2 (fun s : T => (c₀ + R + C') s.1.1 s.1.2) (funext fun pq => by
    rw [hM x _ hsupp pq.1 pq.2, hzero']
    rfl)
  intro i hi j hj
  by_cases hij : (i, j) ∈ T
  · simpa [c₀, R, C', hi, hj] using congrFun hall ⟨_, hij⟩
  · simpa [c₀, R, C', hi, hj] using hsupp i j hij

end Quantum.NLTS
