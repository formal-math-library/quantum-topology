/-
Degrees in weighted grid complexes over a polynomial ring with any coefficients.
-/
import Canon.Lemmas.Dowlin.BlockDegree

/-!
# Degrees over any coefficient ring

`Grid.stateProj` and the shifts of degree of weighted grid complexes are formulated over rational
polynomials.  Here the same is stated over polynomials with coefficients in any commutative ring,
in particular the field of two elements, the variables again of degree `-2`: the part of degree
`a` of a polynomial is its homogeneous component of half that degree.

## Main declarations

* `FarTopology.KH.polyPart`, `FarTopology.KH.polyPart_mul`.
* `FarTopology.KH.stateDegreeProj`, `FarTopology.KH.IsDegreeShift`.
* `FarTopology.KH.isDegreeShift_blockOp`, `FarTopology.KH.pentMap_stateDegreeProj`.
-/

open Finset MvPolynomial Dowlin

namespace FarTopology.KH

open Grid

variable {n : ℕ} {σ : Type} [Fintype σ] {ι κ : Type*} {K : Type*} [CommRing K]

/-- The monomials of a polynomial whose exponents sum to half of `a`. -/
noncomputable def polyPart (a : ℤ) : MvPolynomial σ K →ₗ[K] MvPolynomial σ K :=
  if 0 ≤ a ∧ a % 2 = 0 then homogeneousComponent (a.toNat / 2) else 0

/-- The coefficients of `polyPart`. -/
theorem coeff_polyPart (a : ℤ) (e : σ →₀ ℕ) (P : MvPolynomial σ K) :
    coeff e (polyPart a P) = if 2 * ∑ i, (e i : ℤ) = a then coeff e P else 0 := by
  classical
  have hd : (∑ i, (e i : ℤ)) = (e.degree : ℤ) := by rw [Finsupp.degree_eq_sum, Nat.cast_sum]
  unfold polyPart
  rw [hd]
  by_cases ha : 0 ≤ a ∧ a % 2 = 0
  · rw [if_pos ha, coeff_homogeneousComponent]
    exact if_congr (by omega) rfl rfl
  · rw [if_neg ha, LinearMap.zero_apply, coeff_zero, if_neg (by omega)]

/-- The degree parts of a product with a homogeneous polynomial. -/
theorem polyPart_mul {r : MvPolynomial σ K} {k : ℕ} (hr : r.IsHomogeneous k) (a : ℤ)
    (P : MvPolynomial σ K) : polyPart a (r * P) = r * polyPart (a - 2 * k) P := by
  classical
  refine MvPolynomial.ext _ _ fun e => ?_
  rw [coeff_polyPart, coeff_mul, coeff_mul]
  have key : ∀ x ∈ antidiagonal e, coeff x.1 r ≠ 0 →
      (2 * ∑ i, (e i : ℤ) = a ↔ 2 * ∑ i, (x.2 i : ℤ) = a - 2 * k) := by
    intro x hx h
    have h1 : x.1.degree = k := by
      by_contra hne
      exact h (hr.coeff_eq_zero hne)
    rw [Finsupp.degree_eq_sum] at h1
    have h2 : (∑ i, (e i : ℤ)) = ∑ i, (x.1 i : ℤ) + ∑ i, (x.2 i : ℤ) := by
      rw [← sum_add_distrib, ← Finset.mem_antidiagonal.1 hx]
      simp
    have h3 : (∑ i, (x.1 i : ℤ)) = k := by exact_mod_cast h1
    omega
  split_ifs with he
  · refine sum_congr rfl fun x hx => ?_
    by_cases h0 : coeff x.1 r = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [coeff_polyPart, if_pos ((key x hx h0).1 he)]
  · refine (sum_eq_zero fun x hx => ?_).symm
    by_cases h0 : coeff x.1 r = 0
    · rw [h0, zero_mul]
    · rw [coeff_polyPart, if_neg fun h => he ((key x hx h0).2 h), mul_zero]

/-- Taking the monomials of one degree twice is taking them once. -/
theorem polyPart_polyPart (a : ℤ) (P : MvPolynomial σ K) :
    polyPart a (polyPart a P) = polyPart a P := by
  refine MvPolynomial.ext _ _ fun e => ?_
  simp only [coeff_polyPart]
  split_ifs <;> rfl

/-- The part of degree `d` of an element, for the grading `γ` of the states. -/
noncomputable def stateDegreeProj (γ : ι → ℤ) (d : ℤ) :
    (ι →₀ MvPolynomial σ K) →+ (ι →₀ MvPolynomial σ K) :=
  Finsupp.liftAddHom fun x =>
    (Finsupp.singleAddHom x).comp (polyPart (γ x - d)).toAddMonoidHom

omit [Fintype σ] in
/-- The value of `stateDegreeProj` on a multiple of a state. -/
@[simp]
theorem stateDegreeProj_single (γ : ι → ℤ) (d : ℤ) (x : ι)
    (c : MvPolynomial σ K) :
    stateDegreeProj γ d (Finsupp.single x c) = Finsupp.single x (polyPart (γ x - d) c) := by
  simp [stateDegreeProj]

omit [Fintype σ] in
/-- The entries of `stateDegreeProj`. -/
@[simp]
theorem stateDegreeProj_apply (γ : ι → ℤ) (d : ℤ)
    (v : ι →₀ MvPolynomial σ K) (y : ι) :
    stateDegreeProj γ d v y = polyPart (γ y - d) (v y) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp [hu, hw]
  | single x c =>
    rw [stateDegreeProj_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h <;> simp [h]

/-- A homogeneous polynomial of degree `k` lowers the degree by `2 k`. -/
theorem isDegree_stateDegreeProj (γ : ι → ℤ) {f : MvPolynomial σ K} {k : ℕ}
    (hf : f.IsHomogeneous k) : IsDegree (stateDegreeProj (σ := σ) (K := K) γ) f (k : ℤ) := by
  intro d v
  refine Finsupp.ext fun y => ?_
  simp only [stateDegreeProj_apply, Finsupp.smul_apply, smul_eq_mul, polyPart_mul hf]
  congr 3
  ring

/-- **A linear map with homogeneous entries shifts the degree.** -/
theorem map_stateDegreeProj {γ : ι → ℤ} {γ' : κ → ℤ} {δ : ℤ}
    (f : (ι →₀ MvPolynomial σ K) →ₗ[MvPolynomial σ K]
      (κ →₀ MvPolynomial σ K))
    (hf : ∀ x y, f (Finsupp.single x 1) y = 0 ∨
      ∃ k : ℕ, (f (Finsupp.single x 1) y).IsHomogeneous k ∧ γ' y - 2 * k = γ x + δ)
    (d : ℤ) (v : ι →₀ MvPolynomial σ K) :
    stateDegreeProj γ' (d + δ) (f v) = f (stateDegreeProj γ d v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp [hu, hw]
  | single x c =>
    rw [stateDegreeProj_single, ← Finsupp.smul_single_one x c,
      ← Finsupp.smul_single_one x (polyPart _ c), f.map_smul, f.map_smul]
    refine Finsupp.ext fun y => ?_
    simp only [stateDegreeProj_apply, Finsupp.smul_apply, smul_eq_mul]
    rcases hf x y with h | ⟨k, hk, he⟩
    · simp [h]
    · rw [mul_comm, polyPart_mul hk, mul_comm]
      congr 3
      linarith

/-- A count of rectangles whose coefficients are homogeneous shifts the degree. -/
theorem rectCount_stateDegreeProj (S : SignAssignment n) {γ γ' : Equiv.Perm (Fin n) → ℤ} {δ : ℤ}
    (c : EmptyRectB n → MvPolynomial σ K)
    (hc : ∀ r, c r = 0 ∨ ∃ k : ℕ, (c r).IsHomogeneous k ∧ γ' r.tgt - 2 * k = γ r.src + δ)
    (d : ℤ) (v : Equiv.Perm (Fin n) →₀ MvPolynomial σ K) :
    stateDegreeProj γ' (d + δ) (rectCount S c v) = rectCount S c (stateDegreeProj γ d v) := by
  classical
  refine map_stateDegreeProj _ (fun x y => ?_) d v
  rw [rectCount_single, Finsupp.finsetSum_apply]
  by_cases h : ∃ r : EmptyRectB n, r.src = x ∧ r.tgt = y ∧ c r ≠ 0
  · obtain ⟨r₀, h₁, h₂, h₃⟩ := h
    obtain ⟨k, hk, he⟩ := (hc r₀).resolve_left h₃
    refine Or.inr ⟨k, IsHomogeneous.sum _ _ _ fun r hr => ?_, by rw [← h₁, ← h₂, he]⟩
    rw [Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs with ht
    · by_cases h0 : c r = 0
      · rw [h0, smul_zero]
        exact isHomogeneous_zero _ _ _
      · obtain ⟨l, hl, he'⟩ := (hc r).resolve_left h0
        rw [(mem_filter.1 hr).2, ht] at he'
        rw [h₁, h₂] at he
        obtain rfl : l = k := by omega
        exact (homogeneousSubmodule σ K l).toAddSubgroup.zsmul_mem hl _
    · rw [smul_zero]
      exact isHomogeneous_zero _ _ _
  · refine Or.inl (sum_eq_zero fun r hr => ?_)
    rw [Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs with ht
    · rw [not_not.1 fun h0 => h ⟨r, (mem_filter.1 hr).2, ht, h0⟩, smul_zero]
    · rw [smul_zero]

omit [Fintype σ] in
/-- The weight of a 2-chain without negative multiplicities is homogeneous. -/
theorem exists_isHomogeneous_cellWeight {w : Fin n × Fin n → MvPolynomial σ K}
    {d : Fin n × Fin n → ℕ}
    (hw : ∀ p, (w p).IsHomogeneous (d p)) {C : Fin n × Fin n → ℤ} (hC : ∀ p, 0 ≤ C p) :
    ∃ k : ℕ, (cellWeight w C).IsHomogeneous k ∧
      (k : ℤ) = cellDegree (fun p => (d p : ℤ)) C := by
  refine ⟨∑ p, d p * (C p).toNat, IsHomogeneous.prod _ _ _ fun p _ => (hw p).pow _, ?_⟩
  rw [cellDegree, Nat.cast_sum]
  exact sum_congr rfl fun p _ => by rw [Nat.cast_mul, Int.toNat_of_nonneg (hC p)]

/-- The map `f` shifts the degrees by `δ`. -/
def IsDegreeShift (γ : ι → ℤ) (γ' : κ → ℤ) (δ : ℤ)
    (f : (ι →₀ MvPolynomial σ K) →ₗ[MvPolynomial σ K] (κ →₀ MvPolynomial σ K)) : Prop :=
  ∀ d v, stateDegreeProj γ' (d + δ) (f v) = f (stateDegreeProj γ d v)

section Shifted

variable {υ : Type*} {γ : ι → ℤ} {γ' : κ → ℤ} {γ'' : υ → ℤ} {δ δ' : ℤ}
  {f g : (ι →₀ MvPolynomial σ K) →ₗ[MvPolynomial σ K] (κ →₀ MvPolynomial σ K)}

omit [Fintype σ] in
/-- Shifts add along composites. -/
theorem IsDegreeShift.comp
    {h : (κ →₀ MvPolynomial σ K) →ₗ[MvPolynomial σ K] (υ →₀ MvPolynomial σ K)}
    (hh : IsDegreeShift γ' γ'' δ' h) (hf : IsDegreeShift γ γ' δ f) :
    IsDegreeShift γ γ'' (δ + δ') (h ∘ₗ f) :=
  fun d v => by rw [LinearMap.comp_apply, ← add_assoc, hh, hf, LinearMap.comp_apply]

omit [Fintype σ] in
/-- The negative keeps the shift. -/
theorem IsDegreeShift.neg (hf : IsDegreeShift γ γ' δ f) : IsDegreeShift γ γ' δ (-f) :=
  fun d v => by simp [hf d v]

/-- A homogeneous factor of degree `k` lowers the shift by `2 k`. -/
theorem IsDegreeShift.smul (hf : IsDegreeShift γ γ' δ f) {a : MvPolynomial σ K} {k : ℕ}
    (ha : a.IsHomogeneous k) : IsDegreeShift γ γ' (δ - 2 * k) (a • f) := fun d v => by
  rw [LinearMap.smul_apply, show d + (δ - 2 * k) = d + δ - 2 * (k : ℤ) by ring,
    isDegree_stateDegreeProj γ' ha, hf, LinearMap.smul_apply]

omit [Fintype σ] in
/-- The shift of a map can be rewritten. -/
theorem IsDegreeShift.of_eq (hf : IsDegreeShift γ γ' δ f) (h : δ = δ') :
    IsDegreeShift γ γ' δ' f := h ▸ hf

omit [Fintype σ] in
/-- The identity shifts by zero. -/
theorem isDegreeShift_id : IsDegreeShift (σ := σ) (K := K) γ γ 0 LinearMap.id := fun d v => by simp

omit [Fintype σ] in
/-- Powers of a map of shift zero have shift zero. -/
theorem IsDegreeShift.pow {f : Module.End (MvPolynomial σ K) (ι →₀ MvPolynomial σ K)}
    (hf : IsDegreeShift γ γ 0 f) (i : ℕ) : IsDegreeShift γ γ 0 (f ^ i) := by
  induction i with
  | zero => exact isDegreeShift_id
  | succ i ih => exact (ih.comp hf).of_eq (add_zero 0)

omit [Fintype σ] in
/-- Sums over a finite set keep the shift. -/
theorem isDegreeShift_sum {α : Type*} {s : Finset α}
    {F : α → ((ι →₀ MvPolynomial σ K) →ₗ[MvPolynomial σ K] (κ →₀ MvPolynomial σ K))}
    (h : ∀ a ∈ s, IsDegreeShift γ γ' δ (F a)) : IsDegreeShift γ γ' δ (∑ a ∈ s, F a) := fun d v => by
  simp only [LinearMap.coe_sum, Finset.sum_apply, map_sum]
  exact sum_congr rfl fun a ha => h a ha d v

end Shifted

/-- A map of a commutation has degree zero, for the grading that it transports. -/
theorem pentMap_stateDegreeProj (T : SignAssignment n) {w : Fin n × Fin n → MvPolynomial σ K}
    {d : Fin n × Fin n → ℕ} (hw : ∀ p, (w p).IsHomogeneous (d p)) {i j ra : Fin n}
    (hij : (i : ℕ) + 1 = j) (hbal : ∑ ρ, (d (i, ρ) : ℤ) = ∑ ρ, (d (j, ρ) : ℤ))
    {γ : Equiv.Perm (Fin n) → ℤ} (hγ : ∀ r : EmptyRectB n,
      γ r.tgt = γ r.src - 2 + 2 * cellDegree (fun p => (d p : ℤ)) r.rect.chain)
    (e : ℤ) (v : Equiv.Perm (Fin n) →₀ MvPolynomial σ K) :
    stateDegreeProj (pentDegree (fun p => (d p : ℤ)) i j ra γ) e (pentMap T w i j ra v) =
      pentMap T w i j ra (stateDegreeProj γ e v) := by
  have h := rectCount_stateDegreeProj T (γ := γ) (δ := 0)
    (γ' := pentDegree (fun p => (d p : ℤ)) i j ra γ)
    (fun r => if PentCond j ra r.rect then
      -(sideSign j r.rect : MvPolynomial σ K) * cellWeight w (pentChain j i ra r.rect) else 0)
    (fun r => ?_) e v
  · rw [add_zero] at h
    exact h
  by_cases hp : PentCond j ra r.rect
  · right
    obtain ⟨k, hk, he⟩ :=
      exists_isHomogeneous_cellWeight hw (fun p => pentChain_nonneg j i ra r.rect p)
    refine ⟨k, ?_, by rw [pentDegree_tgt_of_pentCond hij hbal hγ r hp, he]; ring⟩
    rw [if_pos hp]
    simpa using ((isHomogeneous_C σ ((-(sideSign j r.rect : ℤ) : ℤ) : K)).mul hk)
  · exact Or.inl (if_neg hp)

/-- **The rectangles of one kind shift the degrees** by twice their degree in the block, less
two. -/
theorem isDegreeShift_blockOp (hn : 2 ≤ n) (S : SignAssignment n) (c : Fin n × Fin n)
    {w : Fin n × Fin n → MvPolynomial σ K} {d : Fin n × Fin n → ℕ}
    (hw : ∀ p, (w p).IsHomogeneous (d p)) {γ : Equiv.Perm (Fin n) → ℤ}
    (hγ : ∀ r : EmptyRectB n,
      γ r.tgt = γ r.src - 2 + 2 * cellDegree (fun p => (d p : ℤ)) r.rect.chain)
    (m : ℤ × ℤ × ℤ × ℤ) :
    IsDegreeShift γ γ (2 * blockDegree d c m - 2) (blockOp S w c m) := by
  have hw' : ∀ p, (offBlock w c p).IsHomogeneous
      (if p ∈ ({c, (predCircle c.1, predCircle c.2), (predCircle c.1, c.2),
        (c.1, predCircle c.2)} : Finset (Fin n × Fin n)) then 0 else d p) := fun p => by
    unfold offBlock
    split_ifs
    · exact isHomogeneous_one σ K
    · exact hw p
  refine fun e v => rectCount_stateDegreeProj S _ (fun r => ?_) e v
  by_cases hm : blockMult c r.rect.chain = m
  · obtain ⟨k, hk, he⟩ := exists_isHomogeneous_cellWeight hw' r.rect.chain_nonneg
    refine Or.inr ⟨k, by rw [if_pos hm]; exact hk, ?_⟩
    rw [hγ r, cellDegree_eq_add_blockDegree hn d c, hm, he]
    ring
  · exact Or.inl (if_neg hm)

omit [Fintype σ] in
/-- Cutting down to sets of states keeps the shift. -/
theorem IsDegreeShift.restrictStates {γ γ' : Equiv.Perm (Fin n) → ℤ} {δ : ℤ}
    {f : (Equiv.Perm (Fin n) →₀ MvPolynomial σ K) →ₗ[MvPolynomial σ K]
      (Equiv.Perm (Fin n) →₀ MvPolynomial σ K)} (hf : IsDegreeShift γ γ' δ f)
    (P Q : Equiv.Perm (Fin n) → Prop) [DecidablePred Q] :
    IsDegreeShift (fun x : Subtype P => γ x) (fun x : Subtype Q => γ' x) δ
      (Grid.restrictStates P Q f) := by
  intro e v
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp [hu, hw]
  | single x a =>
    rw [stateDegreeProj_single, ← Finsupp.smul_single_one x a,
      ← Finsupp.smul_single_one x (polyPart _ a), LinearMap.map_smul,
      LinearMap.map_smul]
    refine Finsupp.ext fun y => ?_
    have h := DFunLike.congr_fun (hf e (Finsupp.single x.1 a)) y.1
    rw [stateDegreeProj_single, ← Finsupp.smul_single_one x.1 a,
      ← Finsupp.smul_single_one x.1 (polyPart _ a), LinearMap.map_smul,
      LinearMap.map_smul] at h
    simpa [restrictStates_single_apply] using h

end FarTopology.KH
