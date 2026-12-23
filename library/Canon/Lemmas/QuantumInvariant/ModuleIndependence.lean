/-
The state sum of a closed braid does not depend on the sum of highest weight modules.
-/
import Canon.Lemmas.QuantumInvariant.ColourRestrict
import Canon.Lemmas.QuantumInvariant.HighestWeightUnique

/-!
# Independence of the sum of highest weight modules

The state sum `QuantumInvariant.IsLinkValue.braidValue` of a braid word, whose components carry
combinations of highest weight modules, is computed in a sum of highest weight modules that
contains the modules of the colours, with the braiding along a reduced word of the longest
element.  It does not depend on the sum nor on the reduced word: two sums of highest weight
modules with the same colours are isomorphic by an isomorphism that preserves the colours, the
isomorphism carries the braiding to the braiding, and the colours that do not occur in the
weights of the components do not contribute.

## Main results

* `QuantumInvariant.exists_intertwiner_of_range_eq`: two sums of highest weight modules with the
  same colours are isomorphic, by an isomorphism that preserves the colours.
* `QuantumInvariant.braidValue_eq_of_intertwiner`: an isomorphism that preserves the colours and
  carries the braiding to the braiding preserves the state sum.
* `QuantumInvariant.braidValue_eq_of_isHighestWeightSum`: the state sums of a braid word in two
  sums of highest weight modules, along two reduced words of the longest element, agree when the
  colours of the components are combinations of modules that occur in both sums.
-/

namespace QuantumInvariant

open IsLinkValue

open QuantumGroup

open scoped Kronecker

section Inclusion

variable {K : Type*} [Field K] {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
  [DecidableEq β] {e : β → ι} {W : Type*} {col : ι → W} {w : W}

omit [Fintype β] in
/-- The projection onto the coordinates of a block after the inclusion of the block is the
identity. -/
theorem submatrix_one_mul_submatrix_one (he : Function.Injective e) :
    (1 : Matrix ι ι K).submatrix e id * (1 : Matrix ι ι K).submatrix id e = 1 := by
  rw [← Matrix.submatrix_mul _ _ e id e Function.bijective_id, Matrix.one_mul,
    Matrix.submatrix_one _ he]

omit [Fintype ι] [DecidableEq β] in
/-- The inclusion of a block after the projection onto its coordinates is the diagonal matrix of
the indicator of the block. -/
theorem submatrix_one_mul_submatrix_one_eq_diagonal [DecidableEq W] (he : Function.Injective e)
    (hrange : ∀ a, a ∈ Set.range e ↔ col a = w) :
    (1 : Matrix ι ι K).submatrix id e * (1 : Matrix ι ι K).submatrix e id =
      Matrix.diagonal fun a => if col a = w then 1 else 0 := by
  ext a a'
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.submatrix_apply, id, Matrix.one_apply]
  by_cases ha : col a = w
  · obtain ⟨x₀, rfl⟩ := (hrange a).2 ha
    rw [Finset.sum_eq_single x₀ (fun x _ hx => by rw [if_neg fun h => hx (he h).symm, zero_mul])
      fun h => absurd (Finset.mem_univ _) h, if_pos rfl, one_mul, if_pos ha]
  · rw [Finset.sum_eq_zero fun x _ => by
      rw [if_neg fun h => ha ((hrange a).1 ⟨x, h.symm⟩), zero_mul], if_neg ha, ite_self]

omit [DecidableEq β] in
/-- The projection onto the coordinates of a block carries a block diagonal matrix to its
restriction to the block. -/
theorem submatrix_one_mul_eq (he : Function.Injective e)
    (hrange : ∀ a, a ∈ Set.range e ↔ col a = w) {M : Matrix ι ι K} (hM : M ∈ blockSubring col) :
    (1 : Matrix ι ι K).submatrix e id * M =
      M.submatrix e e * (1 : Matrix ι ι K).submatrix e id := by
  ext x a
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.submatrix_apply, id, Matrix.one_apply]
  rw [Finset.sum_eq_single (e x) (fun a' _ h => by rw [if_neg (Ne.symm h), zero_mul])
    fun h => absurd (Finset.mem_univ _) h, if_pos rfl, one_mul]
  by_cases ha : a ∈ Set.range e
  · obtain ⟨y₀, rfl⟩ := ha
    rw [Finset.sum_eq_single y₀ (fun y _ h => by rw [if_neg fun h' => h (he h'), mul_zero])
      fun h => absurd (Finset.mem_univ _) h, if_pos rfl, mul_one]
  · rw [Finset.sum_eq_zero fun y _ => by rw [if_neg fun h' => ha ⟨y, h'⟩, mul_zero]]
    exact hM (e x) a fun h => ha ((hrange a).2 (h ▸ (hrange _).1 ⟨x, rfl⟩))

omit [DecidableEq β] in
/-- The inclusion of a block carries the restriction of a block diagonal matrix to the
matrix. -/
theorem submatrix_one_mul_submatrix_eq (he : Function.Injective e)
    (hrange : ∀ a, a ∈ Set.range e ↔ col a = w) {M : Matrix ι ι K} (hM : M ∈ blockSubring col) :
    (1 : Matrix ι ι K).submatrix id e * M.submatrix e e =
      M * (1 : Matrix ι ι K).submatrix id e := by
  ext a x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.submatrix_apply, id, Matrix.one_apply]
  rw [Finset.sum_eq_single (e x) (fun a' _ h => by rw [if_neg h, mul_zero])
    fun h => absurd (Finset.mem_univ _) h, if_pos rfl, mul_one]
  by_cases ha : a ∈ Set.range e
  · obtain ⟨y₀, rfl⟩ := ha
    rw [Finset.sum_eq_single y₀ (fun y _ h => by rw [if_neg fun h' => h (he h').symm, zero_mul])
      fun h => absurd (Finset.mem_univ _) h, if_pos rfl, one_mul]
  · rw [Finset.sum_eq_zero fun y _ => by rw [if_neg fun h' => ha ⟨y, h'.symm⟩, zero_mul]]
    exact (hM a (e x) fun h => ha ((hrange a).2 (h.trans ((hrange _).1 ⟨x, rfl⟩)))).symm

end Inclusion

section Intertwiner

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
variable (ρ₁ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι₁ ι₁ K)
variable (ρ₂ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι₂ ι₂ K)
variable {col₁ : ι₁ → I → ℤ} {col₂ : ι₂ → I → ℤ}

/-- **The isomorphism of the blocks of one colour.** For two sums of highest weight modules
and a colour `μ` that occurs in both or in none, there are matrices `P` and `Q`, supported on
the blocks of colour `μ`, that intertwine the two modules and are inverse to each other on these
blocks. -/
theorem exists_colourIntertwiner (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hρ₁ : IsLinkValue.IsHighestWeightSum C s ρ₁ col₁)
    (hρ₂ : IsLinkValue.IsHighestWeightSum C s ρ₂ col₂) (μ : I → ℤ)
    (hμ : μ ∈ Set.range col₁ ↔ μ ∈ Set.range col₂) :
    ∃ (P : Matrix ι₂ ι₁ K) (Q : Matrix ι₁ ι₂ K),
      (∀ b a, P b a ≠ 0 → col₂ b = μ ∧ col₁ a = μ) ∧
      (∀ a b, Q a b ≠ 0 → col₁ a = μ ∧ col₂ b = μ) ∧
      Q * P = Matrix.diagonal (fun a => if col₁ a = μ then 1 else 0) ∧
      P * Q = Matrix.diagonal (fun b => if col₂ b = μ then 1 else 0) ∧
      ∀ u, P * ρ₁ u = ρ₂ u * P := by
  by_cases h : μ ∈ Set.range col₁
  · have h' := hμ.1 h
    obtain ⟨ρ₁', hval₁, hsum₁, -⟩ := exists_blockRep C s ρ₁ hq col₁ hρ₁ μ
    obtain ⟨ρ₂', hval₂, hsum₂, -⟩ := exists_blockRep C s ρ₂ hq col₂ hρ₂ μ
    have hρ₁' : ∀ u, ρ₁' u = (ρ₁ u).submatrix Subtype.val Subtype.val := fun u =>
      Matrix.ext fun a b => hval₁ u a b
    have hρ₂' : ∀ u, ρ₂' u = (ρ₂ u).submatrix Subtype.val Subtype.val := fun u =>
      Matrix.ext fun a b => hval₂ u a b
    have : Nonempty {a : ι₁ // col₁ a = μ} := by
      obtain ⟨a, ha⟩ := h
      exact ⟨⟨a, ha⟩⟩
    have : Nonempty {b : ι₂ // col₂ b = μ} := by
      obtain ⟨b, hb⟩ := h'
      exact ⟨⟨b, hb⟩⟩
    obtain ⟨T, T', h1, h2, hT⟩ :=
      exists_intertwiner_of_isHighestWeightSum C s ρ₁' hC hq μ ρ₂' hsum₁ hsum₂
    have he₁ : Function.Injective (Subtype.val : {a : ι₁ // col₁ a = μ} → ι₁) :=
      Subtype.val_injective
    have he₂ : Function.Injective (Subtype.val : {b : ι₂ // col₂ b = μ} → ι₂) :=
      Subtype.val_injective
    have hr₁ : ∀ a, a ∈ Set.range (Subtype.val : {a : ι₁ // col₁ a = μ} → ι₁) ↔ col₁ a = μ :=
      fun a => ⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun h => ⟨⟨a, h⟩, rfl⟩⟩
    have hr₂ : ∀ b, b ∈ Set.range (Subtype.val : {b : ι₂ // col₂ b = μ} → ι₂) ↔ col₂ b = μ :=
      fun a => ⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun h => ⟨⟨a, h⟩, rfl⟩⟩
    have hb₁ : ∀ u, ρ₁ u ∈ blockSubring col₁ := fun u a b hab => hρ₁.1 u a b hab
    have hb₂ : ∀ u, ρ₂ u ∈ blockSubring col₂ := fun u a b hab => hρ₂.1 u a b hab
    -- the inclusions of the blocks and the projections onto their coordinates
    set E₁ : Matrix ι₁ {a : ι₁ // col₁ a = μ} K :=
      (1 : Matrix ι₁ ι₁ K).submatrix id Subtype.val with hE₁
    set F₁ : Matrix {a : ι₁ // col₁ a = μ} ι₁ K :=
      (1 : Matrix ι₁ ι₁ K).submatrix Subtype.val id with hF₁
    set E₂ : Matrix ι₂ {b : ι₂ // col₂ b = μ} K :=
      (1 : Matrix ι₂ ι₂ K).submatrix id Subtype.val with hE₂
    set F₂ : Matrix {b : ι₂ // col₂ b = μ} ι₂ K :=
      (1 : Matrix ι₂ ι₂ K).submatrix Subtype.val id with hF₂
    have hFE₁ : F₁ * E₁ = 1 := submatrix_one_mul_submatrix_one he₁
    have hFE₂ : F₂ * E₂ = 1 := submatrix_one_mul_submatrix_one he₂
    have hEF₁ : E₁ * F₁ = Matrix.diagonal fun a => if col₁ a = μ then 1 else 0 :=
      submatrix_one_mul_submatrix_one_eq_diagonal he₁ hr₁
    have hEF₂ : E₂ * F₂ = Matrix.diagonal fun b => if col₂ b = μ then 1 else 0 :=
      submatrix_one_mul_submatrix_one_eq_diagonal he₂ hr₂
    have hE₁0 : ∀ a, col₁ a ≠ μ → ∀ x, E₁ a x = 0 := fun a ha x =>
      Matrix.one_apply_ne fun (h : a = x.1) => ha (h ▸ x.2)
    have hF₁0 : ∀ a, col₁ a ≠ μ → ∀ x, F₁ x a = 0 := fun a ha x =>
      Matrix.one_apply_ne fun (h : x.1 = a) => ha (h ▸ x.2)
    have hE₂0 : ∀ b, col₂ b ≠ μ → ∀ y, E₂ b y = 0 := fun b hb y =>
      Matrix.one_apply_ne fun (h : b = y.1) => hb (h ▸ y.2)
    have hF₂0 : ∀ b, col₂ b ≠ μ → ∀ y, F₂ y b = 0 := fun b hb y =>
      Matrix.one_apply_ne fun (h : y.1 = b) => hb (h ▸ y.2)
    refine ⟨E₂ * T * F₁, E₁ * T' * F₂, fun b a hne => ?_, fun a b hne => ?_, ?_, ?_, fun u => ?_⟩
    · by_contra hcon
      refine hne ?_
      rcases not_and_or.1 hcon with hb | ha
      · rw [Matrix.mul_assoc, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun y _ => by rw [hE₂0 b hb y, zero_mul]
      · rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun x _ => by rw [hF₁0 a ha x, mul_zero]
    · by_contra hcon
      refine hne ?_
      rcases not_and_or.1 hcon with ha | hb
      · rw [Matrix.mul_assoc, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun x _ => by rw [hE₁0 a ha x, zero_mul]
      · rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun y _ => by rw [hF₂0 b hb y, mul_zero]
    · calc E₁ * T' * F₂ * (E₂ * T * F₁) = E₁ * (T' * (F₂ * E₂) * T) * F₁ := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal fun a => if col₁ a = μ then 1 else 0 := by
            rw [hFE₂, Matrix.mul_one, h1, Matrix.mul_one, hEF₁]
    · calc E₂ * T * F₁ * (E₁ * T' * F₂) = E₂ * (T * (F₁ * E₁) * T') * F₂ := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal fun b => if col₂ b = μ then 1 else 0 := by
            rw [hFE₁, Matrix.mul_one, h2, Matrix.mul_one, hEF₂]
    · calc E₂ * T * F₁ * ρ₁ u = E₂ * T * (F₁ * ρ₁ u) := Matrix.mul_assoc _ _ _
        _ = E₂ * (T * ρ₁' u) * F₁ := by
            rw [hF₁, submatrix_one_mul_eq he₁ hr₁ (hb₁ u), ← hρ₁']
            simp only [Matrix.mul_assoc]
        _ = E₂ * ρ₂' u * T * F₁ := by
            rw [hT]
            simp only [Matrix.mul_assoc]
        _ = ρ₂ u * (E₂ * T * F₁) := by
            rw [hE₂, hρ₂', submatrix_one_mul_submatrix_eq he₂ hr₂ (hb₂ u)]
            simp only [Matrix.mul_assoc]
  · have h' : μ ∉ Set.range col₂ := fun h2 => h (hμ.2 h2)
    refine ⟨0, 0, fun b a hne => absurd rfl hne, fun a b hne => absurd rfl hne, ?_, ?_,
      fun u => by rw [Matrix.zero_mul, Matrix.mul_zero]⟩
    · rw [Matrix.mul_zero]
      ext a a'
      rw [Matrix.zero_apply, Matrix.diagonal_apply, if_neg fun ha => h ⟨a, ha⟩, ite_self]
    · rw [Matrix.mul_zero]
      ext b b'
      rw [Matrix.zero_apply, Matrix.diagonal_apply, if_neg fun hb => h' ⟨b, hb⟩, ite_self]

/-- **Sums of highest weight modules with the same colours are isomorphic.** There are
mutually inverse matrices that carry the matrices of the first module to those of the second,
and they only relate basis vectors of the same colour. -/
theorem exists_intertwiner_of_range_eq (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hρ₁ : IsLinkValue.IsHighestWeightSum C s ρ₁ col₁)
    (hρ₂ : IsLinkValue.IsHighestWeightSum C s ρ₂ col₂)
    (hrange : Set.range col₁ = Set.range col₂) :
    ∃ (T : Matrix ι₂ ι₁ K) (T' : Matrix ι₁ ι₂ K), T' * T = 1 ∧ T * T' = 1 ∧
      (∀ u, T * ρ₁ u = ρ₂ u * T) ∧ ∀ b a, T b a ≠ 0 → col₂ b = col₁ a := by
  choose P Q hP hQ hQP hPQ hint using fun μ =>
    exists_colourIntertwiner C s ρ₁ ρ₂ hC hq hρ₁ hρ₂ μ (by rw [hrange])
  refine ⟨Matrix.of fun b a => P (col₁ a) b a, Matrix.of fun a b => Q (col₁ a) a b, ?_, ?_,
    fun u => ?_, fun b a hne => (hP _ b a hne).1⟩
  · ext a a'
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    by_cases h : col₁ a = col₁ a'
    · rw [← h]
      have h3 := congrFun (congrFun (hQP (col₁ a)) a) a'
      rw [Matrix.mul_apply, Matrix.diagonal_apply, if_pos rfl] at h3
      rw [h3, Matrix.one_apply]
    · rw [Matrix.one_apply_ne fun h' => h (congrArg col₁ h')]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_contra hne
      exact h ((hQ _ a b (left_ne_zero_of_mul hne)).2.symm.trans
        (hP _ b a' (right_ne_zero_of_mul hne)).1)
  · ext b b'
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    have key : ∀ a, P (col₁ a) b a * Q (col₁ a) a b' = P (col₂ b) b a * Q (col₂ b) a b' := by
      intro a
      by_cases h : col₁ a = col₂ b
      · rw [h]
      · rw [show P (col₁ a) b a = 0 from by_contra fun hne => h (hP _ b a hne).1.symm,
          show P (col₂ b) b a = 0 from by_contra fun hne => h (hP _ b a hne).2, zero_mul,
          zero_mul]
    rw [Finset.sum_congr rfl fun a _ => key a]
    have h3 := congrFun (congrFun (hPQ (col₂ b)) b) b'
    rw [Matrix.mul_apply, Matrix.diagonal_apply, if_pos rfl] at h3
    rw [h3, Matrix.one_apply]
  · ext b a
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply]
    have h3 := congrFun (congrFun (hint (col₁ a) u) b) a
    rw [Matrix.mul_apply, Matrix.mul_apply] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun a' _ => ?_
    by_cases h : col₁ a' = col₁ a
    · rw [h]
    · rw [hρ₁.1 u a' a h, mul_zero, mul_zero]

end Intertwiner

section StateSum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
variable (ρ₁ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι₁ ι₁ K)
variable (ρ₂ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι₂ ι₂ K)
variable {col₁ : ι₁ → I → ℤ} {col₂ : ι₂ → I → ℤ}

/-- **An isomorphism that preserves the colours preserves the state sum.** If mutually
inverse matrices carry one module to another, only relate basis vectors of the same colour, and
carry the matrix `c₁` on the tensor square of the first to the matrix `c₂` on that of the
second, then the state sums of every braid word agree, whatever the colours of the
components. -/
theorem braidValue_eq_of_intertwiner {T : Matrix ι₂ ι₁ K} {T' : Matrix ι₁ ι₂ K}
    (h1 : T' * T = 1) (h2 : T * T' = 1) (hT : ∀ u, T * ρ₁ u = ρ₂ u * T)
    (hcol : ∀ b a, T b a ≠ 0 → col₂ b = col₁ a)
    {c₁ : Matrix (ι₁ × ι₁) (ι₁ × ι₁) K} {c₂ : Matrix (ι₂ × ι₂) (ι₂ × ι₂) K}
    (hc : (T ⊗ₖ T) * c₁ = c₂ * (T ⊗ₖ T)) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (ω : ReshetikhinTuraev.Component w → (I → ℤ) → K) :
    braidValue C s ρ₁ col₁ c₁ w ω = braidValue C s ρ₂ col₂ c₂ w ω := by
  -- the weights of the states
  let d₁ : (Fin n → ι₁) → K := fun f =>
    ∏ j : Fin n,
      if ∀ i : Fin j.val, ReshetikhinTuraev.Component.mk w (Fin.castLE j.isLt.le i) ≠
          ReshetikhinTuraev.Component.mk w j then
        ω (ReshetikhinTuraev.Component.mk w j) (col₁ (f j))
      else 1
  let d₂ : (Fin n → ι₂) → K := fun f =>
    ∏ j : Fin n,
      if ∀ i : Fin j.val, ReshetikhinTuraev.Component.mk w (Fin.castLE j.isLt.le i) ≠
          ReshetikhinTuraev.Component.mk w j then
        ω (ReshetikhinTuraev.Component.mk w j) (col₂ (f j))
      else 1
  have hv₁ : braidValue C s ρ₁ col₁ c₁ w ω = (Matrix.diagonal d₁ *
      (powOp (ρ₁ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) *
        wordOp c₁ w)).trace := by
    unfold braidValue Matrix.trace
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul]
  have hv₂ : braidValue C s ρ₂ col₂ c₂ w ω = (Matrix.diagonal d₂ *
      (powOp (ρ₂ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) *
        wordOp c₂ w)).trace := by
    unfold braidValue Matrix.trace
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul]
  have hP : (tensorPow n T' * tensorPow n T : Matrix (Fin n → ι₁) (Fin n → ι₁) K) = 1 := by
    rw [tensorPow_mul, h1, tensorPow_one]
  have hP' : (tensorPow n T * tensorPow n T' : Matrix (Fin n → ι₂) (Fin n → ι₂) K) = 1 := by
    rw [tensorPow_mul, h2, tensorPow_one]
  have hD : (tensorPow n T * Matrix.diagonal d₁ :
      Matrix (Fin n → ι₂) (Fin n → ι₁) K) = Matrix.diagonal d₂ * tensorPow n T := by
    ext f g
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h0 : tensorPow n T f g = 0
    · rw [h0, zero_mul, mul_zero]
    · have h0' : ∏ j, T (f j) (g j) ≠ 0 := h0
      have hfg : ∀ j, col₂ (f j) = col₁ (g j) := fun j =>
        hcol _ _ (Finset.prod_ne_zero_iff.1 h0' j (Finset.mem_univ j))
      have hd : d₂ f = d₁ g :=
        Finset.prod_congr rfl fun j _ => by rw [hfg j]
      rw [hd, mul_comm]
  have hG : (tensorPow n T *
      powOp (n := n) (ρ₁ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) :
      Matrix (Fin n → ι₂) (Fin n → ι₁) K) =
      powOp (n := n) (ρ₂ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) *
        tensorPow n T := by
    change (tensorPow n T *
      tensorPow n (ρ₁ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) :
      Matrix (Fin n → ι₂) (Fin n → ι₁) K) =
      tensorPow n (ρ₂ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) *
        tensorPow n T
    rw [tensorPow_mul, tensorPow_mul, hT]
  rw [hv₁, hv₂]
  refine trace_eq_of_mul_eq_mul hP hP' ?_
  rw [← Matrix.mul_assoc, hD, Matrix.mul_assoc, ← Matrix.mul_assoc (tensorPow n T), hG,
    Matrix.mul_assoc, tensorPow_mul_wordOp h1 h2 hc]
  simp only [Matrix.mul_assoc]

/-- **Independence of the sum of highest weight modules and of the longest word.** The state
sums of a braid word in two sums of highest weight modules, with the braidings along two reduced
words of the longest element, agree when the colour of every component is a combination of
modules that occur in both sums. -/
theorem braidValue_eq_of_isHighestWeightSum (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hρ₁ : IsLinkValue.IsHighestWeightSum C s ρ₁ col₁)
    (hρ₂ : IsLinkValue.IsHighestWeightSum C s ρ₂ col₂) {w₁ w₂ : List I}
    (hw₁ : C.IsLongestWord w₁) (hw₂ : C.IsLongestWord w₂) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (ω : ReshetikhinTuraev.Component w → (I → ℤ) → K)
    (hω : ∀ k μ, ω k μ ≠ 0 → μ ∈ Set.range col₁ ∧ μ ∈ Set.range col₂) :
    braidValue C s ρ₁ col₁ (braiding C s ρ₁ ρ₁ w₁) w ω =
      braidValue C s ρ₂ col₂ (braiding C s ρ₂ ρ₂ w₂) w ω := by
  have hC : C.IsFiniteType := CartanDatum.IsLongestWord.isFiniteType C hw₁
  have hωS : ∀ k μ, μ ∉ Set.range col₁ ∩ Set.range col₂ → ω k μ = 0 := fun k μ hμ =>
    by_contra fun h => hμ (hω k μ h)
  obtain ⟨ρ₁', -, hsum₁, hval₁⟩ :=
    exists_restrictRep C s ρ₁ hq col₁ hρ₁ (Set.range col₁ ∩ Set.range col₂)
  obtain ⟨ρ₂', -, hsum₂, hval₂⟩ :=
    exists_restrictRep C s ρ₂ hq col₂ hρ₂ (Set.range col₁ ∩ Set.range col₂)
  rw [hval₁ w₁ hw₁ n w ω hωS, hval₂ w₂ hw₂ n w ω hωS]
  have hr : Set.range (fun a : {a : ι₁ // col₁ a ∈ Set.range col₁ ∩ Set.range col₂} =>
      col₁ a.1) =
      Set.range fun b : {b : ι₂ // col₂ b ∈ Set.range col₁ ∩ Set.range col₂} => col₂ b.1 := by
    ext μ
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := a.2.2
      exact ⟨⟨b, hb ▸ a.2⟩, hb⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨a, ha⟩ := b.2.1
      exact ⟨⟨a, ha ▸ b.2⟩, ha⟩
  obtain ⟨T, T', h1, h2, hT, hTcol⟩ :=
    exists_intertwiner_of_range_eq C s ρ₁' ρ₂' hC hq hsum₁ hsum₂ hr
  have heq : (T ⊗ₖ T) * braiding C s ρ₁' ρ₁' w₁ * (T' ⊗ₖ T') = braiding C s ρ₂' ρ₂' w₂ :=
    IsBraiding.unique C s ρ₂' hq _ hsum₂
      ((isBraiding_braiding C s hq ρ₁' _ hsum₁ w₁ hw₁).conj h1 h2 hT)
      (isBraiding_braiding C s hq ρ₂' _ hsum₂ w₂ hw₂)
  have hint : (T ⊗ₖ T) * braiding C s ρ₁' ρ₁' w₁ = braiding C s ρ₂' ρ₂' w₂ * (T ⊗ₖ T) := by
    rw [← heq, Matrix.mul_assoc, kronecker_mul_kronecker_eq_one h1, Matrix.mul_one]
  exact braidValue_eq_of_intertwiner C s ρ₁' ρ₂' h1 h2 hT hTcol hint w ω

end StateSum

end QuantumInvariant
