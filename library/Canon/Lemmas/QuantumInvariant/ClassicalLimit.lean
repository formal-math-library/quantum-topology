/-
The quantum link invariants modulo an element of the coefficient ring at which `v` is one.
-/
import Canon.Lemmas.QuantumInvariant.HighestWeightLattice
import Canon.Lemmas.QuantumInvariant.FlipValue
import Canon.Lemmas.QuantumGroup.RMatrixCongruence
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.QuantumInvariant.LinkValue

/-!
# The classical limit of the state sum

Let `ρ` be a sum of simple highest weight modules of the quantum group of a Cartan datum of
finite type over a field `K`, and let `A` be an integrally closed domain inside `K` with an
element `π` such that every power of the parameter `s` is congruent to `1` modulo `π` in `A`.
On the lattice of `QuantumGroup.hwLattice` the elements `K_ν` are then congruent to the identity
modulo `π`, and the braiding is congruent to the flip `x ⊗ y ↦ y ⊗ x`.  Hence the state sum of a
braid word is congruent modulo `π` to the state sum of the flip, which is the product over the
components of the closure of the sums of the weights:
`QuantumGroup.braidValue_eq_prod_add`.

For the colours `V_μ` this is the statement that the quantum invariant of a coloured link at
`v ^ (1 / D) = 1` is the product of the dimensions of the modules on its components.

More generally, let only the powers of `v = s ^ D` be congruent to `1` modulo `π`, and let the
scalars `s ^ (D (μ, ν))` of the diagonal factor of the R-matrix be congruent to scalars
`χ₀ μ ν` of square `1` that depend only on the classes of `μ` and `ν` modulo the root lattice.
Then the braiding is congruent to the flip multiplied by `χ₀ μ ν` on the tensor product of the
blocks of the colours `μ` and `ν`, and the state sum is congruent to the state sum of this signed
flip: `QuantumGroup.braidValue_eq_sum_add`.
-/

open scoped Kronecker TensorProduct

namespace QuantumInvariant

open IsLinkValue

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrices `S` and `T` are congruent modulo the scalar `c` on the lattice `M`: their
difference is `c` times a matrix that preserves `M`. -/
def CongruentMod (M : Submodule A (ι → K)) (c : K) (S T : Matrix ι ι K) : Prop :=
  ∃ Q, Preserves M Q ∧ S = T + c • Q

variable {M : Submodule A (ι → K)} {c : K}

omit [DecidableEq ι] in
/-- Every matrix is congruent to itself. -/
theorem CongruentMod.refl (S : Matrix ι ι K) : CongruentMod M c S S :=
  ⟨0, preserves_zero, by rw [smul_zero, add_zero]⟩

/-- Congruences between matrices that preserve the lattice can be multiplied, when the modulus
comes from the ring. -/
theorem CongruentMod.mul (hc : c ∈ (algebraMap A K).range) {S S' T T' : Matrix ι ι K}
    (hS : CongruentMod M c S S') (hT : CongruentMod M c T T') (hS' : Preserves M S')
    (hT' : Preserves M T') : CongruentMod M c (S * T) (S' * T') := by
  obtain ⟨Q, hQ, rfl⟩ := hS
  obtain ⟨Q', hQ', rfl⟩ := hT
  refine ⟨S' * Q' + Q * T' + c • (Q * Q'),
    ((hS'.mul hQ').add (hQ.mul hT')).add ((hQ.mul hQ').smul_of_mem hc), ?_⟩
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
  abel

omit [DecidableEq ι] in
/-- The traces of congruent matrices differ by the modulus times the trace of a matrix that
preserves the lattice. -/
theorem CongruentMod.exists_trace {S T : Matrix ι ι K} (h : CongruentMod M c S T) :
    ∃ Q, Preserves M Q ∧ S.trace = T.trace + c * Q.trace := by
  obtain ⟨Q, hQ, rfl⟩ := h
  exact ⟨Q, hQ, by rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]⟩

omit [Fintype ι] in
/-- The operator on two neighbouring slots is additive in the matrix on pairs. -/
theorem siteOp_add {n : ℕ} (i : Fin (n - 1)) (X Y : Matrix (ι × ι) (ι × ι) K) :
    siteOp i (X + Y) = siteOp i X + siteOp i Y := by
  ext f g
  simp only [siteOp, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

omit [Fintype ι] in
/-- The operator on two neighbouring slots commutes with multiplication by scalars. -/
theorem siteOp_smul {n : ℕ} (i : Fin (n - 1)) (a : K) (X : Matrix (ι × ι) (ι × ι) K) :
    siteOp i (a • X) = a • siteOp i X := by
  ext f g
  simp only [siteOp, Matrix.of_apply, Matrix.smul_apply]
  split_ifs <;> simp

/-- Matrices on pairs that are congruent on the tensor square of a lattice give congruent
operators on two neighbouring slots of the tensor power. -/
theorem CongruentMod.siteOp {n : ℕ} {X Y : Matrix (ι × ι) (ι × ι) K}
    (h : CongruentMod (tmul M M) c X Y) (i : Fin (n - 1)) :
    CongruentMod (tpow M n) c (siteOp i X) (siteOp i Y) := by
  obtain ⟨Q, hQ, rfl⟩ := h
  exact ⟨IsLinkValue.siteOp i Q, Preserves.siteOp hQ i, by rw [siteOp_add, siteOp_smul]⟩

/-- The flip preserves the tensor square of every lattice. -/
theorem preserves_flipMatrix : Preserves (tmul M M) (flipMatrix ι K) :=
  Preserves.submatrix_swap preserves_one

/-- The operators of a braid word for two matrices on pairs are congruent when the matrices
are congruent, their inverses are congruent, and the second matrix and its inverse preserve the
tensor square of the lattice. -/
theorem CongruentMod.wordOp (hc : c ∈ (algebraMap A K).range)
    {X X₀ : Matrix (ι × ι) (ι × ι) K} (hX : CongruentMod (tmul M M) c X X₀)
    (hX' : CongruentMod (tmul M M) c X⁻¹ X₀⁻¹) (hX₀ : Preserves (tmul M M) X₀)
    (hX₀' : Preserves (tmul M M) X₀⁻¹) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    CongruentMod (tpow M n) c (wordOp X w) (wordOp X₀ w) := by
  induction w with
  | nil => exact CongruentMod.refl _
  | cons l w ih =>
    refine CongruentMod.mul hc ih ?_ (QuantumGroup.preserves_wordOp hX₀ hX₀' w)
      (Preserves.siteOp ?_ l.1)
    · split_ifs
      · exact hX.siteOp l.1
      · exact hX'.siteOp l.1
    · split_ifs
      · exact hX₀
      · exact hX₀'

end QuantumInvariant

namespace QuantumGroup

open QuantumInvariant QuantumInvariant.IsLinkValue

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}
  {A : Type*} [CommRing A] [Algebra A K]

omit [Fintype I] [DecidableEq I] in
/-- A product of integer powers of one element of a commutative group is the power with the sum
of the exponents. -/
theorem prod_zpow_eq_zpow_sum {G α : Type*} [CommGroup G] (t : Finset α) (b : G) (f : α → ℤ) :
    ∏ j ∈ t, b ^ f j = b ^ ∑ j ∈ t, f j := by
  induction t using Finset.cons_induction with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, zpow_zero]
  | cons a t ha ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add, ih]

/-- If every power of `s` is congruent to `1` modulo `π`, then every power of `s` comes from
the ring. -/
theorem zpow_mem_range_of_congr {π : A}
    (hs : ∀ e : ℤ, ∃ a : A, ((s ^ e : Kˣ) : K) = 1 + algebraMap A K (π * a)) (e : ℤ) :
    ((s ^ e : Kˣ) : K) ∈ (algebraMap A K).range := by
  obtain ⟨a, ha⟩ := hs e
  exact ⟨1 + π * a, by rw [ha, map_add, map_one]⟩

/-- **The elements `K_ν` are congruent to the identity** on the tensor powers of the lattice,
modulo an element `π` of the ring that is not zero and modulo which all powers of `v = s ^ D`
are `1`. -/
theorem congruentMod_powOp_K {π : A} (hπ : algebraMap A K π ≠ 0)
    (hs : ∀ e : ℤ, ∃ a : A, ((s ^ (C.index * e) : Kˣ) : K) = 1 + algebraMap A K (π * a))
    {x : (I → ℤ) → ι → K} (hxwt : ∀ μ, IsWeightVector C s ρ μ (x μ)) (ν : I →₀ ℤ) (n : ℕ) :
    CongruentMod (tpow (hwLattice C s ρ A x) n) (algebraMap A K π)
      (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) ν)))
      (1 : Matrix (Fin n → ι) (Fin n → ι) K) := by
  refine ⟨(algebraMap A K π)⁻¹ •
    (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) ν)) - 1), ?_, ?_⟩
  · rw [hwLattice, tpow_span_eq]
    refine preserves_span ?_
    rintro _ ⟨y, hy, rfl⟩
    choose l μ hlμ using hy
    -- each factor is a weight vector, multiplied by a power of `s`
    have hK : ∀ j, (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) ν)).mulVec (y j) =
        (((s ^ C.index) ^ (∑ i, ν i * ((C.d i : ℤ) * (μ j - C.toWeight (listDeg (l j))) i)) :
          Kˣ) : K) • y j := fun j => by
      rw [hlμ j]
      exact K_mulVec_of_mem_weightVectors (fMono_mulVec_mem_weightVectors (hxwt (μ j)) (l j)) ν
    obtain ⟨a, ha⟩ := hs (∑ j, ∑ i, ν i * ((C.d i : ℤ) * (μ j - C.toWeight (listDeg (l j))) i))
    have hz : ((algebraMap A K π)⁻¹ •
        (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) ν)) - 1)).mulVec
          (pureTensorMap A n y) = a • pureTensorMap A n y := by
      rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
      have h1 : (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) ν)) :
          Matrix (Fin n → ι) (Fin n → ι) K).mulVec (pureTensorMap A n y) =
          ((s ^ (C.index * ∑ j, ∑ i, ν i * ((C.d i : ℤ) *
            (μ j - C.toWeight (listDeg (l j))) i)) : Kˣ) : K) • pureTensorMap A n y := by
        funext f
        have h2 := congrFun (powOp_mulVec_pure
          (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) ν)) y) f
        rw [show pureTensorMap A n y = fun f => ∏ j, y j (f j) from rfl, h2]
        simp only [hK, Pi.smul_apply, smul_eq_mul]
        rw [Finset.prod_mul_distrib, zpow_mul, ← Units.coe_prod, prod_zpow_eq_zpow_sum]
      rw [h1, ha, add_smul, one_smul, add_sub_cancel_left, smul_smul, map_mul, ← mul_assoc,
        inv_mul_cancel₀ hπ, one_mul, algebraMap_smul]
    rw [hz]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨y, fun j => ⟨l j, μ j, hlμ j⟩, rfl⟩)
  · rw [smul_smul, mul_inv_cancel₀ hπ, one_smul, add_sub_cancel]

omit [Fintype ι] in
/-- Exchanging the two factors in the row index of the identity matrix gives the flip. -/
theorem one_submatrix_swap_id :
    (1 : Matrix (ι × ι) (ι × ι) K).submatrix Prod.swap id = flipMatrix ι K := by
  ext p q
  simp only [flipMatrix, Matrix.submatrix_apply, Matrix.one_apply, id]
  exact if_congr ⟨fun h => by rw [← h, Prod.swap_swap], fun h => by rw [h, Prod.swap_swap]⟩
    rfl rfl

/-- Multiplication by the flip on the right exchanges the two factors in the column index. -/
theorem mul_flipMatrix (X : Matrix (ι × ι) (ι × ι) K) :
    X * flipMatrix ι K = X.submatrix id Prod.swap := by
  have h := Matrix.submatrix_mul_equiv X (1 : Matrix (ι × ι) (ι × ι) K) id (Equiv.refl _)
    Prod.swap
  rw [Matrix.mul_one] at h
  exact h

/-- Multiplication by the flip on the left exchanges the two factors in the row index. -/
theorem flipMatrix_mul (X : Matrix (ι × ι) (ι × ι) K) :
    flipMatrix ι K * X = X.submatrix Prod.swap id := by
  have h := Matrix.submatrix_mul_equiv (1 : Matrix (ι × ι) (ι × ι) K) X Prod.swap (Equiv.refl _)
    id
  rw [Matrix.one_mul] at h
  rw [← one_submatrix_swap_id]
  exact h

/-- **A combination of the weight projections** with coefficients that do not change when a
weight is moved by the root lattice is a diagonal matrix: on the block of the colour `μ` it is
the coefficient of `μ`.  The module is the sum of its weight spaces and is spanned by the
lattice of singular weight vectors `x μ`, each supported in the block of its colour. -/
theorem finsum_smul_weightProj_eq_diagonal (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {col : ι → I → ℤ}
    (hblock : ∀ u a b, col a ≠ col b → ρ u a b = 0) {x : (I → ℤ) → ι → K}
    (hxsupp : ∀ μ b, col b ≠ μ → x μ b = 0) (hxwt : ∀ μ, IsWeightVector C s ρ μ (x μ))
    (hspan : Submodule.span K (hwLattice C s ρ A x : Set (ι → K)) = ⊤)
    (ψ : (I → ℤ) → K) (hψ : ∀ μ β, ψ (μ - C.toWeight β) = ψ μ) :
    ∑ᶠ μ, ψ μ • weightProj C s ρ μ = Matrix.diagonal fun a => ψ (col a) := by
  have hfin := finite_setOf_weightProj_ne_zero hq hW
  have hG : Submodule.span K
      {y | ∃ (l : List (I × ℕ)) (μ : I → ℤ), y = (ρ (fMono C s l)).mulVec (x μ)} = ⊤ := by
    rw [← hspan, hwLattice, Submodule.span_span_of_tower]
  refine Matrix.toLin'.injective (LinearMap.ext_on hG ?_)
  rintro _ ⟨l, μ, rfl⟩
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
  have hg := fMono_mulVec_mem_weightVectors (hxwt μ) l
  have h1 : (∑ᶠ ν, ψ ν • weightProj C s ρ ν) =
      ∑ ν ∈ insert (μ - C.toWeight (listDeg l)) hfin.toFinset, ψ ν • weightProj C s ρ ν := by
    refine finsum_eq_sum_of_support_subset _ fun ν hν => ?_
    rw [Finset.coe_insert, Set.mem_insert_iff, Set.Finite.coe_toFinset]
    refine Or.inr fun h0 => hν ?_
    simp [h0]
  rw [h1, Matrix.sum_mulVec, Finset.sum_eq_single (μ - C.toWeight (listDeg l))]
  · rw [Matrix.smul_mulVec, weightProj_mulVec_of_mem hq hW hg, hψ]
    funext b
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hb : col b = μ
    · rw [hb]
    · rw [fMono_mulVec_apply_eq_zero hblock hxsupp l μ b hb, mul_zero, mul_zero]
  · intro ν _ hν
    rw [Matrix.smul_mulVec, weightProj_mulVec_of_mem_of_ne hq hW hg (Ne.symm hν), smul_zero]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h

/-- **The diagonal factor of the R-matrix** for coefficients `χ₀ μ ν` that do not change when
`μ` or `ν` is moved by the root lattice is a diagonal matrix: on the tensor product of the
blocks of the colours `μ` and `ν` it is `χ₀ μ ν`. -/
theorem kroneckerAlgEquiv_finsum_smul_weightProj_tmul_weightProj
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {col : ι → I → ℤ}
    (hblock : ∀ u a b, col a ≠ col b → ρ u a b = 0) {x : (I → ℤ) → ι → K}
    (hxsupp : ∀ μ b, col b ≠ μ → x μ b = 0) (hxwt : ∀ μ, IsWeightVector C s ρ μ (x μ))
    (hspan : Submodule.span K (hwLattice C s ρ A x : Set (ι → K)) = ⊤)
    (χ₀ : (I → ℤ) → (I → ℤ) → K) (hχ₀l : ∀ μ ν β, χ₀ (μ - C.toWeight β) ν = χ₀ μ ν)
    (hχ₀r : ∀ μ ν β, χ₀ μ (ν - C.toWeight β) = χ₀ μ ν) :
    Matrix.kroneckerAlgEquiv ι ι K (∑ᶠ y : (I → ℤ) × (I → ℤ),
        χ₀ y.1 y.2 • (weightProj C s ρ y.1 ⊗ₜ[K] weightProj C s ρ y.2)) =
      Matrix.diagonal fun p : ι × ι => χ₀ (col p.1) (col p.2) := by
  have hfin := finite_setOf_weightProj_ne_zero hq hW
  -- the entries of a combination of the projections
  have hent : ∀ ψ : (I → ℤ) → K, (∀ μ β, ψ (μ - C.toWeight β) = ψ μ) → ∀ a a' : ι,
      ∑ μ ∈ hfin.toFinset, ψ μ * weightProj C s ρ μ a a' = if a = a' then ψ (col a) else 0 := by
    intro ψ hψ a a'
    have h1 := finsum_smul_weightProj_eq_diagonal (A := A) hq hW hblock hxsupp hxwt hspan ψ hψ
    have h2 : (∑ᶠ μ, ψ μ • weightProj C s ρ μ) =
        ∑ μ ∈ hfin.toFinset, ψ μ • weightProj C s ρ μ := by
      refine finsum_eq_sum_of_support_subset _ fun ν hν => ?_
      rw [Set.Finite.coe_toFinset]
      refine fun h0 => hν ?_
      simp [h0]
    rw [h2] at h1
    have h3 := congrFun (congrFun h1 a) a'
    rw [Matrix.sum_apply, Matrix.diagonal_apply] at h3
    simpa only [Matrix.smul_apply, smul_eq_mul] using h3
  rw [finsum_smul_proj_tmul_proj_eq_sum χ₀ (weightProj C s ρ) hfin, Finset.sum_product, map_sum]
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.sum_apply]
  have h4 : ∀ μ ∈ hfin.toFinset,
      (Matrix.kroneckerAlgEquiv ι ι K (∑ ν ∈ hfin.toFinset,
        χ₀ (μ, ν).1 (μ, ν).2 • (weightProj C s ρ (μ, ν).1 ⊗ₜ[K] weightProj C s ρ (μ, ν).2)))
          (a, b) (a', b') =
        weightProj C s ρ μ a a' * if b = b' then χ₀ μ (col b) else 0 := by
    intro μ _
    rw [map_sum, Matrix.sum_apply, ← hent (fun ν => χ₀ μ ν) (fun ν β => hχ₀r μ ν β) b b',
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_smul, Matrix.smul_apply, smul_eq_mul]
    change χ₀ μ ν * (weightProj C s ρ μ a a' * weightProj C s ρ ν b b') = _
    ring
  rw [Finset.sum_congr rfl h4, Matrix.diagonal_apply]
  by_cases hb : b = b'
  · subst hb
    simp only [if_true]
    have h5 := hent (fun μ => χ₀ μ (col b)) (fun μ β => hχ₀l μ (col b) β) a a'
    simp only [mul_comm (weightProj C s ρ _ a a')]
    rw [h5]
    by_cases ha : a = a'
    · subst ha
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg ha, if_neg fun h => ha (Prod.ext_iff.1 h).1]
  · simp only [if_neg hb, mul_zero, Finset.sum_const_zero]
    rw [if_neg fun h => hb (Prod.ext_iff.1 h).2]

/-- **The braiding is congruent to a signed flip** on the tensor square of the lattice, and so
is its inverse: if the scalars `s ^ (D (μ, ν))` are congruent modulo `π` to scalars `χ₀ μ ν` with
square `1`, and all powers of `v = s ^ D` are congruent to `1`, then the braiding is congruent
to `D₀ * flip`, where `D₀` is the diagonal factor of the R-matrix with the coefficients `χ₀`.
Here `v` is not a root of unity, the module is the sum of its weight spaces, and the braiding is
the one along a reduced word of the longest element of the Weyl group. -/
theorem congruentMod_braiding_of_diagonal (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {π : A}
    {χ₀ : (I → ℤ) → (I → ℤ) → K} (hχ₀ : ∀ μ ν, χ₀ μ ν ∈ (algebraMap A K).range)
    (hχ₀sq : ∀ μ ν, χ₀ μ ν * χ₀ μ ν = 1)
    (hχ : ∀ μ ν, ∃ a : A,
      ((s ^ C.scaledWeightForm μ ν : Kˣ) : K) = χ₀ μ ν + algebraMap A K (π * a))
    (hs : ∀ e : ℤ, ∃ a : A, ((s ^ (C.index * e) : Kˣ) : K) = 1 + algebraMap A K (π * a))
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {x : (I → ℤ) → ι → K}
    (hxwt : ∀ μ, IsWeightVector C s ρ μ (x μ)) (hxsing : ∀ μ, IsSingular C s ρ (x μ))
    {w : List I} (hw : C.IsLongestWord w) {D₀ : Matrix (ι × ι) (ι × ι) K}
    (hD₀ : Matrix.kroneckerAlgEquiv ι ι K (∑ᶠ y : (I → ℤ) × (I → ℤ),
      χ₀ y.1 y.2 • (weightProj C s ρ y.1 ⊗ₜ[K] weightProj C s ρ y.2)) = D₀) :
    Preserves (tmul (hwLattice C s ρ A x) (hwLattice C s ρ A x)) (D₀ * flipMatrix ι K) ∧
      Preserves (tmul (hwLattice C s ρ A x) (hwLattice C s ρ A x)) (D₀ * flipMatrix ι K)⁻¹ ∧
      CongruentMod (tmul (hwLattice C s ρ A x) (hwLattice C s ρ A x)) (algebraMap A K π)
        (braiding C s ρ ρ w) (D₀ * flipMatrix ι K) ∧
      CongruentMod (tmul (hwLattice C s ρ A x) (hwLattice C s ρ A x)) (algebraMap A K π)
        (braiding C s ρ ρ w)⁻¹ (D₀ * flipMatrix ι K)⁻¹ := by
  set M := hwLattice C s ρ A x with hM
  have hA : ∀ μ ν, ((s ^ C.scaledWeightForm μ ν : Kˣ) : K) ∈ (algebraMap A K).range :=
    fun μ ν => by
      obtain ⟨a, ha⟩ := hχ μ ν
      rw [ha]
      exact Subring.add_mem _ (hχ₀ μ ν) ⟨π * a, rfl⟩
  have hv1 : ∀ i, ((((s ^ C.index) ^ C.d i : Kˣ)) : K) ∈ (algebraMap A K).range := fun i => by
    have h := zpow_pow_d_mem hA i 1
    rwa [zpow_one] at h
  have hv2 : ∀ i, (((((s ^ C.index) ^ C.d i)⁻¹ : Kˣ)) : K) ∈ (algebraMap A K).range := fun i => by
    have h := zpow_pow_d_mem hA i (-1)
    rwa [zpow_neg_one] at h
  obtain ⟨N, hN⟩ := exists_dividedPower_eq_zero (ρ := ρ) hq hW
  have hS : ∀ a ∈ (algebraMap A K).range, ∀ T ∈ stabilizer M, a • T ∈ stabilizer M :=
    fun a ha T hT => Preserves.smul_of_mem hT ha
  set S₂ : Subring (TensorProduct K (Matrix ι ι K) (Matrix ι ι K)) :=
    (stabilizer (tmul M M)).comap
      ((Matrix.kroneckerAlgEquiv ι ι K : TensorProduct K (Matrix ι ι K) (Matrix ι ι K) ≃ₐ[K]
          Matrix (ι × ι) (ι × ι) K) :
        TensorProduct K (Matrix ι ι K) (Matrix ι ι K) →+* Matrix (ι × ι) (ι × ι) K) with hS₂def
  have hS₂ : ∀ a ∈ (algebraMap A K).range, ∀ z ∈ S₂, a • z ∈ S₂ := by
    intro a ha z hz
    rw [hS₂def, Subring.mem_comap] at hz ⊢
    have e : ((Matrix.kroneckerAlgEquiv ι ι K : TensorProduct K (Matrix ι ι K) (Matrix ι ι K) ≃ₐ[K]
          Matrix (ι × ι) (ι × ι) K) :
        TensorProduct K (Matrix ι ι K) (Matrix ι ι K) →+* Matrix (ι × ι) (ι × ι) K) (a • z) =
        a • Matrix.kroneckerAlgEquiv ι ι K z :=
      map_smul (Matrix.kroneckerAlgEquiv ι ι K) a z
    rw [e]
    exact Preserves.smul_of_mem hz ha
  have htmul : ∀ T ∈ stabilizer M, ∀ T' ∈ stabilizer M, T ⊗ₜ[K] T' ∈ S₂ := by
    intro T hT T' hT'
    rw [hS₂def, Subring.mem_comap]
    exact Preserves.kronecker hT hT'
  have he : ∀ i t, eDiv C s ρ i t ∈ stabilizer M := fun i t => preserves_eDiv hq hA hxwt hxsing i t
  have hf : ∀ i t, fDiv C s ρ i t ∈ stabilizer M := fun i t => preserves_fDiv x i t
  have hP : ∀ μ, weightProj C s ρ μ ∈ stabilizer M := fun μ => preserves_weightProj hq hW hxwt μ
  have he0 : ∀ i, eDiv C s ρ i 0 = 1 := fun i => by rw [eDiv, dividedPower_zero, map_one]
  have hf0 : ∀ i, fDiv C s ρ i 0 = 1 := fun i => by rw [fDiv, dividedPower_zero, map_one]
  obtain ⟨hR, R', hR', h1, -⟩ := rMatrix_mem_and_exists_inverse (k := K) (B := Matrix ι ι K)
    (algebraMap A K).range (stabilizer M) S₂ hS hS₂ htmul
    (fun μ ν => ((s ^ C.scaledWeightForm μ ν : Kˣ) : K))
    (fun μ ν => ((s ^ C.scaledWeightForm (-μ) ν : Kˣ) : K))
    (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
    hA (fun μ ν => hA (-μ) ν)
    (fun μ ν => by
      rw [CartanDatum.scaledWeightForm_neg_left, ← Units.val_mul, ← zpow_add, add_neg_cancel,
        zpow_zero, Units.val_one])
    hv1 hv2 he hf hP (weightProj_mul_self hq hW)
    (fun μ ν h => weightProj_mul_of_ne hq hW h) (finite_setOf_weightProj_ne_zero hq hW)
    (finsum_weightProj hq hW) he0 hf0
    (fun i t u => by
      rw [eDiv, eDiv, eDiv, ← map_mul, dividedPower_mul_dividedPower _ _
        (KBinomial.qFactorial_ne_zero (pow_d_pow_ne_one hq i) _), map_smul])
    ⟨N, fun i t ht => (hN i t ht).1⟩
    (fun i => (braidElt_mul_braidElt_inv_matrix hq hW i).1)
    (fun i => (braidElt_mul_braidElt_inv_matrix hq hW i).2) w
  obtain ⟨Q, hQ, hRQ⟩ := rMatrix_eq_add_smul (k := K) (B := Matrix ι ι K)
    (algebraMap A K).range (stabilizer M) S₂ hS hS₂ htmul (algebraMap A K π)
    (fun μ ν => ((s ^ C.scaledWeightForm μ ν : Kˣ) : K)) χ₀
    (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ) hχ₀
    (fun μ ν => by
      obtain ⟨a, ha⟩ := hχ μ ν
      exact ⟨algebraMap A K a, ⟨a, rfl⟩, by rw [ha, map_mul]⟩)
    hv1 hv2
    (fun i => by
      obtain ⟨a, ha⟩ := hs ((C.d i : ℤ) * (-2))
      refine ⟨algebraMap A K (-a), ⟨-a, rfl⟩, ?_⟩
      rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, ha, map_neg, map_mul]
      ring)
    he hf hP (finite_setOf_weightProj_ne_zero hq hW) he0 hf0
    ⟨N, fun i t ht => (hN i t ht).1⟩
    (fun i => (braidElt_mul_braidElt_inv_matrix hq hW i).1)
    (fun i => (braidElt_mul_braidElt_inv_matrix hq hW i).2) w
  -- the diagonal factor
  set T₀ : TensorProduct K (Matrix ι ι K) (Matrix ι ι K) := ∑ᶠ y : (I → ℤ) × (I → ℤ),
    χ₀ y.1 y.2 • (weightProj C s ρ y.1 ⊗ₜ[K] weightProj C s ρ y.2) with hT₀
  have hT₀S : T₀ ∈ S₂ :=
    finsum_smul_proj_tmul_proj_mem (algebraMap A K).range (stabilizer M) S₂ hS₂ htmul χ₀
      (weightProj C s ρ) hχ₀ hP
  have hT₀sq : T₀ * T₀ = 1 :=
    finsum_smul_proj_tmul_proj_mul χ₀ χ₀ (weightProj C s ρ) hχ₀sq (weightProj_mul_self hq hW)
      (fun μ ν h => weightProj_mul_of_ne hq hW h) (finite_setOf_weightProj_ne_zero hq hW)
      (finsum_weightProj hq hW)
  have hD₀sq : D₀ * D₀ = 1 := by rw [← hD₀, ← map_mul, hT₀sq, map_one]
  rw [hS₂def, Subring.mem_comap] at hR' hQ hT₀S
  have hD₀p : Preserves (tmul M M) D₀ := by
    rw [← hD₀]
    exact hT₀S
  have hinv₀ : (D₀ * flipMatrix ι K)⁻¹ = flipMatrix ι K * D₀ :=
    Matrix.inv_eq_right_inv (by
      rw [mul_assoc, ← mul_assoc (flipMatrix ι K), flipMatrix_mul_self, one_mul, hD₀sq])
  have hb : braiding C s ρ ρ w = (Matrix.kroneckerAlgEquiv ι ι K
      (rMatrixFormula (fun μ ν => ((s ^ C.scaledWeightForm μ ν : Kˣ) : K))
        (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
        (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ) w)).submatrix id Prod.swap := by
    exact braiding_of_isLongestWord hw
  have hinv : (braiding C s ρ ρ w)⁻¹ =
      (Matrix.kroneckerAlgEquiv ι ι K R').submatrix Prod.swap id := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hb]
    have h2 := Matrix.submatrix_mul_equiv (Matrix.kroneckerAlgEquiv ι ι K
      (rMatrixFormula (fun μ ν => ((s ^ C.scaledWeightForm μ ν : Kˣ) : K))
        (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
        (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ) w))
      (Matrix.kroneckerAlgEquiv ι ι K R') id (Equiv.prodComm ι ι) id
    rw [Equiv.coe_prodComm] at h2
    rw [h2, ← map_mul, h1, map_one, Matrix.submatrix_id_id]
  -- the inverse is congruent to the diagonal factor as well
  have hR'Q : R' = T₀ + algebraMap A K π • (-(T₀ * Q * R')) := by
    have h3 : T₀ * ((T₀ + algebraMap A K π • Q) * R') = T₀ := by rw [← hRQ, h1, mul_one]
    rw [add_mul, mul_add, ← mul_assoc, hT₀sq, one_mul, smul_mul_assoc, mul_smul_comm,
      ← mul_assoc] at h3
    rw [smul_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, h3]
  refine ⟨hD₀p.mul preserves_flipMatrix, ?_,
    ⟨(Matrix.kroneckerAlgEquiv ι ι K Q).submatrix id Prod.swap,
      Preserves.submatrix_swap hQ, ?_⟩,
    ⟨(Matrix.kroneckerAlgEquiv ι ι K (-(T₀ * Q * R'))).submatrix Prod.swap id,
      Preserves.swap_submatrix ?_, ?_⟩⟩
  · rw [hinv₀]
    exact preserves_flipMatrix.mul hD₀p
  · rw [hb, hRQ, map_add, map_smul, hD₀, mul_flipMatrix]
    rfl
  · rw [map_neg, map_mul, map_mul]
    exact ((hT₀S.mul hQ).mul hR').neg
  · rw [hinv, hinv₀, flipMatrix_mul]
    conv_lhs => rw [hR'Q]
    rw [map_add, map_smul, hD₀]
    rfl

/-- **The braiding is congruent to the flip** on the tensor square of the lattice, and so is
its inverse, modulo an element `π` of the ring modulo which all powers of `s` are `1`.  Here `v`
is not a root of unity, the module is the sum of its weight spaces, and the braiding is the one
along a reduced word of the longest element of the Weyl group. -/
theorem congruentMod_braiding (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {π : A}
    (hs : ∀ e : ℤ, ∃ a : A, ((s ^ e : Kˣ) : K) = 1 + algebraMap A K (π * a))
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {x : (I → ℤ) → ι → K}
    (hxwt : ∀ μ, IsWeightVector C s ρ μ (x μ)) (hxsing : ∀ μ, IsSingular C s ρ (x μ))
    {w : List I} (hw : C.IsLongestWord w) :
    CongruentMod (tmul (hwLattice C s ρ A x) (hwLattice C s ρ A x)) (algebraMap A K π)
        (braiding C s ρ ρ w) (flipMatrix ι K) ∧
      CongruentMod (tmul (hwLattice C s ρ A x) (hwLattice C s ρ A x)) (algebraMap A K π)
        (braiding C s ρ ρ w)⁻¹ (flipMatrix ι K) := by
  obtain ⟨-, -, h1, h2⟩ := congruentMod_braiding_of_diagonal (A := A) hq (π := π)
    (χ₀ := fun _ _ => 1) (fun _ _ => Subring.one_mem _) (fun _ _ => one_mul 1) (fun μ ν => hs _)
    (fun e => hs _) hW hxwt hxsing hw (D₀ := 1) (by
      rw [finsum_proj_tmul_proj _ (finite_setOf_weightProj_ne_zero hq hW) (finsum_weightProj hq hW),
        map_one])
  rw [one_mul] at h1 h2
  rw [flipMatrix_inv] at h2
  exact ⟨h1, h2⟩

/-- **The limit of the state sum at a parameter of square one.**  Let `ρ` be a sum of simple
highest weight modules of the quantum group of a Cartan datum of finite type, at a parameter
that is not a root of unity, and let `A` be an integrally closed domain inside the field with an
element `π ≠ 0` modulo which every power of `v = s ^ D` is `1` and the scalars `s ^ (D (μ, ν))`
are scalars `χ₀ μ ν` with square `1` that do not change when `μ` or `ν` is moved by the root
lattice.  Then the state sum of a braid word, for the braiding of `ρ` along a reduced word of the
longest element of the Weyl group and colours with coefficients in `A`, is congruent modulo `π`
to the state sum of the flip `x ⊗ y ↦ y ⊗ x` multiplied by `χ₀ μ ν` on the tensor product of the
blocks of the colours `μ` and `ν`. -/
theorem braidValue_eq_sum_add [IsDomain A] [IsIntegrallyClosed A]
    (hinj : Function.Injective (algebraMap A K))
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {π : A} (hπ : algebraMap A K π ≠ 0)
    {χ₀ : (I → ℤ) → (I → ℤ) → K} (hχ₀ : ∀ μ ν, χ₀ μ ν ∈ (algebraMap A K).range)
    (hχ₀sq : ∀ μ ν, χ₀ μ ν * χ₀ μ ν = 1)
    (hχ₀l : ∀ μ ν β, χ₀ (μ - C.toWeight β) ν = χ₀ μ ν)
    (hχ₀r : ∀ μ ν β, χ₀ μ (ν - C.toWeight β) = χ₀ μ ν)
    (hχ : ∀ μ ν, ∃ a : A,
      ((s ^ C.scaledWeightForm μ ν : Kˣ) : K) = χ₀ μ ν + algebraMap A K (π * a))
    (hs : ∀ e : ℤ, ∃ a : A, ((s ^ (C.index * e) : Kˣ) : K) = 1 + algebraMap A K (π * a))
    {col : ι → I → ℤ} (hρ : IsLinkValue.IsHighestWeightSum C s ρ col)
    {w₀ : List I} (hw₀ : C.IsLongestWord w₀) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (ω : ReshetikhinTuraev.Component w → (I → ℤ) → K)
    (hω : ∀ k μ, ω k μ ∈ (algebraMap A K).range) :
    ∃ a : A, braidValue C s ρ col (braiding C s ρ ρ w₀) w ω =
      ∑ f : Fin n → ι,
        (∏ j : Fin n,
          if ∀ i : Fin j.val, ReshetikhinTuraev.Component.mk w (Fin.castLE j.isLt.le i) ≠
              ReshetikhinTuraev.Component.mk w j then
            ω (ReshetikhinTuraev.Component.mk w j) (col (f j))
          else 1) *
        wordOp (Matrix.diagonal (fun p : ι × ι => χ₀ (col p.1) (col p.2)) * flipMatrix ι K)
          w f f + algebraMap A K (π * a) := by
  classical
  have hC : C.IsFiniteType := CartanDatum.IsLongestWord.isFiniteType C hw₀
  obtain ⟨hblock, hρ⟩ := hρ
  have hhw := fun a => (hρ a).1
  have hsimple := fun a => (hρ a).2
  have hA : ∀ μ ν, ((s ^ C.scaledWeightForm μ ν : Kˣ) : K) ∈ (algebraMap A K).range :=
    fun μ ν => by
      obtain ⟨a, ha⟩ := hχ μ ν
      rw [ha]
      exact Subring.add_mem _ (hχ₀ μ ν) ⟨π * a, rfl⟩
  -- one highest weight vector for each colour
  choose z hz0 hzsupp hzwt hzsing using hhw
  set x : (I → ℤ) → ι → K := fun μ =>
    if h : ∃ a, col a = μ then z (Classical.choose h) else 0 with hxdef
  have hxpos : ∀ (μ : I → ℤ) (h : ∃ a, col a = μ), x μ = z (Classical.choose h) := fun μ h => by
    rw [hxdef]
    exact dif_pos h
  have hxneg : ∀ μ : I → ℤ, (¬ ∃ a, col a = μ) → x μ = 0 := fun μ h => by
    rw [hxdef]
    exact dif_neg h
  have hxsupp : ∀ μ b, col b ≠ μ → x μ b = 0 := by
    intro μ b hb
    by_cases h : ∃ a, col a = μ
    · rw [hxpos μ h]
      exact hzsupp _ b (by rw [Classical.choose_spec h]; exact hb)
    · rw [hxneg μ h]
      rfl
  have hxwt : ∀ μ, IsWeightVector C s ρ μ (x μ) := by
    intro μ
    by_cases h : ∃ a, col a = μ
    · rw [hxpos μ h]
      have h1 := hzwt (Classical.choose h)
      rwa [Classical.choose_spec h] at h1
    · rw [hxneg μ h]
      exact (weightVectors C s ρ μ).zero_mem
  have hxsing : ∀ μ, IsSingular C s ρ (x μ) := by
    intro μ
    by_cases h : ∃ a, col a = μ
    · rw [hxpos μ h]
      exact hzsing _
    · rw [hxneg μ h]
      exact fun i => Matrix.mulVec_zero _
  have hxne : ∀ a, x (col a) ≠ 0 := fun a => by
    rw [hxpos (col a) ⟨a, rfl⟩]
    exact hz0 _
  have hcyc : ∀ a (y : ι → K), (∀ b, col b ≠ col a → y b = 0) →
      ∃ u, (ρ u).mulVec (x (col a)) = y :=
    fun a y hy => hsimple a (x (col a)) (hxne a) (hxsupp (col a)) y hy
  have hsimple' : ∀ a (y : ι → K), y ≠ 0 → (∀ b, col b ≠ col a → y b = 0) →
      ∃ u, (ρ u).mulVec y = x (col a) :=
    fun a y hy0 hy => hsimple a y hy0 hy (x (col a)) (hxsupp (col a))
  have hxfin : {μ | x μ ≠ 0}.Finite :=
    (Set.finite_range col).subset fun μ hμ => by
      by_contra h
      exact hμ (hxneg μ h)
  -- the lattice and its properties
  have hW := iSup_weightVectors_eq_top hq hA hxwt hxsing hcyc
  have hspan := span_hwLattice_eq_top hq hA hxwt hxsing hcyc
  have hfg : (hwLattice C s ρ A x).FG := hwLattice_fg hC hq hxwt hxfin
  obtain ⟨h, h', hh, hd⟩ := exists_descent_hwLattice hinj hC hq hA hW hblock hxsupp hxwt hxsing
    hxne hsimple' hspan
  have hπr : algebraMap A K π ∈ (algebraMap A K).range := ⟨π, rfl⟩
  obtain ⟨hX₀, hX₀', hc, hc'⟩ := congruentMod_braiding_of_diagonal (A := A) hq hχ₀ hχ₀sq hχ hs hW
    hxwt hxsing hw₀ (kroneckerAlgEquiv_finsum_smul_weightProj_tmul_weightProj (A := A) hq hW
      hblock hxsupp hxwt hspan χ₀ hχ₀l hχ₀r)
  have hflip : Preserves (tpow (hwLattice C s ρ A x) n)
      (wordOp (Matrix.diagonal (fun p : ι × ι => χ₀ (col p.1) (col p.2)) * flipMatrix ι K) w) :=
    preserves_wordOp hX₀ hX₀' w
  -- the state sum is a trace
  let d : Fin n → ι → K := fun j a =>
    if ∀ i : Fin j.val, ReshetikhinTuraev.Component.mk w (Fin.castLE j.isLt.le i) ≠
        ReshetikhinTuraev.Component.mk w j then
      ω (ReshetikhinTuraev.Component.mk w j) (col a)
    else 1
  have hdj : ∀ j, Preserves (hwLattice C s ρ A x) (Matrix.diagonal (d j)) := by
    intro j
    by_cases hj : ∀ i : Fin j.val, ReshetikhinTuraev.Component.mk w (Fin.castLE j.isLt.le i) ≠
        ReshetikhinTuraev.Component.mk w j
    · have e : d j = fun a => ω (ReshetikhinTuraev.Component.mk w j) (col a) :=
        funext fun a => if_pos hj
      rw [e]
      exact preserves_diagonal_comp hblock hxsupp _ fun μ => hω _ μ
    · have e : d j = fun a => (fun _ : I → ℤ => (1 : K)) (col a) := funext fun a => if_neg hj
      rw [e]
      exact preserves_diagonal_comp hblock hxsupp (fun _ => 1) fun _ => Subring.one_mem _
  have htr : ∀ X : Matrix (Fin n → ι) (Fin n → ι) K,
      ∑ f : Fin n → ι, (∏ j : Fin n, d j (f j)) * X f f =
        (Matrix.diagonal (fun f : Fin n → ι => ∏ j : Fin n, d j (f j)) * X).trace := by
    intro X
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul]
  have hcong : CongruentMod (tpow (hwLattice C s ρ A x) n) (algebraMap A K π)
      (Matrix.diagonal (fun f : Fin n → ι => ∏ j : Fin n, d j (f j)) *
        (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) *
          wordOp (braiding C s ρ ρ w₀) w))
      (Matrix.diagonal (fun f : Fin n → ι => ∏ j : Fin n, d j (f j)) *
        (1 * wordOp (Matrix.diagonal (fun p : ι × ι => χ₀ (col p.1) (col p.2)) *
          flipMatrix ι K) w)) :=
    CongruentMod.mul hπr (CongruentMod.refl _)
      (CongruentMod.mul hπr (congruentMod_powOp_K hπ hs hxwt _ n)
        (CongruentMod.wordOp hπr hc hc' hX₀ hX₀' w) preserves_one hflip)
      (preserves_diagonal_prod d hdj) (preserves_one.mul hflip)
  obtain ⟨Q, hQ, hQtr⟩ := hcong.exists_trace
  obtain ⟨a, ha⟩ := Matrix.trace_mem_range_of_lattice_of_descent hinj
    (tpow (hwLattice C s ρ A x) n) (tpow_fg hfg n) (span_tpow_eq_top hspan n) (powOp h)
    (powOp h') (by rw [powOp_mul, hh, powOp_one]) (tpow_descent hinj h hd n) Q hQ
  refine ⟨a, ?_⟩
  have h1 : braidValue C s ρ col (braiding C s ρ ρ w₀) w ω =
      ∑ f : Fin n → ι, (∏ j : Fin n, d j (f j)) *
        (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) *
          wordOp (braiding C s ρ ρ w₀) w : Matrix (Fin n → ι) (Fin n → ι) K) f f := rfl
  rw [h1, htr, hQtr, ← htr, one_mul, ← ha, map_mul]

/-- **The classical limit of the state sum.**  Let `ρ` be a sum of simple highest weight modules
of the quantum group of a Cartan datum of finite type, at a parameter that is not a root of
unity, and let `A` be an integrally closed domain inside the field with an element `π ≠ 0`
modulo which every power of `s` is `1`.  Then the state sum of a braid word, for the braiding of
`ρ` along a reduced word of the longest element of the Weyl group and colours with coefficients
in `A`, is congruent modulo `π` to the product over the components `k` of the closure of the
sums `∑ b, ω k (col b)`: for the colour `V_μ` on the component `k` this sum is the dimension of
`V_μ`. -/
theorem braidValue_eq_prod_add [IsDomain A] [IsIntegrallyClosed A]
    (hinj : Function.Injective (algebraMap A K))
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {π : A} (hπ : algebraMap A K π ≠ 0)
    (hs : ∀ e : ℤ, ∃ a : A, ((s ^ e : Kˣ) : K) = 1 + algebraMap A K (π * a))
    {col : ι → I → ℤ} (hρ : IsLinkValue.IsHighestWeightSum C s ρ col)
    {w₀ : List I} (hw₀ : C.IsLongestWord w₀) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (ω : ReshetikhinTuraev.Component w → (I → ℤ) → K)
    (hω : ∀ k μ, ω k μ ∈ (algebraMap A K).range) :
    ∃ a : A, braidValue C s ρ col (braiding C s ρ ρ w₀) w ω =
      ∏ k : ReshetikhinTuraev.Component w, ∑ b : ι, ω k (col b) + algebraMap A K (π * a) := by
  obtain ⟨a, ha⟩ := braidValue_eq_sum_add hinj hq hπ (χ₀ := fun _ _ => 1)
    (fun _ _ => Subring.one_mem _) (fun _ _ => one_mul 1) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun μ ν => hs _) (fun e => hs _) hρ hw₀ w ω hω
  refine ⟨a, ?_⟩
  rw [ha, Matrix.diagonal_one, one_mul]
  exact congrArg (· + _) (sum_prod_mul_wordOp_flipMatrix col w ω)

end QuantumGroup
