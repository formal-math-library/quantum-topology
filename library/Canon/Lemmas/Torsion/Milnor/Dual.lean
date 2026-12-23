/-
The torsion of the dual of a complex of real matrices.
-/
import Canon.Lemmas.SpineCalculus.Torsion.Homology
import Canon.Lemmas.Torsion.Milnor.Determinants

/-!
# The torsion of the dual complex

Let `D` be the coboundary matrices of a complex of real coordinate spaces and let the columns of
`Z` be harmonic cocycles whose classes are a basis of the cohomology.  The transposed matrices are
the boundaries of a chain complex.

## Main results

* `Torsion.exists_dual_homology_basis`: the homology of the transposed complex has a basis dual to
  the classes of `Z`, and in this basis its torsion is the inverse of the product of Ray and
  Singer, up to sign.
* `Torsion.prod_raySingerFactor_eq_mul`: a map of complexes that carries the classes of `Z` to those
  of `Z'` changes the product of Ray and Singer by the torsion of its cone.
-/

open Matrix CategoryTheory

namespace Torsion

/-- The transposed boundary of the dual of an adapted basis: the functionals dual to the
coboundaries go to those dual to the vectors they come from, the functionals dual to the cocycles
go to zero. -/
theorem transpose_mulVec_dual {p n α β κ₀ κ₁ γ : Type*} [Fintype p] [Fintype n] [Fintype α]
    [Fintype β] [Fintype κ₀] [Fintype κ₁] [Fintype γ] [DecidableEq p] [DecidableEq n]
    [DecidableEq α] [DecidableEq β] [DecidableEq κ₀] [DecidableEq κ₁] [DecidableEq γ]
    {A : Matrix p n ℝ} {E : Matrix n α ℝ} {Z₀ : Matrix n κ₀ ℝ} {b : Matrix n β ℝ}
    {Z₁ : Matrix p κ₁ ℝ} {w : Matrix p γ ℝ} {X₀ : Matrix ((α ⊕ κ₀) ⊕ β) n ℝ}
    {X₁ : Matrix ((β ⊕ κ₁) ⊕ γ) p ℝ} (hE : A * E = 0) (hZ : A * Z₀ = 0)
    (h₀ : fromCols (fromCols E Z₀) b * X₀ = 1) (h₁ : X₁ * fromCols (fromCols (A * b) Z₁) w = 1) :
    (∀ j, Aᵀ *ᵥ X₁ (Sum.inl (Sum.inl j)) = X₀ (Sum.inr j)) ∧
      ∀ j, Aᵀ *ᵥ X₁ (Sum.inl (Sum.inr j)) = 0 := by
  have hcol : ∀ a j, (X₁ * (A * b)) a j = if a = Sum.inl (Sum.inl j) then 1 else 0 := fun a j => by
    rw [← one_apply, ← h₁]
    rfl
  have h2 : X₁ * A = fromCols (fromCols 0 0) (X₁ * (A * b)) * X₀ := by
    have h3 : A * fromCols (fromCols E Z₀) b = fromCols (fromCols 0 0) (A * b) := by
      rw [mul_fromCols, mul_fromCols, hE, hZ]
    have h4 : X₁ * fromCols (fromCols (0 : Matrix p α ℝ) (0 : Matrix p κ₀ ℝ)) (A * b) =
        fromCols (fromCols 0 0) (X₁ * (A * b)) := by
      rw [mul_fromCols, mul_fromCols, Matrix.mul_zero, Matrix.mul_zero]
    rw [← h4, ← h3, ← Matrix.mul_assoc, Matrix.mul_assoc, h₀, Matrix.mul_one]
  have h5 : ∀ a i, (Aᵀ *ᵥ X₁ a) i =
      ∑ j, (if a = Sum.inl (Sum.inl j) then 1 else 0) * X₀ (Sum.inr j) i := fun a i => by
    rw [mulVec_transpose, show (X₁ a ᵥ* A) i = (X₁ * A) a i from rfl, h2, mul_apply,
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [hcol]
  refine ⟨fun j => funext fun i => ?_, fun j => funext fun i => ?_⟩ <;> rw [h5] <;> simp

variable {ι : ℕ → Type} [∀ q, Fintype (ι q)] [∀ q, DecidableEq (ι q)] {k : ℕ → ℕ}
  {D : ∀ p q, Matrix (ι p) (ι q) ℝ} {Z : ∀ q, Matrix (ι q) (Fin (k q)) ℝ}

section Cycles

variable (hM : ∀ n, (D (n + 1) n)ᵀ * (D (n + 1 + 1) (n + 1))ᵀ = 0)

/-- The coordinates of a cycle of the transposed complex. -/
noncomputable def dualCycle (i : ℕ) :
    (matrixComplex (fun n => (D (n + 1) n)ᵀ) hM).cycles i →ₗ[ℝ] (ι i → ℝ) :=
  ((matrixComplex _ hM).iCycles i).hom

omit [∀ q, DecidableEq (ι q)] in
/-- A cycle of the transposed complex is orthogonal to the coboundaries. -/
theorem transpose_mulVec_dualCycle (h0 : D 0 0 = 0) (i : ℕ)
    (y : (matrixComplex (fun n => (D (n + 1) n)ᵀ) hM).cycles i) :
    (D i (i - 1))ᵀ *ᵥ dualCycle hM i y = 0 := by
  cases i with
  | zero => rw [show D 0 (0 - 1) = 0 from h0, transpose_zero, zero_mulVec]
  | succ i => exact (matrixComplex_d_apply _ hM i _).symm.trans (d_iCycles_apply _ (i + 1) i y)

omit [∀ q, DecidableEq (ι q)] in
/-- A vector orthogonal to the coboundaries is a cycle of the transposed complex. -/
theorem exists_dualCycle_eq (i : ℕ) (x : ι i → ℝ) (hx : (D i (i - 1))ᵀ *ᵥ x = 0) :
    ∃ y, dualCycle hM i y = x := by
  cases i with
  | zero => exact exists_cycle_zero (matrixComplex _ hM) x
  | succ i =>
    exact exists_cycle_of_d_eq_zero (matrixComplex _ hM) i x
      ((matrixComplex_d_apply _ hM i x).trans hx)

omit [∀ q, DecidableEq (ι q)] in
/-- A cycle of the transposed complex has the class zero exactly when it is in the image of the
transposed coboundary. -/
theorem homologyπ_eq_zero_iff_dualCycle (i : ℕ)
    (y : (matrixComplex (fun n => (D (n + 1) n)ᵀ) hM).cycles i) :
    ((matrixComplex _ hM).homologyπ i).hom y = 0 ↔
      ∃ w, (D (i + 1) i)ᵀ *ᵥ w = dualCycle hM i y := by
  rw [homologyπ_eq_zero_iff]
  exact ⟨fun ⟨w, hw⟩ => ⟨w, (matrixComplex_d_apply _ hM i w).symm.trans hw⟩,
    fun ⟨w, hw⟩ => ⟨w, (matrixComplex_d_apply _ hM i w).trans hw⟩⟩

end Cycles

/-- The sum of the three parts of an adapted basis, in another order. -/
def adaptedOrder (a b c : ℕ) : Fin (c + b + a) ≃ (Fin a ⊕ Fin b) ⊕ Fin c :=
  finSumFinEquiv.symm.trans <| (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans <|
    (Equiv.sumComm _ _).trans <| (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
      (Equiv.sumAssoc _ _ _).symm

/-- **The dual complex.**  The homology of the transposed complex has a basis dual to the classes
of the harmonic cocycles `Z`, and in this basis its torsion is the inverse of the product of Ray
and Singer, up to sign. -/
theorem exists_dual_homology_basis (h0 : D 0 0 = 0)
    (hdd : ∀ q, D (q + 1) q * D q (q - 1) = 0) (hDZ : ∀ q, D (q + 1) q * Z q = 0)
    (hZ : ∀ q, (D q (q - 1))ᵀ * Z q = 0)
    (hdet : ∀ q, ((D (q + 1) q)ᵀ * D (q + 1) q + D q (q - 1) * (D q (q - 1))ᵀ +
      Z q * (Z q)ᵀ).det ≠ 0) (hγ : ∀ q, ((Z q)ᵀ * Z q).det ≠ 0)
    (hM : ∀ n, (D (n + 1) n)ᵀ * (D (n + 1 + 1) (n + 1))ᵀ = 0) {N : ℕ → ℕ} (e : ∀ n, ι n ≃ Fin (N n))
    {m : ℕ} (hm : ∀ i, m < i → IsEmpty (ι i)) :
    ∃ (h : ∀ i, Module.Basis (Fin (k i)) ℝ
        ((matrixComplex (fun n => (D (n + 1) n)ᵀ) hM).homology i))
      (ζ : ∀ i, Fin (k i) → (matrixComplex (fun n => (D (n + 1) n)ᵀ) hM).cycles i),
      (∀ i j, ((matrixComplex _ hM).homologyπ i).hom (ζ i j) = h i j) ∧
      (∀ i j, (Z i)ᵀ *ᵥ dualCycle hM i (ζ i j) = Pi.single j 1) ∧
      |torsion (matrixComplex _ hM) (matrixBasis _ hM e) h| *
        ∏ q ∈ Finset.range (m + 1), raySingerFactor D Z q = 1 := by
  choose r B hB1 hB2 hB3 using fun q => exists_orthonormal_columns (D q (q - 1))
  have key := fun q => exists_inverse_and_det_laplacian (hdd q) (hDZ q) (hZ q) (hdet q) (hγ q)
    (hB1 q) (hB2 q) (hB3 q) (hB1 (q + 1)) (hB2 (q + 1)) (hB3 (q + 1))
  choose X hX hX' using fun q => (key q).2.2.1
  have hr0 : r 0 = 0 := by
    by_contra hr
    have h1 : (B 0)ᵀ * B 0 = 0 := by
      apply Matrix.mulVec_injective
      funext y
      rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
      exact hB3 0 _ (by
        rw [show D 0 (0 - 1) = 0 from h0, Matrix.zero_mulVec])
    have h2 := congrFun (congrFun ((hB1 0).symm.trans h1) ⟨0, Nat.pos_of_ne_zero hr⟩)
      ⟨0, Nat.pos_of_ne_zero hr⟩
    simp at h2
  -- the transposed boundaries in the dual bases
  have hdual := fun q => transpose_mulVec_dual (A := D (q + 1) q) (b := B (q + 1))
    (E := D q (q - 1) * B q) (by rw [← Matrix.mul_assoc, hdd, Matrix.zero_mul]) (hDZ q) (hX' q)
    (hX (q + 1))
  set C := matrixComplex (fun n => (D (n + 1) n)ᵀ) hM with hC
  let b : ∀ i, Fin (r i) → C.X i := fun i j => X i (Sum.inl (Sum.inl j))
  have hcyc : ∀ i (j : Fin (k i)), ∃ y,
      dualCycle hM i y = X i (Sum.inl (Sum.inr j)) := fun i j => by
    refine exists_dualCycle_eq hM i _ ?_
    cases i with
    | zero => rw [show D 0 (0 - 1) = 0 from h0, transpose_zero, zero_mulVec]
    | succ i => exact (hdual i).2 j
  choose ζ hζ using hcyc
  -- the adapted sequence of the transposed complex
  have hjux : ∀ i l, (juxtaposed C b ζ (i + 1) i l : ι i → ℝ) =
      X i (adaptedOrder (r i) (k i) (r (i + 1)) l) := fun i l => by
    induction l using Fin.addCases with
    | left l =>
      induction l using Fin.addCases with
      | left l =>
        rw [juxtaposed_boundary, show adaptedOrder (r i) (k i) (r (i + 1))
          (Fin.castAdd _ (Fin.castAdd _ l)) = Sum.inr l by simp [adaptedOrder]]
        exact (matrixComplex_d_apply _ hM i _).trans ((hdual i).1 l)
      | right l =>
        rw [juxtaposed_cycle, show adaptedOrder (r i) (k i) (r (i + 1))
          (Fin.castAdd _ (Fin.natAdd _ l)) = Sum.inl (Sum.inr l) by simp [adaptedOrder]]
        exact hζ i l
    | right l =>
      rw [juxtaposed_chain, show adaptedOrder (r i) (k i) (r (i + 1))
        (Fin.natAdd _ l) = Sum.inl (Sum.inl l) by simp [adaptedOrder]]
  -- its determinants
  let ε : ∀ i, ι i ≃ (Fin (r i) ⊕ Fin (k i)) ⊕ Fin (r (i + 1)) := fun i =>
    indexEquivOfInv (hX' i) (hX i)
  let P : ∀ i, Matrix (ι i) (ι i) ℝ := fun i =>
    (fromCols (fromCols (D i (i - 1) * B i) (Z i)) (B (i + 1))).submatrix id (ε i)
  have hbr : ∀ i, |bracket (matrixBasis _ hM e i) (juxtaposed C b ζ (i + 1) i)| * |(P i).det| =
      1 := fun i => by
    have hcard : N i = r (i + 1) + k i + r i := by
      rw [← Fintype.card_fin (N i), ← Fintype.card_congr (e i), Fintype.card_congr (ε i),
        ← Fintype.card_congr (adaptedOrder (r i) (k i) (r (i + 1))), Fintype.card_fin]
    have h1 : ((X i).submatrix (ε i) id * P i) = 1 := by
      rw [show P i = (fromCols (fromCols (D i (i - 1) * B i) (Z i)) (B (i + 1))).submatrix id (ε i)
        from rfl, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hX, submatrix_one_equiv]
    rw [bracket, dif_pos hcard, Module.Basis.det_apply,
      show (matrixBasis _ hM e i).toMatrix (juxtaposed C b ζ (i + 1) i ∘ Fin.cast hcard) =
        ((X i).submatrix (ε i) id)ᵀ.submatrix (e i).symm
          ((finCongr hcard).trans
            ((adaptedOrder (r i) (k i) (r (i + 1))).trans (ε i).symm)) from ?_,
      abs_det_submatrix_equiv_equiv, det_transpose, ← abs_mul, ← det_mul, h1, det_one, abs_one]
    ext x y
    rw [Module.Basis.toMatrix_apply, Function.comp_apply]
    refine (matrixBasis_repr _ hM e i _ x).trans ?_
    rw [hjux]
    simp
  have hne : ∀ i, bracket (matrixBasis _ hM e i) (juxtaposed C b ζ (i + 1) i) ≠ 0 := fun i hi => by
    have := hbr i
    rw [hi, abs_zero, zero_mul] at this
    exact zero_ne_one this
  have hbasis := fun i => linearIndependent_and_span_of_bracket_ne_zero _ _ (hne i)
  have hli := linearIndependent_homologyπ_of_adapted (fun i => (hbasis i).1) fun i => (hbasis i).2
  have hsp := span_homologyπ_of_adapted hr0 (fun i => (hbasis i).1) fun i => (hbasis i).2
  let h : ∀ i, Module.Basis (Fin (k i)) ℝ (C.homology i) := fun i =>
    Module.Basis.mk (hli i) (hsp i)
  have hζh : ∀ i j, (C.homologyπ i).hom (ζ i j) = h i j := fun i j =>
    (Module.Basis.mk_apply (hli i) (hsp i) j).symm
  have hs : IsSplitting C h b ζ :=
    ⟨hr0, linearIndependent_boundary_of_adapted fun i => (hbasis i).1,
      range_d_le_span_of_adapted fun i => (hbasis i).2, hζh⟩
  refine ⟨h, ζ, hζh, fun i j => ?_, ?_⟩
  · funext l
    rw [hζ]
    have h1 := congrFun (congrFun (hX i) (Sum.inl (Sum.inr j))) (Sum.inl (Sum.inr l))
    rw [one_apply, mul_apply] at h1
    rw [mulVec, dotProduct, Pi.single_apply]
    simpa [mul_comm, eq_comm] using h1
  · rw [torsion_eq_prod hs (matrixBasis _ hM e) m fun i hi => ?_,
      prod_raySingerFactor_eq_prod_abs_det h0 hdd hDZ hZ hdet hγ (b := B) (z := Z) (fun q => ?_)
        (fun q => ⟨(B q)ᵀ, by rw [Matrix.mul_assoc, hB2]⟩)
        (fun q => ⟨0, by rw [Matrix.mul_zero, add_zero]⟩) ε (hm (m + 1) (Nat.lt_succ_self m)),
      Finset.abs_prod, ← Finset.prod_mul_distrib]
    · refine Finset.prod_eq_one fun i _ => ?_
      rw [abs_zpow, ← mul_zpow]
      exact (congrArg (· ^ ((-1 : ℤ) ^ (i + 1))) (hbr i)).trans (one_zpow _)
    · refine (injective_iff_map_eq_zero (Matrix.mulVecLin (D q (q - 1) * B q))).2 fun y hy => ?_
      have h1 := hB3 q (B q *ᵥ y) (by rw [Matrix.mulVec_mulVec]; exact hy)
      rwa [Matrix.mulVec_mulVec, hB1, Matrix.one_mulVec] at h1
    · rw [← Fintype.card_fin (N i), ← Fintype.card_congr (e i)]
      exact Fintype.card_eq_zero_iff.2 (hm i hi)

/-- A vector orthogonal to the coboundaries and to the harmonic vectors is in the image of the
transposed coboundary. -/
theorem exists_transpose_mulVec_eq {m n p κ : Type*} [Fintype m] [Fintype n] [Fintype p]
    [Fintype κ] [DecidableEq n] [DecidableEq κ] {A : Matrix p n ℝ} {E : Matrix n m ℝ}
    {Z : Matrix n κ ℝ} (hAE : A * E = 0) (hAZ : A * Z = 0) (hEZ : Eᵀ * Z = 0)
    (hdet : (Aᵀ * A + E * Eᵀ + Z * Zᵀ).det ≠ 0) (hγ : (Zᵀ * Z).det ≠ 0) {x : n → ℝ}
    (hE : Eᵀ *ᵥ x = 0) (hZ : Zᵀ *ᵥ x = 0) : ∃ w, Aᵀ *ᵥ w = x := by
  set L := Aᵀ * A + E * Eᵀ + Z * Zᵀ
  obtain ⟨v, rfl⟩ : ∃ v, L *ᵥ v = x := ⟨L⁻¹ *ᵥ x, by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), one_mulVec]⟩
  have h1 : Zᵀ *ᵥ v = 0 := by
    have h2 : Zᵀ * L = Zᵀ * Z * Zᵀ := by
      rw [Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc, ← transpose_mul, hAZ,
        ← Matrix.mul_assoc, transpose_mul_eq_zero_comm hEZ, ← Matrix.mul_assoc]
      simp
    rw [mulVec_mulVec, h2, ← mulVec_mulVec] at hZ
    exact Matrix.eq_zero_of_mulVec_eq_zero hγ hZ
  have h3 : E *ᵥ (Eᵀ *ᵥ v) = 0 := by
    have h4 : Eᵀ * L = Eᵀ * (E * Eᵀ) + Eᵀ * Z * Zᵀ := by
      rw [Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc, ← transpose_mul, hAE,
        ← Matrix.mul_assoc _ Z]
      simp
    rw [mulVec_mulVec, h4, hEZ, Matrix.zero_mul, add_zero, ← mulVec_mulVec, ← mulVec_mulVec] at hE
    refine dotProduct_self_eq_zero.1 ?_
    rw [dotProduct_mulVec, ← mulVec_transpose, hE, zero_dotProduct]
  refine ⟨A *ᵥ v, ?_⟩
  rw [add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h1, h3,
    mulVec_zero, add_zero, add_zero]

/-- In a degree without cochains the factor of Ray and Singer is one. -/
theorem raySingerFactor_of_isEmpty (hγ : ∀ q, ((Z q)ᵀ * Z q).det ≠ 0) {q : ℕ}
    (hq : IsEmpty (ι q)) : raySingerFactor D Z q = 1 := by
  have h2 : IsEmpty (Fin (k q)) := ⟨fun j => hγ q
    (det_eq_zero_of_row_eq_zero j fun i => by simp [mul_apply])⟩
  rw [raySingerFactor, det_isEmpty, det_isEmpty, Real.one_rpow, Real.one_rpow, one_mul]

/-- The product of Ray and Singer does not depend on how far it runs. -/
theorem prod_raySingerFactor_eq_of_le (hγ : ∀ q, ((Z q)ᵀ * Z q).det ≠ 0) {m n : ℕ} (hmn : m ≤ n)
    (hm : ∀ i, m ≤ i → IsEmpty (ι i)) :
    ∏ q ∈ Finset.range m, raySingerFactor D Z q = ∏ q ∈ Finset.range n, raySingerFactor D Z q :=
  Finset.prod_subset (Finset.range_subset_range.2 hmn) fun q _ hq =>
    raySingerFactor_of_isEmpty hγ (hm q (by simpa using hq))

/-- **Comparison of two complexes.**  Let the matrices `f` be a map of complexes that carries the
classes of the harmonic cocycles `Z` to those of `Z'`, a basis of the cohomology each.  The products
of Ray and Singer differ by the torsion of the cone of the transposed map. -/
theorem prod_raySingerFactor_eq_mul {ι' : ℕ → Type} [∀ q, Fintype (ι' q)] [∀ q, DecidableEq (ι' q)]
    {D' : ∀ p q, Matrix (ι' p) (ι' q) ℝ} {Z' : ∀ q, Matrix (ι' q) (Fin (k q)) ℝ}
    (h0 : D 0 0 = 0) (hdd : ∀ q, D (q + 1) q * D q (q - 1) = 0) (hDZ : ∀ q, D (q + 1) q * Z q = 0)
    (hZ : ∀ q, (D q (q - 1))ᵀ * Z q = 0)
    (hdet : ∀ q, ((D (q + 1) q)ᵀ * D (q + 1) q + D q (q - 1) * (D q (q - 1))ᵀ +
      Z q * (Z q)ᵀ).det ≠ 0) (hγ : ∀ q, ((Z q)ᵀ * Z q).det ≠ 0)
    (h0' : D' 0 0 = 0) (hdd' : ∀ q, D' (q + 1) q * D' q (q - 1) = 0)
    (hDZ' : ∀ q, D' (q + 1) q * Z' q = 0) (hZ' : ∀ q, (D' q (q - 1))ᵀ * Z' q = 0)
    (hdet' : ∀ q, ((D' (q + 1) q)ᵀ * D' (q + 1) q + D' q (q - 1) * (D' q (q - 1))ᵀ +
      Z' q * (Z' q)ᵀ).det ≠ 0) (hγ' : ∀ q, ((Z' q)ᵀ * Z' q).det ≠ 0)
    {f : ∀ q, Matrix (ι' q) (ι q) ℝ} (hf : ∀ q, f (q + 1) * D (q + 1) q = D' (q + 1) q * f q)
    (hfZ : ∀ q, ∃ u : Matrix (ι' (q - 1)) (Fin (k q)) ℝ, f q * Z q = Z' q + D' q (q - 1) * u)
    {m m' : ℕ} (hm : ∀ i, m ≤ i → IsEmpty (ι i)) (hm' : ∀ i, m' ≤ i → IsEmpty (ι' i)) :
    ∏ q ∈ Finset.range m', raySingerFactor D' Z' q =
      |SpineCalculus.Torsion.matTorsion (SpineCalculus.Torsion.coneMat (fun q => (D (q + 1) q)ᵀ)
        (fun q => (D' (q + 1) q)ᵀ) fun q => (f q)ᵀ)| *
        ∏ q ∈ Finset.range m, raySingerFactor D Z q := by
  have hι : ∀ i, max m m' < i → IsEmpty (ι i) := fun i hi => hm i (by omega)
  have hι' : ∀ i, max m m' < i → IsEmpty (ι' i) := fun i hi => hm' i (by omega)
  rw [prod_raySingerFactor_eq_of_le hγ (n := max m m' + 1) (by omega) hm,
    prod_raySingerFactor_eq_of_le hγ' (n := max m m' + 1) (by omega) hm']
  have hM : ∀ n, (D (n + 1) n)ᵀ * (D (n + 1 + 1) (n + 1))ᵀ = 0 := fun n => by
    rw [← transpose_mul]
    exact congrArg transpose (hdd (n + 1))
  have hM' : ∀ n, (D' (n + 1) n)ᵀ * (D' (n + 1 + 1) (n + 1))ᵀ = 0 := fun n => by
    rw [← transpose_mul]
    exact congrArg transpose (hdd' (n + 1))
  obtain ⟨h, ζ, hζ, hζZ, ht⟩ := exists_dual_homology_basis h0 hdd hDZ hZ hdet hγ hM
    (fun n => Fintype.equivFin (ι n)) hι
  obtain ⟨h', ζ', hζ', hζZ', ht'⟩ := exists_dual_homology_basis h0' hdd' hDZ' hZ' hdet' hγ' hM'
    (fun n => Fintype.equivFin (ι' n)) hι'
  have hy' : ∀ i j, ∃ y', dualCycle hM i y' = (f i)ᵀ *ᵥ dualCycle hM' i (ζ' i j) := fun i j => by
    refine exists_dualCycle_eq hM i _ ?_
    have hi := transpose_mulVec_dualCycle hM' h0' i (ζ' i j)
    cases i with
    | zero => rw [show D 0 (0 - 1) = 0 from h0, transpose_zero, zero_mulVec]
    | succ i =>
      rw [mulVec_mulVec, ← transpose_mul, show f (i + 1) * D (i + 1) (i + 1 - 1) = _ from hf i,
        transpose_mul, ← mulVec_mulVec]
      exact (congrArg ((f i)ᵀ *ᵥ ·) hi).trans (mulVec_zero _)
  obtain ⟨hne, s, hs⟩ := SpineCalculus.Torsion.exists_torsion_eq_matTorsion_coneMat_mul
    (hM := hM') (hM' := hM) (fun n => Fintype.equivFin (ι' n)) (fun n => Fintype.equivFin (ι n))
    h' h
    (fun q => (f q)ᵀ) (fun q => by rw [← transpose_mul, hf, transpose_mul]) (fun i j => by
      obtain ⟨y', hy'⟩ := hy' i j
      refine ⟨ζ' i j, y', 1, hy', hζ' i j, ?_⟩
      rw [Units.val_one, Int.cast_one, one_smul, ← hζ, ← sub_eq_zero, ← map_sub,
        homologyπ_eq_zero_iff_dualCycle]
      refine exists_transpose_mulVec_eq (hdd i) (hDZ i) (hZ i) (hdet i) (hγ i)
        (transpose_mulVec_dualCycle hM h0 i _) ?_
      obtain ⟨u, hu⟩ := hfZ i
      rw [map_sub, hy', mulVec_sub, hζZ, mulVec_mulVec, ← transpose_mul, hu, transpose_add,
        add_mulVec, hζZ', transpose_mul, ← mulVec_mulVec, transpose_mulVec_dualCycle hM' h0',
        mulVec_zero, add_zero, sub_self]) hι' hι
  have hs' := congrArg abs hs
  rw [abs_mul, abs_mul] at hs'
  have hsign : |((s : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  rw [hsign, one_mul] at hs'
  rw [hs', mul_assoc] at ht
  have h1 := left_ne_zero_of_mul (ht'.trans_ne one_ne_zero)
  refine mul_left_cancel₀ h1 ?_
  rw [ht', ← ht]
  ring

end Torsion
