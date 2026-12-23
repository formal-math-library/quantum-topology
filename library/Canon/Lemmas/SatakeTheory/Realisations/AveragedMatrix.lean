/-
Equivariant matrices of a representation from those of a faithful family.
-/
import Canon.LanglandsStatement.Satake.Realisation
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.PointLattice

/-!
# The matrix of a representation, averaged over the group

Let `ρ` be a faithful matrix realisation of an affine group `G` with a normalised integral, and
`d` the matrix of a further representation. Over every algebra `K` there is a matrix `F (C, D)`,
polynomial in matrices `C j`, `D j` of the sizes of `ρ`, with `F (1, 1) = 1` and
`F (ρ(g) C, D ρ(g)⁻¹) = d(g) F (C, D)` for every point `g` of `G` over `K`. It is the average over
`h` in `G` of `d(h) P (ρ(h)⁻¹ C, D ρ(h))`, where `P` expresses the inverse of `d` in the entries
of the matrices of `ρ` and of their inverses.

## Main results

* `SatakeTheory.exists_equivariantMatrix`.
-/

noncomputable section

universe u

open TensorProduct Coalgebra Matrix HopfAlgebra RightComodule

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {K : Type u} [CommRing K]
  [Algebra k K]

/-- Translation of the functions on the group by a point over `K`. -/
def translateBy (g : H →ₐ[k] K) : K ⊗[k] H →ₐ[k] K ⊗[k] H :=
  Algebra.TensorProduct.productMap Algebra.TensorProduct.includeLeft
    ((Algebra.TensorProduct.map g (AlgHom.id k H)).comp (Bialgebra.comulAlgHom k H))

/-- Translation on a pure tensor. -/
theorem translateBy_tmul (g : H →ₐ[k] K) (x : K) (h : H) :
    translateBy g (x ⊗ₜ h) =
      x ⊗ₜ 1 * Algebra.TensorProduct.map g (AlgHom.id k H) (comul (R := k) h) :=
  rfl

/-- A normalised integral is invariant under translation. -/
theorem legContract_translateBy {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) (g : H →ₐ[k] K)
    (a : K ⊗[k] H) : legContract μ (translateBy g a) = legContract μ a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x h =>
    have key : ∀ z : H ⊗[k] H, legContract μ (Algebra.TensorProduct.map g (AlgHom.id k H) z) =
        g (TensorProduct.rid k H (μ.lTensor H z)) := fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul u v => simp
      | add u v hu hv => simp only [map_add, hu, hv]
    rw [translateBy_tmul, legContract_tmul_one_mul, key, hμ.contract h, legContract_tmul]
    simp

variable {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
include hc

/-- Translation of a matrix coefficient. -/
theorem translateBy_coeff (g : H →ₐ[k] K) (x : K) (i j : Fin n) :
    translateBy g (x ⊗ₜ c i j) = ∑ l, (x * pointMatrix c g i l) ⊗ₜ[k] c l j := by
  rw [translateBy_tmul, hc.1, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact (Algebra.TensorProduct.tmul_mul_tmul ..).trans (by rw [one_mul]; rfl)

/-- Translation of an entry of the inverse matrix. -/
theorem translateBy_antipode_coeff (g : H →ₐ[k] K) (x : K) (i j : Fin n) :
    translateBy g (x ⊗ₜ antipode k (c i j)) =
      ∑ l, (x * pointMatrix c (inversePoint g) l j) ⊗ₜ[k] antipode k (c i l) := by
  rw [translateBy_tmul,
    Hopf.comul_antipode_eq_sum Finset.univ (fun l ↦ c i l) (fun l ↦ c l j) (hc.1 i j), map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact (Algebra.TensorProduct.tmul_mul_tmul ..).trans (by rw [one_mul]; rfl)

omit hc in
/-- The coordinates of a covector as a sum. -/
theorem rowCoord_eq_sum (φ : Fin n → K) (j : Fin n) :
    rowCoord k c φ j = ∑ i, φ i ⊗ₜ c i j := by
  simp [rowCoord, vecMul, dotProduct, groupMatrix]

omit hc in
/-- The coordinates of a vector as a sum. -/
theorem colCoord_eq_sum (v : Fin n → K) (i : Fin n) :
    colCoord k c v i = ∑ j, v j ⊗ₜ antipode k (c i j) := by
  simp [colCoord, mulVec, dotProduct, groupMatrixInv]

/-- Translation of the coordinates of a covector. -/
theorem translateBy_rowCoord (g : H →ₐ[k] K) (φ : Fin n → K) (j : Fin n) :
    translateBy g (rowCoord k c φ j) = rowCoord k c (φ ᵥ* pointMatrix c g) j := by
  simp only [rowCoord_eq_sum, map_sum, translateBy_coeff hc, vecMul, dotProduct, sum_tmul]
  exact Finset.sum_comm

/-- Translation of the coordinates of a vector. -/
theorem translateBy_colCoord (g : H →ₐ[k] K) (v : Fin n → K) (i : Fin n) :
    translateBy g (colCoord k c v i) =
      colCoord k c (pointMatrix c (inversePoint g) *ᵥ v) i := by
  simp only [colCoord_eq_sum, map_sum, translateBy_antipode_coeff hc, mulVec, dotProduct, sum_tmul,
    mul_comm (v _)]
  exact Finset.sum_comm

omit hc

variable (ρ : LanglandsStatement.MatrixRealisation k H)

/-- The positions of the entries of a family of matrices of the sizes of a realisation. -/
abbrev Entries : Type := Σ j : Fin ρ.count, Fin (ρ.size j) × Fin (ρ.size j)

/-- The entries of `ρ(h)⁻¹ C` and of `D ρ(h)` for a variable point `h`. -/
def movedEntries (C D : ∀ j, Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) K) :
    Entries ρ ⊕ Entries ρ → K ⊗[k] H :=
  Sum.elim (fun p ↦ colCoord k (ρ.coeff p.1) (fun i ↦ C p.1 i p.2.2) p.2.1)
    fun p ↦ rowCoord k (ρ.coeff p.1) (D p.1 p.2.1) p.2.2

/-- Translation of the moved entries. -/
theorem translateBy_movedEntries (g : H →ₐ[k] K)
    (C D : ∀ j, Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) K) (e : Entries ρ ⊕ Entries ρ) :
    translateBy g (movedEntries ρ C D e) =
      movedEntries ρ (fun j ↦ pointMatrix (ρ.coeff j) (inversePoint g) * C j)
        (fun j ↦ D j * pointMatrix (ρ.coeff j) g) e := by
  rcases e with p | p
  · exact translateBy_colCoord (ρ.isComatrix p.1) g _ _
  · exact translateBy_rowCoord (ρ.isComatrix p.1) g _ _

/-- The average over `h` of `d(h) P (ρ(h)⁻¹ C, D ρ(h))`. -/
def averagedMatrix (μ : H →ₗ[k] k) {m : ℕ} (d : Fin m → Fin m → H)
    (P : Fin m → Fin m → MvPolynomial (Entries ρ ⊕ Entries ρ) k)
    (C D : ∀ j, Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun a b ↦
    legContract μ (∑ l, (1 ⊗ₜ d a l) * MvPolynomial.aeval (movedEntries ρ C D) (P l b))

/-- The averaged matrix is equivariant. -/
theorem averagedMatrix_point {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) {m : ℕ}
    {d : Fin m → Fin m → H} (hd : FDComod.IsComatrix (k := k) d)
    (P : Fin m → Fin m → MvPolynomial (Entries ρ ⊕ Entries ρ) k) (g : H →ₐ[k] K)
    (C D : ∀ j, Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) K) :
    averagedMatrix ρ μ d P (fun j ↦ pointMatrix (ρ.coeff j) g * C j)
        (fun j ↦ D j * pointMatrix (ρ.coeff j) (inversePoint g)) =
      pointMatrix d g * averagedMatrix ρ μ d P C D := by
  ext a b
  have hP (l : Fin m) : translateBy g (MvPolynomial.aeval (movedEntries ρ
      (fun j ↦ pointMatrix (ρ.coeff j) g * C j)
        (fun j ↦ D j * pointMatrix (ρ.coeff j) (inversePoint g))) (P l b)) =
      MvPolynomial.aeval (movedEntries ρ C D) (P l b) := by
    rw [MvPolynomial.comp_aeval_apply]
    simp only [translateBy_movedEntries, ← Matrix.mul_assoc, pointMatrix_inv_mul (ρ.isComatrix _),
      Matrix.one_mul]
    simp only [Matrix.mul_assoc, pointMatrix_inv_mul (ρ.isComatrix _), Matrix.mul_one]
  rw [averagedMatrix, of_apply, ← legContract_translateBy hμ g, map_sum]
  simp only [map_mul, translateBy_coeff hd, hP, one_mul, Matrix.mul_apply, averagedMatrix, of_apply,
    Finset.sum_mul, map_sum, Finset.mul_sum, ← legContract_tmul_one_mul, ← mul_assoc,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  exact Finset.sum_comm

/-- Change of scalars of the averaged matrix. -/
theorem map_averagedMatrix (μ : H →ₗ[k] k) {m : ℕ} (d : Fin m → Fin m → H)
    (P : Fin m → Fin m → MvPolynomial (Entries ρ ⊕ Entries ρ) k) {K' : Type u} [CommRing K']
    [Algebra k K'] (ψ : K →ₐ[k] K') (C D : ∀ j, Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) K) :
    averagedMatrix ρ μ d P (fun j ↦ (C j).map ψ) (fun j ↦ (D j).map ψ) =
      (averagedMatrix ρ μ d P C D).map ψ := by
  ext a b
  let Ψ : K ⊗[k] H →ₐ[k] K' ⊗[k] H := Algebra.TensorProduct.map ψ (AlgHom.id k H)
  have hμ (z : K ⊗[k] H) : legContract μ (Ψ z) = ψ (legContract μ z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [Ψ]
    | add u v hu hv => simp only [map_add, hu, hv]
  have he (e : Entries ρ ⊕ Entries ρ) : Ψ (movedEntries ρ C D e) =
      movedEntries ρ (fun j ↦ (C j).map ψ) (fun j ↦ (D j).map ψ) e := by
    rcases e with p | p <;> simp [movedEntries, rowCoord_eq_sum, colCoord_eq_sum, Ψ]
  have hΨ (x : H) : Ψ (1 ⊗ₜ x) = 1 ⊗ₜ x := by simp [Ψ]
  rw [Matrix.map_apply, averagedMatrix, averagedMatrix, of_apply, of_apply, ← hμ, map_sum Ψ]
  simp only [map_mul, hΨ, MvPolynomial.comp_aeval_apply, he]

/-- **A matrix from a faithful family**, equivariant for the representation `d`, natural in the
algebra, and the identity at the identity matrices. -/
theorem exists_equivariantMatrix {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) {m : ℕ}
    {d : Fin m → Fin m → H} (hd : FDComod.IsComatrix (k := k) d) :
    ∃ F : ∀ (K : Type u) [CommRing K] [Algebra k K],
        (∀ j, Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) K) →
          (∀ j, Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) K) → Matrix (Fin m) (Fin m) K,
      (∀ (K K' : Type u) [CommRing K] [Algebra k K] [CommRing K'] [Algebra k K'] (ψ : K →ₐ[k] K')
        (C D : ∀ j, Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) K),
        F K' (fun j ↦ (C j).map ψ) (fun j ↦ (D j).map ψ) = (F K C D).map ψ) ∧
      (∀ (K : Type u) [CommRing K] [Algebra k K], F K (fun _ ↦ 1) (fun _ ↦ 1) = 1) ∧
      ∀ (K : Type u) [CommRing K] [Algebra k K] (g : H →ₐ[k] K)
        (C D : ∀ j, Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) K),
        F K (fun j ↦ pointMatrix (ρ.coeff j) g * C j)
            (fun j ↦ D j * pointMatrix (ρ.coeff j) (inversePoint g)) =
          pointMatrix d g * F K C D := by
  let gen : Entries ρ ⊕ Entries ρ → H :=
    Sum.elim (fun p ↦ antipode k (ρ.coeff p.1 p.2.1 p.2.2)) fun p ↦ ρ.coeff p.1 p.2.1 p.2.2
  have hgen (x : H) : ∃ p : MvPolynomial (Entries ρ ⊕ Entries ρ) k,
      MvPolynomial.aeval gen p = x := by
    have hx : x ∈ Algebra.adjoin k (Set.range gen) := by
      refine (le_of_eq_of_le ρ.generates.symm (Algebra.adjoin_mono ?_)) Algebra.mem_top
      simp only [Set.iUnion_subset_iff]
      rintro j a b _ (rfl | rfl)
      · exact ⟨.inr ⟨j, a, b⟩, rfl⟩
      · exact ⟨.inl ⟨j, a, b⟩, rfl⟩
    rwa [Algebra.adjoin_range_eq_range_aeval] at hx
  choose P hP using fun l b ↦ hgen (antipode k (d l b))
  refine ⟨fun K _ _ C D ↦ averagedMatrix ρ μ d P C D, fun K K' _ _ _ _ ψ C D ↦
    map_averagedMatrix ρ μ d P ψ C D, fun K _ _ ↦ ?_, fun K _ _ g C D ↦
      averagedMatrix_point ρ hμ hd P g C D⟩
  ext a b
  have he (e : Entries ρ ⊕ Entries ρ) : movedEntries ρ (K := K) (fun _ ↦ 1) (fun _ ↦ 1) e =
      (Algebra.TensorProduct.includeRight : H →ₐ[k] K ⊗[k] H) (gen e) := by
    rcases e with p | p <;>
      simp [movedEntries, rowCoord_eq_sum, colCoord_eq_sum, gen, Matrix.one_apply, ite_tmul]
  have h1 : movedEntries ρ (K := K) (fun _ ↦ 1) (fun _ ↦ 1) = fun e ↦
      (Algebra.TensorProduct.includeRight : H →ₐ[k] K ⊗[k] H) (gen e) := funext he
  have h2 : ∑ l, (1 : K) ⊗ₜ[k] d a l * (Algebra.TensorProduct.includeRight : H →ₐ[k] K ⊗[k] H)
      (antipode k (d l b)) = 1 ⊗ₜ if a = b then 1 else 0 := by
    rw [← hd.sum_mul_antipode, tmul_sum]
    simp
  simp only [averagedMatrix, of_apply, h1, ← MvPolynomial.comp_aeval_apply, hP, h2,
    legContract_tmul, Matrix.one_apply]
  split_ifs <;> simp [hμ.map_one]

end SatakeTheory

end
