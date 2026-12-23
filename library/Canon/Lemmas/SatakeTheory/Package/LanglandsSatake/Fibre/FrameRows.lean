import Canon.Lemmas.LanglandsSatake.Fibre.FamilyJets
import Canon.Lemmas.LanglandsSatake.Fibre.FrameChart
import Canon.Lemmas.LanglandsSatake.Graph.JetSlice
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyMaps

/-!
# Frames with a root over a ring

Over a ring `R` let `B` be matrices of polynomials, `M` rows of lattices of level `N` and `s` an
element, such that the rows of the image and of the image of zero for `h = tᴺ` and
`f = (t - s)ᵃ` are independent.  Jets conjugated to the root keep the lattice of the window of
`f`, so the graphs of jets grafted with these rows carry it to the span of `M` in the window of
`h f`.

## Main definitions

* `LanglandsSatake.FrameRows`: the data.
* `LanglandsSatake.FrameRows.rows`: the rows to graft with.

## Main results

* `LanglandsSatake.exists_translatedJet_origin`: jets at the root keep the lattice of the window.
-/

noncomputable section

universe u

open Polynomial Matrix LanglandsStatement

open AlgebraicGeometry (JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The power of `t - s` of the root of a window. -/
abbrev rootPolynomial {R : Type*} [CommRing R] (s : R) (a : ℕ) : R[X] :=
  (X - C s) ^ a

theorem monic_rootPolynomial {R : Type*} [CommRing R] (s : R) (a : ℕ) :
    (rootPolynomial s a).Monic :=
  (monic_X_sub_C s).pow a

theorem natDegree_rootPolynomial {R : Type*} [CommRing R] [Nontrivial R] (s : R) (a : ℕ) :
    (rootPolynomial s a).natDegree = a := by
  rw [(monic_X_sub_C s).natDegree_pow, natDegree_X_sub_C, mul_one]

section Origin

variable {A : Type u} [CommRing A] (a : ℕ) (j : Fin ρ.count)

/-- The slot of a row of the lattice of the window of `tᵃ`. -/
def originSlot (p : Fin (ρ.size j) × Fin a) : ρ.Slots j a :=
  ⟨(p.1, ⟨a + p.2, by omega⟩)⟩

theorem originSlot_injective : Function.Injective (originSlot ρ a j) := fun p q h =>
  Prod.ext (congrArg (fun x => x.down.1) h :) (Fin.ext (by
    have := congrArg (fun x => (x.down.2 : ℕ)) h
    simp only [originSlot] at this
    omega))

theorem slotOrigin_X_pow :
    slotOrigin ρ a (X ^ a : A[X]) j = (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) A).submatrix
      (originSlot ρ a j) id := by
  ext p q
  show (originMatrix _ a _).row p q.down = _
  rw [originMatrix_X_pow]
  simp [Pi.single_apply, Matrix.one_apply, originSlot, ULift.ext_iff, eq_comm]

/-- The substitution on the rows of the lattice of the window of `tᵃ`. -/
theorem slotOrigin_rootPolynomial (s : A) :
    slotOrigin ρ a (X ^ a : A[X]) j * slotTranslation ρ a (-s) j =
      windowTranslation (ρ.size j) a (-s) * slotOrigin ρ a (rootPolynomial s a) j := by
  nontriviality A
  have hG : ((X ^ a : A[X]) ^ 2).Monic := (monic_X_pow a).pow 2
  have hGd : ((X ^ a : A[X]) ^ 2).natDegree = 2 * a := by
    rw [(monic_X_pow a).natDegree_pow, natDegree_X_pow]
  have h := windowMatrix_taylor (m := a) hG hGd (-s)
    ((X ^ a : A[X]) • (1 : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) A[X]))
  have e : taylor (-s) (X ^ a : A[X]) = rootPolynomial s a := by
    rw [taylor_pow, taylor_X, map_neg, ← sub_eq_add_neg]
  have e1 : ((X ^ a : A[X]) • (1 : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) A[X])).map
      (taylor (-s)) = rootPolynomial s a • 1 := by
    ext b c
    simp [Matrix.one_apply, apply_ite (taylor (-s)), e]
  rw [taylor_pow, e, e1] at h
  rw [slotOrigin, slotOrigin, slotTranslation, originMatrix, originMatrix]
  change (windowMatrix _ a (2 * a) _).submatrix id Equiv.ulift *
    (windowTranslation _ _ _).submatrix Equiv.ulift Equiv.ulift = _
  rw [Matrix.submatrix_mul_equiv, h]
  exact Matrix.submatrix_mul _ _ id id Equiv.ulift Function.bijective_id

/-- The universal jet on the rows of the lattice of the window of `tᵃ`. -/
theorem slotOrigin_mul_jetMatrix :
    slotOrigin ρ a (X ^ a : (JetAlgebra k H (2 * a))[X]) j * ρ.jetMatrix j a =
      (ρ.jetMatrix j a).submatrix (originSlot ρ a j) (originSlot ρ a j) *
        slotOrigin ρ a (X ^ a : (JetAlgebra k H (2 * a))[X]) j := by
  classical
  rw [slotOrigin_X_pow]
  ext p q
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_ite, mul_one, mul_zero]
  rcases lt_or_ge (q.down.2 : ℕ) a with hq | hq
  · rw [blockTriangular_jetMatrix ρ a j (show (q.down.2 : ℕ) < (originSlot ρ a j p).down.2 by
      simp only [originSlot]; omega)]
    refine (Finset.sum_eq_zero fun i _ => if_neg fun h => ?_).symm
    have := congrArg (fun x => (x.down.2 : ℕ)) h
    simp only [originSlot] at this
    omega
  · obtain ⟨i, rfl⟩ : ∃ i, originSlot ρ a j i = q :=
      ⟨(q.down.1, ⟨q.down.2 - a, by omega⟩), ULift.ext _ _ (Prod.ext rfl (Fin.ext (by
        simp only [originSlot]; omega)))⟩
    rw [Finset.sum_eq_single i (fun b _ hb => if_neg fun h => hb (originSlot_injective ρ a j h))
      (fun h => absurd (Finset.mem_univ i) h), if_pos rfl]

theorem isUnit_det_jetMatrix_origin :
    IsUnit ((ρ.jetMatrix j a).submatrix (originSlot ρ a j) (originSlot ρ a j)).det := by
  classical
  refine Matrix.isUnit_det_of_right_inverse
    (B := (ρ.jetMatrix j a)⁻¹.submatrix (originSlot ρ a j) (originSlot ρ a j)) ?_
  rw [← submatrix_mul_of_blockTriangular (blockTriangular_jetMatrix ρ a j)
      (blockTriangular_inv_jetMatrix ρ a j) _ (originSlot_injective ρ a j) (fun i _ q hi _ => ?_),
    Matrix.mul_nonsing_inv _ (isUnit_det_jetMatrix ρ a j),
    Matrix.submatrix_one _ (originSlot_injective ρ a j)]
  simp only [originSlot] at hi
  exact ⟨(q.down.1, ⟨q.down.2 - a, by omega⟩), ULift.ext _ _ (Prod.ext rfl (Fin.ext (by
    simp only [originSlot]; omega)))⟩

variable [Algebra k A]

/-- **Jets at the root keep the lattice of its window.** -/
theorem exists_translatedJet_origin (φ : JetAlgebra k H (2 * a) →ₐ[k] A) (s : A) :
    ∃ P P' : Matrix (Fin (ρ.size j) × Fin a) (Fin (ρ.size j) × Fin a) A, P' * P = 1 ∧
      slotOrigin ρ a (rootPolynomial s a) j * translatedJet ρ a j s ((ρ.jetMatrix j a).map φ) =
        P * slotOrigin ρ a (rootPolynomial s a) j := by
  classical
  set O := slotOrigin ρ a (X ^ a : A[X]) j
  set O' := slotOrigin ρ a (rootPolynomial s a) j
  set W := windowTranslation (R := A) (ρ.size j) a
  set J := (ρ.jetMatrix j a).submatrix (originSlot ρ a j) (originSlot ρ a j)
  have hJ : O * (ρ.jetMatrix j a).map φ = J.map φ * O := by
    have h := congrArg (fun X => X.map φ) (slotOrigin_mul_jetMatrix ρ a j)
    simp only [Matrix.map_mul] at h
    rwa [slotOrigin_X_pow, ← Matrix.submatrix_map, Matrix.map_one _ (map_zero φ) (map_one φ),
      ← slotOrigin_X_pow] at h
  have hW : ∀ r, W r * W (-r) = 1 := windowTranslation_mul_neg
  have hW' : W (-s) * W s = 1 := by simpa using hW (-s)
  have hT : slotTranslation ρ a (-s) j * slotTranslation ρ a s j = 1 := by
    simpa using slotTranslation_mul_neg ρ a (-s) j
  have hO : O * slotTranslation ρ a (-s) j = W (-s) * O' := slotOrigin_rootPolynomial ρ a j s
  have hO' : O' * slotTranslation ρ a s j = W s * O := by
    calc O' * slotTranslation ρ a s j
        = W s * (O * slotTranslation ρ a (-s) j) * slotTranslation ρ a s j := by
          rw [hO, ← Matrix.mul_assoc (W s), hW, Matrix.one_mul]
      _ = W s * O := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hT, Matrix.mul_one]
  have hu : IsUnit (J.map φ).det := by
    have h : φ.toRingHom J.det = (J.map φ).det := RingHom.map_det φ.toRingHom J
    exact h ▸ (isUnit_det_jetMatrix_origin ρ a j).map φ.toRingHom
  refine ⟨W s * J.map φ * W (-s), W s * (J.map φ)⁻¹ * W (-s), ?_, ?_⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (W (-s)) (W s), hW', Matrix.one_mul,
      ← Matrix.mul_assoc (J.map φ)⁻¹, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, hW]
  · rw [translatedJet, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hO', Matrix.mul_assoc (W s) O, hJ]
    simp only [Matrix.mul_assoc]
    rw [hO]

end Origin

/-- Frames `B` and rows `M` of lattices of level `N` over a ring, with a root `s`, whose rows of
the image and of the image of zero are independent. -/
structure FrameRows (N a : ℕ) (R : Type u) [CommRing R] where
  /-- The ranks of the lattices. -/
  rank : Fin ρ.count → ℕ
  /-- The frames. -/
  frame : ∀ j, Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) R[X]
  /-- The rows of the lattices. -/
  lattice : ∀ j, Matrix (Fin (rank j)) (Fin (ρ.size j) × Fin (2 * N)) R
  /-- The coordinates on the lattices. -/
  coords : ∀ j, Matrix (Fin (ρ.size j) × Fin (2 * N)) (Fin (rank j)) R
  lattice_mul_coords : ∀ j, lattice j * coords j = 1
  /-- The root. -/
  root : R
  independent : ∀ j, ∃ E : Matrix (Fin (ρ.size j) × Fin (2 * (N + a)))
      (Fin (ρ.size j) × Fin (2 * a) ⊕ Fin (rank j)) R, Matrix.fromRows
    (sliceRows (monic_X_pow N) (monic_rootPolynomial root a) N a (frame j) (lattice j) (coords j))
    (sliceUpper (monic_X_pow N) (rootPolynomial root a) N a (lattice j) (coords j)) * E =
      (1 : Matrix (Fin (ρ.size j) × Fin (2 * a) ⊕ Fin (rank j))
        (Fin (ρ.size j) × Fin (2 * a) ⊕ Fin (rank j)) R)

namespace FrameRows

variable {ρ} {N a : ℕ} {R : Type u} [CommRing R] (F : FrameRows ρ N a R)

/-- The image rows, on the slots. -/
def image (j : Fin ρ.count) : Matrix (ρ.Slots j a) (ρ.Slots j (N + a)) R :=
  (sliceRows (monic_X_pow N) (monic_rootPolynomial F.root a) N a (F.frame j) (F.lattice j)
    (F.coords j)).submatrix Equiv.ulift Equiv.ulift

/-- The rows of the image of zero, on the slots. -/
def upper (j : Fin ρ.count) : Matrix (Fin (F.rank j)) (ρ.Slots j (N + a)) R :=
  (sliceUpper (monic_X_pow N) (rootPolynomial F.root a) N a (F.lattice j) (F.coords j)).submatrix
    id Equiv.ulift

/-- The rows of the lattice, on the slots. -/
def latticeSlots (j : Fin ρ.count) : Matrix (Fin (F.rank j)) (ρ.Slots j N) R :=
  (F.lattice j).submatrix id Equiv.ulift

theorem exists_rightInverse_latticeSlots (j : Fin ρ.count) :
    ∃ D : Matrix (ρ.Slots j N) (Fin (F.rank j)) R, F.latticeSlots j * D = 1 :=
  ⟨(F.coords j).submatrix Equiv.ulift id, by
    rw [latticeSlots, Matrix.submatrix_mul_equiv, F.lattice_mul_coords, Matrix.submatrix_id_id]⟩

/-- **The rows to graft with**: `[T(-s) X; Y]`. -/
def rows (j : Fin ρ.count) :
    Matrix (ρ.Slots j a ⊕ Fin (F.rank j)) (ρ.Slots j (N + a)) R :=
  Matrix.fromRows (slotTranslation ρ a (-F.root) j * F.image j) (F.upper j)

theorem exists_rightInverse_image_upper (j : Fin ρ.count) :
    ∃ E, Matrix.fromRows (F.image j) (F.upper j) * E =
      (1 : Matrix (ρ.Slots j a ⊕ Fin (F.rank j)) (ρ.Slots j a ⊕ Fin (F.rank j)) R) := by
  obtain ⟨E, hE⟩ := F.independent j
  let e : ρ.Slots j a ⊕ Fin (F.rank j) ≃ Fin (ρ.size j) × Fin (2 * a) ⊕ Fin (F.rank j) :=
    Equiv.ulift.sumCongr (Equiv.refl _)
  refine ⟨E.submatrix Equiv.ulift e, ?_⟩
  have h : Matrix.fromRows (F.image j) (F.upper j) =
      (Matrix.fromRows (sliceRows (monic_X_pow N) (monic_rootPolynomial F.root a) N a (F.frame j)
        (F.lattice j) (F.coords j))
        (sliceUpper (monic_X_pow N) (rootPolynomial F.root a) N a (F.lattice j)
          (F.coords j))).submatrix e Equiv.ulift := by
    ext (p | p) q <;> rfl
  rw [h, Matrix.submatrix_mul_equiv, hE, Matrix.submatrix_one_equiv]

/-- The rows to graft with are independent. -/
theorem exists_rightInverse_rows (j : Fin ρ.count) :
    ∃ E : Matrix (ρ.Slots j (N + a)) (ρ.Slots j a ⊕ Fin (F.rank j)) R, F.rows j * E = 1 := by
  obtain ⟨E, hE⟩ := F.exists_rightInverse_image_upper j
  refine ⟨E * Matrix.fromBlocks (slotTranslation ρ a F.root j) 0 0 1, ?_⟩
  have h : F.rows j = Matrix.fromBlocks (slotTranslation ρ a (-F.root) j) 0 0 1 *
      Matrix.fromRows (F.image j) (F.upper j) := by
    simp [rows, Matrix.fromBlocks_mul_fromRows]
  have hT : slotTranslation ρ a (-F.root) j * slotTranslation ρ a F.root j = 1 := by
    simpa using slotTranslation_mul_neg ρ a (-F.root) j
  rw [h, Matrix.mul_assoc, ← Matrix.mul_assoc _ E, hE, Matrix.one_mul, Matrix.fromBlocks_multiply]
  simp [hT]

variable [Nontrivial R]

/-- The lattice of the window goes, with the image of zero, onto the included lattice. -/
theorem exists_change_origin (j : Fin ρ.count) :
    ∃ (P : Matrix (Fin (ρ.size j) × Fin a ⊕ Fin (F.rank j))
        (Fin (F.rank j) ⊕ Fin (ρ.size j) × Fin a) R)
      (P' : Matrix (Fin (F.rank j) ⊕ Fin (ρ.size j) × Fin a)
        (Fin (ρ.size j) × Fin a ⊕ Fin (F.rank j)) R), P' * P = 1 ∧
      Matrix.fromRows (slotOrigin ρ a (rootPolynomial F.root a) j * F.image j) (F.upper j) =
        P * ((latticeRows (X ^ N) (rootPolynomial F.root a) N a (F.lattice j)).submatrix id
          Equiv.ulift) := by
  classical
  have hf := monic_rootPolynomial F.root a
  have hfa := natDegree_rootPolynomial F.root a
  obtain ⟨W, hW⟩ := exists_rightInverse_slotOrigin ρ hf hfa j
  obtain ⟨E, hE⟩ := F.exists_rightInverse_image_upper j
  set P := sliceChange (monic_X_pow N) (rootPolynomial F.root a) N a (F.frame j) (F.lattice j)
    (F.coords j)
  set L := (latticeRows (X ^ N) (rootPolynomial F.root a) N a (F.lattice j)).submatrix id
    (Equiv.ulift : ρ.Slots j (N + a) ≃ _)
  have hrows : Matrix.fromRows (slotOrigin ρ a (rootPolynomial F.root a) j * F.image j)
      (F.upper j) = P * L := by
    have h := congrArg (fun X => X.submatrix id (Equiv.ulift : ρ.Slots j (N + a) ≃ _))
      (sliceSection_mul (monic_X_pow N) hf hfa (F.frame j) (F.lattice j) (F.coords j))
    simp only [Matrix.submatrix_mul _ _ id id _ Function.bijective_id, Matrix.submatrix_id_id]
      at h
    rw [← h]
    ext (p | p) q
    · exact congrFun (congrFun (Matrix.submatrix_mul_equiv
        (sliceSection (rootPolynomial F.root a) (ρ.size j) a) _ id Equiv.ulift Equiv.ulift) p) q
    · rfl
  let σ : Fin (F.rank j) ⊕ Fin (ρ.size j) × Fin a ≃ Fin (ρ.size j) × Fin a ⊕ Fin (F.rank j) :=
    Equiv.sumComm _ _
  let Q := L * (E * Matrix.fromBlocks W 0 0 (1 : Matrix (Fin (F.rank j)) (Fin (F.rank j)) R))
  have hPQ : P * Q = 1 := by
    have h2 : Matrix.fromRows (slotOrigin ρ a (rootPolynomial F.root a) j * F.image j) (F.upper j) =
        Matrix.fromBlocks (slotOrigin ρ a (rootPolynomial F.root a) j) 0 0
            (1 : Matrix (Fin (F.rank j)) (Fin (F.rank j)) R) *
          Matrix.fromRows (F.image j) (F.upper j) := by
      simp [Matrix.fromBlocks_mul_fromRows]
    rw [← Matrix.mul_assoc, ← hrows, h2, Matrix.mul_assoc, ← Matrix.mul_assoc _ E, hE,
      Matrix.one_mul, Matrix.fromBlocks_multiply]
    simp [hW]
  refine ⟨P, Q, ?_, hrows⟩
  have h : (P.submatrix σ id) * (Q.submatrix id σ) = 1 := by
    rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, hPQ, Matrix.submatrix_one_equiv]
  rw [mul_eq_one_comm] at h
  rwa [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id] at h

end FrameRows

end SatakePackage.LanglandsSatake

end
