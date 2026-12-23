/-
An expansion of complexes whose differentials are the boundaries of the lifted torus cells.
-/
import Canon.Lemmas.Torsion.ExpansionMatrix
import Canon.Lemmas.Torsion.KoszulThree
import Canon.Lemmas.Triangulation.TorusKuhnCellVertices
import Canon.Lemmas.Triangulation.TorusKuhnColumns
import Canon.Lemmas.Triangulation.TorusKuhnCubeBoundary

/-!
# The expansion of the chains of the triangulated three-torus

Let `C` be a based complex whose basis in degree `n` is indexed by the lifted cells of dimension
`n` and in which the differential of a cell is the sum of its faces, a face with the period `s`
weighted by `u s`.  The faces of the cube `[0, 3]³` give a chain map to `C` from the Koszul
complex of the numbers `1 - u e`, `e` the unit vectors, and `C` is an expansion of it with
determinants `±1` that do not depend on `u`.

## Main results

* `TorusKuhn.LiftedCell.coarseMap`: the chain map.
* `TorusKuhn.LiftedCell.bracket_expansionSeq`: the determinants of the expansion.
* `TorusKuhn.LiftedCell.coe_sign_mul_acyclicTorsion`: the torsion of a complex over a field times
  the sign of that of a complex over an ordered field are those of the Koszul complexes.
-/

open CategoryTheory Torsion

namespace TorusKuhn.LiftedCell

universe u

section Coeff

variable {κ : Type*} [DecidableEq κ] {M : Type*} [AddCommGroup M]

/-- A sum over a list of terms is the sum over their keys weighted by the coefficients. -/
theorem sum_map_eq_sum_coeff (l : List (κ × ℤ)) (f : κ → M) (S : Finset κ)
    (hS : ∀ t ∈ l, t.1 ∈ S) : (l.map fun t => t.2 • f t.1).sum = ∑ k ∈ S, coeff l k • f k := by
  induction l with
  | nil => simp [coeff]
  | cons t l ih =>
    rw [List.forall_mem_cons] at hS
    rw [List.map_cons, List.sum_cons, ih hS.2]
    have h : ∀ k, coeff (t :: l) k = (if t.1 = k then t.2 else 0) + coeff l k := fun k => by
      by_cases hk : t.1 = k <;> simp [coeff, hk]
    simp [h, add_smul, Finset.sum_add_distrib, ite_smul, Finset.sum_ite_eq, hS.1]

end Coeff

variable {F : Type u} [Field F] {C : ChainComplex (ModuleCat.{u} F) ℕ}
  (b : ∀ n, Module.Basis (Fin (cells n).length) F (C.X n)) (u : ℕ → F)

/-- The basis vector of a lifted cell, `0` for a list that is not one. -/
noncomputable def cellVector (n : ℕ) (c : List ℕ) : C.X n :=
  ∑ i, if (cells n)[i] = c then b n i else 0

/-- The vector of a list of cells with periods: each cell weighted by the coefficient and by the
value of `u` at the period. -/
noncomputable def termsVector (n : ℕ) (l : List ((List ℕ × ℕ) × ℤ)) : C.X n :=
  (l.map fun t => t.2 • (u t.1.2 • cellVector b n t.1.1)).sum

/-- The coordinates of the vector of a cell. -/
theorem repr_cellVector (n : ℕ) (c : List ℕ) (i : Fin (cells n).length) :
    (b n).repr (cellVector b n c) i = if (cells n)[i] = c then 1 else 0 := by
  rw [cellVector, map_sum, Finset.sum_apply']
  rw [Finset.sum_eq_single i]
  · split_ifs <;> simp
  · intro j _ hj
    split_ifs <;> simp [hj]
  · simp

/-- The coordinates of the vector of a list of terms. -/
theorem repr_termsVector (n : ℕ) (l : List ((List ℕ × ℕ) × ℤ)) (i : Fin (cells n).length) :
    (b n).repr (termsVector b u n l) i = ∑ k ∈ (l.map Prod.fst).toFinset,
      (coeff l k : F) * if (cells n)[i] = k.1 then u k.2 else 0 := by
  rw [termsVector, sum_map_eq_sum_coeff l (fun k => u k.2 • cellVector b n k.1)
    (l.map Prod.fst).toFinset fun t ht => List.mem_toFinset.2 (List.mem_map_of_mem ht),
    map_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [repr_cellVector]

/-- The basis vector of a cell in the basis. -/
theorem cellVector_getElem (n : ℕ) (hnd : (cells n).Nodup) (i : Fin (cells n).length) :
    cellVector b n (cells n)[i] = b n i := by
  rw [cellVector, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    refine if_neg fun h => hj (Fin.ext (hnd.getElem_inj_iff.1 h))
  · simp

/-- The concatenation of two lists of terms has the sum of the vectors. -/
theorem termsVector_append (n : ℕ) (l l' : List ((List ℕ × ℕ) × ℤ)) :
    termsVector b u n (l ++ l') = termsVector b u n l + termsVector b u n l' := by
  simp [termsVector]

/-- The multiple of a list of terms. -/
theorem termsVector_map_mul (n : ℕ) (z : ℤ) (l : List ((List ℕ × ℕ) × ℤ)) :
    termsVector b u n (l.map fun t => (t.1, z * t.2)) = z • termsVector b u n l := by
  induction l with
  | nil => simp [termsVector]
  | cons t l ih =>
    simp only [termsVector, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, smul_add, smul_smul]

/-- Lists with the same coefficients have the same vector. -/
theorem termsVector_eq_of_coeff_eq (n : ℕ) {l l' : List ((List ℕ × ℕ) × ℤ)}
    (h : ∀ k ∈ (l ++ l').map Prod.fst, coeff l k = coeff l' k) :
    termsVector b u n l = termsVector b u n l' := by
  have e : ∀ m : List ((List ℕ × ℕ) × ℤ), (∀ t ∈ m, t ∈ l ++ l') →
      termsVector b u n m = ∑ k ∈ ((l ++ l').map Prod.fst).toFinset,
        coeff m k • (u k.2 • cellVector b n k.1) := fun m hm =>
    sum_map_eq_sum_coeff m (fun k => u k.2 • cellVector b n k.1) _
      fun t ht => List.mem_toFinset.2 (List.mem_map_of_mem (hm t ht))
  rw [e l fun t ht => List.mem_append_left _ ht, e l' fun t ht => List.mem_append_right _ ht]
  exact Finset.sum_congr rfl fun k hk => by rw [h k (List.mem_toFinset.1 hk)]

variable (hu : u 0 = 1)
  (hd : ∀ n < 3, ∀ c ∈ cells (n + 1), (C.d (n + 1) n).hom (cellVector b (n + 1) c) =
    termsVector b u n (boundaryTerms c))

include hu hd in
/-- The differential of a chain of cells is its boundary. -/
theorem d_termsVector_toTerms {n : ℕ} (hn : n < 3) (q : List (List ℕ × ℤ))
    (hq : ∀ p ∈ q, p.1 ∈ cells (n + 1)) :
    (C.d (n + 1) n).hom (termsVector b u (n + 1) (toTerms q)) = termsVector b u n (boundary q) := by
  induction q with
  | nil => simp [toTerms, boundary, termsVector]
  | cons p q ih =>
    rw [List.forall_mem_cons] at hq
    have h1 : termsVector b u (n + 1) (toTerms (p :: q)) =
        p.2 • cellVector b (n + 1) p.1 + termsVector b u (n + 1) (toTerms q) := by
      simp [termsVector, toTerms, hu]
    rw [h1, map_add, map_zsmul, ih hq.2, hd n hn p.1 hq.1, ← termsVector_map_mul,
      ← termsVector_append]
    rfl

/-- The vector of the face of the cube with the number `j` in degree `n`. -/
noncomputable def coarseVector (n : ℕ) (j : Fin (koszulRank n)) : C.X n :=
  termsVector b u n (toTerms (coarseChain ((faceSets n).getD j 0)))

/-- The numbers `1 - u e` for the unit vectors `e`. -/
def gap (j : Fin 3) : F := 1 - u (4 ^ (j : ℕ))

/-- The vector of a face of the cube, by its set of coordinates. -/
noncomputable def faceVector (n : ℕ) (G : ℕ) : C.X n := termsVector b u n (toTerms (coarseChain G))

include hu in
/-- The boundary of a face of the cube as a vector: a sum over the coordinates of the face of
differences of opposite faces. -/
theorem termsVector_coarseBoundary (n : ℕ) (G : ℕ) :
    termsVector b u n (coarseBoundary G) = ((axesOf G).zipIdx.map fun a =>
      ((-1 : F) ^ a.2 * (1 - u a.1)) • faceVector b u n (G - a.1)).sum := by
  unfold coarseBoundary
  induction (axesOf G).zipIdx with
  | nil => simp [termsVector]
  | cons a L ih =>
    rw [List.flatMap_cons, termsVector_append, ih, List.map_cons, List.sum_cons]
    congr 1
    unfold faceVector
    induction coarseChain (G - a.1) with
    | nil => simp [termsVector, toTerms]
    | cons p q ihq =>
      rw [List.flatMap_cons, termsVector_append, ihq]
      simp [termsVector, toTerms, hu, ← Int.cast_smul_eq_zsmul F, smul_smul]
      module

include hu hd in
/-- The differential of a face of the cube is that of the Koszul complex. -/
theorem d_coarseVector (n : ℕ) (j : Fin (koszulRank (n + 1))) :
    (C.d (n + 1) n).hom (coarseVector b u (n + 1) j) =
      ∑ i, koszulMatrix (gap u) n i j • coarseVector b u n i := by
  have key : ∀ (n : ℕ) (G : ℕ), n < 3 → G ∈ faceSets (n + 1) →
      (C.d (n + 1) n).hom (faceVector b u (n + 1) G) = ((axesOf G).zipIdx.map fun a =>
        ((-1 : F) ^ a.2 * (1 - u a.1)) • faceVector b u n (G - a.1)).sum := fun n G hn hG => by
    rw [faceVector, d_termsVector_toTerms b u hu hd hn _
      (coarseChain_mem_cells (n + 1) (by omega) G hG), ← termsVector_coarseBoundary b u hu]
    exact termsVector_eq_of_coeff_eq b u n (coeff_boundary_coarseChain n hn G hG)
  match n, j with
  | 0, j =>
    have h : ∀ j : Fin 3, (C.d 1 0).hom (faceVector b u 1 ([1, 4, 16].getD j 0)) =
        ∑ i : Fin 1, gap u j • faceVector b u 0 ([0].getD i 0) := by
      intro j
      fin_cases j <;>
      · refine (key 0 _ (by omega) (by simp [faceSets])).trans ?_
        simp [axesOf, axes, coord, gap, List.zipIdx]
    exact h j
  | 1, j =>
    have h : ∀ j : Fin 3, (C.d 2 1).hom (faceVector b u 2 ([20, 17, 5].getD j 0)) =
        ∑ i : Fin 3, (!![0, -gap u 2, -gap u 1; -gap u 2, 0, gap u 0; gap u 1, gap u 0, 0] :
          Matrix (Fin 3) (Fin 3) F) i j • faceVector b u 1 ([1, 4, 16].getD i 0) := by
      intro j
      fin_cases j <;>
      · refine (key 1 _ (by omega) (by simp [faceSets])).trans ?_
        simp [axesOf, axes, coord, gap, List.zipIdx, Fin.sum_univ_three]
        module
    exact h j
  | 2, j =>
    have h : ∀ j : Fin 1, (C.d 3 2).hom (faceVector b u 3 ([21].getD j 0)) =
        ∑ i : Fin 3, (![gap u 0, -gap u 1, gap u 2] : Fin 3 → F) i •
          faceVector b u 2 ([20, 17, 5].getD i 0) := by
      intro j
      fin_cases j
      refine (key 2 _ (by omega) (by simp [faceSets])).trans ?_
      simp [axesOf, axes, coord, gap, List.zipIdx, Fin.sum_univ_three]
      module
    exact h j
  | _ + 3, j => exact j.elim0

include hu hd in
/-- **The chain map of the faces of the cube**, from the Koszul complex of the gaps. -/
noncomputable def coarseMap : matrixComplex (koszulMatrix (gap u)) (koszulMatrix_mul _) ⟶ C where
  f n := ModuleCat.ofHom (Fintype.linearCombination F (coarseVector b u n))
  comm' := by
    intro i j hij
    obtain rfl : j + 1 = i := hij
    refine ModuleCat.hom_ext ((Pi.basisFun F _).ext fun k => ?_)
    show (C.d (j + 1) j).hom (Fintype.linearCombination F (coarseVector b u (j + 1))
        (Pi.basisFun F (Fin (koszulRank (j + 1))) k)) =
      Fintype.linearCombination F (coarseVector b u j)
        (((matrixComplex (koszulMatrix (gap u)) (koszulMatrix_mul _)).d (j + 1) j).hom
          (Pi.basisFun F (Fin (koszulRank (j + 1))) k))
    rw [matrixComplex_d_apply]
    simp only [Pi.basisFun_apply, Matrix.mulVec_single_one,
      Fintype.linearCombination_apply_single, one_smul]
    rw [d_coarseVector b u hu hd]
    rw [Fintype.linearCombination_apply]
    rfl

/-- The number of mates in each degree. -/
def mateCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (lowerCells n).length

/-- The vectors of the mates. -/
noncomputable def mateVector : ∀ n, Fin (mateCount n) → C.X n
  | 0 => Fin.elim0
  | n + 1 => fun j => termsVector b u (n + 1) (toTerms (mateChain (lowerCells n)[j]))

/-- The mates of the lower cells of one dimension less. -/
def mates : ℕ → List (List ℕ)
  | 0 => []
  | n + 1 => (lowerCells n).map mate

/-- The cells are the critical cells, the lower cells and the mates. -/
theorem cells_eq : ∀ n, cells n = criticalCells n ++ (lowerCells n ++ mates n)
  | 0 => by simp [cells, mates]
  | _ + 1 => rfl

/-- The number of critical cells is the rank of the Koszul complex. -/
theorem length_criticalCells : ∀ n, (criticalCells n).length = koszulRank n
  | 0 | 1 | 2 | 3 => rfl
  | _ + 4 => rfl

/-- The number of cells. -/
theorem length_cells_eq (n : ℕ) :
    (cells n).length = koszulRank n + (mateCount (n + 1) + mateCount n) := by
  rw [cells_eq, List.length_append, List.length_append, length_criticalCells]
  congr 2
  cases n <;> simp [mates, mateCount]

/-- The sign of the expansion in degree `n`. -/
def expansionSign (n : ℕ) : ℤˣ :=
  if h : n < 4 then
    ∏ i : Fin (cells n).length, Units.mkOfMulEqOne (coeff (column (cells n)[i]) ((cells n)[i], 0))
      (coeff (column (cells n)[i]) ((cells n)[i], 0))
      (coeff_column_self n h _ (List.getElem_mem i.2))
  else 1

include hu hd in
/-- The vectors of the expansion are the columns of the cells, in their order. -/
theorem expansionSeq_eq_column {n : ℕ} (hn : n < 4)
    (x : Fin (koszulRank n + (mateCount (n + 1) + mateCount n))) :
    expansionSeq (coarseMap b u hu hd)
        (matrixBasis _ (koszulMatrix_mul (gap u)) fun _ => Equiv.refl _) (mateVector b u) n x =
      termsVector b u n (column ((cells n)[(x : ℕ)]'(by rw [length_cells_eq]; exact x.2))) := by
  simp only [cells_eq]
  refine Fin.addCases (fun j => ?_) (fun y => Fin.addCases (fun j => ?_) (fun j => ?_) y) x
  · rw [expansionSeq, Fin.append_left]
    simp only [Fin.val_castAdd]
    rw [List.getElem_append_left (by rw [length_criticalCells]; exact j.2)]
    simp only [criticalCells, List.getElem_map]
    rw [column_criticalCell n hn _ (List.getElem_mem _), matrixBasis_apply]
    show Fintype.linearCombination F (coarseVector b u n) (Pi.single j 1) = _
    rw [Fintype.linearCombination_apply_single, one_smul, coarseVector, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem, Option.getD_some]
  · rw [expansionSeq, Fin.append_right, Fin.append_left]
    simp only [Fin.val_natAdd, Fin.val_castAdd]
    rw [List.getElem_append_right (by rw [length_criticalCells]; omega),
      List.getElem_append_left (by rw [length_criticalCells]; simpa [mateCount] using j.2)]
    simp only [length_criticalCells, Nat.add_sub_cancel_left]
    have hn3 : n < 3 := by
      by_contra h
      obtain rfl : n = 3 := by omega
      exact absurd j.2 (by simp [mateCount, lowerCells_three])
    rw [column_of_mem_lowerCells n hn3 _ (List.getElem_mem _)]
    exact d_termsVector_toTerms b u hu hd hn3 _
      (mateChain_mem_cells n hn3 _ (List.getElem_mem _))
  · rw [expansionSeq, Fin.append_right, Fin.append_right]
    cases n with
    | zero => exact j.elim0
    | succ m =>
      simp only [Fin.val_natAdd]
      rw [List.getElem_append_right (by rw [length_criticalCells]; omega),
        List.getElem_append_right (by rw [length_criticalCells]; simp [mateCount])]
      simp only [length_criticalCells, Nat.add_sub_cancel_left, mateCount, mates,
        List.getElem_map]
      rw [column_mate m (by omega) _ (List.getElem_mem _)]
      rfl

include hu hd in
/-- **The determinants of the expansion** are signs that do not depend on `u`. -/
theorem bracket_expansionSeq (n : ℕ) :
    bracket (b n) (expansionSeq (coarseMap b u hu hd)
      (matrixBasis _ (koszulMatrix_mul (gap u)) fun _ => Equiv.refl _) (mateVector b u) n) =
      ((expansionSign n : ℤ) : F) := by
  by_cases hn : n < 4
  · have hlen := length_cells_eq n
    have hv : ∀ x, expansionSeq (coarseMap b u hu hd)
        (matrixBasis _ (koszulMatrix_mul (gap u)) fun _ => Equiv.refl _) (mateVector b u) n
          (Fin.cast hlen x) = termsVector b u n (column (cells n)[x]) := fun x =>
      expansionSeq_eq_column b u hu hd hn (Fin.cast hlen x)
    rw [bracket_eq_prod_of_rank (b n) _ hlen fun x => rank (cells n)[x]]
    · rw [expansionSign, dif_pos hn, Units.coe_prod, Int.cast_prod]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [hv, repr_termsVector, Units.val_mkOfMulEqOne]
      rw [Finset.sum_eq_single ((cells n)[x], 0)]
      · simp [hu]
      · intro k hk hne
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hk)
        rcases coeff_column n hn _ (List.getElem_mem x.2) t ht with h | h | ⟨h, -⟩
        · exact mul_eq_zero.2 (Or.inl ((congrArg Int.cast h).trans Int.cast_zero))
        · exact absurd h hne
        · simp [Ne.symm h]
      · intro h
        have : coeff (column (cells n)[x]) ((cells n)[x], 0) = 0 := by
          unfold coeff
          rw [List.filter_eq_nil_iff.2 fun t ht hd' => h (List.mem_toFinset.2
            (List.mem_map.2 ⟨t, ht, of_decide_eq_true hd'⟩))]
          rfl
        exact mul_eq_zero.2 (Or.inl ((congrArg Int.cast this).trans Int.cast_zero))
    · intro y x hyx hne
      rw [hv, repr_termsVector] at hne
      obtain ⟨k, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hk)
      obtain ⟨hc, hcell⟩ := mul_ne_zero_iff.1 hk'
      have hy : (cells n)[y] = t.1.1 := by_contra fun h => hcell (if_neg h)
      rcases coeff_column n hn _ (List.getElem_mem x.2) t ht with h | h | ⟨-, h⟩
      · exact absurd ((congrArg Int.cast h).trans Int.cast_zero) hc
      · exact absurd (Fin.ext ((List.Nodup.getElem_inj_iff (nodup_cells n hn) (hi := y.2)
          (hj := x.2)).1 (hy.trans (congrArg Prod.fst h)))) hyx
      · exact hy ▸ h
  · have h0 : (cells n).length = 0 := by rw [cells_eq_nil (by omega)]; rfl
    rw [expansionSign, dif_neg hn]
    unfold bracket
    rw [dif_pos (length_cells_eq n), Module.Basis.det_apply]
    have : IsEmpty (Fin (cells n).length) := by
      rw [h0]
      exact Fin.isEmpty
    rw [Matrix.det_isEmpty]
    simp

include hu hd in
/-- **The torsion of the expansion.**  For a complex over a field and one over an ordered field,
both with cells as bases and boundaries as differentials, the product of the torsion of the first
and the sign of the sign-refined torsion of the second is that of the Koszul complexes. -/
theorem coe_sign_mul_acyclicTorsion {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : ChainComplex (ModuleCat.{u} K) ℕ}
    (b' : ∀ n, Module.Basis (Fin (cells n).length) K (D.X n)) (v : ℕ → K) (hv : v 0 = 1)
    (hd' : ∀ n < 3, ∀ c ∈ cells (n + 1), (D.d (n + 1) n).hom (cellVector b' (n + 1) c) =
      termsVector b' v n (boundaryTerms c)) {k : ℕ → ℕ}
    (h : ∀ i, Module.Basis (Fin (k i)) K
      ((matrixComplex (koszulMatrix (gap v)) (koszulMatrix_mul _)).homology i))
    (h' : ∀ i, Module.Basis (Fin (k i)) K (D.homology i))
    (hh : ∀ i j, h' i j = (HomologicalComplex.homologyMap (coarseMap b' v hv hd') i).hom (h i j))
    (m : ℕ) (hm : ∀ i, m < i → (cells i).length = 0) :
    ((SignType.sign (signRefinedTorsion m D b' h') : SignType) : F) * acyclicTorsion C b =
      ((SignType.sign (signRefinedTorsion m (matrixComplex (koszulMatrix (gap v))
        (koszulMatrix_mul _)) (matrixBasis _ (koszulMatrix_mul (gap v)) fun _ => Equiv.refl _)
          h) : SignType) : F) *
        acyclicTorsion (matrixComplex (koszulMatrix (gap u)) (koszulMatrix_mul _))
          (matrixBasis _ (koszulMatrix_mul (gap u)) fun _ => Equiv.refl _) :=
  coe_sign_signRefinedTorsion_mul_acyclicTorsion_eq_of_expansion (coarseMap b u hu hd)
    (coarseMap b' v hv hd') _ b _ b' (mateVector b u) (mateVector b' v) rfl expansionSign
    (bracket_expansionSeq b u hu hd) (bracket_expansionSeq b' v hv hd') h h' hh m hm

end TorusKuhn.LiftedCell
