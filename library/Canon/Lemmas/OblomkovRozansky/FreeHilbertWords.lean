import Canon.Lemmas.OblomkovRozansky.FreeFlagHilbert

/-!
# Word minors of a triple

An `n`-tuple `w` of words in a family `Z` of matrices makes from a vector `v` the word matrix,
whose column `i` is the vector of the word `w i`.  The product of its corner minors, each taken on
the rows and columns from some index on, is semi-invariant for invertible upper-triangular
matrices and for rescalings of `Z` and `v`.  Where it is a unit, exactly one invertible
upper-triangular matrix moves the triple to one whose word matrix is lower unitriangular: on this
principal open set the action is free and has an affine slice.

* `cornerMinors_wordMatrix_conj`, `cornerMinors_wordMatrix_smul`: semi-invariance.
* `existsUnique_conj_isLowerUnitriangular`: the slice.
* `cornerMinors_wordMatrix_map`, `upperNormaliser_map`: compatibility with ring maps.
-/

open Matrix

namespace OblomkovRozansky

variable {R : Type*} [CommRing R] {ι : Type*} {n : ℕ}

/-- The vector that a word in the family makes from `v`; the last letter of the word acts
first. -/
def wordVec (Z : ι → Matrix (Fin n) (Fin n) R) (v : Fin n → R) : List ι → Fin n → R
  | [] => v
  | a :: w => Z a *ᵥ wordVec Z v w

/-- The matrix whose column `i` is the vector of the word `w i`. -/
def wordMatrix (Z : ι → Matrix (Fin n) (Fin n) R) (v : Fin n → R) (w : Fin n → List ι) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r i => wordVec Z v (w i) r

/-- The block of `M` on the rows and columns from `i` on. -/
abbrev cornerBlock (M : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    Matrix {r // i ≤ r} {r // i ≤ r} R :=
  M.submatrix Subtype.val Subtype.val

/-- The minor of `M` on the rows and columns from `i` on. -/
def cornerMinor (M : Matrix (Fin n) (Fin n) R) (i : Fin n) : R :=
  (cornerBlock M i).det

/-- The product of all corner minors. -/
def cornerMinors (M : Matrix (Fin n) (Fin n) R) : R :=
  ∏ i, cornerMinor M i

/-- A matrix is lower unitriangular if on and above the diagonal it agrees with the identity. -/
def IsLowerUnitriangular (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ ⦃i j : Fin n⦄, i ≤ j → M i j = (1 : Matrix (Fin n) (Fin n) R) i j

variable {Z : ι → Matrix (Fin n) (Fin n) R} {v : Fin n → R}

/-- The column of the word matrix is the vector of the word. -/
theorem wordMatrix_apply (w : Fin n → List ι) (r i : Fin n) :
    wordMatrix Z v w r i = wordVec Z v (w i) r :=
  rfl

/-- Word vectors are equivariant for invertible matrices. -/
theorem wordVec_conj (g : GL (Fin n) R) (w : List ι) :
    wordVec (conj g Z) ((g : Matrix (Fin n) (Fin n) R) *ᵥ v) w =
      (g : Matrix (Fin n) (Fin n) R) *ᵥ wordVec Z v w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [wordVec, ih, conj, mulVec_mulVec, mul_assoc]

/-- The word matrix is equivariant for invertible matrices. -/
theorem wordMatrix_conj (g : GL (Fin n) R) (w : Fin n → List ι) :
    wordMatrix (conj g Z) ((g : Matrix (Fin n) (Fin n) R) *ᵥ v) w =
      (g : Matrix (Fin n) (Fin n) R) * wordMatrix Z v w := by
  ext r i
  simp [wordMatrix_apply, wordVec_conj, mul_apply, mulVec, dotProduct]

/-- Multiplying by an upper-triangular matrix on the left multiplies a corner minor by the
diagonal entries from its first row on. -/
theorem cornerMinor_mul {g : Matrix (Fin n) (Fin n) R} (hg : g.BlockTriangular id)
    (M : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    cornerMinor (g * M) i = (∏ r ∈ Finset.Ici i, g r r) * cornerMinor M i := by
  have hmul : cornerBlock (g * M) i =
      cornerBlock g i * cornerBlock M i := by
    ext r s
    simp only [submatrix_apply, mul_apply]
    rw [← Finset.sum_subtype (Finset.Ici i) (fun _ => Finset.mem_Ici)
      fun t => g r.1 t * M t s.1]
    refine (Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_).symm
    rw [Finset.mem_Ici, not_le] at ht
    rw [hg (ht.trans_le r.2), zero_mul]
  rw [cornerMinor, hmul, det_mul, det_of_isUpperTriangular
    (show (cornerBlock g i).BlockTriangular id from
      fun r s hrs => hg hrs), cornerMinor]
  congr 1
  exact (Finset.prod_subtype (Finset.Ici i) (fun _ => Finset.mem_Ici) fun t => g t t).symm

/-- Scaling the columns multiplies a corner minor by the factors of its columns. -/
theorem cornerMinor_mul_diagonal (M : Matrix (Fin n) (Fin n) R) (c : Fin n → R) (i : Fin n) :
    cornerMinor (M * diagonal c) i = cornerMinor M i * ∏ r ∈ Finset.Ici i, c r := by
  have hmul : cornerBlock (M * diagonal c) i =
      cornerBlock M i *
        diagonal fun r : {r // i ≤ r} => c r.1 := by
    ext r s
    simp [mul_diagonal]
  rw [cornerMinor, hmul, det_mul, det_diagonal, cornerMinor]
  congr 1
  exact (Finset.prod_subtype (Finset.Ici i) (fun _ => Finset.mem_Ici) c).symm

/-- The character by which the product of the corner minors changes under upper-triangular
matrices. -/
theorem cornerMinors_mul {g : Matrix (Fin n) (Fin n) R} (hg : g.BlockTriangular id)
    (M : Matrix (Fin n) (Fin n) R) :
    cornerMinors (g * M) = (∏ i, ∏ r ∈ Finset.Ici i, g r r) * cornerMinors M := by
  simp [cornerMinors, cornerMinor_mul hg, Finset.prod_mul_distrib]

/-- The product of the word minors is semi-invariant for invertible upper-triangular matrices. -/
theorem cornerMinors_wordMatrix_conj {g : GL (Fin n) R}
    (hg : (g : Matrix (Fin n) (Fin n) R).BlockTriangular id) (w : Fin n → List ι) :
    cornerMinors (wordMatrix (conj g Z) ((g : Matrix (Fin n) (Fin n) R) *ᵥ v) w) =
      (∏ i, ∏ r ∈ Finset.Ici i, (g : Matrix (Fin n) (Fin n) R) r r) *
        cornerMinors (wordMatrix Z v w) := by
  rw [wordMatrix_conj, cornerMinors_mul hg]

/-- Rescaling the family and the vector rescales a word vector by the factor of the word. -/
theorem wordVec_smul (s : ι → R) (t : R) (w : List ι) :
    wordVec (fun a => s a • Z a) (t • v) w = (t * (w.map s).prod) • wordVec Z v w := by
  induction w with
  | nil => simp [wordVec]
  | cons a w ih =>
    simp only [wordVec, ih, smul_mulVec, mulVec_smul, smul_smul, List.map_cons, List.prod_cons]
    congr 1
    ring

/-- The product of the word minors is semi-invariant for rescalings of the family and the
vector, as by the torus `T_sc`. -/
theorem cornerMinors_wordMatrix_smul (s : ι → R) (t : R) (w : Fin n → List ι) :
    cornerMinors (wordMatrix (fun a => s a • Z a) (t • v) w) =
      (∏ i, ∏ r ∈ Finset.Ici i, t * ((w r).map s).prod) * cornerMinors (wordMatrix Z v w) := by
  have : wordMatrix (fun a => s a • Z a) (t • v) w =
      wordMatrix Z v w * diagonal fun i => t * ((w i).map s).prod := by
    ext r i
    rw [mul_diagonal, wordMatrix_apply, wordVec_smul, wordMatrix_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm]
  simp [cornerMinors, this, cornerMinor_mul_diagonal, Finset.prod_mul_distrib, mul_comm]

/-- The product of the corner minors is a unit exactly if every corner minor is. -/
theorem isUnit_cornerMinors_iff {M : Matrix (Fin n) (Fin n) R} :
    IsUnit (cornerMinors M) ↔ ∀ i, IsUnit (cornerMinor M i) :=
  IsUnit.prod_univ_iff

/-- The determinant of a matrix is a unit if its corner minors are. -/
theorem isUnit_det_of_cornerMinors {M : Matrix (Fin n) (Fin n) R}
    (h : IsUnit (cornerMinors M)) : IsUnit M.det := by
  cases n with
  | zero => simp
  | succ n =>
    have h0 := isUnit_cornerMinors_iff.mp h 0
    have e : cornerMinor M 0 = M.det :=
      det_submatrix_equiv_self (Equiv.subtypeUnivEquiv fun r : Fin (n + 1) => Fin.zero_le r) M
    rwa [e] at h0

/-- A submodule stable under the family that contains `v` contains every word vector. -/
theorem wordVec_mem {W : Submodule R (Fin n → R)} (hv : v ∈ W)
    (hW : ∀ a, ∀ x ∈ W, Z a *ᵥ x ∈ W) : ∀ w, wordVec Z v w ∈ W
  | [] => hv
  | a :: w => hW a _ (wordVec_mem hv hW w)

/-- A triple with an invertible word matrix is cyclic. -/
theorem isCyclic_of_isUnit_det {w : Fin n → List ι} (h : IsUnit (wordMatrix Z v w).det) :
    IsCyclic Z v := by
  intro W hv hW
  refine eq_top_iff.mpr fun x _ => ?_
  have hx : x = ∑ i, ((wordMatrix Z v w)⁻¹ *ᵥ x) i • wordVec Z v (w i) := by
    conv_lhs => rw [← one_mulVec x, ← mul_nonsing_inv _ h, ← mulVec_mulVec]
    ext r
    simp [mulVec, dotProduct, wordMatrix_apply, mul_comm]
  rw [hx]
  exact sum_mem fun i _ => W.smul_mem _ (wordVec_mem hv hW _)

/-- A triple with a unit word minor product is cyclic. -/
theorem isCyclic_of_isUnit_cornerMinors {w : Fin n → List ι}
    (h : IsUnit (cornerMinors (wordMatrix Z v w))) : IsCyclic Z v :=
  isCyclic_of_isUnit_det (isUnit_det_of_cornerMinors h)

/-- The corner minors of a lower unitriangular matrix are `1`. -/
theorem IsLowerUnitriangular.cornerMinor {M : Matrix (Fin n) (Fin n) R}
    (h : IsLowerUnitriangular M) (i : Fin n) : cornerMinor M i = 1 := by
  have ht : (cornerBlock M i).BlockTriangular
      OrderDual.toDual := fun r s hrs => by
    show M r.1 s.1 = 0
    exact (h (show r.1 ≤ s.1 from (OrderDual.toDual_lt_toDual.mp hrs).le)).trans
      (one_apply_ne fun e => (OrderDual.toDual_lt_toDual.mp hrs).ne (Subtype.ext e))
  rw [OblomkovRozansky.cornerMinor, det_of_isLowerTriangular _ ht]
  exact Finset.prod_eq_one fun r _ => (h le_rfl).trans (one_apply_eq r.1)

/-- An upper-triangular matrix carrying a lower unitriangular matrix to a lower unitriangular
matrix is the identity. -/
theorem eq_one_of_isLowerUnitriangular {b M : Matrix (Fin n) (Fin n) R}
    (hb : b.BlockTriangular id) (hM : IsLowerUnitriangular M)
    (hbM : IsLowerUnitriangular (b * M)) : b = 1 := by
  have key : ∀ j i : Fin n, i ≤ j → b i j = (1 : Matrix (Fin n) (Fin n) R) i j := by
    intro j
    induction hd : n - j.val using Nat.strong_induction_on generalizing j with
    | h d ih =>
      intro i hij
      have e := hbM hij
      rw [mul_apply, Finset.sum_eq_single j] at e
      · simpa [hM le_rfl] using e
      · intro r _ hr
        rcases lt_or_gt_of_ne hr with hrj | hrj
        · rw [hM hrj.le, one_apply_ne hr, mul_zero]
        · have := Fin.lt_def.mp hrj
          rw [ih (n - r.val) (by omega) r rfl i (hij.trans hrj.le),
            one_apply_ne (hij.trans_lt hrj).ne, zero_mul]
      · simp
  ext i j
  rcases le_or_gt i j with hij | hij
  · exact key j i hij
  · rw [hb hij, one_apply_ne hij.ne']

/-- The upper-triangular matrix whose row `i` is the first row of the inverse of the corner
block at `i`. -/
noncomputable def upperNormaliser (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if h : i ≤ j then
    ((cornerBlock M i)⁻¹) ⟨i, le_rfl⟩ ⟨j, h⟩ else 0

/-- The normaliser is upper triangular. -/
theorem blockTriangular_upperNormaliser (M : Matrix (Fin n) (Fin n) R) :
    (upperNormaliser M).BlockTriangular id := fun i j hij => by
  simp [upperNormaliser, show ¬ i ≤ j from not_le.mpr hij]

/-- The normaliser makes a matrix with unit corner minors lower unitriangular. -/
theorem isLowerUnitriangular_upperNormaliser_mul {M : Matrix (Fin n) (Fin n) R}
    (h : IsUnit (cornerMinors M)) : IsLowerUnitriangular (upperNormaliser M * M) := by
  intro i j hij
  have e := congrFun₂ (nonsing_inv_mul _ (isUnit_cornerMinors_iff.mp h i)) ⟨i, le_rfl⟩ ⟨j, hij⟩
  rw [one_apply] at e
  rw [one_apply]
  simp only [Subtype.mk.injEq] at e
  refine Eq.trans ?_ e
  rw [mul_apply, mul_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.Ici i)) (fun r _ hr => by
    rw [Finset.mem_Ici, not_le] at hr
    rw [blockTriangular_upperNormaliser M hr, zero_mul]),
    Finset.sum_subtype (Finset.Ici i) (fun _ => Finset.mem_Ici)]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [upperNormaliser, r.2]

/-- A matrix with unit corner minors has exactly one invertible upper-triangular multiple that is
lower unitriangular. -/
theorem existsUnique_mul_isLowerUnitriangular {M : Matrix (Fin n) (Fin n) R}
    (h : IsUnit (cornerMinors M)) :
    ∃! b : GL (Fin n) R, (b : Matrix (Fin n) (Fin n) R).BlockTriangular id ∧
      IsLowerUnitriangular ((b : Matrix (Fin n) (Fin n) R) * M) := by
  have hN := isLowerUnitriangular_upperNormaliser_mul h
  have hdet : IsUnit (upperNormaliser M).det := by
    have : IsUnit ((upperNormaliser M * M).det) :=
      isUnit_det_of_cornerMinors (isUnit_cornerMinors_iff.mpr fun i => by simp [hN.cornerMinor])
    rw [det_mul] at this
    exact isUnit_of_mul_isUnit_left this
  refine ⟨Matrix.GeneralLinearGroup.mk'' _ hdet, ⟨blockTriangular_upperNormaliser M, hN⟩, ?_⟩
  rintro b ⟨hb, hbM⟩
  apply Units.ext
  have h1 : (b : Matrix (Fin n) (Fin n) R) * (upperNormaliser M)⁻¹ = 1 := by
    let u := Matrix.GeneralLinearGroup.mk'' _ hdet
    have hu : (u : Matrix (Fin n) (Fin n) R).BlockTriangular id :=
      blockTriangular_upperNormaliser M
    have hinv : (upperNormaliser M)⁻¹.BlockTriangular id := by
      have := Matrix.invertibleOfIsUnitDet _ hdet
      exact Matrix.blockTriangular_inv_of_blockTriangular (blockTriangular_upperNormaliser M)
    refine eq_one_of_isLowerUnitriangular (hb.mul hinv) hN ?_
    rw [mul_assoc, nonsing_inv_mul_cancel_left _ _ hdet]
    exact hbM
  calc (b : Matrix (Fin n) (Fin n) R)
      = b * (upperNormaliser M)⁻¹ * upperNormaliser M := by
        rw [mul_assoc, nonsing_inv_mul _ hdet, mul_one]
    _ = upperNormaliser M := by rw [h1, one_mul]

/-- **The slice.**  Where the product of the word minors is a unit, exactly one invertible
upper-triangular matrix moves the triple to one with lower unitriangular word matrix. -/
theorem existsUnique_conj_isLowerUnitriangular {w : Fin n → List ι}
    (h : IsUnit (cornerMinors (wordMatrix Z v w))) :
    ∃! g : GL (Fin n) R, (g : Matrix (Fin n) (Fin n) R).BlockTriangular id ∧
      IsLowerUnitriangular
        (wordMatrix (conj g Z) ((g : Matrix (Fin n) (Fin n) R) *ᵥ v) w) := by
  simpa only [wordMatrix_conj] using existsUnique_mul_isLowerUnitriangular h

section Map

variable {S : Type*} [CommRing S] (f : R →+* S)

/-- Word vectors commute with ring maps. -/
theorem wordVec_map (w : List ι) :
    wordVec (fun a => (Z a).map f) (f ∘ v) w = f ∘ wordVec Z v w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    funext r
    simp [wordVec, ih, RingHom.map_mulVec]

/-- Word matrices commute with ring maps. -/
theorem wordMatrix_map (w : Fin n → List ι) :
    wordMatrix (fun a => (Z a).map f) (f ∘ v) w = (wordMatrix Z v w).map f := by
  ext r i
  simp [wordMatrix_apply, wordVec_map]

/-- Products of corner minors commute with ring maps. -/
theorem cornerMinors_map (M : Matrix (Fin n) (Fin n) R) :
    cornerMinors (M.map f) = f (cornerMinors M) := by
  simp [cornerMinors, cornerMinor, map_prod, RingHom.map_det, submatrix_map]

/-- Products of word minors commute with ring maps. -/
theorem cornerMinors_wordMatrix_map (w : Fin n → List ι) :
    cornerMinors (wordMatrix (fun a => (Z a).map f) (f ∘ v) w) =
      f (cornerMinors (wordMatrix Z v w)) := by
  rw [wordMatrix_map, cornerMinors_map]

/-- The normaliser commutes with ring maps where the corner minors are units. -/
theorem upperNormaliser_map {M : Matrix (Fin n) (Fin n) R} (h : IsUnit (cornerMinors M)) :
    upperNormaliser (M.map f) = (upperNormaliser M).map f := by
  ext i j
  simp only [upperNormaliser, map_apply, of_apply]
  split_ifs with hij
  · have hu := isUnit_cornerMinors_iff.mp h i
    have e : cornerBlock (M.map f) i = (cornerBlock M i).map f := rfl
    rw [e, inv_eq_left_inv (B := ((cornerBlock M i)⁻¹).map f)]
    · rfl
    · rw [← Matrix.map_mul, nonsing_inv_mul _ hu]
      exact Matrix.map_one f f.map_zero f.map_one
  · exact f.map_zero.symm

/-- A cyclic triple stays cyclic after a change of rings. -/
theorem IsCyclic.map (h : IsCyclic Z v) : IsCyclic (fun a => (Z a).map f) (f ∘ v) := by
  intro W hv hW
  let U : Submodule R (Fin n → R) :=
    { carrier := {x | f ∘ x ∈ W}
      add_mem' := fun {x y} hx hy => by
        have e : f ∘ (x + y) = f ∘ x + f ∘ y := by funext r; simp
        show f ∘ (x + y) ∈ W
        rw [e]
        exact W.add_mem hx hy
      zero_mem' := by
        have e : f ∘ (0 : Fin n → R) = 0 := by funext r; simp
        show f ∘ (0 : Fin n → R) ∈ W
        rw [e]
        exact W.zero_mem
      smul_mem' := fun c x hx => by
        have e : f ∘ (c • x) = f c • (f ∘ x) := by funext r; simp
        show f ∘ (c • x) ∈ W
        rw [e]
        exact W.smul_mem _ hx }
  have hU : U = ⊤ := h U hv fun a x hx => by
    have e : f ∘ (Z a *ᵥ x) = (Z a).map f *ᵥ (f ∘ x) := by
      funext r
      exact RingHom.map_mulVec f (Z a) x r
    show f ∘ (Z a *ᵥ x) ∈ W
    rw [e]
    exact hW a _ hx
  refine eq_top_iff.mpr fun y _ => ?_
  rw [← Finset.univ_sum_single y]
  refine sum_mem fun i _ => ?_
  have h1 : f ∘ (Pi.single i 1 : Fin n → R) ∈ W :=
    show Pi.single i 1 ∈ U from hU ▸ Submodule.mem_top
  have e : (Pi.single i (y i) : Fin n → S) = y i • (f ∘ (Pi.single i 1 : Fin n → R)) := by
    funext r
    rcases eq_or_ne r i with rfl | hr <;> simp [*]
  rw [e]
  exact W.smul_mem _ h1

end Map

end OblomkovRozansky
