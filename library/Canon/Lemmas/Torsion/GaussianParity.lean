/-
Contractible complexes of Gaussian-integer matrices that are triangular modulo two.
-/
import Canon.Lemmas.Torsion.Contraction
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Contractions that are triangular modulo two have torsion `±1`

A contractible complex of matrices over a commutative ring has a unit for its torsion
(`Torsion.exists_unit_acyclicTorsion_matrixComplex_of_contraction`). Over the Gaussian integers
this leaves the four possibilities `±1`, `±I`. This file removes the ambiguity under a congruence
condition. Colour the rows and the columns of a matrix by `Bool`. The matrix is *parity
triangular* if its entries with a row of colour `false` and a column of colour `true` are divisible
by `2` and its entries with a row and a column of one colour have even imaginary part. Sums and
products of parity triangular matrices are parity triangular, and if such a matrix has an inverse
of the same kind, its determinant is `1` or `-1`.

The adjoint matrices of the elements of `SL₂` of the Gaussian integers are of this kind, the
coordinate of colour `true` being that of the upper right entry; this is why the condition
occurs.

## Main definitions and results

* `Torsion.IsParityTriangular`: the condition on a matrix.
* `Torsion.IsParityTriangular.det_eq_one_or_neg_one`: the determinant of an invertible one.
* `Torsion.acyclicTorsion_eq_one_or_neg_one_of_isParityTriangular`: a complex of parity
  triangular matrices with a parity triangular contraction has torsion `1` or `-1` over every
  field to which the Gaussian integers map.
-/

open CategoryTheory

namespace Torsion

/-- The subring of the Gaussian integers with even imaginary part. -/
def evenImSubring : Subring GaussianInt where
  carrier := {x | Even x.im}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, Zsqrtd.im_mul]
    exact (hy.mul_left x.re).add (hx.mul_right y.re)
  one_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, Zsqrtd.im_add]
    exact hx.add hy
  zero_mem' := by simp
  neg_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq, Zsqrtd.im_neg]
    exact hx.neg

/-- Membership in `evenImSubring`. -/
theorem mem_evenImSubring {x : GaussianInt} : x ∈ evenImSubring ↔ Even x.im := Iff.rfl

/-- A Gaussian integer divisible by `2` has even imaginary part. -/
theorem mem_evenImSubring_of_two_dvd {x : GaussianInt} (hx : 2 ∣ x) : x ∈ evenImSubring := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨y.im, by simp [two_mul]⟩

/-- `2` is not a unit of the Gaussian integers. -/
theorem not_two_dvd_one : ¬(2 : GaussianInt) ∣ 1 := by
  rintro ⟨y, hy⟩
  have h := congrArg Zsqrtd.re hy
  simp [two_mul] at h
  omega

/-- A unit of the Gaussian integers with even imaginary part is `1` or `-1`. -/
theorem eq_one_or_neg_one_of_isUnit {x : GaussianInt} (hx : IsUnit x) (hi : x ∈ evenImSubring) :
    x = 1 ∨ x = -1 := by
  have hn : x.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) x).2 hx
  rw [Zsqrtd.norm_def] at hn
  obtain ⟨k, hk⟩ := hi
  have hk0 : k = 0 := by nlinarith [mul_self_nonneg x.re, mul_self_nonneg k]
  subst hk0
  have him : x.im = 0 := by omega
  have hre : x.re = 1 ∨ x.re = -1 := by
    have h : x.re * x.re = 1 := by rw [him] at hn; linarith
    exact mul_self_eq_one_iff.1 h
  rcases hre with h | h
  · exact Or.inl (Zsqrtd.ext (by simpa using h) (by simpa using him))
  · exact Or.inr (Zsqrtd.ext (by simpa using h) (by simpa using him))

/-- A matrix of Gaussian integers with rows coloured by `c` and columns coloured by `d` is parity
triangular if its entries with a row of colour `false` and a column of colour `true` are divisible
by `2` and those with a row and a column of one colour have even imaginary part. -/
structure IsParityTriangular {α β : Type*} (c : α → Bool) (d : β → Bool)
    (M : Matrix α β GaussianInt) : Prop where
  /-- The entries below the diagonal blocks vanish modulo `2`. -/
  dvd : ∀ a b, c a = false → d b = true → 2 ∣ M a b
  /-- The entries of the diagonal blocks have even imaginary part. -/
  even : ∀ a b, c a = d b → M a b ∈ evenImSubring

namespace IsParityTriangular

variable {α β γ α' β' : Type*} {c : α → Bool} {d : β → Bool} {f : γ → Bool}
  {M M' : Matrix α β GaussianInt} {S : Matrix β γ GaussianInt}

/-- The zero matrix is parity triangular. -/
theorem zero : IsParityTriangular c d (0 : Matrix α β GaussianInt) :=
  ⟨fun _ _ _ _ => dvd_zero 2, fun _ _ _ => evenImSubring.zero_mem⟩

/-- The identity matrix is parity triangular. -/
theorem one [DecidableEq α] : IsParityTriangular c c (1 : Matrix α α GaussianInt) := by
  constructor
  · intro a b ha hb
    rw [Matrix.one_apply_ne (fun h => by simp [h, hb] at ha)]
    exact dvd_zero 2
  · intro a b _
    rw [Matrix.one_apply]
    split
    · exact evenImSubring.one_mem
    · exact evenImSubring.zero_mem

/-- Sums of parity triangular matrices are parity triangular. -/
theorem add (h : IsParityTriangular c d M) (h' : IsParityTriangular c d M') :
    IsParityTriangular c d (M + M') :=
  ⟨fun a b ha hb => dvd_add (h.dvd a b ha hb) (h'.dvd a b ha hb),
    fun a b hab => evenImSubring.add_mem (h.even a b hab) (h'.even a b hab)⟩

/-- Negatives of parity triangular matrices are parity triangular. -/
theorem neg (h : IsParityTriangular c d M) : IsParityTriangular c d (-M) :=
  ⟨fun a b ha hb => dvd_neg.2 (h.dvd a b ha hb),
    fun a b hab => evenImSubring.neg_mem (h.even a b hab)⟩

/-- Products of parity triangular matrices are parity triangular. -/
theorem mul [Fintype β] (h : IsParityTriangular c d M) (h' : IsParityTriangular d f S) :
    IsParityTriangular c f (M * S) := by
  constructor
  · intro a g ha hg
    refine Finset.dvd_sum fun b _ => ?_
    cases hb : d b
    · exact dvd_mul_of_dvd_right (h'.dvd b g hb hg) _
    · exact dvd_mul_of_dvd_left (h.dvd a b ha hb) _
  · intro a g hag
    refine evenImSubring.sum_mem fun b _ => ?_
    cases hb : d b <;> cases ha : c a
    · exact evenImSubring.mul_mem (h.even a b (ha.trans hb.symm))
        (h'.even b g (hb.trans (ha.symm.trans hag)))
    · exact mem_evenImSubring_of_two_dvd
        (dvd_mul_of_dvd_right (h'.dvd b g hb (hag.symm.trans ha)) _)
    · exact mem_evenImSubring_of_two_dvd (dvd_mul_of_dvd_left (h.dvd a b ha hb) _)
    · exact evenImSubring.mul_mem (h.even a b (ha.trans hb.symm))
        (h'.even b g (hb.trans (ha.symm.trans hag)))

/-- Renaming the rows and the columns keeps parity triangularity, for the renamed colourings. -/
theorem submatrix (h : IsParityTriangular c d M) (p : α' → α) (q : β' → β) :
    IsParityTriangular (c ∘ p) (d ∘ q) (M.submatrix p q) :=
  ⟨fun a b => h.dvd (p a) (q b), fun a b => h.even (p a) (q b)⟩

/-- A matrix is parity triangular if it consists of two such blocks of rows. -/
theorem fromRows {c' : α' → Bool} {N : Matrix α' β GaussianInt}
    (h : IsParityTriangular c d M) (h' : IsParityTriangular c' d N) :
    IsParityTriangular (Sum.elim c c') d (Matrix.fromRows M N) :=
  ⟨Sum.rec h.dvd h'.dvd, Sum.rec h.even h'.even⟩

/-- A matrix is parity triangular if it consists of two such blocks of columns. -/
theorem fromCols {d' : β' → Bool} {N : Matrix α β' GaussianInt}
    (h : IsParityTriangular c d M) (h' : IsParityTriangular c d' N) :
    IsParityTriangular c (Sum.elim d d') (Matrix.fromCols M N) :=
  ⟨fun a => Sum.rec (h.dvd a) (h'.dvd a), fun a => Sum.rec (h.even a) (h'.even a)⟩

variable {n : Type*} [Fintype n] [DecidableEq n] {p q : n → Bool} {A B : Matrix n n GaussianInt}

/-- The determinant of a square parity triangular matrix with at least as many columns of colour
`true` as rows of that colour: it is divisible by `2`, or the numbers agree and it has even
imaginary part. -/
theorem det_mem (h : IsParityTriangular p q A)
    (hle : {i | p i = true}.toFinset.card ≤ {i | q i = true}.toFinset.card) :
    ({i | p i = true}.toFinset.card < {i | q i = true}.toFinset.card → 2 ∣ A.det) ∧
      A.det ∈ evenImSubring := by
  have hkey : ∀ σ : Equiv.Perm n, (2 ∣ ∏ i, A (σ i) i) ∨
      ({i | p i = true}.toFinset.card = {i | q i = true}.toFinset.card ∧
        ∀ i, p (σ i) = q i) := by
    intro σ
    by_cases hbad : ∃ i, p (σ i) = false ∧ q i = true
    · obtain ⟨i, hp, hq⟩ := hbad
      exact Or.inl ((h.dvd _ _ hp hq).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
    · simp only [not_exists, not_and, Bool.not_eq_true] at hbad
      have hsub : {i | q i = true}.toFinset ⊆ {i | p (σ i) = true}.toFinset := by
        intro i hi
        simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hi ⊢
        cases hp : p (σ i)
        · simp [hbad i hp] at hi
        · rfl
      have hcard : {i | p (σ i) = true}.toFinset.card = {i | p i = true}.toFinset.card := by
        refine Finset.card_bij (fun i _ => σ i) (fun i hi => ?_)
          (fun _ _ _ _ hij => σ.injective hij) (fun j hj => ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩)
        · simpa using hi
        · simpa using hj
      have heq := Finset.eq_of_subset_of_card_le hsub (hcard.trans_le hle)
      refine Or.inr ⟨hcard.symm.trans (congrArg Finset.card heq).symm, fun i => ?_⟩
      have hi := Finset.ext_iff.1 heq i
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hi
      exact Bool.eq_iff_iff.2 hi.symm
  rw [Matrix.det_apply']
  constructor
  · intro hlt
    refine Finset.dvd_sum fun σ _ => dvd_mul_of_dvd_right ?_ _
    rcases hkey σ with hσ | ⟨heq, -⟩
    · exact hσ
    · omega
  · refine evenImSubring.sum_mem fun σ _ => evenImSubring.mul_mem (intCast_mem _ _) ?_
    rcases hkey σ with hσ | ⟨-, hσ⟩
    · exact mem_evenImSubring_of_two_dvd hσ
    · exact evenImSubring.prod_mem fun i _ => h.even _ _ (hσ i)

/-- The determinant of a parity triangular matrix with a parity triangular inverse is `1` or
`-1`. -/
theorem det_eq_one_or_neg_one (hA : IsParityTriangular p q A) (hB : IsParityTriangular q p B)
    (hAB : A * B = 1) : A.det = 1 ∨ A.det = -1 := by
  have hu : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
  have hge : ¬{i | p i = true}.toFinset.card < {i | q i = true}.toFinset.card := fun hlt =>
    not_two_dvd_one (hu ▸ dvd_mul_of_dvd_left ((hA.det_mem hlt.le).1 hlt) _)
  have hle : ¬{i | q i = true}.toFinset.card < {i | p i = true}.toFinset.card := fun hlt =>
    not_two_dvd_one (hu ▸ dvd_mul_of_dvd_right ((hB.det_mem hlt.le).1 hlt) _)
  exact eq_one_or_neg_one_of_isUnit (IsUnit.of_mul_eq_one _ hu) (hA.det_mem (not_lt.1 hle)).2

end IsParityTriangular

variable {κ : ℕ → Type} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]

/-- The colouring of the fold of a complex given by a colouring of the complex. -/
def foldColour (col : ∀ i, κ i → Bool) : ∀ i, foldIndex κ i → Bool
  | 0 => col 1
  | 1 => Sum.elim (col 2) (col 0)
  | (i + 2) => col (i + 3)

/-- **Torsion one up to sign.**  A complex of parity triangular matrices of Gaussian integers
that vanishes above degree `m` and has a parity triangular contraction has, over every field to
which the Gaussian integers map, the torsion `1` or `-1` in the standard bases. -/
theorem acyclicTorsion_eq_one_or_neg_one_of_isParityTriangular {K : Type} [Field K]
    (φ : GaussianInt →+* K) (M : ∀ i, Matrix (κ i) (κ (i + 1)) GaussianInt)
    (hM : ∀ i, M i * M (i + 1) = 0) (S : ∀ i, Matrix (κ (i + 1)) (κ i) GaussianInt)
    (h0 : M 0 * S 0 = 1) (hS : ∀ i, M (i + 1) * S (i + 1) + S i * M i = 1)
    (col : ∀ i, κ i → Bool) (hMc : ∀ i, IsParityTriangular (col i) (col (i + 1)) (M i))
    (hSc : ∀ i, IsParityTriangular (col (i + 1)) (col i) (S i)) (m : ℕ)
    (hm : ∀ i, m < i → IsEmpty (κ i)) {N : ℕ → ℕ} (e : ∀ n, κ n ≃ Fin (N n)) :
    acyclicTorsion (matrixComplex (fun i => (M i).map φ) (map_mul_map_eq_zero φ hM))
        (matrixBasis _ _ e) = 1 ∨
      acyclicTorsion (matrixComplex (fun i => (M i).map φ) (map_mul_map_eq_zero φ hM))
        (matrixBasis _ _ e) = -1 := by
  induction m using Nat.strong_induction_on generalizing κ N with
  | _ m ih =>
    rcases le_or_gt m 1 with hm1 | hm1
    · have hκ : ∀ i, 2 ≤ i → IsEmpty (κ i) := fun i hi => hm i (by omega)
      have hN : ∀ i, 2 ≤ i → N i = 0 := fun i hi => by
        have := hκ i hi
        have h := Fintype.card_congr (e i)
        rwa [Fintype.card_eq_zero, Fintype.card_fin, eq_comm] at h
      have h10 : S 0 * M 0 = 1 := by
        have h : M 1 * S 1 + S 0 * M 0 = 1 := hS 0
        have hz : M 1 * S 1 = 0 := by
          have := hκ 2 le_rfl
          ext a b <;> simp [Matrix.mul_apply]
        rwa [hz, zero_add] at h
      have h01 : N 0 = N 1 := by
        have h := Matrix.square_of_invertible (M 0) (S 0) h0 h10
        rwa [Fintype.card_congr (e 0), Fintype.card_congr (e 1), Fintype.card_fin,
          Fintype.card_fin] at h
      let g : Fin (N 0) ≃ κ 1 := (finCongr h01).trans (e 1).symm
      have hdet : ((M 0).submatrix (e 0).symm g).det = 1 ∨
          ((M 0).submatrix (e 0).symm g).det = -1 :=
        ((hMc 0).submatrix _ _).det_eq_one_or_neg_one ((hSc 0).submatrix _ _)
          (by rw [Matrix.submatrix_mul_equiv, h0, Matrix.submatrix_one_equiv])
      rw [acyclicTorsion_matrixComplex _ _ e hN h01]
      have hmap : ((M 0).map φ).submatrix (e 0).symm (fun j => (e 1).symm (Fin.cast h01 j)) =
          ((M 0).submatrix (e 0).symm g).map φ := rfl
      rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rcases hdet with h | h <;> simp [h]
    · obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hA0 : (M 0).map φ * (S 0).map φ = 1 := by
        rw [← Matrix.map_mul, h0, Matrix.map_one _ (map_zero φ) (map_one φ)]
      have hAS : ∀ i,
          (M (i + 1)).map φ * (S (i + 1)).map φ + (S i).map φ * (M i).map φ = 1 := by
        intro i
        rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add φ), hS i,
          Matrix.map_one _ (map_zero φ) (map_one φ)]
      have hfold : ∀ i, m < i → IsEmpty (foldIndex κ i) := by
        intro i hi
        match i with
        | 0 => omega
        | 1 => omega
        | (i + 2) => exact hm (i + 3) (by omega)
      have hu := ih m (by omega) (foldMatrix M S) (foldMatrix_mul hM) (foldContraction M S)
        (foldMatrix_mul_foldContraction_zero hS) (foldMatrix_mul_foldContraction_succ hM h0 hS)
        (foldColour col)
        (fun i => match i with
          | 0 => (hMc 1).fromCols (hSc 0)
          | 1 => (hMc 2).fromRows .zero
          | (i + 2) => hMc (i + 3))
        (fun i => match i with
          | 0 => (hSc 1).fromRows (hMc 0)
          | 1 => (hSc 2).fromCols (((hSc 2).mul (hSc 1)).mul (hSc 0)).neg
          | (i + 2) => hSc (i + 3))
        hfold (foldEquiv e)
      have h1 := acyclicTorsion_matrixComplex_fold (fun i => (M i).map φ)
        (map_mul_map_eq_zero φ hM) (fun i => (S i).map φ) e hA0 hAS m (by omega)
        (fun i hi => hm i (by omega))
      have h2 : ∀ (X Y : ∀ i, Matrix (foldIndex κ i) (foldIndex κ (i + 1)) K)
          (hX : ∀ i, X i * X (i + 1) = 0) (hY : ∀ i, Y i * Y (i + 1) = 0), X = Y →
          acyclicTorsion (matrixComplex X hX) (matrixBasis X hX (foldEquiv e)) =
            acyclicTorsion (matrixComplex Y hY) (matrixBasis Y hY (foldEquiv e)) := by
        rintro X Y hX hY rfl
        rfl
      rw [h2 _ _ _ (foldMatrix_mul (map_mul_map_eq_zero φ hM)) (map_foldMatrix φ M S), h1,
        inv_eq_one, inv_eq_iff_eq_inv] at hu
      simpa using hu

end Torsion
