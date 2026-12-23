import Canon.StatementNotions.WebsterWilliamson.BraidStack

/-!
# Matrices of a crossing with given coordinates

The matrices of a crossing are block diagonal, with one block of size two. The coordinates are the
first column and the determinant of this block, and the other diagonal entries. The matrices with
given coordinates form an affine line.

## Main results

* `StatementNotions.WebsterWilliamson.Reduction.det_eq_prod_letterFactor`: the factors of the
  determinant of a matrix of a crossing.
* `StatementNotions.WebsterWilliamson.Reduction.existsUnique_letterElement`: the matrices of a
  crossing with given coordinates are determined by one free parameter.
-/

open Matrix Soergel

noncomputable section

namespace StatementNotions.WebsterWilliamson.Reduction

open _root_.WebsterWilliamson

variable {n : ℕ} {A B : Type*} [CommRing A] [CommRing B]

/-- A diagonal matrix is determined by its diagonal entries. -/
theorem diagonal_eq_of_forall {g : blockSubgroup (n := n) id A} {t : Fin n → Aˣ}
    (h : ∀ p, (t p : A) = g.1.1 p p) : blockSubgroup.diagonal id t = g :=
  Subtype.ext <| Units.ext <| Matrix.ext fun p q ↦ by
    obtain rfl | hpq := eq_or_ne p q
    · exact (diagonal_apply_eq _ p).trans (h p)
    · exact (diagonal_apply_ne _ hpq).trans (g.2 p q hpq).symm

/-- The diagonal entries of an invertible diagonal matrix are units. -/
theorem isUnit_apply_self (g : blockSubgroup (n := n) id A) (p : Fin n) : IsUnit (g.1.1 p p) := by
  have h : g.1.1 = diagonal fun p ↦ g.1.1 p p := Matrix.ext fun p q ↦ by
    obtain rfl | hpq := eq_or_ne p q
    · exact (diagonal_apply_eq _ p).symm
    · exact (g.2 p q hpq).trans (diagonal_apply_ne _ hpq).symm
  have h' := g.1.isUnit
  rw [h, isUnit_diagonal, Pi.isUnit_iff] at h'
  exact h' p

theorem exists_diagonal_eq (g : blockSubgroup (n := n) id A) :
    ∃ t, blockSubgroup.diagonal id t = g :=
  ⟨fun p ↦ (isUnit_apply_self g p).unit, diagonal_eq_of_forall fun _ ↦ IsUnit.unit_spec _⟩

theorem diagonal_injective :
    Function.Injective (blockSubgroup.diagonal (n := n) (A := A) id) := fun t _ h ↦
  funext fun p ↦ Units.ext <| (diagonal_apply_eq (fun p ↦ (t p : A)) p).symm.trans <|
    congr(($h).1.1 p p).trans (diagonal_apply_eq _ p)

variable (i : Fin (n - 1))

theorem lo_lt_hi : lo n i < hi n i := Nat.lt_succ_self _

theorem letterBlocks_hi : letterBlocks i (hi n i) = lo n i := if_pos rfl

theorem letterBlocks_of_ne {p : Fin n} (h : p ≠ hi n i) : letterBlocks i p = p := if_neg h

/-- The factors of the determinant of a matrix of a crossing: the determinant of its block at the
second strand of the crossing, and the other diagonal entries. -/
def letterFactor (M : Matrix (Fin n) (Fin n) A) (p : Fin n) : A :=
  if p = hi n i then M (lo n i) (lo n i) * M (hi n i) (hi n i) - M (lo n i) (hi n i) *
    M (hi n i) (lo n i) else M p p

theorem letterFactor_hi (M : Matrix (Fin n) (Fin n) A) : letterFactor i M (hi n i) =
    M (lo n i) (lo n i) * M (hi n i) (hi n i) - M (lo n i) (hi n i) * M (hi n i) (lo n i) :=
  if_pos rfl

theorem letterFactor_of_ne (M : Matrix (Fin n) (Fin n) A) {p : Fin n} (h : p ≠ hi n i) :
    letterFactor i M p = M p p :=
  if_neg h

theorem letterFactor_lo (M : Matrix (Fin n) (Fin n) A) :
    letterFactor i M (lo n i) = M (lo n i) (lo n i) :=
  letterFactor_of_ne i M (lo_lt_hi i).ne

theorem map_letterFactor (f : A →+* B) (M : Matrix (Fin n) (Fin n) A) (p : Fin n) :
    f (letterFactor i M p) = letterFactor i (M.map f) p := by
  unfold letterFactor
  split_ifs <;> simp

theorem det_eq_prod_letterFactor {M : Matrix (Fin n) (Fin n) A}
    (hM : BlockTriangular M (letterBlocks i)) :
    M.det = ∏ p ∈ Finset.univ.erase (lo n i), letterFactor i M p := by
  have hne := (lo_lt_hi i).ne
  have h (k : Fin n) (hk : k ≠ lo n i) (hk' : k ≠ hi n i) :
      (M.toSquareBlock (letterBlocks i) k).det = M k k := by
    have : Subsingleton {p // letterBlocks i p = k} := ⟨fun p q ↦ Subtype.ext <| by
      have h (r : {p // letterBlocks i p = k}) : r.1 = k := by
        have hr : r.1 ≠ hi n i := fun h ↦ hk (by rw [← r.2, h, letterBlocks_hi])
        exact (letterBlocks_of_ne i hr).symm.trans r.2
      rw [h p, h q]⟩
    exact det_eq_elem_of_subsingleton _
      (⟨k, letterBlocks_of_ne i hk'⟩ : {p // letterBlocks i p = k})
  have hhi : (M.toSquareBlock (letterBlocks i) (hi n i)).det = 1 := by
    have : IsEmpty {p // letterBlocks i p = hi n i} := ⟨fun p ↦ by
      by_cases hp : p.1 = hi n i
      · exact hne ((letterBlocks_hi i).symm.trans ((congrArg _ hp).symm.trans p.2))
      · exact hp ((letterBlocks_of_ne i hp).symm.trans p.2)⟩
    exact det_isEmpty
  have hlo : (M.toSquareBlock (letterBlocks i) (lo n i)).det = letterFactor i M (hi n i) := by
    let f : Fin 2 → {p // letterBlocks i p = lo n i} :=
      ![⟨lo n i, letterBlocks_of_ne i hne⟩, ⟨hi n i, letterBlocks_hi i⟩]
    have hf : Function.Bijective f := by
      constructor
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all [f, hne.symm]
      · rintro ⟨p, hp⟩
        by_cases h : p = hi n i
        · exact ⟨1, Subtype.ext h.symm⟩
        · exact ⟨0, Subtype.ext ((letterBlocks_of_ne i h).symm.trans hp).symm⟩
    rw [← det_submatrix_equiv_self (Equiv.ofBijective f hf), det_fin_two, letterFactor_hi]
    rfl
  rw [hM.det_fintype, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (lo n i)), hlo,
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ (hi n i)⟩), hhi,
    one_mul,
    ← Finset.mul_prod_erase _ (letterFactor i M) (Finset.mem_erase.2 ⟨hne.symm,
      Finset.mem_univ (hi n i)⟩)]
  refine congrArg _ (Finset.prod_congr rfl fun k hk ↦ ?_)
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
  rw [h k hk.2 hk.1, letterFactor_of_ne i M hk.1]

/-- The matrix of a crossing with the given coordinates: `z` on the diagonal, except for the second
strand of the crossing, where it is the determinant of the block, and `c` below the diagonal. The
parameter `s` is free; `u` and `v` are the coefficients of a combination of the entries of the first
column of the block that is `1`. -/
def letterMatrix (z : Fin n → A) (c u v s : A) : Matrix (Fin n) (Fin n) A :=
  fun p q ↦ if p = q then if p = hi n i then u * z (hi n i) + s * c else z p
    else if p = hi n i ∧ q = lo n i then c
    else if p = lo n i ∧ q = hi n i then s * z (lo n i) - v * z (hi n i) else 0

variable {i} (z : Fin n → A) {c u v : A} (s : A)

theorem letterMatrix_hi_lo : letterMatrix i z c u v s (hi n i) (lo n i) = c := by
  simp [letterMatrix, (lo_lt_hi i).ne']

theorem letterMatrix_lo_hi :
    letterMatrix i z c u v s (lo n i) (hi n i) = s * z (lo n i) - v * z (hi n i) := by
  simp [letterMatrix, (lo_lt_hi i).ne]

theorem letterMatrix_hi_hi :
    letterMatrix i z c u v s (hi n i) (hi n i) = u * z (hi n i) + s * c := by
  simp [letterMatrix]

theorem letterMatrix_self {p : Fin n} (h : p ≠ hi n i) : letterMatrix i z c u v s p p = z p := by
  simp [letterMatrix, h]

/-- The matrices of a crossing are determined by the diagonal entries and those of the block. -/
theorem blockDiagonal_ext {M N : Matrix (Fin n) (Fin n) A}
    (hM : ∀ p q, letterBlocks i p ≠ letterBlocks i q → M p q = 0)
    (hN : ∀ p q, letterBlocks i p ≠ letterBlocks i q → N p q = 0) (h : ∀ p, M p p = N p p)
    (h₁ : M (hi n i) (lo n i) = N (hi n i) (lo n i))
    (h₂ : M (lo n i) (hi n i) = N (lo n i) (hi n i)) : M = N := by
  ext p q
  by_cases hpq : letterBlocks i p = letterBlocks i q
  · unfold letterBlocks at hpq
    split_ifs at hpq with hp hq hq
    · rw [hp, hq, h]
    · rw [hp, ← hpq, h₁]
    · rw [hpq, hq, h₂]
    · rw [hpq, h]
  · rw [hM p q hpq, hN p q hpq]

theorem letterMatrix_eq_zero {p q : Fin n} (h : letterBlocks i p ≠ letterBlocks i q) :
    letterMatrix i z c u v s p q = 0 := by
  have hpq : p ≠ q := fun h' ↦ h (congrArg _ h')
  rw [letterMatrix, if_neg hpq, if_neg, if_neg]
  · rintro ⟨rfl, rfl⟩
    exact h ((letterBlocks_of_ne i hpq).trans (letterBlocks_hi i).symm)
  · rintro ⟨rfl, rfl⟩
    exact h ((letterBlocks_hi i).trans (letterBlocks_of_ne i hpq.symm).symm)

theorem letterFactor_letterMatrix (h : u * z (lo n i) + v * c = 1) :
    letterFactor i (letterMatrix i z c u v s) = z := by
  funext p
  by_cases hp : p = hi n i
  · rw [hp, letterFactor_hi, letterMatrix_self _ _ (lo_lt_hi i).ne, letterMatrix_hi_hi,
      letterMatrix_lo_hi, letterMatrix_hi_lo]
    linear_combination z (hi n i) * h
  · rw [letterFactor_of_ne i _ hp, letterMatrix_self _ _ hp]

theorem map_letterMatrix (f : A →+* B) : (letterMatrix i z c u v s).map f =
    letterMatrix i (f ∘ z) (f c) (f u) (f v) (f s) := by
  ext p q
  simp only [map_apply, letterMatrix]
  split_ifs <;> simp

/-- The invertible matrix of a crossing with the given coordinates. -/
def letterElement {z : Fin n → A} (h : u * z (lo n i) + v * c = 1)
    (hz : ∀ p ≠ lo n i, IsUnit (z p)) (s : A) : blockSubgroup (letterBlocks i) A :=
  ⟨GeneralLinearGroup.mk'' (letterMatrix i z c u v s) (by
    rw [det_eq_prod_letterFactor i fun p q h ↦ letterMatrix_eq_zero z s (ne_of_gt h),
      letterFactor_letterMatrix z s h, IsUnit.prod_iff]
    exact fun p hp ↦ hz p (Finset.ne_of_mem_erase hp)), fun _ _ ↦ letterMatrix_eq_zero z s⟩

theorem map_letterElement (f : A →+* B) {z : Fin n → A} (h : u * z (lo n i) + v * c = 1)
    (hz : ∀ p ≠ lo n i, IsUnit (z p)) (s : A) : blockSubgroup.map _ f (letterElement h hz s) =
      letterElement (z := f ∘ z) (c := f c) (u := f u) (v := f v)
        (by simp [← map_mul, ← map_add, h]) (fun p hp ↦ (hz p hp).map f) (f s) :=
  Subtype.ext (Units.ext (map_letterMatrix z s f))

/-- The matrices of a crossing with given coordinates are determined by a free parameter. -/
theorem existsUnique_letterElement {g : blockSubgroup (letterBlocks i) A} {z : Fin n → A}
    (h : u * z (lo n i) + v * c = 1) (hz : ∀ p ≠ lo n i, IsUnit (z p))
    (hg : letterFactor i g.1.1 = z) (hg' : g.1.1 (hi n i) (lo n i) = c) :
    ∃! s, letterElement h hz s = g := by
  subst hg hg'
  have hlo := letterFactor_lo i g.1.1
  have hhi := letterFactor_hi i g.1.1
  refine ⟨u * g.1.1 (lo n i) (hi n i) + v * g.1.1 (hi n i) (hi n i), Subtype.ext (Units.ext
    (blockDiagonal_ext (fun _ _ ↦ letterMatrix_eq_zero _ _) g.2 (fun p ↦ ?_)
      (letterMatrix_hi_lo _ _) ?_)), fun s hs ↦ ?_⟩
  · by_cases hp : p = hi n i
    · rw [hp]
      refine (letterMatrix_hi_hi _ _).trans ?_
      linear_combination g.1.1 (hi n i) (hi n i) * (h - u * hlo) + u * hhi
    · exact (letterMatrix_self _ _ hp).trans (letterFactor_of_ne i _ hp)
  · refine (letterMatrix_lo_hi _ _).trans ?_
    linear_combination g.1.1 (lo n i) (hi n i) * h - v * hhi + v * g.1.1 (hi n i) (hi n i) * hlo
  · have h₁ := (letterMatrix_lo_hi (i := i) (c := g.1.1 (hi n i) (lo n i)) (u := u) (v := v)
      (letterFactor i g.1.1) s).symm.trans congr(($hs).1.1 (lo n i) (hi n i))
    have h₂ := (letterMatrix_hi_hi (i := i) (c := g.1.1 (hi n i) (lo n i)) (u := u) (v := v)
      (letterFactor i g.1.1) s).symm.trans congr(($hs).1.1 (hi n i) (hi n i))
    linear_combination u * h₁ + v * h₂ - s * h

end StatementNotions.WebsterWilliamson.Reduction
