import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Inertia.Diagonal
import Canon.ReshetikhinTuraev.LinkingMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Lemmas on the linking matrix of a closed braid

The components of the closure of a braid word as cycles of the permutation of its strands, and
the symmetry of the crossing numbers and of the linking matrix.  The signed number of crossings
between two components, the crossings inside one component counted twice, is even, so that the
division by `2` in the linking matrix is exact (`ReshetikhinTuraev.two_mul_linkingMatrix`), and
the entries of the linking matrix add up to the exponent sum of the word
(`ReshetikhinTuraev.sum_sum_linkingMatrix`).

The signature of the linking matrix of the closure of a braid word, read as a real matrix, for
the empty word on no strands and on one strand, for the generator on two strands and its
inverse (the unknots with framings `1` and `-1`), and for the square of the generator (the Hopf
link with framings `0`).  The numbers of components of these closures are recorded as well.
-/

namespace ReshetikhinTuraev

open Equiv

variable {n : ℕ}

namespace Component

/-- Two positions give the same component exactly when they lie in the same cycle of the
permutation of the strands of the word. -/
theorem mk_eq_mk_iff (w : List (Fin (n - 1) × Bool)) (a b : Fin n) :
    mk w a = mk w b ↔ (Braid.strandPerm w).SameCycle a b :=
  Quotient.eq (r := Perm.SameCycle.setoid (Braid.strandPerm w))

/-- Every component passes through some position. -/
theorem mk_surjective (w : List (Fin (n - 1) × Bool)) : Function.Surjective (mk w) :=
  Quotient.mk_surjective

/-- A position and the position in which its strand ends lie on the same component. -/
theorem mk_strandPerm (w : List (Fin (n - 1) × Bool)) (a : Fin n) :
    mk w (Braid.strandPerm w a) = mk w a :=
  (mk_eq_mk_iff w _ _).2 ((Perm.SameCycle.refl _ a).apply_left)

end Component

/-- The crossing numbers are symmetric in the two strands. -/
theorem crossingAux_comm (w : List (Fin (n - 1) × Bool)) (p : Perm (Fin n)) (a b : Fin n) :
    crossingAux w p a b = crossingAux w p b a := by
  induction w generalizing p with
  | nil => rfl
  | cons l w ih =>
    simp only [crossingAux]
    rw [ih]
    congr 1
    apply if_congr _ rfl rfl
    constructor <;> (rintro (h | h) <;> [exact Or.inr h.symm; exact Or.inl h.symm])

/-- A strand does not cross itself. -/
theorem crossingAux_self (w : List (Fin (n - 1) × Bool)) (p : Perm (Fin n)) (a : Fin n) :
    crossingAux w p a a = 0 := by
  induction w generalizing p with
  | nil => rfl
  | cons l w ih =>
    simp only [crossingAux]
    rw [ih, add_zero, if_neg]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    · have := p.injective (h1.symm.trans h2)
      simp [Fin.ext_iff] at this

/-- The crossing numbers are symmetric in the two strands. -/
theorem crossing_comm (w : List (Fin (n - 1) × Bool)) (a b : Fin n) :
    crossing w a b = crossing w b a :=
  crossingAux_comm w 1 a b

/-- A strand does not cross itself. -/
@[simp]
theorem crossing_self (w : List (Fin (n - 1) × Bool)) (a : Fin n) : crossing w a a = 0 :=
  crossingAux_self w 1 a

/-- The empty word has no crossings. -/
@[simp]
theorem crossing_nil (a b : Fin n) : crossing ([] : List (Fin (n - 1) × Bool)) a b = 0 := rfl

/-- The linking matrix of a closed braid is symmetric. -/
theorem linkingMatrix_apply_comm (w : List (Fin (n - 1) × Bool)) (c d : Component w) :
    linkingMatrix w c d = linkingMatrix w d c := by
  unfold linkingMatrix
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [crossing_comm w a b]
  exact if_congr and_comm rfl rfl

/-- The linking matrix of a closed braid is a symmetric matrix. -/
theorem linkingMatrix_isSymm (w : List (Fin (n - 1) × Bool)) : (linkingMatrix w).IsSymm :=
  Matrix.IsSymm.ext fun c d => linkingMatrix_apply_comm w d c

/-- The closure of the empty word, an unlink with framings `0`, has linking matrix zero. -/
@[simp]
theorem linkingMatrix_nil : linkingMatrix ([] : List (Fin (n - 1) × Bool)) = 0 := by
  ext c d
  simp [linkingMatrix]

/-! ### The division by two is exact, and the sum of the entries -/

/-- The sum of `α (p x) * β (p y)` over the pairs of positions `x < y`. -/
private def orderedSum (α β : Fin n → ℤ) (p : Perm (Fin n)) : ℤ :=
  ∑ x, ∑ y, if x < y then α (p x) * β (p y) else 0

private theorem adjSwap_val' (i : Fin (n - 1)) (k : Fin n) :
    (Braid.BraidGroup.adjSwap n i k).val =
      if k.val = i.val then i.val + 1 else if k.val = i.val + 1 then i.val else k.val := by
  split_ifs with h1 h2
  · exact Braid.adjSwap_val_left i h1
  · exact Braid.adjSwap_val_right i h2
  · exact Braid.adjSwap_val_other i h1 h2

private theorem ite_adjSwap_lt (i : Fin (n - 1)) (x y : Fin n) (c : ℤ) :
    (if Braid.BraidGroup.adjSwap n i x < Braid.BraidGroup.adjSwap n i y then c else 0) =
      (if x < y then c else 0) +
        (if x = ⟨i.val + 1, by omega⟩ ∧ y = ⟨i.val, by omega⟩ then c else 0) -
          (if x = ⟨i.val, by omega⟩ ∧ y = ⟨i.val + 1, by omega⟩ then c else 0) := by
  simp only [Fin.lt_def, Fin.ext_iff, adjSwap_val']
  split_ifs <;> omega

private theorem sum_sum_ite_eq_and {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (f : ι → κ → ℤ) (s : ι) (t : κ) :
    (∑ x, ∑ y, if x = s ∧ y = t then f x y else 0) = f s t := by
  rw [Finset.sum_eq_single s, Finset.sum_eq_single t]
  · simp
  · intro y _ hy; simp [hy]
  · simp
  · intro x _ hx; simp [hx]
  · simp

theorem sum_sum_sum_sum_ite {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (g : ι → κ) (f : ι → ι → ℤ) :
    (∑ c : κ, ∑ d : κ, ∑ a : ι, ∑ b : ι, if g a = c ∧ g b = d then f a b else 0) =
      ∑ a, ∑ b, f a b := by
  calc (∑ c : κ, ∑ d : κ, ∑ a : ι, ∑ b : ι, if g a = c ∧ g b = d then f a b else 0)
      = ∑ c : κ, ∑ a : ι, ∑ d : κ, ∑ b : ι, if g a = c ∧ g b = d then f a b else 0 :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ a : ι, ∑ c : κ, ∑ d : κ, ∑ b : ι, if g a = c ∧ g b = d then f a b else 0 :=
        Finset.sum_comm
    _ = ∑ a : ι, ∑ c : κ, ∑ b : ι, ∑ d : κ, if g a = c ∧ g b = d then f a b else 0 :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ a : ι, ∑ b : ι, ∑ c : κ, ∑ d : κ, if g a = c ∧ g b = d then f a b else 0 :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ b, f a b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [eq_comm (a := g a), eq_comm (a := g b)]
        exact sum_sum_ite_eq_and (fun _ _ => f a b) (g a) (g b)

private theorem orderedSum_mul_adjSwap (α β : Fin n → ℤ) (p : Perm (Fin n)) (i : Fin (n - 1)) :
    orderedSum α β (p * Braid.BraidGroup.adjSwap n i) =
      orderedSum α β p + α (p ⟨i.val + 1, by omega⟩) * β (p ⟨i.val, by omega⟩) -
        α (p ⟨i.val, by omega⟩) * β (p ⟨i.val + 1, by omega⟩) := by
  have hσ : ∀ k, Braid.BraidGroup.adjSwap n i (Braid.BraidGroup.adjSwap n i k) = k := fun k => by
    simp [Braid.BraidGroup.adjSwap]
  have h1 : orderedSum α β (p * Braid.BraidGroup.adjSwap n i) =
      ∑ x, ∑ y, if Braid.BraidGroup.adjSwap n i x < Braid.BraidGroup.adjSwap n i y then
        α (p x) * β (p y) else 0 := by
    unfold orderedSum
    rw [← Equiv.sum_comp (Braid.BraidGroup.adjSwap n i)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp (Braid.BraidGroup.adjSwap n i)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Perm.mul_apply, hσ]
  rw [h1]
  simp only [ite_adjSwap_lt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_sum_ite_eq_and (fun x y => α (p x) * β (p y))]
  rfl

/-- The first letter of a braid word contributes its sign to the crossing numbers of the two
strands that it crosses, in both orders. -/
theorem sum_crossingAux_cons (α β : Fin n → ℤ) (l : Fin (n - 1) × Bool)
    (w : List (Fin (n - 1) × Bool)) (p : Perm (Fin n)) :
    (∑ a, ∑ b, α a * β b * crossingAux (l :: w) p a b) =
      (if l.2 then 1 else -1) *
        (α (p ⟨l.1.val, by omega⟩) * β (p ⟨l.1.val + 1, by omega⟩) +
          α (p ⟨l.1.val + 1, by omega⟩) * β (p ⟨l.1.val, by omega⟩)) +
      ∑ a, ∑ b, α a * β b * crossingAux w (p * Braid.BraidGroup.adjSwap n l.1) a b := by
  have hne : p ⟨l.1.val, by omega⟩ ≠ p ⟨l.1.val + 1, by omega⟩ := fun h => by
    have := p.injective h
    simp [Fin.ext_iff] at this
  simp only [crossingAux, mul_add, Finset.sum_add_distrib]
  congr 1
  have : ∀ a b : Fin n, α a * β b *
      (if (a = p ⟨l.1.val, by omega⟩ ∧ b = p ⟨l.1.val + 1, by omega⟩) ∨
        (a = p ⟨l.1.val + 1, by omega⟩ ∧ b = p ⟨l.1.val, by omega⟩) then
        (if l.2 then (1 : ℤ) else -1) else 0) =
      (if a = p ⟨l.1.val, by omega⟩ ∧ b = p ⟨l.1.val + 1, by omega⟩ then
        α a * β b * (if l.2 then (1 : ℤ) else -1) else 0) +
      (if a = p ⟨l.1.val + 1, by omega⟩ ∧ b = p ⟨l.1.val, by omega⟩ then
        α a * β b * (if l.2 then (1 : ℤ) else -1) else 0) := by
    intro a b
    by_cases h1 : a = p ⟨l.1.val, by omega⟩ ∧ b = p ⟨l.1.val + 1, by omega⟩
    · have h2 : ¬ (a = p ⟨l.1.val + 1, by omega⟩ ∧ b = p ⟨l.1.val, by omega⟩) :=
        fun h => hne (h1.1.symm.trans h.1)
      simp [h1]
    · simp [h1]
  simp only [this, Finset.sum_add_distrib,
    sum_sum_ite_eq_and (fun a b => α a * β b * (if l.2 then (1 : ℤ) else -1))]
  ring

/-- The parity of the weighted number of crossings of a braid word. -/
private theorem even_sum_crossingAux_add (α β : Fin n → ℤ) (w : List (Fin (n - 1) × Bool))
    (p : Perm (Fin n)) :
    Even ((∑ a, ∑ b, α a * β b * crossingAux w p a b) + orderedSum α β p +
      orderedSum α β (p * (Braid.strandPerm w)⁻¹)) := by
  induction w generalizing p with
  | nil =>
    simp only [crossingAux, mul_zero, Finset.sum_const_zero, Braid.strandPerm_nil, inv_one,
      mul_one, zero_add]
    exact ⟨_, rfl⟩
  | cons l w ih =>
    have hperm : p * (Braid.strandPerm (l :: w))⁻¹ =
        p * Braid.BraidGroup.adjSwap n l.1 * (Braid.strandPerm w)⁻¹ := by
      rw [Braid.strandPerm_cons, mul_inv_rev, mul_assoc, Braid.BraidGroup.adjSwap, swap_inv]
    have := ih (p * Braid.BraidGroup.adjSwap n l.1)
    rw [orderedSum_mul_adjSwap α β p l.1] at this
    rw [sum_crossingAux_cons, hperm]
    rw [Int.even_iff] at this ⊢
    rcases Bool.eq_false_or_eq_true l.2 with h | h
    · simp only [h, if_true, one_mul]
      omega
    · simp only [h, Bool.false_eq_true, if_false]
      omega

/-- The signed number of crossings between the strands of two components of the closure of a
braid word, with the crossings of two strands of one component counted twice, is even. -/
theorem even_sum_crossing (w : List (Fin (n - 1) × Bool)) (c d : Component w) :
    Even (∑ a, ∑ b, if Component.mk w a = c ∧ Component.mk w b = d then crossing w a b else 0) := by
  classical
  set α : Fin n → ℤ := fun a => if Component.mk w a = c then 1 else 0 with hα
  set β : Fin n → ℤ := fun b => if Component.mk w b = d then 1 else 0 with hβ
  have hmk : ∀ a, Component.mk w ((Braid.strandPerm w)⁻¹ a) = Component.mk w a := fun a => by
    have := Component.mk_strandPerm w ((Braid.strandPerm w)⁻¹ a)
    rw [show Braid.strandPerm w ((Braid.strandPerm w)⁻¹ a) = a from by simp] at this
    exact this.symm
  have hαinv : ∀ a, α ((Braid.strandPerm w)⁻¹ a) = α a := fun a => by simp only [hα, hmk]
  have hβinv : ∀ a, β ((Braid.strandPerm w)⁻¹ a) = β a := fun a => by simp only [hβ, hmk]
  have key := even_sum_crossingAux_add α β w 1
  have h1 : orderedSum α β (1 * (Braid.strandPerm w)⁻¹) = orderedSum α β 1 := by
    simp only [orderedSum, one_mul, hαinv, hβinv, Perm.one_apply]
  rw [h1, add_assoc] at key
  have h2 : (∑ a, ∑ b, α a * β b * crossingAux w 1 a b) =
      ∑ a, ∑ b, if Component.mk w a = c ∧ Component.mk w b = d then crossing w a b else 0 := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [hα, hβ, crossing]
    split_ifs <;> simp_all
  rw [h2] at key
  exact (Int.even_add.1 key).2 ⟨_, rfl⟩

/-- Twice the entry of the linking matrix of a closed braid at two components is the signed
number of crossings between a strand of the first and a strand of the second, the crossings of
two strands of one component being counted twice: the division by `2` in the linking matrix is
exact. -/
theorem two_mul_linkingMatrix (w : List (Fin (n - 1) × Bool)) (c d : Component w) :
    2 * linkingMatrix w c d =
      ∑ a, ∑ b, if Component.mk w a = c ∧ Component.mk w b = d then crossing w a b else 0 :=
  Int.mul_ediv_cancel' (even_iff_two_dvd.1 (even_sum_crossing w c d))

/-- The signed numbers of crossings of all ordered pairs of strands of a braid word add up to
twice the number of letters that are generators minus the number of letters that are inverses
of generators: every crossing is counted for its two strands in both orders. -/
theorem sum_sum_crossing (w : List (Fin (n - 1) × Bool)) :
    (∑ a, ∑ b, crossing w a b) =
      2 * ((w.countP fun x => x.2 = true : ℤ) - (w.countP fun x => x.2 = false)) := by
  have key : ∀ (w : List (Fin (n - 1) × Bool)) (p : Perm (Fin n)),
      (∑ a, ∑ b, (1 : ℤ) * 1 * crossingAux w p a b) =
        2 * ((w.countP fun x => x.2 = true : ℤ) - (w.countP fun x => x.2 = false)) := by
    intro w
    induction w with
    | nil => intro p; simp [crossingAux]
    | cons l w ih =>
      intro p
      rw [sum_crossingAux_cons (fun _ => 1) (fun _ => 1) l w p, ih]
      rcases Bool.eq_false_or_eq_true l.2 with h | h
      · simp only [List.countP_cons, h, if_true]
        simp
        ring
      · simp only [List.countP_cons, h]
        simp
        ring
  simpa [crossing] using key w 1

/-- The entries of the linking matrix of a closed braid add up to the number of letters of the
word that are generators minus the number of letters that are inverses of generators. -/
theorem sum_sum_linkingMatrix (w : List (Fin (n - 1) × Bool)) :
    (∑ c, ∑ d, linkingMatrix w c d) =
      (w.countP fun x => x.2 = true : ℤ) - (w.countP fun x => x.2 = false) := by
  have h2 : (2 : ℤ) * ∑ c, ∑ d, linkingMatrix w c d = ∑ a, ∑ b, crossing w a b := by
    simp only [Finset.mul_sum, two_mul_linkingMatrix]
    exact sum_sum_sum_sum_ite (Component.mk w) (crossing w)
  rw [sum_sum_crossing] at h2
  omega

end ReshetikhinTuraev

/-! ### Signatures of the smallest closed braids -/

namespace Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Renaming the rows and columns of a real square matrix does not change its signature. -/
theorem signature_reindex (e : m ≃ n) (B : Matrix m m ℝ) :
    (reindex e e B).signature = B.signature := by
  unfold signature posInertia negInertia
  rw [charpoly_reindex]

/-- A real square matrix without rows has signature `0`. -/
theorem signature_of_isEmpty [IsEmpty n] (B : Matrix n n ℝ) : B.signature = 0 := by
  have hB : B = diagonal fun _ => 0 := by
    ext a
    exact isEmptyElim a
  rw [hB, signature_diagonal, Finset.univ_eq_empty, Finset.sum_empty]

/-- The signature of a real square matrix is at least minus its size. -/
theorem neg_card_le_signature (B : Matrix n n ℝ) : -(Fintype.card n : ℤ) ≤ B.signature := by
  have h := posInertia_add_negInertia_le B
  unfold signature
  omega

/-- The signature of a real square matrix is at most its size. -/
theorem signature_le_card (B : Matrix n n ℝ) : B.signature ≤ (Fintype.card n : ℤ) := by
  have h := posInertia_add_negInertia_le B
  unfold signature
  omega

/-- The real symmetric matrix with rows `(0, 1)` and `(1, 0)` has signature `0`: its
eigenvalues are `1` and `-1`. -/
theorem signature_swap_two : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).signature = 0 := by
  have hB : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hP : IsUnit (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [det_fin_two_of]
    norm_num
  have h : (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![0, 1; 1, 0] * !![1, 1; 1, -1] =
      diagonal ![2, -2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [← hB.signature_congr _ hP, h, signature_diagonal, Fin.sum_univ_two]
  simp

end Matrix

namespace ReshetikhinTuraev

/-- The empty closed braid on no strands has no components. -/
theorem card_component_nil_zero :
    Fintype.card (Component ([] : List (Fin (0 - 1) × Bool))) = 0 := by
  decide

/-- The linking matrix of the empty closed braid on no strands has signature `0`. -/
theorem signature_linkingMatrix_nil_zero :
    ((linkingMatrix ([] : List (Fin (0 - 1) × Bool))).map (Int.cast : ℤ → ℝ)).signature = 0 := by
  have : IsEmpty (Component ([] : List (Fin (0 - 1) × Bool))) :=
    ⟨fun c => by obtain ⟨a, -⟩ := Component.mk_surjective _ c; exact a.elim0⟩
  exact Matrix.signature_of_isEmpty _

/-- The closure of the trivial braid on one strand has one component. -/
theorem card_component_nil_one :
    Fintype.card (Component ([] : List (Fin (1 - 1) × Bool))) = 1 := by
  decide

/-- The linking matrix of the unknot with framing `0` has signature `0`. -/
theorem signature_linkingMatrix_nil_one :
    ((linkingMatrix ([] : List (Fin (1 - 1) × Bool))).map (Int.cast : ℤ → ℝ)).signature = 0 := by
  have : Subsingleton (Component ([] : List (Fin (1 - 1) × Bool))) := ⟨by decide⟩
  rw [Matrix.signature_map_intCast_of_subsingleton _ (Component.mk _ 0), linkingMatrix_nil]
  rfl

/-- The closure of the generator on two strands has one component. -/
theorem card_component_pos_kink :
    Fintype.card (Component ([(0, true)] : List (Fin (2 - 1) × Bool))) = 1 := by
  decide

/-- The linking matrix of the unknot with framing `1` has signature `1`. -/
theorem signature_linkingMatrix_pos_kink :
    ((linkingMatrix ([(0, true)] : List (Fin (2 - 1) × Bool))).map
      (Int.cast : ℤ → ℝ)).signature = 1 := by
  have : Subsingleton (Component ([(0, true)] : List (Fin (2 - 1) × Bool))) := ⟨by decide⟩
  have h : linkingMatrix ([(0, true)] : List (Fin (2 - 1) × Bool)) = Matrix.of fun _ _ => 1 := by
    decide
  rw [Matrix.signature_map_intCast_of_subsingleton _ (Component.mk _ 0), h]
  rfl

/-- The closure of the inverse of the generator on two strands has one component. -/
theorem card_component_neg_kink :
    Fintype.card (Component ([(0, false)] : List (Fin (2 - 1) × Bool))) = 1 := by
  decide

/-- The linking matrix of the unknot with framing `-1` has signature `-1`. -/
theorem signature_linkingMatrix_neg_kink :
    ((linkingMatrix ([(0, false)] : List (Fin (2 - 1) × Bool))).map
      (Int.cast : ℤ → ℝ)).signature = -1 := by
  have : Subsingleton (Component ([(0, false)] : List (Fin (2 - 1) × Bool))) := ⟨by decide⟩
  have h : linkingMatrix ([(0, false)] : List (Fin (2 - 1) × Bool)) = Matrix.of fun _ _ => -1 := by
    decide
  rw [Matrix.signature_map_intCast_of_subsingleton _ (Component.mk _ 0), h]
  rfl

/-- The closure of the square of the generator on two strands has two components. -/
theorem card_component_hopf :
    Fintype.card (Component ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))) = 2 := by
  decide

/-- The linking matrix of the Hopf link with framings `0` has signature `0`. -/
theorem signature_linkingMatrix_hopf :
    ((linkingMatrix ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))).map
      (Int.cast : ℤ → ℝ)).signature = 0 := by
  let e : Component ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) ≃ Fin 2 :=
    (Equiv.ofBijective (Component.mk _) ⟨by decide, Component.mk_surjective _⟩).symm
  have h : linkingMatrix ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) =
      Matrix.of fun c d => if c = d then 0 else 1 := by
    decide
  rw [← Matrix.signature_reindex e, ← Matrix.signature_swap_two]
  congr 1
  ext i j
  rw [h]
  fin_cases i <;> fin_cases j <;> simp [e]

end ReshetikhinTuraev

/-! ### Inertia of the smallest closed braids -/

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real square matrix without rows has no positive eigenvalue. -/
theorem posInertia_of_isEmpty [IsEmpty n] (B : Matrix n n ℝ) : B.posInertia = 0 := by
  have hB : B = diagonal fun _ => 0 := by
    ext a
    exact isEmptyElim a
  rw [hB, posInertia_diagonal, Fintype.card_eq_zero_iff]
  exact ⟨fun x => isEmptyElim x.1⟩

/-- A real square matrix without rows has no negative eigenvalue. -/
theorem negInertia_of_isEmpty [IsEmpty n] (B : Matrix n n ℝ) : B.negInertia = 0 := by
  have hB : B = diagonal fun _ => 0 := by
    ext a
    exact isEmptyElim a
  rw [hB, negInertia_diagonal, Fintype.card_eq_zero_iff]
  exact ⟨fun x => isEmptyElim x.1⟩

/-- A real matrix of size one has one positive eigenvalue if its entry is positive and none
otherwise. -/
theorem posInertia_of_subsingleton [Subsingleton n] (B : Matrix n n ℝ) (i : n) :
    B.posInertia = if 0 < B i i then 1 else 0 := by
  have hB : B = diagonal fun j => B j j := by
    ext a b
    rw [Subsingleton.elim b a, diagonal_apply_eq]
  rw [hB, posInertia_diagonal, diagonal_apply_eq, Fintype.card_subtype]
  have hu : (Finset.univ : Finset n) = {i} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ i, fun j _ => Subsingleton.elim j i⟩
  rw [hu, Finset.filter_singleton]
  split_ifs <;> simp

/-- A real matrix of size one has one negative eigenvalue if its entry is negative and none
otherwise. -/
theorem negInertia_of_subsingleton [Subsingleton n] (B : Matrix n n ℝ) (i : n) :
    B.negInertia = if B i i < 0 then 1 else 0 := by
  have hB : B = diagonal fun j => B j j := by
    ext a b
    rw [Subsingleton.elim b a, diagonal_apply_eq]
  rw [hB, negInertia_diagonal, diagonal_apply_eq, Fintype.card_subtype]
  have hu : (Finset.univ : Finset n) = {i} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ i, fun j _ => Subsingleton.elim j i⟩
  rw [hu, Finset.filter_singleton]
  split_ifs <;> simp

end Matrix

namespace ReshetikhinTuraev

/-- The linking matrix of the empty closed braid on no strands has no positive and no negative
eigenvalue. -/
theorem inertia_linkingMatrix_nil_zero :
    ((linkingMatrix ([] : List (Fin (0 - 1) × Bool))).map (Int.cast : ℤ → ℝ)).posInertia = 0 ∧
      ((linkingMatrix ([] : List (Fin (0 - 1) × Bool))).map (Int.cast : ℤ → ℝ)).negInertia = 0 := by
  have : IsEmpty (Component ([] : List (Fin (0 - 1) × Bool))) :=
    ⟨fun c => by obtain ⟨a, -⟩ := Component.mk_surjective _ c; exact a.elim0⟩
  exact ⟨Matrix.posInertia_of_isEmpty _, Matrix.negInertia_of_isEmpty _⟩

/-- The linking matrix of the unknot with framing `0` has no positive and no negative
eigenvalue. -/
theorem inertia_linkingMatrix_nil_one :
    ((linkingMatrix ([] : List (Fin (1 - 1) × Bool))).map (Int.cast : ℤ → ℝ)).posInertia = 0 ∧
      ((linkingMatrix ([] : List (Fin (1 - 1) × Bool))).map (Int.cast : ℤ → ℝ)).negInertia = 0 := by
  have : Subsingleton (Component ([] : List (Fin (1 - 1) × Bool))) := ⟨by decide⟩
  rw [Matrix.posInertia_of_subsingleton _ (Component.mk _ 0),
    Matrix.negInertia_of_subsingleton _ (Component.mk _ 0), linkingMatrix_nil]
  simp

/-- The linking matrix of the unknot with framing `1` has one positive and no negative
eigenvalue. -/
theorem inertia_linkingMatrix_pos_kink :
    ((linkingMatrix ([(0, true)] : List (Fin (2 - 1) × Bool))).map
        (Int.cast : ℤ → ℝ)).posInertia = 1 ∧
      ((linkingMatrix ([(0, true)] : List (Fin (2 - 1) × Bool))).map
        (Int.cast : ℤ → ℝ)).negInertia = 0 := by
  have : Subsingleton (Component ([(0, true)] : List (Fin (2 - 1) × Bool))) := ⟨by decide⟩
  have h : linkingMatrix ([(0, true)] : List (Fin (2 - 1) × Bool)) = Matrix.of fun _ _ => 1 := by
    decide
  rw [Matrix.posInertia_of_subsingleton _ (Component.mk _ 0),
    Matrix.negInertia_of_subsingleton _ (Component.mk _ 0), h]
  simp

/-- The linking matrix of the unknot with framing `-1` has no positive and one negative
eigenvalue. -/
theorem inertia_linkingMatrix_neg_kink :
    ((linkingMatrix ([(0, false)] : List (Fin (2 - 1) × Bool))).map
        (Int.cast : ℤ → ℝ)).posInertia = 0 ∧
      ((linkingMatrix ([(0, false)] : List (Fin (2 - 1) × Bool))).map
        (Int.cast : ℤ → ℝ)).negInertia = 1 := by
  have : Subsingleton (Component ([(0, false)] : List (Fin (2 - 1) × Bool))) := ⟨by decide⟩
  have h : linkingMatrix ([(0, false)] : List (Fin (2 - 1) × Bool)) = Matrix.of fun _ _ => -1 := by
    decide
  rw [Matrix.posInertia_of_subsingleton _ (Component.mk _ 0),
    Matrix.negInertia_of_subsingleton _ (Component.mk _ 0), h]
  simp

end ReshetikhinTuraev
