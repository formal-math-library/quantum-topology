/-
Tests of the algebra of the complexes of monopole Floer theory: the differentials square to zero
under the identities of the boundary strata, and small complexes have the expected homology.
-/
import Canon.MonopoleFloer.FloerComplex
import Mathlib.Data.Matrix.Block

/-!
# Tests of the complexes of a flow on a manifold with boundary

The generators are the summands of `o ⊕ s ⊕ u`.  The identities between the blocks of the counts
are those of one-dimensional moduli spaces, with integral signs; they make both matrices square to
zero.  The tower of the three-sphere and complexes with a boundary obstructed trajectory fix the
values.  Under the relations for a cobordism its matrix is a chain map, and for a family of
cobordisms a chain homotopy.
-/

noncomputable section

namespace MonopoleFloer.FloerComplexSanity

open scoped Polynomial Matrix
open Sum

variable {R : Type*} [CommRing R] {o s u : Type*} [Fintype o] [Fintype s] [Fintype u]

/-- The irreducible generators of `o ⊕ s ⊕ u`. -/
def irr : Set (o ⊕ s ⊕ u) := Set.range inl

/-- The boundary stable generators of `o ⊕ s ⊕ u`. -/
def sta : Set (o ⊕ s ⊕ u) := Set.range fun i => inr (inl i)

/-- The boundary unstable generators of `o ⊕ s ⊕ u`. -/
def uns : Set (o ⊕ s ⊕ u) := Set.range fun i => inr (inr i)

/-- A generator of the “to” complex. -/
def toGenerator : o ⊕ s → ↥((irr ∪ sta) : Set (o ⊕ s ⊕ u)) :=
  Sum.elim (fun i => ⟨inl i, Or.inl ⟨i, rfl⟩⟩) fun i => ⟨inr (inl i), Or.inr ⟨i, rfl⟩⟩

/-- A generator of the “from” complex. -/
def fromGenerator : o ⊕ u → ↥((irr ∪ uns) : Set (o ⊕ s ⊕ u)) :=
  Sum.elim (fun i => ⟨inl i, Or.inl ⟨i, rfl⟩⟩) fun i => ⟨inr (inr i), Or.inr ⟨i, rfl⟩⟩

variable (n nb m mb : o ⊕ s ⊕ u → o ⊕ s ⊕ u → R)

/-- The block of a matrix of counts between two kinds of generators. -/
def block {p q : Type*} (f : p → o ⊕ s ⊕ u) (g : q → o ⊕ s ⊕ u)
    (k : o ⊕ s ⊕ u → o ⊕ s ⊕ u → R) : Matrix p q R :=
  Matrix.of fun i j => k (f i) (g j)

/-- The inclusion of the irreducible generators. -/
abbrev ofO : o → o ⊕ s ⊕ u := inl

/-- The inclusion of the boundary stable generators. -/
abbrev ofS : s → o ⊕ s ⊕ u := inr ∘ inl

/-- The inclusion of the boundary unstable generators. -/
abbrev ofU : u → o ⊕ s ⊕ u := inr ∘ inr

omit [Fintype o] [Fintype s] in
/-- A sum over the boundary unstable generators. -/
lemma finsum_mem_uns (f : o ⊕ s ⊕ u → R) :
    ∑ᶠ c ∈ (uns : Set (o ⊕ s ⊕ u)), f c = ∑ i, f (inr (inr i)) := by
  rw [uns, finsum_mem_range (fun a b h => by simpa using h), finsum_eq_sum_of_fintype]

omit [Fintype o] [Fintype u] in
/-- A sum over the boundary stable generators. -/
lemma finsum_mem_sta (f : o ⊕ s ⊕ u → R) :
    ∑ᶠ c ∈ (sta : Set (o ⊕ s ⊕ u)), f c = ∑ i, f (inr (inl i)) := by
  rw [sta, finsum_mem_range (fun a b h => by simpa using h), finsum_eq_sum_of_fintype]

omit [Fintype o] [Fintype s] in
/-- In the blocks of the three kinds the “to” differential is the matrix of the source, read with
rows for the sources. -/
theorem check_blocks :
    (Matrix.of fun x y => checkMatrix irr sta uns n nb (toGenerator x) (toGenerator y)) =
      Matrix.fromBlocks (block ofO ofO n) (block ofO ofS n)
        (-(block ofS ofU nb * block ofU ofO n))
        (block ofS ofS nb - block ofS ofU nb * block ofU ofS n) := by
  ext x y
  rcases x with i | i <;> rcases y with j | j <;>
    simp [checkMatrix, toGenerator, block, Matrix.mul_apply, finsum_mem_uns, irr, sta,
      Matrix.sub_apply]

omit [Fintype o] [Fintype u] in
/-- In the blocks of the three kinds the “from” differential is the matrix of the source, read
with rows for the sources. -/
theorem hat_blocks :
    (Matrix.of fun x y => hatMatrix irr sta uns n nb (fromGenerator x) (fromGenerator y)) =
      Matrix.fromBlocks (block ofO ofO n) (-(block ofO ofS n * block ofS ofU nb))
        (block ofU ofO n) (-(block ofU ofU nb) - block ofU ofS n * block ofS ofU nb) := by
  ext x y
  rcases x with i | i <;> rcases y with j | j <;>
    simp [hatMatrix, fromGenerator, block, Matrix.mul_apply, finsum_mem_sta, irr, uns,
      Matrix.sub_apply]

/-- The identities of the one-dimensional moduli spaces, irreducible and reducible, make the “to”
differential square to zero. -/
theorem check_sq_eq_zero
    (h₁ : block ofO ofO n * block ofO ofO n =
      block ofO ofS n * block ofS ofU nb * block ofU ofO n)
    (h₂ : block ofO ofO n * block ofO ofS n + block ofO ofS n * block ofS ofS nb =
      block ofO ofS n * block ofS ofU nb * block ofU ofS n)
    (h₃ : block ofU ofO n * block ofO ofO n =
      block ofU ofU nb * block ofU ofO n + block ofU ofS n * block ofS ofU nb * block ofU ofO n)
    (h₄ : block ofU ofS nb + block ofU ofO n * block ofO ofS n + block ofU ofS n * block ofS ofS nb =
      block ofU ofU nb * block ofU ofS n + block ofU ofS n * block ofS ofU nb * block ofU ofS n)
    (h₅ : block ofS ofS nb * block ofS ofS nb + block ofS ofU nb * block ofU ofS nb = 0)
    (h₆ : block ofS ofU nb * block ofU ofU nb + block ofS ofS nb * block ofS ofU nb = 0) :
    (Matrix.of fun x y => checkMatrix irr sta uns n nb (toGenerator x) (toGenerator y)) *
      (Matrix.of fun x y => checkMatrix irr sta uns n nb (toGenerator x) (toGenerator y)) = 0 := by
  rw [check_blocks, Matrix.fromBlocks_multiply]
  set Doo := block ofO ofO n
  set Dos := block ofO ofS n
  set Duo := block ofU ofO n
  set Dus := block ofU ofS n
  set Bss := block ofS ofS nb
  set Bsu := block ofS ofU nb
  set Bus := block ofU ofS nb
  set Buu := block ofU ofU nb
  have h₆' : Bss * Bsu = -(Bsu * Buu) := eq_neg_of_add_eq_zero_right h₆
  have h₄' : Bus = Buu * Dus + Dus * Bsu * Dus - Duo * Dos - Dus * Bss := by
    rw [← h₄]; abel
  have e11 : Doo * Doo + Dos * -(Bsu * Duo) = 0 := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, h₁, add_neg_cancel]
  have e12 : Doo * Dos + Dos * (Bss - Bsu * Dus) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← add_sub_assoc, h₂, sub_self]
  have e21 : -(Bsu * Duo) * Doo + (Bss - Bsu * Dus) * -(Bsu * Duo) = 0 := by
    rw [Matrix.neg_mul, Matrix.mul_assoc, h₃, Matrix.mul_neg, Matrix.sub_mul,
      ← Matrix.mul_assoc Bss, h₆']
    simp only [Matrix.mul_add, Matrix.mul_assoc, Matrix.neg_mul]
    abel
  have e22 : -(Bsu * Duo) * Dos + (Bss - Bsu * Dus) * (Bss - Bsu * Dus) = 0 := by
    have h : Bsu * Bus = -(Bss * Bss) := eq_neg_of_add_eq_zero_right h₅
    rw [h₄', Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_add] at h
    rw [← sub_eq_zero] at h
    rw [← h]
    simp only [Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc, h₆']
    abel
  rw [e11, e12, e21, e22, Matrix.fromBlocks_zero]

/-- The same identities make the “from” differential square to zero. -/
theorem hat_sq_eq_zero
    (h₁ : block ofO ofO n * block ofO ofO n =
      block ofO ofS n * block ofS ofU nb * block ofU ofO n)
    (h₂ : block ofO ofO n * block ofO ofS n + block ofO ofS n * block ofS ofS nb =
      block ofO ofS n * block ofS ofU nb * block ofU ofS n)
    (h₃ : block ofU ofO n * block ofO ofO n =
      block ofU ofU nb * block ofU ofO n + block ofU ofS n * block ofS ofU nb * block ofU ofO n)
    (h₄ : block ofU ofS nb + block ofU ofO n * block ofO ofS n + block ofU ofS n * block ofS ofS nb =
      block ofU ofU nb * block ofU ofS n + block ofU ofS n * block ofS ofU nb * block ofU ofS n)
    (h₆ : block ofS ofU nb * block ofU ofU nb + block ofS ofS nb * block ofS ofU nb = 0)
    (h₇ : block ofU ofU nb * block ofU ofU nb + block ofU ofS nb * block ofS ofU nb = 0) :
    (Matrix.of fun x y => hatMatrix irr sta uns n nb (fromGenerator x) (fromGenerator y)) *
      (Matrix.of fun x y => hatMatrix irr sta uns n nb (fromGenerator x) (fromGenerator y)) =
      0 := by
  rw [hat_blocks, Matrix.fromBlocks_multiply]
  set Doo := block ofO ofO n
  set Dos := block ofO ofS n
  set Duo := block ofU ofO n
  set Dus := block ofU ofS n
  set Bss := block ofS ofS nb
  set Bsu := block ofS ofU nb
  set Bus := block ofU ofS nb
  set Buu := block ofU ofU nb
  have h₆' : Bsu * Buu = -(Bss * Bsu) := eq_neg_of_add_eq_zero_left h₆
  have h₄' : Bus = Buu * Dus + Dus * Bsu * Dus - Duo * Dos - Dus * Bss := by
    rw [← h₄]; abel
  have e11 : Doo * Doo + -(Dos * Bsu) * Duo = 0 := by
    rw [Matrix.neg_mul, h₁, add_neg_cancel]
  have e12 : Doo * -(Dos * Bsu) + -(Dos * Bsu) * (-Buu - Dus * Bsu) = 0 := by
    have h : Doo * Dos = Dos * Bsu * Dus - Dos * Bss := by rw [← h₂]; abel
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, ← Matrix.mul_assoc, h]
    simp only [Matrix.mul_assoc Dos Bsu Buu, h₆']
    simp only [Matrix.sub_mul, Matrix.mul_neg, ← Matrix.mul_assoc]
    abel
  have e21 : Duo * Doo + (-Buu - Dus * Bsu) * Duo = 0 := by
    rw [Matrix.sub_mul, Matrix.neg_mul, h₃]
    abel
  have e22 : Duo * -(Dos * Bsu) + (-Buu - Dus * Bsu) * (-Buu - Dus * Bsu) = 0 := by
    rw [h₄'] at h₇
    simp only [Matrix.sub_mul, Matrix.add_mul] at h₇
    rw [← h₇]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc]
    simp only [Matrix.mul_assoc Dus Bsu Buu, h₆']
    simp only [Matrix.mul_neg, ← Matrix.mul_assoc]
    abel
  rw [e11, e12, e21, e22, Matrix.fromBlocks_zero]

omit [Fintype o] [Fintype s] in
/-- The map of the “to” complex in blocks: the two boundary obstructed corrections compose a
reducible count first and a count with an interior point second. -/
theorem checkMap_blocks :
    (Matrix.of fun x y => checkMapMatrix irr sta uns n nb m mb (toGenerator x) (toGenerator y)) =
      Matrix.fromBlocks (block ofO ofO m) (block ofO ofS m)
        (-(block ofS ofU nb * block ofU ofO m + block ofS ofU mb * block ofU ofO n))
        (block ofS ofS mb -
          (block ofS ofU nb * block ofU ofS m + block ofS ofU mb * block ofU ofS n)) := by
  ext x y
  rcases x with i | i <;> rcases y with j | j <;>
    simp [checkMapMatrix, toGenerator, block, Matrix.mul_apply, finsum_mem_uns, irr, sta,
      Matrix.sub_apply, Finset.sum_add_distrib]

omit [Fintype o] [Fintype s] in
/-- The counts of the product cobordism, one constant trajectory at each generator, give the
identity of the “to” complex whatever the differentials are. -/
theorem checkMap_id [DecidableEq o] [DecidableEq s] [DecidableEq u] :
    (Matrix.of fun x y => checkMapMatrix irr sta uns n nb (fun a b => if a = b then 1 else 0)
      (fun a b => if a = b then 1 else 0) (toGenerator x) (toGenerator y)) =
      (1 : Matrix (o ⊕ s) (o ⊕ s) R) := by
  rw [checkMap_blocks]
  ext x y
  rcases x with i | i <;> rcases y with j | j <;>
    simp [block, Matrix.mul_apply, Matrix.one_apply]

section Modulo2

variable (n' nb' : o ⊕ s ⊕ u → o ⊕ s ⊕ u → ZMod 2)

omit [Fintype o] [Fintype s] in
/-- Modulo two the “to” differential is `[∂oo, ∂uo ∂̄su; ∂os, ∂̄ss + ∂us ∂̄su]`. -/
theorem check_blocks_zmod_two :
    (Matrix.of fun x y => checkMatrix irr sta uns n' nb' (toGenerator x) (toGenerator y)) =
      Matrix.fromBlocks (block ofO ofO n') (block ofO ofS n')
        (block ofS ofU nb' * block ofU ofO n')
        (block ofS ofS nb' + block ofS ofU nb' * block ofU ofS n') := by
  rw [check_blocks]
  ext x y
  rcases x with i | i <;> rcases y with j | j <;>
    simp [Matrix.sub_apply, ZMod.neg_eq_self_mod_two, CharTwo.sub_eq_add]

end Modulo2

section Interval

/-- The counts of the height `-x²` on the interval `[-1, 1]`: one interior maximum flowing to two
boundary stable minima, with opposite signs. -/
def intervalCount : Unit ⊕ Bool ⊕ Empty → Unit ⊕ Bool ⊕ Empty → ℤ
  | inl _, inr (inl true) => 1
  | inl _, inr (inl false) => -1
  | _, _ => 0

/-- On the interval the “to” differential sends the maximum to the difference of the minima, so
that it computes the homology of the interval. -/
theorem check_interval (b : Bool) :
    checkMatrix irr sta uns intervalCount 0 (toGenerator (inl ())) (toGenerator (inr b)) =
      bif b then 1 else -1 := by
  cases b <;> simp [checkMatrix, toGenerator, intervalCount, irr, sta]

/-- On the interval the “from” differential vanishes: the maximum is the fundamental class
relative to the boundary. -/
theorem hat_interval (x y : Unit ⊕ Empty) :
    hatMatrix irr sta uns intervalCount 0 (fromGenerator x) (fromGenerator y) = 0 := by
  rcases x with ⟨⟩ | x
  · rcases y with ⟨⟩ | y
    · simp [hatMatrix, fromGenerator, intervalCount, irr, uns]
    · exact y.elim
  · exact x.elim

end Interval

section Obstructed

/-- One generator of each kind. -/
abbrev Three : Type := Unit ⊕ Unit ⊕ Unit

/-- One trajectory with an interior point, from the boundary unstable to the irreducible
generator. -/
def obstructedCount : Three → Three → ℤ
  | inr (inr _), inl _ => 1
  | _, _ => 0

/-- One boundary obstructed trajectory. -/
def obstructedBoundaryCount : Three → Three → ℤ
  | inr (inl _), inr (inr _) => 1
  | _, _ => 0

/-- The broken trajectory through the boundary obstructed one enters the “to” differential with
sign minus. -/
theorem check_obstructed :
    checkMatrix irr sta uns obstructedCount obstructedBoundaryCount
      (toGenerator (inr ())) (toGenerator (inl ())) = -1 := by
  rw [show checkMatrix irr sta uns obstructedCount obstructedBoundaryCount
      (toGenerator (inr ())) (toGenerator (inl ())) =
    (Matrix.of fun x y => checkMatrix irr sta uns obstructedCount obstructedBoundaryCount
      (toGenerator x) (toGenerator y)) (inr ()) (inl ()) from rfl, check_blocks]
  simp [block, obstructedCount, obstructedBoundaryCount, Matrix.mul_apply]

/-- Counts of a cut down moduli space of all three relevant kinds. -/
def obstructedMap : Three → Three → ℤ
  | inl _, inl _ => 2
  | inr (inr _), inl _ => 7
  | _, _ => 0

/-- Reducible counts of a cut down moduli space. -/
def obstructedBoundaryMap : Three → Three → ℤ
  | inr (inl _), inr (inl _) => 2
  | inr (inl _), inr (inr _) => 5
  | _, _ => 0

/-- Both corrections of the map enter, with sign minus. -/
theorem checkMap_obstructed :
    checkMapMatrix irr sta uns obstructedCount obstructedBoundaryCount obstructedMap
      obstructedBoundaryMap (toGenerator (inr ())) (toGenerator (inl ())) = -12 := by
  rw [show checkMapMatrix irr sta uns obstructedCount obstructedBoundaryCount obstructedMap
      obstructedBoundaryMap (toGenerator (inr ())) (toGenerator (inl ())) =
    (Matrix.of fun x y => checkMapMatrix irr sta uns obstructedCount obstructedBoundaryCount
      obstructedMap obstructedBoundaryMap (toGenerator x) (toGenerator y)) (inr ()) (inl ())
    from rfl, checkMap_blocks]
  simp [block, obstructedCount, obstructedBoundaryCount, obstructedMap, obstructedBoundaryMap,
    Matrix.mul_apply]

/-- A trajectory with an interior point from the irreducible to the boundary stable generator. -/
def descendingCount : Three → Three → ℤ
  | inl _, inr (inl _) => 1
  | _, _ => 0

/-- One boundary obstructed trajectory and a reducible count among boundary unstable
generators. -/
def descendingBoundaryCount : Three → Three → ℤ
  | inr (inl _), inr (inr _) => 1
  | inr (inr _), inr (inr _) => 3
  | _, _ => 0

/-- In the “from” differential both the broken trajectory and the reducible one carry sign
minus. -/
theorem hat_obstructed :
    hatMatrix irr sta uns descendingCount descendingBoundaryCount
        (fromGenerator (inl ())) (fromGenerator (inr ())) = -1 ∧
      hatMatrix irr sta uns descendingCount descendingBoundaryCount
        (fromGenerator (inr ())) (fromGenerator (inr ())) = -3 := by
  constructor <;>
    simp [hatMatrix, fromGenerator, descendingCount, descendingBoundaryCount, finsum_mem_sta,
      irr, uns]

end Obstructed

section Homology

variable {G : Type*} [Fintype G] (k : G → G → R)

/-- A generator goes to the row of the matrix. -/
theorem matrixEndomorphism_single (x y : G) :
    matrixEndomorphism k (Finsupp.single x 1) y = k x y := by
  classical
  simp [matrixEndomorphism, finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply,
    Finsupp.single_apply]

omit [Fintype G] in
/-- The zero matrix gives the zero map. -/
lemma matrixEndomorphism_zero : matrixEndomorphism (0 : G → G → R) = 0 := by
  apply Finsupp.lhom_ext
  intro x r
  simp [matrixEndomorphism]

omit [Fintype G] in
/-- Without differential the homology is the free module on the generators. -/
theorem nonempty_matrixHomology_zero :
    Nonempty ((matrixHomology (0 : G → G → R)) ≃ₗ[R] (G →₀ R)) := by
  have h : LinearMap.ker (matrixEndomorphism (0 : G → G → R)) = ⊤ := by
    simp [matrixEndomorphism_zero]
  have h' : (LinearMap.range (matrixEndomorphism (0 : G → G → R))).submoduleOf
      (LinearMap.ker (matrixEndomorphism (0 : G → G → R))) = ⊥ := by
    simp [matrixEndomorphism_zero, Submodule.submoduleOf]
  exact ⟨(Submodule.quotEquivOfEqBot _ h').trans
    ((LinearEquiv.ofEq _ _ h).trans Submodule.topEquiv)⟩

/-- A differential `x₀ ↦ 2 x₁`. -/
def doubling (a : ℤ) : Fin 2 → Fin 2 → ℤ := fun x y => if x = 0 ∧ y = 1 then a else 0

/-- The map of the matrix `doubling a`. -/
lemma doubling_apply (a : ℤ) (v : Fin 2 →₀ ℤ) :
    matrixEndomorphism (doubling a) v = Finsupp.single 1 (v 0 * a) := by
  have h : v = Finsupp.single 0 (v 0) + Finsupp.single 1 (v 1) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [h]
  ext i
  fin_cases i <;>
    simp [matrixEndomorphism, doubling, finsum_eq_sum_of_fintype, Fin.sum_univ_two]

/-- The source generator goes to the multiple of the target. -/
theorem matrixEndomorphism_doubling :
    matrixEndomorphism (doubling 3) (Finsupp.single 0 1) = Finsupp.single 1 3 := by
  simp [doubling_apply]

/-- The complex with differential multiplication by two has homology of order two: the class of
the target is not zero and every class is killed by two. -/
theorem matrixHomology_doubling_two :
    (∃ z : matrixHomology (doubling 2), z ≠ 0) ∧
      ∀ z : matrixHomology (doubling 2), (2 : ℤ) • z = 0 := by
  constructor
  · refine ⟨Submodule.Quotient.mk ⟨Finsupp.single 1 1, by simp [doubling_apply]⟩, ?_⟩
    intro h
    obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
    have h1 := DFunLike.congr_fun ((doubling_apply 2 v).symm.trans hv) 1
    simp at h1
    omega
  · intro z
    induction z using Submodule.Quotient.induction_on with
    | _ z =>
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨Finsupp.single 0 (z.1 1), ?_⟩
      have hz := DFunLike.congr_fun ((doubling_apply 2 z.1).symm.trans z.2) 1
      have h0 : z.1 0 = 0 := by simpa using hz
      rw [doubling_apply]
      ext i
      fin_cases i <;> simp [h0]; ring

/-- An acyclic complex. -/
theorem matrixHomology_doubling_one : Subsingleton (matrixHomology (doubling 1)) := by
  suffices h : ∀ z : matrixHomology (doubling 1), z = 0 from ⟨fun a b => (h a).trans (h b).symm⟩
  intro z
  induction z using Submodule.Quotient.induction_on with
  | _ z =>
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨Finsupp.single 0 (z.1 1), ?_⟩
    have hz := DFunLike.congr_fun ((doubling_apply 1 z.1).symm.trans z.2) 1
    have h0 : z.1 0 = 0 := by simpa using hz
    rw [doubling_apply]
    ext i
    fin_cases i <;> simp [h0]

end Homology

section Tower

/-- The map `U` of the tower of the three-sphere: reducible generators indexed by the eigenvalues
in increasing order, each going to the one below. -/
def lowering (x y : ℤ) : ℤ := if y = x - 1 then 1 else 0

/-- The generators of the “to” complex of the three-sphere: the non-negative eigenvalues. -/
def level (i : ℕ) : ↥((∅ : Set ℤ) ∪ {j | 0 ≤ j}) := ⟨i, Or.inr (Int.natCast_nonneg i)⟩

/-- On the “to” complex of the three-sphere the map `U` lowers by one and kills the lowest
generator, although the reducible count goes on below it. -/
theorem checkMap_tower (i j : ℕ) :
    checkMapMatrix ∅ {j | 0 ≤ j} {j | j < 0} (0 : ℤ → ℤ → ℤ) 0 0 lowering (level i) (level j) =
      if j + 1 = i then 1 else 0 := by
  simp only [checkMapMatrix, level, lowering, Set.mem_empty_iff_false, Set.mem_ofPred_eq,
    Int.natCast_nonneg, if_true, if_false, Pi.zero_apply, mul_zero, add_zero]
  simp only [finsum_zero, sub_zero]
  exact if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl

/-- The matrix of the tower: each level goes to the one below. -/
def towerMatrix (i j : ℕ) : ℤ := if j + 1 = i then 1 else 0

/-- The matrix of the tower lowers a level by one. -/
lemma towerMatrix_succ (i : ℕ) :
    matrixEndomorphism towerMatrix (Finsupp.single (i + 1) 1) = Finsupp.single i 1 := by
  simp only [matrixEndomorphism, Finsupp.linearCombination_single, one_smul]
  rw [finsum_eq_single _ i]
  · simp [towerMatrix]
  · intro j hj
    simp [towerMatrix, hj]

/-- In the module of the tower the variable sends the class of a level to the class of the level
below, and each of these classes is not zero. -/
theorem matrixModuleHomology_tower (i : ℕ) :
    ∃ z w : matrixModuleHomology (0 : ℕ → ℕ → ℤ) towerMatrix,
      (Polynomial.X : ℤ[X]) • z = w ∧ w ≠ 0 := by
  have hcyc : ∀ v : ℕ →₀ ℤ, Module.AEval'.of (matrixEndomorphism towerMatrix) v ∈
      HeegaardFloer.stableCycles (matrixEndomorphism towerMatrix)
        (matrixEndomorphism (0 : ℕ → ℕ → ℤ)) := fun v P => by
    simp [matrixEndomorphism_zero]
  refine ⟨Submodule.Quotient.mk ⟨_, hcyc (Finsupp.single (i + 1) 1)⟩,
    Submodule.Quotient.mk ⟨_, hcyc (Finsupp.single i 1)⟩, ?_, ?_⟩
  · refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    show (Polynomial.X : ℤ[X]) • Module.AEval'.of _ _ = _
    rw [Module.AEval'.X_smul_of, towerMatrix_succ]
  · intro h
    have h' := (Submodule.Quotient.mk_eq_zero _).1 h
    rw [Submodule.submoduleOf, Submodule.mem_comap] at h'
    simp [matrixEndomorphism_zero] at h'

end Tower

section Cobordisms

variable {R : Type*} [CommRing R] {o s u o' s' u' : Type*}

/-- The counts between irreducible generators. -/
def oo (k : o ⊕ s ⊕ u → o' ⊕ s' ⊕ u' → R) : Matrix o o' R :=
  Matrix.of fun i j => k (inl i) (inl j)

/-- The counts from irreducible to boundary stable generators. -/
def os (k : o ⊕ s ⊕ u → o' ⊕ s' ⊕ u' → R) : Matrix o s' R :=
  Matrix.of fun i j => k (inl i) (inr (inl j))

/-- The counts from boundary unstable to irreducible generators. -/
def uo (k : o ⊕ s ⊕ u → o' ⊕ s' ⊕ u' → R) : Matrix u o' R :=
  Matrix.of fun i j => k (inr (inr i)) (inl j)

/-- The counts from boundary unstable to boundary stable generators. -/
def us (k : o ⊕ s ⊕ u → o' ⊕ s' ⊕ u' → R) : Matrix u s' R :=
  Matrix.of fun i j => k (inr (inr i)) (inr (inl j))

/-- The counts between boundary stable generators. -/
def ss (k : o ⊕ s ⊕ u → o' ⊕ s' ⊕ u' → R) : Matrix s s' R :=
  Matrix.of fun i j => k (inr (inl i)) (inr (inl j))

/-- The counts from boundary stable to boundary unstable generators. -/
def su (k : o ⊕ s ⊕ u → o' ⊕ s' ⊕ u' → R) : Matrix s u' R :=
  Matrix.of fun i j => k (inr (inl i)) (inr (inr j))

/-- The counts between boundary unstable generators. -/
def uu (k : o ⊕ s ⊕ u → o' ⊕ s' ⊕ u' → R) : Matrix u u' R :=
  Matrix.of fun i j => k (inr (inr i)) (inr (inr j))

/-- The classes of one kind of two manifolds together. -/
def both {A B : Type*} (K : Set A) (L : Set B) : Set (A ⊕ B) := inl '' K ∪ inr '' L

/-- The counts of rigid trajectories of two manifolds together. -/
def ends {A B : Type*} (k : A → A → R) (l : B → B → R) : A ⊕ B → A ⊕ B → R
  | inl a, inl a' => k a a'
  | inr b, inr b' => l b b'
  | _, _ => 0

/-- The counts of a cobordism, as counts of classes of its two ends together. -/
def across {A B : Type*} (k : A → B → R) : A ⊕ B → A ⊕ B → R
  | inl a, inr b => k a b
  | _, _ => 0

/-- A generator of the “to” complex of the first end. -/
def startGenerator : o ⊕ s →
    ↥((both irr irr ∪ both sta sta) : Set ((o ⊕ s ⊕ u) ⊕ (o' ⊕ s' ⊕ u'))) :=
  Sum.elim (fun i => ⟨inl (inl i), Or.inl (Or.inl ⟨_, ⟨i, rfl⟩, rfl⟩)⟩)
    fun i => ⟨inl (inr (inl i)), Or.inr (Or.inl ⟨_, ⟨i, rfl⟩, rfl⟩)⟩

/-- A generator of the “to” complex of the second end. -/
def endGenerator : o' ⊕ s' →
    ↥((both irr irr ∪ both sta sta) : Set ((o ⊕ s ⊕ u) ⊕ (o' ⊕ s' ⊕ u'))) :=
  Sum.elim (fun i => ⟨inr (inl i), Or.inl (Or.inr ⟨_, ⟨i, rfl⟩, rfl⟩)⟩)
    fun i => ⟨inr (inr (inl i)), Or.inr (Or.inr ⟨_, ⟨i, rfl⟩, rfl⟩)⟩

variable (n nb : o ⊕ s ⊕ u → o ⊕ s ⊕ u → R) (n' nb' : o' ⊕ s' ⊕ u' → o' ⊕ s' ⊕ u' → R)
  (m mb k kb : o ⊕ s ⊕ u → o' ⊕ s' ⊕ u' → R)

/-- The matrix of the map of a cobordism between two manifolds: both ends together are the manifold
whose classes the matrix takes. -/
def cobordismMatrix : Matrix (o ⊕ s) (o' ⊕ s') R :=
  Matrix.of fun x y => checkMapMatrix (both irr irr) (both sta sta) (both uns uns) (ends n n')
    (ends nb nb') (across m) (across mb) (startGenerator x) (endGenerator y)

variable [Fintype o] [Fintype s] [Fintype u] [Fintype o'] [Fintype s'] [Fintype u']

omit [Fintype o] [Fintype s] [Fintype o'] [Fintype s'] in
/-- For a cobordism between different manifolds the matrix is that of the source: the differentials
of the first manifold come before the counts of the cobordism, those of the second after them. -/
theorem cobordismMatrix_eq : cobordismMatrix n nb n' nb' m mb =
    Matrix.fromBlocks (oo m) (os m) (-(su nb * uo m + su mb * uo n'))
      (ss mb - (su nb * us m + su mb * us n')) := by
  have key : ∀ f : (o ⊕ s ⊕ u) ⊕ (o' ⊕ s' ⊕ u') → R, ∑ᶠ c ∈ both uns uns, f c =
      ∑ i, f (inl (inr (inr i))) + ∑ j, f (inr (inr (inr j))) := by
    intro f
    rw [both, finsum_mem_union]
    · rw [finsum_mem_image inl_injective.injOn, finsum_mem_image inr_injective.injOn,
        finsum_mem_uns, finsum_mem_uns]
    · rw [Set.disjoint_left]
      rintro _ ⟨a, -, rfl⟩ ⟨b, -, h⟩
      cases h
    · exact (Set.finite_range _).image _
    · exact (Set.finite_range _).image _
  ext x y
  simp only [cobordismMatrix, Matrix.of_apply, checkMapMatrix, key]
  rcases x with i | i <;> rcases y with j | j <;>
    simp [both, irr, sta, startGenerator, endGenerator, ends, across, oo, os, ss, su, uo, us,
      Matrix.mul_apply]

/-- The relations of the counts of rigid trajectories, `n` of all and `nb` of those in the boundary,
which the ends of the one-dimensional moduli spaces give, with signs. -/
structure TrajectoryRelations : Prop where
  /-- The ends between irreducible classes. -/
  oo_eq : oo n * oo n = os n * su nb * uo n
  /-- The ends from irreducible to boundary stable classes. -/
  os_eq : oo n * os n + os n * ss nb = os n * su nb * us n
  /-- The ends from boundary unstable to irreducible classes. -/
  uo_eq : uo n * oo n = (uu nb + us n * su nb) * uo n
  /-- The ends from boundary unstable to boundary stable classes. -/
  us_eq : us nb + uo n * os n + us n * ss nb = (uu nb + us n * su nb) * us n
  /-- The ends in the boundary between stable classes. -/
  ss_eq : ss nb * ss nb + su nb * us nb = 0
  /-- The ends in the boundary from stable to unstable classes. -/
  su_eq : ss nb * su nb + su nb * uu nb = 0
  /-- The ends in the boundary from unstable to stable classes. -/
  us_eq' : us nb * ss nb + uu nb * us nb = 0
  /-- The ends in the boundary between unstable classes. -/
  uu_eq : us nb * su nb + uu nb * uu nb = 0

/-- The relations of the counts `k` and `kb` over a family of cobordisms with the counts `m` and
`mb` over its boundary, which the ends of the one-dimensional moduli spaces give. The sign `ε` is
`1` for a family of even dimension, such as a point, and `-1` for one of odd dimension. -/
structure CobordismRelations (ε : R) : Prop where
  /-- The ends between irreducible classes. -/
  oo_eq : oo n * oo k - os n * (su nb * uo k + su kb * uo n') =
    ε • (oo k * oo n' - os k * su nb' * uo n') + oo m
  /-- The ends from irreducible to boundary stable classes. -/
  os_eq : oo n * os k + os n * ss kb - os n * (su nb * us k + su kb * us n') =
    ε • (oo k * os n' + os k * ss nb' - os k * su nb' * us n') + os m
  /-- The ends from boundary unstable to irreducible classes. -/
  uo_eq : uo n * oo k - (uu nb + us n * su nb) * uo k - (uu kb + us n * su kb) * uo n' =
    ε • (uo k * oo n' - us k * su nb' * uo n') + uo m
  /-- The ends from boundary unstable to boundary stable classes. -/
  us_eq : us kb + uo n * os k + us n * ss kb - (uu nb + us n * su nb) * us k -
      (uu kb + us n * su kb) * us n' =
    ε • (uo k * os n' + us k * ss nb' - us k * su nb' * us n') + us m
  /-- The ends in the boundary between stable classes. -/
  ss_eq : ss nb * ss kb + su nb * us kb = ε • (ss kb * ss nb' + su kb * us nb') + ss mb
  /-- The ends in the boundary from stable to unstable classes. -/
  su_eq : ss nb * su kb + su nb * uu kb = ε • (ss kb * su nb' + su kb * uu nb') + su mb

variable {n nb n' nb' m mb k kb}

/-- Under the relations both differentials square to zero. -/
theorem check_mul_self (h : TrajectoryRelations n nb) :
    (Matrix.of fun x y => checkMatrix irr sta uns n nb (toGenerator x) (toGenerator y)) *
        (Matrix.of fun x y => checkMatrix irr sta uns n nb (toGenerator x) (toGenerator y)) = 0 ∧
      (Matrix.of fun x y => hatMatrix irr sta uns n nb (fromGenerator x) (fromGenerator y)) *
        (Matrix.of fun x y => hatMatrix irr sta uns n nb (fromGenerator x) (fromGenerator y)) = 0 :=
  have h₃ := h.uo_eq.trans (Matrix.add_mul _ _ _)
  have h₄ := h.us_eq.trans (Matrix.add_mul _ _ _)
  have h₆ := (add_comm _ _).trans h.su_eq
  ⟨check_sq_eq_zero n nb h.oo_eq h.os_eq h₃ h₄ h.ss_eq h₆,
    hat_sq_eq_zero n nb h.oo_eq h.os_eq h₃ h₄ h₆ ((add_comm _ _).trans h.uu_eq)⟩

/-- **The map of a cobordism and the differentials**, for families of cobordisms. -/
theorem check_mul_cobordism {ε : R} (h : TrajectoryRelations n nb) (h' : TrajectoryRelations n' nb')
    (hk : CobordismRelations n nb n' nb' m mb k kb ε) :
    (Matrix.of fun x y => checkMatrix irr sta uns n nb (toGenerator x) (toGenerator y)) *
        cobordismMatrix n nb n' nb' k kb =
      ε • (cobordismMatrix n nb n' nb' k kb *
        Matrix.of fun x y => checkMatrix irr sta uns n' nb' (toGenerator x) (toGenerator y)) +
      cobordismMatrix n nb n' nb' m mb := by
  rw [check_blocks, check_blocks, cobordismMatrix_eq, cobordismMatrix_eq]
  change Matrix.fromBlocks (oo n) (os n) (-(su nb * uo n)) (ss nb - su nb * us n) * _ =
    ε • (_ * Matrix.fromBlocks (oo n') (os n') (-(su nb' * uo n')) (ss nb' - su nb' * us n')) + _
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul,
    Matrix.fromBlocks_add]
  have a₃ := congrArg (fun X => su nb * X) hk.uo_eq
  have a₄ := congrArg (fun X => su nb * X) hk.us_eq
  have b₃ := congrArg (fun X => su kb * X) h'.uo_eq
  have b₄ := congrArg (fun X => su kb * X) h'.us_eq
  have c₁ := congrArg (fun X => X * uo k) h.su_eq
  have c₂ := congrArg (fun X => X * us k) h.su_eq
  have d₁ := congrArg (fun X => X * uo n') hk.su_eq
  have d₂ := congrArg (fun X => X * us n') hk.su_eq
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.zero_mul,
    Matrix.smul_mul, Matrix.mul_smul] at a₃ a₄ b₃ b₄ c₁ c₂ d₁ d₂
  congr 1 <;> simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc]
  · have := hk.oo_eq
    simp only [Matrix.mul_add, ← Matrix.mul_assoc] at this
    linear_combination (norm := module) this
  · have := hk.os_eq
    simp only [Matrix.mul_add, ← Matrix.mul_assoc] at this
    linear_combination (norm := module) this
  · linear_combination (norm := module) -a₃ + ε • b₃ - c₁ - d₁
  · linear_combination (norm := module) -a₄ + ε • b₄ - c₂ - d₂ + hk.ss_eq

/-- **The map of a cobordism is a chain map**, if the counts satisfy the relations of the ends of
one-dimensional moduli spaces. -/
theorem check_comm_cobordism (h : TrajectoryRelations n nb) (h' : TrajectoryRelations n' nb')
    (hm : CobordismRelations n nb n' nb' 0 0 m mb 1) :
    (Matrix.of fun x y => checkMatrix irr sta uns n nb (toGenerator x) (toGenerator y)) *
        cobordismMatrix n nb n' nb' m mb =
      cobordismMatrix n nb n' nb' m mb *
        Matrix.of fun x y => checkMatrix irr sta uns n' nb' (toGenerator x) (toGenerator y) := by
  rw [check_mul_cobordism h h' hm, one_smul, cobordismMatrix_eq (m := 0)]
  ext x y
  rcases x with i | i <;> rcases y with j | j <;> simp [oo, os, su, ss, uo, us, Matrix.mul_apply]

/-- **A family over an interval is a chain homotopy** between the maps of its ends, `m` and `mb`
being the differences of their counts. -/
theorem check_homotopy_cobordism (h : TrajectoryRelations n nb) (h' : TrajectoryRelations n' nb')
    (hk : CobordismRelations n nb n' nb' m mb k kb (-1)) :
    (Matrix.of fun x y => checkMatrix irr sta uns n nb (toGenerator x) (toGenerator y)) *
        cobordismMatrix n nb n' nb' k kb +
      cobordismMatrix n nb n' nb' k kb *
        (Matrix.of fun x y => checkMatrix irr sta uns n' nb' (toGenerator x) (toGenerator y)) =
      cobordismMatrix n nb n' nb' m mb := by
  rw [check_mul_cobordism h h' hk, neg_one_smul, neg_add_cancel_comm]

end Cobordisms
end MonopoleFloer.FloerComplexSanity

end
