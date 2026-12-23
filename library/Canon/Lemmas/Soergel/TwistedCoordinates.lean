import Canon.Lemmas.Soergel.RightCoordinates
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Twisted coordinates of complexes of graded bimodules

The model `Fm i j M` of the tensor product of the complex of a crossing with a complex `M` of
graded bimodules over `R = k[x_1, …, x_n]` consists of three copies of `M`, on which the left
multiplications and the differential act through matrices of polynomials, the entries acting on
`M` from the left.  This file describes complexes of this kind: a complex `T` has *twisted
coordinates* over `M` when it is a finite power of `M` on which the right multiplications and
the gradings are those of the copies of `M`, while the left multiplications and the differential
are given by matrices of polynomials acting on `M` from the left.  Twisted coordinates compose,
so every tower of models of crossings over `M` has twisted coordinates over `M`; over the
bimodule `R` they are right coordinates, for which the matrices of the left multiplications and
of the differential are the given ones.

## Main definitions

* `Soergel.DRep k n C`: degrees, a representation of `R` by matrices and a matrix, indexed by `C`.
* `Soergel.DRep.comp`: the composite of two such data.
* `Soergel.BimoduleComplex.TCoords T M D`: twisted coordinates of `T` over `M` with the data `D`.
* `Soergel.BimoduleComplex.tower w M`: the tower of the models of the crossings of the word `w`
  over `M`, and `Soergel.BimoduleComplex.TCoords.tower`, its twisted coordinates over `M`.
-/

noncomputable section

open MvPolynomial

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ}

section CommAeval

variable {A : Type*} [Ring A] [Algebra k A]

open scoped IsMulCommutative in
/-- The homomorphism of algebras from the polynomial ring in `n` variables that takes the
variables to `n` pairwise commuting elements of an algebra. -/
def commAeval (x : Fin n → A) (hx : ∀ i j, Commute (x i) (x j)) :
    MvPolynomial (Fin n) k →ₐ[k] A :=
  haveI := Algebra.isMulCommutative_adjoin k (s := Set.range x) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hx i j)
  (Algebra.adjoin k (Set.range x)).val.comp
    (MvPolynomial.aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)

@[simp]
theorem commAeval_X (x : Fin n → A) (hx : ∀ i j, Commute (x i) (x j)) (i : Fin n) :
    commAeval (k := k) x hx (X i) = x i := by
  simp [commAeval]

end CommAeval

/-- Degrees, a representation of the polynomial ring by matrices of polynomials and one more
matrix of polynomials, indexed by `C`: the data of a complex of graded bimodules that is free on
the right with basis `C`. -/
structure DRep (k : Type) [CommRing k] (n : ℕ) (C : Type) [Fintype C] [DecidableEq C] where
  /-- the internal degree of an index -/
  ideg : C → ℤ
  /-- the homological degree of an index -/
  hdeg : C → ℤ
  /-- the matrices of the left multiplications -/
  rep : MvPolynomial (Fin n) k →ₐ[k] Matrix C C (MvPolynomial (Fin n) k)
  /-- the matrix of the differential -/
  diff : Matrix C C (MvPolynomial (Fin n) k)

namespace DRep

variable {C C' : Type} [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']

variable (k n) in
/-- The data of the bimodule `R` itself: one index, of degrees zero. -/
def unit : DRep k n Unit where
  ideg _ := 0
  hdeg _ := 0
  rep := Matrix.scalarAlgHom Unit k
  diff := 0

/-- The composite of two data: the entries of the matrices of the first are replaced by their
matrices under the representation of the second, and the matrix of the second is added with the
sign of the homological degree of the first. -/
def comp (D : DRep k n C) (D' : DRep k n C') : DRep k n (C × C') where
  ideg x := D.ideg x.1 + D'.ideg x.2
  hdeg x := D.hdeg x.1 + D'.hdeg x.2
  rep := (Matrix.compAlgEquiv C C' (MvPolynomial (Fin n) k) k).toAlgHom.comp
    (D'.rep.mapMatrix.comp D.rep)
  diff := Matrix.of fun x y => D'.rep (D.diff x.1 y.1) x.2 y.2 +
    if x.1 = y.1 then (((D.hdeg x.1).negOnePow : ℤ) : k) • D'.diff x.2 y.2 else 0

theorem comp_rep_apply (D : DRep k n C) (D' : DRep k n C') (f : MvPolynomial (Fin n) k)
    (x y : C × C') : (D.comp D').rep f x y = D'.rep (D.rep f x.1 y.1) x.2 y.2 := rfl

theorem comp_diff_apply (D : DRep k n C) (D' : DRep k n C') (x y : C × C') :
    (D.comp D').diff x y = D'.rep (D.diff x.1 y.1) x.2 y.2 +
      if x.1 = y.1 then (((D.hdeg x.1).negOnePow : ℤ) : k) • D'.diff x.2 y.2 else 0 := rfl

end DRep

namespace BimoduleComplex

/-- The left action of a variable is the left multiplication by this variable. -/
theorem lact_X (M : BimoduleComplex k n) (i : Fin n) (m : M.carrier) :
    lact M (X i) m = M.xl i m := by
  simp [lact]

/-- On the bimodule `R` the left action is the multiplication. -/
theorem lact_regular (f m : MvPolynomial (Fin n) k) :
    lact (regular k n) f (ofPoly m) = ofPoly (f * m) := by
  induction f using MvPolynomial.induction_on generalizing m with
  | C c => rw [lact_C, MvPolynomial.C_mul', map_smul]
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, add_mul, map_add]
  | mul_X p i hp => rw [lact_mul_X, regular_xl_ofPoly, hp, mul_assoc]

variable {C C' : Type} [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']

/-- Twisted coordinates of a complex of graded bimodules `T` over a complex `M`, with the data
`D`: a linear bijection of `T` with the vectors of elements of `M` indexed by `C`, under which
the right multiplications act on every coordinate, the left multiplication by `x_p` acts through
the matrix `D.rep (x_p)` and the differential through the matrix `D.diff`, the polynomials
acting on `M` from the left, plus the differential of `M` on every coordinate with the sign of
the homological degree of the coordinate; the gradings are those of `M`, shifted by the degrees
of the coordinates. -/
structure TCoords (T M : BimoduleComplex k n) (D : DRep k n C) where
  /-- the coordinates -/
  equiv : T.carrier ≃ₗ[k] (C → M.carrier)
  equiv_xr : ∀ p y c, equiv (T.xr p y) c = M.xr p (equiv y c)
  equiv_xl : ∀ p y c, equiv (T.xl p y) c = ∑ c', lact M (D.rep (X p) c c') (equiv y c')
  equiv_d : ∀ y c, equiv (T.d y) c = ∑ c', lact M (D.diff c c') (equiv y c') +
    (((D.hdeg c).negOnePow : ℤ) : k) • M.d (equiv y c)
  mem_piece_iff : ∀ a b y, y ∈ T.piece a b ↔
    ∀ c, equiv y c ∈ M.piece (a - D.ideg c) (b - D.hdeg c)

namespace TCoords

variable {T N M : BimoduleComplex k n} {D : DRep k n C} {D' : DRep k n C'}

/-- In twisted coordinates the left action of every polynomial is given by its matrix. -/
theorem equiv_lact (κ : TCoords T M D) (f : MvPolynomial (Fin n) k) (y : T.carrier) (c : C) :
    κ.equiv (lact T f y) c = ∑ c', lact M (D.rep f c c') (κ.equiv y c') := by
  induction f using MvPolynomial.induction_on generalizing y c with
  | C r =>
    rw [lact_C, map_smul, Pi.smul_apply, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    simp only [Matrix.algebraMap_matrix_apply, MvPolynomial.algebraMap_eq]
    rw [Finset.sum_eq_single c]
    · rw [if_pos rfl, lact_C]
    · intro c' _ h
      rw [if_neg (Ne.symm h), map_zero, LinearMap.zero_apply]
    · intro h
      exact absurd (Finset.mem_univ c) h
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, map_add, Pi.add_apply, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [map_add, Matrix.add_apply, map_add, LinearMap.add_apply]
  | mul_X p i hp =>
    rw [lact_mul_X, hp]
    simp only [κ.equiv_xl, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c'' _ => ?_
    rw [map_mul, Matrix.mul_apply, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [map_mul]
    rfl

/-- The twisted coordinates of a complex over itself. -/
def refl (M : BimoduleComplex k n) : TCoords M M (DRep.unit k n) where
  equiv := (LinearEquiv.funUnique Unit k M.carrier).symm
  equiv_xr _ _ _ := rfl
  equiv_xl p y c := by
    rw [Fintype.sum_unique]
    show M.xl p y = lact M (Matrix.scalar Unit (X p) c default) y
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq, lact_X]
  equiv_d y c := by
    rw [Fintype.sum_unique]
    show M.d y = lact M ((0 : Matrix Unit Unit (MvPolynomial (Fin n) k)) c default) y +
      ((((0 : ℤ)).negOnePow : ℤ) : k) • M.d y
    simp
  mem_piece_iff a b y := by
    show y ∈ M.piece a b ↔ ∀ _ : Unit, y ∈ M.piece (a - 0) (b - 0)
    simp

/-- Twisted coordinates compose: coordinates of `T` over `N` and of `N` over `M` give
coordinates of `T` over `M`, with the composite data. -/
def comp (κ : TCoords T N D) (κ' : TCoords N M D') : TCoords T M (D.comp D') where
  equiv :=
    { toFun := fun y x => κ'.equiv (κ.equiv y x.1) x.2
      map_add' := fun y z => by
        funext x
        simp
      map_smul' := fun r y => by
        funext x
        simp
      invFun := fun v => κ.equiv.symm fun c => κ'.equiv.symm fun c' => v (c, c')
      left_inv := fun y => by simp
      right_inv := fun v => by
        funext x
        simp }
  equiv_xr p y x := by
    show κ'.equiv (κ.equiv (T.xr p y) x.1) x.2 = M.xr p (κ'.equiv (κ.equiv y x.1) x.2)
    rw [κ.equiv_xr, κ'.equiv_xr]
  equiv_xl p y x := by
    show κ'.equiv (κ.equiv (T.xl p y) x.1) x.2 =
      ∑ z : C × C', lact M ((D.comp D').rep (X p) x z) (κ'.equiv (κ.equiv y z.1) z.2)
    rw [κ.equiv_xl, map_sum, Finset.sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [κ'.equiv_lact]
    rfl
  equiv_d y x := by
    show κ'.equiv (κ.equiv (T.d y) x.1) x.2 =
      ∑ z : C × C', lact M ((D.comp D').diff x z) (κ'.equiv (κ.equiv y z.1) z.2) +
        ((((D.comp D').hdeg x).negOnePow : ℤ) : k) • M.d (κ'.equiv (κ.equiv y x.1) x.2)
    have h1 : κ.equiv (T.d y) x.1 = ∑ c, lact N (D.diff x.1 c) (κ.equiv y c) +
        (((D.hdeg x.1).negOnePow : ℤ) : k) • N.d (κ.equiv y x.1) := κ.equiv_d y x.1
    rw [h1, map_add, Pi.add_apply, map_sum, Finset.sum_apply, map_smul, Pi.smul_apply,
      κ'.equiv_d, smul_add, ← add_assoc, Fintype.sum_prod_type]
    congr 1
    · rw [Finset.smul_sum]
      have e : ∀ c c', lact M ((D.comp D').diff x (c, c')) (κ'.equiv (κ.equiv y c) c') =
          lact M (D'.rep (D.diff x.1 c) x.2 c') (κ'.equiv (κ.equiv y c) c') +
          if x.1 = c then (((D.hdeg x.1).negOnePow : ℤ) : k) •
            lact M (D'.diff x.2 c') (κ'.equiv (κ.equiv y x.1) c') else 0 := by
        intro c c'
        rw [DRep.comp_diff_apply, map_add, LinearMap.add_apply]
        congr 1
        split_ifs with h
        · rw [map_smul, LinearMap.smul_apply, h]
        · rw [map_zero, LinearMap.zero_apply]
      simp only [e, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [κ'.equiv_lact]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c' _ => ?_
        rw [Finset.sum_ite_eq]
        simp
    · rw [smul_smul]
      congr 1
      show _ = ((((D.hdeg x.1 + D'.hdeg x.2).negOnePow : ℤ)) : k)
      rw [Int.negOnePow_add]
      push_cast
      rfl
  mem_piece_iff a b y := by
    rw [κ.mem_piece_iff]
    constructor
    · intro h x
      have := (κ'.mem_piece_iff _ _ _).1 (h x.1) x.2
      show κ'.equiv (κ.equiv y x.1) x.2 ∈
        M.piece (a - (D.ideg x.1 + D'.ideg x.2)) (b - (D.hdeg x.1 + D'.hdeg x.2))
      rwa [← sub_sub, ← sub_sub]
    · intro h c
      rw [κ'.mem_piece_iff]
      intro c'
      have := h (c, c')
      rwa [sub_sub, sub_sub]

end TCoords

end BimoduleComplex

/-! ### The models of the two crossings -/

section Crossing

variable {C : Type} [Fintype C] [DecidableEq C]

/-- The matrices `a + e N`, for polynomials `a` and scalars `e`, commute with each other. -/
theorem commute_smul_one_add_smul (N : Matrix C C (MvPolynomial (Fin n) k))
    (a b : MvPolynomial (Fin n) k) (e e' : k) :
    Commute (a • (1 : Matrix C C (MvPolynomial (Fin n) k)) + e • N) (b • 1 + e' • N) := by
  have h1 : ∀ (f : MvPolynomial (Fin n) k) (B : Matrix C C (MvPolynomial (Fin n) k)),
      Commute (f • (1 : Matrix C C (MvPolynomial (Fin n) k))) B := by
    intro f B
    show f • (1 : Matrix C C (MvPolynomial (Fin n) k)) * B = B * f • 1
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  exact ((h1 a _).add_right (h1 a _)).add_left
    (((h1 b _).symm).add_right (((Commute.refl N).smul_left e).smul_right e'))

/-- The representation of the polynomial ring under which the variable `x_p` acts by
`x_p + ε_p N`, where `ε_p` is `1` for `p = i`, `-1` for `p = j` and `0` otherwise. -/
def crossRep (N : Matrix C C (MvPolynomial (Fin n) k)) (i j : Fin n) :
    MvPolynomial (Fin n) k →ₐ[k] Matrix C C (MvPolynomial (Fin n) k) :=
  commAeval (fun p => (X p : MvPolynomial (Fin n) k) • (1 : Matrix C C (MvPolynomial (Fin n) k)) +
    BimoduleComplex.eps k i j p • N) (fun _ _ => commute_smul_one_add_smul N _ _ _ _)

theorem crossRep_X (N : Matrix C C (MvPolynomial (Fin n) k)) (i j p : Fin n) :
    crossRep N i j (X p) = (X p : MvPolynomial (Fin n) k) •
      (1 : Matrix C C (MvPolynomial (Fin n) k)) + BimoduleComplex.eps k i j p • N :=
  commAeval_X _ _ p

variable (k) in
/-- The data of the model `Fm i j M` over `M`: the first index is the copy of `M`, of degrees
`(1, -1)`, the other two are the copies of `M` in the model of the Bott–Samelson bimodule. -/
def DRep.fm (i j : Fin n) : DRep k n (Fin 3) where
  ideg := ![1, -1, 1]
  hdeg := ![-1, 0, 0]
  rep := crossRep !![0, 0, 0; 0, -X i, -(X i * X j); 0, 1, X j] i j
  diff := !![0, 0, 0; -X j, 0, 0; 1, 0, 0]

variable (k) in
/-- The data of the model `Fp i j M` over `M`: the first two indices are the copies of `M` in
the model of the Bott–Samelson bimodule, the third is the copy of `M` of degrees `(-1, 1)`. -/
def DRep.fp (i j : Fin n) : DRep k n (Fin 3) where
  ideg := ![-1, 1, -1]
  hdeg := ![0, 0, 1]
  rep := crossRep !![-X i, -(X i * X j), 0; 1, X j, 0; 0, 0, 0] i j
  diff := !![0, 0, 0; 0, 0, 0; 1, X i, 0]

namespace BimoduleComplex

/-- The three components of an element of `Fm i j M`. -/
def fmEquiv (i j : Fin n) (M : BimoduleComplex k n) :
    (Fm i j M).carrier ≃ₗ[k] (Fin 3 → M.carrier) where
  toFun u := ![Fm.p0 i j u, Fm.p1 i j u, Fm.p2 i j u]
  map_add' u v := by
    funext c
    fin_cases c <;> simp
  map_smul' r u := by
    funext c
    fin_cases c <;> simp
  invFun v := Fm.i0 i j (v 0) + Fm.i1 i j (v 1) + Fm.i2 i j (v 2)
  left_inv u := by
    refine Fm.ext ?_ ?_ ?_ <;>
      simp [Fm.p0_i0, Fm.p0_i1, Fm.p0_i2, Fm.p1_i0, Fm.p1_i1, Fm.p1_i2, Fm.p2_i0, Fm.p2_i1,
        Fm.p2_i2]
  right_inv v := by
    funext c
    fin_cases c <;>
      simp [Fm.p0_i0, Fm.p0_i1, Fm.p0_i2, Fm.p1_i0, Fm.p1_i1, Fm.p1_i2, Fm.p2_i0, Fm.p2_i1,
        Fm.p2_i2]

/-- The twisted coordinates of the model `Fm i j M` over `M`. -/
def TCoords.fm (i j : Fin n) (M : BimoduleComplex k n) : TCoords (Fm i j M) M (DRep.fm k i j) where
  equiv := fmEquiv i j M
  equiv_xr p y c := by
    fin_cases c <;> rfl
  equiv_xl p y c := by
    rw [Fin.sum_univ_three]
    fin_cases c
    · simp [fmEquiv, DRep.fm, crossRep_X, Fm.p0_xl, lact_X]
    · simp [fmEquiv, DRep.fm, crossRep_X, Fm.p1_xl, lact_X]
      module
    · simp [fmEquiv, DRep.fm, crossRep_X, Fm.p2_xl, lact_X]
      module
  equiv_d y c := by
    rw [Fin.sum_univ_three]
    fin_cases c
    · simp [fmEquiv, DRep.fm, Fm.p0_d]
    · simp [fmEquiv, DRep.fm, Fm.p1_d, lact_X]
    · simp [fmEquiv, DRep.fm, Fm.p2_d]
  mem_piece_iff a b y := by
    rw [Fm.mem_piece_iff]
    constructor
    · rintro ⟨h0, h1, h2⟩ c
      fin_cases c
      · simpa [fmEquiv, DRep.fm] using h0
      · simpa [fmEquiv, DRep.fm] using h1
      · simpa [fmEquiv, DRep.fm] using h2
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · simpa [fmEquiv, DRep.fm] using h 0
      · simpa [fmEquiv, DRep.fm] using h 1
      · simpa [fmEquiv, DRep.fm] using h 2

/-- The three components of an element of `Fp i j M`. -/
def fpEquiv (i j : Fin n) (M : BimoduleComplex k n) :
    (Fp i j M).carrier ≃ₗ[k] (Fin 3 → M.carrier) where
  toFun u := ![Fp.p0 i j u, Fp.p1 i j u, Fp.p2 i j u]
  map_add' u v := by
    funext c
    fin_cases c <;> simp
  map_smul' r u := by
    funext c
    fin_cases c <;> simp
  invFun v := Fp.i0 i j (v 0) + Fp.i1 i j (v 1) + Fp.i2 i j (v 2)
  left_inv u := by
    refine Fp.ext ?_ ?_ ?_ <;>
      simp [Fp.p0_i0, Fp.p0_i1, Fp.p0_i2, Fp.p1_i0, Fp.p1_i1, Fp.p1_i2, Fp.p2_i0, Fp.p2_i1,
        Fp.p2_i2]
  right_inv v := by
    funext c
    fin_cases c <;>
      simp [Fp.p0_i0, Fp.p0_i1, Fp.p0_i2, Fp.p1_i0, Fp.p1_i1, Fp.p1_i2, Fp.p2_i0, Fp.p2_i1,
        Fp.p2_i2]

/-- The twisted coordinates of the model `Fp i j M` over `M`. -/
def TCoords.fp (i j : Fin n) (M : BimoduleComplex k n) : TCoords (Fp i j M) M (DRep.fp k i j) where
  equiv := fpEquiv i j M
  equiv_xr p y c := by
    fin_cases c <;> rfl
  equiv_xl p y c := by
    rw [Fin.sum_univ_three]
    fin_cases c
    · simp [fpEquiv, DRep.fp, crossRep_X, Fp.p0_xl, lact_X]
      module
    · simp [fpEquiv, DRep.fp, crossRep_X, Fp.p1_xl, lact_X]
      module
    · simp [fpEquiv, DRep.fp, crossRep_X, Fp.p2_xl, lact_X]
  equiv_d y c := by
    rw [Fin.sum_univ_three]
    fin_cases c
    · simp [fpEquiv, DRep.fp, Fp.p0_d]
    · simp [fpEquiv, DRep.fp, Fp.p1_d]
    · simp [fpEquiv, DRep.fp, Fp.p2_d, lact_X]
      module
  mem_piece_iff a b y := by
    rw [Fp.mem_piece_iff]
    constructor
    · rintro ⟨h0, h1, h2⟩ c
      fin_cases c
      · simpa [fpEquiv, DRep.fp] using h0
      · simpa [fpEquiv, DRep.fp] using h1
      · simpa [fpEquiv, DRep.fp] using h2
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · simpa [fpEquiv, DRep.fp] using h 0
      · simpa [fpEquiv, DRep.fp] using h 1
      · simpa [fpEquiv, DRep.fp] using h 2

end BimoduleComplex

end Crossing

/-! ### Towers of models of crossings -/

section Tower

variable (k) in
/-- The data of the model of a crossing, given by its two strands and its sign: `Fm` for the
sign `true` and `Fp` for the sign `false`. -/
def DRep.cross : Fin n × Fin n × Bool → DRep k n (Fin 3)
  | (i, j, true) => DRep.fm k i j
  | (i, j, false) => DRep.fp k i j

/-- The index set of the coordinates of a tower of models of crossings: one of three indices for
every crossing. -/
def towerIdx : List (Fin n × Fin n × Bool) → Type
  | [] => Unit
  | _ :: w => towerIdx w × Fin 3

instance towerIdx.fintype : ∀ w : List (Fin n × Fin n × Bool), Fintype (towerIdx w)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: w => letI := towerIdx.fintype w; inferInstanceAs (Fintype (towerIdx w × Fin 3))

instance towerIdx.decidableEq : ∀ w : List (Fin n × Fin n × Bool), DecidableEq (towerIdx w)
  | [] => inferInstanceAs (DecidableEq Unit)
  | _ :: w => letI := towerIdx.decidableEq w; inferInstanceAs (DecidableEq (towerIdx w × Fin 3))

variable (k) in
/-- The data of the tower of the models of the crossings of a word. -/
def DRep.tower : (w : List (Fin n × Fin n × Bool)) → DRep k n (towerIdx w)
  | [] => DRep.unit k n
  | ℓ :: w => (DRep.tower w).comp (DRep.cross k ℓ)

namespace BimoduleComplex

/-- The model of the tensor product of the complex of a crossing, given by its two strands and
its sign, with a complex `M`: `Fm i j M` for the sign `true` and `Fp i j M` for the sign
`false`. -/
def attach : Fin n × Fin n × Bool → BimoduleComplex k n → BimoduleComplex k n
  | (i, j, true), M => Fm i j M
  | (i, j, false), M => Fp i j M

/-- The twisted coordinates of the model of a crossing over `M`. -/
def TCoords.cross : (ℓ : Fin n × Fin n × Bool) → (M : BimoduleComplex k n) →
    TCoords (attach ℓ M) M (DRep.cross k ℓ)
  | (i, j, true), M => TCoords.fm i j M
  | (i, j, false), M => TCoords.fp i j M

/-- The tower of the models of the crossings of a word over a complex `M`: the first crossing of
the word is applied to `M` first. -/
def tower : List (Fin n × Fin n × Bool) → BimoduleComplex k n → BimoduleComplex k n
  | [], M => M
  | ℓ :: w, M => tower w (attach ℓ M)

/-- The twisted coordinates of the tower of the models of the crossings of a word over `M`. -/
def TCoords.tower : (w : List (Fin n × Fin n × Bool)) → (M : BimoduleComplex k n) →
    TCoords (tower w M) M (DRep.tower k w)
  | [], M => TCoords.refl M
  | ℓ :: w, M => (TCoords.tower w (attach ℓ M)).comp (TCoords.cross ℓ M)

end BimoduleComplex

end Tower

/-! ### Twisted coordinates over the polynomial ring are right coordinates -/

namespace BimoduleComplex

namespace TCoords

variable {C : Type} [Fintype C] [DecidableEq C] {T : BimoduleComplex k n} {D : DRep k n C}

/-- An element of the bimodule `R` has bidegree `(a, b)` when it is a homogeneous polynomial of
degree `a`, and zero unless `b = 0`. -/
theorem mem_regular_piece_iff (a b : ℤ) (m : (regular k n).carrier) :
    m ∈ (regular k n).piece a b ↔
      (b ≠ 0 → (m : MvPolynomial (Fin n) k) = 0) ∧ (m : MvPolynomial (Fin n) k) ∈ polyPiece k n a := by
  show (m : MvPolynomial (Fin n) k) ∈ (if b = 0 then polyPiece k n a else ⊥) ↔ _
  by_cases h : b = 0
  · rw [if_pos h]
    exact ⟨fun hm => ⟨fun hne => absurd h hne, hm⟩, fun hm => hm.2⟩
  · rw [if_neg h]
    constructor
    · intro hm
      have hm0 : (m : MvPolynomial (Fin n) k) = 0 :=
        (Submodule.mem_bot (R := k) (M := MvPolynomial (Fin n) k)).1 hm
      exact ⟨fun _ => hm0, hm0 ▸ zero_mem _⟩
    · intro hm
      exact (Submodule.mem_bot (R := k) (M := MvPolynomial (Fin n) k)).2 (hm.1 h)

/-- Twisted coordinates over the bimodule `R` are right coordinates. -/
def toRCoords (κ : TCoords T (regular k n) D) : RCoords T C where
  ideg := D.ideg
  hdeg := D.hdeg
  equiv := κ.equiv
  equiv_xr p y := by
    funext c
    exact κ.equiv_xr p y c
  mem_piece_iff a b y := by
    rw [κ.mem_piece_iff]
    exact forall_congr' fun c => (mem_regular_piece_iff _ _ _).trans
      ⟨fun h => ⟨fun hne => h.1 (fun h0 => hne (by omega)), h.2⟩,
        fun h => ⟨fun hne => h.1 (fun h0 => hne (by omega)), h.2⟩⟩

/-- The matrix of the left action of a polynomial in the right coordinates is the given one. -/
theorem toRCoords_matOf_lact (κ : TCoords T (regular k n) D) (f : MvPolynomial (Fin n) k) :
    κ.toRCoords.matOf κ.toRCoords (lact T f) = D.rep f := by
  refine Matrix.ext fun c' c => ?_
  rw [RCoords.matOf_apply]
  show κ.equiv (lact T f (κ.toRCoords.unitVec c)) c' = _
  rw [κ.equiv_lact, Finset.sum_eq_single c]
  · have h : κ.equiv (κ.toRCoords.unitVec c) c = ofPoly (1 : MvPolynomial (Fin n) k) := by
      have := congrFun (κ.toRCoords.equiv_unitVec c) c
      rwa [Pi.single_eq_same] at this
    rw [h, lact_regular, mul_one]
    rfl
  · intro c'' _ hne
    have h : κ.equiv (κ.toRCoords.unitVec c) c'' = 0 := by
      have := congrFun (κ.toRCoords.equiv_unitVec c) c''
      rwa [Pi.single_eq_of_ne hne] at this
    rw [h, map_zero]
  · intro h
    exact absurd (Finset.mem_univ c) h

/-- The matrix of the left multiplication by a variable in the right coordinates is the given
one. -/
theorem toRCoords_leftMat (κ : TCoords T (regular k n) D) (p : Fin n) :
    κ.toRCoords.leftMat p = D.rep (X p) := by
  rw [← toRCoords_matOf_lact, RCoords.leftMat]
  congr 1
  exact LinearMap.ext fun y => (lact_X T p y).symm

/-- The matrix of the differential in the right coordinates is the given one. -/
theorem toRCoords_diffMat (κ : TCoords T (regular k n) D) : κ.toRCoords.diffMat = D.diff := by
  refine Matrix.ext fun c' c => ?_
  show κ.equiv (T.d (κ.toRCoords.unitVec c)) c' = _
  rw [κ.equiv_d, regular_d_apply, smul_zero, add_zero, Finset.sum_eq_single c]
  · have h : κ.equiv (κ.toRCoords.unitVec c) c = ofPoly (1 : MvPolynomial (Fin n) k) := by
      have := congrFun (κ.toRCoords.equiv_unitVec c) c
      rwa [Pi.single_eq_same] at this
    rw [h, lact_regular, mul_one]
    rfl
  · intro c'' _ hne
    have h : κ.equiv (κ.toRCoords.unitVec c) c'' = 0 := by
      have := congrFun (κ.toRCoords.equiv_unitVec c) c''
      rwa [Pi.single_eq_of_ne hne] at this
    rw [h, map_zero]
  · intro h
    exact absurd (Finset.mem_univ c) h

end TCoords

end BimoduleComplex

end Soergel
