/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.CoordinateRing
import Canon.Lemmas.OblomkovRozansky.GaugeCoordinates
import Canon.Lemmas.OblomkovRozansky.Markov.Locus
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The thin space of the Markov step

On the gauge section of rank `n + 1` where the first column of `X` vanishes below the diagonal,
forgetting the first row of `Y₁` leaves a point of a thin space: the matrix `X`, the matrix `Y₂`,
the block of `Y₁` without its first row and column, and the vector.  The fibres are affine spaces
with the coordinates `(Y₁ - Y₂)₀c`, and the functions on the section are the polynomials in these
coordinates over the functions on the thin space.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.thinSpace n`: the thin space.
* `OblomkovRozansky.Markov.forgetThin n`: the map from the section.
* `OblomkovRozansky.Markov.thinRingEquiv n`: the functions on the section as polynomials over
  those on the thin space.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace MvPolynomial

namespace OblomkovRozansky.Markov

open FreeTriple (matrixPart)

variable {n : ℕ}

variable (n) in
/-- The roots of the first row. -/
def firstRowRoots : Finset (Root (n + 1) 1) :=
  Finset.univ.filter fun a => a.row = 0

theorem mem_firstRowRoots {a : Root (n + 1) 1} : a ∈ firstRowRoots n ↔ a.row = 0 := by
  simp [firstRowRoots]

theorem isWideClosed_firstRowRoots : IsWideClosed (firstRowRoots n) := fun _ ha _ hb _ =>
  mem_firstRowRoots.2 (le_antisymm (hb.trans (mem_firstRowRoots.1 ha).le) (Fin.zero_le _))

variable (n) in
/-- The section with `g₁ = g₂ = 1` at which the first column of `X` vanishes below the
diagonal. -/
def columnSection : BorelSpace Unit unitFunctions (n + 1) 1 :=
  gaugeSpace ∅ (firstRowRoots n) (fun _ ha => absurd ha (Finset.notMem_empty _))
    isWideClosed_firstRowRoots

theorem columnSection_firstColumn (y : (columnSection n).Point) : FirstColumn y.1.config.X :=
  fun i => y.2.2.2.2 ⟨0, 0, i.succ, Fin.succ_pos i⟩ (mem_firstRowRoots.2 rfl)

/-! ### The points -/

/-- A point of the thin space. -/
@[ext]
structure ThinPoint (n : ℕ) where
  /-- The matrix `X`. -/
  X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
  /-- The matrix of the second copy. -/
  Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
  /-- The matrix of the first copy without its first row and column. -/
  Y' : Matrix (Fin n) (Fin n) ℂ
  /-- The vector. -/
  v : Fin (n + 1) → ℂ
  firstColumn : FirstColumn X
  Y_strict : ∀ i j, j ≤ i → Y i j = 0
  Y'_strict : ∀ i j, j ≤ i → Y' i j = 0

instance : SMul (EquivGroup Unit (n + 1) 1) (ThinPoint n) where
  smul h z :=
    { X := ((h.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) •
        ((matrixPart h).val * z.X * ((matrixPart h)⁻¹).val)
      Y := ((h.2.2.1 ^ 2 * h.2.2.2 ^ 2 : ℂˣ) : ℂ) •
        ((matrixPart h).val * z.Y * ((matrixPart h)⁻¹).val)
      Y' := ((h.2.2.1 ^ 2 * h.2.2.2 ^ 2 : ℂˣ) : ℂ) •
        ((borelDropFirst (h.2.1 0) : GL (Fin n) ℂ).val * z.Y' *
          ((borelDropFirst (h.2.1 0) : GL (Fin n) ℂ)⁻¹).val)
      v := (h.2.2.1 : ℂ) • (matrixPart h).val *ᵥ z.v
      firstColumn := fun i => by
        rw [Matrix.smul_apply,
          firstColumn_conj (firstColumn_borel (h.2.1 0)).1 z.firstColumn i, smul_zero]
      Y_strict := fun i j hij => by
        rw [Matrix.smul_apply, conj_strict (h.2.1 0) z.Y_strict i j hij, smul_zero]
      Y'_strict := fun i j hij => by
        rw [Matrix.smul_apply, conj_strict _ z.Y'_strict i j hij, smul_zero] }

namespace ThinPoint

variable (h : EquivGroup Unit (n + 1) 1) (z : ThinPoint n)

theorem smul_X : (h • z).X = ((h.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) •
    ((matrixPart h).val * z.X * ((matrixPart h)⁻¹).val) :=
  rfl

theorem smul_Y : (h • z).Y = ((h.2.2.1 ^ 2 * h.2.2.2 ^ 2 : ℂˣ) : ℂ) •
    ((matrixPart h).val * z.Y * ((matrixPart h)⁻¹).val) :=
  rfl

theorem smul_Y' : (h • z).Y' = ((h.2.2.1 ^ 2 * h.2.2.2 ^ 2 : ℂˣ) : ℂ) •
    ((borelDropFirst (h.2.1 0) : GL (Fin n) ℂ).val * z.Y' *
      ((borelDropFirst (h.2.1 0) : GL (Fin n) ℂ)⁻¹).val) :=
  rfl

theorem smul_v : (h • z).v = (h.2.2.1 : ℂ) • (matrixPart h).val *ᵥ z.v :=
  rfl

end ThinPoint

/-- The point of the thin space below a point of the section. -/
def thinPoint (y : (columnSection n).Point) : ThinPoint n where
  X := y.1.config.X
  Y := y.1.config.Y 1
  Y' := (y.1.config.Y 0).submatrix Fin.succ Fin.succ
  v := y.1.v
  firstColumn := columnSection_firstColumn y
  Y_strict := y.1.config.Y_strict 1
  Y'_strict _ _ h := y.1.config.Y_strict 0 _ _ (Fin.succ_le_succ_iff.2 h)

/-- The coordinates on the fibres: the first row of `Y₁ - Y₂`. -/
def rowDifference (y : (columnSection n).Point) (c : Fin n) : ℂ :=
  upperDifference ⟨0, 0, c.succ, Fin.succ_pos c⟩ y.1

/-- A strictly upper triangular matrix with a given first row and a given block. -/
def rowBlock (a : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j => Fin.cases (Fin.cases 0 a j) (fun i' => Fin.cases 0 (B i') j) i

theorem rowBlock_strict (a : Fin n → ℂ) {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : ∀ i j, j ≤ i → B i j = 0) (i j : Fin (n + 1)) (h : j ≤ i) :
    rowBlock a B i j = 0 := by
  induction i using Fin.cases with
  | zero =>
    obtain rfl : j = 0 := le_antisymm h (Fin.zero_le _)
    rfl
  | succ i =>
    induction j using Fin.cases with
    | zero => rfl
    | succ j => exact hB i j (Fin.succ_le_succ_iff.1 h)

/-- The point of the section over a thin point with given coordinates. -/
def liftPoint (z : ThinPoint n) (w : Fin n → ℂ) : (columnSection n).Point :=
  ⟨⟨⟨z.X, fun _ => 1, ![rowBlock (fun c => z.Y 0 c.succ + w c) z.Y', z.Y], fun k i j h => by
      fin_cases k
      · exact rowBlock_strict _ z.Y'_strict i j h
      · exact z.Y_strict i j h⟩, z.v⟩,
    rfl, rfl, fun _ ha => absurd ha (Finset.notMem_empty _), fun a ha => by
      obtain ⟨c, hc⟩ := Fin.exists_succ_eq.2
        (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) a.row_lt_col))
      show z.X a.col a.row = 0
      rw [mem_firstRowRoots.1 ha, ← hc]
      exact z.firstColumn c⟩

variable (n) in
/-- **A point of the section is a thin point with the coordinates of the fibre.** -/
def thinPointEquiv : (columnSection n).Point ≃ ThinPoint n × (Fin n → ℂ) where
  toFun y := (thinPoint y, rowDifference y)
  invFun p := liftPoint p.1 p.2
  left_inv y := by
    refine Subtype.ext (FramedPoint.ext (ConfigPoint.ext rfl (funext fun k => ?_)
      (funext fun k => ?_)) rfl)
    · fin_cases k
      exacts [y.2.1.symm, y.2.2.1.symm]
    · fin_cases k
      · refine Matrix.ext fun i j => ?_
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact (y.1.config.Y_strict 0 0 0 le_rfl).symm
          | succ j =>
            show y.1.config.Y 1 0 j.succ + (y.1.config.Y 0 - y.1.config.Y 1) 0 j.succ = _
            simp
        | succ i =>
          induction j using Fin.cases with
          | zero => exact (y.1.config.Y_strict 0 _ _ (Fin.zero_le _)).symm
          | succ j => rfl
      · rfl
  right_inv p := by
    refine Prod.ext (ThinPoint.ext rfl rfl rfl rfl) (funext fun c => ?_)
    show p.1.Y 0 c.succ + p.2 c - p.1.Y 0 c.succ = p.2 c
    ring

theorem thinPoint_liftPoint (z : ThinPoint n) (w : Fin n → ℂ) : thinPoint (liftPoint z w) = z :=
  congrArg Prod.fst ((thinPointEquiv n).apply_symm_apply (z, w))

theorem rowDifference_liftPoint (z : ThinPoint n) (w : Fin n → ℂ) :
    rowDifference (liftPoint z w) = w :=
  congrArg Prod.snd ((thinPointEquiv n).apply_symm_apply (z, w))

theorem thinPoint_smul (h : EquivGroup Unit (n + 1) 1) (y : (columnSection n).Point) :
    thinPoint (h • y) = h • thinPoint y := by
  refine ThinPoint.ext rfl rfl ?_ rfl
  show (((h.2.2.1 ^ 2 * h.2.2.2 ^ 2 : ℂˣ) : ℂ) • ((h.2.1 0 : GL (Fin (n + 1)) ℂ).val *
    y.1.config.Y 0 * ((h.2.1 0 : GL (Fin (n + 1)) ℂ)⁻¹).val)).submatrix Fin.succ Fin.succ = _
  have hY : FirstColumn (y.1.config.Y 0) := fun i => y.1.config.Y_strict 0 _ _ (Fin.zero_le _)
  rw [Matrix.submatrix_smul, Pi.smul_apply, Pi.smul_apply,
    submatrix_succ_mul ((firstColumn_borel _).1.mul hY),
    submatrix_succ_mul (firstColumn_borel _).1]
  rfl

theorem thinPoint_surjective : Function.Surjective (thinPoint (n := n)) := fun z =>
  ⟨liftPoint z 0, thinPoint_liftPoint z 0⟩

instance : MulAction (EquivGroup Unit (n + 1) 1) (ThinPoint n) :=
  thinPoint_surjective.mulAction thinPoint thinPoint_smul

/-! ### The functions -/

/-- The pullback of functions to the section. -/
def thinPullback : (ThinPoint n → ℂ) →ₐ[ℂ] ((columnSection n).Point → ℂ) :=
  AlgHom.mk' { toFun := fun a y => a (thinPoint y), map_one' := rfl, map_mul' := fun _ _ => rfl,
               map_zero' := rfl, map_add' := fun _ _ => rfl } fun _ _ => rfl

variable (n) in
/-- The regular functions: those whose pullback to the section is regular. -/
def thinRing : Subalgebra ℂ (ThinPoint n → ℂ) :=
  (columnSection n).ring.comap thinPullback

theorem mem_thinRing {a : ThinPoint n → ℂ} :
    a ∈ thinRing n ↔ (fun y => a (thinPoint y)) ∈ (columnSection n).ring :=
  Iff.rfl

theorem framed_mem_columnSection {a : FramedPoint (n + 1) 2 → ℂ} (ha : a ∈ framedRing (n + 1) 2) :
    (fun y : (columnSection n).Point => a y.1) ∈ (columnSection n).ring :=
  ⟨a, ha, rfl⟩

theorem X_mem_thinRing (i j : Fin (n + 1)) : (fun z : ThinPoint n => z.X i j) ∈ thinRing n :=
  mem_thinRing.2 (framed_mem_columnSection (config_mem_framedRing (X_mem_configRing i j)))

theorem Y_mem_thinRing (i j : Fin (n + 1)) : (fun z : ThinPoint n => z.Y i j) ∈ thinRing n :=
  mem_thinRing.2 (framed_mem_columnSection (config_mem_framedRing (Y_mem_configRing 1 i j)))

theorem Y'_mem_thinRing (i j : Fin n) : (fun z : ThinPoint n => z.Y' i j) ∈ thinRing n :=
  mem_thinRing.2
    (framed_mem_columnSection (config_mem_framedRing (Y_mem_configRing 0 i.succ j.succ)))

theorem v_mem_thinRing (i : Fin (n + 1)) : (fun z : ThinPoint n => z.v i) ∈ thinRing n :=
  mem_thinRing.2 (framed_mem_columnSection (v_mem_framedRing i))

/-- An algebra with the entries contains the functions on the zero section. -/
theorem comp_liftPoint_mem_of {A : Subalgebra ℂ (ThinPoint n → ℂ)}
    (hX : ∀ i j, (fun z : ThinPoint n => z.X i j) ∈ A)
    (hY : ∀ i j, (fun z : ThinPoint n => z.Y i j) ∈ A)
    (hY' : ∀ i j, (fun z : ThinPoint n => z.Y' i j) ∈ A)
    (hv : ∀ i, (fun z : ThinPoint n => z.v i) ∈ A)
    {f : (columnSection n).Point → ℂ} (hf : f ∈ (columnSection n).ring) :
    (fun z => f (liftPoint z 0)) ∈ A := by
  obtain ⟨b, hb, rfl⟩ := hf
  show (fun z => b (liftPoint z 0).1) ∈ A
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨i, rfl⟩
    · induction ha using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ((⟨⟨i, j⟩, rfl⟩ | ⟨⟨k, i, j⟩, rfl⟩) | ⟨k, rfl⟩) | ⟨⟨k, i, j⟩, rfl⟩
        · exact hX i j
        · exact Subalgebra.algebraMap_mem _ ((1 : GL (Fin (n + 1)) ℂ).val i j)
        · exact Subalgebra.algebraMap_mem _ ((1 : GL (Fin (n + 1)) ℂ).val.det)⁻¹
        · fin_cases k
          · induction i using Fin.cases with
            | zero =>
              induction j using Fin.cases with
              | zero => exact zero_mem _
              | succ j =>
                show (fun z : ThinPoint n => z.Y 0 j.succ + 0) ∈ A
                simpa using hY 0 j.succ
            | succ i =>
              induction j using Fin.cases with
              | zero => exact zero_mem _
              | succ j => exact hY' i j
          · exact hY i j
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    · exact hv i
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The zero section is regular. -/
theorem comp_liftPoint_mem {f : (columnSection n).Point → ℂ} (hf : f ∈ (columnSection n).ring) :
    (fun z => f (liftPoint z 0)) ∈ thinRing n :=
  comp_liftPoint_mem_of X_mem_thinRing Y_mem_thinRing Y'_mem_thinRing v_mem_thinRing hf

theorem thinRing_smul {a : ThinPoint n → ℂ} (ha : a ∈ thinRing n) :
    (fun q : EquivGroup Unit (n + 1) 1 × ThinPoint n => a (q.1 • q.2)) ∈
      prodRing (equivGroupRing unitFunctions (n + 1) 1) (thinRing n) := by
  suffices ∀ g ∈ prodRing (equivGroupRing unitFunctions (n + 1) 1) (columnSection n).ring,
      (fun q : EquivGroup Unit (n + 1) 1 × ThinPoint n => g (q.1, liftPoint q.2 0)) ∈
        prodRing (equivGroupRing unitFunctions (n + 1) 1) (thinRing n) by
    have h := this _ ((columnSection n).regular_smul _ ha)
    have e : ∀ q : EquivGroup Unit (n + 1) 1 × ThinPoint n,
        thinPoint (q.1 • liftPoint q.2 0) = q.1 • q.2 := fun q => by
      rw [thinPoint_smul, thinPoint_liftPoint]
    simp only [← e]
    exact h
  intro g hg
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · exact fst_mem_prodRing hc
    · exact snd_mem_prodRing (comp_liftPoint_mem hc)
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

variable (n) in
/-- The thin space. -/
abbrev thinSpace : BorelSpace Unit unitFunctions (n + 1) 1 where
  Point := ThinPoint n
  ring := thinRing n
  variety := (columnSection n).variety.retract (fun _ => comp_liftPoint_mem) (fun _ h => h)
    fun z => thinPoint_liftPoint z 0
  regular_inv := fun _ _ => Algebra.mem_top
  regular_smul := fun _ => thinRing_smul

variable (n) in
/-- **Forgetting the first row of `Y₁`.** -/
def forgetThin : CopyMap (columnSection n) (thinSpace n) where
  toFun := thinPoint
  copies := id
  groupPart := MonoidHom.fst _ _
  groupPart_regular _ ha := Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨_, ha, rfl⟩)))
  regular _ ha := ha
  map_smul := thinPoint_smul

/-! ### Polynomials in the coordinates of the fibres -/

variable (n) in
/-- A function on the thin space as one on the section. -/
def pullThin : thinRing n →ₐ[ℂ] (columnSection n).ring :=
  AlgHom.mk' { toFun := fun a => ⟨fun y => a.1 (thinPoint y), a.2⟩, map_one' := rfl,
               map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
    fun _ _ => rfl

/-- A coordinate as a function. -/
def rowCoordinate (c : Fin n) : (columnSection n).ring :=
  ⟨fun y => rowDifference y c, framed_mem_columnSection (upperDifference_mem _)⟩

theorem rowCoordinate_apply (c : Fin n) (y : (columnSection n).Point) :
    (rowCoordinate c).1 y = rowDifference y c :=
  rfl

variable (n) in
/-- Polynomials in the coordinates over the functions on the thin space, as functions. -/
def thinPolynomial : MvPolynomial (Fin n) (thinRing n) →ₐ[ℂ] (columnSection n).ring :=
  aevalTower (pullThin n) rowCoordinate

theorem thinPolynomial_X (c : Fin n) : thinPolynomial n (MvPolynomial.X c) = rowCoordinate c :=
  aevalTower_X _ _ c

theorem thinPolynomial_C (a : thinRing n) : thinPolynomial n (C a) = pullThin n a :=
  aevalTower_C _ _ a

/-- The value of a polynomial at a point. -/
theorem thinPolynomial_apply (p : MvPolynomial (Fin n) (thinRing n))
    (y : (columnSection n).Point) :
    (thinPolynomial n p).1 y = eval₂ ((Pi.evalAlgHom ℂ (fun _ => ℂ) (thinPoint y)).comp
      (thinRing n).val).toRingHom (rowDifference y) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [thinPolynomial_C, eval₂_C]
    rfl
  | add p q hp hq => rw [map_add, eval₂_add, ← hp, ← hq]; rfl
  | mul_X p s hp => rw [map_mul, eval₂_mul, eval₂_X, ← hp, thinPolynomial_X]; rfl

theorem thinPolynomial_injective : Function.Injective (thinPolynomial n) := by
  intro p q h
  refine MvPolynomial.ext p q fun d => Subtype.ext (funext fun z => ?_)
  set φ := ((Pi.evalAlgHom ℂ (fun _ => ℂ) z).comp (thinRing n).val).toRingHom
  have e : map φ p = map φ q := MvPolynomial.funext fun w => by
    have hw := congrArg (fun a : (columnSection n).ring => a.1 (liftPoint z w)) h
    simp only [thinPolynomial_apply, thinPoint_liftPoint, rowDifference_liftPoint] at hw
    rw [eval_map, eval_map]
    exact hw
  simpa [coeff_map, φ] using congrArg (coeff d) e

theorem thinPolynomial_surjective : Function.Surjective (thinPolynomial n) := by
  suffices ∀ b ∈ framedRing (n + 1) 2, ∃ p, ∀ y, (thinPolynomial n p).1 y = b y.1 by
    rintro ⟨_, b, hb, rfl⟩
    exact (this b hb).imp fun p h => Subtype.ext (funext h)
  intro b hb
  have hC : ∀ a : thinRing n, ∀ y, (thinPolynomial n (C a)).1 y = a.1 (thinPoint y) := fun a y =>
    by rw [thinPolynomial_C]; rfl
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨f, hf, rfl⟩ | ⟨i, rfl⟩
    · induction hf using Algebra.adjoin_induction with
      | mem u hu =>
        rcases hu with ((⟨⟨i, j⟩, rfl⟩ | ⟨⟨k, i, j⟩, rfl⟩) | ⟨k, rfl⟩) | ⟨⟨k, i, j⟩, rfl⟩
        · exact ⟨C ⟨_, X_mem_thinRing i j⟩, hC _⟩
        · refine ⟨C (algebraMap ℂ _ ((1 : GL (Fin (n + 1)) ℂ).val i j)), fun y =>
            (hC _ y).trans ?_⟩
          fin_cases k <;> simp [y.2.1, y.2.2.1]
        · refine ⟨1, fun y => ?_⟩
          fin_cases k <;> simp [y.2.1, y.2.2.1]
        · fin_cases k
          · induction i using Fin.cases with
            | zero =>
              induction j using Fin.cases with
              | zero => exact ⟨0, fun y => by simp [y.1.config.Y_strict 0 0 0 le_rfl]⟩
              | succ j =>
                refine ⟨C ⟨_, Y_mem_thinRing 0 j.succ⟩ + MvPolynomial.X j, fun y => ?_⟩
                rw [map_add, Subalgebra.coe_add, Pi.add_apply, hC, thinPolynomial_X]
                show y.1.config.Y 1 0 j.succ + (y.1.config.Y 0 - y.1.config.Y 1) 0 j.succ = _
                simp
            | succ i =>
              induction j using Fin.cases with
              | zero => exact ⟨0, fun y => by simp [y.1.config.Y_strict 0 _ _ (Fin.zero_le _)]⟩
              | succ j => exact ⟨C ⟨_, Y'_mem_thinRing i j⟩, hC _⟩
          · exact ⟨C ⟨_, Y_mem_thinRing i j⟩, hC _⟩
      | algebraMap c => exact ⟨algebraMap ℂ _ c, fun y => by rw [AlgHom.commutes]; rfl⟩
      | add u v _ _ hu hv =>
        obtain ⟨p, hp⟩ := hu
        obtain ⟨q, hq⟩ := hv
        exact ⟨p + q, fun y => by rw [map_add, Subalgebra.coe_add, Pi.add_apply, hp, hq]; rfl⟩
      | mul u v _ _ hu hv =>
        obtain ⟨p, hp⟩ := hu
        obtain ⟨q, hq⟩ := hv
        exact ⟨p * q, fun y => by rw [map_mul, Subalgebra.coe_mul, Pi.mul_apply, hp, hq]; rfl⟩
    · exact ⟨C ⟨_, v_mem_thinRing i⟩, hC _⟩
  | algebraMap c => exact ⟨algebraMap ℂ _ c, fun y => by rw [AlgHom.commutes]; rfl⟩
  | add u v _ _ hu hv =>
    obtain ⟨p, hp⟩ := hu
    obtain ⟨q, hq⟩ := hv
    exact ⟨p + q, fun y => by rw [map_add, Subalgebra.coe_add, Pi.add_apply, hp, hq]; rfl⟩
  | mul u v _ _ hu hv =>
    obtain ⟨p, hp⟩ := hu
    obtain ⟨q, hq⟩ := hv
    exact ⟨p * q, fun y => by rw [map_mul, Subalgebra.coe_mul, Pi.mul_apply, hp, hq]; rfl⟩

variable (n) in
/-- **The functions on the section are the polynomials in the coordinates of the fibres over the
functions on the thin space.** -/
def thinRingEquiv : MvPolynomial (Fin n) (thinRing n) ≃ₐ[ℂ] (columnSection n).ring :=
  AlgEquiv.ofBijective (thinPolynomial n) ⟨thinPolynomial_injective, thinPolynomial_surjective⟩

end OblomkovRozansky.Markov
