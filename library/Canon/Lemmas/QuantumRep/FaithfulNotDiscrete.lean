/-
A faithful representation of the surface group of genus three whose image is not discrete.
-/
import Canon.Lemmas.QuantumRep.RightAngledHexagon
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# A faithful representation that is not discrete

The surface group of genus three is a subgroup of index two of the group of genus two of the
right-angled hexagon, so it is represented faithfully.  Let `C` be the matrix of the curve round
its first handle.  Conjugation of that handle with `1 + s C`, which commutes with `C`, gives a
representation for every real `s`.  The matrix of an element other than the identity is central for
finitely many `s` only, because its entries are polynomials in `s` up to a power of the
determinant, so all but countably many of these representations are faithful.  For `s` near `1/970`
an element of infinite order has a fixed point in the upper half-plane, and the image is not
discrete.

## Main definitions

* `QuantumRep.SUn.Hexagon.cover`: the map of the surface group of genus three to that of genus two.
* `QuantumRep.SUn.Hexagon.foldedRep`: the representations with the first handle conjugated.

## Main results

* `QuantumRep.SUn.Hexagon.cover_injective`: the map of the surface groups is injective.
* `QuantumRep.SUn.Hexagon.exists_faithful_not_discrete`: there is a faithful representation with
  a relator polygon of positive area whose image is not discrete.
-/

open UpperHalfPlane FlatConnection
open scoped MatrixGroups Real Polynomial

noncomputable section

namespace QuantumRep.SUn.Hexagon

/-! ### The double cover of genus three -/

/-- The surface group of genus three. -/
abbrev SurfaceThree : Type := PresentedGroup {FreeGroup.mk (surfaceWord 3)}

/-- The value of the relator of genus three. -/
theorem lift_surfaceWord_three {G : Type*} [Group G] (f : Fin 3 × Fin 2 → G) :
    FreeGroup.lift f (FreeGroup.mk (surfaceWord 3)) =
      f (0, 0) * f (0, 1) * (f (0, 0))⁻¹ * (f (0, 1))⁻¹ *
        (f (1, 0) * f (1, 1) * (f (1, 0))⁻¹ * (f (1, 1))⁻¹) *
        (f (2, 0) * f (2, 1) * (f (2, 0))⁻¹ * (f (2, 1))⁻¹) := by
  simp [FreeGroup.lift_mk, surfaceWord, List.finRange_succ, mul_assoc]

/-- The generators of a subgroup of index two of the surface group of genus two. -/
def coverValue : Fin 3 × Fin 2 → SurfaceTwo
  | (0, j) => PresentedGroup.of (0, j)
  | (1, 0) => a₂
  | (1, 1) => b₂ * b₂
  | (2, j) => b₂ * PresentedGroup.of (0, j) * b₂⁻¹

/-- They have the relation of genus three. -/
theorem coverValue_relation :
    ∀ r ∈ ({FreeGroup.mk (surfaceWord 3)} : Set (FreeGroup (Fin 3 × Fin 2))),
      FreeGroup.lift coverValue r = 1 := by
  rintro r rfl
  rw [lift_surfaceWord_three]
  have h : a₂ * b₂ * a₂⁻¹ = (a₁ * b₁ * a₁⁻¹ * b₁⁻¹)⁻¹ * b₂ := by
    rw [← mul_inv_eq_iff_eq_mul]
    exact (inv_eq_of_mul_eq_one_right relation).symm
  calc _ = a₁ * b₁ * a₁⁻¹ * b₁⁻¹ * (a₂ * b₂ * a₂⁻¹) * (a₂ * b₂ * a₂⁻¹) * b₂⁻¹ *
        (a₁ * b₁ * a₁⁻¹ * b₁⁻¹) * b₂⁻¹ := by
        simp only [coverValue, a₁, b₁]
        group
    _ = 1 := by rw [h]; group

/-- The map of the surface group of genus three to that of genus two. -/
def cover : SurfaceThree →* SurfaceTwo :=
  PresentedGroup.toGroup coverValue_relation

/-- The generator number `x` of genus three. -/
abbrev gen (x : Fin 3 × Fin 2) : SurfaceThree := PresentedGroup.of x

/-- The relation of the surface group of genus three. -/
theorem relation_three : gen (0, 0) * gen (0, 1) * (gen (0, 0))⁻¹ * (gen (0, 1))⁻¹ *
    (gen (1, 0) * gen (1, 1) * (gen (1, 0))⁻¹ * (gen (1, 1))⁻¹) *
    (gen (2, 0) * gen (2, 1) * (gen (2, 0))⁻¹ * (gen (2, 1))⁻¹) = 1 := by
  rw [← lift_surfaceWord_three]
  have h := PresentedGroup.one_of_mem (rels := {FreeGroup.mk (surfaceWord 3)})
    (Set.mem_singleton _)
  rwa [← show FreeGroup.lift gen = PresentedGroup.mk {FreeGroup.mk (surfaceWord 3)} from
    FreeGroup.ext_hom _ _ fun x => by simp [PresentedGroup.of]] at h

/-- The factor by which a generator of genus two moves the points of a sheet. -/
def sheetValue : Fin 2 × Fin 2 → Bool → SurfaceThree
  | (0, j), false => gen (0, j)
  | (0, j), true => (gen (1, 1))⁻¹ * gen (2, j) * gen (1, 1)
  | (1, 0), false => gen (1, 0)
  | (1, 0), true => (gen (1, 1))⁻¹ * (gen (2, 0) * gen (2, 1) * (gen (2, 0))⁻¹ *
      (gen (2, 1))⁻¹)⁻¹ * gen (1, 1) * gen (1, 0)
  | (1, 1), false => 1
  | (1, 1), true => gen (1, 1)

/-- The sheet to which a generator of genus two moves a sheet: only `b₂` exchanges the two. -/
def otherSheet (x : Fin 2 × Fin 2) (q : Bool) : Bool :=
  if x = (1, 1) then !q else q

/-- The permutation of two sheets over the group of genus three by a generator of genus two. -/
def sheetPerm (x : Fin 2 × Fin 2) : Equiv.Perm (Bool × SurfaceThree) where
  toFun p := (otherSheet x p.1, sheetValue x p.1 * p.2)
  invFun p := (otherSheet x p.1, (sheetValue x (otherSheet x p.1))⁻¹ * p.2)
  left_inv p := by
    have h : otherSheet x (otherSheet x p.1) = p.1 := by unfold otherSheet; split_ifs <;> simp
    exact Prod.ext h (by simp only [h, inv_mul_cancel_left])
  right_inv p := by
    have h : otherSheet x (otherSheet x p.1) = p.1 := by unfold otherSheet; split_ifs <;> simp
    exact Prod.ext h (mul_inv_cancel_left _ _)

/-- How a generator moves a point. -/
theorem sheetPerm_apply (x : Fin 2 × Fin 2) (q : Bool) (k : SurfaceThree) :
    sheetPerm x (q, k) = (otherSheet x q, sheetValue x q * k) := rfl

/-- How the inverse of a generator moves a point. -/
theorem sheetPerm_inv_apply (x : Fin 2 × Fin 2) (q : Bool) (k : SurfaceThree) :
    (sheetPerm x)⁻¹ (q, k) = (otherSheet x q, (sheetValue x (otherSheet x q))⁻¹ * k) := rfl

/-- The permutations have the relation of genus two. -/
theorem sheetPerm_relation :
    ∀ r ∈ ({FreeGroup.mk (surfaceWord 2)} : Set (FreeGroup (Fin 2 × Fin 2))),
      FreeGroup.lift sheetPerm r = 1 := by
  rintro r rfl
  have e : FreeGroup.lift sheetPerm (FreeGroup.mk (surfaceWord 2)) =
      sheetPerm (0, 0) * sheetPerm (0, 1) * (sheetPerm (0, 0))⁻¹ * (sheetPerm (0, 1))⁻¹ *
        (sheetPerm (1, 0) * sheetPerm (1, 1) * (sheetPerm (1, 0))⁻¹ * (sheetPerm (1, 1))⁻¹) := by
    simp [FreeGroup.lift_mk, surfaceWord, List.finRange_succ, mul_assoc]
  rw [e]
  refine Equiv.ext fun ⟨q, k⟩ => ?_
  simp only [Equiv.Perm.mul_apply, sheetPerm_apply, sheetPerm_inv_apply, Equiv.Perm.one_apply]
  rcases q with _ | _
  · refine Prod.ext rfl (Eq.trans ?_ (one_mul k))
    simp only [otherSheet, sheetValue]
    rw [← relation_three]
    simp [mul_assoc]
  · refine Prod.ext rfl ?_
    simp [otherSheet, sheetValue, mul_assoc]

/-- The surface group of genus two permutes the sheets. -/
def sheetHom : SurfaceTwo →* Equiv.Perm (Bool × SurfaceThree) :=
  PresentedGroup.toGroup sheetPerm_relation

/-- On the base sheet the subgroup acts by translation. -/
theorem sheetHom_cover (y k : SurfaceThree) :
    sheetHom (cover y) (false, k) = (false, y * k) := by
  have gen' : ∀ (x : Fin 3 × Fin 2) (k : SurfaceThree),
      sheetHom (cover (gen x)) (false, k) = (false, gen x * k) := by
    intro x k
    have h : ∀ y, sheetHom (PresentedGroup.of y) = sheetPerm y := fun y =>
      PresentedGroup.toGroup.of _
    obtain ⟨i, j⟩ := x
    fin_cases i
    · simp [cover, coverValue, h, sheetPerm_apply, otherSheet, sheetValue]
    · fin_cases j <;>
        simp [cover, coverValue, h, sheetPerm_apply, otherSheet, sheetValue, a₂, b₂]
    · simp only [cover, coverValue, PresentedGroup.toGroup.of, map_mul, map_inv, h, b₂,
        Equiv.Perm.mul_apply, sheetPerm_apply, sheetPerm_inv_apply]
      simp [otherSheet, sheetValue, mul_assoc]
  induction y using PresentedGroup.induction_on with
  | _ w =>
    induction w using FreeGroup.induction_on generalizing k with
    | C1 => simp
    | of x => exact gen' x k
    | inv_of x hx =>
      rw [map_inv, map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq]
      erw [gen']
      exact Prod.ext rfl (mul_inv_cancel_left _ k).symm
    | mul u v hu hv =>
      rw [map_mul, map_mul, map_mul, Equiv.Perm.mul_apply, hv, hu, mul_assoc]

/-- The map is injective. -/
theorem cover_injective : Function.Injective cover := by
  rw [injective_iff_map_eq_one]
  intro y hy
  have h := sheetHom_cover y 1
  rw [hy, map_one, Equiv.Perm.one_apply, mul_one, Prod.mk.injEq] at h
  exact h.2.symm

/-! ### Folding the surface along a curve -/

/-- The matrix of the curve that cuts off the first handle. -/
def boundaryCurve : SL(2, ℝ) :=
  genMatrix (0, 0) * genMatrix (0, 1) * (genMatrix (0, 0))⁻¹ * (genMatrix (0, 1))⁻¹

/-- The matrices `1 + s C` commute with the matrix `C` of the curve. -/
def bend (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 + s • boundaryCurve.1

/-- Conjugation with an invertible matrix. -/
def conjHom (g : GL (Fin 2) ℝ) : SL(2, ℝ) →* SL(2, ℝ) where
  toFun a := ⟨g.1 * a.1 * g⁻¹.1, by
    rw [Matrix.det_mul, Matrix.det_mul, a.2, mul_one, ← Matrix.det_mul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, Matrix.det_one]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext <|
    show g.1 * (a.1 * b.1) * g⁻¹.1 = g.1 * a.1 * g⁻¹.1 * (g.1 * b.1 * g⁻¹.1) by
      simp only [mul_assoc, Units.inv_mul_cancel_left]

open Classical in
/-- Conjugation with the matrix `1 + s C`, if it is invertible. -/
def fold (s : ℝ) : SL(2, ℝ) →* SL(2, ℝ) :=
  if h : (bend s).det ≠ 0 then conjHom (.mkOfDetNeZero (bend s) h) else MonoidHom.id _

/-- The value of the conjugation. -/
theorem det_smul_fold {s : ℝ} (h : (bend s).det ≠ 0) (a : SL(2, ℝ)) :
    (bend s).det • (fold s a).1 = bend s * a.1 * (bend s).adjugate := by
  have e : (bend s).det • (bend s)⁻¹ = (bend s).adjugate := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ h, one_smul]
  rw [fold, dif_pos h, ← e, Matrix.mul_smul]
  exact congrArg (fun M => (bend s).det • (bend s * a.1 * M))
    (Matrix.coe_units_inv (Matrix.GeneralLinearGroup.mkOfDetNeZero (bend s) h))

/-- The matrix of the curve is fixed. -/
theorem fold_boundaryCurve (s : ℝ) : fold s boundaryCurve = boundaryCurve := by
  by_cases h : (bend s).det = 0
  · simp [fold, h]
  have hc : bend s * boundaryCurve.1 = boundaryCurve.1 * bend s := by
    simp [bend, add_mul, mul_add]
  refine Subtype.ext (smul_right_injective _ h ?_)
  change (bend s).det • (fold s boundaryCurve).1 = _
  rw [det_smul_fold h, hc, mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, mul_one]

/-- A homomorphism of the surface group of genus three stays one if an endomorphism that fixes the
image of the curve round the first handle is applied to that handle. -/
theorem foldedHandle_relation {G : Type*} [Group G] (φ : SurfaceThree →* G) (f : G →* G)
    (hf : f (φ (gen (0, 0) * gen (0, 1) * (gen (0, 0))⁻¹ * (gen (0, 1))⁻¹)) =
      φ (gen (0, 0) * gen (0, 1) * (gen (0, 0))⁻¹ * (gen (0, 1))⁻¹)) :
    ∀ r ∈ ({FreeGroup.mk (surfaceWord 3)} : Set (FreeGroup (Fin 3 × Fin 2))),
      FreeGroup.lift (fun x => if x.1 = 0 then f (φ (gen x)) else φ (gen x)) r = 1 := by
  rintro r rfl
  rw [lift_surfaceWord_three, if_pos rfl, if_pos rfl, if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide)]
  rw [← map_inv, ← map_inv, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
    ← map_mul, ← map_mul, hf, ← map_one φ, ← relation_three]
  simp only [map_mul, map_inv]

/-- The restriction of the representation of genus two. -/
def coverRep : SurfaceThree →* SL(2, ℝ) :=
  surfaceRep.comp cover

/-- The curve round the first handle. -/
theorem coverRep_boundary :
    coverRep (gen (0, 0) * gen (0, 1) * (gen (0, 0))⁻¹ * (gen (0, 1))⁻¹) = boundaryCurve := by
  have h (j : Fin 2) : coverRep (gen (0, j)) = genMatrix (0, j) := by
    rw [coverRep, MonoidHom.comp_apply, cover, PresentedGroup.toGroup.of, coverValue, surfaceRep,
      PresentedGroup.toGroup.of]
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, h, h, boundaryCurve]

/-- The representation of the surface group of genus three with the first handle folded. -/
def foldedRep (s : ℝ) : SurfaceThree →* SL(2, ℝ) :=
  PresentedGroup.toGroup (foldedHandle_relation coverRep (fold s) (by
    rw [coverRep_boundary, fold_boundaryCurve]))

/-- The values of the representation at the generators. -/
theorem foldedRep_gen (s : ℝ) (x : Fin 3 × Fin 2) : foldedRep s (gen x) =
    if x.1 = 0 then fold s (coverRep (gen x)) else coverRep (gen x) :=
  PresentedGroup.toGroup.of _

/-- The evaluation of a matrix of polynomials. -/
def evalMatrix (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ[X] →+* Matrix (Fin 2) (Fin 2) ℝ :=
  (Polynomial.evalRingHom s).mapMatrix

/-- The matrix `1 + X C` of polynomials. -/
def bendPolynomial : Matrix (Fin 2) (Fin 2) ℝ[X] :=
  1 + (Polynomial.X : ℝ[X]) • boundaryCurve.1.map (Polynomial.C : ℝ → ℝ[X])

/-- Up to a power of the determinant of `1 + s C` the entries of the representation are
polynomials in `s`. -/
theorem exists_polynomial (y : SurfaceThree) : ∃ (m : ℕ) (N : Matrix (Fin 2) (Fin 2) ℝ[X]),
    ∀ s, (bend s).det ≠ 0 → (bend s).det ^ m • (foldedRep s y).1 = evalMatrix s N := by
  have hconst (a : SL(2, ℝ)) (s : ℝ) : a.1 = evalMatrix s (a.1.map (Polynomial.C : ℝ → ℝ[X])) := by
    ext i j
    simp [evalMatrix]
  have hbend (s : ℝ) :
      bend s = evalMatrix s bendPolynomial := by
    rw [bend, bendPolynomial, map_add, map_one]
    congr 1
    ext i j
    simpa [evalMatrix] using mul_comm s _
  have hadj (s : ℝ) (N : Matrix (Fin 2) (Fin 2) ℝ[X]) :
      (evalMatrix s N).adjugate = evalMatrix s N.adjugate :=
    (RingHom.map_adjugate (Polynomial.evalRingHom s) N).symm
  have hgen (x : Fin 3 × Fin 2) : ∃ (m : ℕ) (N : Matrix (Fin 2) (Fin 2) ℝ[X]), ∀ s,
      (bend s).det ≠ 0 → (bend s).det ^ m • (foldedRep s (gen x)).1 = evalMatrix s N := by
    by_cases hx : x.1 = 0
    · refine ⟨1, bendPolynomial *
        (coverRep (gen x)).1.map (Polynomial.C : ℝ → ℝ[X]) *
          bendPolynomial.adjugate, fun s hs => ?_⟩
      rw [pow_one, foldedRep_gen, if_pos hx, det_smul_fold hs, map_mul, map_mul, ← hadj, ← hbend,
        ← hconst]
    · refine ⟨0, (coverRep (gen x)).1.map (Polynomial.C : ℝ → ℝ[X]), fun s _ => ?_⟩
      rw [pow_zero, one_smul, foldedRep_gen, if_neg hx, ← hconst]
  have hinv {y : SurfaceThree} (hy : ∃ (m : ℕ) (N : Matrix (Fin 2) (Fin 2) ℝ[X]), ∀ s,
      (bend s).det ≠ 0 → (bend s).det ^ m • (foldedRep s y).1 = evalMatrix s N) :
      ∃ (m : ℕ) (N : Matrix (Fin 2) (Fin 2) ℝ[X]), ∀ s,
        (bend s).det ≠ 0 → (bend s).det ^ m • (foldedRep s y⁻¹).1 = evalMatrix s N := by
    obtain ⟨m, N, h⟩ := hy
    refine ⟨m, N.adjugate, fun s hs => ?_⟩
    rw [← hadj, ← h s hs, Matrix.adjugate_smul, map_inv, Matrix.SpecialLinearGroup.coe_inv]
    simp
  induction y using PresentedGroup.induction_on with
  | _ w =>
    induction w using FreeGroup.induction_on with
    | C1 => exact ⟨0, 1, fun s _ => by simp⟩
    | of x => exact hgen x
    | inv_of x _ => exact hinv (hgen x)
    | mul u v hu hv =>
      obtain ⟨m, N, h⟩ := hu
      obtain ⟨m', N', h'⟩ := hv
      refine ⟨m + m', N * N', fun s hs => ?_⟩
      rw [map_mul (evalMatrix s), ← h s hs, ← h' s hs, map_mul, map_mul,
        Matrix.SpecialLinearGroup.coe_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_add]

/-- Only the identity has a central matrix. -/
theorem eq_one_of_coverRep_mem_center {y : SurfaceThree}
    (hy : coverRep y ∈ Subgroup.center SL(2, ℝ)) : y = 1 := by
  refine cover_injective (Eq.trans ?_ (map_one cover).symm)
  refine eq_one_of_surfaceRep_smul_mem_interior fun i => ?_
  obtain ⟨r, hr, hrx⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hy
  have h0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by rintro rfl; simp at hr)
  have e : coverRep y • centrePoint = centrePoint := by
    ext1
    rw [coe_specialLinearGroup_apply]
    simp [← hrx, h0]
  exact (congrArg (side i) e).symm ▸ side_centrePoint i

/-- Without a fold the representation is the restriction of that of genus two. -/
theorem foldedRep_zero : foldedRep 0 = coverRep := by
  have h0 : (bend 0).det = 1 := by simp [bend]
  have h (a : SL(2, ℝ)) : fold 0 a = a := Subtype.ext <| by
    have := det_smul_fold (s := 0) (by rw [h0]; exact one_ne_zero) a
    rw [h0, one_smul] at this
    simpa [bend] using this
  refine PresentedGroup.ext fun x => ?_
  rw [foldedRep_gen, h, ite_self]

/-- For all but finitely many `s` the matrix of an element other than the identity is not
central. -/
theorem finite_setOf_foldedRep_mem_center {y : SurfaceThree} (hy : y ≠ 1) :
    {s : ℝ | (bend s).det ≠ 0 ∧ foldedRep s y ∈ Subgroup.center SL(2, ℝ)}.Finite := by
  by_contra hinf
  obtain ⟨m, N, h⟩ := exists_polynomial y
  have key : ∀ s ∈ {s : ℝ | (bend s).det ≠ 0 ∧ foldedRep s y ∈ Subgroup.center SL(2, ℝ)},
      (N 0 1).IsRoot s ∧ (N 1 0).IsRoot s ∧ (N 0 0 - N 1 1).IsRoot s := by
    rintro s ⟨hs, hc⟩
    obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hc
    have e (i j : Fin 2) : (N i j).eval s = (bend s).det ^ m * (if i = j then r else 0) := by
      have := congrFun (congrFun (h s hs) i) j
      rw [← hr] at this
      simpa [evalMatrix, Matrix.one_apply, Matrix.diagonal_apply] using this.symm
    simp [Polynomial.IsRoot, e]
  have h01 := Polynomial.eq_zero_of_infinite_isRoot _ <|
    Set.Infinite.mono (fun s hs => (key s hs).1) hinf
  have h10 := Polynomial.eq_zero_of_infinite_isRoot _ <|
    Set.Infinite.mono (fun s hs => (key s hs).2.1) hinf
  have h11 := Polynomial.eq_zero_of_infinite_isRoot _ <|
    Set.Infinite.mono (fun s hs => (key s hs).2.2) hinf
  have h0 := h 0 (by simp [bend])
  rw [foldedRep_zero, show (bend 0).det = 1 by simp [bend], one_pow, one_smul] at h0
  have e (i j : Fin 2) : (coverRep y).1 i j = (N i j).eval 0 := by
    simpa [evalMatrix] using congrFun (congrFun h0 i) j
  have e11 : (coverRep y).1 0 0 = (coverRep y).1 1 1 := by
    rw [e, e, sub_eq_zero.1 h11]
  have hdet := (Matrix.det_fin_two (coverRep y).1).symm.trans (coverRep y).2
  rw [e 0 1, h01, Polynomial.eval_zero, zero_mul, sub_zero, ← e11] at hdet
  refine hy (eq_one_of_coverRep_mem_center (Matrix.SpecialLinearGroup.mem_center_iff.2
    ⟨(coverRep y).1 0 0, by rw [Fintype.card_fin, pow_two, hdet], ?_⟩))
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e11, e 0 1, e 1 0, h01, h10]

/-- The matrix of the curve that cuts off the first handle. -/
theorem boundaryCurve_val : boundaryCurve.1 =
    !![-337769 / 4563, 2190083 / 22815; 329705 / 351, -427564 / 351] := by
  change (genMatrix (0, 0)).1 * (genMatrix (0, 1)).1 * (genMatrix (0, 0)).1.adjugate *
    (genMatrix (0, 1)).1.adjugate = _
  simp only [genMatrix, Matrix.adjugate_fin_two_of]
  norm_num

/-- An element of infinite order that the fold makes elliptic. -/
def turn : SurfaceThree := gen (0, 1) * (gen (1, 1))⁻¹

/-- Up to the determinant of `1 + s C` the trace of the element. -/
theorem det_mul_trace_turn {s : ℝ} (h : (bend s).det ≠ 0) :
    (bend s).det * (foldedRep s turn).1.trace = (bend s * (genMatrix (0, 1)).1 *
      (bend s).adjugate * (genMatrix (1, 1) * genMatrix (1, 1))⁻¹.1).trace := by
  have h01 : coverRep (gen (0, 1)) = genMatrix (0, 1) := by
    rw [coverRep, MonoidHom.comp_apply, cover, PresentedGroup.toGroup.of, coverValue, surfaceRep,
      PresentedGroup.toGroup.of]
  have h11 : coverRep (gen (1, 1)) = genMatrix (1, 1) * genMatrix (1, 1) := by
    rw [coverRep, MonoidHom.comp_apply, cover, PresentedGroup.toGroup.of, coverValue, map_mul, b₂,
      surfaceRep, PresentedGroup.toGroup.of]
  rw [turn, map_mul, map_inv, foldedRep_gen, foldedRep_gen, if_pos rfl, if_neg (by decide), h01,
    h11, ← det_smul_fold h, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rfl

open Filter Topology in
/-- Near `1/970` the element is elliptic. -/
theorem eventually_isElliptic : ∀ᶠ s in 𝓝 (1 / 970 : ℝ), (bend s).det ≠ 0 ∧
    (foldedRep s turn).1.IsElliptic := by
  have hb : Continuous bend := by unfold bend; fun_prop
  have hd : Continuous fun s => (bend s).det := hb.matrix_det
  have hT : Continuous fun s => (bend s * (genMatrix (0, 1)).1 *
      (bend s).adjugate * (genMatrix (1, 1) * genMatrix (1, 1))⁻¹.1).trace :=
    (((hb.matrix_mul continuous_const).matrix_mul hb.matrix_adjugate).matrix_mul
      continuous_const).matrix_trace
  have h1 : (bend (1 / 970)).det ≠ 0 := by
    rw [bend, boundaryCurve_val]
    norm_num [Matrix.det_fin_two, Matrix.one_fin_two]
  have h2 : (bend (1 / 970) * (genMatrix (0, 1)).1 * (bend (1 / 970)).adjugate *
      (genMatrix (1, 1) * genMatrix (1, 1))⁻¹.1).trace ^ 2 < 4 * (bend (1 / 970)).det ^ 2 := by
    change (bend (1 / 970) * (genMatrix (0, 1)).1 * (bend (1 / 970)).adjugate *
      ((genMatrix (1, 1)).1 * (genMatrix (1, 1)).1).adjugate).trace ^ 2 < _
    rw [bend, boundaryCurve_val]
    simp only [genMatrix, Matrix.one_fin_two]
    norm_num [Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  filter_upwards [hd.continuousAt.eventually_ne h1,
    (hT.pow 2).continuousAt.eventually_lt (continuous_const.mul (hd.pow 2)).continuousAt h2]
    with s hs ht
  refine ⟨hs, ?_⟩
  have ht' : ((bend s).det * (foldedRep s turn).1.trace) ^ 2 < 4 * (bend s).det ^ 2 := by
    rw [det_mul_trace_turn hs]
    exact ht
  rw [mul_pow, mul_comm, mul_lt_mul_iff_left₀ (by positivity)] at ht'
  rw [Matrix.IsElliptic, Matrix.discr_fin_two, (foldedRep s turn).2]
  linarith

/-- The element has infinite order. -/
theorem turn_pow_injective : Function.Injective fun k : ℕ => turn ^ k := by
  let φ : SurfaceThree →* Multiplicative ℤ := PresentedGroup.toGroup
    (f := fun x => if x = (0, 1) then Multiplicative.ofAdd 1 else 1) <| by
      rintro r rfl
      rw [lift_surfaceWord_three]
      simp [mul_comm]
  have h : φ turn = Multiplicative.ofAdd 1 := by
    simp [turn, φ]
  intro k l hkl
  have := congrArg φ hkl
  simpa [map_pow, h, ← ofAdd_nsmul] using this

/-- **A faithful representation that is not discrete.** -/
theorem exists_foldedRep_not_discrete : ∃ s : ℝ,
    (∀ y, foldedRep s y ∈ Subgroup.center SL(2, ℝ) → y = 1) ∧
      ¬ DiscreteTopology (foldedRep s).range := by
  have : Countable SurfaceThree := (PresentedGroup.mk_surjective _).countable
  have hc : (⋃ y : {y : SurfaceThree // y ≠ 1},
      {s : ℝ | (bend s).det ≠ 0 ∧ foldedRep s y ∈ Subgroup.center SL(2, ℝ)}).Countable :=
    Set.countable_iUnion fun y => (finite_setOf_foldedRep_mem_center y.2).countable
  obtain ⟨s, hs, hd, he⟩ := ((mem_closure_iff_frequently.1
    ((hc.dense_compl ℝ) (1 / 970))).and_eventually eventually_isElliptic).exists
  have hinj (y : SurfaceThree) (hy : foldedRep s y ∈ Subgroup.center SL(2, ℝ)) : y = 1 :=
    not_not.1 fun hne => hs (Set.mem_iUnion.2 ⟨⟨y, hne⟩, hd, hy⟩)
  refine ⟨s, hinj, fun hdisc => ?_⟩
  set p := fixedPt (Matrix.SpecialLinearGroup.toGL (foldedRep s turn)) he
  have hp : foldedRep s turn • p = p :=
    (gl_smul_eq_self_iff_eq_fixedPt (g := Matrix.SpecialLinearGroup.toGL (foldedRep s turn))
      (by simp) he).2 rfl
  have hk (k : ℕ) : foldedRep s (turn ^ k) • p = p := by
    rw [map_pow]
    induction k with
    | zero => rw [pow_zero, one_smul]
    | succ k ih => rw [pow_succ, mul_smul, hp, ih]
  have hfin : {a : (foldedRep s).range | a • p ∈ ({p} : Set ℍ)}.Finite :=
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := (foldedRep s).range)
      (isCompact_singleton (x := p)) isCompact_singleton).subset fun a ha =>
        ⟨a • p, ⟨p, rfl, rfl⟩, ha⟩
  refine Set.infinite_univ (α := ℕ) (Set.Finite.of_injOn (f := fun k : ℕ =>
    (⟨foldedRep s (turn ^ k), turn ^ k, rfl⟩ : (foldedRep s).range)) (fun k _ => hk k) ?_ hfin)
  intro k _ l _ hkl
  have h1 : foldedRep s (turn ^ k) = foldedRep s (turn ^ l) := congrArg Subtype.val hkl
  refine turn_pow_injective (mul_inv_eq_one.1 (hinj _ ?_))
  rw [map_mul, map_inv, h1, mul_inv_cancel]
  exact one_mem _

/-- The letters of the relator of genus three after the first handle. -/
def letter : ℕ → SL(2, ℝ)
  | 0 => genMatrix (1, 0)
  | 1 => genMatrix (1, 1) * genMatrix (1, 1)
  | 2 => (genMatrix (1, 0))⁻¹
  | 3 => (genMatrix (1, 1) * genMatrix (1, 1))⁻¹
  | 4 => genMatrix (1, 1) * genMatrix (0, 0) * (genMatrix (1, 1))⁻¹
  | 5 => genMatrix (1, 1) * genMatrix (0, 1) * (genMatrix (1, 1))⁻¹
  | _ => (genMatrix (1, 1) * genMatrix (0, 0) * (genMatrix (1, 1))⁻¹)⁻¹

/-- The matrices that carry the base point to the corners after the first handle. -/
def corner : ℕ → SL(2, ℝ)
  | 0 => boundaryCurve
  | k + 1 => corner k * letter k

/-- Their entries. -/
theorem corner_val :
    (corner 0).1 = !![-337769 / 4563, 2190083 / 22815; 329705 / 351, -427564 / 351] ∧
    (corner 1).1 = !![-4 / 39, 16 / 195; 65 / 3, -325 / 12] ∧
    (corner 2).1 = !![1916 / 351, -12344 / 1755; 2465 / 27, -12685 / 108] ∧
    (corner 3).1 = !![-122147 / 1521, 791969 / 7605; -124835 / 117, 161878 / 117] ∧
    (corner 4).1 = !![130597 / 1521, -789889 / 7605; 133285 / 117, -161228 / 117] ∧
    (corner 5).1 = !![125525 / 3276, -43361 / 936; 327317 / 6552, -565093 / 9360] ∧
    (corner 6).1 = !![-46955 / 351, 56791 / 351; -45628 / 351, 275917 / 1755] ∧
    (corner 7).1 = !![49993961 / 24336, -302374907 / 121680;
      144972605 / 85176, -175365451 / 85176] := by
  have h (k : ℕ) : (corner (k + 1)).1 = (corner k).1 * (letter k).1 := rfl
  have h0 := boundaryCurve_val
  have h1 : (corner 1).1 = !![-4 / 39, 16 / 195; 65 / 3, -325 / 12] := by
    refine (h 0).trans ?_
    rw [show (corner 0).1 = _ from h0]
    simp only [letter, genMatrix]
    norm_num
  have h2 : (corner 2).1 = !![1916 / 351, -12344 / 1755; 2465 / 27, -12685 / 108] := by
    refine (h 1).trans ?_
    rw [h1]
    change _ * ((genMatrix (1, 1)).1 * (genMatrix (1, 1)).1) = _
    simp only [genMatrix]
    norm_num
  have h3 : (corner 3).1 = !![-122147 / 1521, 791969 / 7605; -124835 / 117, 161878 / 117] := by
    refine (h 2).trans ?_
    rw [h2]
    change _ * (genMatrix (1, 0)).1.adjugate = _
    simp only [genMatrix, Matrix.adjugate_fin_two_of]
    norm_num
  have h4 : (corner 4).1 = !![130597 / 1521, -789889 / 7605; 133285 / 117, -161228 / 117] := by
    refine (h 3).trans ?_
    rw [h3]
    change _ * ((genMatrix (1, 1)).1 * (genMatrix (1, 1)).1).adjugate = _
    simp only [genMatrix, Matrix.adjugate_mul_distrib, Matrix.adjugate_fin_two_of]
    norm_num
  have h5 : (corner 5).1 =
      !![125525 / 3276, -43361 / 936; 327317 / 6552, -565093 / 9360] := by
    refine (h 4).trans ?_
    rw [h4]
    change _ * ((genMatrix (1, 1)).1 * (genMatrix (0, 0)).1 * (genMatrix (1, 1)).1.adjugate) = _
    simp only [genMatrix, Matrix.adjugate_fin_two_of]
    norm_num
  have h6 : (corner 6).1 = !![-46955 / 351, 56791 / 351; -45628 / 351, 275917 / 1755] := by
    refine (h 5).trans ?_
    rw [h5]
    change _ * ((genMatrix (1, 1)).1 * (genMatrix (0, 1)).1 * (genMatrix (1, 1)).1.adjugate) = _
    simp only [genMatrix, Matrix.adjugate_fin_two_of]
    norm_num
  refine ⟨h0, h1, h2, h3, h4, h5, h6, (h 6).trans ?_⟩
  rw [h6]
  change _ * ((genMatrix (1, 1)).1 * (genMatrix (0, 0)).1 *
    (genMatrix (1, 1)).1.adjugate).adjugate = _
  simp only [genMatrix, Matrix.adjugate_mul_distrib, Matrix.adjugate_fin_two_of]
  norm_num

/-- The sides after the first handle, without the last one, are long. -/
theorem forty_le_side {k : ℕ} (hk : k < 7) :
    40 ≤ ((corner (k + 1) • UpperHalfPlane.I).re - (corner k • UpperHalfPlane.I).re) /
      ((corner k • UpperHalfPlane.I).im + (corner (k + 1) • UpperHalfPlane.I).im) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := corner_val
  simp only [(re_im_smul_I _).1, (re_im_smul_I _).2]
  interval_cases k
  · rw [h0, h1]; norm_num
  · rw [h1, h2]; norm_num
  · rw [h2, h3]; norm_num
  · rw [h3, h4]; norm_num
  · rw [h4, h5]; norm_num
  · rw [h5, h6]; norm_num
  · rw [h6, h7]; norm_num

/-- The values of the representation with a fold at the generators of the other two handles. -/
theorem foldedRep_letter (s : ℝ) : foldedRep s (gen (1, 0)) = letter 0 ∧
    foldedRep s (gen (1, 1)) = letter 1 ∧ foldedRep s (gen (2, 0)) = letter 4 ∧
    foldedRep s (gen (2, 1)) = letter 5 := by
  have h (x : Fin 3 × Fin 2) (hx : x.1 ≠ 0) : foldedRep s (gen x) = surfaceRep (coverValue x) := by
    rw [foldedRep_gen, if_neg hx, coverRep, MonoidHom.comp_apply, cover, PresentedGroup.toGroup.of]
  have h' (x : Fin 2 × Fin 2) : surfaceRep (PresentedGroup.of x) = genMatrix x :=
    PresentedGroup.toGroup.of _
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [h _ (by decide)]
  · exact h' _
  · rw [coverValue, map_mul, b₂, h', letter]
  · rw [coverValue, map_mul, map_mul, map_inv, b₂, h', h', letter]
  · rw [coverValue, map_mul, map_mul, map_inv, b₂, h', h', letter]

/-- The corners of the relator polygon after the first handle. -/
theorem foldedRep_corner (s : ℝ) {k : ℕ} (hk : k ≤ 7) :
    foldedRep s (PresentedGroup.mk _ (FreeGroup.mk ((surfaceWord 3).take (4 + k)))) = corner k := by
  have hC : foldedRep s (gen (0, 0)) * foldedRep s (gen (0, 1)) * (foldedRep s (gen (0, 0)))⁻¹ *
      (foldedRep s (gen (0, 1)))⁻¹ = boundaryCurve := by
    rw [foldedRep_gen, foldedRep_gen, if_pos rfl, if_pos rfl, ← map_inv, ← map_inv, ← map_mul,
      ← map_mul, ← map_mul, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul,
      coverRep_boundary, fold_boundaryCurve]
  obtain ⟨h0, h1, h4, h5⟩ := foldedRep_letter s
  have e : (foldedRep s).comp (PresentedGroup.mk _) =
      FreeGroup.lift fun x => foldedRep s (gen x) :=
    FreeGroup.ext_hom _ _ fun x => by simp [PresentedGroup.of]
  rw [← MonoidHom.comp_apply, e, FreeGroup.lift_mk, List.map_take]
  set L := (surfaceWord 3).map fun y =>
    cond y.2 (foldedRep s (gen y.1)) (foldedRep s (gen y.1))⁻¹ with hL
  have hL' : L = [foldedRep s (gen (0, 0)), foldedRep s (gen (0, 1)), (foldedRep s (gen (0, 0)))⁻¹,
      (foldedRep s (gen (0, 1)))⁻¹, letter 0, letter 1, letter 2, letter 3, letter 4, letter 5,
      letter 6, (letter 5)⁻¹] := by
    simp only [hL, surfaceWord, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil,
      Bool.cond_true, Bool.cond_false]
    rw [← h0, ← h1, ← h4, ← h5, show letter 2 = (letter 0)⁻¹ from rfl,
      show letter 3 = (letter 1)⁻¹ from rfl, show letter 6 = (letter 4)⁻¹ from rfl, ← h0, ← h1,
      ← h4]
    rfl
  rw [hL']
  induction k with
  | zero => simpa [mul_assoc, corner] using hC
  | succ k ih =>
    rw [show 4 + (k + 1) = 4 + k + 1 by ring, List.prod_take_succ _ _ (by simp; omega),
      ih (by omega), corner]
    congr 1
    have hk' : k < 7 := by omega
    interval_cases k <;> rfl

/-- **A faithful marking that is not discrete**: a homomorphism of the central extension of the
surface group of genus three to `SL(2, ℝ)` that kills the centre and is injective on the surface
group, also into `PSL(2, ℝ)`, whose relator polygon has positive area, but whose image is not
discrete. -/
theorem exists_faithful_not_discrete : ∃ h : SurfaceGroupExtension 3 →* SL(2, ℝ),
    h (SurfaceGroupExtension.centre 3) = 1 ∧
    (Subgroup.center SL(2, ℝ)).comap h = (SurfaceGroupExtension.toSurfaceGroup 3).ker ∧
    ¬ DiscreteTopology h.range ∧
    let P : ℕ → ℍ := fun j => h (PresentedGroup.mk (surfaceExtensionRels 3)
      (FreeGroup.map some (FreeGroup.mk ((surfaceWord 3).take j)))) • UpperHalfPlane.I
    0 < ∑ j ∈ Finset.range (surfaceWord 3).length,
      2 * Real.arctan (((P (j + 1)).re - (P j).re) / ((P j).im + (P (j + 1)).im)) := by
  obtain ⟨s, hinj, hdisc⟩ := exists_foldedRep_not_discrete
  have hproj (w : FreeGroup (Fin 3 × Fin 2)) : SurfaceGroupExtension.toSurfaceGroup 3
      (PresentedGroup.mk (surfaceExtensionRels 3) (FreeGroup.map some w)) =
        PresentedGroup.mk _ w :=
    DFunLike.congr_fun (f := ((SurfaceGroupExtension.toSurfaceGroup 3).comp
      (PresentedGroup.mk (surfaceExtensionRels 3))).comp (FreeGroup.map some))
        (FreeGroup.ext_hom _ _ fun x => by
          rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.map.of]
          exact PresentedGroup.toGroup.of _) w
  have hsurj : Function.Surjective (SurfaceGroupExtension.toSurfaceGroup 3) := fun y => by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ y
    exact ⟨_, hproj w⟩
  refine ⟨(foldedRep s).comp (SurfaceGroupExtension.toSurfaceGroup 3), ?_, ?_, ?_, ?_⟩
  · simp [SurfaceGroupExtension.toSurfaceGroup, SurfaceGroupExtension.centre]
  · ext y
    refine ⟨fun hy => hinj _ hy, fun hy => ?_⟩
    rw [Subgroup.mem_comap, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hy, map_one]
    exact one_mem _
  · rwa [MonoidHom.range_comp, MonoidHom.range_eq_top.2 hsurj, ← MonoidHom.range_eq_map]
  · intro P
    have hP {k : ℕ} (hk : k ≤ 7) : P (4 + k) = corner k • UpperHalfPlane.I := by
      rw [← foldedRep_corner s hk, ← hproj]
      rfl
    have key (T : ℕ → ℝ) (h : ∀ j, -π < T j) (h' : ∀ k < 7, π - 1 / 20 ≤ T (4 + k)) :
        0 < ∑ j ∈ Finset.range 12, T j := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      linarith [h 0, h 1, h 2, h 3, h 11, h' 0 (by norm_num), h' 1 (by norm_num),
        h' 2 (by norm_num), h' 3 (by norm_num), h' 4 (by norm_num), h' 5 (by norm_num),
        h' 6 (by norm_num), Real.two_le_pi]
    refine key _ (fun j => ?_) fun k hk => ?_
    · linarith [Real.neg_pi_div_two_lt_arctan
        (((P (j + 1)).re - (P j).re) / ((P j).im + (P (j + 1)).im))]
    · have h1 : Real.arctan (1 / 40) ≤ 1 / 40 := by
        have := Real.le_tan (Real.arctan_nonneg.2 (by norm_num : (0 : ℝ) ≤ 1 / 40))
          (Real.arctan_lt_pi_div_two _)
        rwa [Real.tan_arctan] at this
      have h2 := Real.arctan_inv_of_pos (by norm_num : (0 : ℝ) < 40)
      have h3 := Real.arctan_mono (forty_le_side hk)
      rw [show (40 : ℝ)⁻¹ = 1 / 40 by norm_num] at h2
      rw [hP (by omega), add_assoc, hP (by omega)]
      linarith

end QuantumRep.SUn.Hexagon
