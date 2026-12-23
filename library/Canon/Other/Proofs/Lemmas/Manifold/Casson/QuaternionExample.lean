import Canon.Other.Proofs.Lemmas.Manifold.Casson.LocalSign
import Mathlib.GroupTheory.Perm.Sign

/-!
# Two handlebodies whose representations meet in the quaternion group

In genus two the words `x, 1, y, 1` and `y, x y x y⁻¹, x, y x y x⁻¹` satisfy the surface relation.
Together they present the quaternion group of order eight, whose one irreducible class in `SU(2)`
is a transverse meeting of sign `-1`; on first homology the two have determinant `-4`.

## Main results

* `Canon.CassonHeegaard.QuaternionExample.hasLocalSign`
* `Canon.CassonHeegaard.QuaternionExample.hasIntersectionNumber_iff`
-/

noncomputable section

open Matrix

namespace Canon.CassonHeegaard

open CharacterVariety (ofCoords toCoords toCoords_ofCoords ofCoords_add ofCoords_smul
  isSUTwoMatrix_ofCoords star_mul_self_suTwo self_mul_star_suTwo suTwo_apply)

/-- A curve in `SU(2)` is differentiable at `0` with velocity `a` in quaternion coordinates. -/
def HasVelocity (c : ℝ → SUTwoGroup) (a : Fin 3 → ℝ) : Prop :=
  HasTangent c ((c 0 : Matrix (Fin 2) (Fin 2) ℂ) * ofCoords a)

theorem hasVelocity_const (k : SUTwoGroup) : HasVelocity (fun _ => k) 0 := by
  simpa [HasVelocity] using hasTangent_const k

/-- The curve through `k` along the `l`th unit has that unit as velocity. -/
theorem hasVelocity_mul_oneParameter (k : SUTwoGroup) (l : Fin 3) :
    HasVelocity (fun t => k * oneParameter l t) (Pi.single l 1) := by
  simpa [HasVelocity, oneParameter_zero, suTwoUnit_eq_ofCoords] using
    (hasTangent_const k).mul (hasTangent_oneParameter l)

/-- The velocity of a product. -/
theorem HasVelocity.mul {c d : ℝ → SUTwoGroup} {a b : Fin 3 → ℝ} (hc : HasVelocity c a)
    (hd : HasVelocity d b) : HasVelocity (fun t => c t * d t) (adCoords (d 0)⁻¹ a + b) := by
  unfold HasVelocity at *
  convert HasTangent.mul hc hd using 1
  simp only [ofCoords_add, ofCoords_adCoords, coe_inv, star_star, coe_mul, mul_add, mul_assoc]
  rw [← mul_assoc (d 0 : Matrix (Fin 2) (Fin 2) ℂ) (star (d 0 : Matrix (Fin 2) (Fin 2) ℂ)),
    self_mul_star_suTwo, one_mul]

/-- The velocity of an inverse. -/
theorem HasVelocity.inv {c : ℝ → SUTwoGroup} {a : Fin 3 → ℝ} (hc : HasVelocity c a) :
    HasVelocity (fun t => (c t)⁻¹) (-adCoords (c 0) a) := by
  unfold HasVelocity at *
  convert HasTangent.inv hc using 1
  rw [← (adCoords (c 0)).map_neg, ofCoords_adCoords, ← neg_one_smul ℝ a, ofCoords_smul,
    coe_inv, star_mul, (isSUTwoMatrix_ofCoords _).1]
  simp only [neg_one_smul, ← mul_assoc, star_mul_self_suTwo,
    one_mul]

theorem HasVelocity.velocity_apply {ι : Type*} {c : ℝ → SUTwoTuple ι} {a : ι → Fin 3 → ℝ}
    (h : ∀ i, HasVelocity (fun t => c t i) (a i)) (i : ι) (l : Fin 3) :
    velocity c (i, l) = a i l := by
  rw [velocity_eq (fun j => h j) i l, ← mul_assoc, star_mul_self_suTwo, one_mul, toCoords_ofCoords]

/-- A tuple is irreducible exactly when two of its members do not commute. -/
theorem isIrreducibleTuple_iff {ι : Type*} (u : SUTwoTuple ι) :
    IsIrreducibleTuple u ↔ ∃ i j, ¬ Commute (u i) (u j) := by
  rw [IsIrreducibleTuple, CharacterVariety.isIrreducible_iff_exists_not_commute]
  constructor
  · rintro ⟨x, y, hxy⟩
    by_contra! hne
    have h : ∀ (z : SUTwoGroup), (∀ i, Commute (u i) z) → ∀ w, Commute (FreeGroup.lift u w) z :=
      fun z hz w => by
        induction w using FreeGroup.induction_on with
        | C1 => simp
        | of i => simpa using hz i
        | inv_of i hi => simpa only [map_inv] using hi.inv_left
        | mul a b ha hb => simpa only [map_mul] using ha.mul_left hb
    exact hxy (h _ (fun i => (h _ (fun j => hne j i) y).symm) x).eq
  · rintro ⟨i, j, h⟩
    exact ⟨FreeGroup.of i, FreeGroup.of j, fun e => h (by simpa [commute_iff_eq] using e)⟩

/-- Conjugate tuples are irreducible together. -/
theorem IsIrreducibleTuple.conj {ι : Type*} {u : SUTwoTuple ι} (h : IsIrreducibleTuple u)
    (k : SUTwoGroup) : IsIrreducibleTuple (conjugate k u) := by
  rw [isIrreducibleTuple_iff] at h ⊢
  obtain ⟨i, j, hij⟩ := h
  exact ⟨i, j, fun e => hij ((Commute.conj_iff k).1 e)⟩

/-- The member of `SU(2)` with given first row. -/
def ofRow (p q : ℂ) (h : p * star p + q * star q = 1) : SUTwoGroup :=
  ⟨!![p, q; -star q, star p], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    refine ⟨?_, by simp [Matrix.det_fin_two] at h ⊢; linear_combination h⟩
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, star_apply] <;>
      first | ring1 | (simp only [Complex.star_def] at h; linear_combination h)⟩

namespace QuaternionExample

/-- The quaternion units as members of `SU(2)`. -/
def unit (l : Fin 3) : SUTwoGroup := oneParameter l (Real.pi / 2)

@[simp] theorem coe_unit (l : Fin 3) : (unit l : Matrix (Fin 2) (Fin 2) ℂ) = suTwoUnit l := by
  simp [unit, oneParameter]

/-- Conjugation by a unit or its inverse on tangent vectors. -/
theorem adCoords_unit (e : Fin 3) (a : Fin 3 → ℝ) (l : Fin 3) :
    adCoords (unit e) a l = (if l = e then a l else -a l) ∧
      adCoords (unit e)⁻¹ a l = (if l = e then a l else -a l) := by
  rw [adCoords, adCoords]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, coe_inv, coe_unit, star_star, ofCoords]
  constructor <;> fin_cases e <;> fin_cases l <;>
    simp [toCoords, suTwoUnit, Matrix.mul_apply, Fin.sum_univ_two, star_apply, Matrix.vecMul,
      dotProduct]

/-- The left word: the first generators go to the free generators, the second to one. -/
def left (j : Fin 2 × Fin 2) : FreeGroup (Fin 2) :=
  ![![FreeGroup.of 0, 1], ![FreeGroup.of 1, 1]] j.1 j.2

/-- The right word. -/
def right (j : Fin 2 × Fin 2) : FreeGroup (Fin 2) :=
  ![![FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹],
    ![FreeGroup.of 0, FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹]] j.1
        j.2

theorem lift_left : FreeGroup.lift left (SurfaceWord.orientableWord 2) = 1 := by
  simp [SurfaceWord.orientableWord, left, commutatorElement_def]

theorem lift_right : FreeGroup.lift right (SurfaceWord.orientableWord 2) = 1 := by
  simp [SurfaceWord.orientableWord, right, commutatorElement_def]
  group

/-- The tuple `(j, i)` of the first handlebody. -/
def leftPoint : SUTwoTuple (Fin 2) := ![unit 1, unit 0]

/-- The tuple `(i, j)` of the second handlebody. -/
def rightPoint : SUTwoTuple (Fin 2) := ![unit 0, unit 1]

theorem restriction_eq : restriction left leftPoint = restriction right rightPoint := by
  refine funext fun ⟨i, b⟩ => Subtype.ext ?_
  fin_cases i <;> fin_cases b <;> ext r s <;> fin_cases r <;> fin_cases s <;>
    simp [restriction, left, right, leftPoint, rightPoint, coe_inv, suTwoUnit,
      Matrix.mul_apply, Fin.sum_univ_two, star_apply]

/-- The position of a coordinate of the four slots. -/
def code (p : (Fin 2 × Fin 2) × Fin 3) : ℕ := 6 * p.1.1 + 3 * p.1.2 + p.2

/-- The position of a coordinate of two generators. -/
def code' (p : Fin 2 × Fin 3) : ℕ := 3 * p.1 + p.2

/-- An integer matrix from its list of non-zero entries. -/
def sparse {m n : Type*} (f : m → ℕ) (h : n → ℕ) (l : List (ℕ × ℕ × ℤ)) : Matrix m n ℤ :=
  Matrix.of fun r c => ((l.filter fun x => x.1 = f r ∧ x.2.1 = h c).map fun x => x.2.2).sum

/-- The differential of the first restriction. -/
def leftDiff : Matrix ((Fin 2 × Fin 2) × Fin 3) (Fin 2 × Fin 3) ℤ :=
  sparse code code' [(0, 0, 1), (1, 1, 1), (2, 2, 1), (6, 3, 1), (7, 4, 1), (8, 5, 1)]

/-- The differential of the second restriction. -/
def rightDiff : Matrix ((Fin 2 × Fin 2) × Fin 3) (Fin 2 × Fin 3) ℤ :=
  sparse code code' [(6, 0, 1), (9, 0, -2), (7, 1, 1), (8, 2, 1), (5, 2, -2), (11, 2, 2), (0, 3, 1),
    (1, 4, 1), (4, 4, -2), (2, 5, 1), (5, 5, 2), (11, 5, -2)]

/-- The differential of the relation at the meeting. -/
def relDiff : Matrix (Fin 3) ((Fin 2 × Fin 2) × Fin 3) ℤ :=
  sparse (fun r => r) code [(0, 3, -2), (2, 5, -2), (1, 10, -2), (2, 11, -2)]

/-- A positive framing at the first tuple, ending in its orbit. -/
def leftFraming : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℤ :=
  sparse code' code' [(3, 0, 1), (1, 1, 1), (2, 2, 1), (0, 3, -2), (4, 4, -2), (2, 5, -2),
      (5, 5, -2)]

/-- A positive framing at the second tuple, ending in its orbit. -/
def rightFraming : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℤ :=
  sparse code' code' [(0, 0, 1), (4, 1, 1), (2, 2, 1), (3, 3, -2), (1, 4, -2), (2, 5, -2),
      (5, 5, -2)]

/-- The orbit at the meeting. -/
def meetingOrbit : Matrix ((Fin 2 × Fin 2) × Fin 3) (Fin 3) ℤ :=
  sparse code (fun l => l) [(0, 0, -2), (7, 1, -2), (2, 2, -2), (8, 2, -2)]

/-- Vectors with positive image under the relation. -/
def normalFrame : Matrix ((Fin 2 × Fin 2) × Fin 3) (Fin 3) ℤ :=
  sparse code (fun l => l) [(3, 0, -1), (10, 1, -1), (5, 2, -1)]

/-- The derivative of the relation is `(Ad_a - 1)` on the second generators. -/
theorem hasVelocity_relator (a b c d : ℝ → SUTwoGroup) {α β γ δ : Fin 3 → ℝ}
    (ha : HasVelocity a α) (hb : HasVelocity b β) (hc : HasVelocity c γ) (hd : HasVelocity d δ)
    (ha0 : a 0 = unit 1) (hb0 : b 0 = 1) (hc0 : c 0 = unit 0) (hd0 : d 0 = 1) :
    HasVelocity (fun t => a t * b t * (a t)⁻¹ * (b t)⁻¹ * (c t * d t * (c t)⁻¹ * (d t)⁻¹))
      (adCoords (unit 1) β - β + (adCoords (unit 0) δ - δ)) := by
  convert (((ha.mul hb).mul ha.inv).mul hb.inv).mul (((hc.mul hd).mul hc.inv).mul hd.inv) using 1
  simp only [ha0, hb0, hc0, hd0, inv_one, inv_inv, mul_one, map_add, map_neg, adCoords_one,
    LinearMap.id_apply, mul_inv_cancel, ← LinearMap.comp_apply, LinearMap.id_comp]
  abel

/-- The velocity of the coordinate curve through a tuple in one member. -/
theorem hasVelocity_update {κ : Type*} [DecidableEq κ] (u : SUTwoTuple κ) (k : κ) (l : Fin 3)
    (i : κ) :
    HasVelocity (fun t => Function.update u k (u k * oneParameter l t) i)
      (if i = k then Pi.single l 1 else 0) := by
  by_cases h : i = k
  · subst h
    simpa using hasVelocity_mul_oneParameter (u i) l
  · simpa [h] using hasVelocity_const (u i)

/-- The velocity of `x y x y⁻¹` where `x` and `y` are two units. -/
theorem hasVelocity_twist (x y : ℝ → SUTwoGroup) {α β : Fin 3 → ℝ} {e f : Fin 3} (hef : e ≠ f)
    (hx : HasVelocity x α) (hy : HasVelocity y β) (hx0 : x 0 = unit e) (hy0 : y 0 = unit f) :
    HasVelocity (fun t => x t * y t * x t * (y t)⁻¹) (fun l =>
      if l = e then 0 else if l = f then -2 * β l else -2 * α l + 2 * β l) := by
  convert ((hx.mul hy).mul hx).mul hy.inv using 1
  funext l
  simp only [hx0, hy0, inv_inv, Pi.add_apply, Pi.neg_apply, map_add,
    adCoords_unit e _ l, adCoords_unit f _ l]
  split_ifs with h1 h2 <;> first | exact absurd (h1.symm.trans h2) hef | ring

theorem differentialMatrix_left :
    differentialMatrix (restriction left) leftPoint = leftDiff.map (Int.cast : ℤ → ℝ) := by
  ext ⟨⟨i, b⟩, l⟩ ⟨k, m⟩
  simp only [differentialMatrix, Matrix.of_apply, Matrix.map_apply]
  rw [HasVelocity.velocity_apply (a := fun j => ![![if (0 : Fin 2) = k then Pi.single m 1 else 0,
      0],
    ![if (1 : Fin 2) = k then Pi.single m 1 else 0, 0]] j.1 j.2) fun ⟨i, b⟩ => by
      fin_cases i <;> fin_cases b <;> simp [restriction, left] <;>
        first | exact hasVelocity_const 1 | exact hasVelocity_update leftPoint k m _]
  fin_cases i <;> fin_cases b <;> fin_cases l <;> fin_cases k <;> fin_cases m <;>
    simp [leftDiff, sparse, code, code']

theorem differentialMatrix_right :
    differentialMatrix (restriction right) rightPoint = rightDiff.map (Int.cast : ℤ → ℝ) := by
  ext ⟨⟨i, b⟩, l⟩ ⟨k, m⟩
  simp only [differentialMatrix, Matrix.of_apply, Matrix.map_apply]
  let α : Fin 3 → ℝ := if (0 : Fin 2) = k then Pi.single m 1 else 0
  let β : Fin 3 → ℝ := if (1 : Fin 2) = k then Pi.single m 1 else 0
  have hx := hasVelocity_update rightPoint k m 0
  have hy := hasVelocity_update rightPoint k m 1
  have hx0 : Function.update rightPoint k (rightPoint k * oneParameter m 0) 0 = unit 0 := by
    simp [oneParameter_zero, rightPoint]
  have hy0 : Function.update rightPoint k (rightPoint k * oneParameter m 0) 1 = unit 1 := by
    simp [oneParameter_zero, rightPoint]
  rw [HasVelocity.velocity_apply (a := fun j => ![![β,
      fun l => if l = 0 then 0 else if l = 1 then -2 * β l else -2 * α l + 2 * β l],
    ![α, fun l => if l = 1 then 0 else if l = 0 then -2 * α l else -2 * β l + 2 * α l]] j.1 j.2)
    fun ⟨i, b⟩ => by
      fin_cases i <;> fin_cases b <;> simp [restriction, right]
      · exact hy
      · simpa using hasVelocity_twist _ _ (by decide) hx hy hx0 hy0
      · exact hx
      · simpa using hasVelocity_twist _ _ (by decide) hy hx hy0 hx0]
  fin_cases i <;> fin_cases b <;> fin_cases l <;> fin_cases k <;> fin_cases m <;>
    simp [rightDiff, sparse, code, code', α, β]

theorem relatorDifferential_eq_relDiff :
    relatorDifferential (restriction right rightPoint) = relDiff.map (Int.cast : ℤ → ℝ) := by
  rw [← restriction_eq]
  ext r ⟨⟨i, b⟩, l⟩
  simp only [relatorDifferential, differentialMatrix, Matrix.of_apply, Matrix.map_apply]
  let x := restriction left leftPoint
  have h := fun j => hasVelocity_update x (i, b) l j
  have h0 : ∀ j, Function.update x (i, b) (x (i, b) * oneParameter l 0) j = x j := by
    simp [oneParameter_zero]
  rw [HasVelocity.velocity_apply (a := fun _ : Unit =>
    adCoords (unit 1) (if ((0 : Fin 2), (1 : Fin 2)) = (i, b) then Pi.single l 1 else 0) -
      (if ((0 : Fin 2), (1 : Fin 2)) = (i, b) then Pi.single l 1 else 0) +
    (adCoords (unit 0) (if ((1 : Fin 2), (1 : Fin 2)) = (i, b) then Pi.single l 1 else 0) -
      (if ((1 : Fin 2), (1 : Fin 2)) = (i, b) then Pi.single l 1 else 0))) fun _ => by
    convert hasVelocity_relator _ _ _ _ (h (0, 0)) (h (0, 1)) (h (1, 0)) (h (1, 1))
      ((h0 _).trans (by simp [x, restriction, left, leftPoint]))
      ((h0 _).trans (by simp [x, restriction, left]))
      ((h0 _).trans (by simp [x, restriction, left, leftPoint]))
      ((h0 _).trans (by simp [x, restriction, left])) using 2 with t
    simp [relatorValue, SurfaceWord.orientableWord, commutatorElement_def, x]]
  simp only [Pi.add_apply, Pi.sub_apply, adCoords_unit _ _ r]
  fin_cases r <;> fin_cases i <;> fin_cases b <;> fin_cases l <;>
    simp [relDiff, sparse, code] <;> norm_num

theorem orbitMatrix_leftPoint (r : Fin 2 × Fin 3) (l : Fin 3) :
    orbitMatrix leftPoint r l = (leftFraming r ((1 : Fin 2), l) : ℝ) := by
  obtain ⟨i, m⟩ := r
  rw [orbitMatrix_eq, Matrix.sub_apply, adMatrix, LinearMap.toMatrix'_apply]
  fin_cases i <;> fin_cases m <;> fin_cases l <;>
    simp [leftPoint, leftFraming, sparse, code', adCoords_unit] <;> norm_num

theorem orbitMatrix_rightPoint (r : Fin 2 × Fin 3) (l : Fin 3) :
    orbitMatrix rightPoint r l = (rightFraming r ((1 : Fin 2), l) : ℝ) := by
  obtain ⟨i, m⟩ := r
  rw [orbitMatrix_eq, Matrix.sub_apply, adMatrix, LinearMap.toMatrix'_apply]
  fin_cases i <;> fin_cases m <;> fin_cases l <;>
    simp [rightPoint, rightFraming, sparse, code', adCoords_unit] <;> norm_num

theorem orbitMatrix_meeting :
    orbitMatrix (restriction right rightPoint) = meetingOrbit.map (Int.cast : ℤ → ℝ) := by
  rw [← restriction_eq]
  ext ⟨⟨i, b⟩, m⟩ l
  rw [orbitMatrix_eq, Matrix.sub_apply, adMatrix, LinearMap.toMatrix'_apply, Matrix.map_apply]
  fin_cases i <;> fin_cases b <;> fin_cases m <;> fin_cases l <;>
    simp [restriction, left, leftPoint, meetingOrbit, sparse, code, adCoords_unit, adCoords_one]
        <;> norm_num

/-- The determinant of a matrix with one non-zero entry in each column. -/
theorem det_monomial {n : Type*} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) (d : n → ℤ) :
    (Matrix.of fun r c => if r = σ c then d c else 0).det = Equiv.Perm.sign σ * ∏ c, d c := by
  have e : (Matrix.of fun r c => if r = σ c then d c else 0) =
      (Matrix.diagonal (d ∘ σ.symm)).submatrix id σ := by
    ext r c
    by_cases h : r = σ c <;> simp [h, Matrix.diagonal]
  rw [e, Matrix.det_permute', Matrix.det_diagonal]
  simp only [Function.comp_apply, Equiv.prod_comp σ.symm d, Int.cast_id]

/-- The frame in integers. -/
def frame : Matrix ((Fin 2 × Fin 2) × Fin 3) ((Fin 2 × Fin 2) × Fin 3) ℤ :=
  Matrix.of fun r c =>
    if c.1 = (0, 0) then (leftDiff * leftFraming) r (0, c.2)
    else if c.1 = (0, 1) then (rightDiff * rightFraming) r (0, c.2)
    else if c.1 = (1, 0) then meetingOrbit r c.2 else normalFrame r c.2

/-- A slot coordinate by its number. -/
def decode (n : ℕ) : (Fin 2 × Fin 2) × Fin 3 :=
  ((⟨n / 6 % 2, Nat.mod_lt _ two_pos⟩, ⟨n / 3 % 2, Nat.mod_lt _ two_pos⟩),
    ⟨n % 3, Nat.mod_lt _ three_pos⟩)

/-- The permutation that carries each column of the reduced frame to its non-zero row. -/
def framePerm : Equiv.Perm ((Fin 2 × Fin 2) × Fin 3) :=
  Equiv.swap (decode 0) (decode 6) * Equiv.swap (decode 3) (decode 9) *
    Equiv.swap (decode 5) (decode 11)

/-- The column operations that reduce the frame. -/
def frameOps : Matrix ((Fin 2 × Fin 2) × Fin 3) ((Fin 2 × Fin 2) × Fin 3) ℤ :=
  sparse code code [(0, 0, 1), (1, 1, 1), (2, 2, 1), (0, 3, -1), (3, 3, 1), (1, 4, -1), (4, 4, 1),
    (2, 5, 2), (5, 5, 2), (8, 5, 1), (11, 5, -4), (6, 6, 1), (7, 7, 1), (2, 8, 2), (8, 8, 1),
    (9, 9, 1), (10, 10, 1), (11, 11, 1)]

/-- The determinant of a matrix that triangular operations reduce to a monomial one. -/
theorem det_mul_prod_diag {n : Type*} [Fintype n] [DecidableEq n] {M U : Matrix n n ℤ}
    (σ : Equiv.Perm n) (d : n → ℤ) (key : n → ℕ)
    (h : M * U = Matrix.of fun r c => if r = σ c then d c else 0)
    (hU : ∀ p : n × n, U p.1 p.2 = 0 ∨ p.1 = p.2 ∨ key p.1 < key p.2) :
    M.det * ∏ i, U i i = Equiv.Perm.sign σ * ∏ c, d c := by
  have htri : U.BlockTriangular key := fun r c hrc => by
    by_contra hne
    rcases hU (r, c) with h | h | h <;> simp only at h <;>
      first | exact hne h | (subst h; omega) | omega
  have hdiag : ∀ a, (U.toSquareBlock key a).det = ∏ i : {i // key i = a}, U i i := fun a => by
    have e : U.toSquareBlock key a = Matrix.diagonal fun i => U i.1 i.1 := by
      ext ⟨r, hr⟩ ⟨c, hc⟩
      by_cases hrc : r = c
      · simp [Matrix.toSquareBlock_def, hrc]
      · rw [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.diagonal_apply_ne _
          (by simpa using hrc)]
        by_contra hne
        rcases hU (r, c) with h | h | h
        · exact hne h
        · exact hrc h
        · exact (ne_of_lt h) (hr.trans hc.symm)
    rw [e, Matrix.det_diagonal]
  have hdet : U.det = ∏ i, U i i := by
    rw [det_eq_prod_blocks htri (Finset.univ.image key) fun i => by simp,
      ← Finset.prod_fiberwise_of_maps_to (g := key) (t := Finset.univ.image key) (by simp)]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [hdiag]
    exact (Finset.prod_subtype (p := fun i => key i = a) _ (by simp) fun i => U i i).symm
  rw [← hdet, ← Matrix.det_mul, h, det_monomial]

theorem det_frame : frame.det = -64 := by
  let key : (Fin 2 × Fin 2) × Fin 3 → ℕ := fun c =>
    (![0, 0, 0, 2, 2, 2, 0, 0, 1, 0, 0, 0] : Fin 12 → ℕ) ⟨code c % 12, Nat.mod_lt _ (by decide)⟩
  have hU : ∀ p : ((Fin 2 × Fin 2) × Fin 3) × ((Fin 2 × Fin 2) × Fin 3),
      frameOps p.1 p.2 = 0 ∨ p.1 = p.2 ∨ key p.1 < key p.2 := by
    decide +kernel
  have h := det_mul_prod_diag (M := frame) (U := frameOps) framePerm
    (fun c => (![1, 1, 1, -2, -2, 4, -2, -2, -2, -1, -1, -1] : Fin 12 → ℤ)
      ⟨code c % 12, Nat.mod_lt _ (by decide)⟩) _ (by decide +kernel) hU
  have hp : (∏ i, frameOps i i) = 2 := by decide +kernel
  have hs : Equiv.Perm.sign framePerm = -1 := by
    simp [framePerm, Equiv.Perm.sign_mul, decode]
  rw [hp, hs] at h
  have hq : (∏ c : (Fin 2 × Fin 2) × Fin 3,
      (![1, 1, 1, -2, -2, 4, -2, -2, -2, -1, -1, -1] : Fin 12 → ℤ)
        ⟨code c % 12, Nat.mod_lt _ (by decide)⟩) = 128 := by decide +kernel
  rw [hq] at h
  simp at h
  linarith

theorem det_leftFraming : leftFraming.det = 8 := by
  have h := det_mul_prod_diag (M := leftFraming)
    (U := sparse code' code' [(0, 0, 1), (1, 1, 1), (2, 2, 1), (3, 3, 1), (4, 4, 1), (5, 5, 1),
        (2, 5, 2)])
    (Equiv.swap ((0 : Fin 2), (0 : Fin 3)) (1, 0))
    (fun c => if c.1 = 0 then 1 else -2) (fun c => if c = (1, 2) then 1 else 0)
    (by decide +kernel) (by decide +kernel)
  have hs : Equiv.Perm.sign (Equiv.swap ((0 : Fin 2), (0 : Fin 3)) (1, 0)) = -1 :=
    Equiv.Perm.sign_swap (by decide)
  simp [hs, Fin.prod_univ_two, Fintype.prod_prod_type, Fin.prod_univ_three, sparse, code'] at h
  linarith

theorem det_rightFraming : rightFraming.det = 8 := by
  have h := det_mul_prod_diag (M := rightFraming)
    (U := sparse code' code' [(0, 0, 1), (1, 1, 1), (2, 2, 1), (3, 3, 1), (4, 4, 1), (5, 5, 1),
        (2, 5, 2)])
    (Equiv.swap ((0 : Fin 2), (1 : Fin 3)) (1, 1))
    (fun c => if c.1 = 0 then 1 else -2) (fun c => if c = (1, 2) then 1 else 0)
    (by decide +kernel) (by decide +kernel)
  have hs : Equiv.Perm.sign (Equiv.swap ((0 : Fin 2), (1 : Fin 3)) (1, 1)) = -1 :=
    Equiv.Perm.sign_swap (by decide)
  simp [hs, Fin.prod_univ_two, Fintype.prod_prod_type, Fin.prod_univ_three, sparse, code'] at h
  linarith

/-- The meeting is transverse, of sign `-1`. -/
theorem hasLocalSign : HasLocalSign (restriction left) (restriction right) leftPoint rightPoint
    (-1) := by
  let A := leftFraming.map (Int.cast : ℤ → ℝ)
  let B := rightFraming.map (Int.cast : ℤ → ℝ)
  let N := normalFrame.map (Int.cast : ℤ → ℝ)
  have hmap : ∀ {l m n : Type} [Fintype m] (P : Matrix l m ℤ) (Q : Matrix m n ℤ),
      P.map (Int.cast : ℤ → ℝ) * Q.map (Int.cast : ℤ → ℝ) = (P * Q).map (Int.cast : ℤ → ℝ) :=
    fun P Q => (Matrix.map_mul (f := Int.castRingHom ℝ)).symm
  refine ⟨restriction_eq, ⟨(isSignDefinedAt_restriction lift_left _).isTangentAt,
    (isSignDefinedAt_restriction lift_right _).isTangentAt⟩, A, B, N, ?_, ?_, ?_, ?_, ?_, Or.inr ⟨?_, rfl⟩⟩
  · rw [show A = (Int.castRingHom ℝ).mapMatrix leftFraming from rfl, ← RingHom.map_det,
      det_leftFraming]
    norm_num
  · rw [show B = (Int.castRingHom ℝ).mapMatrix rightFraming from rfl, ← RingHom.map_det,
      det_rightFraming]
    norm_num
  · rw [relatorDifferential_eq_relDiff, hmap]
    have e : relDiff * normalFrame = Matrix.diagonal fun _ => 2 := by decide +kernel
    rw [e]
    simp [Matrix.det_fin_three, Matrix.diagonal]
  · intro r l i hi
    obtain rfl : i = 1 := Fin.ext (by simp only [Fin.val_one]; omega)
    exact (orbitMatrix_leftPoint r l).symm
  · intro r l i hi
    obtain rfl : i = 1 := Fin.ext (by simp only [Fin.val_one]; omega)
    exact (orbitMatrix_rightPoint r l).symm
  · have e : intersectionFrame (differentialMatrix (restriction left) leftPoint)
        (differentialMatrix (restriction right) rightPoint) A B
        (orbitMatrix (restriction right rightPoint)) N = frame.map (Int.cast : ℤ → ℝ) := by
      ext r ⟨⟨i, b⟩, l⟩
      rw [differentialMatrix_left, differentialMatrix_right, orbitMatrix_meeting,
        intersectionFrame_apply, hmap, hmap]
      fin_cases i <;> fin_cases b <;> simp [position, frame, N]
    rw [e, show frame.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix frame from rfl,
      ← RingHom.map_det, det_frame]
    norm_num

/-- Every square root of `-1` in `SU(2)` is conjugate to `i`. -/
theorem exists_conj_unit_eq (x : SUTwoGroup) (hx : (x : Matrix (Fin 2) (Fin 2) ℂ).trace = 0) :
    ∃ k : SUTwoGroup, k * unit 0 * k⁻¹ = x := by
  obtain ⟨h11, h10⟩ := suTwo_apply x
  set M := (x : Matrix (Fin 2) (Fin 2) ℂ)
  have hre : (M 0 0).re = 0 := by
    have := congrArg Complex.re hx
    simp [Matrix.trace_fin_two, h11] at this
    linarith
  have hn := congrArg Complex.re
    (show M 0 0 * star (M 0 0) + M 0 1 * star (M 0 1) = 1 from mul_star_add_mul_star x)
  simp [hre] at hn
  suffices ∃ k : SUTwoGroup, (k : Matrix (Fin 2) (Fin 2) ℂ) * suTwoUnit 0 = M * k by
    obtain ⟨k, hk⟩ := this
    refine ⟨k, Subtype.ext ?_⟩
    rw [coe_mul, coe_mul, coe_unit, hk, coe_inv, mul_assoc, self_mul_star_suTwo, mul_one]
  by_cases ha : (M 0 0).im = -1
  · refine ⟨unit 1, ?_⟩
    have h1 : (M 0 1).re = 0 ∧ (M 0 1).im = 0 := by constructor <;> nlinarith
    ext r s
    fin_cases r <;> fin_cases s <;> apply Complex.ext <;>
      simp [suTwoUnit, Matrix.mul_apply, Fin.sum_univ_two, h11, h10, hre, ha, h1.1, h1.2]
  · have hpos : 0 < 2 + 2 * (M 0 0).im := by
      have : -1 ≤ (M 0 0).im := by nlinarith [sq_nonneg (M 0 1).re, sq_nonneg (M 0 1).im]
      have : -1 < (M 0 0).im := lt_of_le_of_ne this (Ne.symm ha)
      linarith
    set d : ℝ := (√(2 + 2 * (M 0 0).im))⁻¹ with hd
    have hd2 : d * d * (2 + 2 * (M 0 0).im) = 1 := by
      rw [hd, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    refine ⟨ofRow ((d : ℂ) * (1 + (M 0 0).im)) ((d : ℂ) * (Complex.I * M 0 1)) ?_, ?_⟩
    · apply Complex.ext <;> simp <;> nlinarith
    · have hdn := congrArg (fun z : ℝ => d * z) hn
      ext r s
      fin_cases r <;> fin_cases s <;> apply Complex.ext <;>
        simp [ofRow, suTwoUnit, Matrix.mul_apply, Fin.sum_univ_two, h11, h10, hre] <;>
        linarith

/-- Irreducible solutions of the two relations are conjugate to `(i, j)`. -/
theorem exists_conjugate_eq {v : SUTwoTuple (Fin 2)} (hv : IsIrreducibleTuple v)
    (h₁ : v 0 * v 1 * v 0 * (v 1)⁻¹ = 1) (h₂ : v 1 * v 0 * v 1 * (v 0)⁻¹ = 1) :
    ∃ k, conjugate k rightPoint = v := by
  have e1 : v 0 * v 1 * v 0 = v 1 := mul_inv_eq_one.1 h₁
  have e2 : v 1 * v 0 * v 1 = v 0 := mul_inv_eq_one.1 h₂
  have esq : v 0 * v 0 = v 1 * v 1 := by
    calc v 0 * v 0 = v 0 * (v 1 * v 0 * v 1) := by rw [e2]
      _ = v 0 * v 1 * v 0 * v 1 := by simp only [mul_assoc]
      _ = v 1 * v 1 := by rw [e1]
  have key : ∀ a b : SUTwoGroup, ¬ Commute a b → Commute (a * a) b →
      (a : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 := fun a b hab hsq => by
    by_contra ht
    refine hab (Subtype.ext ?_)
    have hch : (a : Matrix (Fin 2) (Fin 2) ℂ) * (a : Matrix (Fin 2) (Fin 2) ℂ) =
        (a : Matrix (Fin 2) (Fin 2) ℂ).trace • (a : Matrix (Fin 2) (Fin 2) ℂ) - 1 := by
      have hd := (mem_specialUnitaryGroup_iff.1 a.2).2
      rw [Matrix.det_fin_two] at hd
      ext r s
      fin_cases r <;> fin_cases s <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;>
        first | ring1 | linear_combination -hd
    have h := congrArg Subtype.val hsq.eq
    simp only [coe_mul, hch, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      sub_left_inj] at h
    exact smul_right_injective _ ht h
  have hnc : ¬ Commute (v 0) (v 1) := fun h => by
    obtain ⟨i, j, hij⟩ := (isIrreducibleTuple_iff v).1 hv
    fin_cases i <;> fin_cases j <;> first | exact hij (Commute.refl _) | exact hij h | exact hij h.symm
  have ht0 := key (v 0) (v 1) hnc (esq ▸ (Commute.refl (v 1)).mul_left (Commute.refl (v 1)))
  have ht1 := key (v 1) (v 0) (fun h => hnc h.symm)
    (esq ▸ (Commute.refl (v 0)).mul_left (Commute.refl (v 0)))
  obtain ⟨k, hk⟩ := exists_conj_unit_eq (v 0) ht0
  set y := k⁻¹ * v 1 * k with hy
  have hy1 : unit 0 * y * unit 0 = y := by
    rw [hy]
    conv_rhs => rw [← e1, ← hk]
    group
  obtain ⟨h11, h10⟩ := suTwo_apply y
  have hye := congrArg (fun z : SUTwoGroup => (z : Matrix (Fin 2) (Fin 2) ℂ) 0 0) hy1
  simp [suTwoUnit, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] at hye
  have hy00 : (y : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by
    have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-1 / 2 : ℂ) * hye + (1 / 2 : ℂ) * (y : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * hi
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((y : Matrix (Fin 2) (Fin 2) ℂ) 0 1) two_pos
  have hb : Complex.normSq ((y : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 1 := by
    have hn := congrArg Complex.re (mul_star_add_mul_star y)
    simpa [hy00, Complex.normSq_apply] using hn
  have hwn : Complex.normSq w = 1 := by
    rw [← hw, map_pow] at hb
    nlinarith [Complex.normSq_nonneg w]
  have hq : w * star w + (0 : ℂ) * star (0 : ℂ) = 1 := by
    simp only [star_zero, mul_zero, add_zero, Complex.star_def, Complex.mul_conj, hwn,
      Complex.ofReal_one]
  refine ⟨k * ofRow w 0 hq, funext fun i => ?_⟩
  have hww : ∀ l : Fin 2, ofRow w 0 hq * rightPoint l * (ofRow w 0 hq)⁻¹ = ![unit 0, y] l := fun l
      => by
    refine Subtype.ext ?_
    have hc : w * starRingEnd ℂ w = 1 := by rw [Complex.mul_conj, hwn, Complex.ofReal_one]
    have hw' : w * w = (y : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := by rw [← hw, sq]
    have hw'' := congrArg (starRingEnd ℂ) hw'
    simp only [map_mul] at hw''
    ext r s
    fin_cases l <;> fin_cases r <;> fin_cases s <;>
      simp [ofRow, rightPoint, suTwoUnit, coe_inv, Matrix.mul_apply, Fin.sum_univ_two,
        star_apply, h11, h10, hy00] <;>
      first
      | linear_combination Complex.I * hc
      | linear_combination -Complex.I * hc
      | linear_combination hw'
      | linear_combination -hw'
      | linear_combination hw''
  have := hww i
  simp only [conjugate, _root_.mul_inv_rev]
  calc _ = k * (ofRow w 0 hq * rightPoint i * (ofRow w 0 hq)⁻¹) * k⁻¹ := by simp only [mul_assoc]
    _ = _ := by
      rw [this]
      fin_cases i
      · simpa using hk
      · simp [hy, mul_assoc]

/-- The first point is irreducible, and so is the second. -/
theorem isIrreducibleTuple_points :
    IsIrreducibleTuple leftPoint ∧ IsIrreducibleTuple rightPoint := by
  have h : ¬ Commute (unit 0) (unit 1) := fun h => by
    have e := congrFun (congrFun (congrArg Subtype.val h.eq) 0) 1
    simp [suTwoUnit, Matrix.mul_apply, Fin.sum_univ_two] at e
    norm_num [Complex.ext_iff] at e
  exact ⟨(isIrreducibleTuple_iff _).2 ⟨1, 0, h⟩, (isIrreducibleTuple_iff _).2 ⟨0, 1, h⟩⟩

/-- The homology matrix of the two handlebodies has determinant `-4`. -/
theorem det_homologyMatrix : (homologyMatrix left right).det = -4 := by
  let e := finProdFinEquiv (m := 2) (n := 2)
  have h : ((homologyMatrix left right).submatrix e.symm e.symm) =
      !![1, 0, 0, 0; 0, 0, 1, 0; 0, 2, 1, 0; 1, 0, 0, 2] := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [e, finProdFinEquiv, Fin.divNat, Fin.modNat, homologyMatrix, exponentSum, left, right]
  rw [← Matrix.det_submatrix_equiv_self e.symm, h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- Every irreducible meeting of the two restrictions is conjugate to the given one. -/
theorem exists_conjugate_eq_of_meeting {u v : SUTwoTuple (Fin 2)} (hv : IsIrreducibleTuple v)
    (h : restriction left u = restriction right v) :
    ∃ k, conjugate k leftPoint = u ∧ conjugate k rightPoint = v := by
  have e : ∀ j, restriction left u j = restriction right v j := congrFun h
  have hu0 : u 0 = v 1 := by simpa [restriction, left, right] using e (0, 0)
  have hu1 : u 1 = v 0 := by simpa [restriction, left, right] using e (1, 0)
  obtain ⟨k, hk⟩ := exists_conjugate_eq hv
    (by simpa [restriction, left, right] using (e (0, 1)).symm)
    (by simpa [restriction, left, right] using (e (1, 1)).symm)
  refine ⟨k, funext fun i => ?_, hk⟩
  fin_cases i
  · exact Eq.trans (congrFun hk 1) hu0.symm
  · exact Eq.trans (congrFun hk 0) hu1.symm

/-- Standing still is an isotopy. -/
theorem isEquivariantIsotopy_id (g : ℕ) :
    IsEquivariantIsotopy (g := g) fun _ x => x where
  smooth := ⟨fun _ E => E, fun _ E => E, contDiff_snd, contDiff_snd, fun _ _ _ => ⟨rfl, rfl⟩⟩
  bijOn _ := Set.bijOn_id _
  zero _ _ := rfl
  compactSupport := ⟨∅, Set.empty_subset _, isCompact_empty, fun _ _ _ _ => rfl⟩
  map_conjugate _ _ _ _ := rfl

/-- Both restrictions send irreducible tuples to irreducible representations of the surface. -/
theorem handlebodyImage_subset :
    handlebodyImage left ⊆ surfaceRepresentations 2 ∧
      handlebodyImage right ⊆ surfaceRepresentations 2 := by
  have key : ∀ (w : Fin 2 × Fin 2 → FreeGroup (Fin 2)) (σ : Fin 2 → Fin 2 × Fin 2),
      FreeGroup.lift w (SurfaceWord.orientableWord 2) = 1 → (∀ i, w (σ i) = FreeGroup.of i) →
        handlebodyImage w ⊆ surfaceRepresentations 2 := by
    rintro w σ hw hσ _ ⟨u, hu, rfl⟩
    obtain ⟨i, j, hij⟩ := (isIrreducibleTuple_iff u).1 hu
    exact ⟨relatorValue_restriction hw u,
      (isIrreducibleTuple_iff _).2 ⟨σ i, σ j, by simpa [restriction, hσ] using hij⟩⟩
  exact ⟨key left (fun i => (i, 0)) lift_left fun i => by fin_cases i <;> rfl,
    key right ![(1, 0), (0, 0)] lift_right fun i => by fin_cases i <;> rfl⟩

/-- Unmoved, the two images have intersection number one and no other. -/
theorem hasIntersectionNumber_iff (n : ℤ) :
    HasIntersectionNumber left right (fun _ x => x) n ↔ n = 1 := by
  have hdet : (homologyMatrix left right).det.sign = -1 := by rw [det_homologyMatrix]; rfl
  constructor
  · rintro ⟨-, -, -, R, s, hR, hex, rfl⟩
    obtain ⟨p, ⟨hp, -⟩, huniq⟩ := hex leftPoint rightPoint isIrreducibleTuple_points.1
      isIrreducibleTuple_points.2 restriction_eq
    have hval : ∀ q ∈ R, (∃ k, conjugate k q.1 = leftPoint ∧ conjugate k q.2 = rightPoint) ∧
        s q = -1 := fun q hq => by
      obtain ⟨-, hv, hs⟩ := hR q hq
      obtain ⟨k, hk1, hk2⟩ := exists_conjugate_eq_of_meeting hv hs.1
      refine ⟨⟨k⁻¹, ?_, ?_⟩, ?_⟩
      · rw [← hk1]
        funext i
        simp [conjugate, mul_assoc]
      · rw [← hk2]
        funext i
        simp [conjugate, mul_assoc]
      · refine HasLocalSign.unique ?_ (hasLocalSign.conj
            (isSignDefinedAt_restriction lift_left _) (isSignDefinedAt_restriction lift_right _) k)
        rw [hk1, hk2]
        exact hs
    have hRp : R = {p} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hp, fun q hq => huniq q ⟨hq, (hval q hq).1⟩⟩
    rw [hdet, hRp, Finset.sum_singleton, (hval p hp).2]
    rfl
  · rintro rfl
    refine ⟨by rw [det_homologyMatrix]; decide, isEquivariantIsotopy_id 2, handlebodyImage_subset,
      {(leftPoint, rightPoint)}, fun _ => -1, fun p hp => ?_, fun u v _ hv h => ?_,
      by rw [hdet, Finset.sum_singleton]; rfl⟩
    · obtain rfl := Finset.mem_singleton.1 hp
      exact ⟨isIrreducibleTuple_points.1, isIrreducibleTuple_points.2, hasLocalSign⟩
    · obtain ⟨k, hk⟩ := exists_conjugate_eq_of_meeting hv h
      exact ⟨(leftPoint, rightPoint), ⟨Finset.mem_singleton_self _, k, hk⟩,
        fun q hq => Finset.mem_singleton.1 hq.1⟩

end QuaternionExample

end Canon.CassonHeegaard
