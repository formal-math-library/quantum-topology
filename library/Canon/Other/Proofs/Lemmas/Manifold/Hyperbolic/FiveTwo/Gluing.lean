import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.CrossRatio
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Isometry

/-!
# Three ideal tetrahedra for the knot `5₂`

For a root `q` of `q ^ 3 = q ^ 2 - 1` in the fourth quadrant (so `1 / q` is the shape `w`) three
congruent ideal tetrahedra with vertices in `ℤ[q]` are paired by `1`, the meridians and their
commutator. All determinants of pairs of vertices are powers of `q` up to sign, so each cross
ratio is one, and the faces and the three edges satisfy the conditions of a gluing.

## Main results

* `Canon.FiveTwo.isMatched_gluing`
* `Canon.FiveTwo.isGauge_gluing`
-/

noncomputable section

open Matrix Real
open scoped MatrixGroups

namespace Canon.FiveTwo

open UpperHalfSpace3 IdealTetrahedron

/-- The hypotheses on `q = 1 / w` for the complete structure. -/
structure IsShape (q : ℂ) : Prop where
  cube : q ^ 3 = q ^ 2 - 1
  arg_mem : q.arg ∈ Set.Ioo (-(π / 4)) (-(π / 6))

theorem IsShape.ne_zero {q : ℂ} (hq : IsShape q) : q ≠ 0 := fun h => by
  have := hq.cube
  simp [h] at this

/-- The second meridian. -/
def lowerMeridian (q : ℂ) : SL(2, ℂ) :=
  ⟨!![1, 0; -q ^ 2, 1], by simp [det_fin_two]⟩

/-- The commutator of the meridians that pairs two faces. -/
def commutatorMatrix (q : ℂ) : SL(2, ℂ) :=
  (translationMatrix 1)⁻¹ * (lowerMeridian q)⁻¹ * translationMatrix 1 * lowerMeridian q

/-- The vertices of the three tetrahedra. -/
def tileVertex (q : ℂ) : Fin 3 → Fin 4 → Fin 2 → ℂ :=
  ![![![1, 0], ![0, q], ![1 - q ^ 2, q ^ 2], ![1, q ^ 2]],
    ![![-q, 1 + q - q ^ 2], ![0, q], ![1 - q ^ 2, q ^ 2], ![1, q ^ 2]],
    ![![0, q], ![-q, q], ![1, 0], ![1 - q ^ 2, q ^ 2]]]

/-- The tetrahedra across the faces. -/
def tileNeighbour : Fin 3 → Fin 4 → Fin 3 :=
  ![![1, 1, 2, 2], ![0, 2, 2, 0], ![0, 0, 1, 1]]

/-- The correspondence of the vertices across the faces. -/
def permTable : Fin 3 → Fin 4 → Fin 4 → Fin 4 :=
  ![![![0, 1, 2, 3], ![0, 3, 1, 2], ![2, 1, 0, 3], ![2, 0, 3, 1]],
    ![![0, 1, 2, 3], ![1, 2, 0, 3], ![1, 0, 3, 2], ![0, 2, 3, 1]],
    ![![2, 1, 0, 3], ![1, 3, 0, 2], ![2, 0, 1, 3], ![1, 0, 3, 2]]]

theorem permTable_inverse : ∀ i a b,
    permTable (tileNeighbour i a) (permTable i a a) (permTable i a b) = b ∧
      permTable i a (permTable (tileNeighbour i a) (permTable i a a) b) = b := by
  decide +kernel

/-- The correspondence of the vertices as permutations. -/
def tilePerm (i : Fin 3) (a : Fin 4) : Equiv.Perm (Fin 4) where
  toFun := permTable i a
  invFun := permTable (tileNeighbour i a) (permTable i a a)
  left_inv b := (permTable_inverse i a b).1
  right_inv b := (permTable_inverse i a b).2

/-- The three tetrahedra with their pairings. -/
def gluing (q : ℂ) : IdealGluing (Fin 3) where
  vertex := tileVertex q
  neighbour := tileNeighbour
  perm := tilePerm
  pairing :=
    let A := translationMatrix 1
    let B := lowerMeridian q
    let C := commutatorMatrix q
    ![![1, C, A⁻¹, 1], ![1, C, B, C⁻¹], ![A, 1, C⁻¹, B⁻¹]]

variable {q : ℂ}

/-- The entries of the matrices of the pairings. -/
theorem coe_pairings (hq : IsShape q) :
    ((translationMatrix 1 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 1; 0, 1] ∧
      (((translationMatrix 1)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, -1; 0, 1] ∧
      (lowerMeridian q : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; -q ^ 2, 1] ∧
      (((lowerMeridian q)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; q ^ 2, 1] ∧
      (commutatorMatrix q : Matrix (Fin 2) (Fin 2) ℂ) =
        !![-q, -q ^ 2; 1 + q - q ^ 2, 1 + q ^ 2] ∧
      (((commutatorMatrix q)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
        !![1 + q ^ 2, q ^ 2; -1 - q + q ^ 2, -q] := by
  have h := hq.cube
  have hA : ((translationMatrix 1 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 1; 0, 1] := rfl
  have hA' : (((translationMatrix 1)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![1, -1; 0, 1] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, hA, Matrix.adjugate_fin_two_of, neg_zero]
  have hB : (lowerMeridian q : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; -q ^ 2, 1] := rfl
  have hB' : (((lowerMeridian q)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![1, 0; q ^ 2, 1] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, hB, Matrix.adjugate_fin_two_of, neg_zero, neg_neg]
  have hC : (commutatorMatrix q : Matrix (Fin 2) (Fin 2) ℂ) =
      !![-q, -q ^ 2; 1 + q - q ^ 2, 1 + q ^ 2] := by
    simp only [commutatorMatrix, Matrix.SpecialLinearGroup.coe_mul, hA, hA', hB, hB',
      Matrix.mul_fin_two]
    ext a b
    fin_cases a <;> fin_cases b <;> simp <;> grind
  refine ⟨hA, hA', hB, hB', hC, ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_inv, hC, Matrix.adjugate_fin_two_of]
  ext a b
  fin_cases a <;> fin_cases b <;> simp <;> ring

/-- The pairings take the vertices of a face to those of the partner face, up to sign. -/
theorem pairing_mulVec (hq : IsShape q) (i : Fin 3) (a b : Fin 4) (hb : b ≠ a) :
    ((gluing q).pairing i a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ tileVertex q i b =
        tileVertex q (tileNeighbour i a) (permTable i a b) ∨
      ((gluing q).pairing i a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ tileVertex q i b =
        -tileVertex q (tileNeighbour i a) (permTable i a b) := by
  have h := hq.cube
  obtain ⟨hA, hA', hB, hB', hC, hC'⟩ := coe_pairings hq
  fin_cases i <;> fin_cases a <;> fin_cases b <;> first
    | exact absurd rfl hb
    | (left; funext j; fin_cases j <;>
        simp [gluing, tileVertex, tileNeighbour, permTable, hA, hA', hB, hB', hC, hC',
          Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> grind)
    | (right; funext j; fin_cases j <;>
        simp [gluing, tileVertex, tileNeighbour, permTable, hA, hA', hB, hB', hC, hC',
          Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> grind)

/-! ### Determinants and cross ratios -/

/-- The exponent of the determinant of two vertices. -/
def detExp : Fin 3 → Fin 4 → Fin 4 → ℕ :=
  ![![![0, 1, 2, 2], ![1, 0, 4, 1], ![2, 4, 0, 4], ![2, 1, 4, 0]],
    ![![0, 2, 2, 1], ![2, 0, 4, 1], ![2, 4, 0, 4], ![1, 1, 4, 0]],
    ![![0, 2, 1, 4], ![2, 0, 1, 1], ![1, 1, 0, 2], ![4, 1, 2, 0]]]

/-- The sign of the determinant of two vertices. -/
def detSign : Fin 3 → Fin 4 → Fin 4 → ℤ :=
  ![![![1, 1, 1, 1], ![-1, 1, 1, -1], ![-1, -1, 1, -1], ![-1, 1, 1, 1]],
    ![![1, -1, 1, -1], ![1, 1, 1, -1], ![-1, -1, 1, -1], ![1, 1, 1, 1]],
    ![![1, 1, -1, 1], ![-1, 1, -1, -1], ![1, 1, 1, 1], ![-1, 1, -1, 1]]]

/-- The exponent of the determinant of a vertex of a partner face and the image of the opposite
vertex. -/
def outerExp : Fin 3 → Fin 4 → Fin 4 → ℕ :=
  ![![![0, 1, 2, 2], ![1, 4, 1, 0], ![0, 4, 2, 4], ![1, 0, 2, 4]],
    ![![0, 2, 2, 1], ![4, 2, 0, 1], ![4, 2, 4, 0], ![1, 0, 1, 4]],
    ![![1, 2, 0, 4], ![1, 2, 1, 0], ![1, 0, 1, 2], ![1, 4, 0, 2]]]

/-- The sign of the determinant of a vertex of a partner face and the image of the opposite
vertex. -/
def outerSign : Fin 3 → Fin 4 → Fin 4 → ℤ :=
  ![![![1, -1, -1, -1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![-1, 1, 1, -1]],
    ![![1, 1, -1, 1], ![1, -1, 1, 1], ![1, 1, 1, 1], ![-1, 1, 1, -1]],
    ![![1, -1, 1, -1], ![1, 1, 1, 1], ![-1, 1, 1, -1], ![-1, 1, 1, 1]]]

theorem vecDet_tileVertex (hq : IsShape q) (i : Fin 3) {k l : Fin 4} (hkl : k ≠ l) :
    vecDet (tileVertex q i k) (tileVertex q i l) = (detSign i k l : ℂ) * q ^ detExp i k l := by
  have h := hq.cube
  fin_cases i <;> fin_cases k <;> fin_cases l <;> first
    | exact absurd rfl hkl
    | (simp [vecDet, tileVertex, detSign, detExp] <;> grind)

theorem vecDet_outer (hq : IsShape q) (i : Fin 3) {a k : Fin 4} (hk : k ≠ permTable i a a) :
    vecDet (tileVertex q (tileNeighbour i a) k)
        (((gluing q).pairing i a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ tileVertex q i a) =
      (outerSign i a k : ℂ) * q ^ outerExp i a k := by
  have h := hq.cube
  obtain ⟨hA, hA', hB, hB', hC, hC'⟩ := coe_pairings hq
  fin_cases i <;> fin_cases a <;> fin_cases k <;> first
    | exact absurd rfl hk
    | (simp [vecDet, gluing, tileVertex, tileNeighbour, hA, hA', hB, hB', hC, hC',
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, outerSign, outerExp] <;> grind)

/-- The exponent of the cross ratio along a flag. -/
def crossExp (F : IdealGluing.Flag (Fin 3)) : ℤ :=
  detExp F.1 (F.2 0) (F.2 2) + detExp F.1 (F.2 1) (F.2 3) - detExp F.1 (F.2 1) (F.2 2) -
    detExp F.1 (F.2 0) (F.2 3)

/-- The sign of the cross ratio along a flag. -/
def crossSign (F : IdealGluing.Flag (Fin 3)) : ℤ :=
  detSign F.1 (F.2 0) (F.2 2) * detSign F.1 (F.2 1) (F.2 3) * detSign F.1 (F.2 1) (F.2 2) *
    detSign F.1 (F.2 0) (F.2 3)

/-- A cross ratio of signed powers is a signed power. -/
theorem monomial_div (hq : IsShape q) {a b c d : ℕ} {s t u v : ℤ} (hu : u * u = 1)
    (hv : v * v = 1) :
    ((s : ℂ) * q ^ a) * ((t : ℂ) * q ^ b) / (((u : ℂ) * q ^ c) * ((v : ℂ) * q ^ d)) =
      ((s * t * u * v : ℤ) : ℂ) * q ^ ((a : ℤ) + b - c - d) := by
  have h0 := hq.ne_zero
  have hu' : (u : ℂ) * u = 1 := by exact_mod_cast hu
  have hv' : (v : ℂ) * v = 1 := by exact_mod_cast hv
  rw [zpow_sub₀ h0, zpow_sub₀ h0, zpow_add₀ h0, zpow_natCast, zpow_natCast, zpow_natCast,
    zpow_natCast]
  have : (u : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one hu'
  have : (v : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one hv'
  push_cast
  field_simp
  linear_combination (-(s : ℂ) * t) * (hu' + (u : ℂ) * u * hv')

theorem detSign_mul_self : ∀ i k l, detSign i k l * detSign i k l = 1 := by decide +kernel

theorem crossRatio_tileVertex (hq : IsShape q) (F : IdealGluing.Flag (Fin 3)) :
    crossRatio (tileVertex q F.1 (F.2 0)) (tileVertex q F.1 (F.2 1)) (tileVertex q F.1 (F.2 2))
        (tileVertex q F.1 (F.2 3)) = (crossSign F : ℂ) * q ^ crossExp F := by
  have hne : ∀ {a b : Fin 4}, a ≠ b → F.2 a ≠ F.2 b := fun h => F.2.injective.ne h
  rw [crossRatio, vecDet_tileVertex hq _ (hne (by decide : (0 : Fin 4) ≠ 2)),
    vecDet_tileVertex hq _ (hne (by decide : (1 : Fin 4) ≠ 3)),
    vecDet_tileVertex hq _ (hne (by decide : (1 : Fin 4) ≠ 2)),
    vecDet_tileVertex hq _ (hne (by decide : (0 : Fin 4) ≠ 3)),
    monomial_div hq (detSign_mul_self _ _ _) (detSign_mul_self _ _ _)]
  rfl

/-! ### Signs and angles -/

/-- The signed powers that occur as cross ratios: `(exponent, sign)`. -/
def shapes : Finset (ℤ × ℤ) := {(1, 1), (-1, 1), (2, 1), (-2, 1), (3, -1), (-3, -1)}

/-- The argument of such a power as `c.1 * a + c.2 * π` with `a = -arg q`. -/
def shapeArg (p : ℤ × ℤ) : ℤ × ℤ :=
  (-p.1, if p.2 = 1 then 0 else if 0 < p.1 then 1 else -1)

theorem arg_shape (hq : IsShape q) {p : ℤ × ℤ} (hp : p ∈ shapes) :
    ((p.2 : ℂ) * q ^ p.1).arg = (shapeArg p).1 * (-q.arg) + (shapeArg p).2 * π ∧
      |((p.2 : ℂ) * q ^ p.1).arg| < π ∧ ((p.2 : ℂ) * q ^ p.1).arg ≠ 0 := by
  obtain ⟨h1, h2⟩ := hq.arg_mem
  set c : ℝ := (shapeArg p).1 * (-q.arg) + (shapeArg p).2 * π with hc
  have hcπ : |c| < π ∧ c ≠ 0 := by
    simp only [shapes, Finset.mem_insert, Finset.mem_singleton] at hp
    have := pi_pos
    rw [hc]
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨abs_lt.2 ⟨?_, ?_⟩, fun h0 => ?_⟩ <;> norm_num [shapeArg] at * <;> linarith
  have hn : 0 < ‖q‖ ^ p.1 := zpow_pos (norm_pos_iff.2 hq.ne_zero) _
  have key : (p.2 : ℂ) * q ^ p.1 = ((‖q‖ ^ p.1 : ℝ) : ℂ) * Complex.exp (c * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I q]
    rw [mul_zpow, ← Complex.exp_int_mul, ← Complex.ofReal_zpow, ← mul_assoc,
      mul_comm (p.2 : ℂ), mul_assoc]
    congr 1
    have e : (p.2 : ℂ) = Complex.exp (((shapeArg p).2 * π : ℝ) * Complex.I) := by
      simp only [shapes, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [shapeArg, Complex.exp_pi_mul_I, Complex.exp_neg]
    rw [e, ← Complex.exp_add, hc]
    congr 1
    simp [shapeArg]
    ring
  rw [key, Complex.exp_mul_I,
    Complex.arg_mul_cos_add_sin_mul_I hn ⟨(abs_lt.1 hcπ.1).1, (abs_lt.1 hcπ.1).2.le⟩]
  exact ⟨rfl, hcπ⟩

/-- The sign of the imaginary part of such a power. -/
def imSign (p : ℤ × ℤ) : ℤ :=
  if p ∈ ({(1, 1), (2, 1), (-3, -1)} : Finset (ℤ × ℤ)) then -1 else 1

theorem imSign_mul_im_pos (hq : IsShape q) {p : ℤ × ℤ} (hp : p ∈ shapes) :
    0 < (imSign p : ℝ) * ((p.2 : ℂ) * q ^ p.1).im := by
  obtain ⟨h1, h2⟩ := hq.arg_mem
  obtain ⟨e, hlt, hne⟩ := arg_shape hq hp
  set z : ℂ := (p.2 : ℂ) * q ^ p.1
  obtain ⟨hlo, hhi⟩ := abs_lt.1 hlt
  have := pi_pos
  have hsign : 0 < (imSign p : ℝ) * z.arg := by
    simp only [shapes, Finset.mem_insert, Finset.mem_singleton] at hp
    rw [e]
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [imSign, shapeArg, -Complex.arg_neg_iff] <;> linarith
  have hs : imSign p = 1 ∨ imSign p = -1 := by unfold imSign; split_ifs <;> simp
  rcases hs with hs | hs <;> rw [hs] at hsign ⊢ <;> simp [-Complex.arg_neg_iff] at hsign ⊢
  · refine lt_of_le_of_ne (Complex.arg_nonneg_iff.1 hsign.le) fun h => ?_
    rcases le_total 0 z.re with hr | hr
    · exact hne (Complex.arg_eq_zero_iff.2 ⟨hr, h.symm⟩)
    · rcases hr.eq_or_lt with hr | hr
      · exact hne (Complex.arg_eq_zero_iff.2 ⟨hr.symm.le, h.symm⟩)
      · linarith [Complex.arg_eq_pi_iff.2 ⟨hr, h.symm⟩]
  · exact Complex.arg_neg_iff.1 hsign

theorem crossExp_mem : ∀ F : IdealGluing.Flag (Fin 3), (crossExp F, crossSign F) ∈ shapes := by
  decide +kernel

/-- The dihedral angle at the edge of a flag. -/
theorem angle_gluing (hq : IsShape q) (F : IdealGluing.Flag (Fin 3)) :
    (gluing q).angle F = |((shapeArg (crossExp F, crossSign F)).1 : ℝ) * (-q.arg) +
      (shapeArg (crossExp F, crossSign F)).2 * π| := by
  have hne : ∀ {a b : Fin 4}, a ≠ b → vecDet (tileVertex q F.1 (F.2 a))
      (tileVertex q F.1 (F.2 b)) ≠ 0 := fun {a b} h => by
    rw [vecDet_tileVertex hq _ (F.2.injective.ne h)]
    refine mul_ne_zero (Int.cast_ne_zero.2 fun h0 => ?_) (pow_ne_zero _ hq.ne_zero)
    simpa [h0] using detSign_mul_self F.1 (F.2 a) (F.2 b)
  rw [(gluing q).angle_eq_abs_arg_crossRatio F (hne (by decide)) (hne (by decide))]
  show |(crossRatio (tileVertex q F.1 _) (tileVertex q F.1 _) (tileVertex q F.1 _)
    (tileVertex q F.1 _)).arg| = _
  rw [crossRatio_tileVertex hq F, (arg_shape hq (crossExp_mem F)).1]

/-- The dihedral angle as `c.1 * a + c.2 * π`. -/
def angleCoeff (F : IdealGluing.Flag (Fin 3)) : ℤ × ℤ :=
  let p := shapeArg (crossExp F, crossSign F)
  if 0 ≤ p.1 + 4 * p.2 then p else -p

theorem angle_gluing_eq (hq : IsShape q) (F : IdealGluing.Flag (Fin 3)) :
    (gluing q).angle F = (angleCoeff F).1 * (-q.arg) + (angleCoeff F).2 * π := by
  obtain ⟨h1, h2⟩ := hq.arg_mem
  have := pi_pos
  rw [angle_gluing hq, angleCoeff]
  have hF := crossExp_mem F
  generalize (crossExp F, crossSign F) = p at hF ⊢
  simp only [shapes, Finset.mem_insert, Finset.mem_singleton] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [shapeArg] <;>
    first
      | (rw [abs_of_nonneg (by linarith)])
      | (rw [abs_of_nonpos (by linarith)]; ring)
      | linarith

/-! ### The faces -/

theorem independent_tileVertex (hq : IsShape q) (i : Fin 3) : IsIndependent (tileVertex q i) := by
  have hne : ∀ {a b : Fin 4}, a ≠ b → vecDet (tileVertex q i a) (tileVertex q i b) ≠ 0 :=
    fun {a b} h => by
      rw [vecDet_tileVertex hq _ h]
      refine mul_ne_zero (Int.cast_ne_zero.2 fun h0 => ?_) (pow_ne_zero _ hq.ne_zero)
      simpa [h0] using detSign_mul_self i a b
  refine isIndependent_of_crossRatio (hne (by decide)) (hne (by decide)) (hne (by decide))
    (hne (by decide)) fun h => ?_
  have := imSign_mul_im_pos hq (crossExp_mem (i, 1))
  rw [← crossRatio_tileVertex hq (i, 1)] at this
  simp [h] at this

/-- The exponent and sign of the cross ratio of the image of an opposite vertex. -/
def outerCross (i : Fin 3) (a : Fin 4) : ℤ × ℤ :=
  let e := permTable i a a
  let τ := Equiv.swap 2 e
  let j := tileNeighbour i a
  (outerExp i a (τ 0) + detExp j (τ 1) (τ 3) - outerExp i a (τ 1) - detExp j (τ 0) (τ 3),
    outerSign i a (τ 0) * detSign j (τ 1) (τ 3) * outerSign i a (τ 1) * detSign j (τ 0) (τ 3))

theorem outer_table : ∀ i a,
    outerCross i a ∈ shapes ∧ outerSign i a (Equiv.swap 2 (permTable i a a) 1) *
      outerSign i a (Equiv.swap 2 (permTable i a a) 1) = 1 ∧
    imSign (outerCross i a) * imSign (crossExp (tileNeighbour i a, Equiv.swap 2 (permTable i a a)),
      crossSign (tileNeighbour i a, Equiv.swap 2 (permTable i a a))) = -1 := by
  decide +kernel

theorem gluing_opposite (hq : IsShape q) (i : Fin 3) (a : Fin 4) :
    coord (tileVertex q (tileNeighbour i a))
      (nullForm (((gluing q).pairing i a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ tileVertex q i a))
      (permTable i a a) < 0 := by
  set e := permTable i a a
  set j := tileNeighbour i a
  set τ : Equiv.Perm (Fin 4) := Equiv.swap 2 e with hτ
  set x := ((gluing q).pairing i a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ tileVertex q i a
  have hτ2 : τ 2 = e := Equiv.swap_apply_left _ _
  have hne : ∀ {k : Fin 4}, k ≠ 2 → τ k ≠ e := fun h => hτ2 ▸ τ.injective.ne h
  obtain ⟨hmem, hs, hsgn⟩ := outer_table i a
  rw [← hτ2]
  refine coord_neg_of_crossRatio (independent_tileVertex hq j) τ ?_ ?_
  · rw [vecDet_outer hq i (hne (by decide))]
    refine mul_ne_zero (Int.cast_ne_zero.2 fun h0 => ?_) (pow_ne_zero _ hq.ne_zero)
    rw [← hτ] at hs
    simp [h0] at hs
  · have e₁ := crossRatio_tileVertex hq (j, τ)
    simp only at e₁
    have e₂ : crossRatio (tileVertex q j (τ 0)) (tileVertex q j (τ 1)) x (tileVertex q j (τ 3)) =
        ((outerCross i a).2 : ℂ) * q ^ (outerCross i a).1 := by
      rw [crossRatio, vecDet_outer hq i (hne (by decide)), vecDet_outer hq i (hne (by decide)),
        vecDet_tileVertex hq _ (τ.injective.ne (by decide : (1 : Fin 4) ≠ 3)),
        vecDet_tileVertex hq _ (τ.injective.ne (by decide : (0 : Fin 4) ≠ 3)),
        monomial_div hq (by rw [← hτ] at hs; exact hs) (detSign_mul_self _ _ _)]
      rfl
    rw [e₁, e₂]
    have p₁ := imSign_mul_im_pos hq (crossExp_mem (j, τ))
    have p₂ := imSign_mul_im_pos hq hmem
    have hsgn' : (imSign (outerCross i a) : ℝ) * imSign (crossExp (j, τ),
      crossSign (j, τ)) = -1 := by
      exact_mod_cast hsgn
    have hpos := mul_pos p₁ p₂
    simp only at hpos ⊢
    nlinarith

/-- The faces match. -/
theorem isMatched_gluing (hq : IsShape q) : (gluing q).IsMatched where
  independent := independent_tileVertex hq
  nullForm_pairing i a b hb := by
    rcases pairing_mulVec hq i a b hb with h | h <;>
      [exact congrArg nullForm h; refine (congrArg nullForm h).trans ?_]
    ext c d
    simp [nullForm_apply, gluing, tilePerm]
  opposite := gluing_opposite hq
  neighbour_neighbour := by
    show ∀ i a, tileNeighbour (tileNeighbour i a) (permTable i a a) = i
    decide +kernel
  perm_neighbour := by
    show ∀ i a, tilePerm (tileNeighbour i a) (permTable i a a) = (tilePerm i a).symm
    decide +kernel
  ne_self := by
    show ∀ i a, ¬(tileNeighbour i a = i ∧ permTable i a a = a)
    decide +kernel

/-! ### The edges -/

/-- The next flag round an edge. -/
def nextFlag (F : IdealGluing.Flag (Fin 3)) : IdealGluing.Flag (Fin 3) :=
  (tileNeighbour F.1 (F.2 3), tilePerm F.1 (F.2 3) * F.2 * Equiv.swap 2 3)

/-- A first flag of each of the three cycles of edges. -/
def startFlag : Fin 3 → IdealGluing.Flag (Fin 3) :=
  ![(0, 1), (0, Equiv.swap 1 2), (0, tilePerm 1 1)]

/-- The lengths of the cycles of edges. -/
def cycleLength : Fin 3 → ℕ := ![7, 6, 5]

/-- The crossings of a cycle, as tetrahedron and face. -/
def crossed (c : Fin 3) (n : ℕ) : Fin 3 × Fin 4 :=
  ((nextFlag^[n] (startFlag c)).1, (nextFlag^[n] (startFlag c)).2 3)

theorem cycle_table : ∀ c, nextFlag^[cycleLength c] (startFlag c) = startFlag c ∧
    (∀ t < cycleLength c, ∀ s < t,
      ¬IdealGluing.SameEdge (nextFlag^[s] (startFlag c)) (nextFlag^[t] (startFlag c))) ∧
    (∑ t ∈ Finset.range (cycleLength c), angleCoeff (nextFlag^[t] (startFlag c))) = (0, 2) := by
  decide +kernel

theorem exists_cycle_table : ∀ i k l, k ≠ l → ∃ c, ∃ t < cycleLength c,
    (nextFlag^[t] (startFlag c)).1 = i ∧
    ((nextFlag^[t] (startFlag c)).2 0 = k ∧ (nextFlag^[t] (startFlag c)).2 1 = l ∨
      (nextFlag^[t] (startFlag c)).2 0 = l ∧ (nextFlag^[t] (startFlag c)).2 1 = k) := by
  decide +kernel

theorem crossed_table :
    (List.range 7).map (crossed 0) = [(0, 3), (2, 3), (1, 0), (0, 2), (2, 2), (1, 2), (2, 0)] ∧
      (List.range 6).map (crossed 1) = [(0, 3), (2, 0), (0, 1), (1, 1), (2, 3), (1, 3)] ∧
      (List.range 5).map (crossed 2) = [(0, 3), (2, 2), (1, 0), (0, 1), (1, 0)] := by
  decide +kernel

/-- The angles round each edge have sum `2π`. -/
theorem sum_angle_gluing (hq : IsShape q) (c : Fin 3) :
    ∑ t ∈ Finset.range (cycleLength c), (gluing q).angle (nextFlag^[t] (startFlag c)) = 2 * π := by
  simp only [angle_gluing_eq hq, Finset.sum_add_distrib, ← Finset.sum_mul, ← Int.cast_sum,
    ← Prod.fst_sum, ← Prod.snd_sum, (cycle_table c).2.2]
  simp

/-- The products round the edges are one. -/
theorem cycleElt_gluing (hq : IsShape q) (c : Fin 3) :
    (gluing q).cycleElt (gluing q).pairing (startFlag c) (cycleLength c) = 1 := by
  have h := hq.cube
  obtain ⟨hA, hA', hB, hB', hC, hC'⟩ := coe_pairings hq
  have e : ∀ n, ((gluing q).pairing ((gluing q).next^[n] (startFlag c)).1
      (((gluing q).next^[n] (startFlag c)).2 3)) =
      (gluing q).pairing (crossed c n).1 (crossed c n).2 := fun n => rfl
  obtain ⟨t0, t1, t2⟩ := crossed_table
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.cons.injEq, and_true] at t0 t1 t2
  obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
  · rw [show cycleLength 0 = 7 from rfl]
    simp only [IdealGluing.cycleElt, e]
    simp [t0, gluing, commutatorMatrix, mul_assoc]
  · rw [show cycleLength 1 = 6 from rfl]
    simp only [IdealGluing.cycleElt, e]
    simp [t1, gluing]
    refine Matrix.SpecialLinearGroup.ext _ _ fun a b => ?_
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one, hA', hB,
      hC, hC', Matrix.mul_fin_two]
    fin_cases a <;> fin_cases b <;> simp <;> grind
  · rw [show cycleLength 2 = 5 from rfl]
    simp only [IdealGluing.cycleElt, e]
    simp [t2, gluing]

/-- The conditions on the edges. -/
theorem isGauge_gluing (hq : IsShape q) : (gluing q).IsGauge (gluing q).pairingIsometry where
  smul_eq _ _ _ := rfl
  pairing_back := by
    intro i a
    show toIsometryEquiv _ = (toIsometryEquiv _)⁻¹
    rw [← map_inv]
    congr 1
    fin_cases i <;> fin_cases a <;> simp [gluing, tileNeighbour, tilePerm, permTable]
  exists_cycle i k l hkl := by
    obtain ⟨c, t, ht, h⟩ := exists_cycle_table i k l hkl
    obtain ⟨hit, hne, -⟩ := cycle_table c
    refine ⟨startFlag c, cycleLength c, t, ⟨hit, ?_, fun s u hsu hu => hne u hu s hsu,
      sum_angle_gluing hq c⟩, ht, h⟩
    show (gluing q).cycleElt (fun i a => toIsometryEquiv ((gluing q).pairing i a)) _ _ = 1
    rw [← IdealGluing.map_cycleElt]
    rw [cycleElt_gluing hq c]
    exact map_one _
  connected i j := by
    have h1 : ∀ i : Fin 3, Relation.EqvGen
        (fun i j => ∃ a, (gluing q).neighbour i a = j ∧
          (gluing q).pairingIsometry i a = 1) 0 i := by
      intro i
      fin_cases i
      · exact .refl _
      · exact .rel _ _ ⟨0, rfl, map_one _⟩
      · exact .rel _ _ ⟨3, rfl, map_one _⟩
    exact ((h1 i).symm _ _).trans _ _ _ (h1 j)

end Canon.FiveTwo

end
