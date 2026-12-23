import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.CrossRatio
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Isometry

/-!
# Four ideal tetrahedra for the knot `6₁`

Let `u` be the root in the first quadrant of `u ^ 4 + u ^ 2 - u + 1 = 0` and `r = 1 + u ^ (-2)`.
Four ideal tetrahedra with vertices in `ℤ[u]` are paired by a parabolic fixing `0`, a parabolic
fixing `1` and two further matrices. All determinants of pairs of vertices have, up to sign, one of
the values `u`, `u ^ (-2)`, `1`, `u r`, so each cross ratio is a product of powers of `u` and `r`,
and the faces and the four edges satisfy the conditions of a gluing.

## Main results

* `Canon.SixOne.isMatched_gluing`
* `Canon.SixOne.isGauge_gluing`
-/

noncomputable section

open Matrix Real
open scoped MatrixGroups

namespace Canon.SixOne

open UpperHalfSpace3 IdealTetrahedron

/-- The inverse of the square of a root of `u ^ 4 + u ^ 2 - u + 1`. -/
def invSq (u : ℂ) : ℂ := -(u + u ^ 2 + u ^ 3)

/-- The number `1 + u ^ (-2)`. -/
def ratio (u : ℂ) : ℂ := 1 + invSq u

/-- The hypotheses on `u` for the complete structure: the equation, and bounds that fix the root
through the arguments `α` of `u` and `β` of `ratio u`. -/
structure IsShape (u : ℂ) : Prop where
  quartic : u ^ 4 + u ^ 2 - u + 1 = 0
  arg_mem : u.arg ∈ Set.Ioo (π / 4) (π / 3)
  arg_ratio_mem : (ratio u).arg ∈ Set.Ioo (-(π / 2)) 0
  add_neg : u.arg + (ratio u).arg < 0
  three_add_lt : 3 * u.arg + (ratio u).arg < π / 2
  two_sub_lt : 2 * u.arg - (ratio u).arg < π

theorem IsShape.ne_zero {u : ℂ} (hu : IsShape u) : u ≠ 0 := fun h => by
  have := hu.quartic
  simp [h] at this

theorem IsShape.ratio_ne_zero {u : ℂ} (hu : IsShape u) : ratio u ≠ 0 := fun h => by
  have := hu.arg_ratio_mem.2
  simp [h] at this

theorem IsShape.sq_mul_invSq {u : ℂ} (hu : IsShape u) : u ^ 2 * invSq u = 1 := by
  simp only [invSq]
  linear_combination (-u - 1) * hu.quartic

/-- The parabolic that fixes `0`. -/
def parabolicZero : SL(2, ℂ) := ⟨!![1, 0; 1, 1], by simp [det_fin_two]⟩

/-- The parabolic that fixes `1`. -/
def parabolicOne (u : ℂ) : SL(2, ℂ) :=
  ⟨!![ratio u, -invSq u; invSq u, 1 - invSq u], by simp [det_fin_two, ratio]; ring⟩

variable {u : ℂ}

/-- The matrix of the pairing between the second and third tetrahedron that has no fixed
vertex. -/
def sideMatrix (hu : IsShape u) : SL(2, ℂ) :=
  ⟨!![ratio u, u ^ 3 - 2; invSq u, u ^ 3 - ratio u], by
    have := hu.quartic
    simp [det_fin_two, ratio, invSq]
    grind⟩

/-- The vertices of the four tetrahedra. -/
def tileVertex (u : ℂ) : Fin 4 → Fin 4 → Fin 2 → ℂ :=
  ![![![1, 0], ![0, u], ![ratio u, invSq u], ![1, 1]],
    ![![1, 0], ![ratio u - u ^ 3, invSq u], ![ratio u, invSq u], ![1, 1]],
    ![![ratio u, invSq u], ![1 - u - u ^ 3, -u], ![0, u], ![1, 0]],
    ![![ratio u, invSq u], ![1 - u - u ^ 3, 1 - 2 * u - u ^ 3], ![0, u], ![1, 1]]]

/-- The tetrahedra across the faces. -/
def tileNeighbour : Fin 4 → Fin 4 → Fin 4 :=
  ![![3, 1, 3, 2], ![3, 0, 2, 2], ![3, 0, 1, 1], ![2, 0, 0, 1]]

/-- The correspondence of the vertices across the faces. -/
def permTable : Fin 4 → Fin 4 → Fin 4 → Fin 4 :=
  ![![![1, 2, 0, 3], ![0, 1, 2, 3], ![0, 1, 2, 3], ![3, 2, 0, 1]],
    ![![3, 0, 1, 2], ![0, 1, 2, 3], ![1, 0, 3, 2], ![0, 3, 1, 2]],
    ![![0, 1, 2, 3], ![2, 3, 1, 0], ![0, 2, 3, 1], ![1, 0, 3, 2]],
    ![![0, 1, 2, 3], ![2, 0, 1, 3], ![0, 1, 2, 3], ![1, 2, 3, 0]]]

theorem permTable_inverse : ∀ i a b,
    permTable (tileNeighbour i a) (permTable i a a) (permTable i a b) = b ∧
      permTable i a (permTable (tileNeighbour i a) (permTable i a a) b) = b := by
  decide +kernel

/-- The correspondence of the vertices as permutations. -/
def tilePerm (i : Fin 4) (a : Fin 4) : Equiv.Perm (Fin 4) where
  toFun := permTable i a
  invFun := permTable (tileNeighbour i a) (permTable i a a)
  left_inv b := (permTable_inverse i a b).1
  right_inv b := (permTable_inverse i a b).2

/-- The four tetrahedra with their pairings. -/
def gluing (hu : IsShape u) : IdealGluing (Fin 4) where
  vertex := tileVertex u
  neighbour := tileNeighbour
  perm := tilePerm
  pairing :=
    let T := parabolicZero
    let A := parabolicOne u
    let M := sideMatrix hu
    let B := M * M
    ![![1, 1, A, 1], ![B, 1, B, M], ![T, 1, M⁻¹, B⁻¹], ![T⁻¹, 1, A⁻¹, B⁻¹]]

/-- The entries of the matrices of the pairings. -/
theorem coe_pairings (hu : IsShape u) :
    (parabolicZero : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 1, 1] ∧
      ((parabolicZero⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; -1, 1] ∧
      (parabolicOne u : Matrix (Fin 2) (Fin 2) ℂ) =
        !![ratio u, -invSq u; invSq u, 1 - invSq u] ∧
      (((parabolicOne u)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
        !![1 - invSq u, invSq u; -invSq u, ratio u] ∧
      (sideMatrix hu : Matrix (Fin 2) (Fin 2) ℂ) =
        !![ratio u, u ^ 3 - 2; invSq u, u ^ 3 - ratio u] ∧
      (((sideMatrix hu)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
        !![u ^ 3 - ratio u, 2 - u ^ 3; -invSq u, ratio u] ∧
      ((sideMatrix hu * sideMatrix hu : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
        !![u + u ^ 3 - 1, 1 - u - u ^ 3; u, -2 * u] := by
  have h := hu.quartic
  have hM : (sideMatrix hu : Matrix (Fin 2) (Fin 2) ℂ) =
      !![ratio u, u ^ 3 - 2; invSq u, u ^ 3 - ratio u] := rfl
  have hB : ((sideMatrix hu * sideMatrix hu : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![u + u ^ 3 - 1, 1 - u - u ^ 3; u, -2 * u] := by
    rw [Matrix.SpecialLinearGroup.coe_mul, hM, Matrix.mul_fin_two]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [ratio, invSq] <;> grind
  refine ⟨rfl, ?_, rfl, ?_, hM, ?_, hB⟩
  all_goals rw [Matrix.SpecialLinearGroup.coe_inv]
  · exact (congrArg adjugate (show (parabolicZero : Matrix (Fin 2) (Fin 2) ℂ) = _ from rfl)).trans
      ((Matrix.adjugate_fin_two_of _ _ _ _).trans (by rw [neg_zero]))
  · exact (Matrix.adjugate_fin_two_of _ _ _ _).trans (by rw [neg_neg])
  · rw [hM, Matrix.adjugate_fin_two_of, neg_sub]

/-- The sign relating the image of a vertex to the vertex of the partner face. -/
def pairSign : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, -1, 1, 1], ![1, 1, 1, 1]],
    ![![1, -1, -1, -1], ![1, 1, 1, 1], ![-1, -1, 1, -1], ![1, -1, -1, 1]],
    ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, -1, 1, -1], ![-1, -1, -1, 1]],
    ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, -1, 1, 1], ![-1, -1, -1, 1]]]

/-- The pairings take the vertices of a face to those of the partner face, up to sign. -/
theorem pairing_mulVec (hu : IsShape u) (i : Fin 4) (a b : Fin 4) (hb : b ≠ a) :
    ((gluing hu).pairing i a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ tileVertex u i b =
      (pairSign i a b : ℂ) • tileVertex u (tileNeighbour i a) (permTable i a b) := by
  have h := hu.quartic
  obtain ⟨hT, hT', hA, hA', hM, hM', hB⟩ := coe_pairings hu
  fin_cases i <;> fin_cases a <;> fin_cases b <;> first
    | exact absurd rfl hb
    | (funext j; fin_cases j <;>
        simp [gluing, tileVertex, tileNeighbour, permTable, pairSign, hT, hT', hA, hA', hM, hM',
          hB, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ratio, invSq] <;> grind)

theorem pairSign_mul_self : ∀ i a b, pairSign i a b * pairSign i a b = 1 := by decide +kernel

/-! ### Determinants and cross ratios -/

/-- The values of the determinants of two vertices. -/
def edgeValue (u : ℂ) : Fin 4 → ℂ := ![u, invSq u, 1, u * ratio u]

/-- The exponents of `u` and of `ratio u` in these values. -/
def edgeExp : Fin 4 → ℤ × ℤ := ![(1, 0), (-2, 0), (0, 0), (1, 1)]

theorem edgeValue_eq (hu : IsShape u) (c : Fin 4) :
    edgeValue u c = u ^ (edgeExp c).1 * ratio u ^ (edgeExp c).2 := by
  fin_cases c <;> simp [edgeValue, edgeExp]
  exact eq_inv_of_mul_eq_one_right hu.sq_mul_invSq

/-- Which of the values the determinant of two vertices is. -/
def detClass : Fin 4 → Fin 4 → Fin 4 → Fin 4 :=
  ![![![0, 0, 1, 2], ![0, 0, 3, 0], ![1, 3, 0, 2], ![2, 0, 2, 0]],
    ![![0, 1, 1, 2], ![1, 0, 0, 3], ![1, 0, 0, 2], ![2, 3, 2, 0]],
    ![![0, 1, 3, 1], ![1, 0, 2, 0], ![3, 2, 0, 0], ![1, 0, 0, 0]],
    ![![0, 0, 3, 2], ![0, 0, 2, 0], ![3, 2, 0, 0], ![2, 0, 0, 0]]]

/-- The sign of the determinant of two vertices. -/
def detSign : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![1, 1, 1, 1], ![-1, 1, -1, -1], ![-1, 1, 1, 1], ![-1, 1, -1, 1]],
    ![![1, 1, 1, 1], ![-1, 1, -1, 1], ![-1, 1, 1, 1], ![-1, -1, -1, 1]],
    ![![1, -1, 1, -1], ![1, 1, 1, 1], ![-1, -1, 1, -1], ![1, -1, 1, 1]],
    ![![1, -1, 1, 1], ![1, 1, 1, 1], ![-1, -1, 1, -1], ![-1, -1, 1, 1]]]

/-- Which of the values the determinant of a vertex of a partner face and the image of the opposite
vertex is. -/
def outerClass : Fin 4 → Fin 4 → Fin 4 → Fin 4 :=
  ![![![1, 0, 0, 2], ![0, 0, 3, 0], ![1, 3, 0, 2], ![2, 0, 0, 2]],
    ![![1, 1, 2, 0], ![1, 0, 0, 3], ![0, 1, 2, 0], ![2, 2, 0, 3]],
    ![![0, 1, 3, 1], ![0, 2, 1, 0], ![3, 0, 2, 0], ![0, 1, 0, 0]],
    ![![0, 0, 3, 2], ![0, 2, 0, 0], ![3, 2, 0, 0], ![0, 2, 0, 0]]]

/-- The sign of the determinant of a vertex of a partner face and the image of the opposite
vertex. -/
def outerSign : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![-1, 1, -1, -1], ![1, 1, 1, 1], ![1, 1, 1, -1], ![1, 1, -1, 1]],
    ![![1, 1, 1, 1], ![1, 1, 1, -1], ![1, -1, 1, 1], ![1, -1, 1, -1]],
    ![![1, 1, -1, 1], ![-1, -1, -1, 1], ![1, -1, -1, 1], ![-1, 1, 1, 1]],
    ![![1, 1, -1, -1], ![1, -1, -1, -1], ![1, -1, 1, 1], ![1, -1, -1, 1]]]

theorem vecDet_tileVertex (hu : IsShape u) (i : Fin 4) {k l : Fin 4} (hkl : k ≠ l) :
    vecDet (tileVertex u i k) (tileVertex u i l) =
      (detSign i k l : ℂ) * edgeValue u (detClass i k l) := by
  have h := hu.quartic
  fin_cases i <;> fin_cases k <;> fin_cases l <;> first
    | exact absurd rfl hkl
    | (simp [vecDet, tileVertex, detSign, detClass, edgeValue, ratio, invSq] <;> grind)

theorem vecDet_outer (hu : IsShape u) (i : Fin 4) {a k : Fin 4} (hk : k ≠ permTable i a a) :
    vecDet (tileVertex u (tileNeighbour i a) k)
        (((gluing hu).pairing i a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ tileVertex u i a) =
      (outerSign i a k : ℂ) * edgeValue u (outerClass i a k) := by
  have h := hu.quartic
  obtain ⟨hT, hT', hA, hA', hM, hM', hB⟩ := coe_pairings hu
  fin_cases i <;> fin_cases a <;> fin_cases k <;> first
    | exact absurd rfl hk
    | (simp [vecDet, gluing, tileVertex, tileNeighbour, hT, hT', hA, hA', hM, hM', hB,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, outerSign, outerClass, edgeValue, ratio,
        invSq] <;> grind)

theorem detSign_mul_self : ∀ i k l, detSign i k l * detSign i k l = 1 := by decide +kernel

theorem edgeValue_ne_zero (hu : IsShape u) (c : Fin 4) : edgeValue u c ≠ 0 := by
  rw [edgeValue_eq hu]
  exact mul_ne_zero (zpow_ne_zero _ hu.ne_zero) (zpow_ne_zero _ hu.ratio_ne_zero)

theorem vecDet_tileVertex_ne_zero (hu : IsShape u) (i : Fin 4) {k l : Fin 4} (hkl : k ≠ l) :
    vecDet (tileVertex u i k) (tileVertex u i l) ≠ 0 := by
  rw [vecDet_tileVertex hu i hkl]
  refine mul_ne_zero (Int.cast_ne_zero.2 fun h0 => ?_) (edgeValue_ne_zero hu _)
  simpa [h0] using detSign_mul_self i k l

/-- The exponents of `u` and of `ratio u`, and the sign, of a signed product of powers. -/
abbrev Monomial : Type := ℤ × ℤ × ℤ

/-- The number given by exponents and a sign. -/
def monomialValue (u : ℂ) (p : Monomial) : ℂ := (p.2.2 : ℂ) * (u ^ p.1 * ratio u ^ p.2.1)

/-- The exponents and sign of a cross ratio of signed edge values. -/
def quotientExp (a b c d : Fin 4) (s t x y : ℤ) : Monomial :=
  ((edgeExp a).1 + (edgeExp b).1 - (edgeExp c).1 - (edgeExp d).1,
    (edgeExp a).2 + (edgeExp b).2 - (edgeExp c).2 - (edgeExp d).2, s * t * x * y)

/-- A cross ratio of signed edge values is a signed product of powers. -/
theorem quotient_eq (hu : IsShape u) {a b c d : Fin 4} {s t x y : ℤ} (hx : x * x = 1)
    (hy : y * y = 1) :
    ((s : ℂ) * edgeValue u a) * ((t : ℂ) * edgeValue u b) /
        (((x : ℂ) * edgeValue u c) * ((y : ℂ) * edgeValue u d)) =
      monomialValue u (quotientExp a b c d s t x y) := by
  have h0 := hu.ne_zero
  have h1 := hu.ratio_ne_zero
  have hx' : (x : ℂ) * x = 1 := by exact_mod_cast hx
  have hy' : (y : ℂ) * y = 1 := by exact_mod_cast hy
  simp only [monomialValue, quotientExp, edgeValue_eq hu, zpow_sub₀ h0, zpow_sub₀ h1,
    zpow_add₀ h0, zpow_add₀ h1]
  have : (x : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one hx'
  have : (y : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one hy'
  push_cast
  field_simp
  linear_combination (-(s : ℂ) * t) * (hx' + (x : ℂ) * x * hy')

/-- The exponents and sign of the cross ratio along a flag. -/
def flagExp (F : IdealGluing.Flag (Fin 4)) : Monomial :=
  let e := fun k l => detClass F.1 (F.2 k) (F.2 l)
  let s := fun k l => detSign F.1 (F.2 k) (F.2 l)
  quotientExp (e 0 2) (e 1 3) (e 1 2) (e 0 3) (s 0 2) (s 1 3) (s 1 2) (s 0 3)

theorem crossRatio_tileVertex (hu : IsShape u) (F : IdealGluing.Flag (Fin 4)) :
    crossRatio (tileVertex u F.1 (F.2 0)) (tileVertex u F.1 (F.2 1)) (tileVertex u F.1 (F.2 2))
        (tileVertex u F.1 (F.2 3)) = monomialValue u (flagExp F) := by
  have hne : ∀ {a b : Fin 4}, a ≠ b → F.2 a ≠ F.2 b := fun h => F.2.injective.ne h
  rw [crossRatio, vecDet_tileVertex hu _ (hne (by decide : (0 : Fin 4) ≠ 2)),
    vecDet_tileVertex hu _ (hne (by decide : (1 : Fin 4) ≠ 3)),
    vecDet_tileVertex hu _ (hne (by decide : (1 : Fin 4) ≠ 2)),
    vecDet_tileVertex hu _ (hne (by decide : (0 : Fin 4) ≠ 3)),
    quotient_eq hu (detSign_mul_self _ _ _) (detSign_mul_self _ _ _)]
  rfl

/-! ### Signs and angles -/

/-- The cross ratios in the upper half-plane. -/
def upperShapes : Finset Monomial :=
  {(-4, -1, -1), (-2, 0, -1), (-2, 1, -1), (-1, -1, 1), (0, -1, 1), (1, 0, 1), (2, 1, 1),
    (3, 0, 1), (3, 1, 1)}

/-- All cross ratios that occur: those in the upper half-plane and their inverses. -/
def shapes : Finset Monomial :=
  upperShapes ∪ {(4, 1, -1), (2, 0, -1), (2, -1, -1), (1, 1, 1), (0, 1, 1), (-1, 0, 1),
    (-2, -1, 1), (-3, 0, 1), (-3, -1, 1)}

/-- The multiple of `π` in the argument of such a number. -/
def turns (p : Monomial) : ℤ := if p.2.2 = 1 then 0 else if 0 < p.1 then -1 else 1

/-- The argument of such a number, by the arguments of `u` and of `ratio u`. -/
def shapeArg (u : ℂ) (p : Monomial) : ℝ :=
  p.1 * u.arg + p.2.1 * (ratio u).arg + turns p * π

theorem shapeArg_mem (hu : IsShape u) {p : Monomial} (hp : p ∈ shapes) :
    if p ∈ upperShapes then shapeArg u p ∈ Set.Ioo 0 π else shapeArg u p ∈ Set.Ioo (-π) 0 := by
  obtain ⟨a1, a2⟩ := hu.arg_mem
  obtain ⟨b1, b2⟩ := hu.arg_ratio_mem
  have := hu.add_neg
  have := hu.three_add_lt
  have := hu.two_sub_lt
  simp only [shapes, upperShapes, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hp ⊢
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [shapeArg] <;> generalize u.arg = α at * <;> generalize (ratio u).arg = β at * <;>
    norm_num [turns] <;> constructor <;> linarith

/-- The argument of such a number lies strictly between `0` and `π` in absolute value. -/
theorem abs_shapeArg (hu : IsShape u) {p : Monomial} (hp : p ∈ shapes) :
    |shapeArg u p| < π ∧ shapeArg u p ≠ 0 := by
  have := pi_pos
  have h := shapeArg_mem hu hp
  split_ifs at h <;> exact ⟨abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun e => by simp [e] at h⟩

theorem arg_monomialValue (hu : IsShape u) {p : Monomial} (hp : p ∈ shapes) :
    (monomialValue u p).arg = shapeArg u p := by
  obtain ⟨hlt, -⟩ := abs_shapeArg hu hp
  set c := shapeArg u p with hc
  have hn : 0 < ‖u‖ ^ p.1 * ‖ratio u‖ ^ p.2.1 := mul_pos (zpow_pos (norm_pos_iff.2 hu.ne_zero) _)
    (zpow_pos (norm_pos_iff.2 hu.ratio_ne_zero) _)
  have e : (p.2.2 : ℂ) = Complex.exp ((turns p * π : ℝ) * Complex.I) := by
    simp only [shapes, upperShapes, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hp
    rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [turns, Complex.exp_pi_mul_I, Complex.exp_neg]
  have key : monomialValue u p =
      ((‖u‖ ^ p.1 * ‖ratio u‖ ^ p.2.1 : ℝ) : ℂ) * Complex.exp (c * Complex.I) := by
    have hpolar : ∀ (z : ℂ) (n : ℤ),
        z ^ n = (‖z‖ : ℂ) ^ n * Complex.exp (n * (z.arg * Complex.I)) := fun z n => by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
      rw [mul_zpow, Complex.exp_int_mul]
    rw [monomialValue, e, hpolar u, hpolar (ratio u), hc, shapeArg]
    push_cast
    rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add, mul_assoc (p.1 : ℂ),
      mul_assoc (p.2.1 : ℂ)]
    ring
  rw [key, Complex.exp_mul_I,
    Complex.arg_mul_cos_add_sin_mul_I hn ⟨(abs_lt.1 hlt).1, (abs_lt.1 hlt).2.le⟩]

/-- The sign of the imaginary part of such a number. -/
def imSign (p : Monomial) : ℤ := if p ∈ upperShapes then 1 else -1

theorem imSign_mul_im_pos (hu : IsShape u) {p : Monomial} (hp : p ∈ shapes) :
    0 < (imSign p : ℝ) * (monomialValue u p).im := by
  have e := arg_monomialValue hu hp
  obtain ⟨hlt, hne⟩ := abs_shapeArg hu hp
  have h := shapeArg_mem hu hp
  have hz : monomialValue u p ≠ 0 := fun h0 => hne (by rw [← e, h0, Complex.arg_zero])
  rw [← Complex.norm_mul_sin_arg (monomialValue u p), e]
  have hn := norm_pos_iff.2 hz
  unfold imSign
  split_ifs at h ⊢ with hm
  · simpa using mul_pos hn (sin_pos_of_pos_of_lt_pi h.1 h.2)
  · simpa using mul_neg_of_pos_of_neg hn (sin_neg_of_neg_of_neg_pi_lt h.2 h.1)

theorem flagExp_mem : ∀ F : IdealGluing.Flag (Fin 4), flagExp F ∈ shapes := by
  decide +kernel

/-- The dihedral angle at the edge of a flag. -/
theorem angle_gluing (hu : IsShape u) (F : IdealGluing.Flag (Fin 4)) :
    (gluing hu).angle F = |shapeArg u (flagExp F)| := by
  have hne : ∀ {a b : Fin 4}, a ≠ b → vecDet (tileVertex u F.1 (F.2 a))
      (tileVertex u F.1 (F.2 b)) ≠ 0 := fun {a b} h =>
    vecDet_tileVertex_ne_zero hu _ (F.2.injective.ne h)
  rw [(gluing hu).angle_eq_abs_arg_crossRatio F (hne (by decide)) (hne (by decide))]
  show |(crossRatio (tileVertex u F.1 _) (tileVertex u F.1 _) (tileVertex u F.1 _)
    (tileVertex u F.1 _)).arg| = _
  rw [crossRatio_tileVertex hu F, arg_monomialValue hu (flagExp_mem F)]

/-- The dihedral angle as a combination of the arguments of `u` and `ratio u` and `π`. -/
def angleCoeff (F : IdealGluing.Flag (Fin 4)) : Monomial :=
  let p := flagExp F
  imSign p • (p.1, p.2.1, turns p)

theorem angle_gluing_eq (hu : IsShape u) (F : IdealGluing.Flag (Fin 4)) :
    (gluing hu).angle F = (angleCoeff F).1 * u.arg + (angleCoeff F).2.1 * (ratio u).arg +
      (angleCoeff F).2.2 * π := by
  rw [angle_gluing hu, angleCoeff, imSign]
  have h := shapeArg_mem hu (flagExp_mem F)
  split_ifs at h ⊢
  · rw [abs_of_pos h.1]
    simp [shapeArg]
  · rw [abs_of_neg h.2]
    simp [shapeArg]
    ring

/-! ### The faces -/

theorem independent_tileVertex (hu : IsShape u) (i : Fin 4) : IsIndependent (tileVertex u i) := by
  refine isIndependent_of_crossRatio (vecDet_tileVertex_ne_zero hu i (by decide))
    (vecDet_tileVertex_ne_zero hu i (by decide)) (vecDet_tileVertex_ne_zero hu i (by decide))
    (vecDet_tileVertex_ne_zero hu i (by decide)) fun h => ?_
  have := imSign_mul_im_pos hu (flagExp_mem (i, 1))
  rw [← crossRatio_tileVertex hu (i, 1)] at this
  simp [h] at this

/-- The exponents and sign of the cross ratio of the image of an opposite vertex. -/
def outerExp (i : Fin 4) (a : Fin 4) : Monomial :=
  let τ := Equiv.swap 2 (permTable i a a)
  let j := tileNeighbour i a
  quotientExp (outerClass i a (τ 0)) (detClass j (τ 1) (τ 3)) (outerClass i a (τ 1))
    (detClass j (τ 0) (τ 3)) (outerSign i a (τ 0)) (detSign j (τ 1) (τ 3)) (outerSign i a (τ 1))
    (detSign j (τ 0) (τ 3))

theorem outer_table : ∀ i a,
    outerExp i a ∈ shapes ∧ outerSign i a (Equiv.swap 2 (permTable i a a) 1) *
      outerSign i a (Equiv.swap 2 (permTable i a a) 1) = 1 ∧
    imSign (outerExp i a) *
      imSign (flagExp (tileNeighbour i a, Equiv.swap 2 (permTable i a a))) = -1 := by
  decide +kernel

theorem gluing_opposite (hu : IsShape u) (i : Fin 4) (a : Fin 4) :
    coord (tileVertex u (tileNeighbour i a))
      (nullForm (((gluing hu).pairing i a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ tileVertex u i a))
      (permTable i a a) < 0 := by
  set e := permTable i a a
  set j := tileNeighbour i a
  set τ : Equiv.Perm (Fin 4) := Equiv.swap 2 e with hτ
  set x := ((gluing hu).pairing i a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ tileVertex u i a
  have hτ2 : τ 2 = e := Equiv.swap_apply_left _ _
  have hne : ∀ {k : Fin 4}, k ≠ 2 → τ k ≠ e := fun h => hτ2 ▸ τ.injective.ne h
  obtain ⟨hmem, hs, hsgn⟩ := outer_table i a
  rw [← hτ] at hs
  rw [← hτ2]
  refine coord_neg_of_crossRatio (independent_tileVertex hu j) τ ?_ ?_
  · rw [vecDet_outer hu i (hne (by decide))]
    refine mul_ne_zero (Int.cast_ne_zero.2 fun h0 => ?_) (edgeValue_ne_zero hu _)
    simp [h0] at hs
  · have e₁ := crossRatio_tileVertex hu (j, τ)
    simp only at e₁
    have e₂ : crossRatio (tileVertex u j (τ 0)) (tileVertex u j (τ 1)) x (tileVertex u j (τ 3)) =
        monomialValue u (outerExp i a) := by
      rw [crossRatio, vecDet_outer hu i (hne (by decide)), vecDet_outer hu i (hne (by decide)),
        vecDet_tileVertex hu _ (τ.injective.ne (by decide : (1 : Fin 4) ≠ 3)),
        vecDet_tileVertex hu _ (τ.injective.ne (by decide : (0 : Fin 4) ≠ 3)),
        quotient_eq hu hs (detSign_mul_self _ _ _)]
      rfl
    rw [e₁, e₂]
    have p₁ := imSign_mul_im_pos hu (flagExp_mem (j, τ))
    have p₂ := imSign_mul_im_pos hu hmem
    have hsgn' : (imSign (outerExp i a) : ℝ) * imSign (flagExp (j, τ)) = -1 := by
      exact_mod_cast hsgn
    have hpos := mul_pos p₁ p₂
    nlinarith

/-- The faces match. -/
theorem isMatched_gluing (hu : IsShape u) : (gluing hu).IsMatched where
  independent := independent_tileVertex hu
  nullForm_pairing i a b hb := by
    refine (congrArg nullForm (pairing_mulVec hu i a b hb)).trans ?_
    have h : (pairSign i a b : ℂ) * pairSign i a b = 1 := by
      exact_mod_cast pairSign_mul_self i a b
    ext c d
    simp [nullForm_apply, gluing, tilePerm]
    linear_combination (tileVertex u (tileNeighbour i a) (permTable i a b) c *
      starRingEnd ℂ (tileVertex u (tileNeighbour i a) (permTable i a b) d)) * h
  opposite := gluing_opposite hu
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
def nextFlag (F : IdealGluing.Flag (Fin 4)) : IdealGluing.Flag (Fin 4) :=
  (tileNeighbour F.1 (F.2 3), tilePerm F.1 (F.2 3) * F.2 * Equiv.swap 2 3)

/-- A first flag of each of the four cycles of edges. -/
def startFlag : Fin 4 → IdealGluing.Flag (Fin 4) :=
  ![(0, 1), (0, Equiv.swap 1 2), (0, tilePerm 1 3), (0, tilePerm 0 0)]

/-- The lengths of the cycles of edges. -/
def cycleLength : Fin 4 → ℕ := ![8, 5, 7, 4]

/-- The crossings of a cycle, as tetrahedron and face. -/
def crossed (c : Fin 4) (n : ℕ) : Fin 4 × Fin 4 :=
  ((nextFlag^[n] (startFlag c)).1, (nextFlag^[n] (startFlag c)).2 3)

theorem cycle_table : ∀ c, nextFlag^[cycleLength c] (startFlag c) = startFlag c ∧
    (∀ t < cycleLength c, ∀ s < t,
      ¬IdealGluing.SameEdge (nextFlag^[s] (startFlag c)) (nextFlag^[t] (startFlag c))) ∧
    (∑ t ∈ Finset.range (cycleLength c), angleCoeff (nextFlag^[t] (startFlag c))) = (0, 0, 2) := by
  decide +kernel

theorem exists_cycle_table : ∀ i k l, k ≠ l → ∃ c, ∃ t < cycleLength c,
    (nextFlag^[t] (startFlag c)).1 = i ∧
    ((nextFlag^[t] (startFlag c)).2 0 = k ∧ (nextFlag^[t] (startFlag c)).2 1 = l ∨
      (nextFlag^[t] (startFlag c)).2 0 = l ∧ (nextFlag^[t] (startFlag c)).2 1 = k) := by
  decide +kernel

theorem crossed_table :
    (List.range 8).map (crossed 0) =
        [(0, 3), (2, 0), (3, 1), (0, 2), (3, 0), (2, 2), (1, 0), (3, 2)] ∧
      (List.range 5).map (crossed 1) = [(0, 3), (2, 2), (1, 2), (2, 2), (1, 1)] ∧
      (List.range 7).map (crossed 2) = [(0, 2), (3, 1), (0, 1), (1, 0), (3, 0), (2, 3), (1, 1)] ∧
      (List.range 4).map (crossed 3) = [(0, 3), (2, 3), (1, 0), (3, 1)] := by
  decide +kernel

/-- The angles round each edge have sum `2π`. -/
theorem sum_angle_gluing (hu : IsShape u) (c : Fin 4) :
    ∑ t ∈ Finset.range (cycleLength c), (gluing hu).angle (nextFlag^[t] (startFlag c)) = 2 * π := by
  simp only [angle_gluing_eq hu, Finset.sum_add_distrib, ← Finset.sum_mul, ← Int.cast_sum,
    ← Prod.fst_sum, ← Prod.snd_sum, (cycle_table c).2.2]
  simp

/-- The products round the edges are one. -/
theorem cycleElt_gluing (hu : IsShape u) (c : Fin 4) :
    (gluing hu).cycleElt (gluing hu).pairing (startFlag c) (cycleLength c) = 1 := by
  have h := hu.quartic
  obtain ⟨hT, hT', hA, hA', hM, hM', hB⟩ := coe_pairings hu
  have e : ∀ n, ((gluing hu).pairing ((gluing hu).next^[n] (startFlag c)).1
      (((gluing hu).next^[n] (startFlag c)).2 3)) =
      (gluing hu).pairing (crossed c n).1 (crossed c n).2 := fun n => rfl
  obtain ⟨t0, t1, t2, t3⟩ := crossed_table
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.cons.injEq, and_true] at t0 t1 t2 t3
  obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> simp
  · rw [show cycleLength 0 = 8 from rfl]
    simp only [IdealGluing.cycleElt, e]
    simp [t0, gluing]
    refine Matrix.SpecialLinearGroup.ext _ _ fun a b => ?_
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one, hT, hT', hA,
      hA', hM', Matrix.mul_fin_two, ratio, invSq]
    fin_cases a <;> fin_cases b <;> simp <;> grind
  · rw [show cycleLength 1 = 5 from rfl]
    simp only [IdealGluing.cycleElt, e]
    simp [t1, gluing]
  · rw [show cycleLength 2 = 7 from rfl]
    simp only [IdealGluing.cycleElt, e]
    simp [t2, gluing]
    refine Matrix.SpecialLinearGroup.ext _ _ fun a b => ?_
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one, hT,
      hA', hM, hM', Matrix.mul_fin_two, ratio, invSq]
    fin_cases a <;> fin_cases b <;> simp <;> grind
  · rw [show cycleLength 3 = 4 from rfl]
    simp only [IdealGluing.cycleElt, e]
    simp [t3, gluing, mul_assoc]

/-- The conditions on the edges. -/
theorem isGauge_gluing (hu : IsShape u) :
    (gluing hu).IsGauge (gluing hu).pairingIsometry where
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
    refine ⟨startFlag c, cycleLength c, t, ⟨hit, ?_, fun s v hsv hv => hne v hv s hsv,
      sum_angle_gluing hu c⟩, ht, h⟩
    show (gluing hu).cycleElt (fun i a => toIsometryEquiv ((gluing hu).pairing i a)) _ _ = 1
    rw [← IdealGluing.map_cycleElt]
    rw [cycleElt_gluing hu c]
    exact map_one _
  connected i j := by
    have h1 : ∀ i : Fin 4, Relation.EqvGen
        (fun i j => ∃ a, (gluing hu).neighbour i a = j ∧ (gluing hu).pairingIsometry i a = 1)
        0 i := by
      intro i
      fin_cases i
      · exact .refl _
      · exact .rel _ _ ⟨1, rfl, map_one _⟩
      · exact .rel _ _ ⟨3, rfl, map_one _⟩
      · exact .rel _ _ ⟨0, rfl, map_one _⟩
    exact ((h1 i).symm _ _).trans _ _ _ (h1 j)

end Canon.SixOne

end
