import Canon.LieSuper.Basic
import Canon.Lemmas.LieSuper.Gl11
import Canon.Lemmas.LieSuper.Osp12
import Canon.Lemmas.LieSuper.SuperCenter
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Tests for Lie superalgebras

The running example is `gl(1|1)`, the `2 × 2` matrices with the supercommutator, in the basis
`H`, `G`, `Q₊`, `Q₋` of the source.  The simple example is `osp(1|2)`.  The general examples of
the source come last: every superalgebra under the supercommutator, `ofSuperalgebra`, and the
general linear Lie superalgebra `gl(V)` of a super vector space, `gl`, of which `gl(1|1)` is a
case.
-/

namespace LieSuperalgebraB.Sanity

open Matrix LieSuperalgebraB.Witness

/-! ### The example `gl(1|1)` -/

/-- The Lie superalgebra `gl(1|1)`: all `2 × 2` matrices, with the diagonal matrices even and the
antidiagonal matrices odd, and the supercommutator as bracket. -/
def gl11 : LieSuperalgebraB ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  part := parityPart deg11
  isCompl := isCompl_parityPart deg11
  bracket := gl11Bracket
  bracket_mem := fun _ _ _ _ hx hy =>
    superBracket_mem (mul_mem_parityPart deg11) gl11Bracket_of_mem hx hy
  bracket_skew := fun _ _ _ _ hx hy => superBracket_skew gl11Bracket_of_mem hx hy
  jacobi := fun _ _ _ _ _ _ hx hy hz =>
    superBracket_jacobi (mul_mem_parityPart deg11) gl11Bracket_of_mem hx hy hz

/-- The bracket of `gl(1|1)`, entry by entry. -/
theorem gl11_bracket_apply (x y : Matrix (Fin 2) (Fin 2) ℚ) :
    gl11.bracket x y =
      !![x 0 1 * y 1 0 + y 0 1 * x 1 0,
          x 0 0 * y 0 1 - y 0 0 * x 0 1 + x 0 1 * y 1 1 - y 0 1 * x 1 1;
        x 1 0 * y 0 0 - y 1 0 * x 0 0 + x 1 1 * y 1 0 - y 1 1 * x 1 0,
          x 1 0 * y 0 1 + y 1 0 * x 0 1] :=
  rfl

/-- A matrix of `gl(1|1)` is even exactly when it is diagonal. -/
theorem mem_gl11_part_zero (x : Matrix (Fin 2) (Fin 2) ℚ) :
    x ∈ gl11.part 0 ↔ x 0 1 = 0 ∧ x 1 0 = 0 := by
  constructor
  · exact fun hx => apply_eq_zero_of_mem_even hx
  · rintro ⟨h1, h2⟩ a b hab
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    fin_cases a <;> fin_cases b <;> simp_all [deg11]

/-- A matrix of `gl(1|1)` is odd exactly when it is antidiagonal. -/
theorem mem_gl11_part_one (x : Matrix (Fin 2) (Fin 2) ℚ) :
    x ∈ gl11.part 1 ↔ x 0 0 = 0 ∧ x 1 1 = 0 := by
  constructor
  · exact fun hx => apply_eq_zero_of_mem_odd hx
  · rintro ⟨h1, h2⟩ a b hab
    fin_cases a <;> fin_cases b <;> simp_all [deg11]

/-- The identity matrix `H`. -/
def H : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 1]

/-- The matrix `G`. -/
def G : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 0, 1]

/-- The matrix `Q₊`. -/
def Qp : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]

/-- The matrix `Q₋`. -/
def Qm : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]

theorem H_mem_even : H ∈ gl11.part 0 := by
  intro a b hab
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  fin_cases a <;> fin_cases b <;> simp_all [H, deg11]

theorem G_mem_even : G ∈ gl11.part 0 := by
  intro a b hab
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  fin_cases a <;> fin_cases b <;> simp_all [G, deg11]

theorem Qp_mem_odd : Qp ∈ gl11.part 1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [Qp, deg11]

theorem Qm_mem_odd : Qm ∈ gl11.part 1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [Qm, deg11]

/-- On homogeneous matrices the bracket of `gl(1|1)` is the supercommutator. -/
theorem gl11_bracket_of_mem {i j : ZMod 2} {a b : Matrix (Fin 2) (Fin 2) ℚ}
    (ha : a ∈ gl11.part i) (hb : b ∈ gl11.part j) :
    gl11.bracket a b = a * b - (-1 : ℚ) ^ (i.val * j.val) • (b * a) :=
  gl11Bracket_of_mem i j a b ha hb

/-- `[G, Q₊] = Q₊`. -/
theorem gl11_bracket_G_Qp : gl11.bracket G Qp = Qp := by
  rw [gl11_bracket_of_mem G_mem_even Qp_mem_odd]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [G, Qp]

/-- `[G, Q₋] = -Q₋`. -/
theorem gl11_bracket_G_Qm : gl11.bracket G Qm = -Qm := by
  rw [gl11_bracket_of_mem G_mem_even Qm_mem_odd]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [G, Qm]

/-- `[Q₊, Q₋] = H`: the bracket of two odd elements is an anticommutator. -/
theorem gl11_bracket_Qp_Qm : gl11.bracket Qp Qm = H := by
  rw [gl11_bracket_of_mem Qp_mem_odd Qm_mem_odd]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [H, Qp, Qm, ZMod.val_one]

/-- `[Q₋, Q₊] = H` as well. -/
theorem gl11_bracket_Qm_Qp : gl11.bracket Qm Qp = H := by
  rw [gl11_bracket_of_mem Qm_mem_odd Qp_mem_odd]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [H, Qp, Qm, ZMod.val_one]

/-- `[Q₊, Q₊] = 0`. -/
theorem gl11_bracket_Qp_Qp : gl11.bracket Qp Qp = 0 := by
  rw [gl11_bracket_of_mem Qp_mem_odd Qp_mem_odd]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Qp, ZMod.val_one]

/-- `[G, G] = 0`. -/
theorem gl11_bracket_G_G : gl11.bracket G G = 0 := by
  rw [gl11_bracket_of_mem G_mem_even G_mem_even]
  simp

/-! ### The supertrace form of `gl(1|1)` -/

/-- The supertrace form `⟨x, y⟩ = sTr (x y)` of `gl(1|1)`, the supertrace of a `2 × 2` matrix
being its even diagonal entry minus its odd diagonal entry. -/
def gl11Form (x y : Matrix (Fin 2) (Fin 2) ℚ) : ℚ :=
  (x * y) 0 0 - (x * y) 1 1

/-- The supertrace form of `gl(1|1)` is invariant: `⟨[x, z], y⟩ = ⟨x, [z, y]⟩`. -/
theorem gl11Form_bracket (x y z : Matrix (Fin 2) (Fin 2) ℚ) :
    gl11Form (gl11.bracket x z) y = gl11Form x (gl11.bracket z y) := by
  simp only [gl11Form, gl11_bracket_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp
  ring

/-- The supertrace form of `gl(1|1)` is supersymmetric: `⟨x, y⟩ = (-1)^(i j) ⟨y, x⟩` on homogeneous
matrices of degrees `i` and `j`. -/
theorem gl11Form_comm {i j : ZMod 2} {x y : Matrix (Fin 2) (Fin 2) ℚ}
    (hx : x ∈ gl11.part i) (hy : y ∈ gl11.part j) :
    gl11Form x y = (-1 : ℚ) ^ (i.val * j.val) * gl11Form y x := by
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one j with rfl | rfl
  · obtain ⟨hx1, hx2⟩ := (mem_gl11_part_zero x).1 hx
    obtain ⟨hy1, hy2⟩ := (mem_gl11_part_zero y).1 hy
    simp [gl11Form, Matrix.mul_apply, Fin.sum_univ_two, hx1, hx2, hy1, hy2]
    ring
  · obtain ⟨hx1, hx2⟩ := (mem_gl11_part_zero x).1 hx
    obtain ⟨hy1, hy2⟩ := (mem_gl11_part_one y).1 hy
    simp [gl11Form, Matrix.mul_apply, Fin.sum_univ_two, hx1, hx2, hy1, hy2]
  · obtain ⟨hx1, hx2⟩ := (mem_gl11_part_one x).1 hx
    obtain ⟨hy1, hy2⟩ := (mem_gl11_part_zero y).1 hy
    simp [gl11Form, Matrix.mul_apply, Fin.sum_univ_two, hx1, hx2, hy1, hy2]
  · obtain ⟨hx1, hx2⟩ := (mem_gl11_part_one x).1 hx
    obtain ⟨hy1, hy2⟩ := (mem_gl11_part_one y).1 hy
    simp [gl11Form, Matrix.mul_apply, Fin.sum_univ_two, hx1, hx2, hy1, hy2, ZMod.val_one]
    ring

/-- The supertrace form of `gl(1|1)` is non-degenerate. -/
theorem eq_zero_of_gl11Form_eq_zero {x : Matrix (Fin 2) (Fin 2) ℚ}
    (h : ∀ y, gl11Form x y = 0) : x = 0 := by
  have h1 := h !![1, 0; 0, 0]
  have h2 := h !![0, 0; 0, 1]
  have h3 := h !![0, 1; 0, 0]
  have h4 := h !![0, 0; 1, 0]
  simp [gl11Form, Matrix.mul_apply, Fin.sum_univ_two] at h1 h2 h3 h4
  ext a b
  fin_cases a <;> fin_cases b <;> simp [h1, h2, h3, h4]

/-- The values of the supertrace form on the basis `H`, `G`, `Q₊`, `Q₋`: the only nonzero ones are
`⟨H, G⟩ = ⟨G, H⟩ = ⟨G, G⟩ = -1`, `⟨Q₊, Q₋⟩ = -1` and `⟨Q₋, Q₊⟩ = 1`. -/
theorem gl11Form_basis :
    gl11Form H H = 0 ∧ gl11Form H G = -1 ∧ gl11Form G H = -1 ∧ gl11Form G G = -1 ∧
      gl11Form Qp Qm = -1 ∧ gl11Form Qm Qp = 1 ∧ gl11Form Qp Qp = 0 ∧ gl11Form Qm Qm = 0 := by
  simp [gl11Form, H, G, Qp, Qm, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### General properties -/

section General

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- Every element is the sum of an even and an odd element. -/
theorem exists_even_add_odd (g : LieSuperalgebraB R L) (x : L) :
    ∃ a ∈ g.part 0, ∃ b ∈ g.part 1, a + b = x := by
  have hx : x ∈ g.part 0 ⊔ g.part 1 := by rw [g.isCompl.sup_eq_top]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hx
  exact ⟨a, ha, b, hb, hab⟩

/-- Only zero is both even and odd. -/
theorem eq_zero_of_mem_even_of_mem_odd (g : LieSuperalgebraB R L) {x : L} (h0 : x ∈ g.part 0)
    (h1 : x ∈ g.part 1) : x = 0 := by
  have hx : x ∈ g.part 0 ⊓ g.part 1 := Submodule.mem_inf.2 ⟨h0, h1⟩
  rw [g.isCompl.inf_eq_bot] at hx
  exact (Submodule.mem_bot R).1 hx

/-- The bracket of two odd elements is symmetric. -/
theorem bracket_comm_of_odd (g : LieSuperalgebraB R L) {x y : L} (hx : x ∈ g.part 1)
    (hy : y ∈ g.part 1) : g.bracket x y = g.bracket y x := by
  have h := g.bracket_skew 1 1 x y hx hy
  simpa [ZMod.val_one] using h

/-- The bracket of an even element with a homogeneous element is antisymmetric. -/
theorem bracket_anticomm_of_even_of_mem (g : LieSuperalgebraB R L) {j : ZMod 2} {x y : L}
    (hx : x ∈ g.part 0) (hy : y ∈ g.part j) : g.bracket x y = -g.bracket y x := by
  have h := g.bracket_skew 0 j x y hx hy
  simpa using h

/-- The bracket of an even element with any element is antisymmetric. -/
theorem bracket_anticomm_of_even (g : LieSuperalgebraB R L) {x : L} (hx : x ∈ g.part 0) (y : L) :
    g.bracket x y = -g.bracket y x := by
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_even_add_odd g y
  rw [map_add, map_add, LinearMap.add_apply, bracket_anticomm_of_even_of_mem g hx ha,
    bracket_anticomm_of_even_of_mem g hx hb, neg_add]

/-- The bracket of an even and an odd element is odd. -/
theorem bracket_even_odd_mem_odd (g : LieSuperalgebraB R L) {x y : L} (hx : x ∈ g.part 0)
    (hy : y ∈ g.part 1) : g.bracket x y ∈ g.part 1 := by
  simpa using g.bracket_mem 0 1 x y hx hy

/-- The bracket of two odd elements is even. -/
theorem bracket_odd_odd_mem_even (g : LieSuperalgebraB R L) {x y : L} (hx : x ∈ g.part 1)
    (hy : y ∈ g.part 1) : g.bracket x y ∈ g.part 0 := by
  have h := g.bracket_mem 1 1 x y hx hy
  have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
  rwa [h11] at h

/-- The Jacobi identity of a Lie algebra holds for even elements. -/
theorem jacobi_of_even (g : LieSuperalgebraB R L) {x y z : L} (hx : x ∈ g.part 0)
    (hy : y ∈ g.part 0) (hz : z ∈ g.part 0) :
    g.bracket x (g.bracket y z) + g.bracket y (g.bracket z x) + g.bracket z (g.bracket x y) = 0 := by
  have h := g.jacobi 0 0 0 x y z hx hy hz
  simp at h
  rw [← h]
  abel

/-- For odd elements the cyclic sum of double brackets vanishes. -/
theorem jacobi_of_odd (g : LieSuperalgebraB R L) {x y z : L} (hx : x ∈ g.part 1)
    (hy : y ∈ g.part 1) (hz : z ∈ g.part 1) :
    g.bracket x (g.bracket y z) + g.bracket y (g.bracket z x) + g.bracket z (g.bracket x y) = 0 := by
  have h := g.jacobi 1 1 1 x y z hx hy hz
  simp [ZMod.val_one] at h
  linear_combination (norm := module) -h

/-- The super Jacobi identity in its derivation form:
`[x, [y, z]] = [[x, y], z] + (-1)^(i j) [y, [x, z]]`. -/
theorem jacobi_derivation (g : LieSuperalgebraB R L) {i j k : ZMod 2} {x y z : L}
    (hx : x ∈ g.part i) (hy : y ∈ g.part j) (hz : z ∈ g.part k) :
    g.bracket x (g.bracket y z) =
      g.bracket (g.bracket x y) z + (-1 : R) ^ (i.val * j.val) • g.bracket y (g.bracket x z) := by
  have hJ := g.jacobi i j k x y z hx hy hz
  have h1 := g.bracket_skew k (i + j) z (g.bracket x y) hz (g.bracket_mem i j x y hx hy)
  have h2 := g.bracket_skew k i z x hz hx
  rw [h1, h2] at hJ
  have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one k with rfl | rfl <;>
    simp [ZMod.val_one, h11] at hJ ⊢ <;>
    first
    | linear_combination (norm := module) hJ
    | linear_combination (norm := module) -hJ

end General

section Rat

variable {L : Type*} [AddCommGroup L] [Module ℚ L]

/-- Over the rationals the bracket of an even element with itself vanishes. -/
theorem bracket_self_of_even (g : LieSuperalgebraB ℚ L) {x : L} (hx : x ∈ g.part 0) :
    g.bracket x x = 0 := by
  have h := bracket_anticomm_of_even g hx x
  have h2 : (2 : ℚ) • g.bracket x x = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left (by norm_num)

/-- Over the rationals `[x, [x, x]] = 0` for odd `x`. -/
theorem bracket_bracket_self_of_odd (g : LieSuperalgebraB ℚ L) {x : L} (hx : x ∈ g.part 1) :
    g.bracket x (g.bracket x x) = 0 := by
  have h := jacobi_of_odd g hx hx hx
  have h3 : (3 : ℚ) • g.bracket x (g.bracket x x) = 0 := by
    rw [← h]
    module
  exact (smul_eq_zero.1 h3).resolve_left (by norm_num)

end Rat

/-! ### Lie algebras are the purely even Lie superalgebras -/

section Even

variable (R : Type*) (L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A Lie algebra, seen as a Lie superalgebra whose odd part is zero. -/
def ofLie : LieSuperalgebraB R L where
  part := fun i => if i = 0 then ⊤ else ⊥
  isCompl := by simpa using isCompl_top_bot
  bracket := LinearMap.mk₂ R (fun x y => ⁅x, y⁆) add_lie (fun c x y => smul_lie c x y) lie_add
    (fun c x y => lie_smul c x y)
  bracket_mem := by
    intro i j x y hx hy
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;> simp_all
  bracket_skew := by
    intro i j x y hx hy
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;> simp_all
  jacobi := by
    intro i j k x y z hx hy hz
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one k with rfl | rfl <;> simp_all
    rw [leibniz_lie x y z, ← lie_skew z ⁅x, y⁆, ← lie_skew x z, lie_neg]
    abel

/-- The bracket of the Lie superalgebra of a Lie algebra is the Lie bracket. -/
theorem ofLie_bracket (x y : L) : (ofLie R L).bracket x y = ⁅x, y⁆ :=
  rfl

/-- The odd part of the Lie superalgebra of a Lie algebra is zero. -/
theorem ofLie_part_one : (ofLie R L).part 1 = ⊥ := by
  simp [ofLie]

end Even

/-! ### Non-examples -/

/-- With the grading of `gl(1|1)` the ordinary commutator is not the bracket of a Lie
superalgebra: on the odd part a bracket must be symmetric, and `Q₊ Q₋ - Q₋ Q₊ ≠ 0`. -/
theorem not_exists_commutator :
    ¬∃ g : LieSuperalgebraB ℚ (Matrix (Fin 2) (Fin 2) ℚ),
      g.part = parityPart deg11 ∧ ∀ a b, g.bracket a b = a * b - b * a := by
  rintro ⟨g, hp, hb⟩
  have hQp : Qp ∈ g.part 1 := by rw [hp]; exact Qp_mem_odd
  have hQm : Qm ∈ g.part 1 := by rw [hp]; exact Qm_mem_odd
  have h := bracket_comm_of_odd g hQp hQm
  rw [hb, hb] at h
  have h00 := congrFun (congrFun h 0) 0
  simp [Qp, Qm] at h00
  norm_num at h00

/-- With the grading of `gl(1|1)` the anticommutator is not the bracket of a Lie superalgebra:
on the even part a bracket must be antisymmetric, and `G G + G G ≠ 0`. -/
theorem not_exists_anticommutator :
    ¬∃ g : LieSuperalgebraB ℚ (Matrix (Fin 2) (Fin 2) ℚ),
      g.part = parityPart deg11 ∧ ∀ a b, g.bracket a b = a * b + b * a := by
  rintro ⟨g, hp, hb⟩
  have hG : G ∈ g.part 0 := by rw [hp]; exact G_mem_even
  have h := bracket_self_of_even g hG
  rw [hb] at h
  have h11 := congrFun (congrFun h 1) 1
  simp [G] at h11

/-! ### Ideals -/

section Ideal

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The zero submodule is an ideal. -/
theorem isIdeal_bot (g : LieSuperalgebraB R L) : g.IsIdeal ⊥ := by
  refine ⟨bot_le, fun x y hy => ?_⟩
  rw [(Submodule.mem_bot R).1 hy, map_zero]
  exact Submodule.zero_mem _

/-- The whole algebra is an ideal. -/
theorem isIdeal_top (g : LieSuperalgebraB R L) : g.IsIdeal ⊤ := by
  refine ⟨?_, fun _ _ _ => Submodule.mem_top⟩
  rw [top_inf_eq, top_inf_eq, g.isCompl.sup_eq_top]

/-- An ideal absorbs brackets from the other side as well. -/
theorem IsIdeal.bracket_mem_left (g : LieSuperalgebraB R L) {I : Submodule R L} (hI : g.IsIdeal I)
    {x : L} (hx : x ∈ I) (y : L) : g.bracket x y ∈ I := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hI.1 hx)
  obtain ⟨c, hc, d, hd, rfl⟩ := exists_even_add_odd g y
  have e1 := g.bracket_skew 0 0 a c (Submodule.mem_inf.1 ha).2 hc
  have e2 := g.bracket_skew 0 1 a d (Submodule.mem_inf.1 ha).2 hd
  have e3 := g.bracket_skew 1 0 b c (Submodule.mem_inf.1 hb).2 hc
  have e4 := g.bracket_skew 1 1 b d (Submodule.mem_inf.1 hb).2 hd
  simp only [map_add, LinearMap.add_apply]
  rw [e1, e2, e3, e4]
  have ha' := (Submodule.mem_inf.1 ha).1
  have hb' := (Submodule.mem_inf.1 hb).1
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.add_mem _ ?_ ?_) <;>
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (hI.2 _ _ (by assumption)))

/-- An ideal contains the even and the odd component of each of its elements. -/
theorem IsIdeal.exists_even_add_odd (g : LieSuperalgebraB R L) {I : Submodule R L}
    (hI : g.IsIdeal I) {x : L} (hx : x ∈ I) :
    ∃ a ∈ I, a ∈ g.part 0 ∧ ∃ b ∈ I, b ∈ g.part 1 ∧ a + b = x := by
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hI.1 hx)
  exact ⟨a, (Submodule.mem_inf.1 ha).1, (Submodule.mem_inf.1 ha).2, b, (Submodule.mem_inf.1 hb).1,
    (Submodule.mem_inf.1 hb).2, hab⟩

end Ideal

/-- In `gl(1|1)` the bracket of `H` with a homogeneous matrix vanishes. -/
theorem gl11_bracket_H_of_mem {j : ZMod 2} {y : Matrix (Fin 2) (Fin 2) ℚ} (hy : y ∈ gl11.part j) :
    gl11.bracket y H = 0 := by
  rw [gl11_bracket_of_mem hy H_mem_even]
  have hH : H = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [H]
  simp [hH]

/-- In `gl(1|1)` the identity matrix `H` is central. -/
theorem gl11_bracket_H (y : Matrix (Fin 2) (Fin 2) ℚ) : gl11.bracket y H = 0 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_even_add_odd gl11 y
  rw [map_add, LinearMap.add_apply, gl11_bracket_H_of_mem ha, gl11_bracket_H_of_mem hb, add_zero]

/-- The line spanned by the identity matrix is an ideal of `gl(1|1)`. -/
theorem gl11_isIdeal_span_H : gl11.IsIdeal (Submodule.span ℚ {H}) := by
  constructor
  · intro x hx
    refine Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨hx, ?_⟩)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact Submodule.smul_mem _ _ H_mem_even
  · intro x y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [map_smul, gl11_bracket_H, smul_zero]
    exact Submodule.zero_mem _

/-- The line spanned by `G` is not an ideal of `gl(1|1)`: it does not contain
`[Q₊, G] = -Q₊`. -/
theorem gl11_not_isIdeal_span_G : ¬gl11.IsIdeal (Submodule.span ℚ {G}) := by
  intro hI
  have h := IsIdeal.bracket_mem_left gl11 hI (Submodule.mem_span_singleton_self G) Qp
  rw [gl11_bracket_G_Qp] at h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
  have h10 := congrFun (congrFun hc 1) 0
  simp [G, Qp] at h10

/-- The Lie superalgebra of dimension `1 + 1` with zero bracket: the first coordinate is even, the
second is odd. -/
def abelian11 : LieSuperalgebraB ℚ (ℚ × ℚ) where
  part := fun i => if i = 0 then LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) else
    LinearMap.ker (LinearMap.fst ℚ ℚ ℚ)
  isCompl := by
    have h := LinearMap.isCompl_range_inl_inr (R := ℚ) (M := ℚ) (M₂ := ℚ)
    rw [LinearMap.range_inl, LinearMap.range_inr] at h
    simpa using h
  bracket := 0
  bracket_mem := fun _ _ _ _ _ _ => by simp
  bracket_skew := fun _ _ _ _ _ _ => by simp
  jacobi := fun _ _ _ _ _ _ _ _ _ => by simp

/-- A submodule that is not graded is not an ideal, even if it is stable under the bracket: the
diagonal of the abelian Lie superalgebra of dimension `1 + 1`. -/
theorem abelian11_not_isIdeal_diagonal :
    ¬abelian11.IsIdeal (Submodule.span ℚ {((1 : ℚ), (1 : ℚ))}) := by
  intro hI
  obtain ⟨a, ha, h0, b, hb, h1, hab⟩ :=
    IsIdeal.exists_even_add_odd abelian11 hI (Submodule.mem_span_singleton_self _)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hb
  simp [abelian11] at h0 h1
  subst h0 h1
  simp at hab
  exact absurd (congrArg Prod.fst hab) (by norm_num)

/-! ### Simple Lie superalgebras -/

/-- The Lie superalgebra `osp(1|2)` of dimension `3 + 2`, in the basis `h, e, f` of the even part
and `q₁, q₂` of the odd part. -/
def osp12 : LieSuperalgebraB ℚ (Fin 5 → ℚ) where
  part := ospPart
  isCompl := isCompl_ospPart
  bracket := ospBracket
  bracket_mem := ospBracket_mem
  bracket_skew := ospBracket_skew
  jacobi := ospBracket_jacobi

/-- The bracket of `osp(1|2)` in the coordinates of the basis `h, e, f, q₁, q₂`. -/
theorem osp12_bracket_apply (v w : Fin 5 → ℚ) :
    osp12.bracket v w =
      ![v 1 * w 2 - v 2 * w 1 + v 3 * w 4 + v 4 * w 3,
        2 * (v 0 * w 1 - v 1 * w 0) - 2 * v 3 * w 3,
        2 * (v 2 * w 0 - v 0 * w 2) + 2 * v 4 * w 4,
        v 0 * w 3 + v 1 * w 4 - v 3 * w 0 - v 4 * w 1,
        v 2 * w 3 - v 0 * w 4 + v 4 * w 0 - v 3 * w 2] :=
  rfl

/-- The even part of `osp(1|2)` is spanned by `h, e, f`. -/
theorem mem_osp12_part_zero (v : Fin 5 → ℚ) : v ∈ osp12.part 0 ↔ v 3 = 0 ∧ v 4 = 0 :=
  Iff.rfl

/-- The odd part of `osp(1|2)` is spanned by `q₁, q₂`. -/
theorem mem_osp12_part_one (v : Fin 5 → ℚ) : v ∈ osp12.part 1 ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 :=
  Iff.rfl

/-- In `osp(1|2)`, `[e, f] = h`. -/
theorem osp12_bracket_e_f : osp12.bracket ![0, 1, 0, 0, 0] ![0, 0, 1, 0, 0] = ![1, 0, 0, 0, 0] := by
  ext k
  fin_cases k <;> simp [osp12, ospBracket_apply, ospBr]

/-- In `osp(1|2)`, `[q₁, q₂] = h`: the even part is generated by the odd part. -/
theorem osp12_bracket_q₁_q₂ :
    osp12.bracket ![0, 0, 0, 1, 0] ![0, 0, 0, 0, 1] = ![1, 0, 0, 0, 0] := by
  ext k
  fin_cases k <;> simp [osp12, ospBracket_apply, ospBr]

/-- In `osp(1|2)`, `[q₁, q₁] = -2e`: an odd element need not commute with itself. -/
theorem osp12_bracket_q₁_q₁ :
    osp12.bracket ![0, 0, 0, 1, 0] ![0, 0, 0, 1, 0] = ![0, -2, 0, 0, 0] := by
  ext k
  fin_cases k <;> simp [osp12, ospBracket_apply, ospBr]

/-- `osp(1|2)` is simple. -/
theorem osp12_isSimple : osp12.IsSimple := by
  refine ⟨⟨![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ?_⟩, fun I hI => ?_⟩
  · rw [osp12_bracket_e_f]
    intro h
    simpa using congrFun h 0
  · by_cases hne : I = ⊥
    · exact Or.inl hne
    · exact Or.inr (osp_eq_top_of_stable I hI.1 hI.2 hne)

/-- `gl(1|1)` is not simple: the line of scalar matrices is a proper nonzero ideal. -/
theorem gl11_not_isSimple : ¬gl11.IsSimple := by
  intro h
  rcases h.2 _ gl11_isIdeal_span_H with h0 | h1
  · have hH : H ∈ (⊥ : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ)) := by
      rw [← h0]
      exact Submodule.mem_span_singleton_self H
    have hH0 : H = 0 := (Submodule.mem_bot ℚ).1 hH
    have h00 := congrFun (congrFun hH0 0) 0
    simp [H] at h00
  · have hG : G ∈ Submodule.span ℚ {H} := by
      rw [h1]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hG
    have h00 := congrFun (congrFun hc 0) 0
    have h11 := congrFun (congrFun hc 1) 1
    simp [H, G] at h00 h11
    rw [h00] at h11
    exact zero_ne_one h11

section Simple

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- A Lie superalgebra with zero bracket is not simple, whatever its dimension. -/
theorem not_isSimple_of_bracket_eq_zero (g : LieSuperalgebraB R L) (h : g.bracket = 0) :
    ¬g.IsSimple := by
  rintro ⟨⟨x, y, hxy⟩, -⟩
  exact hxy (by rw [h]; rfl)

/-- A simple Lie superalgebra is not zero. -/
theorem IsSimple.nontrivial (g : LieSuperalgebraB R L) (h : g.IsSimple) : Nontrivial L := by
  obtain ⟨⟨x, y, hxy⟩, -⟩ := h
  exact ⟨⟨g.bracket x y, 0, hxy⟩⟩

/-- In a simple Lie superalgebra only zero brackets trivially with everything. -/
theorem IsSimple.eq_zero_of_bracket_eq_zero (g : LieSuperalgebraB R L) (h : g.IsSimple) :
    ∀ z : L, (∀ x : L, g.bracket x z = 0) → z ∈ g.part 0 ∨ z ∈ g.part 1 → z = 0 := by
  intro z hz hhom
  have hI : g.IsIdeal (Submodule.span R {z}) := by
    constructor
    · intro w hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rcases hhom with h0 | h1
      · exact Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨hw, Submodule.smul_mem _ _ h0⟩)
      · exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨hw, Submodule.smul_mem _ _ h1⟩)
    · intro x y hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [map_smul, hz, smul_zero]
      exact Submodule.zero_mem _
  rcases h.2 _ hI with h0 | h1
  · exact (Submodule.span_singleton_eq_bot).1 h0
  · exfalso
    obtain ⟨⟨x, y, hxy⟩, -⟩ := h
    apply hxy
    have hy : y ∈ Submodule.span R {z} := by rw [h1]; exact Submodule.mem_top
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [map_smul, hz, smul_zero]

/-- A simple Lie superalgebra is perfect: the brackets span the whole algebra. -/
theorem IsSimple.span_bracket_eq_top (g : LieSuperalgebraB R L) (h : g.IsSimple) :
    Submodule.span R {z | ∃ x y : L, g.bracket x y = z} = ⊤ := by
  have hmem : ∀ u v : L, g.bracket u v ∈ Submodule.span R {z | ∃ x y : L, g.bracket x y = z} :=
    fun u v => Submodule.subset_span ⟨u, v, rfl⟩
  have hI : g.IsIdeal (Submodule.span R {z | ∃ x y : L, g.bracket x y = z}) := by
    refine ⟨Submodule.span_le.2 ?_, fun x y _ => hmem x y⟩
    rintro _ ⟨x, y, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_even_add_odd g x
    obtain ⟨c, hc, d, hd, rfl⟩ := exists_even_add_odd g y
    have h0 := Submodule.mem_inf.2 ⟨Submodule.add_mem _ (hmem a c) (hmem b d),
      Submodule.add_mem _ (by simpa using g.bracket_mem 0 0 a c ha hc)
        (bracket_odd_odd_mem_even g hb hd)⟩
    have h1 := Submodule.mem_inf.2 ⟨Submodule.add_mem _ (hmem a d) (hmem b c),
      Submodule.add_mem _ (bracket_even_odd_mem_odd g ha hd)
        (by simpa using g.bracket_mem 1 0 b c hb hc)⟩
    have hsum : g.bracket (a + b) (c + d) =
        (g.bracket a c + g.bracket b d) + (g.bracket a d + g.bracket b c) := by
      simp only [map_add, LinearMap.add_apply]
      abel
    rw [SetLike.mem_coe, hsum]
    exact Submodule.add_mem_sup h0 h1
  rcases h.2 _ hI with h0 | h1
  · obtain ⟨⟨x, y, hxy⟩, -⟩ := h
    have hm := hmem x y
    rw [h0] at hm
    exact absurd ((Submodule.mem_bot R).1 hm) hxy
  · exact h1

end Simple

section SimpleLie

variable (R : Type*) (L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A Lie algebra is simple as a Lie superalgebra exactly when it is a simple Lie algebra. -/
theorem ofLie_isSimple_iff : (ofLie R L).IsSimple ↔ LieAlgebra.IsSimple R L := by
  constructor
  · rintro ⟨⟨x, y, hxy⟩, hI⟩
    refine ⟨fun I => ?_, fun hab => hxy ?_⟩
    · have hid : (ofLie R L).IsIdeal (I : Submodule R L) := by
        refine ⟨fun z hz => Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨hz, ?_⟩),
          fun x y hy => ?_⟩
        · simp [ofLie]
        · rw [ofLie_bracket]
          exact I.lie_mem hy
      rcases hI _ hid with h | h
      · exact Or.inl ((LieSubmodule.toSubmodule_eq_bot I).1 h)
      · exact Or.inr ((LieSubmodule.toSubmodule_eq_top I).1 h)
    · rw [ofLie_bracket]
      exact hab.trivial x y
  · intro h
    refine ⟨?_, fun I hI => ?_⟩
    · by_contra hne
      push Not at hne
      exact h.non_abelian ⟨fun x y => by rw [← ofLie_bracket R L x y]; exact hne x y⟩
    · let J : LieIdeal R L := { I with lie_mem := fun {x m} hm => hI.2 x m hm }
      rcases h.eq_bot_or_eq_top J with h0 | h1
      · left
        have : (J : Submodule R L) = ⊥ := by rw [h0]; rfl
        exact this
      · right
        have : (J : Submodule R L) = ⊤ := by rw [h1]; rfl
        exact this

end SimpleLie

/-! ### Isomorphisms -/

section Iso

variable {R : Type*} {L : Type*} {L' : Type*} {L'' : Type*} [CommRing R] [AddCommGroup L]
  [Module R L] [AddCommGroup L'] [Module R L'] [AddCommGroup L''] [Module R L'']

/-- A Lie superalgebra is isomorphic to itself. -/
theorem isIsomorphic_refl (g : LieSuperalgebraB R L) : g.IsIsomorphic g :=
  ⟨LinearEquiv.refl R L, fun _ _ hx => hx, fun _ _ => rfl⟩

/-- Isomorphisms compose. -/
theorem IsIsomorphic.trans {g : LieSuperalgebraB R L} {g' : LieSuperalgebraB R L'}
    {g'' : LieSuperalgebraB R L''} (h : g.IsIsomorphic g') (h' : g'.IsIsomorphic g'') :
    g.IsIsomorphic g'' := by
  obtain ⟨e, he, hb⟩ := h
  obtain ⟨e', he', hb'⟩ := h'
  refine ⟨e.trans e', fun i x hx => he' i _ (he i x hx), fun x y => ?_⟩
  simp [hb, hb']

/-- The inverse of an isomorphism preserves degrees. -/
theorem symm_mem_part {g : LieSuperalgebraB R L} {g' : LieSuperalgebraB R L'} (e : L ≃ₗ[R] L')
    (he : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → e x ∈ g'.part i) (i : ZMod 2) (y : L')
    (hy : y ∈ g'.part i) : e.symm y ∈ g.part i := by
  obtain ⟨a, ha, b, hb, hab⟩ := exists_even_add_odd g (e.symm y)
  have hy' : e a + e b = y := by rw [← map_add, hab, LinearEquiv.apply_symm_apply]
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl
  · have hb0 : e b = 0 := by
      refine eq_zero_of_mem_even_of_mem_odd g' ?_ (he 1 b hb)
      have : e b = y - e a := by rw [← hy']; abel
      rw [this]
      exact Submodule.sub_mem _ hy (he 0 a ha)
    have : b = 0 := by simpa using hb0
    rw [← hab, this, add_zero]
    exact ha
  · have ha0 : e a = 0 := by
      refine eq_zero_of_mem_even_of_mem_odd g' (he 0 a ha) ?_
      have : e a = y - e b := by rw [← hy']; abel
      rw [this]
      exact Submodule.sub_mem _ hy (he 1 b hb)
    have : a = 0 := by simpa using ha0
    rw [← hab, this, zero_add]
    exact hb

/-- Being isomorphic is symmetric. -/
theorem IsIsomorphic.symm {g : LieSuperalgebraB R L} {g' : LieSuperalgebraB R L'}
    (h : g.IsIsomorphic g') : g'.IsIsomorphic g := by
  obtain ⟨e, he, hb⟩ := h
  refine ⟨e.symm, symm_mem_part e he, fun x y => ?_⟩
  apply e.injective
  rw [hb]
  simp

/-- An isomorphism carries ideals to ideals. -/
theorem IsIsomorphic.isIdeal_map {g : LieSuperalgebraB R L} {g' : LieSuperalgebraB R L'}
    (e : L ≃ₗ[R] L') (he : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → e x ∈ g'.part i)
    (hb : ∀ x y : L, e (g.bracket x y) = g'.bracket (e x) (e y)) {I : Submodule R L}
    (hI : g.IsIdeal I) : g'.IsIdeal (I.map (e : L →ₗ[R] L')) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, haI, ha, b, hbI, hb', rfl⟩ := IsIdeal.exists_even_add_odd g hI hx
    have h1 : e a ∈ I.map (e : L →ₗ[R] L') ⊓ g'.part 0 :=
      Submodule.mem_inf.2 ⟨Submodule.mem_map_of_mem haI, he 0 a ha⟩
    have h2 : e b ∈ I.map (e : L →ₗ[R] L') ⊓ g'.part 1 :=
      Submodule.mem_inf.2 ⟨Submodule.mem_map_of_mem hbI, he 1 b hb'⟩
    simpa using Submodule.add_mem_sup h1 h2
  · rintro x _ ⟨y, hy, rfl⟩
    refine ⟨g.bracket (e.symm x) y, hI.2 _ _ hy, ?_⟩
    simp [hb]

/-- Simplicity is invariant under isomorphism. -/
theorem IsIsomorphic.isSimple {g : LieSuperalgebraB R L} {g' : LieSuperalgebraB R L'}
    (h : g.IsIsomorphic g') (hg : g'.IsSimple) : g.IsSimple := by
  obtain ⟨e, he, hb⟩ := h
  obtain ⟨⟨x, y, hxy⟩, hI⟩ := hg
  refine ⟨⟨e.symm x, e.symm y, fun h0 => hxy ?_⟩, fun I hIg => ?_⟩
  · have := hb (e.symm x) (e.symm y)
    rw [h0, map_zero] at this
    simpa using this.symm
  · rcases hI _ (IsIsomorphic.isIdeal_map e he hb hIg) with h0 | h1
    · left
      simpa using h0
    · right
      rw [eq_top_iff] at h1 ⊢
      intro z _
      obtain ⟨w, hw, hwz⟩ := h1 (Submodule.mem_top (x := e z))
      have : w = z := e.injective hwz
      rwa [← this]

end Iso

/-- `gl(1|1)` is not isomorphic to `osp(1|2)`. -/
theorem gl11_not_isIsomorphic_osp12 : ¬gl11.IsIsomorphic osp12 :=
  fun h => gl11_not_isSimple (IsIsomorphic.isSimple h osp12_isSimple)

section IsoLie

variable (R : Type*) (L : Type*) (L' : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']

/-- Two Lie algebras are isomorphic as Lie superalgebras exactly when they are isomorphic Lie
algebras. -/
theorem ofLie_isIsomorphic_iff :
    (ofLie R L).IsIsomorphic (ofLie R L') ↔ Nonempty (L ≃ₗ⁅R⁆ L') := by
  constructor
  · rintro ⟨e, -, hb⟩
    exact ⟨{ e with map_lie' := fun {x y} => hb x y }⟩
  · rintro ⟨e⟩
    refine ⟨e.toLinearEquiv, fun i x hx => ?_, fun x y => ?_⟩
    · rcases ZMod.two_eq_zero_or_one i with rfl | rfl
      · simp [ofLie]
      · have hx0 : x = 0 := by simpa [ofLie] using hx
        rw [hx0, map_zero]
        exact Submodule.zero_mem _
    · exact e.map_lie x y

end IsoLie

/-- The Lie superalgebra of dimension `1 + 1` with zero bracket and the two coordinates
exchanged: the first coordinate is odd and the second is even. -/
def abelian11Swap : LieSuperalgebraB ℚ (ℚ × ℚ) where
  part := fun i => if i = 0 then LinearMap.ker (LinearMap.fst ℚ ℚ ℚ) else
    LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)
  isCompl := by
    have h := (LinearMap.isCompl_range_inl_inr (R := ℚ) (M := ℚ) (M₂ := ℚ)).symm
    rw [LinearMap.range_inl, LinearMap.range_inr] at h
    simpa using h
  bracket := 0
  bracket_mem := fun _ _ _ _ _ _ => by simp
  bracket_skew := fun _ _ _ _ _ _ => by simp
  jacobi := fun _ _ _ _ _ _ _ _ _ => by simp

/-- Exchanging the coordinates is an isomorphism from `abelian11` to `abelian11Swap`. -/
theorem abelian11_isIsomorphic_swap : abelian11.IsIsomorphic abelian11Swap := by
  refine ⟨LinearEquiv.prodComm ℚ ℚ ℚ, fun i x hx => ?_, fun x y => by simp [abelian11, abelian11Swap]⟩
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl
  · simpa [abelian11, abelian11Swap] using hx
  · simpa [abelian11, abelian11Swap] using hx

/-- A purely even and a purely odd line with zero bracket are not isomorphic, although the
identity map preserves the brackets: an isomorphism must preserve degrees. -/
theorem not_isIsomorphic_of_part_eq_bot {L : Type*} [AddCommGroup L] [Module ℚ L]
    {L' : Type*} [AddCommGroup L'] [Module ℚ L'] [Nontrivial L] (g : LieSuperalgebraB ℚ L)
    (g' : LieSuperalgebraB ℚ L') (h1 : g.part 1 = ⊥) (h0 : g'.part 0 = ⊥) : ¬g.IsIsomorphic g' := by
  rintro ⟨e, he, -⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  obtain ⟨a, ha, b, hb, hab⟩ := exists_even_add_odd g x
  rw [h1] at hb
  have hb0 : b = 0 := (Submodule.mem_bot ℚ).1 hb
  have hea := he 0 a ha
  rw [h0] at hea
  have ha0 : a = 0 := by simpa using (Submodule.mem_bot ℚ).1 hea
  exact hx (by rw [← hab, ha0, hb0, add_zero])

/-! ### The examples of the source: superalgebras and `gl(V)` -/

section Superalgebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]

/-- The even and the odd part of a superalgebra are complementary. -/
theorem isCompl_of_gradedAlgebra : IsCompl (𝒜 0) (𝒜 1) :=
  (DirectSum.isInternal_submodule_iff_isCompl 𝒜 (i := 0) (j := 1) (by decide)
    (Set.ext fun x => by rcases ZMod.two_eq_zero_or_one x with rfl | rfl <;> simp)).1
    (DirectSum.Decomposition.isInternal 𝒜)

/-- A superalgebra, that is an associative algebra `A` graded by `ℤ/2`, is a Lie superalgebra:
its parts are those of `A` and its bracket is the supercommutator. -/
noncomputable def ofSuperalgebra : LieSuperalgebraB R A where
  part := 𝒜
  isCompl := isCompl_of_gradedAlgebra 𝒜
  bracket := LieSuper.superCommutator 𝒜
  bracket_mem := fun _ _ _ _ hx hy =>
    superBracket_mem (p := 𝒜) (fun _ _ _ _ hx hy => SetLike.mul_mem_graded hx hy)
      (fun _ _ _ _ hx hy => LieSuper.superCommutator_of_mem hx hy) hx hy
  bracket_skew := fun _ _ _ _ hx hy =>
    superBracket_skew (p := 𝒜) (b := LieSuper.superCommutator 𝒜)
      (fun _ _ _ _ hx hy => LieSuper.superCommutator_of_mem hx hy) hx hy
  jacobi := fun _ _ _ _ _ _ hx hy hz =>
    superBracket_jacobi (p := 𝒜) (b := LieSuper.superCommutator 𝒜)
      (fun _ _ _ _ hx hy => SetLike.mul_mem_graded hx hy)
      (fun _ _ _ _ hx hy => LieSuper.superCommutator_of_mem hx hy) hx hy hz

/-- The homogeneous elements of the Lie superalgebra of a superalgebra are those of the
superalgebra. -/
theorem mem_ofSuperalgebra_part {i : ZMod 2} {x : A} :
    x ∈ (ofSuperalgebra 𝒜).part i ↔ x ∈ 𝒜 i :=
  Iff.rfl

/-- In the Lie superalgebra of a superalgebra the bracket of homogeneous elements `x`, `y` of
degrees `i`, `j` is `x y - (-1)^(i j) y x`. -/
theorem ofSuperalgebra_bracket_of_mem {i j : ZMod 2} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    (ofSuperalgebra 𝒜).bracket x y = x * y - (-1 : R) ^ (i.val * j.val) • (y * x) :=
  LieSuper.superCommutator_of_mem hx hy

/-- In the Lie superalgebra of a superalgebra the bracket of two odd elements is their
anticommutator. -/
theorem ofSuperalgebra_bracket_odd_odd {x y : A} (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1) :
    (ofSuperalgebra 𝒜).bracket x y = x * y + y * x := by
  rw [ofSuperalgebra_bracket_of_mem 𝒜 hx hy]
  simp [ZMod.val_one]

/-- In the Lie superalgebra of a superalgebra the bracket of an even element with a homogeneous
one is their commutator. -/
theorem ofSuperalgebra_bracket_even {j : ZMod 2} {x y : A} (hx : x ∈ 𝒜 0) (hy : y ∈ 𝒜 j) :
    (ofSuperalgebra 𝒜).bracket x y = x * y - y * x := by
  rw [ofSuperalgebra_bracket_of_mem 𝒜 hx hy]
  simp

/-- The Clifford algebra of a quadratic form `Q`, graded by the parity of the number of vector
factors, is a superalgebra; in its Lie superalgebra the bracket of two vectors is the scalar
`Q (v + w) - Q v - Q w`. -/
theorem ofSuperalgebra_evenOdd_bracket_ι {M : Type*} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (v w : M) :
    (ofSuperalgebra (CliffordAlgebra.evenOdd Q)).bracket (CliffordAlgebra.ι Q v)
        (CliffordAlgebra.ι Q w) =
      algebraMap R (CliffordAlgebra Q) (QuadraticMap.polar Q v w) := by
  rw [ofSuperalgebra_bracket_odd_odd _ (CliffordAlgebra.ι_mem_evenOdd_one Q v)
    (CliffordAlgebra.ι_mem_evenOdd_one Q w), CliffordAlgebra.ι_mul_ι_add_swap]

end Superalgebra

section Gl

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ZMod 2)

/-- The general linear Lie superalgebra `gl(V)` of the super vector space `V` with a basis
indexed by `ι`, the vector `k` of degree `ε k`: all matrices, the matrix unit `E_{ab}` having
degree `ε a + ε b`, under the supercommutator. -/
noncomputable def gl : LieSuperalgebraB R (Matrix ι ι R) :=
  ofSuperalgebra (parityPart (R := R) ε)

/-- The matrix unit `E_{ab}` of `gl(V)` is homogeneous of degree `ε a + ε b`. -/
theorem single_mem_gl_part (a b : ι) (c : R) :
    Matrix.single a b c ∈ (gl (R := R) ε).part (ε a + ε b) := by
  intro a' b' h
  rw [Matrix.single_apply, if_neg]
  rintro ⟨rfl, rfl⟩
  exact h rfl

/-- The brackets of the matrix units of `gl(V)`:
`[E_{ab}, E_{cd}] = δ_{bc} E_{ad} - (-1)^((ε a + ε b) (ε c + ε d)) δ_{da} E_{cb}`. -/
theorem gl_bracket_single (a b c d : ι) :
    (gl (R := R) ε).bracket (Matrix.single a b 1) (Matrix.single c d 1) =
      (if b = c then Matrix.single a d 1 else 0) -
        (-1 : R) ^ ((ε a + ε b).val * (ε c + ε d).val) •
          (if d = a then Matrix.single c b 1 else 0) := by
  rw [gl, ofSuperalgebra_bracket_of_mem _ (single_mem_gl_part ε a b 1)
    (single_mem_gl_part ε c d 1)]
  congr 2
  · by_cases h : b = c
    · subst h; simp
    · simp [h]
  · by_cases h : d = a
    · subst h; simp
    · simp [h]

/-- For a purely even `V` the Lie superalgebra `gl(V)` has no odd part and its bracket is the
commutator of matrices. -/
theorem gl_zero (X Y : Matrix ι ι R) :
    (gl (R := R) (fun _ : ι => (0 : ZMod 2))).part 1 = ⊥ ∧
      (gl (R := R) (fun _ : ι => (0 : ZMod 2))).bracket X Y = X * Y - Y * X := by
  have h0 : ∀ Z : Matrix ι ι R, Z ∈ (gl (R := R) (fun _ : ι => (0 : ZMod 2))).part 0 :=
    fun Z a b h => absurd (by simp) h
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]
    intro Z hZ
    rw [Submodule.mem_bot]
    ext a b
    exact hZ a b (by simp)
  · rw [gl, ofSuperalgebra_bracket_of_mem (parityPart (R := R) fun _ : ι => (0 : ZMod 2)) (h0 X)
      (h0 Y)]
    simp

/-- The Lie superalgebra `gl(1|1)` is `gl(V)` for `V` with one even and one odd basis vector:
the parts and the brackets agree. -/
theorem gl_deg11 :
    (gl (R := ℚ) deg11).part = gl11.part ∧ (gl (R := ℚ) deg11).bracket = gl11.bracket := by
  refine ⟨rfl, ?_⟩
  ext x y : 2
  obtain ⟨x0, hx0, x1, hx1, rfl⟩ := exists_even_add_odd gl11 x
  obtain ⟨y0, hy0, y1, hy1, rfl⟩ := exists_even_add_odd gl11 y
  have key : ∀ (i j : ZMod 2) (u v : Matrix (Fin 2) (Fin 2) ℚ), u ∈ gl11.part i →
      v ∈ gl11.part j → (gl (R := ℚ) deg11).bracket u v = gl11.bracket u v := by
    intro i j u v hu hv
    rw [gl, ofSuperalgebra_bracket_of_mem (parityPart (R := ℚ) deg11) hu hv]
    exact (gl11Bracket_of_mem i j u v hu hv).symm
  simp only [map_add, LinearMap.add_apply, key 0 0 x0 y0 hx0 hy0, key 0 1 x0 y1 hx0 hy1,
    key 1 0 x1 y0 hx1 hy0, key 1 1 x1 y1 hx1 hy1]

end Gl

end LieSuperalgebraB.Sanity
