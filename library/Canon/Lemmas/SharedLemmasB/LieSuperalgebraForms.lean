import Canon.CategoryTheory.Monoidal.Symmetric.LieSuperSimple
import Canon.LieSuper.Basic
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# The two forms of Lie superalgebras

`LieSuperalgebra 𝓛` is a bracket on a space with a given decomposition into an even and an odd
part, and its Jacobi identity has the brackets on the left. `LieSuperalgebraB k L` carries its two
parts with it, and its Jacobi identity has the brackets on the right. They are the same, and so are
the simple ones.

## Main results

* `existsUnique_toParts_eq`: for a graded space the two structures with this grading are in
  bijection, with the same bracket.
* `exists_decomposition`: every structure of the second kind arises so.
* `isSimple_iff`: simplicity agrees.
-/

namespace SharedLemmasB.LieSuperalgebraForms

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L]

/-- The sign of an element and a bracket is the product of the signs of the element and the two
factors. -/
theorem sign_add (i j l : ZMod 2) :
    (-1 : k) ^ (i.val * (j + l).val) = (-1) ^ (i.val * j.val) * (-1) ^ (i.val * l.val) := by
  rw [← pow_add]
  exact neg_one_pow_congr (by revert i j l; decide)

/-- A sign times itself is one. -/
theorem sign_mul_self (n : ℕ) : (-1 : k) ^ n * (-1) ^ n = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

variable {𝓛 : ZMod 2 → Submodule k L}

/-- For a bracket that is graded and skew-symmetric, the sum of the Jacobi identity with the
brackets on the right is the opposite of the sum with the brackets on the left. -/
theorem jacobi_sum_eq_neg {b : L →ₗ[k] L →ₗ[k] L}
    (hb : ∀ (i j : ZMod 2) (x y : L), x ∈ 𝓛 i → y ∈ 𝓛 j → b x y ∈ 𝓛 (i + j))
    (hs : ∀ (i j : ZMod 2) (x y : L), x ∈ 𝓛 i → y ∈ 𝓛 j →
      b x y = -((-1 : k) ^ (i.val * j.val) • b y x))
    {i j l : ZMod 2} {x y z : L} (hx : x ∈ 𝓛 i) (hy : y ∈ 𝓛 j) (hz : z ∈ 𝓛 l) :
    (-1 : k) ^ (l.val * i.val) • b x (b y z) + (-1 : k) ^ (j.val * l.val) • b z (b x y) +
        (-1 : k) ^ (i.val * j.val) • b y (b z x) =
      -((-1 : k) ^ (i.val * l.val) • b (b x y) z + (-1 : k) ^ (j.val * i.val) • b (b y z) x +
        (-1 : k) ^ (l.val * j.val) • b (b z x) y) := by
  have key : ∀ {i j l : ZMod 2} {x y z : L}, x ∈ 𝓛 i → y ∈ 𝓛 j → z ∈ 𝓛 l →
      (-1 : k) ^ (l.val * i.val) • b x (b y z) = -((-1 : k) ^ (j.val * i.val) • b (b y z) x) := by
    intro i j l x y z hx hy hz
    rw [hs i (j + l) x (b y z) hx (hb j l y z hy hz), sign_add, smul_neg, smul_smul,
      mul_comm l.val, mul_comm ((-1 : k) ^ (i.val * j.val)), ← mul_assoc, sign_mul_self, one_mul,
      mul_comm j.val]
  rw [key hx hy hz, key hz hx hy, key hy hz hx]
  abel

/-- Two submodules indexed by the integers modulo two decompose the space exactly when they are
complementary. -/
theorem isInternal_iff : DirectSum.IsInternal 𝓛 ↔ IsCompl (𝓛 0) (𝓛 1) :=
  DirectSum.isInternal_submodule_iff_isCompl 𝓛 zero_ne_one
    (Set.eq_univ_of_forall fun i => by revert i; simp; decide).symm

variable [DirectSum.Decomposition 𝓛]

/-- The bracket of a graded Lie superalgebra, with the two parts of the grading. -/
def toParts (g : LieSuperalgebra 𝓛) : LieSuperalgebraB k L where
  part := 𝓛
  isCompl := isInternal_iff.1 (DirectSum.Decomposition.isInternal 𝓛)
  bracket := g.bracket
  bracket_mem := g.bracket_mem
  bracket_skew := g.skew
  jacobi i j l x y z hx hy hz := by
    rw [jacobi_sum_eq_neg g.bracket_mem g.skew hx hy hz, g.jacobi i j l x y z hx hy hz, neg_zero]

/-- The bracket of a structure with separate parts on the space graded by these parts. -/
def ofParts (h : LieSuperalgebraB k L) [DirectSum.Decomposition h.part] :
    LieSuperalgebra h.part where
  bracket := h.bracket
  bracket_mem := h.bracket_mem
  skew := h.bracket_skew
  jacobi i j l x y z hx hy hz := neg_eq_zero.1
    ((jacobi_sum_eq_neg h.bracket_mem h.bracket_skew hx hy hz).symm.trans
      (h.jacobi i j l x y z hx hy hz))

/-- The Lie superalgebras on a graded space correspond to the structures with separate parts whose
parts are those of the grading; the bracket is the same. -/
theorem existsUnique_toParts_eq (h : LieSuperalgebraB k L) (hp : h.part = 𝓛) :
    ∃! g : LieSuperalgebra 𝓛, toParts g = h := by
  subst hp
  refine ⟨ofParts h, rfl, fun g hg => ?_⟩
  have hb : g.bracket = h.bracket := congrArg LieSuperalgebraB.bracket hg
  obtain ⟨b, _, _, _⟩ := g
  obtain rfl : b = h.bracket := hb
  rfl

/-- The two parts of a structure with separate parts decompose the space, so that it comes from a
Lie superalgebra on a graded space. -/
theorem exists_decomposition (h : LieSuperalgebraB k L) :
    ∃ (_ : DirectSum.Decomposition h.part) (g : LieSuperalgebra h.part), toParts g = h := by
  let := (isInternal_iff.2 h.isCompl).chooseDecomposition
  exact ⟨this, ofParts h, rfl⟩

/-- The graded ideals of the two structures are the same. -/
theorem isIdeal_iff (g : LieSuperalgebra 𝓛) (J : Submodule k L) :
    (toParts g).IsIdeal J ↔ g.IsGradedIdeal J := by
  refine ⟨fun h => ⟨fun x hx i => ?_, fun x y hy => h.2 x y hy⟩,
    fun h => ⟨fun x hx => ?_, fun x y hy => h.bracket_mem x y hy⟩⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h.1 hx)
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      DirectSum.decompose_of_mem 𝓛 ha.2, DirectSum.decompose_of_mem 𝓛 hb.2]
    refine add_mem ?_ ?_ <;> rw [DirectSum.coe_of_apply] <;> split_ifs
    exacts [ha.1, zero_mem J, hb.1, zero_mem J]
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
      ((toParts g).isCompl.sup_eq_top.ge (Submodule.mem_top (x := x)))
    have h0 := h.homogeneous _ hx 0
    have h1 := h.homogeneous _ hx 1
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      DirectSum.decompose_of_mem_same 𝓛 ha,
      DirectSum.decompose_of_mem_ne 𝓛 hb one_ne_zero, add_zero] at h0
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      DirectSum.decompose_of_mem_ne 𝓛 ha zero_ne_one,
      DirectSum.decompose_of_mem_same 𝓛 hb, zero_add] at h1
    exact Submodule.add_mem_sup ⟨h0, ha⟩ ⟨h1, hb⟩

/-- A Lie superalgebra on a graded space is simple exactly when the structure with separate parts
is. -/
theorem isSimple_iff (g : LieSuperalgebra 𝓛) : (toParts g).IsSimple ↔ g.IsSimple := by
  have hne : (∃ x y : L, g.bracket x y ≠ 0) ↔ g.bracket ≠ 0 := by
    refine ⟨fun ⟨x, y, h⟩ h0 => h (by rw [h0]; rfl), fun h => ?_⟩
    by_contra hcon
    push Not at hcon
    exact h (LinearMap.ext₂ hcon)
  exact ⟨fun h => ⟨hne.1 h.1, fun J hJ => h.2 J ((isIdeal_iff g J).2 hJ)⟩,
    fun h => ⟨hne.2 h.bracket_ne_zero, fun J hJ => h.eq_bot_or_eq_top J ((isIdeal_iff g J).1 hJ)⟩⟩

end SharedLemmasB.LieSuperalgebraForms
