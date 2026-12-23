import Mathlib.Algebra.Module.Projective
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.Tactic.Ring

/-!
# A triangular ring with a layer that is not projective

The ring `TriangularTorsion` of the matrices `[[a, b], [0, c]]` with `a` an integer and `b`, `c`
integers modulo `2`. The two-sided ideal of its idempotent `e₁₁`, the first row, is not a
projective left module: its element `[[0, 1], [0, 0]]` is killed by `2` and fixed by `e₁₁`, so
every coordinate of it in a free module is of the form `[[0, b], [0, 0]]`, and such matrices
kill the first row.
-/

/-- The matrix `[[a, b], [0, c]]`, with `a` an integer and `b`, `c` integers modulo `2`. -/
@[ext]
structure TriangularTorsion where
  /-- The entry `(1, 1)`, an integer. -/
  a : ℤ
  /-- The entry `(1, 2)`, an integer modulo `2`. -/
  b : ZMod 2
  /-- The entry `(2, 2)`, an integer modulo `2`. -/
  c : ZMod 2

namespace TriangularTorsion

instance : Zero TriangularTorsion := ⟨⟨0, 0, 0⟩⟩

instance : One TriangularTorsion := ⟨⟨1, 0, 1⟩⟩

instance : Add TriangularTorsion := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩

instance : Neg TriangularTorsion := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩

instance : Mul TriangularTorsion :=
  ⟨fun x y => ⟨x.a * y.a, (x.a : ZMod 2) * y.b + x.b * y.c, x.c * y.c⟩⟩

@[simp] theorem zero_a : (0 : TriangularTorsion).a = 0 := rfl
@[simp] theorem zero_b : (0 : TriangularTorsion).b = 0 := rfl
@[simp] theorem zero_c : (0 : TriangularTorsion).c = 0 := rfl
@[simp] theorem one_a : (1 : TriangularTorsion).a = 1 := rfl
@[simp] theorem one_b : (1 : TriangularTorsion).b = 0 := rfl
@[simp] theorem one_c : (1 : TriangularTorsion).c = 1 := rfl
@[simp] theorem add_a (x y : TriangularTorsion) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : TriangularTorsion) : (x + y).b = x.b + y.b := rfl
@[simp] theorem add_c (x y : TriangularTorsion) : (x + y).c = x.c + y.c := rfl
@[simp] theorem neg_a (x : TriangularTorsion) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : TriangularTorsion) : (-x).b = -x.b := rfl
@[simp] theorem neg_c (x : TriangularTorsion) : (-x).c = -x.c := rfl
@[simp] theorem mul_a (x y : TriangularTorsion) : (x * y).a = x.a * y.a := rfl
@[simp] theorem mul_b (x y : TriangularTorsion) :
    (x * y).b = (x.a : ZMod 2) * y.b + x.b * y.c := rfl
@[simp] theorem mul_c (x y : TriangularTorsion) : (x * y).c = x.c * y.c := rfl

instance : Ring TriangularTorsion where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  neg_add_cancel x := by
    ext <;> simp only [add_a, add_b, add_c, neg_a, neg_b, neg_c, zero_a, zero_b, zero_c,
      neg_add_cancel]
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The matrix unit `e₁₁`. -/
def e₁₁ : TriangularTorsion := ⟨1, 0, 0⟩

/-- The matrix unit `e₂₂`. -/
def e₂₂ : TriangularTorsion := ⟨0, 0, 1⟩

theorem isIdempotentElem_e₁₁ : IsIdempotentElem e₁₁ := by
  ext <;> simp [e₁₁]

theorem isIdempotentElem_e₂₂ : IsIdempotentElem e₂₂ := by
  ext <;> simp [e₂₂]

theorem e₁₁_add_e₂₂ : e₁₁ + e₂₂ = 1 := by
  ext <;> simp [e₁₁, e₂₂]

/-- The first row: the matrices `[[a, b], [0, 0]]`. It is the two-sided ideal of `e₁₁`. -/
def rowOne : Ideal TriangularTorsion where
  carrier := {x | x.c = 0}
  add_mem' {x y} hx hy := by
    show (x + y).c = 0
    rw [add_c, show x.c = 0 from hx, show y.c = 0 from hy, add_zero]
  zero_mem' := rfl
  smul_mem' x y hy := by
    show (x * y).c = 0
    rw [mul_c, show y.c = 0 from hy, mul_zero]

theorem mem_rowOne {x : TriangularTorsion} : x ∈ rowOne ↔ x.c = 0 := Iff.rfl

/-- The first row is not a projective left module. -/
theorem not_projective_rowOne : ¬ Module.Projective TriangularTorsion rowOne := by
  intro h
  obtain ⟨s, hs⟩ := (Module.projective_def' (R := TriangularTorsion) (P := rowOne)).1 h
  let t : rowOne := ⟨⟨0, 1, 0⟩, rfl⟩
  have h1 : e₁₁ • t = t := Subtype.ext (by
    show e₁₁ * (⟨0, 1, 0⟩ : TriangularTorsion) = ⟨0, 1, 0⟩
    ext <;> simp [e₁₁])
  have h2 : (⟨2, 0, 0⟩ : TriangularTorsion) • t = 0 := Subtype.ext (by
    show (⟨2, 0, 0⟩ : TriangularTorsion) * (⟨0, 1, 0⟩ : TriangularTorsion) = 0
    ext
    · simp
    · show (((2 : ℤ) : ZMod 2)) * 1 + 0 * 0 = 0
      decide
    · simp)
  have hz : ∀ q : rowOne, s t q • q = 0 := by
    intro q
    have e1 : e₁₁ * s t q = s t q := by
      have := congrArg (fun f => f q) (congrArg s h1)
      simpa [map_smul] using this
    have e2 : (⟨2, 0, 0⟩ : TriangularTorsion) * s t q = 0 := by
      have := congrArg (fun f => f q) (congrArg s h2)
      simpa [map_smul] using this
    have hc : (s t q).c = 0 := by
      have := congrArg TriangularTorsion.c e1
      simpa [e₁₁] using this.symm
    have ha : (s t q).a = 0 := by
      have := congrArg TriangularTorsion.a e2
      simpa using this
    refine Subtype.ext ?_
    show s t q * (q : TriangularTorsion) = 0
    have hq : (q : TriangularTorsion).c = 0 := q.2
    ext <;> simp [ha, hc, hq]
  have ht := congrArg (fun f => ((f t : rowOne) : TriangularTorsion).b) hs
  simp only [LinearMap.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum, id,
    LinearMap.id_apply, hz, Finset.sum_const_zero] at ht
  exact zero_ne_one ht

end TriangularTorsion
