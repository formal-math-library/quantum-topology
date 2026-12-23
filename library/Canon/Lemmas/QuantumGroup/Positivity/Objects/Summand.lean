/-
Summands of finite sums of shifted objects, for graded spaces of homomorphisms inside an algebra.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Summands

A system of graded homomorphisms gives, for two objects and a degree, a finite-dimensional
subspace of one algebra, so that products add degrees.  A summand of a finite sum of shifted
objects is an idempotent matrix of degree `0`, and the homomorphisms between two summands are
rectangular matrices fixed by both idempotents.

* `QuantumGroup.PositivityRoute.GradedHoms`: a system of graded homomorphisms.
* `QuantumGroup.PositivityRoute.Summand`: a summand of a finite sum of shifted objects.
* `QuantumGroup.PositivityRoute.Summand.corner`: the homomorphisms between two summands.
* `QuantumGroup.PositivityRoute.Piece`: a summand of one shifted object.
-/

namespace QuantumGroup

namespace PositivityRoute

variable {O O' A : Type} [Ring A] [Algebra ℝ A]

/-- Graded spaces of homomorphisms between the objects of `O`, inside the algebra `A`. -/
structure GradedHoms (O A : Type) [Ring A] [Algebra ℝ A] where
  /-- The homomorphisms of a degree from one object to another. -/
  hom : O → O → ℤ → Submodule ℝ A
  /-- Composition adds degrees. -/
  mul_mem : ∀ {u v w : O} {N M : ℤ} {f g : A},
    f ∈ hom u v N → g ∈ hom v w M → g * f ∈ hom u w (N + M)
  /-- The homomorphisms of each degree form a finite-dimensional space. -/
  finite : ∀ u v N, FiniteDimensional ℝ (hom u v N)

namespace GradedHoms

variable (H : GradedHoms O A)

/-- A membership read in an equal degree. -/
theorem mem_of_eq {u v : O} {N M : ℤ} {f : A} (hf : f ∈ H.hom u v N) (h : N = M) :
    f ∈ H.hom u v M := h ▸ hf

end GradedHoms

/-- A summand of a finite sum of shifted objects: an idempotent matrix of degree `0`. -/
structure Summand (H : GradedHoms O A) where
  /-- The indices of the objects summed. -/
  Index : Type
  /-- There are finitely many of them. -/
  [fintype : Fintype Index]
  /-- The objects summed. -/
  obj : Index → O
  /-- Their shifts. -/
  shift : Index → ℤ
  /-- The idempotent. -/
  idem : Matrix Index Index A
  /-- The idempotent has degree `0`. -/
  idem_mem : ∀ i j, idem i j ∈ H.hom (obj j) (obj i) (shift j - shift i)
  /-- The idempotent is idempotent. -/
  idem_mul_idem : idem * idem = idem

/-- The indices of a summand are finitely many. -/
instance {H : GradedHoms O A} (X : Summand H) : Fintype X.Index :=
  X.fintype

namespace Summand

variable {H : GradedHoms O A} {X Y Z : Summand H} {N M : ℤ}

/-- The homomorphisms of degree `N` from `X` to `Y`. -/
def corner (X Y : Summand H) (N : ℤ) : Submodule ℝ (Matrix Y.Index X.Index A) where
  carrier := {f | (∀ i j, f i j ∈ H.hom (X.obj j) (Y.obj i) (N + X.shift j - Y.shift i)) ∧
    Y.idem * f = f ∧ f * X.idem = f}
  add_mem' {f g} hf hg := ⟨fun i j => add_mem (hf.1 i j) (hg.1 i j),
    by rw [Matrix.mul_add, hf.2.1, hg.2.1], by rw [Matrix.add_mul, hf.2.2, hg.2.2]⟩
  zero_mem' := ⟨fun _ _ => zero_mem _, Matrix.mul_zero _, Matrix.zero_mul _⟩
  smul_mem' c f hf := ⟨fun i j => Submodule.smul_mem _ c (hf.1 i j),
    by rw [Matrix.mul_smul, hf.2.1], by rw [Matrix.smul_mul, hf.2.2]⟩

theorem idem_mul {f : Matrix Y.Index X.Index A} (hf : f ∈ X.corner Y N) : Y.idem * f = f :=
  hf.2.1

theorem mul_idem {f : Matrix Y.Index X.Index A} (hf : f ∈ X.corner Y N) : f * X.idem = f :=
  hf.2.2

/-- Composition adds degrees. -/
theorem mul_mem_corner {f : Matrix Y.Index X.Index A} {g : Matrix Z.Index Y.Index A}
    (hf : f ∈ X.corner Y N) (hg : g ∈ Y.corner Z M) : g * f ∈ X.corner Z (N + M) := by
  refine ⟨fun i j => ?_, by rw [← Matrix.mul_assoc, hg.2.1], by rw [Matrix.mul_assoc, hf.2.2]⟩
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => H.mem_of_eq (H.mul_mem (hf.1 k j) (hg.1 i k)) (by ring)

/-- A membership read in an equal degree. -/
theorem mem_corner_of_eq {f : Matrix Y.Index X.Index A} (hf : f ∈ X.corner Y N) (h : N = M) :
    f ∈ X.corner Y M := h ▸ hf

/-- The identity of a summand has degree `0`. -/
theorem idem_mem_corner (X : Summand H) : X.idem ∈ X.corner X 0 :=
  ⟨fun i j => H.mem_of_eq (X.idem_mem i j) (by ring), X.idem_mul_idem, X.idem_mul_idem⟩

instance finite_corner (X Y : Summand H) (N : ℤ) : FiniteDimensional ℝ (X.corner Y N) := by
  let T := fun p : Y.Index × X.Index =>
    H.hom (X.obj p.2) (Y.obj p.1) (N + X.shift p.2 - Y.shift p.1)
  have : ∀ p, FiniteDimensional ℝ (T p) := fun p => H.finite _ _ _
  let φ : X.corner Y N →ₗ[ℝ] ∀ p, T p :=
    { toFun := fun f p => ⟨f.1 p.1 p.2, f.2.1 p.1 p.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective φ fun f g h => Subtype.ext (Matrix.ext fun i j => ?_)
  exact congrArg Subtype.val (congrFun h (i, j))

/-- The summand of `X` cut out by an idempotent endomorphism of degree `0`. -/
abbrev cut (X : Summand H) {e : Matrix X.Index X.Index A} (he : e ∈ X.corner X 0)
    (hee : e * e = e) : Summand H where
  Index := X.Index
  fintype := X.fintype
  obj := X.obj
  shift := X.shift
  idem := e
  idem_mem i j := H.mem_of_eq (he.1 i j) (by ring)
  idem_mul_idem := hee

theorem mem_corner_cut_right {e : Matrix Y.Index Y.Index A} (he : e ∈ Y.corner Y 0)
    (hee : e * e = e) {f : Matrix Y.Index X.Index A} :
    f ∈ X.corner (Y.cut he hee) N ↔ f ∈ X.corner Y N ∧ e * f = f := by
  refine ⟨fun h => ⟨⟨h.1, ?_, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2.2⟩⟩
  rw [← h.2.1, ← Matrix.mul_assoc, he.2.1]

theorem mem_corner_cut_left {e : Matrix X.Index X.Index A} (he : e ∈ X.corner X 0)
    (hee : e * e = e) {f : Matrix Y.Index X.Index A} :
    f ∈ (X.cut he hee).corner Y N ↔ f ∈ X.corner Y N ∧ f * e = f := by
  refine ⟨fun h => ⟨⟨h.1, h.2.1, ?_⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2.1, h.2⟩⟩
  rw [← h.2.2, Matrix.mul_assoc, he.2.2]

/-- The image of a summand under a map of objects that keeps homomorphisms. -/
abbrev map {H' : GradedHoms O' A} (φ : O → O') (hφ : ∀ u v N, H.hom u v N ≤ H'.hom (φ u) (φ v) N)
    (X : Summand H) : Summand H' where
  Index := X.Index
  fintype := X.fintype
  obj := φ ∘ X.obj
  shift := X.shift
  idem := X.idem
  idem_mem i j := hφ _ _ _ (X.idem_mem i j)
  idem_mul_idem := X.idem_mul_idem

theorem mem_corner_map {H' : GradedHoms O' A} {φ : O → O'}
    {hφ : ∀ u v N, H.hom u v N ≤ H'.hom (φ u) (φ v) N} {f : Matrix Y.Index X.Index A}
    (hf : f ∈ X.corner Y N) : f ∈ (X.map φ hφ).corner (Y.map φ hφ) N :=
  ⟨fun i j => hφ _ _ _ (hf.1 i j), hf.2.1, hf.2.2⟩

end Summand

/-- A summand of one shifted object. -/
structure Piece (H : GradedHoms O A) where
  /-- The object. -/
  obj : O
  /-- Its shift. -/
  shift : ℤ
  /-- The idempotent. -/
  idem : A
  /-- The idempotent has degree `0`. -/
  idem_mem : idem ∈ H.hom obj obj 0
  /-- The idempotent is idempotent. -/
  idem_mul_idem : idem * idem = idem

namespace Piece

variable {H : GradedHoms O A}

/-- The one entry matrix of an element. -/
abbrev toMatrix (f : A) : Matrix Unit Unit A := Matrix.of fun _ _ => f

omit [Algebra ℝ A] in
@[simp]
theorem toMatrix_mul (f g : A) : toMatrix f * toMatrix g = toMatrix (f * g) :=
  Matrix.ext fun i j => by simp [Matrix.mul_apply, toMatrix]

/-- A piece is a summand. -/
abbrev toSummand (P : Piece H) : Summand H where
  Index := Unit
  obj _ := P.obj
  shift _ := P.shift
  idem := toMatrix P.idem
  idem_mem _ _ := H.mem_of_eq P.idem_mem (sub_self _).symm
  idem_mul_idem := by rw [toMatrix_mul, P.idem_mul_idem]

theorem toMatrix_mem_corner_iff {P Q : Piece H} {N : ℤ} {f : A} :
    toMatrix f ∈ P.toSummand.corner Q.toSummand N ↔
      f ∈ H.hom P.obj Q.obj (N + P.shift - Q.shift) ∧ Q.idem * f = f ∧ f * P.idem = f := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1 () (), ?_, ?_⟩
    · exact congrFun (congrFun ((toMatrix_mul _ _).symm.trans h2) ()) ()
    · exact congrFun (congrFun ((toMatrix_mul _ _).symm.trans h3) ()) ()
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun _ _ => h1, by rw [toMatrix_mul, h2], by rw [toMatrix_mul, h3]⟩

/-- The homomorphisms between two pieces, by their only entry. -/
theorem mem_corner_iff {P Q : Piece H} {N : ℤ} {f : Matrix Unit Unit A} :
    f ∈ P.toSummand.corner Q.toSummand N ↔
      f () () ∈ H.hom P.obj Q.obj (N + P.shift - Q.shift) ∧ Q.idem * f () () = f () () ∧
        f () () * P.idem = f () () := by
  rw [← toMatrix_mem_corner_iff]
  rfl

omit [Algebra ℝ A] in
theorem mul_apply (f g : Matrix Unit Unit A) : (f * g) () () = f () () * g () () := by
  simp [Matrix.mul_apply]

/-- The whole of an object, as a piece of shift `0`. -/
abbrev whole (u : O) (h : (1 : A) ∈ H.hom u u 0) : Piece H := ⟨u, 0, 1, h, one_mul 1⟩

/-- The image of a piece under a map of objects that keeps homomorphisms. -/
abbrev map {H' : GradedHoms O' A} (φ : O → O') (hφ : ∀ u v N, H.hom u v N ≤ H'.hom (φ u) (φ v) N)
    (P : Piece H) : Piece H' :=
  ⟨φ P.obj, P.shift, P.idem, hφ _ _ _ P.idem_mem, P.idem_mul_idem⟩

end Piece

end PositivityRoute

end QuantumGroup
