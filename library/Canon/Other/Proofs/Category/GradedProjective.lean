import Canon.Other.Proofs.Category.SplitGrothendieckGroup
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Graded projective modules and their Grothendieck group

For a `ℤ`-graded algebra `A`, a finitely generated graded projective left module is a homogeneous
direct summand of a finite sum `⊕ A{a i}` of shifted copies of `A`. Such a summand is the image of
an idempotent matrix `E` whose entry `(i, j)` has degree `a i - a j`, acting on row vectors from
the right. A degree preserving map from the summand of `E` to that of `F` is a homogeneous matrix
`M` with `E * M = M` and `M * F = M`.

## Main definitions

* `Canon.GradedProjective 𝒜`: the category of finitely generated graded projective modules.
* `Canon.GradedProjective.K0 𝒜`: its Grothendieck group; `Canon.Category.GradedProjective.Shift`
  makes it a module over `ℤ[q, q⁻¹]`.
-/

noncomputable section

namespace Canon

open CategoryTheory

universe u v

variable {k : Type v} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- A finitely generated graded projective left module over a graded algebra, presented as the
homogeneous direct summand of `⊕ A{deg i}` cut out by an idempotent matrix whose entry `(i, j)`
has degree `deg i - deg j`. The maps between them are the degree preserving module maps.



-/
structure GradedProjective (𝒜 : ℤ → Submodule k A) : Type (max 1 u) where
  /-- The index type of the shifts. -/
  index : Type
  [fintype : Fintype index]
  /-- The shifts. -/
  deg : index → ℤ
  /-- The idempotent matrix. -/
  idem : Matrix index index A
  idem_mem : ∀ i j, idem i j ∈ 𝒜 (deg i - deg j)
  idem_mul_idem : idem * idem = idem

namespace GradedProjective

instance {𝒜 : ℤ → Submodule k A} (X : GradedProjective 𝒜) : Fintype X.index := X.fintype

section rows

open Matrix

variable {𝒜 : ℤ → Submodule k A}

/-- The module of an object: the row vectors fixed by right multiplication with the idempotent. -/
def rowModule (X : GradedProjective 𝒜) : Submodule A (X.index → A) where
  carrier := {v | v ᵥ* X.idem = v}
  add_mem' {v w} hv hw := by simp only [Set.mem_ofPred_eq] at *; rw [add_vecMul, hv, hw]
  zero_mem' := zero_vecMul _
  smul_mem' c v hv := by simp only [Set.mem_ofPred_eq] at *; rw [smul_vecMul, hv]

/-- The elements of degree `n` among row vectors: entry `i` has degree `n - deg i`. -/
def rowPiece (X : GradedProjective 𝒜) (n : ℤ) : Submodule k (X.index → A) :=
  Submodule.pi Set.univ fun i => 𝒜 (n - X.deg i)

end rows

variable {𝒜 : ℤ → Submodule k A} [SetLike.GradedMonoid 𝒜]

/-- The matrices that give the degree preserving maps between two summands. -/
def homSpace (X Y : GradedProjective 𝒜) : Submodule k (Matrix X.index Y.index A) where
  carrier := {M | (∀ i j, M i j ∈ 𝒜 (X.deg i - Y.deg j)) ∧ X.idem * M = M ∧ M * Y.idem = M}
  add_mem' {M N} hM hN := ⟨fun i j => add_mem (hM.1 i j) (hN.1 i j),
    by rw [Matrix.mul_add, hM.2.1, hN.2.1], by rw [Matrix.add_mul, hM.2.2, hN.2.2]⟩
  zero_mem' := ⟨fun _ _ => zero_mem _, Matrix.mul_zero _, Matrix.zero_mul _⟩
  smul_mem' c M hM := ⟨fun i j => Submodule.smul_mem _ c (hM.1 i j),
    by rw [Matrix.mul_smul, hM.2.1], by rw [Matrix.smul_mul, hM.2.2]⟩

lemma mul_mem_homSpace {X Y Z : GradedProjective 𝒜} {M : Matrix X.index Y.index A}
    {N : Matrix Y.index Z.index A} (hM : M ∈ homSpace X Y) (hN : N ∈ homSpace Y Z) :
    M * N ∈ homSpace X Z := by
  refine ⟨fun i j => ?_, by rw [← Matrix.mul_assoc, hM.2.1], by rw [Matrix.mul_assoc, hN.2.2]⟩
  refine Matrix.mul_apply (M := M) ▸ sum_mem fun l _ => ?_
  have h := SetLike.GradedMul.mul_mem (hM.1 i l) (hN.1 l j)
  rwa [sub_add_sub_cancel] at h

instance : Category.{u} (GradedProjective 𝒜) where
  Hom X Y := ↥(homSpace X Y)
  id X := ⟨X.idem, X.idem_mem, X.idem_mul_idem, X.idem_mul_idem⟩
  comp f g := ⟨f.1 * g.1, mul_mem_homSpace f.2 g.2⟩
  id_comp f := Subtype.ext f.2.2.1
  comp_id f := Subtype.ext f.2.2.2
  assoc f g h := Subtype.ext (Matrix.mul_assoc f.1 g.1 h.1)

instance : Preadditive (GradedProjective 𝒜) where
  homGroup X Y := inferInstanceAs (AddCommGroup ↥(homSpace X Y))
  add_comp _ _ _ f f' g := Subtype.ext (Matrix.add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (Matrix.mul_add f.1 g.1 g'.1)

instance : Linear k (GradedProjective 𝒜) where
  homModule X Y := inferInstanceAs (Module k ↥(homSpace X Y))
  smul_comp _ _ _ r f g := Subtype.ext (Matrix.smul_mul r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (Matrix.mul_smul f.1 r g.1)

variable {X Y Z : GradedProjective 𝒜}

/-- The matrix of a map. -/
def matrix (f : X ⟶ Y) : Matrix X.index Y.index A := f.1

lemma matrix_mem (f : X ⟶ Y) (i : X.index) (j : Y.index) :
    matrix f i j ∈ 𝒜 (X.deg i - Y.deg j) :=
  f.2.1 i j

@[simp] lemma idem_mul_matrix (f : X ⟶ Y) : X.idem * matrix f = matrix f := f.2.2.1

@[simp] lemma matrix_mul_idem (f : X ⟶ Y) : matrix f * Y.idem = matrix f := f.2.2.2

@[simp] lemma matrix_id (X : GradedProjective 𝒜) : matrix (𝟙 X) = X.idem := rfl

@[simp] lemma matrix_comp (f : X ⟶ Y) (g : Y ⟶ Z) : matrix (f ≫ g) = matrix f * matrix g := rfl

@[simp] lemma matrix_add (f g : X ⟶ Y) : matrix (f + g) = matrix f + matrix g := rfl

@[simp] lemma matrix_smul (c : k) (f : X ⟶ Y) : matrix (c • f) = c • matrix f := rfl

@[ext] lemma hom_ext {f g : X ⟶ Y} (h : matrix f = matrix g) : f = g := Subtype.ext h

/-- The summand `(A e){a}` of a shifted copy of `A` cut out by an idempotent of degree zero. -/
def ofIdempotent (a : ℤ) (e : A) (he : e ∈ 𝒜 0) (hee : e * e = e) : GradedProjective 𝒜 where
  index := Unit
  deg _ := a
  idem := Matrix.of fun _ _ => e
  idem_mem _ _ := by rw [sub_self]; exact he
  idem_mul_idem := by ext i j; simp [Matrix.mul_apply, hee]

variable (𝒜)

/-- The Grothendieck group of finitely generated graded projective modules: the split
Grothendieck group. With the shift it is a `ℤ[q, q⁻¹]`-module in which `q [P] = [P{1}]`.


-/
def K0 : Type (max 1 u) := SplitK0 (GradedProjective 𝒜)

instance : AddCommGroup (K0 𝒜) := inferInstanceAs (AddCommGroup (SplitK0 (GradedProjective 𝒜)))

variable {𝒜}

/-- The class `[P]` of an object. -/
def K0.of (X : GradedProjective 𝒜) : K0 𝒜 := SplitK0.of X

lemma K0.of_eq_of_iso (e : X ≅ Y) : K0.of X = K0.of Y := SplitK0.of_eq_of_iso e

end GradedProjective

end Canon
