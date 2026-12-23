import Canon.CategoryTheory.Linear.TwoVectorSpace.KVLinear
import Canon.CategoryTheory.Linear.TwoVectorSpace.KVMatrix
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Matrix calculus in the 2-category of 2-vector spaces, on dimensions

A 1-morphism `m → n` of `KV2Vect k` is a linear functor `Mod_fd(kᵐ) ⥤ Mod_fd(kⁿ)`; its matrix
`KV2Vect.Hom.matrix` has the entries `eⱼ F(Sᵢ)`. This file computes dimensions of such entries:

* `KV2Vect.finrank_matrix_id`: the identity has the identity matrix;
* `KV2Vect.finrank_matrix_ofMatrix`: the 1-morphism of a matrix `M` has the matrix `M`;
* `KV2Vect.finrank_matrix_comp_ofMatrix`: a composite has the matrix product;
* `KV2Vect.isZero_of_forall_isZero_obj`, `KV2Vect.finrank_matrix_eq_zero_of_isZero`: a
  1-morphism killing every module is a zero object of its hom-category, and a zero object of a
  hom-category has the zero matrix.
* `KV2Vect.smul_id_obj_simple_ne`: at a non-zero entry `(i, j)` of the matrix of `H`, the
  multiplications by two elements of `kⁿ` with different `j`-th coordinates differ on `H(Sᵢ)`.
-/

open CategoryTheory

universe u

namespace KV2Vect

variable {k : Type u} [Field k]

open ModuleCat in
/-- The `j`-th component of the simple module `Sᵢ` has dimension `1` if `i = j` and `0`
otherwise. -/
theorem finrank_component_simple (X : KV2Vect k) (i j : Fin X.rank) :
    Module.finrank k ((component X j).obj (simple X i)) = if i = j then 1 else 0 := by
  show Module.finrank k (LinearMap.range (coordIdem X j (simple X i))) = _
  have hS : Module.finrank k (simple X i) = 1 := Module.finrank_self k
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]
    have hid : coordIdem X i (simple X i) = LinearMap.id := by
      apply LinearMap.ext
      intro w
      show (Pi.single i (1 : k) : Fin X.rank → k) i * (show k from w) = (show k from w)
      rw [Pi.single_eq_same, one_mul]
    rw [hid, LinearMap.range_id, finrank_top]
    exact hS
  · rw [if_neg h]
    have h0 : coordIdem X j (simple X i) = 0 := by
      apply LinearMap.ext
      intro w
      show (Pi.single j (1 : k) : Fin X.rank → k) i * (show k from w) = (0 : k)
      rw [Pi.single_eq_of_ne h, zero_mul]
    rw [h0, LinearMap.range_zero, finrank_bot]

/-- The matrix of the identity 1-morphism is the identity matrix: its `(i, j)` entry has
dimension `1` if `i = j` and `0` otherwise. -/
theorem finrank_matrix_id (X : KV2Vect k) (i j : Fin X.rank) :
    Module.finrank k (Hom.matrix (𝟙 X : X ⟶ X) i j) = if i = j then 1 else 0 :=
  finrank_component_simple X i j

open ModuleCat in
/-- The `j`-th component of the value at `V` of the 1-morphism of a matrix `M` has the dimension
of the `j`-th column `⊕ᵢ eᵢV ⊗ Mᵢⱼ`. -/
theorem finrank_component_ofMatrix {X Y : KV2Vect k}
    (M : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k) (V : X.Carrier) (j : Fin Y.rank) :
    Module.finrank k ((component Y j).obj ((ofMatrix M : X ⟶ Y).functor.obj V)) =
      ∑ i, Module.finrank k ((component X i).obj V) * Module.finrank k (M i j) := by
  let g : (LinearMap.range (coordIdem Y j ((ofMatrix M : X ⟶ Y).functor.obj V))) →ₗ[k]
      (∀ i : Fin X.rank, TensorProduct k ((component X i).obj V) (M i j)) :=
    { toFun := fun x => (x.1 : OfMatrixObj M V) j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective g := by
    rintro ⟨_, ⟨w, rfl⟩⟩ ⟨_, ⟨w', rfl⟩⟩ hxx
    apply Subtype.ext
    show (fun j' : Fin Y.rank =>
        (Pi.single j (1 : k) : Fin Y.rank → k) j' • (w : OfMatrixObj M V) j') =
      (fun j' : Fin Y.rank =>
        (Pi.single j (1 : k) : Fin Y.rank → k) j' • (w' : OfMatrixObj M V) j')
    funext j'
    by_cases h : j' = j
    · subst h
      exact hxx
    · show (Pi.single j (1 : k) : Fin Y.rank → k) j' • (w : OfMatrixObj M V) j' =
        (Pi.single j (1 : k) : Fin Y.rank → k) j' • (w' : OfMatrixObj M V) j'
      rw [Pi.single_eq_of_ne h, zero_smul, zero_smul]
  have hsurj : Function.Surjective g := by
    intro y
    refine ⟨⟨coordIdem Y j ((ofMatrix M : X ⟶ Y).functor.obj V)
      (Pi.single j y : ∀ j' : Fin Y.rank, ∀ i : Fin X.rank,
        TensorProduct k ((component X i).obj V) (M i j')), ⟨_, rfl⟩⟩, ?_⟩
    show (Pi.single j (1 : k) : Fin Y.rank → k) j •
        (Pi.single j y : ∀ j' : Fin Y.rank, ∀ i : Fin X.rank,
          TensorProduct k ((component X i).obj V) (M i j')) j = y
    rw [Pi.single_eq_same, Pi.single_eq_same, one_smul]
  refine (LinearEquiv.finrank_eq (LinearEquiv.ofBijective g ⟨hinj, hsurj⟩)).trans ?_
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Module.finrank_tensorProduct (R := k) (S := k)
    (M := (component X i).obj V) (M' := M i j)

/-- The matrix of the 1-morphism of a matrix `M` has the dimensions of `M`. -/
theorem finrank_matrix_ofMatrix {X Y : KV2Vect k}
    (M : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k) (i : Fin X.rank) (j : Fin Y.rank) :
    Module.finrank k (Hom.matrix (ofMatrix M : X ⟶ Y) i j) = Module.finrank k (M i j) := by
  show Module.finrank k
    ((component Y j).obj ((ofMatrix M : X ⟶ Y).functor.obj (simple X i))) = _
  rw [finrank_component_ofMatrix]
  simp only [finrank_component_simple, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

open ModuleCat in
/-- Composition is matrix multiplication, on every module: the `j`-th component of the value at
`V` of the composite of the 1-morphisms of two matrices `A`, `B` has dimension
`∑ₗ (∑ᵢ dim eᵢV · dim Aᵢₗ) · dim Bₗⱼ`. -/
theorem finrank_component_comp_ofMatrix {X Y Z : KV2Vect k}
    (A : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k)
    (B : Fin Y.rank → Fin Z.rank → FGModuleCat.{u} k) (V : X.Carrier) (j : Fin Z.rank) :
    Module.finrank k ((component Z j).obj
        ((ofMatrix A ≫ ofMatrix B : X ⟶ Z).functor.obj V)) =
      ∑ l, (∑ i, Module.finrank k ((component X i).obj V) * Module.finrank k (A i l)) *
        Module.finrank k (B l j) := by
  show Module.finrank k ((component Z j).obj
    ((ofMatrix B : Y ⟶ Z).functor.obj ((ofMatrix A : X ⟶ Y).functor.obj V))) = _
  rw [finrank_component_ofMatrix]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [finrank_component_ofMatrix]

/-- The matrix of a composite is the matrix product, on dimensions: the `(i, j)` entry of the
matrix of the composite of the 1-morphisms of `A` and `B` has dimension `∑ₗ dim Aᵢₗ · dim Bₗⱼ`,
the dimension of `⊕ₗ Aᵢₗ ⊗ Bₗⱼ`. -/
theorem finrank_matrix_comp_ofMatrix {X Y Z : KV2Vect k}
    (A : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k)
    (B : Fin Y.rank → Fin Z.rank → FGModuleCat.{u} k) (i : Fin X.rank) (j : Fin Z.rank) :
    Module.finrank k (Hom.matrix (ofMatrix A ≫ ofMatrix B : X ⟶ Z) i j) =
      ∑ l, Module.finrank k (A i l) * Module.finrank k (B l j) := by
  show Module.finrank k ((component Z j).obj
    ((ofMatrix A ≫ ofMatrix B : X ⟶ Z).functor.obj (simple X i))) = _
  rw [finrank_component_comp_ofMatrix]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  simp only [finrank_component_simple, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

open ModuleCat in
/-- A module over `kⁿ` all of whose components are zero is a zero object of `Mod_fd(kⁿ)`: it is
the sum of its components, because the coordinate idempotents add up to `1`. -/
theorem isZero_of_finrank_component_eq_zero (Y : KV2Vect k) (W : Y.Carrier)
    (h : ∀ j, Module.finrank k ((component Y j).obj W) = 0) : Limits.IsZero W := by
  have hz : ∀ w : W, w = 0 := fun w => by
    have hone : (∑ j : Fin Y.rank, (Pi.single j (1 : k) : Fin Y.rank → k)) = 1 :=
      Finset.univ_sum_single (1 : Fin Y.rank → k)
    have h1 : w = ∑ j : Fin Y.rank, (Pi.single j (1 : k) : Fin Y.rank → k) • w := by
      rw [← Finset.sum_smul, hone, one_smul]
    rw [h1]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := finite_carrier Y W
    have hbot : LinearMap.range (coordIdem Y j W) = ⊥ := Submodule.finrank_eq_zero.1 (h j)
    have hmem : (Pi.single j (1 : k) : Fin Y.rank → k) • w ∈
        LinearMap.range (coordIdem Y j W) := ⟨w, rfl⟩
    rw [hbot] at hmem
    exact (Submodule.mem_bot k).1 hmem
  have hsub : Subsingleton W := ⟨fun x y => by rw [hz x, hz y]⟩
  refine ⟨fun N => ⟨⟨0⟩, fun f => ?_⟩, fun N => ⟨⟨0⟩, fun f => ?_⟩⟩
  · ext x; simp [Subsingleton.elim x 0]
  · ext x; exact Subsingleton.elim (α := W) _ _

/-- A 1-morphism all of whose values are zero objects is a zero object of its hom-category. -/
theorem isZero_of_forall_isZero_obj {X Y : KV2Vect k} (G : X ⟶ Y)
    (h : ∀ V : X.Carrier, Limits.IsZero (G.functor.obj V)) : Limits.IsZero G := by
  refine ⟨fun H => ⟨⟨⟨0⟩, fun η => ?_⟩⟩, fun H => ⟨⟨⟨0⟩, fun η => ?_⟩⟩⟩
  · exact NatTrans.ext (funext fun M => (h M).eq_of_src _ _)
  · exact NatTrans.ext (funext fun M => (h M).eq_of_tgt _ _)

/-- A 1-morphism that is a zero object of its hom-category has the zero matrix. -/
theorem finrank_matrix_eq_zero_of_isZero {X Y : KV2Vect k} (F : X ⟶ Y) (h : Limits.IsZero F)
    (i : Fin X.rank) (j : Fin Y.rank) : Module.finrank k (Hom.matrix F i j) = 0 := by
  have h0 : (𝟙 F : F ⟶ F) = 0 := (Limits.IsZero.iff_id_eq_zero _).1 h
  have h1 : 𝟙 (F.functor.obj (simple X i)) = 0 :=
    congrArg (fun η : F ⟶ F =>
      NatTrans.app (F := F.functor) (G := F.functor) η (simple X i)) h0
  have h2 : Limits.IsZero (F.functor.obj (simple X i)) := (Limits.IsZero.iff_id_eq_zero _).2 h1
  have h3 : Limits.IsZero (Hom.matrix F i j) := (component Y j).map_isZero h2
  have : Subsingleton (Hom.matrix F i j) := ModuleCat.isZero_iff_subsingleton.1
    ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map_isZero h3)
  exact Module.finrank_zero_of_subsingleton

open ModuleCat in
/-- Multiplication by two elements of `kⁿ` with different `j`-th coordinates gives different
endomorphisms of a module whose `j`-th component is not zero; here the module is the value of a
1-morphism `H` on the `i`-th simple module, with `(i, j)` a non-zero entry of the matrix of
`H`. -/
theorem smul_id_obj_simple_ne {Z W : KV2Vect k} (H : Z ⟶ W) (i : Fin Z.rank) (j : Fin W.rank)
    (h : Module.finrank k (Hom.matrix H i j) ≠ 0) {w w' : Fin W.rank → k} (hw : w j ≠ w' j) :
    w • 𝟙 (H.functor.obj (simple Z i)) ≠ w' • 𝟙 (H.functor.obj (simple Z i)) := by
  intro heq
  apply h
  have hz : ∀ x : Hom.matrix H i j, x = 0 := by
    rintro ⟨_, ⟨u, rfl⟩⟩
    apply Subtype.ext
    have h1 := congrArg (fun f : H.functor.obj (simple Z i) ⟶ H.functor.obj (simple Z i) =>
      f.hom.hom ((Pi.single j (1 : k) : Fin W.rank → k) • u)) heq
    have h2 : w • ((Pi.single j (1 : k) : Fin W.rank → k) • u) =
        w' • ((Pi.single j (1 : k) : Fin W.rank → k) • u) := h1
    rw [smul_smul, smul_smul] at h2
    have e : ∀ a : Fin W.rank → k, a * (Pi.single j (1 : k) : Fin W.rank → k) =
        a j • (Pi.single j (1 : k) : Fin W.rank → k) := fun a => by
      funext l
      by_cases hl : l = j
      · subst hl
        simp
      · simp [Pi.single_eq_of_ne hl]
    rw [e w, e w', smul_assoc, smul_assoc] at h2
    have h3 : (w j - w' j) • ((Pi.single j (1 : k) : Fin W.rank → k) • u) = 0 := by
      rw [sub_smul, h2, sub_self]
    exact (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hw)
  have : Subsingleton (Hom.matrix H i j) := ⟨fun x y => by rw [hz x, hz y]⟩
  exact Module.finrank_zero_of_subsingleton

end KV2Vect
