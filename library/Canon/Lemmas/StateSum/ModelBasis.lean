/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorNetwork.Network
import Canon.Lemmas.SimplicialComplex.OrientedFaces
import Canon.Lemmas.SimplicialComplex.Examples
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Contraction
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Contractions of partition functions in bases

The simplicial invariant of a state sum model is computed in bases of the state spaces: it is
the sum over all states of the product over the tetrahedra of matrix coefficients of the
partition functions.  This file collects what is needed to compute with such sums, stated for
bare families of spaces and linear maps.

## Main results

* `TensorNetwork.coeffForm`: the matrix coefficients of a linear map `X₁ ⊗ X₂ → X₃ ⊗ X₄` as a
  form in two vectors and two covectors; on the coordinate forms of bases it gives the matrix
  coefficients (`TensorNetwork.coeffForm_coord`), and a finite basis with its coordinate forms is
  a dual pair (`TensorNetwork.isDualPair_coord`).
* `StateSum.finsum_finprod_repr_eq`: on an oriented singular manifold the sum over states does
  not depend on the bases.
* `PreAbstractSimplicialComplex.finprod_ordTetrahedron_sphere`: a product over the five ordered
  tetrahedra `sphereTetrahedron m` of the boundary of the 4-simplex, of which those opposite to
  the even vertices are the positive ones (`toFun_sphereTetrahedron_mem_iff`).
* `StateSum.repr_tensorProduct_smul_id_of_subsingleton`, `StateSum.unitBasis`,
  `StateSum.repr_unitBasis_tensorProduct_smul_id`: matrix coefficients in spaces of rank one.
* `StateSum.axisProjector`, `StateSum.onesMap`: two linear maps with explicit matrix coefficients
  in the standard bases.
* `PreAbstractSimplicialComplex.forall_face_eq_iff_sphere`: the identification of the faces
  `∂₀ ~ ∂₁` and `∂₂ ~ ∂₃` of the five tetrahedra of the boundary of the 4-simplex divides its ten
  triangles into three classes.
-/

open scoped TensorProduct

namespace PreAbstractSimplicialComplex

/-! ### The ordered tetrahedra of the boundary of the 4-simplex -/

/-- The ordered tetrahedron of the boundary of the 4-simplex opposite to the vertex `m`: the
other four vertices in increasing order. -/
def sphereTetrahedron (m : Fin 5) : (skeleton (Fin 5) 3).OrdTetrahedron :=
  ⟨(m.succAbove 0, m.succAbove 1, m.succAbove 2, m.succAbove 3),
    Fin.strictMono_succAbove m (by decide), Fin.strictMono_succAbove m (by decide),
    Fin.strictMono_succAbove m (by decide), Finset.insert_nonempty _ _, Finset.card_le_four⟩

/-- The ordering of the tetrahedron opposite to `m` is the increasing enumeration of the other
vertices. -/
theorem toFun_sphereTetrahedron (m : Fin 5) : (sphereTetrahedron m).toFun = m.succAbove := by
  funext i
  fin_cases i <;> rfl

/-- The tetrahedron opposite to the vertex `m` is positively ordered, for the standard
orientation of the boundary of the 4-simplex, exactly when `m` is even. -/
theorem toFun_sphereTetrahedron_mem_iff (m : Fin 5) :
    (sphereTetrahedron m).toFun ∈ simplexBoundaryOrientation 4 ↔ Even (m : ℕ) := by
  rw [toFun_sphereTetrahedron, succAbove_mem_simplexBoundaryOrientation]

/-- Every ordered tetrahedron of the boundary of the 4-simplex is opposite to exactly one
vertex. -/
theorem bijective_sphereTetrahedron : Function.Bijective sphereTetrahedron := by
  constructor
  · intro m m' h
    have key : ∀ m m' : Fin 5, (m.succAbove 0, m.succAbove 1, m.succAbove 2, m.succAbove 3) =
        ((m'.succAbove 0, m'.succAbove 1, m'.succAbove 2, m'.succAbove 3) :
          Fin 5 × Fin 5 × Fin 5 × Fin 5) → m = m' := by
      decide
    exact key m m' (congrArg Subtype.val h)
  · rintro ⟨⟨a, b, c, d⟩, hab, hbc, hcd, -⟩
    have key : ∀ a b c d : Fin 5, a < b → b < c → c < d →
        ∃ m : Fin 5,
          (m.succAbove 0, m.succAbove 1, m.succAbove 2, m.succAbove 3) = (a, b, c, d) := by
      decide
    obtain ⟨m, hm⟩ := key a b c d hab hbc hcd
    exact ⟨m, Subtype.ext hm⟩

/-- A product over the ordered tetrahedra of the boundary of the 4-simplex is the product of
the five factors of the tetrahedra opposite to the vertices. -/
theorem finprod_ordTetrahedron_sphere {M : Type*} [CommMonoid M]
    (f : (skeleton (Fin 5) 3).OrdTetrahedron → M) :
    ∏ᶠ σ, f σ = f (sphereTetrahedron 0) * f (sphereTetrahedron 1) * f (sphereTetrahedron 2) *
      f (sphereTetrahedron 3) * f (sphereTetrahedron 4) := by
  rw [← finprod_eq_of_bijective sphereTetrahedron bijective_sphereTetrahedron fun _ => rfl,
    finprod_eq_prod_of_fintype, Fin.prod_univ_five]

/-- The ordered tetrahedron `(0, 1, 2, 3)` of the full tetrahedron on four vertices. -/
def simplexTetrahedron : (skeleton (Fin 4) 3).OrdTetrahedron :=
  ⟨(0, 1, 2, 3), by decide, by decide, by decide, Finset.insert_nonempty _ _, Finset.card_le_four⟩

/-- The full tetrahedron on four vertices has exactly one ordered tetrahedron. -/
theorem eq_simplexTetrahedron (σ : (skeleton (Fin 4) 3).OrdTetrahedron) :
    σ = simplexTetrahedron := by
  obtain ⟨⟨a, b, c, d⟩, hab, hbc, hcd, -⟩ := σ
  have key : ∀ a b c d : Fin 4, a < b → b < c → c < d → (a, b, c, d) = (0, 1, 2, 3) := by decide
  exact Subtype.ext (key a b c d hab hbc hcd)

/-- A product over the ordered tetrahedra of the full tetrahedron on four vertices has one
factor. -/
theorem finprod_ordTetrahedron_simplex {M : Type*} [CommMonoid M]
    (f : (skeleton (Fin 4) 3).OrdTetrahedron → M) : ∏ᶠ σ, f σ = f simplexTetrahedron := by
  have : Unique (skeleton (Fin 4) 3).OrdTetrahedron :=
    ⟨⟨simplexTetrahedron⟩, eq_simplexTetrahedron⟩
  exact (finprod_unique f).trans (congrArg f (eq_simplexTetrahedron _))

/-- A complex without faces of three vertices has no ordered triangles. -/
theorem isEmpty_ordTriangle {V : Type*} [LT V] [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} [K.IsOrdered] (h : ∀ s ∈ K.faces, s.card ≠ 3) :
    IsEmpty K.OrdTriangle :=
  ⟨fun t => h _ t.verts_mem t.card_verts⟩

/-- A complex without faces of four vertices has no ordered tetrahedra. -/
theorem isEmpty_ordTetrahedron {V : Type*} [LT V] [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} [K.IsOrdered] (h : ∀ s ∈ K.faces, s.card ≠ 4) :
    IsEmpty K.OrdTetrahedron := by
  refine ⟨fun σ => h _ σ.verts_mem ?_⟩
  rw [← σ.image_toFun, Finset.card_image_of_injective _ σ.toFun_injective, Finset.card_univ,
    Fintype.card_fin]

/-! ### The face pairing of the boundary of the 4-simplex -/

/-- The class of an ordered triangle of the boundary of the 4-simplex when the faces `∂₀`, `∂₁`
and the faces `∂₂`, `∂₃` of every tetrahedron are identified: class `0` holds the triangles
`(x 3 4)`, class `2` the triangles `(0 1 z)` and class `1` the other four. -/
def sphereTriangleClass (t : (skeleton (Fin 5) 3).OrdTriangle) : Fin 3 :=
  if 3 ≤ t.1.2.1 then 0 else if t.1.1 = 0 ∧ t.1.2.1 = 1 then 2 else 1

/-- A triangle in each class: `(2 3 4)`, `(1 2 3)` and `(0 1 2)`. -/
def sphereTriangleRep : Fin 3 → (skeleton (Fin 5) 3).OrdTriangle :=
  ![⟨(2, 3, 4), by decide, by decide, Finset.insert_nonempty _ _,
      Finset.card_le_three.trans (by norm_num)⟩,
    ⟨(1, 2, 3), by decide, by decide, Finset.insert_nonempty _ _,
      Finset.card_le_three.trans (by norm_num)⟩,
    ⟨(0, 1, 2), by decide, by decide, Finset.insert_nonempty _ _,
      Finset.card_le_three.trans (by norm_num)⟩]

theorem sphereTriangleClass_rep (c : Fin 3) : sphereTriangleClass (sphereTriangleRep c) = c := by
  revert c
  decide

/-- A function on the ordered triangles of the boundary of the 4-simplex takes the same value on
the faces `∂₀`, `∂₁` and on the faces `∂₂`, `∂₃` of each of the five tetrahedra exactly when it
is constant on the three classes. -/
theorem forall_face_eq_iff_sphere {ι : Type*} (s : (skeleton (Fin 5) 3).OrdTriangle → ι) :
    (∀ σ : (skeleton (Fin 5) 3).OrdTetrahedron, s σ.face1 = s σ.face0 ∧ s σ.face3 = s σ.face2) ↔
      ∀ t, s t = s (sphereTriangleRep (sphereTriangleClass t)) := by
  constructor
  · intro h
    have h0 := h (sphereTetrahedron 0)
    have h1 := h (sphereTetrahedron 1)
    have h2 := h (sphereTetrahedron 2)
    have h3 := h (sphereTetrahedron 3)
    have h4 := h (sphereTetrahedron 4)
    rintro ⟨⟨x, y, z⟩, hxy, hyz, hmem⟩
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      first
        | exact absurd hxy (by decide)
        | exact absurd hyz (by decide)
        | rfl
        | exact h0.1
        | exact h1.1
        | exact h0.2.symm
        | exact h3.1.trans h0.2.symm
        | exact h4.1
        | exact h3.2.symm
        | exact h4.2.symm
  · intro h σ
    obtain ⟨m, rfl⟩ := bijective_sphereTetrahedron.2 σ
    have e1 : ∀ m : Fin 5, sphereTriangleClass (sphereTetrahedron m).face1 =
        sphereTriangleClass (sphereTetrahedron m).face0 := by
      decide
    have e3 : ∀ m : Fin 5, sphereTriangleClass (sphereTetrahedron m).face3 =
        sphereTriangleClass (sphereTetrahedron m).face2 := by
      decide
    exact ⟨by rw [h (sphereTetrahedron m).face1, h (sphereTetrahedron m).face0, e1 m],
      by rw [h (sphereTetrahedron m).face3, h (sphereTetrahedron m).face2, e3 m]⟩

end PreAbstractSimplicialComplex

namespace TensorNetwork

section Coeff

variable {k : Type*} [CommRing k] {X₁ X₂ X₃ X₄ : Type*}
  [AddCommGroup X₁] [Module k X₁] [AddCommGroup X₂] [Module k X₂]
  [AddCommGroup X₃] [Module k X₃] [AddCommGroup X₄] [Module k X₄]

/-- The matrix coefficients of a linear map `A : X₁ ⊗ X₂ → X₃ ⊗ X₄` as a form that is linear in
two vectors and two covectors: `(x, y, φ, ψ) ↦ (φ ⊗ ψ) (A (x ⊗ y))`. -/
def coeffForm (A : X₁ ⊗[k] X₂ →ₗ[k] X₃ ⊗[k] X₄) :
    X₁ →ₗ[k] X₂ →ₗ[k] Module.Dual k X₃ →ₗ[k] Module.Dual k X₄ →ₗ[k] k :=
  LinearMap.mk₂ k
    (fun x y => LinearMap.mk₂ k
      (fun φ ψ => TensorProduct.dualDistrib k X₃ X₄ (φ ⊗ₜ[k] ψ) (A (x ⊗ₜ[k] y)))
      (fun φ φ' ψ => by rw [TensorProduct.add_tmul, map_add, LinearMap.add_apply])
      (fun c φ ψ => by
        rw [← TensorProduct.smul_tmul', map_smul, LinearMap.smul_apply])
      (fun φ ψ ψ' => by rw [TensorProduct.tmul_add, map_add, LinearMap.add_apply])
      (fun c φ ψ => by rw [TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply]))
    (fun x x' y => by
      ext φ ψ
      simp only [LinearMap.mk₂_apply, LinearMap.add_apply, TensorProduct.add_tmul, map_add])
    (fun c x y => by
      ext φ ψ
      simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, ← TensorProduct.smul_tmul', map_smul])
    (fun x y y' => by
      ext φ ψ
      simp only [LinearMap.mk₂_apply, LinearMap.add_apply, TensorProduct.tmul_add, map_add])
    (fun c x y => by
      ext φ ψ
      simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, TensorProduct.tmul_smul, map_smul])

theorem coeffForm_apply (A : X₁ ⊗[k] X₂ →ₗ[k] X₃ ⊗[k] X₄) (x : X₁) (y : X₂)
    (φ : Module.Dual k X₃) (ψ : Module.Dual k X₄) :
    coeffForm A x y φ ψ = TensorProduct.dualDistrib k X₃ X₄ (φ ⊗ₜ[k] ψ) (A (x ⊗ₜ[k] y)) :=
  rfl

/-- The coordinates of a tensor in a product basis are the values on it of the products of the
coordinate forms. -/
theorem dualDistrib_coord_tmul_coord {ι₃ ι₄ : Type*} (b₃ : Module.Basis ι₃ k X₃)
    (b₄ : Module.Basis ι₄ k X₄) (z : X₃ ⊗[k] X₄) (i : ι₃) (j : ι₄) :
    TensorProduct.dualDistrib k X₃ X₄ (b₃.coord i ⊗ₜ[k] b₄.coord j) z =
      (b₃.tensorProduct b₄).repr z (i, j) := by
  induction z with
  | zero => simp
  | tmul x y =>
    rw [Module.Basis.tensorProduct_repr_tmul_apply, TensorProduct.dualDistrib_apply]
    simp [mul_comm]
  | add x y hx hy => simp only [map_add, Finsupp.coe_add, Pi.add_apply, hx, hy]

/-- On the coordinate forms of two bases the coefficient form of a linear map gives its matrix
coefficients in these bases. -/
theorem coeffForm_coord {ι₃ ι₄ : Type*} (b₃ : Module.Basis ι₃ k X₃) (b₄ : Module.Basis ι₄ k X₄)
    (A : X₁ ⊗[k] X₂ →ₗ[k] X₃ ⊗[k] X₄) (x : X₁) (y : X₂) (i : ι₃) (j : ι₄) :
    coeffForm A x y (b₃.coord i) (b₄.coord j) =
      (b₃.tensorProduct b₄).repr (A (x ⊗ₜ[k] y)) (i, j) :=
  dualDistrib_coord_tmul_coord b₃ b₄ _ i j

/-- A finite basis and its coordinate forms are a dual pair for the evaluation pairing. -/
theorem isDualPair_coord {X : Type*} [AddCommGroup X] [Module k X] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k X) : IsDualPair (Module.Dual.eval k X) b b.coord := by
  classical
  refine ⟨fun x => ?_, fun φ => ?_⟩
  · simp only [Module.Dual.eval_apply, Module.Basis.coord_apply]
    exact b.sum_repr x
  · simp only [Module.Dual.eval_apply]
    exact b.sum_dual_apply_smul_coord φ

end Coeff

end TensorNetwork

namespace StateSum

open PreAbstractSimplicialComplex TensorNetwork

section Independence

variable {k : Type*} [Field k] {I : Type*} {H : I → I → I → Type*}
  [∀ a b c, AddCommGroup (H a b c)] [∀ a b c, Module k (H a b c)]
  [∀ a b c, Module.Finite k (H a b c)]
  {V : Type*} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered]
  {P : Set (Fin 4 → V)}

open Classical in
/-- **Basis independence of a closed contraction.**  Let the state spaces `H a b c` be
finite-dimensional, with a linear map `pos` for every labelled positive tetrahedron and `neg`
for every negative one, as in a state sum model.  On an oriented singular manifold whose
simplices are ordered, with labelled edges, the sum over the states of the product over the
tetrahedra of the matrix coefficients of these maps is the same in all families of bases of the
state spaces. -/
theorem finsum_finprod_repr_eq (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    (pos : ∀ a b c d e f : I, H d f b ⊗[k] H c b a →ₗ[k] H d e c ⊗[k] H e f a)
    (neg : ∀ a b c d e f : I, H d e c ⊗[k] H e f a →ₗ[k] H d f b ⊗[k] H c b a)
    (ℓ : K.OrdEdge → I) {ι ι' : I → I → I → Type*}
    (b : ∀ x y z : I, Module.Basis (ι x y z) k (H x y z))
    (b' : ∀ x y z : I, Module.Basis (ι' x y z) k (H x y z)) :
    ∑ᶠ s : ∀ t : K.OrdTriangle, ι (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2),
      ∏ᶠ σ : K.OrdTetrahedron,
        (if σ.toFun ∈ P then
          ((b _ _ _).tensorProduct (b _ _ _)).repr
            (pos (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
              (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)
              (b _ _ _ (s σ.face1) ⊗ₜ[k] b _ _ _ (s σ.face3))) (s σ.face0, s σ.face2)
        else
          ((b _ _ _).tensorProduct (b _ _ _)).repr
            (neg (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
              (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)
              (b _ _ _ (s σ.face0) ⊗ₜ[k] b _ _ _ (s σ.face2))) (s σ.face1, s σ.face3)) =
    ∑ᶠ s : ∀ t : K.OrdTriangle, ι' (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2),
      ∏ᶠ σ : K.OrdTetrahedron,
        (if σ.toFun ∈ P then
          ((b' _ _ _).tensorProduct (b' _ _ _)).repr
            (pos (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
              (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)
              (b' _ _ _ (s σ.face1) ⊗ₜ[k] b' _ _ _ (s σ.face3))) (s σ.face0, s σ.face2)
        else
          ((b' _ _ _).tensorProduct (b' _ _ _)).repr
            (neg (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
              (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)
              (b' _ _ _ (s σ.face0) ⊗ₜ[k] b' _ _ _ (s σ.face2))) (s σ.face1, s σ.face3)) := by
  have : Finite K.OrdTriangle := finite_ordTriangle hK.1
  have : Finite K.OrdTetrahedron := finite_ordTetrahedron hK.1
  let _ : Fintype K.OrdTriangle := Fintype.ofFinite _
  let _ : Fintype K.OrdTetrahedron := Fintype.ofFinite _
  have hι : ∀ x y z, Finite (ι x y z) := fun x y z => Module.Finite.finite_basis (b x y z)
  have hι' : ∀ x y z, Finite (ι' x y z) := fun x y z => Module.Finite.finite_basis (b' x y z)
  let _ : ∀ t : K.OrdTriangle, Fintype (ι (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)) :=
    fun t => Fintype.ofFinite _
  let _ : ∀ t : K.OrdTriangle, Fintype (ι' (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)) :=
    fun t => Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp only [finprod_eq_prod_of_fintype]
  have key := sum_prod_weight_eq (k := k)
    (X := fun t : K.OrdTriangle => H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
    (Y := fun t : K.OrdTriangle => Module.Dual k (H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)))
    (fun σ : K.OrdTetrahedron => σ.toFun ∈ P)
    OrdTetrahedron.face0 OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3
    (fun σ => coeffForm (pos (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
      (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)))
    (fun σ => coeffForm (neg (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
      (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)))
    (fun σ => ⟨σ.face0_ne_face2, σ.face1_ne_face3⟩) (existsUnique_vectorSlot hK hP)
    (existsUnique_covectorSlot hK hP)
    (fun t => Module.Dual.eval k (H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)))
    (fun t => b (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
    (fun t => (b (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)).coord)
    (fun t => b' (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
    (fun t => (b' (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)).coord)
    (fun t => isDualPair_coord _) (fun t => isDualPair_coord _)
  refine Eq.trans (Finset.sum_congr rfl fun s _ => Finset.prod_congr rfl fun σ _ => ?_)
    (key.trans (Finset.sum_congr rfl fun s _ => Finset.prod_congr rfl fun σ _ => ?_))
  · unfold weight
    by_cases h : σ.toFun ∈ P
    · rw [if_pos h, if_pos h]
      exact (coeffForm_coord _ _ _ _ _ _ _).symm
    · rw [if_neg h, if_neg h]
      exact (coeffForm_coord _ _ _ _ _ _ _).symm
  · unfold weight
    by_cases h : σ.toFun ∈ P
    · rw [if_pos h, if_pos h]
      exact coeffForm_coord _ _ _ _ _ _ _
    · rw [if_neg h, if_neg h]
      exact coeffForm_coord _ _ _ _ _ _ _

end Independence

section Rank

variable {k : Type*} [CommRing k]

/-- In spaces of rank one, the matrix coefficient of a scalar multiple of the identity of a
tensor product is that scalar, in every pair of bases. -/
theorem repr_tensorProduct_smul_id_of_subsingleton {V V' ι ι' : Type*} [AddCommGroup V]
    [Module k V] [AddCommGroup V'] [Module k V'] [Subsingleton ι] [Subsingleton ι']
    (b : Module.Basis ι k V) (b' : Module.Basis ι' k V') (c : k) (i i₀ : ι) (j j₀ : ι') :
    (b.tensorProduct b').repr ((c • (LinearMap.id : V ⊗[k] V' →ₗ[k] V ⊗[k] V')) (b i ⊗ₜ[k] b' j))
      (i₀, j₀) = c := by
  classical
  rw [LinearMap.smul_apply, LinearMap.id_apply, map_smul, Finsupp.smul_apply,
    Module.Basis.tensorProduct_repr_tmul_apply, Subsingleton.elim i₀ i, Subsingleton.elim j₀ j]
  simp

/-- The basis of the ground ring, as a module over itself, that consists of the unit `u`. -/
noncomputable def unitBasis (u : kˣ) : Module.Basis Unit k k :=
  (Module.Basis.singleton Unit k).unitsSMul fun _ => u

theorem unitBasis_apply (u : kˣ) (i : Unit) : unitBasis u i = (u : k) := by
  simp [unitBasis, Module.Basis.unitsSMul_apply, Units.smul_def]

theorem unitBasis_repr (u : kˣ) (x : k) (i : Unit) : (unitBasis u).repr x i = (↑u⁻¹ : k) * x := by
  simp [unitBasis, Module.Basis.repr_unitsSMul, Units.smul_def]

/-- The matrix coefficient of a scalar multiple of the identity of `k ⊗ k` between bases that
consist of units: the units of the source are multiplied, those of the target divided. -/
theorem repr_unitBasis_tensorProduct_smul_id (u₀ u₁ u₂ u₃ : kˣ) (c : k) (i j i₀ j₀ : Unit) :
    ((unitBasis u₀).tensorProduct (unitBasis u₂)).repr
      ((c • (LinearMap.id : k ⊗[k] k →ₗ[k] k ⊗[k] k)) (unitBasis u₁ i ⊗ₜ[k] unitBasis u₃ j))
        (i₀, j₀) = c * (u₁ * u₃ * (↑u₀⁻¹ * ↑u₂⁻¹)) := by
  simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, Finsupp.smul_apply,
    Module.Basis.tensorProduct_repr_tmul_apply, unitBasis_repr, unitBasis_apply, smul_eq_mul]
  ring

end Rank

section Examples

variable (k : Type*) [CommRing k]

/-- The projector of the plane `Fin 2 → k` onto its first coordinate axis. -/
def axisProjector : (Fin 2 → k) →ₗ[k] (Fin 2 → k) :=
  LinearMap.single k (fun _ => k) 0 ∘ₗ LinearMap.proj 0

/-- The matrix coefficients, in the standard basis, of the tensor square of the projector onto
the first axis: `1` between the first basis vectors and `0` otherwise. -/
theorem repr_basisFun_tensorProduct_map_axisProjector (i j i₀ j₀ : Fin 2) :
    ((Pi.basisFun k (Fin 2)).tensorProduct (Pi.basisFun k (Fin 2))).repr
      (TensorProduct.map (axisProjector k) (axisProjector k)
        (Pi.basisFun k (Fin 2) i ⊗ₜ[k] Pi.basisFun k (Fin 2) j)) (i₀, j₀) =
      if i = 0 ∧ j = 0 ∧ i₀ = 0 ∧ j₀ = 0 then 1 else 0 := by
  rw [TensorProduct.map_tmul, Module.Basis.tensorProduct_repr_tmul_apply]
  simp only [Pi.basisFun_repr, Pi.basisFun_apply, axisProjector, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.coe_proj, Function.eval, LinearMap.coe_single, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases i₀ <;> fin_cases j₀ <;> simp

/-- The linear map `(ι₁ → k) ⊗ (ι₂ → k) → (ι₃ → k) ⊗ (ι₄ → k)` all of whose matrix coefficients
in the standard bases are `1`: it sends `x ⊗ y` to the product of the sums of the coordinates of
`x` and of `y` times the tensor square of the vector with all coordinates `1`. -/
noncomputable def onesMap (ι₁ ι₂ ι₃ ι₄ : Type*) [Fintype ι₁] [Fintype ι₂] :
    (ι₁ → k) ⊗[k] (ι₂ → k) →ₗ[k] (ι₃ → k) ⊗[k] (ι₄ → k) :=
  (LinearMap.toSpanSingleton k _ ((fun _ => (1 : k)) ⊗ₜ[k] (fun _ => (1 : k)))) ∘ₗ
    TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (∑ i, LinearMap.proj i) (∑ j, LinearMap.proj j))

theorem onesMap_tmul (ι₁ ι₂ ι₃ ι₄ : Type*) [Fintype ι₁] [Fintype ι₂] (x : ι₁ → k) (y : ι₂ → k) :
    onesMap k ι₁ ι₂ ι₃ ι₄ (x ⊗ₜ[k] y) =
      ((∑ i, x i) * ∑ j, y j) • ((fun _ => (1 : k)) ⊗ₜ[k] (fun _ => (1 : k))) := by
  rw [onesMap, LinearMap.comp_apply, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
    LinearMap.mul_apply', LinearMap.toSpanSingleton_apply, LinearMap.sum_apply,
    LinearMap.sum_apply]
  rfl

/-- All matrix coefficients of `onesMap` in the standard bases are `1`. -/
theorem repr_basisFun_tensorProduct_onesMap (ι₁ ι₂ ι₃ ι₄ : Type*) [Fintype ι₁] [Fintype ι₂]
    [Finite ι₃] [Finite ι₄] (i : ι₁) (j : ι₂) (i₀ : ι₃) (j₀ : ι₄) :
    ((Pi.basisFun k ι₃).tensorProduct (Pi.basisFun k ι₄)).repr
      (onesMap k ι₁ ι₂ ι₃ ι₄ (Pi.basisFun k ι₁ i ⊗ₜ[k] Pi.basisFun k ι₂ j)) (i₀, j₀) = 1 := by
  classical
  rw [onesMap_tmul, map_smul, Finsupp.smul_apply, Module.Basis.tensorProduct_repr_tmul_apply]
  simp [Pi.basisFun_apply]

end Examples

section Count

/-- The number of functions that are constant on the fibres of a surjection `cls : T → C` with
section `rep` is the number of functions on `C`. -/
theorem natCard_forall_eq_rep {T C ι : Type*} [Finite C] [Finite ι] (cls : T → C) (rep : C → T)
    (h : ∀ c, cls (rep c) = c) :
    Nat.card {s : T → ι // ∀ t, s t = s (rep (cls t))} = Nat.card ι ^ Nat.card C := by
  rw [← Nat.card_fun]
  refine Nat.card_congr ⟨fun s => s.1 ∘ rep, fun c => ⟨c ∘ cls, fun t => ?_⟩, fun s => ?_,
    fun c => ?_⟩
  · simp only [Function.comp_apply, h]
  · exact Subtype.ext (funext fun t => (s.2 t).symm)
  · exact funext fun x => congrArg c (h x)

variable (k : Type*) [CommRing k]

/-- The matrix coefficients of the identity of a tensor product of two coordinate spaces in the
standard bases. -/
theorem repr_basisFun_tensorProduct_tmul {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    [DecidableEq κ] (i i₀ : ι) (j j₀ : κ) :
    ((Pi.basisFun k ι).tensorProduct (Pi.basisFun k κ)).repr
      (Pi.basisFun k ι i ⊗ₜ[k] Pi.basisFun k κ j) (i₀, j₀) =
      if i = i₀ ∧ j = j₀ then 1 else 0 := by
  rw [Module.Basis.tensorProduct_repr_tmul_apply]
  simp only [Pi.basisFun_repr, Pi.basisFun_apply, Pi.single_apply, smul_eq_mul]
  by_cases hi : i = i₀ <;> by_cases hj : j = j₀ <;> simp [hi, hj, eq_comm]

/-- A sum of indicators over a finite type counts the members of the subtype. -/
theorem finsum_ite_one_zero {α : Type*} [Finite α] (p : α → Prop) [DecidablePred p] :
    ∑ᶠ a : α, (if p a then (1 : k) else 0) = (Nat.card {a // p a} : k) := by
  classical
  have := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, Finset.sum_boole, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- A product of indicators over a finite type is the indicator of the conjunction. -/
theorem finprod_ite_one_zero {α : Type*} [Finite α] (p : α → Prop) [DecidablePred p]
    [Decidable (∀ a, p a)] :
    ∏ᶠ a : α, (if p a then (1 : k) else 0) = if ∀ a, p a then 1 else 0 := by
  classical
  have := Fintype.ofFinite α
  rw [finprod_eq_prod_of_fintype, Finset.prod_ite_zero]
  simp

end Count

end StateSum
