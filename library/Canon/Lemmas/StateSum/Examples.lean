/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.StateSum.SphericalTrace
import Canon.TensorCat.SemisimpleSpherical
import Canon.Lemmas.StateSum.Bridge
import Canon.Lemmas.StateSum.StellarSphere
import Canon.Lemmas.SimplicialComplex.Examples
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.SphericalExamples
import Mathlib.Algebra.BigOperators.Fin

/-!
# Values of state sums on small complexes

The state sum of a spherical category on a complex with ordered simplices is a weighted sum, over
the labellings of the edges, of the simplicial invariants of the state sum model of the
category.  This file computes that sum in the cases that can be done by hand.

* `StateSum.labelSum`: the weighted sum over the labellings, for any state sum model.
* `StateSum.labelSum_of_isEmpty_ordEdge`: on a complex without edges it is `1`.
* `StateSum.labelSum_familyModel`: on an oriented singular manifold it is the state sum
  `StateSum.combSum` of the scalar weights of the label model of the category.
* `StateSum.labelSum_familyModel_comp`: it does not change when the family of objects is
  reindexed along a bijection.
* `StateSum.labelSum_unit_family`: for the family that consists of the unit object alone it is
  `1` on every oriented singular manifold.
* `StateSum.combSum_sphere`: the state sum of a finite abelian group `G` on the boundary of the
  4-simplex, a triangulated 3-sphere, is `|G| ^ 4`.
* `TensorCat.Pointed.labelModel`, `TensorCat.Pointed.labelSum_sphere`,
  `TensorCat.Pointed.labelSum_stellarSphere`: the label model of the pointed category of an
  abelian group with the pivotal structure of a character, and its weighted sums on the
  boundary of the 4-simplex and on a second triangulation of the 3-sphere.
* `TensorCat.Pointed.isAdditiveSpherical_pivotalOfCharacter`: for a character with values `±1`
  the pointed category is an additive spherical category.
-/

open CategoryTheory MonoidalCategory TensorNetwork PreAbstractSimplicialComplex

universe u v w u₁ v₁

namespace StateSum

section General

variable {k : Type u} [Field k] {I : Type v} {V : Type*} [LT V] [DecidableEq V]
  {K : PreAbstractSimplicialComplex V} [K.IsOrdered]

/-- A complex whose faces have at most one vertex has no ordered edge. -/
theorem isEmpty_ordEdge_of_card_le_one (h : ∀ s ∈ K.faces, s.card ≤ 1) : IsEmpty K.OrdEdge :=
  ⟨fun e => by
    have h1 := h _ e.2.2
    rw [Finset.card_pair (IsOrdered.ne_of_lt e.2.2 (by simp) e.2.1)] at h1
    omega⟩

omit [K.IsOrdered] in
/-- A complex without ordered triangles has no ordered tetrahedron. -/
theorem isEmpty_ordTetrahedron_of_isEmpty_ordTriangle [IsEmpty K.OrdTriangle] :
    IsEmpty K.OrdTetrahedron :=
  ⟨fun σ => isEmptyElim σ.face0⟩

/-- On an oriented singular manifold without triangles the simplicial invariant of every state
sum model is `1`: there is one state and no tetrahedron. -/
theorem simplicialInvariant_of_isEmpty_ordTriangle [IsEmpty K.OrdTriangle]
    (M : Model.{u, v, w} k I) {P : Set (Fin 4 → V)} (hK : K.IsSingularManifold)
    (hP : K.IsOrientation P) (ℓ : K.OrdEdge → I) :
    simplicialInvariant M K P ℓ = 1 := by
  have := isEmpty_ordTetrahedron_of_isEmpty_ordTriangle (K := K)
  rw [simplicialInvariant_eq_ite, if_pos ⟨hK, hP⟩]
  unfold Model.contraction
  rw [finsum_unique, finprod_of_isEmpty]

/-- The sum over all labellings of the ordered edges of a complex of the simplicial invariant
of a state sum model, weighted by the product over the edges of a weight `d` of the labels. -/
noncomputable def labelSum (M : Model.{u, v, w} k I) (d : I → k)
    (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V)) : k :=
  ∑ᶠ ℓ : K.OrdEdge → I, simplicialInvariant M K P ℓ * ∏ᶠ e : K.OrdEdge, d (ℓ e)

/-- On an oriented singular manifold without edges the weighted sum over the labellings is
`1`. -/
theorem labelSum_of_isEmpty_ordEdge [IsEmpty K.OrdEdge] (M : Model.{u, v, w} k I) (d : I → k)
    {P : Set (Fin 4 → V)} (hK : K.IsSingularManifold) (hP : K.IsOrientation P) :
    labelSum M d K P = 1 := by
  have : IsEmpty K.OrdTriangle := ⟨fun t => isEmptyElim t.edge0⟩
  unfold labelSum
  rw [finsum_unique, simplicialInvariant_of_isEmpty_ordTriangle M hK hP, finprod_of_isEmpty,
    one_mul]

end General

section Skeleton

variable {V : Type*}

/-- Every point is a vertex of a skeleton of the simplex. -/
theorem vertices_skeleton (d : ℕ) : (skeleton V d).vertices = Set.univ :=
  Set.eq_univ_of_forall fun v => ⟨Finset.singleton_nonempty v, by simp⟩

/-- The number of vertices of a skeleton of the simplex on `Fin n` is `n`. -/
theorem ncard_vertices_skeleton_fin (n d : ℕ) : (skeleton (Fin n) d).vertices.ncard = n := by
  rw [vertices_skeleton, Set.ncard_univ, Nat.card_fin]

variable [LinearOrder V]

/-- The skeleton of dimension zero has no ordered edge. -/
theorem isEmpty_ordEdge_skeleton_zero : IsEmpty (skeleton V 0).OrdEdge :=
  isEmpty_ordEdge_of_card_le_one fun _ hs => hs.2

variable {k : Type u} [Field k] {I : Type v}

/-- On a finite set of points without edges, with its orientation, the weighted sum over the
labellings is `1`. -/
theorem labelSum_skeleton_zero [Finite V] (M : Model.{u, v, w} k I) (d : I → k)
    {P : Set (Fin 4 → V)} (hP : (skeleton V 0).IsOrientation P) :
    labelSum M d (skeleton V 0) P = 1 :=
  haveI := isEmpty_ordEdge_skeleton_zero (V := V)
  labelSum_of_isEmpty_ordEdge M d isSingularManifold_skeleton_zero hP

end Skeleton

section Bridge

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k) [∀ X Y : C, Module.Finite k (X ⟶ Y)]
  {J : Type v} {I₀ : Type w} [Fintype I₀] (S : J → C)
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  {V : Type*} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered]
  {P : Set (Fin 4 → V)}

/-- On an oriented singular manifold the weighted sum over the labellings of the simplicial
invariant of the state sum model of a category is the state sum of the scalar weights of its
label model, for any dual pairs of families of morphisms. -/
theorem labelSum_familyModel (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    (d : J → k) :
    labelSum (familyModel tr S) d K P =
      combSum d (categoryLabelModel tr S B B' hB).gp (categoryLabelModel tr S B B' hB).gn K P := by
  unfold labelSum combSum
  refine finsum_congr fun ℓ => ?_
  rw [simplicialInvariant_familyModel tr S B B' hB hK hP ℓ]

end Bridge

section Reindex

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k) [∀ X Y : C, Module.Finite k (X ⟶ Y)]
  {J : Type v} {J' : Type w} (S : J → C) (e : J' ≃ J)
  {V : Type*} [LT V] [DecidableEq V] (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))

/-- The weighted sum over the labellings does not change when the family of objects is
reindexed along a bijection. -/
theorem labelSum_familyModel_comp (d : J → k) :
    labelSum (familyModel tr (S ∘ e)) (d ∘ e) K P = labelSum (familyModel tr S) d K P := by
  unfold labelSum
  rw [← finsum_comp_equiv ((Equiv.refl K.OrdEdge).arrowCongr e)]
  rfl

end Reindex

section UnitObject

variable (k : Type u) [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

/-- The unit object of an additive spherical category is simple. -/
theorem isSimpleObject_unit : IsSimpleObject k (𝟙_ C) :=
  IsAdditiveSpherical.algebraMap_bijective

end UnitObject

section UnitFamily

variable (k : Type u) [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))

include hunit

/-- The trace form of the unit object sends an endomorphism to its scalar. -/
theorem scalarTraceForm_unit_apply (w : 𝟙_ C ⟶ 𝟙_ C) :
    scalarTraceForm k (𝟙_ C) w = TensorCat.endScalar k w := by
  unfold scalarTraceForm
  rw [dif_pos hunit]
  change TensorCat.endScalar k (PivotalCategoryB.leftTrace w) = _
  rw [PivotalCategoryB.leftTrace_unit, PivotalCategoryB.dim_unit, Category.id_comp]

/-- The unitor of the unit object and its inverse form a dual pair for the trace pairing of
the morphisms from the unit object to its tensor square. -/
theorem isDualPair_unitor :
    IsDualPair (tracePairing (scalarTraceForm k) (𝟙_ C) (𝟙_ C ⊗ 𝟙_ C))
      (fun _ : Unit => (λ_ (𝟙_ C)).inv) (fun _ : Unit => (λ_ (𝟙_ C)).hom) := by
  constructor
  · intro x
    rw [Fintype.sum_unique, tracePairing_apply, scalarTraceForm_unit_apply k hunit]
    calc TensorCat.endScalar k (x ≫ (λ_ (𝟙_ C)).hom) • (λ_ (𝟙_ C)).inv
        = (TensorCat.endScalar k (x ≫ (λ_ (𝟙_ C)).hom) • 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).inv := by
          rw [Linear.smul_comp, Category.id_comp]
      _ = x := by
          rw [TensorCat.endScalar_smul_id_eq hunit, Category.assoc, Iso.hom_inv_id,
            Category.comp_id]
  · intro y
    rw [Fintype.sum_unique, tracePairing_apply, scalarTraceForm_unit_apply k hunit]
    calc TensorCat.endScalar k ((λ_ (𝟙_ C)).inv ≫ y) • (λ_ (𝟙_ C)).hom
        = (λ_ (𝟙_ C)).hom ≫ (TensorCat.endScalar k ((λ_ (𝟙_ C)).inv ≫ y) • 𝟙 (𝟙_ C)) := by
          rw [Linear.comp_smul, Category.comp_id]
      _ = y := by rw [TensorCat.endScalar_smul_id_eq hunit, Iso.hom_inv_id_assoc]

variable [∀ X Y : C, Module.Finite k (X ⟶ Y)] {V : Type*} [LT V] [DecidableEq V]
  {K : PreAbstractSimplicialComplex V} [K.IsOrdered] {P : Set (Fin 4 → V)}

/-- **The unit object alone.**  On every oriented singular manifold, the weighted sum over the
labellings for the family that consists of the unit object alone, with weight `1`, is `1`:
there is one labelling and one state, and every tetrahedron has weight `1`. -/
theorem labelSum_unit_family (hK : K.IsSingularManifold) (hP : K.IsOrientation P) :
    labelSum (familyModel (scalarTraceForm k) (fun _ : Unit => 𝟙_ C)) (fun _ => 1) K P = 1 := by
  have h1 : TensorCat.endScalar k (𝟙 (𝟙_ C)) = 1 :=
    TensorCat.endScalar_id k (TensorCat.id_ne_zero_of_bijective_algebraMap hunit)
  rw [labelSum_familyModel (scalarTraceForm k) (fun _ : Unit => 𝟙_ C) _ _
    (fun _ _ _ => isDualPair_unitor k hunit) hK hP]
  unfold combSum
  rw [finsum_unique, finsum_unique, finprod_one, mul_one]
  refine finprod_eq_one_of_forall_eq_one fun σ => ?_
  unfold tetScalar
  split_ifs
  · change scalarTraceForm k (𝟙_ C) ((λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).inv ≫
      (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) = 1
    rw [scalarTraceForm_unit_apply k hunit, ← h1]
    congr 1
    monoidal
  · change scalarTraceForm k (𝟙_ C) ((λ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫
      (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom) = 1
    rw [scalarTraceForm_unit_apply k hunit, ← h1]
    congr 1
    monoidal

end UnitFamily

section Sphere

/-- The ordered edge `(x, y)` of the boundary of the 4-simplex. -/
def sphereEdge (x y : Fin 5) (h : x < y) : (skeleton (Fin 5) 3).OrdEdge :=
  ⟨(x, y), h, Finset.insert_nonempty _ _, Finset.card_le_two.trans (by norm_num)⟩

/-- The ordered tetrahedron of the boundary of the 4-simplex opposite to the vertex `m`. -/
def sphereTet (m : Fin 5) : (skeleton (Fin 5) 3).OrdTetrahedron :=
  ⟨(m.succAbove 0, m.succAbove 1, m.succAbove 2, m.succAbove 3),
    Fin.strictMono_succAbove m (by decide), Fin.strictMono_succAbove m (by decide),
    Fin.strictMono_succAbove m (by decide), Finset.insert_nonempty _ _, Finset.card_le_four⟩

/-- The ordered tetrahedra of the boundary of the 4-simplex are the five tetrahedra opposite to
a vertex. -/
theorem sphereTet_bijective : Function.Bijective sphereTet := by
  constructor
  · intro m m' h
    have key : ∀ m m' : Fin 5, (m.succAbove 0, m.succAbove 1, m.succAbove 2, m.succAbove 3) =
        (m'.succAbove 0, m'.succAbove 1, m'.succAbove 2, m'.succAbove 3) → m = m' := by
      decide
    exact key m m' (congrArg Subtype.val h)
  · intro σ
    obtain ⟨⟨a, b, c, d⟩, hab, hbc, hcd, -⟩ := σ
    have key : ∀ a b c d : Fin 5, a < b → b < c → c < d →
        ∃ m : Fin 5, (m.succAbove 0, m.succAbove 1, m.succAbove 2, m.succAbove 3) =
          (a, b, c, d) := by
      decide
    obtain ⟨m, hm⟩ := key a b c d hab hbc hcd
    exact ⟨m, Subtype.ext hm⟩

/-- The ordering of the tetrahedron opposite to the vertex `m` is positive for the standard
orientation exactly when `m` is even. -/
theorem sphereTet_toFun_mem (m : Fin 5) :
    (sphereTet m).toFun ∈ simplexBoundaryOrientation 4 ↔ Even (m : ℕ) := by
  have h : (sphereTet m).toFun = m.succAbove := by
    funext i
    fin_cases i <;> rfl
  rw [h, succAbove_mem_simplexBoundaryOrientation]

/-- A product over the ordered tetrahedra of the boundary of the 4-simplex has five factors. -/
theorem finprod_sphereTet {M : Type*} [CommMonoid M]
    (f : (skeleton (Fin 5) 3).OrdTetrahedron → M) :
    ∏ᶠ σ, f σ = f (sphereTet 0) * f (sphereTet 1) * f (sphereTet 2) * f (sphereTet 3) *
      f (sphereTet 4) := by
  rw [← finprod_comp sphereTet sphereTet_bijective, finprod_eq_prod_of_fintype,
    Fin.prod_univ_five]

/-- A product over the ordered edges of the boundary of the 4-simplex is a product over the
pairs `x < y` of vertices. -/
theorem finprod_sphereEdge {M : Type*} [CommMonoid M] (f : (skeleton (Fin 5) 3).OrdEdge → M) :
    ∏ᶠ e, f e = ∏ x : Fin 5, ∏ y : Fin 5, if h : x < y then f (sphereEdge x y h) else 1 := by
  have h2 : (Set.range fun e : (skeleton (Fin 5) 3).OrdEdge => (e.1 : Fin 5 × Fin 5)) ∩
      (Function.mulSupport fun p : Fin 5 × Fin 5 =>
        if h : p.1 < p.2 then f (sphereEdge p.1 p.2 h) else 1) = Set.univ ∩
      (Function.mulSupport fun p : Fin 5 × Fin 5 =>
        if h : p.1 < p.2 then f (sphereEdge p.1 p.2 h) else 1) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_range, Function.mem_mulSupport, Set.mem_univ, true_and,
      and_iff_right_iff_imp]
    intro hp
    by_cases h : p.1 < p.2
    · exact ⟨sphereEdge p.1 p.2 h, rfl⟩
    · exact absurd (dif_neg h) hp
  calc ∏ᶠ e, f e
      = ∏ᶠ e : (skeleton (Fin 5) 3).OrdEdge, (fun p : Fin 5 × Fin 5 =>
          if h : p.1 < p.2 then f (sphereEdge p.1 p.2 h) else 1) e.1 :=
        finprod_congr fun e => by
          change f e = if h : e.1.1 < e.1.2 then f (sphereEdge e.1.1 e.1.2 h) else 1
          rw [dif_pos e.2.1]
          rfl
    _ = ∏ᶠ p ∈ Set.range fun e : (skeleton (Fin 5) 3).OrdEdge => (e.1 : Fin 5 × Fin 5),
          if h : p.1 < p.2 then f (sphereEdge p.1 p.2 h) else 1 :=
        (finprod_mem_range (f := fun p : Fin 5 × Fin 5 =>
            if h : p.1 < p.2 then f (sphereEdge p.1 p.2 h) else 1)
          (g := fun e : (skeleton (Fin 5) 3).OrdEdge => (e.1 : Fin 5 × Fin 5))
          Subtype.val_injective).symm
    _ = ∏ᶠ p ∈ (Set.univ : Set (Fin 5 × Fin 5)),
          if h : p.1 < p.2 then f (sphereEdge p.1 p.2 h) else 1 :=
        finprod_mem_inter_mulSupport_eq _ _ _ h2
    _ = ∏ p : Fin 5 × Fin 5, if h : p.1 < p.2 then f (sphereEdge p.1 p.2 h) else 1 := by
        rw [finprod_mem_univ, finprod_eq_prod_of_fintype]
    _ = _ := Fintype.prod_prod_type _

variable {G : Type*} [AddCommGroup G]

/-- The label that a labelling of the boundary of the 4-simplex puts on the edge `(x, y)`, and
zero when `x < y` fails. -/
def edgeLabel (ℓ : (skeleton (Fin 5) 3).OrdEdge → G) (x y : Fin 5) : G :=
  if h : x < y then ℓ (sphereEdge x y h) else 0

/-- For `x < y` the label of the edge `(x, y)` is the value of the labelling on it. -/
theorem edgeLabel_of_lt (ℓ : (skeleton (Fin 5) 3).OrdEdge → G) {x y : Fin 5} (h : x < y) :
    edgeLabel ℓ x y = ℓ (sphereEdge x y h) :=
  dif_pos h

/-- The value of a labelling on an ordered edge is the label of the pair of its endpoints. -/
theorem apply_eq_edgeLabel (ℓ : (skeleton (Fin 5) 3).OrdEdge → G)
    (e : (skeleton (Fin 5) 3).OrdEdge) : ℓ e = edgeLabel ℓ e.1.1 e.1.2 :=
  (edgeLabel_of_lt ℓ e.2.1).symm

variable {k : Type*} [Field k]

omit [Field k] in
open Classical in
/-- The scalar weight of the tetrahedron of the boundary of the 4-simplex opposite to the
vertex `m`, for the standard orientation. -/
theorem tetScalar_sphereTet (gp gn : TetWeights k G Unit)
    (ℓ : (skeleton (Fin 5) 3).OrdEdge → G) (s : (skeleton (Fin 5) 3).OrdTriangle → Unit)
    (m : Fin 5) :
    tetScalar gp gn (simplexBoundaryOrientation 4) ℓ s (sphereTet m) =
      (if (sphereTet m).toFun ∈ simplexBoundaryOrientation 4 then gp else gn)
        (edgeLabel ℓ (m.succAbove 0) (m.succAbove 1)) (edgeLabel ℓ (m.succAbove 0) (m.succAbove 2))
        (edgeLabel ℓ (m.succAbove 1) (m.succAbove 2)) (edgeLabel ℓ (m.succAbove 2) (m.succAbove 3))
        (edgeLabel ℓ (m.succAbove 1) (m.succAbove 3)) (edgeLabel ℓ (m.succAbove 0) (m.succAbove 3))
        () () () () := by
  unfold tetScalar
  simp only [apply_eq_edgeLabel ℓ]
  rfl

open Classical in
/-- The product of the scalar weights of the five tetrahedra of the boundary of the 4-simplex,
for the standard orientation. -/
theorem finprod_tetScalar_sphere (gp gn : TetWeights k G Unit)
    (ℓ : (skeleton (Fin 5) 3).OrdEdge → G) (s : (skeleton (Fin 5) 3).OrdTriangle → Unit) :
    ∏ᶠ σ, tetScalar gp gn (simplexBoundaryOrientation 4) ℓ s σ =
      gp (edgeLabel ℓ 1 2) (edgeLabel ℓ 1 3) (edgeLabel ℓ 2 3) (edgeLabel ℓ 3 4) (edgeLabel ℓ 2 4)
          (edgeLabel ℓ 1 4) () () () () *
        gn (edgeLabel ℓ 0 2) (edgeLabel ℓ 0 3) (edgeLabel ℓ 2 3) (edgeLabel ℓ 3 4)
          (edgeLabel ℓ 2 4) (edgeLabel ℓ 0 4) () () () () *
        gp (edgeLabel ℓ 0 1) (edgeLabel ℓ 0 3) (edgeLabel ℓ 1 3) (edgeLabel ℓ 3 4)
          (edgeLabel ℓ 1 4) (edgeLabel ℓ 0 4) () () () () *
        gn (edgeLabel ℓ 0 1) (edgeLabel ℓ 0 2) (edgeLabel ℓ 1 2) (edgeLabel ℓ 2 4)
          (edgeLabel ℓ 1 4) (edgeLabel ℓ 0 4) () () () () *
        gp (edgeLabel ℓ 0 1) (edgeLabel ℓ 0 2) (edgeLabel ℓ 1 2) (edgeLabel ℓ 2 3)
          (edgeLabel ℓ 1 3) (edgeLabel ℓ 0 3) () () () () := by
  rw [finprod_sphereTet]
  simp only [tetScalar_sphereTet]
  rw [if_pos ((sphereTet_toFun_mem 0).2 (by decide)),
    if_neg (fun h => absurd ((sphereTet_toFun_mem 1).1 h) (by decide)),
    if_pos ((sphereTet_toFun_mem 2).2 (by decide)),
    if_neg (fun h => absurd ((sphereTet_toFun_mem 3).1 h) (by decide)),
    if_pos ((sphereTet_toFun_mem 4).2 (by decide))]
  rfl

/-- The product of the weights of the labels of the ten edges of the boundary of the
4-simplex. -/
theorem finprod_edge_sphere {M : Type*} [CommMonoid M] (d : G → M)
    (ℓ : (skeleton (Fin 5) 3).OrdEdge → G) :
    ∏ᶠ e, d (ℓ e) =
      d (edgeLabel ℓ 0 1) * d (edgeLabel ℓ 0 2) * d (edgeLabel ℓ 0 3) * d (edgeLabel ℓ 0 4) *
        d (edgeLabel ℓ 1 2) * d (edgeLabel ℓ 1 3) * d (edgeLabel ℓ 1 4) * d (edgeLabel ℓ 2 3) *
        d (edgeLabel ℓ 2 4) * d (edgeLabel ℓ 3 4) := by
  rw [finprod_sphereEdge]
  simp [Fin.prod_univ_five, edgeLabel, mul_assoc]

/-- The labelling of the edges of the boundary of the 4-simplex by the differences of a function
on the vertices that vanishes at the vertex `0` and is `c` on the other four. -/
def coboundaryLabel (c : Fin 4 → G) : (skeleton (Fin 5) 3).OrdEdge → G :=
  fun e => (Fin.cons 0 c : Fin 5 → G) e.1.2 - (Fin.cons 0 c : Fin 5 → G) e.1.1

/-- The labelling by differences puts the difference of the two values on the edge `(x, y)`. -/
theorem edgeLabel_coboundaryLabel (c : Fin 4 → G) {x y : Fin 5} (h : x < y) :
    edgeLabel (coboundaryLabel c) x y =
      (Fin.cons 0 c : Fin 5 → G) y - (Fin.cons 0 c : Fin 5 → G) x :=
  edgeLabel_of_lt _ h

/-- Distinct functions have distinct labellings by differences. -/
theorem coboundaryLabel_injective : Function.Injective (coboundaryLabel (G := G)) := by
  intro c c' h
  funext i
  have h1 := congrFun h (sphereEdge 0 i.succ (Fin.succ_pos i))
  simpa [coboundaryLabel, sphereEdge] using h1

/-- A labelling of the edges of the boundary of the 4-simplex that satisfies the cocycle
condition on the triangles through the vertex `0` is a labelling by differences. -/
theorem exists_coboundaryLabel_eq (ℓ : (skeleton (Fin 5) 3).OrdEdge → G)
    (h : ∀ x y : Fin 5, 0 < x → x < y →
      edgeLabel ℓ 0 y = edgeLabel ℓ x y + edgeLabel ℓ 0 x) :
    ∃ c, coboundaryLabel c = ℓ := by
  refine ⟨fun i => edgeLabel ℓ 0 i.succ, funext fun e => ?_⟩
  rw [apply_eq_edgeLabel ℓ e]
  have hxy : e.1.1 < e.1.2 := e.2.1
  change (Fin.cons 0 (fun i => edgeLabel ℓ 0 i.succ) : Fin 5 → G) e.1.2 -
    (Fin.cons 0 (fun i => edgeLabel ℓ 0 i.succ) : Fin 5 → G) e.1.1 = edgeLabel ℓ e.1.1 e.1.2
  generalize e.1.1 = x at hxy ⊢
  generalize e.1.2 = y at hxy ⊢
  have hy : y ≠ 0 := fun h0 => absurd (h0 ▸ hxy) (Fin.not_lt_zero x)
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hy
  induction x using Fin.cases with
  | zero => simp
  | succ i =>
    simp only [Fin.cons_succ]
    rw [h i.succ j.succ (Fin.succ_pos i) hxy]
    abel

open Classical in
/-- **The state sum of a finite abelian group on the 3-sphere.**  For scalar weights that vanish
unless the labels of every triangle satisfy the cocycle condition, and are otherwise given by a
character `κ` with values `±1` as for the pointed category of a finite abelian group `G`, the
state sum of the boundary of the 4-simplex is `|G| ^ 4`: the labellings that contribute are
the differences of the functions on the vertices that vanish at one vertex, and each
contributes `1`. -/
theorem combSum_sphere [Finite G] (κ : G → k) (hκ : ∀ u v, κ (u + v) = κ u * κ v)
    (hκ2 : ∀ u, κ u * κ u = 1) (d : G → k) (gp gn : TetWeights k G Unit) (hd : ∀ g, d g = κ g)
    (hgp : ∀ a b c d' e f i0 i1 i2 i3, gp a b c d' e f i0 i1 i2 i3 =
      if f = d' + b ∧ b = c + a ∧ d' + c = e ∧ e + a = f then κ e else 0)
    (hgn : ∀ a b c d' e f i0 i1 i2 i3, gn a b c d' e f i0 i1 i2 i3 =
      if e = d' + c ∧ f = e + a ∧ d' + b = f ∧ c + a = b then κ b else 0) :
    combSum d gp gn (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4) =
      (Nat.card G : k) ^ 4 := by
  have := Fintype.ofFinite G
  have hsub : ∀ u v, κ (u - v) = κ u * κ v := fun u v =>
    calc κ (u - v) = κ (u - v) * (κ v * κ v) := by rw [hκ2, mul_one]
      _ = κ (u - v + v) * κ v := by rw [hκ, mul_assoc]
      _ = κ u * κ v := by rw [sub_add_cancel]
  unfold combSum
  simp only [finsum_unique, finprod_tetScalar_sphere, finprod_edge_sphere]
  have hsupp : ∀ ℓ : (skeleton (Fin 5) 3).OrdEdge → G,
      gp (edgeLabel ℓ 1 2) (edgeLabel ℓ 1 3) (edgeLabel ℓ 2 3) (edgeLabel ℓ 3 4) (edgeLabel ℓ 2 4)
          (edgeLabel ℓ 1 4) () () () () *
        gn (edgeLabel ℓ 0 2) (edgeLabel ℓ 0 3) (edgeLabel ℓ 2 3) (edgeLabel ℓ 3 4)
          (edgeLabel ℓ 2 4) (edgeLabel ℓ 0 4) () () () () *
        gp (edgeLabel ℓ 0 1) (edgeLabel ℓ 0 3) (edgeLabel ℓ 1 3) (edgeLabel ℓ 3 4)
          (edgeLabel ℓ 1 4) (edgeLabel ℓ 0 4) () () () () *
        gn (edgeLabel ℓ 0 1) (edgeLabel ℓ 0 2) (edgeLabel ℓ 1 2) (edgeLabel ℓ 2 4)
          (edgeLabel ℓ 1 4) (edgeLabel ℓ 0 4) () () () () *
        gp (edgeLabel ℓ 0 1) (edgeLabel ℓ 0 2) (edgeLabel ℓ 1 2) (edgeLabel ℓ 2 3)
          (edgeLabel ℓ 1 3) (edgeLabel ℓ 0 3) () () () () *
        (d (edgeLabel ℓ 0 1) * d (edgeLabel ℓ 0 2) * d (edgeLabel ℓ 0 3) * d (edgeLabel ℓ 0 4) *
          d (edgeLabel ℓ 1 2) * d (edgeLabel ℓ 1 3) * d (edgeLabel ℓ 1 4) * d (edgeLabel ℓ 2 3) *
          d (edgeLabel ℓ 2 4) * d (edgeLabel ℓ 3 4)) ≠ 0 → ℓ ∈ Set.range coboundaryLabel := by
    intro ℓ hne
    simp only [mul_ne_zero_iff] at hne
    obtain ⟨⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩, -⟩ := hne
    rw [hgn] at h1 h3
    rw [hgp] at h2 h4
    have c1 := of_not_not fun hc => h1 (if_neg hc)
    have c2 := of_not_not fun hc => h2 (if_neg hc)
    have c3 := of_not_not fun hc => h3 (if_neg hc)
    have c4 := of_not_not fun hc => h4 (if_neg hc)
    refine exists_coboundaryLabel_eq ℓ fun x y hx hxy => ?_
    fin_cases x <;> fin_cases y <;>
      first
      | exact absurd hx (by decide)
      | exact absurd hxy (by decide)
      | exact c4.2.1
      | exact c2.2.1
      | exact c3.2.1
      | exact c4.1
      | exact c1.2.1
      | exact c2.1
  have hval : ∀ c : Fin 4 → G,
      gp (edgeLabel (coboundaryLabel c) 1 2) (edgeLabel (coboundaryLabel c) 1 3)
          (edgeLabel (coboundaryLabel c) 2 3) (edgeLabel (coboundaryLabel c) 3 4)
          (edgeLabel (coboundaryLabel c) 2 4) (edgeLabel (coboundaryLabel c) 1 4) () () () () *
        gn (edgeLabel (coboundaryLabel c) 0 2) (edgeLabel (coboundaryLabel c) 0 3)
          (edgeLabel (coboundaryLabel c) 2 3) (edgeLabel (coboundaryLabel c) 3 4)
          (edgeLabel (coboundaryLabel c) 2 4) (edgeLabel (coboundaryLabel c) 0 4) () () () () *
        gp (edgeLabel (coboundaryLabel c) 0 1) (edgeLabel (coboundaryLabel c) 0 3)
          (edgeLabel (coboundaryLabel c) 1 3) (edgeLabel (coboundaryLabel c) 3 4)
          (edgeLabel (coboundaryLabel c) 1 4) (edgeLabel (coboundaryLabel c) 0 4) () () () () *
        gn (edgeLabel (coboundaryLabel c) 0 1) (edgeLabel (coboundaryLabel c) 0 2)
          (edgeLabel (coboundaryLabel c) 1 2) (edgeLabel (coboundaryLabel c) 2 4)
          (edgeLabel (coboundaryLabel c) 1 4) (edgeLabel (coboundaryLabel c) 0 4) () () () () *
        gp (edgeLabel (coboundaryLabel c) 0 1) (edgeLabel (coboundaryLabel c) 0 2)
          (edgeLabel (coboundaryLabel c) 1 2) (edgeLabel (coboundaryLabel c) 2 3)
          (edgeLabel (coboundaryLabel c) 1 3) (edgeLabel (coboundaryLabel c) 0 3) () () () () *
        (d (edgeLabel (coboundaryLabel c) 0 1) * d (edgeLabel (coboundaryLabel c) 0 2) *
          d (edgeLabel (coboundaryLabel c) 0 3) * d (edgeLabel (coboundaryLabel c) 0 4) *
          d (edgeLabel (coboundaryLabel c) 1 2) * d (edgeLabel (coboundaryLabel c) 1 3) *
          d (edgeLabel (coboundaryLabel c) 1 4) * d (edgeLabel (coboundaryLabel c) 2 3) *
          d (edgeLabel (coboundaryLabel c) 2 4) * d (edgeLabel (coboundaryLabel c) 3 4)) = 1 := by
    intro c
    simp only [edgeLabel_coboundaryLabel c (by decide : (0 : Fin 5) < 1),
      edgeLabel_coboundaryLabel c (by decide : (0 : Fin 5) < 2),
      edgeLabel_coboundaryLabel c (by decide : (0 : Fin 5) < 3),
      edgeLabel_coboundaryLabel c (by decide : (0 : Fin 5) < 4),
      edgeLabel_coboundaryLabel c (by decide : (1 : Fin 5) < 2),
      edgeLabel_coboundaryLabel c (by decide : (1 : Fin 5) < 3),
      edgeLabel_coboundaryLabel c (by decide : (1 : Fin 5) < 4),
      edgeLabel_coboundaryLabel c (by decide : (2 : Fin 5) < 3),
      edgeLabel_coboundaryLabel c (by decide : (2 : Fin 5) < 4),
      edgeLabel_coboundaryLabel c (by decide : (3 : Fin 5) < 4)]
    generalize (Fin.cons 0 c : Fin 5 → G) = C
    simp only [hgp, hgn, hd]
    rw [if_pos ⟨by abel, by abel, by abel, by abel⟩, if_pos ⟨by abel, by abel, by abel, by abel⟩,
      if_pos ⟨by abel, by abel, by abel, by abel⟩, if_pos ⟨by abel, by abel, by abel, by abel⟩,
      if_pos ⟨by abel, by abel, by abel, by abel⟩]
    simp only [hsub]
    have h0 := hκ2 (C 0)
    have h1 := hκ2 (C 1)
    have h2 := hκ2 (C 2)
    have h3 := hκ2 (C 3)
    have h4 := hκ2 (C 4)
    generalize κ (C 0) = x0 at *
    generalize κ (C 1) = x1 at *
    generalize κ (C 2) = x2 at *
    generalize κ (C 3) = x3 at *
    generalize κ (C 4) = x4 at *
    calc _ = (x0 * x0) ^ 3 * (x1 * x1) ^ 3 * (x2 * x2) ^ 3 * (x3 * x3) ^ 3 * (x4 * x4) ^ 3 := by
          ring
      _ = 1 := by rw [h0, h1, h2, h3, h4]; norm_num
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq _ Set.univ (Set.range coboundaryLabel)
    (by
      rw [Set.univ_inter]
      exact (Set.inter_eq_right.2 fun ℓ hℓ => hsupp ℓ hℓ).symm),
    finsum_mem_range coboundaryLabel_injective]
  simp only [hval]
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.card_eq_fintype_card]

end Sphere

end StateSum

namespace TensorCat

namespace Pointed

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {c : Bicharacter G k}
  (κ : G → kˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v)

/-- The trace form of the pointed category, for the pivotal structure of the character `κ`,
sends an endomorphism `f` of an object of degree `g` to `(κ g)⁻¹ f`. -/
theorem scalarTraceForm_pivotalOfCharacter {x : Pointed c} (f : x ⟶ x) :
    @StateSum.scalarTraceForm k _ (Pointed c) _ _ _ (pivotalOfCharacter κ hκ) _ _ _ _ x f =
      ↑(κ x.deg)⁻¹ * scalar f := by
  let _ := pivotalOfCharacter (b := c) κ hκ
  unfold StateSum.scalarTraceForm
  rw [dif_pos (bijective_algebraMap_end _)]
  change endScalar k (PivotalCategoryB.leftTrace f) = _
  rw [eq_scalar_smul_id (PivotalCategoryB.leftTrace f), endScalar_smul_id k (id_ne_zero _),
    scalar_leftTrace]

open Classical in
/-- The morphism with scalar `1` from the object of degree `b` to the tensor product of the
objects of degrees `a` and `c`, when `b = a + c`, and the zero morphism otherwise. -/
noncomputable def splitHom (a b d : G) : (⟨b⟩ : Pointed c) ⟶ ⟨a⟩ ⊗ ⟨d⟩ :=
  if h : b = a + d then ofScalar 1 h else 0

open Classical in
/-- The morphism with scalar `κ b` from the tensor product of the objects of degrees `a` and
`c` to the object of degree `b`, when `a + c = b`, and the zero morphism otherwise. -/
noncomputable def fuseHom (a b d : G) : (⟨a⟩ ⊗ ⟨d⟩ : Pointed c) ⟶ ⟨b⟩ :=
  if h : a + d = b then ofScalar (κ b : k) h else 0

open Classical in
/-- The scalar of the splitting morphism is `1` when the degrees match and `0` otherwise. -/
theorem scalar_splitHom (a b d : G) :
    scalar (splitHom a b d : (⟨b⟩ : Pointed c) ⟶ ⟨a⟩ ⊗ ⟨d⟩) = if b = a + d then 1 else 0 := by
  unfold splitHom
  split_ifs <;> simp

open Classical in
/-- The scalar of the fusing morphism is `κ b` when the degrees match and `0` otherwise. -/
theorem scalar_fuseHom (a b d : G) :
    scalar (fuseHom κ a b d : (⟨a⟩ ⊗ ⟨d⟩ : Pointed c) ⟶ ⟨b⟩) =
      if a + d = b then (κ b : k) else 0 := by
  unfold fuseHom
  split_ifs <;> simp

/-- The two families of morphisms form a dual pair for the trace pairing. -/
theorem isDualPair_splitHom_fuseHom (a b d : G) :
    IsDualPair (StateSum.tracePairing
        (@StateSum.scalarTraceForm k _ (Pointed c) _ _ _ (pivotalOfCharacter κ hκ) _ _ _ _)
        (⟨b⟩ : Pointed c) (⟨a⟩ ⊗ ⟨d⟩))
      (fun _ : Unit => splitHom a b d) (fun _ : Unit => fuseHom κ a b d) := by
  classical
  constructor
  · intro x
    rw [Fintype.sum_unique]
    refine hom_ext ?_
    rw [scalar_smul, StateSum.tracePairing_apply, scalarTraceForm_pivotalOfCharacter, scalar_comp,
      scalar_splitHom, scalar_fuseHom]
    by_cases h : b = a + d
    · rw [if_pos h, if_pos h.symm]
      have hb : (κ b : k) ≠ 0 := Units.ne_zero _
      simp only [Units.val_inv_eq_inv_val, mul_one, smul_eq_mul]
      field_simp
    · rw [if_neg h, scalar_eq_zero x h]
      simp
  · intro y
    rw [Fintype.sum_unique]
    refine hom_ext ?_
    rw [scalar_smul, StateSum.tracePairing_apply, scalarTraceForm_pivotalOfCharacter, scalar_comp,
      scalar_splitHom, scalar_fuseHom]
    by_cases h : b = a + d
    · rw [if_pos h, if_pos h.symm]
      have hb : (κ b : k) ≠ 0 := Units.ne_zero _
      simp only [Units.val_inv_eq_inv_val, one_mul, smul_eq_mul]
      field_simp
    · rw [if_neg h, if_neg (Ne.symm h), scalar_eq_zero y (Ne.symm h)]
      simp

variable (c) in
/-- The label model of the pointed category with the pivotal structure of the character `κ`:
the labels are the degrees, and every triple of labels has one state. -/
noncomputable def labelModel : StateSum.LabelModel k G Unit :=
  StateSum.categoryLabelModel
    (@StateSum.scalarTraceForm k _ (Pointed c) _ _ _ (pivotalOfCharacter κ hκ) _ _ _ _)
    (fun g : G => (⟨g⟩ : Pointed c)) (fun a b d _ => splitHom a b d)
    (fun a b d _ => fuseHom κ a b d) (isDualPair_splitHom_fuseHom κ hκ)

open Classical in
/-- The weight of the positive tetrahedron: `κ e` when the four triangles satisfy the cocycle
condition, zero otherwise. -/
theorem labelModel_gp (a b d d' e f : G) (i0 i1 i2 i3 : Unit) :
    (labelModel c κ hκ).gp a b d d' e f i0 i1 i2 i3 =
      if f = d' + b ∧ b = d + a ∧ d' + d = e ∧ e + a = f then (κ e : k) else 0 := by
  change @StateSum.scalarTraceForm k _ (Pointed c) _ _ _ (pivotalOfCharacter κ hκ) _ _ _ _
    (⟨f⟩ : Pointed c) ((splitHom d' f b : (⟨f⟩ : Pointed c) ⟶ ⟨d'⟩ ⊗ ⟨b⟩) ≫
      (⟨d'⟩ : Pointed c) ◁ (splitHom d b a : (⟨b⟩ : Pointed c) ⟶ ⟨d⟩ ⊗ ⟨a⟩) ≫
      (α_ (⟨d'⟩ : Pointed c) ⟨d⟩ ⟨a⟩).inv ≫
      (fuseHom κ d' e d : (⟨d'⟩ ⊗ ⟨d⟩ : Pointed c) ⟶ ⟨e⟩) ▷ (⟨a⟩ : Pointed c) ≫
      (fuseHom κ e f a : (⟨e⟩ ⊗ ⟨a⟩ : Pointed c) ⟶ ⟨f⟩)) = _
  rw [scalarTraceForm_pivotalOfCharacter]
  simp only [scalar_comp, scalar_whiskerLeft, scalar_whiskerRight, scalar_associator_inv,
    scalar_splitHom, scalar_fuseHom]
  by_cases h : f = d' + b ∧ b = d + a ∧ d' + d = e ∧ e + a = f
  · obtain ⟨h1, h2, h3, h4⟩ := h
    rw [if_pos h1, if_pos h2, if_pos h3, if_pos h4, if_pos ⟨h1, h2, h3, h4⟩]
    have hf : (κ f : k) ≠ 0 := Units.ne_zero _
    simp only [Units.val_inv_eq_inv_val, one_mul]
    field_simp
  · rw [if_neg h]
    rw [not_and_or, not_and_or, not_and_or] at h
    rcases h with h | h | h | h <;> simp [h]

open Classical in
/-- The weight of the negative tetrahedron: `κ b` when the four triangles satisfy the cocycle
condition, zero otherwise. -/
theorem labelModel_gn (a b d d' e f : G) (i0 i1 i2 i3 : Unit) :
    (labelModel c κ hκ).gn a b d d' e f i0 i1 i2 i3 =
      if e = d' + d ∧ f = e + a ∧ d' + b = f ∧ d + a = b then (κ b : k) else 0 := by
  change @StateSum.scalarTraceForm k _ (Pointed c) _ _ _ (pivotalOfCharacter κ hκ) _ _ _ _
    (⟨f⟩ : Pointed c) ((splitHom e f a : (⟨f⟩ : Pointed c) ⟶ ⟨e⟩ ⊗ ⟨a⟩) ≫
      (splitHom d' e d : (⟨e⟩ : Pointed c) ⟶ ⟨d'⟩ ⊗ ⟨d⟩) ▷ (⟨a⟩ : Pointed c) ≫
      (α_ (⟨d'⟩ : Pointed c) ⟨d⟩ ⟨a⟩).hom ≫
      (⟨d'⟩ : Pointed c) ◁ (fuseHom κ d b a : (⟨d⟩ ⊗ ⟨a⟩ : Pointed c) ⟶ ⟨b⟩) ≫
      (fuseHom κ d' f b : (⟨d'⟩ ⊗ ⟨b⟩ : Pointed c) ⟶ ⟨f⟩)) = _
  rw [scalarTraceForm_pivotalOfCharacter]
  simp only [scalar_comp, scalar_whiskerLeft, scalar_whiskerRight, scalar_associator_hom,
    scalar_splitHom, scalar_fuseHom]
  by_cases h : e = d' + d ∧ f = e + a ∧ d' + b = f ∧ d + a = b
  · obtain ⟨h1, h2, h3, h4⟩ := h
    rw [if_pos h1, if_pos h2, if_pos h3, if_pos h4, if_pos ⟨h1, h2, h3, h4⟩]
    have hf : (κ f : k) ≠ 0 := Units.ne_zero _
    simp only [Units.val_inv_eq_inv_val, one_mul]
    field_simp
  · rw [if_neg h]
    rw [not_and_or, not_and_or, not_and_or] at h
    rcases h with h | h | h | h <;> simp [h]

/-- The pointed category with the pivotal structure of a character with values `±1` is an
additive spherical category. -/
theorem isAdditiveSpherical_pivotalOfCharacter (h2 : ∀ g, κ g * κ g = 1) :
    @IsAdditiveSpherical k _ (Pointed c) _ _ _ (pivotalOfCharacter κ hκ) _ _ _ _ :=
  @IsAdditiveSpherical.mk k _ (Pointed c) _ _ _ (pivotalOfCharacter κ hκ) _ _ _ _
    (isSpherical_pivotalOfCharacter κ hκ h2) (bijective_algebraMap_end _) finite_hom

section Values

attribute [local instance] finite_hom

/-- For a character with values `±1` the dimension of the object of degree `g` is `κ g`. -/
theorem scalarDim_of_mul_self_eq_one (h2 : ∀ g, κ g * κ g = 1) (x : Pointed c) :
    letI := pivotalOfCharacter (b := c) κ hκ
    PivotalCategoryB.scalarDim k x = (κ x.deg : k) := by
  rw [scalarDim_pivotalOfCharacter, inv_eq_of_mul_eq_one_left (h2 x.deg)]

/-- For a character with values `±1` the dimension of the pointed category of a finite abelian
group, computed from the objects of all degrees, is the order of the group. -/
theorem categoryDim_of_mul_self_eq_one [Finite G] (h2 : ∀ g, κ g * κ g = 1) :
    letI := pivotalOfCharacter (b := c) κ hκ
    PivotalCategoryB.categoryDim k (fun g : G => (⟨g⟩ : Pointed c)) = (Nat.card G : k) := by
  have := Fintype.ofFinite G
  unfold PivotalCategoryB.categoryDim
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  have h1 : ∀ g : G, @PivotalCategoryB.scalarDim _ _ _ _ k _ _ _ (pivotalOfCharacter κ hκ)
      (⟨g⟩ : Pointed c) ^ 2 = 1 := fun g => by
    rw [scalarDim_of_mul_self_eq_one κ hκ h2, sq, ← Units.val_mul, h2, Units.val_one]
  rw [Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]

/-- **The 3-sphere.**  For the pointed category of a finite abelian group `G` with the pivotal
structure of a character with values `±1`, labelled by the objects of all degrees, the weighted
sum over the labellings of the boundary of the 4-simplex is `|G| ^ 4`. -/
theorem labelSum_sphere [Finite G] (h2 : ∀ g, κ g * κ g = 1) :
    letI := pivotalOfCharacter (b := c) κ hκ
    StateSum.labelSum
        (StateSum.familyModel (StateSum.scalarTraceForm k) (fun g : G => (⟨g⟩ : Pointed c)))
        (fun g => PivotalCategoryB.scalarDim k (⟨g⟩ : Pointed c)) (skeleton (Fin 5) 3)
        (simplexBoundaryOrientation 4) = (Nat.card G : k) ^ 4 := by
  let _ := pivotalOfCharacter (b := c) κ hκ
  rw [StateSum.labelSum_familyModel (StateSum.scalarTraceForm k)
    (fun g : G => (⟨g⟩ : Pointed c)) _ _ (isDualPair_splitHom_fuseHom κ hκ)
    (isSingularManifold_skeleton (by simp)) isOrientation_skeleton]
  exact StateSum.combSum_sphere (fun g => (κ g : k))
    (fun u v => by rw [hκ, Units.val_mul]) (fun u => by rw [← Units.val_mul, h2, Units.val_one])
    _ _ _ (fun g => scalarDim_of_mul_self_eq_one κ hκ h2 ⟨g⟩)
    (fun a b d d' e f i0 i1 i2 i3 => labelModel_gp κ hκ a b d d' e f i0 i1 i2 i3)
    (fun a b d d' e f i0 i1 i2 i3 => labelModel_gn κ hκ a b d d' e f i0 i1 i2 i3)

/-- **A second triangulation of the 3-sphere.**  For the pointed category of a finite abelian
group `G` with the pivotal structure of a character `κ` with values `±1`, labelled by the
objects of all degrees, the sum over the labellings of the subdivided 3-sphere, weighted by a
character `δ` with values `±1` on the edges, is `|G| ^ 2 * (∑ g, κ g * δ g) ^ 3`. -/
theorem labelSum_stellarSphere [Finite G] (h2 : ∀ g, κ g * κ g = 1) (δ : G → k)
    (hδ : ∀ u v, δ (u + v) = δ u * δ v) (hδ2 : ∀ u, δ u * δ u = 1) :
    letI := pivotalOfCharacter (b := c) κ hκ
    StateSum.labelSum
        (StateSum.familyModel (StateSum.scalarTraceForm k) (fun g : G => (⟨g⟩ : Pointed c)))
        δ stellarSphere stellarSphereOrientation =
      (Nat.card G : k) ^ 2 * (∑ᶠ g, (κ g : k) * δ g) ^ 3 := by
  let _ := pivotalOfCharacter (b := c) κ hκ
  rw [StateSum.labelSum_familyModel (StateSum.scalarTraceForm k)
    (fun g : G => (⟨g⟩ : Pointed c)) _ _ (isDualPair_splitHom_fuseHom κ hκ)
    isSingularManifold_stellarSphere isOrientation_stellarSphere]
  exact StateSum.combSum_stellarSphere (fun g => (κ g : k)) δ
    (fun u v => by rw [hκ, Units.val_mul]) (fun u => by rw [← Units.val_mul, h2, Units.val_one])
    hδ hδ2 _ _
    (fun a b d d' e f i0 i1 i2 i3 => labelModel_gp κ hκ a b d d' e f i0 i1 i2 i3)
    (fun a b d d' e f i0 i1 i2 i3 => labelModel_gn κ hκ a b d d' e f i0 i1 i2 i3)

variable (c) in
/-- Every object of the pointed category is simple: the simple objects are the objects of the
degrees `g`. -/
def equivSimpleObjects : G ≃ (Set.univ : Set {X : Pointed c // IsSimpleObject k X}) where
  toFun g := ⟨⟨⟨g⟩, bijective_algebraMap_end _⟩, trivial⟩
  invFun a := a.1.1.deg
  left_inv _ := rfl
  right_inv _ := rfl

/-- For a character with values `±1` the dimension of the pointed category of a finite abelian
group, computed from the set of all its simple objects, is the order of the group. -/
theorem categoryDim_simpleObjects [Finite G] (h2 : ∀ g, κ g * κ g = 1) :
    letI := pivotalOfCharacter (b := c) κ hκ
    PivotalCategoryB.categoryDim k
      (fun a : (Set.univ : Set {X : Pointed c // IsSimpleObject k X}) => (a.1.1 : Pointed c)) =
        (Nat.card G : k) := by
  let _ := pivotalOfCharacter (b := c) κ hκ
  rw [← categoryDim_of_mul_self_eq_one κ hκ h2]
  exact (finsum_comp_equiv (equivSimpleObjects c)
    (f := fun a => PivotalCategoryB.scalarDim k (a.1.1 : Pointed c) ^ 2)).symm

/-- The two values `1` and `-1` of the sign character of `ℤ/2` add up to zero. -/
theorem finsum_signCharacter : ∑ᶠ g : ZMod 2, ((signCharacter g : ℚˣ) : ℚ) * 1 = 0 := by
  rw [finsum_eq_sum_of_fintype]
  change ∑ g : Fin 2, ((signCharacter g : ℚˣ) : ℚ) * 1 = 0
  rw [Fin.sum_univ_two]
  change ((signCharacter 0 : ℚˣ) : ℚ) * 1 + ((signCharacter 1 : ℚˣ) : ℚ) * 1 = 0
  rw [signCharacter_zero, signCharacter_one]
  norm_num

end Values

end Pointed

end TensorCat
