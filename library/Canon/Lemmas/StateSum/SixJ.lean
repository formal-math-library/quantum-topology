/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.DefectTQFT.AssociatorBlocks
import Canon.Lemmas.SimplicialComplex.PLHomeomorphic
import Canon.Lemmas.StateSum.FamilyInvariance
import Canon.Lemmas.StateSum.ModelBasis
import Canon.Lemmas.StateSum.Recoupling
import Canon.Lemmas.Triangulation.PositiveOrderings
import Canon.StateSum.ManifoldInvariant

/-!
# The state sum of the `6j`-symbols

Let `S i` be one simple object in each isomorphism class of a finite semisimple spherical category,
and fix a basis of the morphisms `S l ⟶ S i ⊗ S j` for all `i`, `j`, `l`.  Composites of two basis
vectors give two bases of the morphisms from `S l` to `S i ⊗ S j ⊗ S r`, through `S n ⊗ S r` and
through `S i ⊗ S m`.  The `6j`-symbols are the entries of the two matrices that relate them, each
divided by the dimension of the object over which the expansion runs.  The invariant of Barrett and
Westbury of a closed oriented 3-manifold is the state sum that has these symbols at the tetrahedra
of a simplicial decomposition.

## Main definitions and results

* `StateSum.sixJSum`: the state sum of given symbols, with given weights of the edges.
* `StateSum.existsUnique_sixJ`: the `6j`-symbols of a category.
* `StateSum.isSingularManifoldInvariant_iff_sixJSum`: the invariant of a complex.
* `StateSum.isManifoldInvariant_iff_sixJSum`: the invariant of a manifold.
-/

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex
open FurtherTheory.AssociatorBlocks

universe u u₁ v₁ w

noncomputable section

namespace StateSum

section Sum

variable {k : Type*} [Field k] {A : Type*} [Fintype A] {κ : A → A → A → Type*}

open Classical in
/-- The state sum `w⁻ᵛ ∑_ℓ ∏_e μ (ℓ e) ∑_φ ∏_σ W(σ; ℓ, φ)` of a complex with ordered simplices, `v`
the number of its vertices and `w = ∑ i, μ i ^ 2`.  Here `ℓ` colours the edges by `A` and `φ` the
triangles, the triangle `(012)` by `κ ℓ(12) ℓ(01) ℓ(02)`.  The symbol of a tetrahedron is taken from
`W` if its ordering belongs to `P` and from `W'` if not. -/
def sixJSum (μ : A → k) (W W' : ∀ i j r l m n : A, κ n r l → κ i j n → κ i m l → κ j r m → k)
    {V : Type*} [LinearOrder V] (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V)) : k :=
  (∑ i, μ i ^ 2)⁻¹ ^ K.vertices.ncard * ∑ᶠ ℓ : K.OrdEdge → A, (∏ᶠ e, μ (ℓ e)) *
    ∑ᶠ φ : ∀ t : K.OrdTriangle, κ (ℓ t.edge0) (ℓ t.edge2) (ℓ t.edge1), ∏ᶠ σ : K.OrdTetrahedron,
      (if σ.toFun ∈ P then W else W') (ℓ σ.face0.edge0) (ℓ σ.face0.edge2) (ℓ σ.face2.edge2)
        (ℓ σ.face2.edge1) (ℓ σ.face1.edge2) (ℓ σ.face2.edge0) (φ σ.face2) (φ σ.face0) (φ σ.face1)
        (φ σ.face3)

end Sum

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {A : Type*} [Fintype A] {S : A → C}
  {κ : A → A → A → Type*} [∀ i j l, Fintype (κ i j l)]
  (β : ∀ i j l, Module.Basis (κ i j l) k (S l ⟶ S i ⊗ S j))
  {W W' : ∀ i j r l m n : A, κ n r l → κ i j n → κ i m l → κ j r m → k}

section Coefficients

variable [∀ i j l, DecidableEq (κ i j l)] {β} (hS : IsSplittingFamily k S)
  {δ : ∀ i j l, κ i j l → (S i ⊗ S j ⟶ S l)}
  (hδ : ∀ i j l, IsTraceDual (k := k) (β i j l) (δ i j l))

include hS hδ

/-- A sum over the objects of closed diagrams with a basis vector and a member of a dual family in
the middle has one term. -/
theorem sum_dim_mul_bubble {i j n : A} {X : C} (y : κ i j n)
    (F : ∀ n', κ i j n' → (S n' ⟶ S n) →ₗ[k] (X ⟶ X)) :
    ∑ n', sphericalTrace k (S n') (𝟙 _) *
        ∑ y', sphericalTrace k X (F n' y' (β i j n' y' ≫ δ i j n y)) =
      sphericalTrace k X (F n y (𝟙 _)) := by
  rw [Fintype.sum_eq_single n, Finset.mul_sum, Fintype.sum_eq_single y]
  · obtain ⟨a, ha⟩ := hS.exists_smul_id_eq n (β i j n y ≫ δ i j n y)
    have h := hδ i j n y y
    rw [← ha, map_smul, smul_eq_mul, if_pos rfl] at h
    rw [← ha, map_smul, map_smul, smul_eq_mul, ← mul_assoc, mul_comm _ a, h, one_mul]
  · intro y' hy
    obtain ⟨a, ha⟩ := hS.exists_smul_id_eq n (β i j n y' ≫ δ i j n y)
    have h := hδ i j n y' y
    rw [← ha, map_smul, smul_eq_mul, if_neg hy] at h
    rw [← ha, map_smul, map_smul, smul_eq_mul, ← mul_assoc, mul_comm _ a, h, zero_mul]
  · intro n' hn
    simp [hS.eq_zero_of_ne hn]

/-- The coefficients of the second bracketing in the first are closed diagrams. -/
theorem posWeight_eq_sixJ (hW : ∀ i j r l m (x : κ i m l) (y : κ j r m),
    β i m l x ≫ S i ◁ β j r m y = ∑ n, sphericalTrace k (S n) (𝟙 _) • ∑ x', ∑ y',
      W i j r l m n x' y' x y • (β n r l x' ≫ β i j n y' ▷ S r ≫ (α_ _ _ _).hom))
    {i j r l m n : A} (x' : κ n r l) (y' : κ i j n) (x : κ i m l) (y : κ j r m) :
    posWeight (sphericalTrace k) (S r) (S m) (S j) (S i) (S n) (S l) (β i m l x) (β j r m y)
      (δ i j n y') (δ n r l x') = W i j r l m n x' y' x y := by
  have key := sum_dim_mul_bubble hS hδ y' fun n' y₁ =>
    { toFun g := ∑ x₁, W i j r l m n' x₁ y₁ x y • (β n' r l x₁ ≫ g ▷ S r ≫ δ n r l x')
      map_add' g g' := by simp [Finset.sum_add_distrib]
      map_smul' c g := by simp [Finset.smul_sum, smul_comm c] }
  simp only [LinearMap.coe_mk, AddHom.coe_mk, comp_whiskerRight, id_whiskerRight, map_sum,
    map_smul, smul_eq_mul, Category.id_comp, Category.assoc, hδ n r l _ x', mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at key
  rw [← key, posWeight, ← Category.assoc, hW]
  simp only [Preadditive.sum_comp, Linear.smul_comp, map_sum, map_smul, smul_eq_mul,
    Category.assoc, Iso.hom_inv_id_assoc]
  exact Finset.sum_congr rfl fun n' _ => congrArg _ Finset.sum_comm

/-- The coefficients of the first bracketing in the second are closed diagrams. -/
theorem negWeight_eq_sixJ (hW' : ∀ i j r l n (x' : κ n r l) (y' : κ i j n),
    β n r l x' ≫ β i j n y' ▷ S r ≫ (α_ _ _ _).hom =
      ∑ m, sphericalTrace k (S m) (𝟙 _) • ∑ x, ∑ y,
        W' i j r l m n x' y' x y • (β i m l x ≫ S i ◁ β j r m y))
    {i j r l m n : A} (x' : κ n r l) (y' : κ i j n) (x : κ i m l) (y : κ j r m) :
    negWeight (sphericalTrace k) (S r) (S m) (S j) (S i) (S n) (S l) (β i j n y') (β n r l x')
      (δ i m l x) (δ j r m y) = W' i j r l m n x' y' x y := by
  have key := sum_dim_mul_bubble hS hδ y fun m' y₁ =>
    { toFun g := ∑ x₁, W' i j r l m' n x' y' x₁ y₁ • (β i m' l x₁ ≫ S i ◁ g ≫ δ i m l x)
      map_add' g g' := by simp [Finset.sum_add_distrib]
      map_smul' c g := by simp [Finset.smul_sum, smul_comm c] }
  simp only [LinearMap.coe_mk, AddHom.coe_mk, whiskerLeft_comp, whiskerLeft_id, map_sum,
    map_smul, smul_eq_mul, Category.id_comp, Category.assoc, hδ i m l _ x, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at key
  have h := congrArg (fun f => sphericalTrace k (S l) (f ≫ S i ◁ δ j r m y ≫ δ i m l x))
    (hW' i j r l n x' y')
  simp only [Preadditive.sum_comp, Linear.smul_comp, map_sum, map_smul, smul_eq_mul,
    Category.assoc] at h
  rw [← key, negWeight, h]
  exact Finset.sum_congr rfl fun n' _ => congrArg _ Finset.sum_comm

end Coefficients

/-- **The `6j`-symbols of a category.**  In bases of the morphisms `S l ⟶ S i ⊗ S j` there is one
system of coefficients of the second bracketing in the first and one of the first in the second, up
to the dimensions of the objects over which the expansions run, and no other. -/
theorem existsUnique_sixJ (hC : IsNonDegenerate C) (hS : IsSplittingFamily k S) :
    (∃! W : ∀ i j r l m n : A, κ n r l → κ i j n → κ i m l → κ j r m → k,
      ∀ i j r l m (x : κ i m l) (y : κ j r m), β i m l x ≫ S i ◁ β j r m y =
        ∑ n, sphericalTrace k (S n) (𝟙 _) • ∑ x', ∑ y',
          W i j r l m n x' y' x y • (β n r l x' ≫ β i j n y' ▷ S r ≫ (α_ _ _ _).hom)) ∧
    ∃! W' : ∀ i j r l m n : A, κ n r l → κ i j n → κ i m l → κ j r m → k,
      ∀ i j r l n (x' : κ n r l) (y' : κ i j n), β n r l x' ≫ β i j n y' ▷ S r ≫ (α_ _ _ _).hom =
        ∑ m, sphericalTrace k (S m) (𝟙 _) • ∑ x, ∑ y,
          W' i j r l m n x' y' x y • (β i m l x ≫ S i ◁ β j r m y) := by
  classical
  choose δ hδ using fun i j l => exists_isTraceDual (k := k) hC (β i j l)
  have hcompl (i j : A) : ∑ n, sphericalTrace k (S n) (𝟙 _) • ∑ y, δ i j n y ≫ β i j n y = 𝟙 _ :=
    sum_tr_id_smul_sum_comp _ hS _ _ _ fun n => isDualPair (hδ i j n) hC
  refine ⟨⟨fun i j r l m n x' y' x y => posWeight (sphericalTrace k) (S r) (S m) (S j) (S i) (S n)
    (S l) (β i m l x) (β j r m y) (δ i j n y') (δ n r l x'), fun i j r l m x y => ?_,
    fun W hW => ?_⟩, fun i j r l m n x' y' x y => negWeight (sphericalTrace k) (S r) (S m) (S j)
    (S i) (S n) (S l) (β i j n y') (β n r l x') (δ i m l x) (δ j r m y), fun i j r l n x' y' => ?_,
    fun W hW => ?_⟩
  · have h := congrArg (· ≫ (α_ _ _ _).hom) (tree_eq_sum_posWeight (sphericalTrace k) Finset.univ
      (fun n => β i j n) (fun n => δ i j n) (fun n => β n r l) (fun n => δ n r l) (hcompl i j)
      (fun n _ => isDualPair (hδ n r l) hC) (β i m l x) (β j r m y))
    simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, Iso.inv_hom_id,
      Category.comp_id] at h
    exact h.trans (Finset.sum_congr rfl fun n _ => congrArg _ Finset.sum_comm)
  · funext i j r l m n x' y' x y
    exact (posWeight_eq_sixJ hS hδ hW x' y' x y).symm
  · exact (tree_eq_sum_negWeight (sphericalTrace k) Finset.univ (fun m => β i m l)
      (fun m => δ i m l) (fun m => β j r m) (fun m => δ j r m) (hcompl j r)
      (fun m _ => isDualPair (hδ i m l) hC) (β i j n y') (β n r l x')).trans
      (Finset.sum_congr rfl fun n _ => congrArg _ Finset.sum_comm)
  · funext i j r l m n x' y' x y
    exact (negWeight_eq_sixJ hS hδ hW x' y' x y).symm

omit [IsAdditiveSpherical k C] [Fintype A] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A family with one simple object in each isomorphism class, as a set. -/
theorem existsUnique_mem_range_simple (hS : ∀ i, IsSimpleObject k (S i))
    (hS' : ∀ X : C, IsSimpleObject k X → ∃! i, Nonempty (X ≅ S i)) (X : C)
    (hX : IsSimpleObject k X) : ∃! a : {X : C // IsSimpleObject k X},
      a ∈ Set.range (fun i => (⟨S i, hS i⟩ : {X : C // IsSimpleObject k X})) ∧
        Nonempty (X ≅ (a : C)) := by
  obtain ⟨i, hi, h⟩ := hS' X hX
  refine ⟨⟨S i, hS i⟩, ⟨⟨i, rfl⟩, hi⟩, ?_⟩
  rintro _ ⟨⟨j, rfl⟩, hj⟩
  exact Subtype.ext (congrArg S (h j hj))

section Symbols

variable (hW : ∀ i j r l m (x : κ i m l) (y : κ j r m), β i m l x ≫ S i ◁ β j r m y =
    ∑ n, sphericalTrace k (S n) (𝟙 _) • ∑ x', ∑ y',
      W i j r l m n x' y' x y • (β n r l x' ≫ β i j n y' ▷ S r ≫ (α_ _ _ _).hom))
  (hW' : ∀ i j r l n (x' : κ n r l) (y' : κ i j n), β n r l x' ≫ β i j n y' ▷ S r ≫
      (α_ _ _ _).hom = ∑ m, sphericalTrace k (S m) (𝟙 _) • ∑ x, ∑ y,
        W' i j r l m n x' y' x y • (β i m l x ≫ S i ◁ β j r m y))

include hW hW'

open Classical in
/-- The simplicial invariant of a complex with coloured edges, by the `6j`-symbols. -/
theorem simplicialInvariant_eq_finsum_sixJ (hC : IsNonDegenerate C) (hS : IsSplittingFamily k S)
    {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)}
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) (ℓ : K.OrdEdge → A) :
    simplicialInvariant (categoryModel k C) K P (fun e => ⟨S (ℓ e), hS.isSimpleObject (ℓ e)⟩) =
      ∑ᶠ φ : ∀ t : K.OrdTriangle, κ (ℓ t.edge0) (ℓ t.edge2) (ℓ t.edge1), ∏ᶠ σ : K.OrdTetrahedron,
        (if σ.toFun ∈ P then W else W') (ℓ σ.face0.edge0) (ℓ σ.face0.edge2) (ℓ σ.face2.edge2)
          (ℓ σ.face2.edge1) (ℓ σ.face1.edge2) (ℓ σ.face2.edge0) (φ σ.face2) (φ σ.face0) (φ σ.face1)
          (φ σ.face3) := by
  choose δ hδ using fun i j l => exists_isTraceDual (k := k) hC (β i j l)
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => IsAdditiveSpherical.finite_hom X Y
  let O (i : A) : {X : C // IsSimpleObject k X} := ⟨S i, hS.isSimpleObject i⟩
  rw [simplicialInvariant_eq_ite, if_pos ⟨hK, hP⟩]
  refine (finsum_finprod_repr_eq (H := fun a b c : A => S b ⟶ S a ⊗ S c) hK hP
    (fun a b c d e f => (categoryModel k C).pos (O a) (O b) (O c) (O d) (O e) (O f))
    (fun a b c d e f => (categoryModel k C).neg (O a) (O b) (O c) (O d) (O e) (O f)) ℓ
    (fun a b c => Module.finBasis k (S b ⟶ S a ⊗ S c)) fun a b c => β a c b).trans ?_
  refine finsum_congr fun φ => finprod_congr fun σ => ?_
  split_ifs with h
  · exact (repr_pos hC (O _) (O _) (O _) (O _) (O _) (O _) (hδ _ _ _) (hδ _ _ _) _ _ _ _).trans
      (posWeight_eq_sixJ hS hδ hW ..)
  · exact (repr_neg hC (O _) (O _) (O _) (O _) (O _) (O _) (hδ _ _ _) (hδ _ _ _) _ _ _ _).trans
      (negWeight_eq_sixJ hS hδ hW' ..)

variable (hC : IsFiniteSemisimpleSpherical k C) (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0)
  (hS : ∀ i, IsSimpleObject k (S i)) (hS' : ∀ X : C, IsSimpleObject k X → ∃! i, Nonempty (X ≅ S i))

include hC hdim hS hS'

/-- The state sum of an oriented singular manifold is the state sum of the `6j`-symbols. -/
theorem invariant_eq_sixJSum (J : Set {X : C // IsSimpleObject k X})
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)))
    {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)}
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) :
    invariant k J K P = sixJSum (fun i => sphericalTrace k (S i) (𝟙 (S i))) W W' K P := by
  have hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j := fun i j h =>
    (hS' _ (hS i)).unique ⟨Iso.refl _⟩ h
  have hall := fun X hX => (hS' X hX).exists
  have hR := existsUnique_mem_range_simple hS hS'
  have hO : Function.Injective fun i => (⟨S i, hS i⟩ : {X : C // IsSimpleObject k X}) :=
    fun i j h => hinj i j ⟨eqToIso (congrArg Subtype.val h)⟩
  rw [invariant_eq_of_orientedPLHomeomorphic hC J _ hJ hR hdim K P K P hK hP hK hP
    (IsPLInvariant.OrientedPLHomeomorphic.refl hP hK.finite_vertices.countable), invariant,
    if_pos ⟨hK, hP, hR⟩, sixJSum, IsAdditiveSpherical.categoryDim_eq_finsum hS hinj hall,
    finsum_eq_sum_of_fintype]
  simp only [← sphericalTrace_id]
  congr 1
  refine (finsum_comp_equiv (Equiv.piCongrRight fun _ : K.OrdEdge =>
    Equiv.ofInjective _ hO)).symm.trans (finsum_congr fun ℓ => ?_)
  rw [mul_comm, ← simplicialInvariant_eq_finsum_sixJ β hW hW' hC.1.2.1
    (hC.1.isSplittingFamily hS hinj hall) hK hP ℓ]
  rfl

/-- **The invariant of an oriented singular manifold is the state sum of the `6j`-symbols.** -/
theorem isSingularManifoldInvariant_iff_sixJSum {V : Type} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V)) (z : k) :
    IsSingularManifoldInvariant k C K P z ↔ K.IsSingularManifold ∧ K.IsOrientation P ∧
      sixJSum (fun i => sphericalTrace k (S i) (𝟙 (S i))) W W' K P = z := by
  constructor
  · rintro ⟨_, -, -, hK, hP, J, hJ, rfl⟩
    exact ⟨hK, hP, (invariant_eq_sixJSum β hW hW' hC hdim hS hS' J hJ hK hP).symm⟩
  · rintro ⟨hK, hP, rfl⟩
    have hR := existsUnique_mem_range_simple hS hS'
    exact ⟨inferInstance, hC, hdim, hK, hP, _, hR,
      (invariant_eq_sixJSum β hW hW' hC hdim hS hS' _ hR hK hP).symm⟩

/-- **The invariant of a closed oriented 3-manifold is the state sum of the `6j`-symbols.**  Let
`W` and `W'` be the `6j`-symbols of a finite semisimple spherical category of non-zero dimension, in
bases of the morphisms `S l ⟶ S i ⊗ S j`, where `S` has one simple object of each isomorphism class.
Then `z` is the invariant of `(M, o)` exactly when it is the one value of the state sum
`w⁻ᵛ ∑_ℓ ∏_e dim ℓ(e) ∑_φ ∏_σ W(σ; ℓ, φ)` on the simplicial decompositions of `(M, o)` with ordered
vertices. -/
theorem isManifoldInvariant_iff_sixJSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M) (z : k) :
    IsManifoldInvariant k C M o z ↔
      ∀ z' : k, (∃ (T : TriangulationB M) (oT : T.Orientation 3),
        Manifold.IsFundamentalCycle o oT.singularChain ∧
          T.complex.toPreAbstractSimplicialComplex.IsSingularManifold ∧
            sixJSum (fun i => sphericalTrace k (S i) (𝟙 (S i))) W W'
              T.complex.toPreAbstractSimplicialComplex oT.positiveOrderings = z') ↔ z' = z := by
  refine forall_congr' fun z' => iff_congr (exists₂_congr fun T oT => and_congr_right fun _ => ?_)
    Iff.rfl
  rw [isSingularManifoldInvariant_iff_sixJSum β hW hW' hC hdim hS hS']
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, oT.isOrientation_positiveOrderings h.1, h.2⟩⟩

end Symbols

end StateSum
