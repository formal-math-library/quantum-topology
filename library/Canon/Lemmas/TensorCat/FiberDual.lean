/-
The dual category of the representations of a finite group acting on vector spaces through
the fibre functor: graded vector spaces with the opposite tensor product.
-/
import Canon.Lemmas.TensorCat.GradedCopower
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.VecG
import Mathlib.LinearAlgebra.StdBasis

/-!
# The dual of `Rep(G)` with respect to the fibre functor

Let `G` be a finite group and `k` a field. The finite-dimensional representations of `G` act
on the finite-dimensional vector spaces through the fibre functor (`TensorCat.fiberAction`),
and this module category is exact (`TensorCat.isExactModuleCategory_fiber`). Its dual
category, the category of module endofunctors, is the category of `G`-graded vector spaces
with the opposite tensor product:

* `TensorCat.gradedEnd ι d`: for a finite set `ι` with degrees `d : ι → G`, the module
  endofunctor `m ↦ ⨁ (fun _ : ι => m)` on which a representation acts on the copy with index
  `i` through the element `d i`;
* `TensorCat.fiberDualFunctor k G`: the functor from graded vector spaces in the matrix model
  to the monoidal opposite of the dual category, which sends a graded basis to its
  `gradedEnd` and a degree-preserving matrix to the transformation with that matrix; it is
  linear, monoidal (`TensorCat.fiberDualMonoidal`), faithful, full and essentially surjective;
* `TensorCat.isTensorEquivalent_vecG_mop_moduleEnd_fdRep`: the resulting tensor equivalence.

Fullness: a transformation between two such endofunctors is given by a matrix, since every
vector space is a finite sum of retracts of the unit object, and the module structure at the
regular representation forces the matrix to preserve degrees. Essential surjectivity: for a
module endofunctor `F`, the module structure at the regular representation gives a complete
family of orthogonal idempotents `TensorCat.gradeProj F g` on `F 𝟙`; a basis of `F 𝟙` adapted to
it gives an isomorphism from a `gradedEnd` to `F`, which commutes with the module structures
because every representation is reached from the regular one by the orbit maps.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear Module

universe w u

section LinearAlgebra

variable {k : Type u} [Field k]

/-- A finite-dimensional vector space with a complete family of orthogonal idempotent
endomorphisms indexed by a finite type has a basis of vectors each of which lies in the image
of one of them. -/
theorem exists_basis_of_orthogonal_idempotents {G : Type w} [Fintype G] [DecidableEq G]
    {W : Type u} [AddCommGroup W] [Module k W] [Module.Finite k W] (p : G → W →ₗ[k] W)
    (hsum : ∀ x, ∑ g, p g x = x) (horth : ∀ a b x, p a (p b x) = if a = b then p a x else 0) :
    ∃ (n : ℕ) (e : Basis (Fin n) k W) (d : Fin n → G),
      ∀ i g, p g (e i) = if g = d i then e i else 0 := by
  let A : G → Submodule k W := fun g => LinearMap.range (p g)
  have hA : ∀ (g h : G) (y : A h), p g (y : W) = if g = h then (y : W) else 0 := by
    intro g h y
    obtain ⟨x, hx⟩ := y.2
    rw [← hx, horth]
    split_ifs with hgh
    · rw [hgh]
    · rfl
  let E : W ≃ₗ[k] (∀ g, A g) :=
    { toFun := fun x g => ⟨p g x, LinearMap.mem_range_self _ _⟩
      map_add' := fun x y => by
        funext g
        exact Subtype.ext (map_add (p g) x y)
      map_smul' := fun r x => by
        funext g
        exact Subtype.ext (map_smul (p g) r x)
      invFun := fun f => ∑ g, (f g : W)
      left_inv := fun x => hsum x
      right_inv := fun f => by
        funext g
        apply Subtype.ext
        change p g (∑ h, (f h : W)) = f g
        rw [map_sum]
        simp [hA] }
  let B : Basis (Σ g, Fin (finrank k (A g))) k W :=
    (Pi.basis fun g => Module.finBasis k (A g)).map E.symm
  have hB : ∀ x : Σ g, Fin (finrank k (A g)), ∀ g : G, p g (B x) = if g = x.1 then B x else 0 := by
    rintro ⟨h, a⟩ g
    have h1 : B ⟨h, a⟩ = (Module.finBasis k (A h) a : W) := by
      change E.symm ((Pi.basis fun g => Module.finBasis k (A g)) ⟨h, a⟩) = _
      rw [Pi.basis_apply]
      change ∑ g, ((Pi.single h (Module.finBasis k (A h) a) : ∀ g, A g) g : W) = _
      rw [Finset.sum_eq_single h]
      · simp
      · intro g _ hg
        simp [Pi.single_eq_of_ne hg]
      · intro hh
        exact absurd (Finset.mem_univ h) hh
    rw [h1]
    exact hA g h _
  let eqv := Fintype.equivFin (Σ g, Fin (finrank k (A g)))
  refine ⟨_, B.reindex eqv, fun i => (eqv.symm i).1, ?_⟩
  intro i g
  rw [Basis.reindex_apply]
  exact hB (eqv.symm i) g

end LinearAlgebra

section Vec

variable {k : Type u} [Field k]

/-- The morphism from the unit object to a finite-dimensional vector space that sends `1` to a
given vector. -/
noncomputable def vecHom {m : FGModuleCat.{u} k} (x : m) : 𝟙_ (FGModuleCat.{u} k) ⟶ m :=
  ObjectProperty.homMk (P := ModuleCat.isFG k) (X := 𝟙_ (FGModuleCat.{u} k)) (Y := m)
    (ModuleCat.ofHom (X := ModuleCat.of k k) (LinearMap.toSpanSingleton k m x))

/-- The morphism from a finite-dimensional vector space to the unit object given by a linear
functional. -/
noncomputable def covecHom {m : FGModuleCat.{u} k} (φ : m →ₗ[k] k) :
    m ⟶ 𝟙_ (FGModuleCat.{u} k) :=
  ObjectProperty.homMk (P := ModuleCat.isFG k) (X := m) (Y := 𝟙_ (FGModuleCat.{u} k))
    (ModuleCat.ofHom (Y := ModuleCat.of k k) φ)

/-- The morphism of a vector sends a scalar to the multiple of the vector. -/
theorem vecHom_apply {m : FGModuleCat.{u} k} (x : m) (r : k) :
    (vecHom x).hom.hom r = r • x := rfl

/-- The morphism of a linear functional is the functional. -/
theorem covecHom_apply {m : FGModuleCat.{u} k} (φ : m →ₗ[k] k) (y : m) :
    (covecHom φ).hom.hom y = φ y := rfl

/-- The linear map of a finite sum of morphisms of finite-dimensional vector spaces. -/
theorem fgModuleCat_sum_hom_apply {ι : Type w} (s : Finset ι) {V W : FGModuleCat.{u} k}
    (f : ι → (V ⟶ W)) (x : V) : (∑ i ∈ s, f i).hom.hom x = ∑ i ∈ s, (f i).hom.hom x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

/-- The inclusions of the decomposition of a finite-dimensional vector space into copies of
the unit object given by a basis. -/
noncomputable def basisIncl (m : FGModuleCat.{u} k) (a : Fin (finrank k m)) :
    𝟙_ (FGModuleCat.{u} k) ⟶ m :=
  (fgModuleCatBasisBicone m).ι a

/-- The projections of the decomposition of a finite-dimensional vector space into copies of
the unit object given by a basis. -/
noncomputable def basisProj (m : FGModuleCat.{u} k) (a : Fin (finrank k m)) :
    m ⟶ 𝟙_ (FGModuleCat.{u} k) :=
  (fgModuleCatBasisBicone m).π a

/-- Every finite-dimensional vector space is a finite sum of retracts of the unit object. -/
theorem basisProj_basisIncl_total (m : FGModuleCat.{u} k) :
    ∑ a, basisProj m a ≫ basisIncl m a = 𝟙 m :=
  fgModuleCatBasisBicone_total m

/-- Every endomorphism of the unit object of finite-dimensional vector spaces is a scalar. -/
theorem fgModuleCat_unit_hom_eq_smul (f : 𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k)) :
    ∃ r : k, f = r • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  obtain ⟨r, hr⟩ := fgModuleCat_unit_end.2 f
  refine ⟨r, ?_⟩
  rw [← hr, Algebra.algebraMap_eq_smul_one]
  rfl

/-- A scalar that acts by zero on the unit object of finite-dimensional vector spaces is
zero. -/
theorem fgModuleCat_smul_id_unit_eq_zero (r : k)
    (h : r • 𝟙 (𝟙_ (FGModuleCat.{u} k)) = 0) : r = 0 := by
  have h1 : (r • 𝟙 (𝟙_ (FGModuleCat.{u} k))).hom.hom (1 : k) = r • (1 : k) := rfl
  rw [h] at h1
  have h2 : (0 : 𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k)).hom.hom (1 : k) = 0 := rfl
  rw [h2] at h1
  simpa using h1.symm

/-- A finite-dimensional vector space with a complete family of orthogonal idempotent
endomorphisms is a finite sum of retracts of the unit object, each of which lies in the image
of one of the idempotents. -/
theorem fgModuleCat_exists_graded_decomposition {G : Type w} [Fintype G] [DecidableEq G]
    (W : FGModuleCat.{u} k) (q : G → (W ⟶ W)) (hsum : ∑ g, q g = 𝟙 W)
    (horth : ∀ a b, q b ≫ q a = if a = b then q a else 0) :
    ∃ (n : ℕ) (d : Fin n → G) (inn : Fin n → (𝟙_ (FGModuleCat.{u} k) ⟶ W))
      (out : Fin n → (W ⟶ 𝟙_ (FGModuleCat.{u} k))),
      (∀ i j, inn i ≫ out j = if i = j then 𝟙 _ else 0) ∧ ∑ i, out i ≫ inn i = 𝟙 W ∧
        ∀ i g, inn i ≫ q g = if g = d i then inn i else 0 := by
  have hsum' : ∀ x : W, ∑ g, (q g).hom.hom x = x := by
    intro x
    rw [← fgModuleCat_sum_hom_apply, hsum]
    rfl
  have horth' : ∀ (a b : G) (x : W),
      (q a).hom.hom ((q b).hom.hom x) = if a = b then (q a).hom.hom x else 0 := by
    intro a b x
    have h := congrArg (fun f : W ⟶ W => f.hom.hom x) (horth a b)
    change (q a).hom.hom ((q b).hom.hom x) = _ at h
    rw [h]
    split_ifs <;> rfl
  obtain ⟨n, e, d, he⟩ := exists_basis_of_orthogonal_idempotents
    (fun g => (q g).hom.hom) hsum' horth'
  refine ⟨n, d, fun i => vecHom (e i), fun i => covecHom (e.coord i), ?_, ?_, ?_⟩
  · intro i j
    apply FGModuleCat.hom_ext
    apply LinearMap.ext_ring
    change e.coord j ((1 : k) • e i) = _
    rw [one_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> rfl
  · apply FGModuleCat.hom_ext
    ext x
    rw [fgModuleCat_sum_hom_apply]
    change ∑ i, (e.coord i x) • e i = x
    exact e.sum_repr x
  · intro i g
    apply FGModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (q g).hom.hom ((1 : k) • e i) = _
    rw [one_smul, he]
    split_ifs
    · exact (one_smul k (e i)).symm
    · rfl

end Vec

section Fiber

variable (k : Type u) [Field k] (G : Type u) [Group G]

attribute [local instance] fiberAction Abelian.hasFiniteBiproducts

/-- The action of finite-dimensional representations on vector spaces through the fibre
functor is bilinear on morphisms. -/
theorem actionLinear_fiber : ActionLinear k (FDRep k G) (FGModuleCat.{u} k) :=
  actionLinear_fiberAction k (FGModuleCat.{u} k) G

attribute [local instance] actionLinear_fiber

/-- The category of finite-dimensional vector spaces is an exact module category over the
finite-dimensional representations of a group, which act through the fibre functor. -/
theorem isExactModuleCategory_fiber :
    IsExactModuleCategory k (FDRep k G) (FGModuleCat.{u} k) where
  toIsLocallyFinite := fgModuleCat_isLocallyFinite
  toActionLinear := actionLinear_fiber k G
  preservesFiniteLimits_actionRight m := preservesFiniteLimits_actionRight_fdRep k G m
  preservesFiniteColimits_actionRight m := preservesFiniteColimits_actionRight_fdRep k G m
  projective_actionObj _ _ _ := fgModuleCat_projective _

variable {k G}

/-- The module endofunctor of vector spaces given by a finite set graded by the group: the
direct sum of one copy of the identity functor for each element, on which a representation
acts through the degree of the element. -/
noncomputable def gradedEnd (ι : Type) [Fintype ι] (d : ι → G) :
    ModuleEnd k (FDRep k G) (FGModuleCat.{u} k) where
  toFunctor := copower (FGModuleCat.{u} k) ι
  additive := inferInstance
  linear := inferInstance
  preservesFiniteColimits := preservesFiniteColimits_copower _ ι
  leftLinear := gradedLeftLinear d

/-- The functor under a graded direct sum of copies of the identity functor is the direct
sum of copies of the identity functor. -/
theorem gradedEnd_toFunctor (ι : Type) [Fintype ι] (d : ι → G) :
    (gradedEnd (k := k) ι d).toFunctor = copower (FGModuleCat.{u} k) ι := rfl

/-- The module structure of a graded direct sum of copies of the identity functor. -/
theorem μₗ_gradedEnd (ι : Type) [Fintype ι] (d : ι → G) (V : FDRep k G) (m : FGModuleCat.{u} k) :
    μₗ (gradedEnd (k := k) ι d).toFunctor V m = gradedHom d V m := rfl

/-- The morphism of module endofunctors between graded direct sums given by a matrix that
vanishes between indices of different degrees. -/
noncomputable def gradedEndMap {ι κ : Type} [Fintype ι] [Fintype κ] (d : ι → G) (d' : κ → G)
    (A : Matrix ι κ k) (hA : ∀ i j, d i ≠ d' j → A i j = 0) :
    gradedEnd (k := k) ι d ⟶ gradedEnd κ d' :=
  ⟨copowerMatrix A, fun V m =>
    δₗ_comp_of_comp_μₗ (F := (gradedEnd (k := k) ι d).toFunctor)
      (F' := (gradedEnd (k := k) κ d').toFunctor) (copowerMatrix A) V m
      (copowerMatrix_gradedHom d d' A hA V m)⟩

/-- The transformation under the morphism of graded direct sums given by a matrix is the
transformation given by that matrix. -/
theorem natTrans_gradedEndMap {ι κ : Type} [Fintype ι] [Fintype κ] (d : ι → G) (d' : κ → G)
    (A : Matrix ι κ k) (hA : ∀ i j, d i ≠ d' j → A i j = 0) :
    ModuleEnd.natTrans (gradedEndMap d d' A hA) = copowerMatrix A := rfl

end Fiber

section Functor

variable (k : Type u) [Field k] (G : Type u) [Group G]

attribute [local instance] fiberAction Abelian.hasFiniteBiproducts actionLinear_fiber

/-- The functor from graded vector spaces to the monoidal opposite of the dual category of the
fibre action: a graded set goes to the graded direct sum of copies of the identity functor, a
matrix to the natural transformation with that matrix. -/
noncomputable def fiberDualFunctor :
    VecG k (1 : groupCohomology.mulCocycles₃ G kˣ) ⥤
      (ModuleEnd k (FDRep k G) (FGModuleCat.{u} k))ᴹᵒᵖ where
  obj X := mop (gradedEnd X.ι X.deg)
  map {X Y} f := (gradedEndMap X.deg Y.deg (VecG.mat f) (VecG.preservesDeg_mat f)).mop
  map_id X := by
    apply Quiver.Hom.unmop_inj
    apply ModuleEnd.natTrans_injective
    change copowerMatrix (VecG.mat (𝟙 X)) = 𝟙 _
    rw [VecG.mat_id, copowerMatrix_one]
  map_comp f g := by
    apply Quiver.Hom.unmop_inj
    apply ModuleEnd.natTrans_injective
    change copowerMatrix (VecG.mat (f ≫ g)) =
      copowerMatrix (VecG.mat f) ≫ copowerMatrix (VecG.mat g)
    rw [VecG.mat_comp, copowerMatrix_mul]

/-- The functor sends a graded basis to the graded direct sum of copies of the identity
functor indexed by it. -/
theorem fiberDualFunctor_obj (X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) :
    (fiberDualFunctor k G).obj X = mop (gradedEnd X.ι X.deg) := rfl

/-- The functor sends a morphism of graded vector spaces to the transformation given by its
matrix. -/
theorem natTrans_fiberDualFunctor_map {X Y : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)}
    (f : X ⟶ Y) :
    ModuleEnd.natTrans ((fiberDualFunctor k G).map f).unmop = copowerMatrix (VecG.mat f) := rfl

/-- The functor from graded vector spaces to the dual category is additive. -/
instance fiberDualFunctor_additive : (fiberDualFunctor k G).Additive where
  map_add := by
    intro X Y f g
    apply Quiver.Hom.unmop_inj
    apply ModuleEnd.natTrans_injective
    change copowerMatrix (VecG.mat (f + g)) =
      copowerMatrix (VecG.mat f) + copowerMatrix (VecG.mat g)
    rw [VecG.mat_add, copowerMatrix_add]
    rfl

/-- The functor from graded vector spaces to the dual category is linear. -/
instance fiberDualFunctor_linear : (fiberDualFunctor k G).Linear k where
  map_smul := by
    intro X Y f r
    apply Quiver.Hom.unmop_inj
    apply ModuleEnd.natTrans_injective
    change copowerMatrix (VecG.mat (r • f)) = r • copowerMatrix (VecG.mat f)
    rw [VecG.mat_smul, copowerMatrix_smul]
    rfl

/-- The identity functor, the unit of the dual category, is the graded direct sum of one copy
in degree `1`. -/
noncomputable def gradedEndUnitIso :
    𝟙_ (ModuleEnd k (FDRep k G) (FGModuleCat.{u} k)) ≅ gradedEnd PUnit (fun _ => (1 : G)) :=
  ModuleEnd.isoMk (copowerUnitIso (M := FGModuleCat.{u} k)) (fun V m =>
    δₗ_comp_of_comp_μₗ (F := (𝟙_ (ModuleEnd k (FDRep k G) (FGModuleCat.{u} k))).toFunctor)
      (F' := (gradedEnd (k := k) PUnit (fun _ => (1 : G))).toFunctor)
      (copowerUnitIso (M := FGModuleCat.{u} k)).hom V m (by
        change V.V ◁ copowerIncl PUnit.unit m ≫ gradedHom (fun _ : PUnit => (1 : G)) V m =
          𝟙 _ ≫ copowerIncl PUnit.unit (V.V ⊗ m)
        rw [whiskerLeft_incl_gradedHom_one, Category.id_comp]))

variable {k G} in
/-- The composite of two graded direct sums is the graded direct sum over the product, with
the product of the degrees. -/
noncomputable def gradedEndTensorIso {ι κ : Type} [Fintype ι] [Fintype κ] (d : ι → G)
    (d' : κ → G) :
    gradedEnd (k := k) κ d' ⊗ gradedEnd ι d ≅ gradedEnd (ι × κ) (fun p => d p.1 * d' p.2) :=
  ModuleEnd.isoMk (copowerCompIso (FGModuleCat.{u} k) ι κ) (fun V m =>
    δₗ_comp_of_comp_μₗ (F := (gradedEnd (k := k) κ d' ⊗ gradedEnd ι d).toFunctor)
      (F' := (gradedEnd (k := k) (ι × κ) (fun p => d p.1 * d' p.2)).toFunctor)
      (copowerCompIso (FGModuleCat.{u} k) ι κ).hom V m (by
        change V.V ◁ copowerCompHom ι κ m ≫ gradedHom (fun p : ι × κ => d p.1 * d' p.2) V m =
          (gradedHom d' V ((copower (FGModuleCat.{u} k) ι).obj m) ≫
            (copower (FGModuleCat.{u} k) κ).map (gradedHom d V m)) ≫
              copowerCompHom ι κ (V.V ⊗ m)
        exact copowerCompHom_gradedHom d d' V m))

/-- The monoidal structure of the functor from graded vector spaces to the monoidal opposite
of the dual category. -/
noncomputable def fiberDualCoreMonoidal : (fiberDualFunctor k G).CoreMonoidal where
  εIso := (gradedEndUnitIso k G).mop
  μIso X Y := (gradedEndTensorIso X.deg Y.deg).mop
  μIso_hom_natural_left := by
    intro X Y f X'
    apply Quiver.Hom.unmop_inj
    apply ModuleEnd.hom_ext
    intro m
    change (copower (FGModuleCat.{u} k) X'.ι).map ((copowerMatrix (VecG.mat f)).app m) ≫
        copowerCompHom Y.ι X'.ι m =
      copowerCompHom X.ι X'.ι m ≫ (copowerMatrix (VecG.mat (f ▷ X'))).app m
    exact copowerCompHom_matrix_left (VecG.mat f) (VecG.mat (f ▷ X'))
      (fun p q => VecG.mat_whiskerRight f X' p q) m
  μIso_hom_natural_right := by
    intro X Y X' f
    apply Quiver.Hom.unmop_inj
    apply ModuleEnd.hom_ext
    intro m
    change (copowerMatrix (VecG.mat f)).app ((copower (FGModuleCat.{u} k) X'.ι).obj m) ≫
        copowerCompHom X'.ι Y.ι m =
      copowerCompHom X'.ι X.ι m ≫ (copowerMatrix (VecG.mat (X' ◁ f))).app m
    exact copowerCompHom_matrix_right (VecG.mat f) (VecG.mat (X' ◁ f))
      (fun p q => VecG.mat_whiskerLeft X' f p q) m
  associativity := by
    intro X Y Z
    apply Quiver.Hom.unmop_inj
    apply ModuleEnd.hom_ext
    intro m
    change (copower (FGModuleCat.{u} k) Z.ι).map (copowerCompHom X.ι Y.ι m) ≫
        copowerCompHom (X.ι × Y.ι) Z.ι m ≫ (copowerMatrix (VecG.mat (α_ X Y Z).hom)).app m =
      𝟙 _ ≫ copowerCompHom Y.ι Z.ι ((copower (FGModuleCat.{u} k) X.ι).obj m) ≫
        copowerCompHom X.ι (Y.ι × Z.ι) m
    rw [Category.id_comp]
    exact copowerCompHom_assoc (VecG.mat (α_ X Y Z).hom)
      (fun p q => VecG.mat_associator_hom X Y Z p q) m
  left_unitality := by
    intro X
    apply Quiver.Hom.unmop_inj
    apply ModuleEnd.hom_ext
    intro m
    change 𝟙 _ = (copower (FGModuleCat.{u} k) X.ι).map (copowerIncl PUnit.unit m) ≫
      copowerCompHom PUnit X.ι m ≫ (copowerMatrix (VecG.mat (λ_ X).hom)).app m
    exact (copowerCompHom_leftUnit (VecG.mat (λ_ X).hom)
      (fun p q => VecG.mat_leftUnitor_hom X p q) m).symm
  right_unitality := by
    intro X
    apply Quiver.Hom.unmop_inj
    apply ModuleEnd.hom_ext
    intro m
    change 𝟙 _ = copowerIncl PUnit.unit ((copower (FGModuleCat.{u} k) X.ι).obj m) ≫
      copowerCompHom X.ι PUnit m ≫ (copowerMatrix (VecG.mat (ρ_ X).hom)).app m
    exact (copowerCompHom_rightUnit (VecG.mat (ρ_ X).hom)
      (fun p q => VecG.mat_rightUnitor_hom X p q) m).symm

/-- The monoidal structure of the functor from graded vector spaces to the monoidal opposite
of the dual category. It is a definition and not an instance. -/
@[instance_reducible]
noncomputable def fiberDualMonoidal : (fiberDualFunctor k G).Monoidal :=
  (fiberDualCoreMonoidal k G).toMonoidal

/-- The functor from graded vector spaces to the dual category is faithful: the matrix of a
morphism is read off the transformation at the unit object. -/
instance fiberDualFunctor_faithful : (fiberDualFunctor k G).Faithful where
  map_injective := by
    intro X Y f g h
    have h1 : copowerMatrix (M := FGModuleCat.{u} k) (VecG.mat f) = copowerMatrix (VecG.mat g) :=
      congrArg (fun φ : (fiberDualFunctor k G).obj X ⟶ (fiberDualFunctor k G).obj Y =>
        ModuleEnd.natTrans φ.unmop) h
    apply VecG.hom_ext
    intro i j
    have h2 := congrArg (fun ν => copowerIncl i (𝟙_ (FGModuleCat.{u} k)) ≫
      ν.app (𝟙_ (FGModuleCat.{u} k)) ≫ copowerProj j (𝟙_ (FGModuleCat.{u} k))) h1
    simp only [copowerIncl_matrix_proj] at h2
    have h3 : (VecG.mat f i j - VecG.mat g i j) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) = 0 := by
      rw [sub_smul, h2, sub_self]
    exact sub_eq_zero.1 (fgModuleCat_smul_id_unit_eq_zero _ h3)

/-- The functor from graded vector spaces to the dual category is full: a transformation
between two direct sums of copies of the identity functor is given by a matrix, and if it
commutes with the module structures at the regular representation, the matrix preserves
degrees. -/
instance fiberDualFunctor_full [Fintype G] : (fiberDualFunctor k G).Full where
  map_surjective := by
    intro X Y φ
    obtain ⟨ν, hνφ⟩ : ∃ ν : copower (FGModuleCat.{u} k) X.ι ⟶ copower (FGModuleCat.{u} k) Y.ι,
        ν = ModuleEnd.natTrans φ.unmop := ⟨_, rfl⟩
    choose A hA using fun (i : X.ι) (j : Y.ι) => fgModuleCat_unit_hom_eq_smul
      (copowerIncl i (𝟙_ (FGModuleCat.{u} k)) ≫ ν.app (𝟙_ (FGModuleCat.{u} k)) ≫
        copowerProj j (𝟙_ (FGModuleCat.{u} k)))
    have hν : ν = copowerMatrix (Matrix.of A) := by
      apply NatTrans.ext
      funext m
      refine natTrans_app_eq_of_decomposition ν (copowerMatrix (Matrix.of A)) ?_
        (basisIncl m) (basisProj m) (basisProj_basisIncl_total m)
      apply copower_hom_ext_matrix
      intro i j
      rw [copowerIncl_matrix_proj]
      exact hA i j
    have hdeg : ∀ i j, X.deg i ≠ Y.deg j → Matrix.of A i j = 0 := by
      intro i j hij
      apply fgModuleCat_smul_id_unit_eq_zero
      refine smul_id_eq_zero_of_copowerMatrix_gradedHom X.deg Y.deg (Matrix.of A) ?_ i j hij
      have hμ := ModuleEnd.natTrans_μₗ φ.unmop (regularAction (FGModuleCat.{u} k) G)
        (𝟙_ (FGModuleCat.{u} k))
      rw [← hν, hνφ]
      exact hμ
    refine ⟨VecG.ofMat (Matrix.of A) hdeg, ?_⟩
    apply Quiver.Hom.unmop_inj
    apply ModuleEnd.natTrans_injective
    rw [← hνφ, hν]
    rfl

end Functor

section EssSurj

variable {k : Type u} [Field k]

attribute [local instance] Abelian.hasFiniteBiproducts

variable (F : FGModuleCat.{u} k ⥤ FGModuleCat.{u} k)

/-- The family of morphisms `m ⟶ F m` given by a morphism `w : 𝟙 ⟶ F 𝟙`: it sends a vector
`x`, seen as a morphism `𝟙 ⟶ m`, to `w ≫ F x`. -/
noncomputable def elemTrans (w : 𝟙_ (FGModuleCat.{u} k) ⟶ F.obj (𝟙_ (FGModuleCat.{u} k)))
    (m : FGModuleCat.{u} k) : m ⟶ F.obj m :=
  ∑ a, basisProj m a ≫ w ≫ F.map (basisIncl m a)

/-- The family of morphisms given by the zero morphism is zero. -/
theorem elemTrans_zero (m : FGModuleCat.{u} k) : elemTrans F 0 m = 0 := by
  simp [elemTrans]

variable [F.Additive] [F.Linear k]

/-- On a vector `x` of `m`, seen as a morphism from the unit object, the family of morphisms
given by `w` is `w` followed by the image of `x` under the functor. -/
theorem comp_elemTrans (w : 𝟙_ (FGModuleCat.{u} k) ⟶ F.obj (𝟙_ (FGModuleCat.{u} k)))
    {m : FGModuleCat.{u} k} (x : 𝟙_ (FGModuleCat.{u} k) ⟶ m) :
    x ≫ elemTrans F w m = w ≫ F.map x := by
  choose r hr using fun a => fgModuleCat_unit_hom_eq_smul (x ≫ basisProj m a)
  have hx : ∑ a, r a • basisIncl m a = x := by
    have h1 : ∀ a, r a • basisIncl m a = x ≫ basisProj m a ≫ basisIncl m a := by
      intro a
      rw [← Category.assoc, hr a, Linear.smul_comp, Category.id_comp]
    simp only [h1]
    rw [← Preadditive.comp_sum, basisProj_basisIncl_total, Category.comp_id]
  calc x ≫ elemTrans F w m
      = ∑ a, (x ≫ basisProj m a) ≫ w ≫ F.map (basisIncl m a) := by
        simp [elemTrans, Preadditive.comp_sum]
    _ = ∑ a, w ≫ F.map (r a • basisIncl m a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hr a, Linear.smul_comp, Category.id_comp, F.map_smul, Linear.comp_smul]
    _ = w ≫ F.map x := by
        rw [← Preadditive.comp_sum, ← F.map_sum, hx]

/-- At the unit object, the family of morphisms given by `w` is `w`. -/
theorem elemTrans_unit (w : 𝟙_ (FGModuleCat.{u} k) ⟶ F.obj (𝟙_ (FGModuleCat.{u} k))) :
    elemTrans F w (𝟙_ (FGModuleCat.{u} k)) = w := by
  have h := comp_elemTrans F w (𝟙 (𝟙_ (FGModuleCat.{u} k)))
  rwa [Category.id_comp, F.map_id, Category.comp_id] at h

/-- The family of morphisms given by `w` is natural. -/
@[reassoc]
theorem elemTrans_naturality (w : 𝟙_ (FGModuleCat.{u} k) ⟶ F.obj (𝟙_ (FGModuleCat.{u} k)))
    {m m' : FGModuleCat.{u} k} (f : m ⟶ m') :
    elemTrans F w m ≫ F.map f = f ≫ elemTrans F w m' := by
  have h1 : ∀ a, (basisProj m a ≫ w ≫ F.map (basisIncl m a)) ≫ F.map f =
      basisProj m a ≫ basisIncl m a ≫ f ≫ elemTrans F w m' := by
    intro a
    rw [Category.assoc, Category.assoc, ← F.map_comp, ← comp_elemTrans, Category.assoc]
  rw [elemTrans, Preadditive.sum_comp]
  simp only [h1]
  simp only [← Category.assoc]
  rw [← Preadditive.sum_comp, ← Preadditive.sum_comp]
  simp only [Category.assoc]
  rw [basisProj_basisIncl_total, Category.id_comp]

/-- The natural transformation from a direct sum of copies of the identity functor to `F`
given by a family of morphisms `𝟙 ⟶ F 𝟙`. -/
noncomputable def copowerTrans {n : ℕ}
    (inn : Fin n → (𝟙_ (FGModuleCat.{u} k) ⟶ F.obj (𝟙_ (FGModuleCat.{u} k)))) :
    copower (FGModuleCat.{u} k) (Fin n) ⟶ F where
  app m := ∑ i, copowerProj i m ≫ elemTrans F (inn i) m
  naturality := by
    intro m m' f
    simp [Preadditive.sum_comp, Preadditive.comp_sum, elemTrans_naturality]

/-- On the copy with index `i`, the transformation given by a family of morphisms is the one
given by its member with index `i`. -/
@[reassoc]
theorem incl_copowerTrans {n : ℕ}
    (inn : Fin n → (𝟙_ (FGModuleCat.{u} k) ⟶ F.obj (𝟙_ (FGModuleCat.{u} k)))) (i : Fin n)
    (m : FGModuleCat.{u} k) :
    copowerIncl i m ≫ (copowerTrans F inn).app m = elemTrans F (inn i) m := by
  change copowerIncl i m ≫ ∑ j, copowerProj j m ≫ elemTrans F (inn j) m = _
  simp [Preadditive.comp_sum, copowerIncl_proj_assoc, ite_comp, Finset.sum_ite_eq]

/-- The natural transformation given by a decomposition of `F 𝟙` into copies of the unit
object is an isomorphism. -/
theorem isIso_copowerTrans {n : ℕ}
    (inn : Fin n → (𝟙_ (FGModuleCat.{u} k) ⟶ F.obj (𝟙_ (FGModuleCat.{u} k))))
    (out : Fin n → (F.obj (𝟙_ (FGModuleCat.{u} k)) ⟶ 𝟙_ (FGModuleCat.{u} k)))
    (h1 : ∀ i j, inn i ≫ out j = if i = j then 𝟙 _ else 0)
    (h2 : ∑ i, out i ≫ inn i = 𝟙 (F.obj (𝟙_ (FGModuleCat.{u} k)))) :
    IsIso (copowerTrans F inn) := by
  have h0 : IsIso ((copowerTrans F inn).app (𝟙_ (FGModuleCat.{u} k))) := by
    refine ⟨⟨∑ i, out i ≫ copowerIncl i (𝟙_ (FGModuleCat.{u} k)), ?_, ?_⟩⟩
    · apply copower_hom_ext
      intro i
      rw [incl_copowerTrans_assoc, elemTrans_unit, Preadditive.comp_sum, Category.comp_id,
        Finset.sum_eq_single i]
      · rw [← Category.assoc, h1, if_pos rfl, Category.id_comp]
      · intro j _ hj
        rw [← Category.assoc, h1, if_neg (Ne.symm hj), zero_comp]
      · intro h
        exact absurd (Finset.mem_univ i) h
    · rw [Preadditive.sum_comp]
      simp only [Category.assoc, incl_copowerTrans, elemTrans_unit]
      exact h2
  have h3 : ∀ m, IsIso ((copowerTrans F inn).app m) := by
    intro m
    exact isIso_app_of_decomposition (copowerTrans F inn) (basisIncl m) (basisProj m)
      (basisProj_basisIncl_total m)
  exact NatIso.isIso_of_isIso_app _

end EssSurj

section Equivalence

variable {k : Type u} [Field k] {G : Type u} [Group G] [Fintype G]

attribute [local instance] fiberAction Abelian.hasFiniteBiproducts actionLinear_fiber

variable (F : FGModuleCat.{u} k ⥤ FGModuleCat.{u} k) [F.LeftLinear (FDRep k G)]

/-- The family of morphisms given by `w`, followed by a component of the functor, is the
family given by `w` followed by that component at the unit object. -/
theorem elemTrans_gradeProj (w : 𝟙_ (FGModuleCat.{u} k) ⟶ F.obj (𝟙_ (FGModuleCat.{u} k)))
    (g : G) (m : FGModuleCat.{u} k) :
    elemTrans F w m ≫ gradeProj F g m =
      elemTrans F (w ≫ gradeProj F g (𝟙_ (FGModuleCat.{u} k))) m := by
  rw [elemTrans, elemTrans, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Category.assoc, Category.assoc, ← gradeProj_naturality, Category.assoc]

variable [F.Additive] [F.Linear k]

/-- The natural transformation given by a decomposition of `F 𝟙` into copies of the unit
object, each in the image of one component of `F`, commutes with the module structures of the
graded direct sum and of `F`. -/
theorem copowerTrans_μₗ [DecidableEq G] {n : ℕ} (d : Fin n → G)
    (inn : Fin n → (𝟙_ (FGModuleCat.{u} k) ⟶ F.obj (𝟙_ (FGModuleCat.{u} k))))
    (hq : ∀ i g, inn i ≫ gradeProj F g (𝟙_ (FGModuleCat.{u} k)) =
      if g = d i then inn i else 0)
    (V : FDRep k G) (m : FGModuleCat.{u} k) :
    V.V ◁ (copowerTrans F inn).app m ≫ μₗ F V m =
      gradedHom d V m ≫ (copowerTrans F inn).app (V.V ⊗ m) := by
  apply whiskerLeft_copower_hom_ext
  intro i
  refine tens_hom_ext_of_decomposition (basisIncl V.V) (basisProj V.V)
    (basisProj_basisIncl_total V.V) ?_
  intro v
  have hL : tens v m ≫ V.V ◁ copowerIncl i m ≫ V.V ◁ (copowerTrans F inn).app m ≫ μₗ F V m =
      elemTrans F (inn i) m ≫ F.map (tens (v ≫ rhoHom V (d i)) m) := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, incl_copowerTrans, ← tens_naturality_assoc,
      tens_μₗ, Preadditive.comp_sum, Finset.sum_eq_single (d i)]
    · rw [← Category.assoc, elemTrans_gradeProj, hq, if_pos rfl]
    · intro g _ hg
      rw [← Category.assoc, elemTrans_gradeProj, hq, if_neg hg, elemTrans_zero, zero_comp]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hR : tens v m ≫ V.V ◁ copowerIncl i m ≫ gradedHom d V m ≫
        (copowerTrans F inn).app (V.V ⊗ m) =
      elemTrans F (inn i) m ≫ F.map (tens (v ≫ rhoHom V (d i)) m) := by
    rw [whiskerLeft_incl_gradedHom_assoc, tens_whiskerRight_assoc, incl_copowerTrans,
      ← elemTrans_naturality]
  rw [hL, hR]

/-- Every module endofunctor of vector spaces for the fibre action is isomorphic to the graded
direct sum of copies of the identity functor of a finite graded set. -/
theorem exists_gradedEnd_iso (F : ModuleEnd k (FDRep k G) (FGModuleCat.{u} k)) :
    ∃ (n : ℕ) (d : Fin n → G), Nonempty (gradedEnd (Fin n) d ≅ F) := by
  classical
  obtain ⟨n, d, inn, out, h1, h2, h3⟩ := fgModuleCat_exists_graded_decomposition
    (F.toFunctor.obj (𝟙_ (FGModuleCat.{u} k)))
    (fun g : G => gradeProj F.toFunctor g (𝟙_ (FGModuleCat.{u} k)))
    (gradeProj_sum F.toFunctor (𝟙_ (FGModuleCat.{u} k)))
    (fun a b => gradeProj_comp F.toFunctor a b (𝟙_ (FGModuleCat.{u} k)))
  have := isIso_copowerTrans F.toFunctor inn out h1 h2
  let e : copower (FGModuleCat.{u} k) (Fin n) ≅ F.toFunctor := asIso (copowerTrans F.toFunctor inn)
  exact ⟨n, d, ⟨ModuleEnd.isoMk e (fun V m =>
    δₗ_comp_of_comp_μₗ (F := (gradedEnd (k := k) (Fin n) d).toFunctor) (F' := F.toFunctor)
      (copowerTrans F.toFunctor inn) V m (copowerTrans_μₗ F.toFunctor d inn h3 V m))⟩⟩

variable (k G)

/-- The functor from graded vector spaces to the dual category is essentially surjective. -/
instance fiberDualFunctor_essSurj : (fiberDualFunctor k G).EssSurj where
  mem_essImage F := by
    obtain ⟨n, d, ⟨e⟩⟩ := exists_gradedEnd_iso F.unmop
    exact ⟨VecG.Obj.of k 1 (Fin n) d, ⟨e.mop⟩⟩

/-- The functor from graded vector spaces to the dual category is an equivalence of
categories. -/
instance fiberDualFunctor_isEquivalence : (fiberDualFunctor k G).IsEquivalence where

end Equivalence

section Main

attribute [local instance] fiberAction actionLinear_fiber

/-- **The dual of the representations with respect to the fibre functor.** For a finite group
`G` and a field `k`, the category of finite-dimensional `G`-graded vector spaces is tensor
equivalent to the monoidal opposite of the dual category of the finite-dimensional
representations of `G` acting on vector spaces through the fibre functor. -/
theorem isTensorEquivalent_vecG_mop_moduleEnd_fdRep (k : Type u) [Field k] (G : Type u)
    [Group G] [Finite G] :
    IsTensorEquivalent k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
      (ModuleEnd k (FDRep k G) (FGModuleCat.{u} k))ᴹᵒᵖ := by
  have := Fintype.ofFinite G
  let := fiberDualMonoidal k G
  exact ⟨fiberDualFunctor k G, fiberDualMonoidal k G,
    IsTensorFunctor.of_isEquivalence (fiberDualFunctor k G), inferInstance⟩

end Main

end TensorCat
