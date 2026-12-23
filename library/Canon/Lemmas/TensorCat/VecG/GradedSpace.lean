/-
The matrix model of `Vec_G^ω` is the monoidal category of graded vector spaces.
-/
import Canon.Lemmas.TensorCat.GradedSpace
import Canon.TensorCat.VecG
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# `Vec_G^ω` and graded vector spaces

Over a field `k`, the matrix model `TensorCat.VecG k ω` is equivalent, as a `k`-linear monoidal
category, to the category `TensorCat.GradedSpace k ω` of finite-dimensional `G`-graded vector spaces
with associator `ω`.  The equivalence takes a finite `G`-graded set to the space of functions on it,
with the functions that vanish outside the elements of degree `g` in degree `g`, and a matrix to the
multiplication of row vectors by it.

## Main results

* `TensorCat.VecG.toGradedSpace`: the functor.
* `TensorCat.VecG.toGradedSpace_isEquivalence`: it is an equivalence.
* `TensorCat.VecG.toGradedSpaceMonoidal`: it is monoidal.
-/

universe u v

open CategoryTheory MonoidalCategory TensorProduct groupCohomology

noncomputable section

namespace TensorCat.VecG

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- The graded vector space with a given homogeneous basis: the functions on a finite graded set,
where those of degree `g` vanish at the elements of other degrees. -/
abbrev functions (X : VecG k ω) : GradedSpace k ω where
  carrier := X.ι → k
  piece g := Submodule.pi {i | X.deg i ≠ g} fun _ => ⊥
  isInternal := by
    classical
    refine GradedSpace.isInternal_of_projections
      (fun g => LinearMap.pi fun i => if X.deg i = g then LinearMap.proj i else 0) ?_ ?_ ?_
    · intro g x hx
      funext i
      rw [LinearMap.pi_apply]
      split_ifs with hi
      · rfl
      · exact (hx i hi).symm
    · intro g h hgh x hx
      funext i
      rw [LinearMap.pi_apply]
      split_ifs with hi
      · exact hx i fun hg => hgh (hg.symm.trans hi)
      · rfl
    · refine eq_top_iff.2 fun x _ => ?_
      rw [← Finset.univ_sum_single x]
      refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem (X.deg i) fun j hj => ?_
      exact Pi.single_eq_of_ne (fun h => hj (congrArg X.deg h)) _

theorem single_mem (X : VecG k ω) (i : X.ι) (a : k) :
    Pi.single i a ∈ (functions X).piece (X.deg i) := fun _ hj =>
  Pi.single_eq_of_ne (M := fun _ : X.ι => k) (fun h => hj (congrArg X.deg h)) a

/-- The functor from the matrix model to graded vector spaces: a finite graded set goes to the
functions on it, a matrix to the multiplication of row vectors by it. -/
def toGradedSpace : VecG k ω ⥤ GradedSpace k ω where
  obj := functions
  map {X Y} f := ⟨(mat f).vecMulLinear, fun g x hx j hj => by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : X.deg i = g
    · exact mul_eq_zero_of_right _ (mat_eq_zero f fun h => hj (h.symm.trans hi))
    · exact mul_eq_zero_of_left (hx i hi) _⟩
  map_id X := GradedSpace.hom_ext (LinearMap.ext Matrix.vecMul_one)
  map_comp f g := GradedSpace.hom_ext (LinearMap.ext fun x => (Matrix.vecMul_vecMul x _ _).symm)

theorem toGradedSpace_map_single {X Y : VecG k ω} (f : X ⟶ Y) (i : X.ι) :
    (toGradedSpace.map f).toLinearMap (Pi.single i 1) = mat f i :=
  Matrix.single_one_vecMul i (mat f)

instance : (toGradedSpace (ω := ω)).Additive where
  map_add := GradedSpace.hom_ext (LinearMap.ext fun _ => Matrix.vecMul_add _ _ _)

instance : (toGradedSpace (ω := ω)).Linear k where
  map_smul _ _ := GradedSpace.hom_ext (LinearMap.ext fun _ => Matrix.vecMul_smul _ _ _)

instance : (toGradedSpace (ω := ω)).Faithful where
  map_injective {X Y f g} h := hom_ext fun i j => by
    rw [← toGradedSpace_map_single, h, toGradedSpace_map_single]

instance : (toGradedSpace (ω := ω)).Full where
  map_surjective {X _} φ :=
    ⟨ofMat (Matrix.of fun i => φ.toLinearMap (Pi.single i 1)) fun i j hij =>
      φ.mem (X.deg i) _ (single_mem X i 1) j hij.symm,
    GradedSpace.hom_ext (LinearMap.pi_ext' fun i => LinearMap.ext_ring
      (toGradedSpace_map_single _ i))⟩

/-- Every graded vector space has a homogeneous basis. -/
instance : (toGradedSpace (ω := ω)).EssSurj where
  mem_essImage V := by
    classical
    let b := V.isInternal.collectedBasis fun g => Module.finBasis k (V.piece g)
    have := Module.Finite.finite_basis b
    let e := Finite.equivFin (Σ g, Fin (Module.finrank k (V.piece g)))
    let X : VecG k ω := Obj.of k ω _ fun i => (e.symm i).1
    refine ⟨X, ⟨GradedSpace.isoMk (V := functions X) (b.reindex e).equivFun.symm fun g x hx => ?_⟩⟩
    rw [Module.Basis.equivFun_symm_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : X.deg i = g
    · rw [Module.Basis.reindex_apply, ← hi]
      exact Submodule.smul_mem _ _ (V.isInternal.collectedBasis_mem _ _)
    · rw [show x i = 0 from hx i hi, zero_smul]
      exact Submodule.zero_mem _

/-- **The matrix model of `Vec_G^ω`** is equivalent to the category of finite-dimensional
`G`-graded vector spaces.  The equivalence is linear, and monoidal by `toGradedSpaceMonoidal`. -/
theorem toGradedSpace_isEquivalence :
    (toGradedSpace : VecG k ω ⥤ GradedSpace k ω).IsEquivalence where

/-! ### The monoidal structure -/

/-- The isomorphism from a tensor product of two spaces of functions to the functions on the
product. -/
def tensorEquiv (X Y : VecG k ω) : (X.ι → k) ⊗[k] (Y.ι → k) ≃ₗ[k] (X.ι × Y.ι → k) :=
  ((Pi.basisFun k X.ι).tensorProduct (Pi.basisFun k Y.ι)).equivFun

theorem tensorEquiv_tmul (X Y : VecG k ω) (x : X.ι → k) (y : Y.ι → k) (p : X.ι × Y.ι) :
    tensorEquiv X Y (x ⊗ₜ y) p = x p.1 * y p.2 := by
  rw [tensorEquiv, Module.Basis.equivFun_apply, Module.Basis.tensorProduct_repr_tmul_apply]
  exact mul_comm _ _

/-- The tensor product of the functions on two finite graded sets is the space of functions on their
product. -/
def tensorIso (X Y : VecG k ω) :
    toGradedSpace.obj X ⊗ toGradedSpace.obj Y ≅ toGradedSpace.obj (X ⊗ Y) :=
  GradedSpace.isoMk (tensorEquiv X Y) fun n t ht => by
    refine GradedSpace.apply_mem_of_tmul (N := (functions (X ⊗ Y)).piece n)
      (tensorEquiv X Y).toLinearMap ?_ ht
    intro g h hn x hx y hy p hp
    refine (tensorEquiv_tmul X Y x y p).trans ?_
    by_cases hg : X.deg p.1 = g
    · refine mul_eq_zero_of_right _ (hy p.2 fun hh => hp ?_)
      rw [← hn, ← hg, ← hh]
      rfl
    · exact mul_eq_zero_of_left (hx p.1 hg) _

theorem tensorIso_tmul (X Y : VecG k ω) (x : X.ι → k) (y : Y.ι → k) (p : X.ι × Y.ι) :
    (tensorIso X Y).hom.toLinearMap (x ⊗ₜ y) p = x p.1 * y p.2 :=
  tensorEquiv_tmul X Y x y p

theorem tensorIso_single (X Y : VecG k ω) (i : X.ι) (j : Y.ι) :
    (tensorIso X Y).hom.toLinearMap (Pi.single i 1 ⊗ₜ Pi.single j 1) = Pi.single (i, j) 1 := by
  funext p
  refine (tensorIso_tmul X Y _ _ p).trans ?_
  by_cases h₁ : p.1 = i <;> by_cases h₂ : p.2 = j <;> simp [Pi.single_apply, Prod.ext_iff, h₁, h₂]

/-- The unit object is the space of functions on a point of degree `1`. -/
def unitIso : 𝟙_ (GradedSpace k ω) ≅ toGradedSpace.obj (𝟙_ (VecG k ω)) :=
  GradedSpace.isoMk (LinearEquiv.funUnique PUnit k k).symm fun g a ha i hi => by
    obtain h | h := GradedSpace.mem_tensorUnit ha
    · exact absurd h.symm hi
    · exact h

/-- Maps out of a tensor product of spaces of functions agree as soon as they agree on the tensors
of basis vectors. -/
theorem tensor_hom_ext {X Y : VecG k ω} {V : GradedSpace k ω} {φ ψ : functions X ⊗ functions Y ⟶ V}
    (h : ∀ i j, φ.toLinearMap (Pi.single i 1 ⊗ₜ Pi.single j 1) =
      ψ.toLinearMap (Pi.single i 1 ⊗ₜ Pi.single j 1)) : φ = ψ :=
  GradedSpace.hom_ext (TensorProduct.ext (LinearMap.pi_ext' fun i => LinearMap.ext_ring
    (LinearMap.pi_ext' fun j => LinearMap.ext_ring (h i j))))

theorem tensorIso_naturality {X Y X' Y' : VecG k ω} (f : X ⟶ Y) (f' : X' ⟶ Y') :
    (toGradedSpace.map f ⊗ₘ toGradedSpace.map f') ≫ (tensorIso Y Y').hom =
      (tensorIso X X').hom ≫ toGradedSpace.map (f ⊗ₘ f') := by
  refine tensor_hom_ext fun i j => funext fun p => ?_
  refine (tensorIso_tmul Y Y' _ _ p).trans ?_
  rw [toGradedSpace_map_single, toGradedSpace_map_single]
  refine Eq.trans ?_ (congrFun (congrArg (toGradedSpace.map (f ⊗ₘ f')).toLinearMap
    (tensorIso_single X X' i j)) p).symm
  exact (congrFun (toGradedSpace_map_single (f ⊗ₘ f') (i, j)) p).symm

theorem toGradedSpace_map_mono {X Y : VecG k ω} (e : X.ι ≃ Y.ι) (he : Obj.DegPreserving X Y e)
    (s : X.ι → k) (i : X.ι) :
    (toGradedSpace.map (mono e he s)).toLinearMap (Pi.single i 1) = s i • Pi.single (e i) 1 := by
  refine (toGradedSpace_map_single _ i).trans (funext fun j => ?_)
  have h : (s i • (Pi.single (e i) 1 : Y.ι → k)) j = if e i = j then s i else 0 := by
    simp [Pi.single_apply, eq_comm]
  exact h.symm

/-- Maps out of a tensor product of three spaces of functions agree as soon as they agree on the
tensors of basis vectors. -/
theorem tensor_hom_ext₃ {X Y Z : VecG k ω} {V : GradedSpace k ω}
    {φ ψ : (functions X ⊗ functions Y) ⊗ functions Z ⟶ V}
    (h : ∀ i j l, φ.toLinearMap ((Pi.single i 1 ⊗ₜ Pi.single j 1) ⊗ₜ Pi.single l 1) =
      ψ.toLinearMap ((Pi.single i 1 ⊗ₜ Pi.single j 1) ⊗ₜ Pi.single l 1)) : φ = ψ :=
  GradedSpace.hom_ext (TensorProduct.ext (TensorProduct.ext (LinearMap.pi_ext' fun i =>
    LinearMap.ext_ring (LinearMap.pi_ext' fun j => LinearMap.ext_ring (LinearMap.pi_ext' fun l =>
      LinearMap.ext_ring (h i j l))))))

theorem tensorIso_associativity (X Y Z : VecG k ω) :
    (tensorIso X Y).hom ▷ toGradedSpace.obj Z ≫ (tensorIso (X ⊗ Y) Z).hom ≫
        toGradedSpace.map (α_ X Y Z).hom =
      (α_ (toGradedSpace.obj X) (toGradedSpace.obj Y) (toGradedSpace.obj Z)).hom ≫
        toGradedSpace.obj X ◁ (tensorIso Y Z).hom ≫ (tensorIso X (Y ⊗ Z)).hom := by
  refine tensor_hom_ext₃ fun i j l => ?_
  have h₁ : (toGradedSpace.map (α_ X Y Z).hom).toLinearMap ((tensorIso (X ⊗ Y) Z).hom.toLinearMap
      ((tensorIso X Y).hom.toLinearMap (Pi.single i 1 ⊗ₜ Pi.single j 1) ⊗ₜ Pi.single l 1)) =
      (ω.1 (X.deg i) (Y.deg j) (Z.deg l) : k) • Pi.single (i, j, l) 1 := by
    rw [tensorIso_single, tensorIso_single]
    exact toGradedSpace_map_mono _ (degPreserving_prodAssoc X Y Z) _ _
  let L := (tensorIso X (Y ⊗ Z)).hom.toLinearMap
  let M := (toGradedSpace.obj X ◁ (tensorIso Y Z).hom).toLinearMap
  have h₂ : L (M (Pi.single i 1 ⊗ₜ (Pi.single j 1 ⊗ₜ Pi.single l 1))) = Pi.single (i, j, l) 1 :=
    (congrArg (fun t => L (Pi.single i 1 ⊗ₜ t)) (tensorIso_single Y Z j l)).trans
      (tensorIso_single X (Y ⊗ Z) i (j, l))
  refine h₁.trans (Eq.symm ((congrArg (fun t => L (M t)) (GradedSpace.assocEquiv_tmul
    (single_mem X i 1) (single_mem Y j 1) (single_mem Z l 1))).trans ?_))
  exact (congrArg L (map_smul M _ _)).trans ((map_smul L _ _).trans (congrArg _ h₂))

theorem unitIso_one :
    (unitIso (ω := ω)).hom.toLinearMap (1 : k) = (Pi.single PUnit.unit 1 : PUnit → k) :=
  funext fun _ => (Pi.single_eq_same (M := fun _ => k) PUnit.unit 1).symm

theorem tensorIso_left_unitality (X : VecG k ω) :
    (λ_ (toGradedSpace.obj X)).hom = unitIso.hom ▷ toGradedSpace.obj X ≫
      (tensorIso (𝟙_ (VecG k ω)) X).hom ≫ toGradedSpace.map (λ_ X).hom := by
  refine GradedSpace.hom_ext (TensorProduct.ext (LinearMap.ext_ring (LinearMap.pi_ext' fun i =>
    LinearMap.ext_ring ?_)))
  have h : (toGradedSpace.map (λ_ X).hom).toLinearMap ((tensorIso (𝟙_ (VecG k ω)) X).hom.toLinearMap
      (unitIso.hom.toLinearMap (1 : k) ⊗ₜ Pi.single i 1)) =
      (((ω.1 1 1 (X.deg i))⁻¹ : kˣ) : k) • Pi.single i 1 := by
    rw [unitIso_one, tensorIso_single]
    exact toGradedSpace_map_mono _ (degPreserving_punitProd X) _ _
  exact ((GradedSpace.leftUnitor_tmul 1 (single_mem X i 1)).trans (one_smul k _)).trans h.symm

theorem tensorIso_right_unitality (X : VecG k ω) :
    (ρ_ (toGradedSpace.obj X)).hom = toGradedSpace.obj X ◁ unitIso.hom ≫
      (tensorIso X (𝟙_ (VecG k ω))).hom ≫ toGradedSpace.map (ρ_ X).hom := by
  refine GradedSpace.hom_ext (TensorProduct.ext (LinearMap.pi_ext' fun i => LinearMap.ext_ring
    (LinearMap.ext_ring ?_)))
  have h : (toGradedSpace.map (ρ_ X).hom).toLinearMap ((tensorIso X (𝟙_ (VecG k ω))).hom.toLinearMap
      (Pi.single i 1 ⊗ₜ unitIso.hom.toLinearMap (1 : k))) =
      (ω.1 (X.deg i) 1 1 : k) • Pi.single i 1 := by
    rw [unitIso_one, tensorIso_single]
    exact toGradedSpace_map_mono _ (degPreserving_prodPUnit X) _ _
  exact ((GradedSpace.rightUnitor_tmul 1 (single_mem X i 1)).trans (one_smul k _)).trans h.symm

/-- The equivalence from the matrix model of `Vec_G^ω` to graded vector spaces with associator `ω`
is monoidal. -/
instance toGradedSpaceMonoidal : (toGradedSpace (ω := ω)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := unitIso
      μIso := tensorIso
      μIso_hom_natural_left f X := by
        rw [← tensorHom_id, ← tensorHom_id, ← tensorIso_naturality, toGradedSpace.map_id]
      μIso_hom_natural_right X f := by
        rw [← id_tensorHom, ← id_tensorHom, ← tensorIso_naturality, toGradedSpace.map_id]
      associativity := tensorIso_associativity
      left_unitality := tensorIso_left_unitality
      right_unitality := tensorIso_right_unitality }

end TensorCat.VecG
