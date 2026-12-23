/-
The points of the general linear group scheme of a finite-dimensional vector space.
-/
import Canon.AlgebraicGeometry.Group.Affine.Basic
import Canon.CategoryTheory.Monoidal.TensorCategory.GeneralLinear
import Canon.Lemmas.PrTensor.IndCompletion
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.LinearAlgebra.Coevaluation
import Mathlib.LinearAlgebra.Contraction

/-!
# The points of the general linear group scheme of a vector space

Let `V` be a finite-dimensional vector space over a field `k`.  Two notions of the library describe
the group scheme `GL(V)`: the algebra of functions `CategoryTheory.GeneralLinearGroupScheme`, in the
ind-completion of the finite-dimensional vector spaces, and the functor of automorphism groups
`Module.generalLinearGroupFunctor`, which sends a commutative algebra `R` to the group of
automorphisms of `R ⊗ V`.  The second is the functor of points of the first.

## Main results

* `SharedLemmasB.GeneralLinearPoints.exists_equiv_points`
-/

universe u

noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped MonObj TensorProduct ModuleCat.MonModuleEquivalenceAlgebra

namespace SharedLemmasB.GeneralLinearPoints

/-! ### Coordinates of endomorphisms after a base change -/

section Coordinates

variable {k R V J : Type*} [Field k] [CommRing R] [Algebra k R] [AddCommGroup V] [Module k V]

/-- The contraction of `R ⊗ V` with a linear form `f` on `V`: it sends `r ⊗ v` to `f(v) r`. -/
def contract (f : Module.Dual k V) : R ⊗[k] V →ₗ[R] R :=
  (TensorProduct.AlgebraTensorModule.rid k R R).toLinearMap ∘ₗ f.baseChange R

/-- The contraction of `r ⊗ v` with `f` is `f v • r`. -/
theorem contract_tmul (f : Module.Dual k V) (r : R) (v : V) : contract f (r ⊗ₜ[k] v) = f v • r :=
  rfl

/-- The contraction is additive in the linear form. -/
theorem contract_add (f g : Module.Dual k V) (t : R ⊗[k] V) :
    contract (f + g) t = contract f t + contract g t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, add_zero]
  | tmul r v => simp only [contract_tmul, LinearMap.add_apply, add_smul]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht, add_add_add_comm]

/-- The contraction is homogeneous in the linear form. -/
theorem contract_smul (c : k) (f : Module.Dual k V) (t : R ⊗[k] V) :
    contract (c • f) t = c • contract f t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | tmul r v => simp only [contract_tmul, LinearMap.smul_apply, smul_assoc]
  | add s t hs ht => rw [map_add, map_add, hs, ht, smul_add]

/-- Contractions commute with a change of the algebra. -/
theorem contract_rTensor {S : Type*} [CommRing S] [Algebra k S] (g : R →ₐ[k] S)
    (f : Module.Dual k V) (t : R ⊗[k] V) :
    contract f (g.toLinearMap.rTensor V t) = g (contract f t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r v => exact (map_smul g (f v) r).symm
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]

/-- An element of `R ⊗ V` is the sum of its contractions with a basis. -/
theorem sum_contract_tmul [Fintype J] (b : Module.Basis J k V) (t : R ⊗[k] V) :
    ∑ i, contract (b.coord i) t ⊗ₜ[k] b i = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul, Finset.sum_const_zero]
  | tmul r v =>
    simp only [contract_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
    exact congrArg (r ⊗ₜ[k] ·) (b.sum_repr v)
  | add s t hs ht =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hs, ht]

/-- The coordinates of an endomorphism `A` of `R ⊗ V`: the value at `f ⊗ v` is the contraction of
`A (1 ⊗ v)` with `f`. -/
def coord (A : Module.End R (R ⊗[k] V)) : Module.Dual k V ⊗[k] V →ₗ[k] R :=
  TensorProduct.lift (LinearMap.mk₂ k (fun f v => contract f (A (1 ⊗ₜ[k] v)))
    (fun f g v => contract_add f g _) (fun c f v => contract_smul c f _)
    (fun f v w => by rw [TensorProduct.tmul_add, map_add, map_add])
    fun c f v => by
      rw [TensorProduct.tmul_smul, ← algebraMap_smul R c, map_smul, map_smul, algebraMap_smul])

/-- The coordinate of `A` at `f ⊗ v` is the contraction of `A (1 ⊗ v)` with `f`. -/
theorem coord_tmul (A : Module.End R (R ⊗[k] V)) (f : Module.Dual k V) (v : V) :
    coord A (f ⊗ₜ[k] v) = contract f (A (1 ⊗ₜ[k] v)) :=
  rfl

variable [Fintype J]

/-- The image of `1 ⊗ v` under an endomorphism, in terms of its coordinates. -/
theorem apply_one_tmul (b : Module.Basis J k V) (A : Module.End R (R ⊗[k] V)) (v : V) :
    A (1 ⊗ₜ[k] v) = ∑ i, coord A (b.coord i ⊗ₜ[k] v) ⊗ₜ[k] b i :=
  (sum_contract_tmul b _).symm

/-- The coordinates of a composite. -/
theorem coord_mul_tmul (b : Module.Basis J k V) (A B : Module.End R (R ⊗[k] V))
    (f : Module.Dual k V) (v : V) :
    coord (A * B) (f ⊗ₜ[k] v) =
      ∑ i, coord A (f ⊗ₜ[k] b i) * coord B (b.coord i ⊗ₜ[k] v) := by
  rw [coord_tmul, Module.End.mul_apply, apply_one_tmul b B, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : coord B (b.coord i ⊗ₜ[k] v) ⊗ₜ[k] b i =
      coord B (b.coord i ⊗ₜ[k] v) • ((1 : R) ⊗ₜ[k] b i) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h, map_smul, map_smul, smul_eq_mul, mul_comm]
  rfl

/-- The coordinates of the identity. -/
theorem coord_one_tmul (f : Module.Dual k V) (v : V) :
    coord (1 : Module.End R (R ⊗[k] V)) (f ⊗ₜ[k] v) = f v • (1 : R) :=
  rfl

/-- The endomorphism with given coordinates. -/
def ofCoord (b : Module.Basis J k V) (x : Module.Dual k V ⊗[k] V →ₗ[k] R) :
    Module.End R (R ⊗[k] V) :=
  LinearMap.liftBaseChange R (∑ i, (TensorProduct.mk k R V).flip (b i) ∘ₗ x ∘ₗ
    TensorProduct.mk k _ V (b.coord i))

/-- The value at `1 ⊗ v` of the endomorphism with given coordinates, as a sum over a basis. -/
theorem ofCoord_one_tmul (b : Module.Basis J k V) (x : Module.Dual k V ⊗[k] V →ₗ[k] R) (v : V) :
    ofCoord b x (1 ⊗ₜ[k] v) = ∑ i, x (b.coord i ⊗ₜ[k] v) ⊗ₜ[k] b i := by
  rw [ofCoord, LinearMap.liftBaseChange_tmul, one_smul, LinearMap.sum_apply]
  rfl

/-- The endomorphism with given coordinates has these coordinates. -/
theorem coord_ofCoord (b : Module.Basis J k V) (x : Module.Dual k V ⊗[k] V →ₗ[k] R) :
    coord (ofCoord b x) = x := by
  refine TensorProduct.ext' fun f v => ?_
  rw [coord_tmul, ofCoord_one_tmul, map_sum]
  simp only [contract_tmul, ← map_smul, TensorProduct.smul_tmul', ← map_sum,
    ← TensorProduct.sum_tmul]
  exact congrArg (fun g => x (g ⊗ₜ[k] v)) (b.sum_dual_apply_smul_coord f)

/-- An endomorphism is determined by its coordinates. -/
theorem coord_injective (b : Module.Basis J k V) :
    Function.Injective (coord : Module.End R (R ⊗[k] V) → Module.Dual k V ⊗[k] V →ₗ[k] R) := by
  intro A B h
  refine TensorProduct.AlgebraTensorModule.ext fun r v => ?_
  have hr : r ⊗ₜ[k] v = r • ((1 : R) ⊗ₜ[k] v) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hr, map_smul, map_smul, apply_one_tmul b A, apply_one_tmul b B, h]

end Coordinates

/-! ### The relations -/

variable (k : Type u) [Field k]

/-- The inclusion of the finite-dimensional vector spaces in all vector spaces. -/
abbrev incl : FGModuleCat.{u} k ⥤ ModuleCat.{u} k := (ModuleCat.isFG k).ι

/-- The category of all vector spaces is the ind-completion of the finite-dimensional ones. -/
theorem isIndCompletion_incl : PrTensor.IsIndCompletion (incl k) where
  full := inferInstanceAs (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).Full
  faithful := inferInstanceAs (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).Faithful
  isFinitelyPresentable_obj X := PrTensorLemmas.isFinitelyPresentable_of_finite k X.obj
  hasFilteredColimits := inferInstance
  exists_isColimit Y :=
    let ⟨J, hJ, hJ', F, c, hc, h⟩ := PrTensorLemmas.exists_filtered_isColimit_fgModuleCat k Y
    ⟨J, hJ, hJ', F, c, hc, ⟨CategoryTheory.eqToIso h⟩⟩

variable {k} (V : FGModuleCat.{u} k)

/-- The basis of a finite-dimensional vector space that the coevaluation uses. -/
abbrev basis : Module.Basis (Module.Basis.ofVectorSpaceIndex k V) k V :=
  Module.Basis.ofVectorSpace k V

/-- The coevaluation, put into the middle of `f ⊗ v`, gives the sum of the `(f ⊗ e_i) ⊗ (e_i* ⊗ v)`
over a basis. -/
theorem glComul_aux (f : Module.Dual k V) (v : V) :
    ((TensorProduct.assoc k (Module.Dual k V) V (Module.Dual k V ⊗[k] V)).symm.toLinearMap ∘ₗ
      LinearMap.lTensor (Module.Dual k V)
        ((TensorProduct.assoc k V (Module.Dual k V) V).toLinearMap ∘ₗ
          LinearMap.rTensor V (coevaluation k V) ∘ₗ (TensorProduct.lid k V).symm.toLinearMap))
      (f ⊗ₜ[k] v) = ∑ i, (f ⊗ₜ[k] basis V i) ⊗ₜ[k] ((basis V).coord i ⊗ₜ[k] v) := by
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
  rw [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul, coevaluation_apply_one,
    TensorProduct.sum_tmul, map_sum, TensorProduct.tmul_sum, map_sum]
  rfl

/-- The morphism `δ` of `V` sends `f ⊗ v` to `∑ (f ⊗ bᵢ) ⊗ (bⁱ ⊗ v)`. -/
theorem map_glComul (f : Module.Dual k V) (v : V) :
    ((incl k).map (glComul V)).hom (f ⊗ₜ[k] v) =
      ∑ i, (f ⊗ₜ[k] basis V i) ⊗ₜ[k] ((basis V).coord i ⊗ₜ[k] v) :=
  glComul_aux V f v

/-- A commutative algebra as a commutative algebra of the category of vector spaces. -/
def ofCommAlg (R : CommAlgCat.{u} k) : CommMon (ModuleCat.{u} k) :=
  letI : MonObj (ModuleCat.of k R) :=
    ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k R)
  letI : IsCommMonObj (ModuleCat.of k R) :=
    ⟨ModuleCat.hom_ext (TensorProduct.ext' fun a b => mul_comm b a)⟩
  ⟨ModuleCat.of k R⟩

/-- A homomorphism of commutative algebras as a morphism of the category of vector spaces. -/
def mapCommAlg {R S : CommAlgCat.{u} k} (g : R ⟶ S) : ofCommAlg R ⟶ ofCommAlg S :=
  CommMon.homMk (Mon.Hom.mk' (ModuleCat.ofHom g.hom.toLinearMap)
    (ModuleCat.hom_ext (LinearMap.ext_ring (by
      change g.hom (algebraMap k R 1) = algebraMap k S 1
      rw [map_one, map_one, map_one])))
    (ModuleCat.hom_ext (TensorProduct.ext' fun p q => map_mul g.hom p q)))

variable {V} {R : CommAlgCat.{u} k}

/-- The morphism from `V* ⊗ V` to `R` given by the coordinates of an endomorphism of `R ⊗ V`. -/
def coordHom (A : Module.End R (R ⊗[k] V)) : (incl k).obj (Vᘁ ⊗ V) ⟶ (ofCommAlg R).X :=
  ModuleCat.ofHom (coord A)

/-- The right side of the relations, at `f ⊗ v`: the coordinates of the identity. -/
theorem evaluation_unit_apply (f : Module.Dual k V) (v : V) :
    ((incl k).map (ε_ V Vᘁ) ≫ Functor.OplaxMonoidal.η (incl k) ≫ η[(ofCommAlg R).X]).hom
      (f ⊗ₜ[k] v) = coord (1 : Module.End R (R ⊗[k] V)) (f ⊗ₜ[k] v) :=
  Algebra.algebraMap_eq_smul_one (A := R) (f v)

/-- The first relation of the general linear group scheme, for the coordinates of two
endomorphisms: the product is the identity. -/
theorem comul_iff (A B : Module.End R (R ⊗[k] V)) :
    (incl k).map (glComul V) ≫ Functor.OplaxMonoidal.δ (incl k) _ _ ≫
        (coordHom A ⊗ₘ coordHom B) ≫ μ[(ofCommAlg R).X] =
      (incl k).map (ε_ V Vᘁ) ≫ Functor.OplaxMonoidal.η (incl k) ≫ η[(ofCommAlg R).X] ↔
    A * B = 1 := by
  have h1 : ∀ (f : Module.Dual k V) (v : V), ((incl k).map (glComul V) ≫
      Functor.OplaxMonoidal.δ (incl k) _ _ ≫ (coordHom A ⊗ₘ coordHom B) ≫
        μ[(ofCommAlg R).X]).hom (f ⊗ₜ[k] v) = coord (A * B) (f ⊗ₜ[k] v) := by
    intro f v
    change μ[(ofCommAlg R).X].hom ((coordHom A ⊗ₘ coordHom B).hom
      (((incl k).map (glComul V)).hom (f ⊗ₜ[k] v))) = _
    rw [map_glComul, coord_mul_tmul (basis V)]
    exact map_sum (μ[(ofCommAlg R).X].hom ∘ₗ (coordHom A ⊗ₘ coordHom B).hom) _ _
  constructor
  · intro h
    refine coord_injective (basis V) (TensorProduct.ext' fun f v => ?_)
    exact ((h1 f v).symm.trans (congrArg (fun g => g.hom (f ⊗ₜ[k] v)) h)).trans
      (evaluation_unit_apply f v)
  · intro h
    refine ModuleCat.hom_ext (TensorProduct.ext' fun f v => ?_)
    exact (h1 f v).trans ((congrArg (fun C => coord C (f ⊗ₜ[k] v)) h).trans
      (evaluation_unit_apply f v).symm)

/-- The second relation of the general linear group scheme, for the coordinates of two
endomorphisms: the product in the other order is the identity. -/
theorem comul_braiding_iff (A B : Module.End R (R ⊗[k] V)) :
    (incl k).map (glComul V ≫ (β_ _ _).hom) ≫ Functor.OplaxMonoidal.δ (incl k) _ _ ≫
        (coordHom A ⊗ₘ coordHom B) ≫ μ[(ofCommAlg R).X] =
      (incl k).map (ε_ V Vᘁ) ≫ Functor.OplaxMonoidal.η (incl k) ≫ η[(ofCommAlg R).X] ↔
    B * A = 1 := by
  have h1 : ∀ (f : Module.Dual k V) (v : V), ((incl k).map (glComul V ≫ (β_ _ _).hom) ≫
      Functor.OplaxMonoidal.δ (incl k) _ _ ≫ (coordHom A ⊗ₘ coordHom B) ≫
        μ[(ofCommAlg R).X]).hom (f ⊗ₜ[k] v) = coord (B * A) (f ⊗ₜ[k] v) := by
    intro f v
    change μ[(ofCommAlg R).X].hom ((coordHom A ⊗ₘ coordHom B).hom
      ((β_ ((incl k).obj (Vᘁ ⊗ V)) ((incl k).obj (Vᘁ ⊗ V))).hom.hom
        (((incl k).map (glComul V)).hom (f ⊗ₜ[k] v)))) = _
    rw [map_glComul, coord_mul_tmul (basis V)]
    exact (map_sum (μ[(ofCommAlg R).X].hom ∘ₗ (coordHom A ⊗ₘ coordHom B).hom ∘ₗ
      (β_ ((incl k).obj (Vᘁ ⊗ V)) ((incl k).obj (Vᘁ ⊗ V))).hom.hom) _ _).trans
        (Finset.sum_congr rfl fun i _ =>
          mul_comm (coord A ((basis V).coord i ⊗ₜ[k] v)) (coord B (f ⊗ₜ[k] basis V i)))
  constructor
  · intro h
    refine coord_injective (basis V) (TensorProduct.ext' fun f v => ?_)
    exact ((h1 f v).symm.trans (congrArg (fun g => g.hom (f ⊗ₜ[k] v)) h)).trans
      (evaluation_unit_apply f v)
  · intro h
    refine ModuleCat.hom_ext (TensorProduct.ext' fun f v => ?_)
    exact (h1 f v).trans ((congrArg (fun C => coord C (f ⊗ₜ[k] v)) h).trans
      (evaluation_unit_apply f v).symm)

/-- The relations of the general linear group scheme say that two endomorphisms are inverse to each
other. -/
theorem rel_iff (A B : Module.End R (R ⊗[k] V)) :
    GeneralLinearGroupScheme.Rel (incl k) V (ofCommAlg R) (coordHom A) (coordHom B) ↔
      A * B = 1 ∧ B * A = 1 :=
  and_congr (comul_iff A B) (comul_braiding_iff A B)

/-! ### The points -/

section Points

variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type (u + 1)} [Category.{u} D] [MonoidalCategory D] [SymmetricCategory D]
  {I : C ⥤ D} [I.Braided] {W : C} [HasRightDual W]

/-- A homomorphism of algebras keeps the relations of the general linear group scheme. -/
theorem rel_comp {A B : CommMon D} {x y : I.obj (Wᘁ ⊗ W) ⟶ A.X}
    (h : GeneralLinearGroupScheme.Rel I W A x y) (g : A.X ⟶ B.X) [IsMonHom g] :
    GeneralLinearGroupScheme.Rel I W B (x ≫ g) (y ≫ g) := by
  have hg : ((x ≫ g) ⊗ₘ (y ≫ g)) ≫ μ[B.X] = ((x ⊗ₘ y) ≫ μ[A.X]) ≫ g := by
    rw [← tensorHom_comp_tensorHom, Category.assoc, Category.assoc, IsMonHom.mul_hom]
  refine ⟨?_, ?_⟩
  · have h1 := congrArg (· ≫ g) h.1
    simp only [Category.assoc, IsMonHom.one_hom] at h1
    simpa only [hg, Category.assoc] using h1
  · have h2 := congrArg (· ≫ g) h.2
    simp only [Category.assoc, IsMonHom.one_hom] at h2
    simpa only [hg, Category.assoc] using h2

variable [∀ X : D, PreservesFilteredColimitsOfSize.{u, u} (tensorLeft X)]
  {hI : PrTensor.IsIndCompletion I} (G : GeneralLinearGroupScheme I W hI)

/-- The matrix of coordinates of the inverse of a point. -/
abbrev inverseCoordinates {B : CommMon D} (φ : G.functions ⟶ B) : I.obj (Wᘁ ⊗ W) ⟶ B.X :=
  G.inr ≫ G.proj.hom.hom ≫ φ.hom.hom

/-- The two matrices of coordinates of a point satisfy the relations. -/
theorem rel_coordinates {B : CommMon D} (φ : G.functions ⟶ B) :
    GeneralLinearGroupScheme.Rel I W B (G.coordinates φ) (inverseCoordinates G φ) :=
  (congrArg₂ (GeneralLinearGroupScheme.Rel I W B) (Category.assoc _ _ _)
    (Category.assoc _ _ _)).mp
      (@rel_comp _ _ _ _ _ _ _ _ _ _ _ _ _ B _ _ G.rel φ.hom.hom φ.hom.isMonHom_hom)

/-- Two matrices that satisfy the relations are those of exactly one point. -/
theorem existsUnique_point {B : CommMon D} {x y : I.obj (Wᘁ ⊗ W) ⟶ B.X}
    (h : GeneralLinearGroupScheme.Rel I W B x y) :
    ∃! φ : G.functions ⟶ B, G.coordinates φ = x ∧ inverseCoordinates G φ = y := by
  obtain ⟨ψ, ⟨hx, hy⟩, hψ⟩ := G.existsUnique_desc B x y
  obtain ⟨φ, hφ, hu⟩ := G.existsUnique_lift B ψ (hx.symm ▸ hy.symm ▸ h)
  subst hφ
  exact ⟨φ, ⟨hx, hy⟩, fun φ' h' => hu φ' (hψ _ h')⟩

end Points

/-- The value at `1 ⊗ v` of an endomorphism after a change of the algebra. -/
theorem baseChange_one_tmul {S : CommAlgCat.{u} k} (g : R →ₐ[k] S) (A : Module.End R (R ⊗[k] V))
    (v : V) : Module.End.baseChangeAlgHom g A (1 ⊗ₜ[k] v) =
      g.toLinearMap.rTensor V (A (1 ⊗ₜ[k] v)) :=
  one_smul S (g.toLinearMap.rTensor V (A (1 ⊗ₜ[k] v)))

variable (G : GeneralLinearGroupScheme (incl k) V (isIndCompletion_incl k))

/-- The endomorphism of `R ⊗ V` with the coordinates of a morphism from `V* ⊗ V` to `R`. -/
def ofHom (x : (incl k).obj (Vᘁ ⊗ V) ⟶ (ofCommAlg R).X) : Module.End R (R ⊗[k] V) :=
  ofCoord (R := R) (basis V) x.hom

/-- The endomorphism with the coordinates of a morphism has these coordinates. -/
theorem coordHom_ofHom (x : (incl k).obj (Vᘁ ⊗ V) ⟶ (ofCommAlg R).X) : coordHom (ofHom x) = x :=
  ModuleCat.hom_ext (coord_ofCoord (R := R) (basis V) x.hom)

/-- The automorphism of `R ⊗ V` given by a point of the general linear group scheme. -/
def unitOfPoint (φ : G.functions ⟶ ofCommAlg R) : (Module.End R (R ⊗[k] V))ˣ :=
  have h : GeneralLinearGroupScheme.Rel (incl k) V (ofCommAlg R)
      (coordHom (ofHom (G.coordinates φ))) (coordHom (ofHom (inverseCoordinates G φ))) := by
    rw [coordHom_ofHom, coordHom_ofHom]
    exact rel_coordinates G φ
  ⟨ofHom (G.coordinates φ), ofHom (inverseCoordinates G φ), ((rel_iff _ _).1 h).1,
    ((rel_iff _ _).1 h).2⟩

/-- The automorphism given by a point has the coordinates of the point. -/
theorem coordHom_unitOfPoint (φ : G.functions ⟶ ofCommAlg R) :
    coordHom (unitOfPoint G φ : Module.End R (R ⊗[k] V)) = G.coordinates φ :=
  coordHom_ofHom _

/-- The points with values in `R` are the automorphisms of `R ⊗ V`. -/
theorem bijective_unitOfPoint :
    Function.Bijective (unitOfPoint G : (G.functions ⟶ ofCommAlg R) → _) := by
  constructor
  · intro φ ψ h
    have hx := congrArg (fun u : (Module.End R (R ⊗[k] V))ˣ => coordHom u.1) h
    have hy := congrArg (fun u : (Module.End R (R ⊗[k] V))ˣ => coordHom u.2) h
    exact (existsUnique_point G (rel_coordinates G ψ)).unique
      ⟨(coordHom_ofHom _).symm.trans (hx.trans (coordHom_ofHom _)),
        (coordHom_ofHom _).symm.trans (hy.trans (coordHom_ofHom _))⟩ ⟨rfl, rfl⟩
  · intro u
    obtain ⟨φ, ⟨hx, -⟩, -⟩ := existsUnique_point G
      ((rel_iff (u : Module.End R (R ⊗[k] V)) (↑u⁻¹)).2 ⟨u.mul_inv, u.inv_mul⟩)
    refine ⟨φ, Units.ext (coord_injective (basis V) ?_)⟩
    exact congrArg ModuleCat.Hom.hom ((coordHom_unitOfPoint G φ).trans hx)

/-- The general linear group of a finite-dimensional vector space as a functor is the functor of
points of the general linear group scheme: for every commutative algebra `R`, the homomorphisms from
the algebra of functions to `R` correspond to the automorphisms of `R ⊗ V`, naturally in `R`, and
the matrix of coordinates of a homomorphism is the matrix of the automorphism. -/
theorem exists_equiv_points :
    ∃ e : ∀ R : CommAlgCat.{u} k,
      (G.functions ⟶ ofCommAlg R) ≃ (Module.generalLinearGroupFunctor k V).obj R,
      (∀ (R : CommAlgCat.{u} k) (φ : G.functions ⟶ ofCommAlg R) (f : Module.Dual k V) (v : V),
        contract f ((e R φ).val (1 ⊗ₜ[k] v)) = (G.coordinates φ).hom (f ⊗ₜ[k] v)) ∧
      ∀ {R S : CommAlgCat.{u} k} (g : R ⟶ S) (φ : G.functions ⟶ ofCommAlg R),
        e S (φ ≫ mapCommAlg g) = (Module.generalLinearGroupFunctor k V).map g (e R φ) := by
  refine ⟨fun R => Equiv.ofBijective _ (bijective_unitOfPoint G), fun R φ f v => ?_, ?_⟩
  · exact congrArg (fun x => x.hom (f ⊗ₜ[k] v)) (coordHom_unitOfPoint G φ)
  · intro R S g φ
    refine Units.ext (coord_injective (basis V) (TensorProduct.ext' fun f v => ?_))
    have h1 : coord (unitOfPoint G (φ ≫ mapCommAlg g)).val (f ⊗ₜ[k] v) =
        g.hom (coord (unitOfPoint G φ).val (f ⊗ₜ[k] v)) := by
      have hφ := congrArg (fun x => x.hom (f ⊗ₜ[k] v)) (coordHom_unitOfPoint G φ)
      exact (congrArg (fun x => x.hom (f ⊗ₜ[k] v))
        (coordHom_unitOfPoint G (φ ≫ mapCommAlg g))).trans (congrArg g.hom hφ).symm
    refine h1.trans ((contract_rTensor g.hom f _).symm.trans ?_)
    exact congrArg (contract f) (baseChange_one_tmul g.hom (unitOfPoint G φ).val v).symm

end SharedLemmasB.GeneralLinearPoints
