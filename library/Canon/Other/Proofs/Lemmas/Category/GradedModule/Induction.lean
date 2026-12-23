import Canon.Other.Proofs.Category.GradedModule.Restrict
import Canon.Other.Proofs.Category.GradedProjective.ToModule
import Canon.Other.Proofs.Lemmas.Category.GradedProjective.InducedLocal
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Induction of the modules of graded projectives

A map out of the module of a graded projective is a vector of homogeneous elements fixed by the
idempotent matrix. Hence a left adjoint of restriction along a multiplicative map `φ` carries the
module of the matrix `E` to that of `φ E`, whatever the adjunction.

## Main definitions

* `Canon.GradedProjective.homEquivFixed`: maps out of the module of a projective.
* `Canon.GradedProjective.homEquivFixedVectors`: maps between projectives as fixed vectors.
* `Canon.GradedProjective.restrictHomEquiv`: maps out of the induced module.
* `Canon.GradedProjective.homEquivIntoRestrict`: maps into a projective that is a restriction.
* `Canon.GradedProjective.isoMapObjOfAdjunction`: the value of a left adjoint of restriction.
-/

noncomputable section

open CategoryTheory Matrix Opposite

namespace Canon.GradedProjective

universe u v

variable {k : Type v} [CommRing k] {A : Type u} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [SetLike.GradedMonoid 𝒜] (X : GradedProjective 𝒜) (h : DirectSum.IsInternal 𝒜)

/-- The vectors of a graded module with entries of the degrees of `X`, fixed by its idempotent. -/
def fixedVectors (N : GradedLeftModule.{u} 𝒜) : Submodule k (X.index → N.carrier) where
  carrier := {v | ∀ i, v i ∈ N.piece (X.deg i) ∧ ∑ l, X.idem i l • v l = v i}
  add_mem' {v w} hv hw i := ⟨add_mem (hv i).1 (hw i).1, by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, (hv i).2, (hw i).2]⟩
  zero_mem' i := ⟨zero_mem _, by simp⟩
  smul_mem' c v hv i := ⟨Submodule.smul_mem _ c (hv i).1, by
    simp only [Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum, (hv i).2]⟩

/-- The row of the idempotent at an index, an element of its degree. -/
def row (i : X.index) : X.rowModule :=
  ⟨X.idem i, by
    show X.idem i ᵥ* X.idem = X.idem i
    conv_rhs => rw [← X.idem_mul_idem]
    rfl⟩

lemma row_mem (i : X.index) : X.row i ∈ (X.toGradedModule h).piece (X.deg i) :=
  fun j _ => X.idem_mem i j

omit [SetLike.GradedMonoid 𝒜] in
lemma sum_smul_row (v : X.rowModule) : ∑ i, v.1 i • X.row i = v := by
  refine Subtype.ext ?_
  conv_rhs => rw [← show v.1 ᵥ* X.idem = v.1 from v.2, vecMul_eq_sum]
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
  rfl

omit [SetLike.GradedMonoid 𝒜] in
/-- A linear map out of the module is known at the rows. -/
lemma map_eq_sum_row {M : Type*} [AddCommGroup M] [Module A M] (g : X.rowModule →ₗ[A] M)
    (r : X.rowModule) : g r = ∑ i, r.1 i • g (X.row i) := by
  conv_lhs => rw [← X.sum_smul_row r, map_sum]
  simp only [map_smul]

/-- The linear map out of the module with the given values at the rows. -/
def rowsMap {M : Type*} [AddCommGroup M] [Module A M] (v : X.index → M) :
    X.rowModule →ₗ[A] M where
  toFun r := ∑ i, r.1 i • v i
  map_add' r r' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a r := by simp [mul_smul, Finset.smul_sum]

/-- The map out of the module given by a fixed vector. -/
def ofFixed {N : GradedLeftModule.{u} 𝒜} (v : X.fixedVectors N) : X.toGradedModule h ⟶ N :=
  ⟨X.rowsMap v.1,
    fun {n r} hr => sum_mem fun i _ => by
      simpa using N.smul_mem (hr i trivial) (v.2 i).1⟩

/-- A map out of the module of a projective is a fixed vector, its values at the rows. -/
def homEquivFixed (N : GradedLeftModule.{u} 𝒜) :
    (X.toGradedModule h ⟶ N) ≃ₗ[k] X.fixedVectors N where
  toFun f := ⟨fun i => f.toLinearMap (X.row i), fun i => ⟨f.map_mem (X.row_mem h i),
    (X.map_eq_sum_row f.toLinearMap (X.row i)).symm⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := X.ofFixed h
  left_inv f := GradedLeftModule.hom_ext <| LinearMap.ext fun r =>
    (X.map_eq_sum_row f.toLinearMap r).symm
  right_inv v := Subtype.ext (funext fun i => (v.2 i).2)

/-- The maps between graded projectives are the maps of their modules. -/
def homEquivFixedVectors (Y : GradedProjective 𝒜) :
    (X ⟶ Y) ≃ₗ[k] X.fixedVectors (Y.toGradedModule h) where
  toFun f := ⟨fun i => (⟨matrix f i, congrFun (matrix_mul_idem f) i⟩ : Y.rowModule),
    fun i => ⟨fun j _ => matrix_mem f i j, Subtype.ext <|
      (AddSubmonoidClass.coe_finsetSum _ _).trans <| by
        refine funext fun j => ?_
        rw [Finset.sum_apply]
        exact congrFun (congrFun (idem_mul_matrix f) i) j⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := homMk (Matrix.of fun i => (v.1 i : Y.rowModule).1)
    (fun i j => (v.2 i).1 j trivial)
    (Matrix.ext fun i j => by
      have hv := congrFun (congrArg (fun r : Y.rowModule => r.1) (v.2 i).2) j
      exact (Finset.sum_apply j _ _).symm.trans
        ((congrFun (AddSubmonoidClass.coe_finsetSum _ _) j).symm.trans
          hv))
    (Matrix.ext fun i j => congrFun (v.1 i : Y.rowModule).2 j)
  left_inv _ := hom_ext rfl
  right_inv _ := rfl

/-- The maps between graded projectives, as maps of their modules. -/
def homEquivModule (Y : GradedProjective 𝒜) :
    (X ⟶ Y) ≃ₗ[k] (X.toGradedModule h ⟶ Y.toGradedModule h) :=
  (X.homEquivFixedVectors h Y).trans (X.homEquivFixed h _).symm

/-- The module of a shifted projective is the shifted module. -/
def toGradedModuleShiftIso (s : ℤ) :
    ((shift s).obj X).toGradedModule h ≅ (X.toGradedModule h).shiftBy s where
  hom := ⟨LinearMap.id, fun {n r} hr j _ => by
    show r.1 j ∈ 𝒜 (n - s - X.deg j)
    rw [sub_sub, add_comm]
    exact hr j trivial⟩
  inv := ⟨LinearMap.id, fun {n r} hr j _ => by
    show r.1 j ∈ 𝒜 (n - (X.deg j + s))
    rw [add_comm, ← sub_sub]
    exact hr j trivial⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

variable {B : Type u} [Ring B] [Algebra k B] {ℬ : ℤ → Submodule k B} [SetLike.GradedMonoid ℬ]
  (φ : A →ₙₐ[k] B) (hφ : ∀ ⦃n : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 n → φ a ∈ ℬ n)

/-- Vectors fixed by `φ E` are the vectors of the restriction fixed by `E`. -/
def fixedVectorsEquiv (N : GradedLeftModule.{u} ℬ) :
    (mapObj φ hφ X).fixedVectors N ≃ₗ[k]
      X.fixedVectors (GradedLeftModule.restrict (fun _ _ ha => hφ ha) N) where
  toFun v := ⟨fun i => ⟨v.1 i, by
      show φ 1 • v.1 i = v.1 i
      have hv := (v.2 i).2
      simp only [mapObj_idem] at hv
      calc φ 1 • v.1 i = φ 1 • ∑ l : X.index, φ (X.idem i l) • v.1 l := congrArg _ hv.symm
        _ = ∑ l : X.index, φ (X.idem i l) • v.1 l := by
          simp only [Finset.smul_sum, smul_smul, ← map_mul, one_mul]
        _ = v.1 i := hv⟩,
    fun i => ⟨(v.2 i).1, Subtype.ext (by
      refine Eq.trans ?_ (v.2 i).2
      exact AddSubmonoidClass.coe_finsetSum _ _)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨fun i => (w.1 i).1, fun i => ⟨(w.2 i).1,
    (AddSubmonoidClass.coe_finsetSum _ _).symm.trans (congrArg Subtype.val (w.2 i).2)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Maps out of the induced module are the maps into the restriction. -/
def restrictHomEquiv (h' : DirectSum.IsInternal ℬ) (N : GradedLeftModule.{u} ℬ) :
    ((mapObj φ hφ X).toGradedModule h' ⟶ N) ≃ₗ[k]
      (X.toGradedModule h ⟶ GradedLeftModule.restrict (fun _ _ ha => hφ ha) N) :=
  ((mapObj φ hφ X).homEquivFixed h' N).trans
    ((X.fixedVectorsEquiv φ hφ N).trans (X.homEquivFixed h _).symm)

lemma restrictHomEquiv_comp (h' : DirectSum.IsInternal ℬ) {N N' : GradedLeftModule.{u} ℬ}
    (f : (mapObj φ hφ X).toGradedModule h' ⟶ N) (g : N ⟶ N') :
    X.restrictHomEquiv h φ hφ h' N' (f ≫ g) = X.restrictHomEquiv h φ hφ h' N f ≫
      (GradedLeftModule.restrictFunctor fun _ _ ha => hφ ha).map g := by
  refine (X.homEquivFixed h _).injective ?_
  rw [restrictHomEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  refine Subtype.ext (funext fun i => ?_)
  show _ = ((GradedLeftModule.restrictFunctor fun _ _ ha => hφ ha).map g).toLinearMap
    (((X.homEquivFixed h _) (X.restrictHomEquiv h φ hφ h' N f)).1 i)
  rw [restrictHomEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  rfl

/-- If the module of `Y` is a shifted restriction of that of `W`, the maps into `Y` are the maps
from the induced projective into the shift of `W`. -/
def homEquivIntoRestrict (h' : DirectSum.IsInternal ℬ) {Y : GradedProjective 𝒜}
    {W : GradedProjective ℬ} {s : ℤ} (e : Y.toGradedModule h ≅
      (GradedLeftModule.restrict (fun _ _ ha => hφ ha) (W.toGradedModule h')).shiftBy s) :
    (X ⟶ Y) ≃ₗ[k] (mapObj φ hφ X ⟶ (shift s).obj W) :=
  (X.homEquivModule h Y).trans <| (Linear.homCongr k (Iso.refl _) e).trans <|
    (X.restrictHomEquiv h φ hφ h' ((W.toGradedModule h').shiftBy s)).symm.trans <|
      (Linear.homCongr k (Iso.refl _) (W.toGradedModuleShiftIso h' s).symm).trans
        ((mapObj φ hφ X).homEquivModule h' _).symm

section finite

variable [IsNoetherianRing k] [Module.Finite k B]

/-- A left adjoint of restriction carries the module of `E` to the module of `φ E`. -/
def isoMapObjOfAdjunction (h' : DirectSum.IsInternal ℬ)
    (hX : GradedLeftModule.finiteDimensional 𝒜 (X.toGradedModule h))
    {L : (GradedLeftModule.finiteDimensional.{u} 𝒜).FullSubcategory ⥤
      (GradedLeftModule.finiteDimensional.{u} ℬ).FullSubcategory}
    (adj : L ⊣ GradedLeftModule.finiteRestrictFunctor φ fun _ _ ha => hφ ha) :
    (L.obj ⟨X.toGradedModule h, hX⟩).obj ≅ (mapObj φ hφ X).toGradedModule h' :=
  let X' : (GradedLeftModule.finiteDimensional.{u} ℬ).FullSubcategory :=
    ⟨(mapObj φ hφ X).toGradedModule h', finiteDimensional_toGradedModule _ h'⟩
  let R := GradedLeftModule.finiteRestrictFunctor φ fun _ _ ha => hφ ha
  let c : (R ⋙ coyoneda.obj (op ⟨X.toGradedModule h, hX⟩)).CorepresentableBy X' :=
    { homEquiv := fun {N} =>
        { toFun := fun f => ObjectProperty.homMk (X.restrictHomEquiv h φ hφ h' N.obj f.hom)
          invFun := fun g => ObjectProperty.homMk ((X.restrictHomEquiv h φ hφ h' N.obj).symm g.hom)
          left_inv := fun f => ObjectProperty.hom_ext _ (LinearEquiv.symm_apply_apply _ _)
          right_inv := fun g => ObjectProperty.hom_ext _ (LinearEquiv.apply_symm_apply _ _) }
      homEquiv_comp := fun {N N'} g f => ObjectProperty.hom_ext _
        (X.restrictHomEquiv_comp h φ hφ h' f.hom g.hom) }
  (GradedLeftModule.finiteDimensional.{u} ℬ).ι.mapIso
    ((adj.corepresentableBy ⟨X.toGradedModule h, hX⟩).uniqueUpToIso c)

end finite

end Canon.GradedProjective

end
