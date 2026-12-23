import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Submodules and their maps under an equivalence semilinear for a ring isomorphism

An additive equivalence `e` of modules that is semilinear for a ring isomorphism `σ` carries
submodules to submodules, simple ones to simple ones, and linear maps to linear maps. If the
modules are complex vector spaces on which `σ` acts through complex conjugation, the dimensions
of the spaces of linear maps are kept.

* `Subfactor.SemilinearTransport.mapSubmodule`: the image of a submodule.
* `Subfactor.SemilinearTransport.isSimpleModule_mapSubmodule_iff`,
  `Subfactor.SemilinearTransport.nonempty_linearEquiv_mapSubmodule_iff`,
  `Subfactor.SemilinearTransport.finrank_hom_mapSubmodule`: what is kept.
-/

open scoped ComplexConjugate

namespace Subfactor.SemilinearTransport

variable {R : Type*} [Ring R] {R' : Type*} [Ring R']
  {X : Type*} [AddCommGroup X] [Module R X] {X' : Type*} [AddCommGroup X'] [Module R' X']
  (σ : R ≃+* R') (e : X ≃+ X') (he : ∀ (c : R) (x : X), e (c • x) = σ c • e x)

include he in
/-- The inverse of an equivalence semilinear for `σ` is semilinear for `σ⁻¹`. -/
theorem symm_smul (c : R') (y : X') : e.symm (c • y) = σ.symm c • e.symm y := by
  apply e.injective
  rw [he, e.apply_symm_apply, e.apply_symm_apply, σ.apply_symm_apply]

/-- The image of a submodule. -/
def mapSubmodule (S : Submodule R X) : Submodule R' X' where
  carrier := {y | e.symm y ∈ S}
  add_mem' := fun {x y} hx hy => by
    show e.symm (x + y) ∈ S
    rw [map_add]
    exact S.add_mem hx hy
  zero_mem' := by
    show e.symm 0 ∈ S
    rw [map_zero]
    exact S.zero_mem
  smul_mem' := fun c y hy => by
    show e.symm (c • y) ∈ S
    rw [symm_smul σ e he]
    exact S.smul_mem _ hy

/-- Membership in the image. -/
theorem mem_mapSubmodule {S : Submodule R X} {y : X'} :
    y ∈ mapSubmodule σ e he S ↔ e.symm y ∈ S :=
  Iff.rfl

/-- The image of a member is a member of the image. -/
theorem apply_mem_mapSubmodule {S : Submodule R X} {x : X} (hx : x ∈ S) :
    e x ∈ mapSubmodule σ e he S := by
  rw [mem_mapSubmodule, e.symm_apply_apply]
  exact hx

/-- The images of submodules form an isomorphism of lattices. -/
def submoduleOrderIso : Submodule R X ≃o Submodule R' X' where
  toFun := mapSubmodule σ e he
  invFun := mapSubmodule σ.symm e.symm (symm_smul σ e he)
  left_inv S := Submodule.ext fun x => by
    rw [mem_mapSubmodule, mem_mapSubmodule, AddEquiv.symm_symm, e.symm_apply_apply]
  right_inv S := Submodule.ext fun y => by
    rw [mem_mapSubmodule, mem_mapSubmodule, AddEquiv.symm_symm, e.apply_symm_apply]
  map_rel_iff' := by
    intro S T
    refine ⟨fun h x hx => ?_, fun h y hy => h hy⟩
    have h1 : e x ∈ mapSubmodule σ e he T := h (apply_mem_mapSubmodule σ e he hx)
    rwa [mem_mapSubmodule, e.symm_apply_apply] at h1

/-- The image is simple exactly when the submodule is. -/
theorem isSimpleModule_mapSubmodule_iff (S : Submodule R X) :
    IsSimpleModule R' (mapSubmodule σ e he S) ↔ IsSimpleModule R S := by
  rw [isSimpleModule_iff_isAtom, isSimpleModule_iff_isAtom]
  exact OrderIso.isAtom_iff (submoduleOrderIso σ e he) S

/-- The image of a span is the span of the image. -/
theorem mapSubmodule_span (s : Set X) :
    mapSubmodule σ e he (Submodule.span R s) = Submodule.span R' (e '' s) := by
  refine le_antisymm (fun y hy => ?_) (Submodule.span_le.2 ?_)
  · have h1 : ∀ x ∈ Submodule.span R s, e x ∈ Submodule.span R' (e '' s) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span (Set.mem_image_of_mem e hx)
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [he]; exact Submodule.smul_mem _ _ hx
    have h2 := h1 _ hy
    rwa [e.apply_symm_apply] at h2
  · rintro _ ⟨x, hx, rfl⟩
    exact apply_mem_mapSubmodule σ e he (Submodule.subset_span hx)

/-- A submodule and its image. -/
def subEquiv (S : Submodule R X) : S ≃+ mapSubmodule σ e he S where
  toFun x := ⟨e x, apply_mem_mapSubmodule σ e he x.2⟩
  invFun y := ⟨e.symm y, y.2⟩
  map_add' x y := Subtype.ext (map_add e (x : X) (y : X))
  left_inv x := Subtype.ext (e.symm_apply_apply (x : X))
  right_inv y := Subtype.ext (e.apply_symm_apply (y : X'))

/-- The equivalence with the image is semilinear. -/
theorem subEquiv_smul (S : Submodule R X) (c : R) (x : S) :
    subEquiv σ e he S (c • x) = σ c • subEquiv σ e he S x :=
  Subtype.ext (he c (x : X))

/-- The inverse of the equivalence with the image is semilinear. -/
theorem subEquiv_symm_smul (S : Submodule R X) (c : R') (y : mapSubmodule σ e he S) :
    (subEquiv σ e he S).symm (c • y) = σ.symm c • (subEquiv σ e he S).symm y :=
  Subtype.ext (symm_smul σ e he c (y : X'))

variable {Y : Type*} [AddCommGroup Y] [Module R Y] {Y' : Type*} [AddCommGroup Y'] [Module R' Y']
  (e₂ : Y ≃+ Y') (he₂ : ∀ (c : R) (y : Y), e₂ (c • y) = σ c • e₂ y)

/-- Linear maps between submodules and between their images. -/
def homEquiv (S : Submodule R X) (T : Submodule R Y) :
    (S →ₗ[R] T) ≃+ (mapSubmodule σ e he S →ₗ[R'] mapSubmodule σ e₂ he₂ T) where
  toFun f :=
    { toFun := fun y => subEquiv σ e₂ he₂ T (f ((subEquiv σ e he S).symm y))
      map_add' := fun y z => by rw [map_add, map_add, map_add]
      map_smul' := fun c y => by
        rw [subEquiv_symm_smul, map_smul, subEquiv_smul, σ.apply_symm_apply, RingHom.id_apply] }
  invFun g :=
    { toFun := fun x => (subEquiv σ e₂ he₂ T).symm (g (subEquiv σ e he S x))
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      map_smul' := fun c x => by
        rw [subEquiv_smul, map_smul, subEquiv_symm_smul, σ.symm_apply_apply, RingHom.id_apply] }
  left_inv f := LinearMap.ext fun x => by
    show (subEquiv σ e₂ he₂ T).symm (subEquiv σ e₂ he₂ T
      (f ((subEquiv σ e he S).symm (subEquiv σ e he S x)))) = f x
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  right_inv g := LinearMap.ext fun y => by
    show subEquiv σ e₂ he₂ T ((subEquiv σ e₂ he₂ T).symm
      (g (subEquiv σ e he S ((subEquiv σ e he S).symm y)))) = g y
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  map_add' f g := LinearMap.ext fun y => by
    show subEquiv σ e₂ he₂ T ((f + g) ((subEquiv σ e he S).symm y)) = _
    rw [LinearMap.add_apply, map_add]
    rfl

/-- Isomorphic submodules have isomorphic images. -/
theorem nonempty_linearEquiv_mapSubmodule {S : Submodule R X} {T : Submodule R Y}
    (f : S ≃ₗ[R] T) :
    Nonempty (mapSubmodule σ e he S ≃ₗ[R'] mapSubmodule σ e₂ he₂ T) := by
  refine ⟨{ ((subEquiv σ e he S).symm.trans f.toAddEquiv).trans (subEquiv σ e₂ he₂ T) with
    map_smul' := fun c y => ?_ }⟩
  show subEquiv σ e₂ he₂ T (f ((subEquiv σ e he S).symm (c • y))) =
    c • subEquiv σ e₂ he₂ T (f ((subEquiv σ e he S).symm y))
  rw [subEquiv_symm_smul, map_smul, subEquiv_smul, σ.apply_symm_apply]

/-- Two images are isomorphic exactly when the submodules are. -/
theorem nonempty_linearEquiv_mapSubmodule_iff (S : Submodule R X) (T : Submodule R Y) :
    Nonempty (mapSubmodule σ e he S ≃ₗ[R'] mapSubmodule σ e₂ he₂ T) ↔
      Nonempty (S ≃ₗ[R] T) := by
  refine ⟨fun ⟨g⟩ => ?_, fun ⟨f⟩ => nonempty_linearEquiv_mapSubmodule σ e he e₂ he₂ f⟩
  refine ⟨{ ((subEquiv σ e he S).trans g.toAddEquiv).trans (subEquiv σ e₂ he₂ T).symm with
    map_smul' := fun c x => ?_ }⟩
  show (subEquiv σ e₂ he₂ T).symm (g (subEquiv σ e he S (c • x))) =
    c • (subEquiv σ e₂ he₂ T).symm (g (subEquiv σ e he S x))
  rw [subEquiv_smul, map_smul, subEquiv_symm_smul, σ.symm_apply_apply]

section Complex

variable [Algebra ℂ R] [Algebra ℂ R'] [Module ℂ Y] [IsScalarTower ℂ R Y] [Module ℂ Y']
  [IsScalarTower ℂ R' Y']

/-- If the target equivalence is conjugate-linear over `ℂ`, the spaces of linear maps between two
submodules and between their images have the same dimension. -/
theorem finrank_hom_mapSubmodule (hc : ∀ (z : ℂ) (y : Y), e₂ (z • y) = conj z • e₂ y)
    (S : Submodule R X) (T : Submodule R Y) :
    Module.finrank ℂ (mapSubmodule σ e he S →ₗ[R'] mapSubmodule σ e₂ he₂ T) =
      Module.finrank ℂ (S →ₗ[R] T) := by
  have h := lift_rank_eq_of_equiv_equiv (starRingEnd ℂ) (homEquiv σ e he e₂ he₂ S T)
    (starRingAut (R := ℂ)).bijective (fun z f => LinearMap.ext fun y => Subtype.ext (hc z _))
  have h2 := congrArg Cardinal.toNat h
  rw [Cardinal.toNat_lift, Cardinal.toNat_lift] at h2
  exact h2.symm

end Complex

end Subfactor.SemilinearTransport
