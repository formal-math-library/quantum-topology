/-
The symmetric monoidal functor of a spin topological quantum field theory.
-/
import Canon.Bordism.SpinP1TQFT
import Canon.Lemmas.Bordism.SpinP1.Monoidal
import Canon.Lemmas.TensorCat.SVecInvolution

/-!
# The functor of a spin topological quantum field theory

A spin topological quantum field theory on surfaces and bordisms with `p₁`-structure is a symmetric
monoidal functor from the category of these surfaces to super vector spaces.

## Main definitions

* `BordismB.SpinP1TQFT.toFunctor Z`: the functor.
* `BordismB.SpinP1TQFT.braided_toFunctor Z`: its symmetric monoidal structure.
-/

open CategoryTheory MonoidalCategory TensorCat
open BordismB.SpinP1Surface (homMk homMk_surjective sumHom ofDiffeo)
open scoped TensorProduct Manifold ContDiff

noncomputable section

namespace BordismB.SpinP1TQFT

variable (Z : SpinP1TQFT)

instance (S : SpinP1Surface) : FiniteDimensional ℂ (Z.space S) := Z.finiteDimensional S

/-- The functor of a theory: a surface goes to its space with the involution, and the class of a
bordism to the map of the bordism. -/
def toFunctor : SpinP1Surface ⥤ SVec.1 where
  obj S := SVec.ofInvolution (Z.space S) (Z.parity S) (Z.parity_parity S)
  map {S T} := Quotient.lift (fun W => SVec.homOfEven (X := SVec.ofInvolution _ _ _)
      (Y := SVec.ofInvolution _ _ _) (Z.map W) fun x =>
        (congrArg (Z.map W) (SVec.parity_ofInvolution (Z.parity_parity S) x)).trans
          ((Z.map_parity W x).trans (SVec.parity_ofInvolution (Z.parity_parity T) _).symm))
    fun W W' h => SVec.hom_ext fun x => LinearMap.congr_fun (Z.map_congr W W' h) x
  map_id S := by
    obtain ⟨W, hW, e⟩ := Z.map_cylinder S
    have h : 𝟙 S = homMk W := ((hW.homMk_eq (.refl S)).trans (SpinP1Surface.ofDiffeo_refl S _)).symm
    rw [h]
    exact SVec.hom_ext fun x => LinearMap.congr_fun e x
  map_comp f g := by
    obtain ⟨W, rfl⟩ := homMk_surjective f
    obtain ⟨V, rfl⟩ := homMk_surjective g
    obtain ⟨X, _, _, hX⟩ := W.exists_isGluing V
    rw [← hX.homMk_eq]
    exact SVec.hom_ext fun x => LinearMap.congr_fun (Z.map_gluing W V X _ _ hX) x

/-- The involution of a theory gives the parity. -/
theorem parity_toFunctor (S : SpinP1Surface) (x : Z.space S) :
    (SVec.parity (Z.toFunctor.obj S)).hom.hom.hom x = Z.parity S x :=
  SVec.parity_ofInvolution (Z.parity_parity S) x

/-- The linear map of a morphism. -/
abbrev mapHom {S T : SpinP1Surface} (f : S ⟶ T) : Z.space S →ₗ[ℂ] Z.space T :=
  (Z.toFunctor.map f).hom.hom.hom

theorem mapHom_id (S : SpinP1Surface) : Z.mapHom (𝟙 S) = .id :=
  congrArg (fun f : Z.toFunctor.obj S ⟶ Z.toFunctor.obj S => f.hom.hom.hom)
    (Z.toFunctor.map_id S)

/-- The isomorphism for the disjoint union of two surfaces. -/
abbrev sumEquiv (S S' : SpinP1Surface) :
    Z.space S ⊗[ℂ] Z.space S' ≃ₗ[ℂ] Z.space (S.sum S') :=
  Z.tensor S S' _ _ (S.isSum_sum S')

/-- The isomorphisms for disjoint unions are natural. -/
theorem map_sumHom {S T S' T' : SpinP1Surface} (f : S ⟶ T) (g : S' ⟶ T') (x : Z.space S)
    (y : Z.space S') : Z.mapHom (sumHom f g) (Z.sumEquiv S S' (x ⊗ₜ[ℂ] y)) =
      Z.sumEquiv T T' (Z.mapHom f x ⊗ₜ[ℂ] Z.mapHom g y) := by
  obtain ⟨W, rfl⟩ := homMk_surjective f
  obtain ⟨W', rfl⟩ := homMk_surjective g
  obtain ⟨X, hX, e⟩ := SpinP1Surface.exists_homMk_sumHom W W'
  rw [e]
  exact Z.map_sum W W' _ _ _ _ _ _ X hX x y

/-- The isomorphisms for disjoint unions are even. -/
theorem sumEquiv_parity (S S' : SpinP1Surface) (z : (Z.toFunctor.obj S ⊗ Z.toFunctor.obj S').V) :
    Z.sumEquiv S S' ((SVec.parity (Z.toFunctor.obj S ⊗ Z.toFunctor.obj S')).hom.hom.hom z) =
      (SVec.parity (Z.toFunctor.obj (S.sum S'))).hom.hom.hom (Z.sumEquiv S S' z) := by
  refine (LinearMap.congr_fun (f := (Z.sumEquiv S S').toLinearMap ∘ₗ
    TensorProduct.map (Z.parity S) (Z.parity S')) (g := Z.parity (S.sum S') ∘ₗ
      (Z.sumEquiv S S').toLinearMap) (TensorProduct.ext' fun x y => ?_) z)
  exact Z.tensor_parity S S' _ _ (S.isSum_sum S') x y

/-- The functor of a theory is monoidal. -/
def coreMonoidal : Z.toFunctor.CoreMonoidal where
  εIso := SVec.isoOfEven (X := 𝟙_ SVec.1) (Y := Z.toFunctor.obj SpinP1Surface.empty) Z.unit.symm
    fun x => (congrArg (fun k : 𝟙_ SVec.1 ⟶ 𝟙_ SVec.1 => Z.unit.symm (k.hom.hom.hom x))
      SVec.parity_unit).trans ((Z.parity_toFunctor _ _).trans (Z.parity_empty _)).symm
  μIso S S' := SVec.isoOfEven (X := Z.toFunctor.obj S ⊗ Z.toFunctor.obj S')
    (Y := Z.toFunctor.obj (S.sum S')) (Z.sumEquiv S S') (Z.sumEquiv_parity S S')
  μIso_hom_natural_left f S' := SVec.tensor_hom_ext fun x y => by
    refine Eq.trans ?_ (Z.map_sumHom f (𝟙 S') x y).symm
    rw [mapHom_id]
    rfl
  μIso_hom_natural_right S' f := SVec.tensor_hom_ext fun x y => by
    refine Eq.trans ?_ (Z.map_sumHom (𝟙 S') f x y).symm
    rw [mapHom_id]
    rfl
  associativity S S' S'' := by
    obtain ⟨W, hW, e⟩ := Z.map_associator S S' S'' _ _ (S.isSum_sum S') _ _ (S'.isSum_sum S'') _ _
      ((S.sum S').isSum_sum S'') _ _ (S.isSum_sum (S'.sum S''))
    have h : (α_ S S' S'').hom = homMk W := (hW.homMk_eq (S.carries_sumAssoc S' S'')).symm
    rw [h]
    exact Action.Hom.ext (FGModuleCat.hom_ext (TensorProduct.ext_threefold e))
  left_unitality S := by
    obtain ⟨W, hW, e⟩ := Z.map_leftUnitor S _ _ (SpinP1Surface.empty.isSum_sum S)
    have h : (λ_ S).hom = homMk W := (hW.homMk_eq S.carries_emptySum).symm
    rw [h]
    exact SVec.tensor_hom_ext fun c (x : Z.space S) => ((e (Z.unit.symm c) x).trans
      (congrArg (· • x) (Z.unit.apply_symm_apply c))).symm
  right_unitality S := by
    obtain ⟨W, hW, e⟩ := Z.map_rightUnitor S _ _ (S.isSum_sum SpinP1Surface.empty)
    have h : (ρ_ S).hom = homMk W := (hW.homMk_eq S.carries_sumEmpty).symm
    rw [h]
    exact SVec.tensor_hom_ext fun (x : Z.space S) c => ((e x (Z.unit.symm c)).trans
      (congrArg (· • x) (Z.unit.apply_symm_apply c))).symm

/-- **The functor of a theory is symmetric monoidal.** -/
instance braided_toFunctor : Z.toFunctor.Braided where
  toMonoidal := Z.coreMonoidal.toMonoidal
  braided S S' := by
    obtain ⟨W, hW, e⟩ := Z.map_braiding S S' _ _ (S.isSum_sum S') _ _ (S'.isSum_sum S)
    have h : (β_ S S').hom = homMk W := (hW.homMk_eq (S.carries_sumComm S')).symm
    rw [h]
    refine SVec.tensor_hom_ext_of_parity fun a b x y hx hy => ?_
    refine (e a b x y (Module.End.mem_eigenspace_iff.2 ((Z.parity_toFunctor S x).symm.trans hx))
      (Module.End.mem_eigenspace_iff.2 ((Z.parity_toFunctor S' y).symm.trans hy))).trans ?_
    refine ((congrArg (Z.sumEquiv S' S) (SVec.braiding_hom_tmul_of_parity hx hy)).trans ?_).symm
    exact map_smul (Z.sumEquiv S' S) _ _

end BordismB.SpinP1TQFT
