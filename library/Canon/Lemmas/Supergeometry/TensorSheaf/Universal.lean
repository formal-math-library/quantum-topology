/-
Tensor products of families of topological vector spaces.
-/
import Canon.Lemmas.Supergeometry.TensorSheaf.Extendable

/-!
# Tensor products of families over a family of algebras

The completed projective tensor products of the sections of two families form a family of topological
vector spaces, and this is the tensor product of the two families.

## Main definitions and results

* `Supermanifold.ModuleSheaf.tensorOver r l`: the sheaf of completed projective tensor products.
* `Supermanifold.ModuleSheaf.isTensorOver_tensorOverMap`: it is the completed tensor product over `A`.
-/

open TopologicalSpace

noncomputable section

universe u

namespace Supermanifold.ModuleSheaf

variable {S : Supermanifold.{u}} {A V V' : ModuleSheaf S} (r : Bilinear V A V) (l : Bilinear A V' V')

/-- The tensor product of two families over `A`: the sheaf of completed projective tensor products of
the sections. -/
def tensorOver : ModuleSheaf S where
  sections := TensorSections r l
  continuous_smul _ := TensorSections.continuous_smul
  parity _ := TensorSections.parity.toLinearMap
  parity_parity U := DFunLike.congr_fun (TensorSections.hom_ext
    (L := TensorSections.parity.comp TensorSections.parity) (L' := .id ℝ (TensorSections r l U))
    fun x y => by
      rw [ContinuousLinearMap.comp_apply, TensorSections.parity_tmul, TensorSections.parity_tmul,
        V.parity_parity, V'.parity_parity]
      rfl)
  parity_smul U a := DFunLike.congr_fun (TensorSections.hom_ext
    (L := TensorSections.parity.comp (TensorSections.act a))
    (L' := (TensorSections.act ((S.functions U).parity a)).comp TensorSections.parity)
    fun x y => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, TensorSections.parity_tmul,
        TensorSections.act_tmul, TensorSections.act_tmul, TensorSections.parity_tmul, V.parity_smul])
  continuous_parity _ := TensorSections.parity.continuous
  restrict h := (TensorSections.restrict h).toLinearMap
  restrict_refl U := DFunLike.congr_fun (TensorSections.hom_ext
    (L := TensorSections.restrict le_rfl) (L' := .id ℝ (TensorSections r l U)) fun x y => by
      rw [TensorSections.restrict_tmul, V.restrict_refl, V'.restrict_refl]
      rfl)
  restrict_restrict := (TensorSections.extendable r l).restrict_restrict
  restrict_smul := (TensorSections.extendable r l).restrict_smul
  restrict_parity h := DFunLike.congr_fun (TensorSections.hom_ext
    (L := (TensorSections.restrict h).comp TensorSections.parity)
    (L' := TensorSections.parity.comp (TensorSections.restrict h)) fun x y => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, TensorSections.parity_tmul,
        TensorSections.restrict_tmul, TensorSections.restrict_tmul, TensorSections.parity_tmul,
        V.restrict_parity, V'.restrict_parity])
  continuous_restrict := (TensorSections.extendable r l).continuous_restrict
  glue := (TensorSections.extendable r l).existsUnique_glue
  isInducing_restrict := (TensorSections.extendable r l).isInducing_restrict

/-- The pure tensors, as a bilinear map of families. -/
def tensorOverMap : Bilinear V V' (tensorOver r l) where
  app _ := TensorSections.tmul
  continuous _ := TensorSections.continuous_tmul continuous_fst continuous_snd
  natural h x y := (TensorSections.restrict_tmul h x y).symm
  app_smul_left _ a x y := (TensorSections.smul_tmul a x y).symm
  app_smul_right U a x y := by
    refine (TensorSections.tmul_smul a x y).trans ?_
    rw [smulRight, map_add, LinearMap.add_apply]
    exact congrArg₂ (· + ·) (TensorSections.smul_tmul _ x y).symm (TensorSections.smul_tmul _ _ y).symm
  app_parity _ := TensorSections.parity_tmul

/-- The sheaf of completed projective tensor products is the tensor product of the two families. -/
theorem isTensorOver_tensorOverMap : (tensorOverMap r l).IsTensorOver r l := by
  refine ⟨fun U x a y => TensorSections.tmul_app a x y, fun W b hb => ?_⟩
  have h (U) (a : S.functions U) (x y) : b.app U x (a • y) = b.app U (V.smulRight a x) y := by
    rw [b.app_smul_right, smulRight, map_add, LinearMap.add_apply, b.app_smul_left, b.app_smul_left]
  let L (U) : TensorSections r l U →L[ℝ] W.sections U :=
    TensorSections.lift (b.app U) (b.continuous U) (h U) fun a x y => hb U x a y
  have hL (U) (x y) : L U (TensorSections.tmul x y) = b.app U x y :=
    TensorSections.lift_tmul _ _ _ _ x y
  refine ⟨⟨fun U => (L U).toLinearMap, fun U => (L U).continuous, fun {U U'} h => ?_, fun U a => ?_,
    fun U => ?_⟩, hL, fun L' hL' => ?_⟩
  · refine DFunLike.congr_fun (TensorSections.hom_ext (L := (L U).comp (TensorSections.restrict h))
      (L' := .comp ⟨W.restrict h, W.continuous_restrict h⟩ (L U')) fun x y => ?_)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      TensorSections.restrict_tmul, hL, hL, b.natural]
    rfl
  · refine DFunLike.congr_fun (TensorSections.hom_ext (L := (L U).comp (TensorSections.act a))
      (L' := .comp ⟨Algebra.lsmul ℝ ℝ (W.sections U) a, W.continuous_const_smul U a⟩ (L U))
        fun x y => ?_)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      TensorSections.act_tmul, hL, hL, b.app_smul_left]
    rfl
  · refine DFunLike.congr_fun (TensorSections.hom_ext (L := (L U).comp TensorSections.parity)
      (L' := .comp ⟨W.parity U, W.continuous_parity U⟩ (L U)) fun x y => ?_)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      TensorSections.parity_tmul, hL, hL, ← b.app_parity]
    rfl
  · have e (U) : (⟨L'.app U, L'.continuous U⟩ : TensorSections r l U →L[ℝ] W.sections U) = L U :=
      TensorSections.hom_ext fun x y => (hL' U x y).trans (hL U x y).symm
    exact Operator.ext (funext fun U => congrArg ContinuousLinearMap.toLinearMap (e U))

end Supermanifold.ModuleSheaf

end
