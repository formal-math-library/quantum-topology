import Canon.Lemmas.TensorCat.Condensation.TwistTrace
import Canon.Lemmas.TensorCat.CondensationDim.LocalTwist
import Canon.Lemmas.TensorCat.Equivalence.Simples
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.PremodularTrace
import Canon.Lemmas.TensorCat.RightModBridge.Equivalence
import Canon.Lemmas.TensorCat.RightModBridge.Free
import Canon.Lemmas.TensorCat.RightModule.LocalClosure
import Canon.TensorCat.RightModule.Inclusion

/-!
# The Gauss sum of the local modules

Let `C` be a braided fusion category with a ribbon structure `θ` and `A` a condensable algebra
with `θ_A = 𝟙`.  The dimension of `x` times `d(A)` is the sum, over the simple modules `M`, of
`dim Hom(x, M)` times `d(M)`; the inverse twist has trace zero on the simple modules that are
not local.  So the Gauss sum `τ⁻` of `C` is `d(A)` times that of the local modules.

* `TensorCat.LocalMod.gaussSumAux_inv_twistIso`: this equality.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A : C} [MonObj A]

namespace RightMod

variable [Preadditive C] [MonoidalPreadditive C] (k : Type w) [Field k] [Linear k C]
  [MonoidalLinear k C]

/-- Module maps out of a free module are the morphisms out of the generating object. -/
def freeHomLinearEquiv (X : C) (M : RightMod A) : (free A X ⟶ M) ≃ₗ[k] (X ⟶ M.X) where
  toFun φ := FreeMod.unit A X ≫ φ.1
  map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _
  map_smul' _ _ := Linear.comp_smul _ _ _ _ _ _
  invFun g := freeDesc M g
  left_inv _ := free_hom_ext (unit_whiskerRight_act M _)
  right_inv g := unit_whiskerRight_act M g

variable [IsCommMonObj A] [HasCoequalizers C] [IsAlgClosed k] [IsFusion k C]
  [RightRigidCategory C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The dimension of an object times that of the algebra, expanded over the simple modules. -/
theorem ribbonScalarDim_mul_eq_sum [IsFusion k (RightMod A)] [Fintype (SimpleClass (RightMod A))]
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (X : C) :
    ribbonScalarDim k θ X * ribbonScalarDim k θ A =
      ∑ a : SimpleClass (RightMod A),
        (Module.finrank k (X ⟶ a.out.X) : k) * ribbonScalarDim k θ a.out.X := by
  have hU := IsTensor.unit_end (k := k) (C := C)
  have := IsLocallyFinite.hasKernels k (RightMod A)
  have h := cyclic_id_eq_sum_simpleClass k
    (fun (M : RightMod A) (f : M ⟶ M) => endScalar k (ribbonTrace θ f.1))
    (fun M => by rw [zero_val, ribbonTrace_zero, endScalar_zero k])
    (fun M f g => by rw [add_val, ribbonTrace_add, endScalar_add hU])
    (fun M N f g => by rw [comp_val, comp_val, ribbonTrace_comm]) (free A X)
  simp only [id_val, nsmul_eq_mul] at h
  rw [ribbonScalarDim, ribbonScalarDim, ← endScalar_comp hU, ← ribbonDim_tensor hθ]
  refine h.trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [finrank_hom_simple_comm k, (freeHomLinearEquiv k X a.out).finrank_eq]
  rfl

end RightMod

namespace LocalMod

variable [Preadditive C] [MonoidalPreadditive C] (k : Type w) [Field k] [IsAlgClosed k]
  [Linear k C] [MonoidalLinear k C] [IsFusion k C] [RightRigidCategory C] [IsCommMonObj A]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [RightRigidCategory (LocalMod A)]

omit [IsAlgClosed k] [IsFusion k C] [RightRigidCategory C] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [RightRigidCategory (LocalMod A)] in
/-- Local modules have the endomorphisms of their right modules. -/
theorem finrank_end_toRightMod (M : LocalMod A) :
    Module.finrank k ((toRightMod A).obj M ⟶ (toRightMod A).obj M) = Module.finrank k (M ⟶ M) :=
  (finrank_hom_map k (toRightMod A) M M).symm

/-- **The Gauss sum `τ⁻` of the local modules** times `d(A)` is that of the category. -/
theorem gaussSumAux_inv_twistIso [IsFusion k (LocalMod A)] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ)
    (hA : IsCondensable k A) (hθA : θ.hom.app A = 𝟙 A)
    (hdim : ∀ M : LocalMod A, ribbonScalarDim k (twistIso (A := A) hθ hθA) M *
      ribbonScalarDim k θ A = ribbonScalarDim k θ M.X) :
    gaussSumAux k (twistIso (A := A) hθ hθA) (-1) * ribbonScalarDim k θ A =
      gaussSumAux k θ (-1) := by
  classical
  have hR : IsFusion k (RightMod A) := RightMod.isFusion_of_isCondensable k A hA
  have hU := IsTensor.unit_end (k := k) (C := C)
  have := SimpleClass.finite_of_isFiniteAbelian k C
  have := SimpleClass.finite_of_isFiniteAbelian k (RightMod A)
  let _ := Fintype.ofFinite (SimpleClass C)
  let _ := Fintype.ofFinite (SimpleClass (RightMod A))
  have := IsLocallyFinite.hasKernels k (RightMod A)
  have := IsLocallyFinite.hasKernels k (LocalMod A)
  have : ∀ X Y : RightMod A, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have : ∀ X Y : LocalMod A, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have hd0 := hA.ribbonScalarDim_ne_zero (θ := θ) hθA
  -- the simple modules have only scalar endomorphisms
  have hend : ∀ (a : SimpleClass (RightMod A)) (f : a.out ⟶ a.out),
      ∃ c : k, f.1 = c • 𝟙 a.out.X := fun a f => by
    obtain ⟨c, hc⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f
    exact ⟨c, by rw [hc, RightMod.smul_val, RightMod.id_val]⟩
  have h1 : ∀ x : SimpleClass C, endScalar k (ribbonTrace θ (θ.inv.app x.out)) =
      (twistScalar k θ x.out)⁻¹ * ribbonScalarDim k θ x.out := fun x => by
    have hb := IsLocallyFinite.bijective_algebraMap_end k x.out
    have hinv : twistScalar k θ x.out * endScalar k (θ.inv.app x.out) = 1 := by
      rw [twistScalar, ← endScalar_comp hb, Iso.hom_inv_id_app]
      exact endScalar_id k (SimpleClass.id_out_ne_zero x)
    rw [inv_eq_of_mul_eq_one_right hinv, ribbonScalarDim, ribbonDim, ← endScalar_smul hU,
      ← ribbonTrace_smul]
    congr 2
    exact (endScalar_smul_id_eq hb _).symm
  -- the local simple modules represent the simple local modules
  let S : {a : SimpleClass (RightMod A) // RightMod.isLocal A a.out} → LocalMod A := fun a =>
    ⟨a.1.out.X, a.1.out.act, a.1.out.act_one, a.1.out.act_mul, a.2⟩
  have hsim : ∀ a, Simple (S a) := fun a => simple_of_finrank_end_eq_one k _ <| by
    rw [← finrank_end_toRightMod]
    exact finrank_endomorphism_simple_eq_one k a.1.out
  have hinj : ∀ a b, Nonempty (S a ≅ S b) → a = b := fun a b ⟨e⟩ =>
    Subtype.ext (SimpleClass.eq_of_nonempty_out_iso ⟨(toRightMod A).mapIso e⟩)
  have hsurj : ∀ M : LocalMod A, Simple M → ∃ a, Nonempty (M ≅ S a) := fun M hM => by
    have : Simple ((toRightMod A).obj M) := simple_of_finrank_end_eq_one k _ <| by
      rw [finrank_end_toRightMod]
      exact finrank_endomorphism_simple_eq_one k M
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso ((toRightMod A).obj M)
    have hl : RightMod.isLocal A (SimpleClass.mk ((toRightMod A).obj M)).out :=
      RightMod.isLocal_retract ⟨e.hom, e.inv, e.hom_inv_id⟩ M.act_local
    exact ⟨⟨_, hl⟩, ⟨(toRightModFullyFaithful A).preimageIso (Y := S ⟨_, hl⟩) e.symm⟩⟩
  rw [gaussSumAux_eq_sum_of_complete k S hinj hsurj, gaussSumAux_eq_sum]
  simp only [Units.val_neg, Units.val_one, zpow_neg, zpow_one]
  refine mul_right_cancel₀ hd0 (Eq.symm ?_)
  calc (∑ x : SimpleClass C, (twistScalar k θ x.out)⁻¹ * ribbonScalarDim k θ x.out ^ 2) *
        ribbonScalarDim k θ A
      = ∑ x : SimpleClass C, ∑ a : SimpleClass (RightMod A),
          (Module.finrank k (x.out ⟶ a.out.X) : k) * endScalar k (ribbonTrace θ (θ.inv.app x.out))
            * ribbonScalarDim k θ a.out.X := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [sq, ← _root_.mul_assoc, _root_.mul_assoc,
          RightMod.ribbonScalarDim_mul_eq_sum k hθ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [h1]; ring
    _ = ∑ a : SimpleClass (RightMod A),
          endScalar k (ribbonTrace θ (θ.inv.app a.out.X)) * ribbonScalarDim k θ a.out.X := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_mul]
        exact congrArg (· * _)
          (endScalar_ribbonTrace_app_eq_sum k θ (𝟭 C) θ.inv a.out.X).symm
    _ = ∑ a : {a : SimpleClass (RightMod A) // RightMod.isLocal A a.out},
          endScalar k (ribbonTrace θ (θ.inv.app a.1.out.X)) * ribbonScalarDim k θ a.1.out.X := by
        rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.filter fun a : SimpleClass (RightMod A) => RightMod.isLocal A a.out))]
        · exact Finset.sum_subtype _ (by simp) _
        · intro a _ ha
          rw [RightMod.endScalar_ribbonTrace_inv_app_eq_zero hA hθ hθA a.out (hend a)
            (by simpa using ha), zero_mul]
    _ = _ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hb := IsLocallyFinite.bijective_algebraMap_end k (S a)
        have hX : θ.hom.app a.1.out.X = twistScalar k (twistIso hθ hθA) (S a) • 𝟙 a.1.out.X :=
          congrArg Subtype.val (endScalar_smul_id_eq hb ((twistIso hθ hθA).hom.app (S a))).symm
        have hne := endScalar_ne_zero_of_isIso (k := k) hb ((twistIso hθ hθA).hom.app (S a))
        have hinv : θ.inv.app a.1.out.X =
            (twistScalar k (twistIso hθ hθA) (S a))⁻¹ • 𝟙 a.1.out.X := by
          rw [← cancel_epi (θ.hom.app a.1.out.X), Iso.hom_inv_id_app, hX]
          simp [smul_smul, twistScalar, hne]
        rw [hinv]
        erw [ribbonTrace_smul]
        rw [endScalar_smul hU]
        change _ * ribbonScalarDim k θ (S a).X * ribbonScalarDim k θ (S a).X = _
        rw [← hdim]
        ring

end LocalMod

end TensorCat
