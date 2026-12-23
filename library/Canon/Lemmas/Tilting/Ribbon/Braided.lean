/-
The braided and ribbon structure of the R-matrix on tilting modules.
-/
import Canon.Lemmas.Tilting.Ribbon.Braiding
import Canon.Lemmas.Tilting.Ribbon.Monoidal
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.OrderOfElement
import Canon.Tilting.Category
import Canon.QuantumGroup.RestrictedBraiding
import Canon.RootSystem.ReducedWord
import Canon.TensorCat.Ribbon
import Canon.Lemmas.Tilting.TwistBalanced
import Canon.Lemmas.Tilting.DualTilting
import Canon.Lemmas.Tilting.TrivialModule
import Canon.Lemmas.QuantumGroup.RestrictedDual
import Canon.Lemmas.RootSystem.WordPositivity

/-!
# The ribbon category of tilting modules

Let `C` be a Cartan datum of finite type, `k` a field of characteristic zero and `s` a unit of
`k`.  On a class of finite-dimensional modules of type 1 of the restricted quantum group at
`q = s ^ D` that contains the trivial module and is closed under tensor products, the braiding
of the R-matrix along a reduced word of the longest element is a braided structure
(`QuantumGroup.RestrictedUq.braidedCategoryOfIsLongestWord`); if the class is closed under
duals, the twist of the pivotal structure of `K_{2ρ}` is a ribbon structure
(`QuantumGroup.RestrictedUq.isRibbon_pivotalTwist`).  The tilting modules are such a class
(`Tilting.exists_braidedCategory_isRibbon_of_isFiniteType`).
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe u

namespace QuantumGroup.RestrictedUq

open TensorProduct

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ)

section Assembly

open CategoryTheory MonoidalCategory

/-- The braiding of two finite-dimensional modules of type 1, as an isomorphism of
representations `M ⊗ N ≅ N ⊗ M`. -/
noncomputable def braidingIso
    {M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (hM : IsTypeOne M.ρ) (hN : IsTypeOne N.ρ) {w : List I} (hw : C.IsLongestWord w) :
    M ⊗ N ≅ N ⊗ M :=
  Hopf.FDRep.isoOfLinearEquiv
    (LinearEquiv.ofBijective (braiding C s M.ρ N.ρ w) (bijective_braiding C s hM hN hw))
    (isRepHom_braiding C s hM hN hw)

/-- The braided structure of the R-matrix, along a reduced word `w` of the longest element, on a
class `P` of finite-dimensional modules of type 1 that contains the trivial module and the
tensor product of any two of its members. -/
@[instance_reducible]
noncomputable def braidedCategoryOfIsLongestWord
    (P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))))
    [P.IsMonoidal] (hP : ∀ M, P M → IsTypeOne M.ρ) {w : List I} (hw : C.IsLongestWord w) :
    BraidedCategory P.FullSubcategory where
  braiding X Y := P.isoMk (braidingIso C s (hP _ X.property) (hP _ Y.property) hw)
  braiding_naturality_right X {Y Z} f :=
    ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (braiding_naturality C s
      (hP _ X.property) (hP _ Y.property) (hP _ X.property) (hP _ Z.property) w
      (Hopf.IsRepHom.id X.obj.ρ) f.hom.2))
  braiding_naturality_left {X Y} f Z :=
    ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (braiding_naturality C s
      (hP _ X.property) (hP _ Z.property) (hP _ Y.property) (hP _ Z.property) w f.hom.2
      (Hopf.IsRepHom.id Z.obj.ρ)))
  hexagon_forward X Y Z := by
    apply ObjectProperty.hom_ext
    apply Hopf.FDRep.hom_ext
    change ((TensorProduct.assoc k Y.obj.V Z.obj.V X.obj.V).toLinearMap ∘ₗ
        braiding C s X.obj.ρ (Hopf.tensorRep Y.obj.ρ Z.obj.ρ) w) ∘ₗ
          (TensorProduct.assoc k X.obj.V Y.obj.V Z.obj.V).toLinearMap =
      ((braiding C s X.obj.ρ Z.obj.ρ w).lTensor Y.obj.V ∘ₗ
        (TensorProduct.assoc k Y.obj.V X.obj.V Z.obj.V).toLinearMap) ∘ₗ
          (braiding C s X.obj.ρ Y.obj.ρ w).rTensor Z.obj.V
    rw [braiding_tensorRep_right C s (hP _ X.property) (hP _ Y.property) (hP _ Z.property) hw]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply]
  hexagon_reverse X Y Z := by
    apply ObjectProperty.hom_ext
    apply Hopf.FDRep.hom_ext
    change ((TensorProduct.assoc k Z.obj.V X.obj.V Y.obj.V).symm.toLinearMap ∘ₗ
        braiding C s (Hopf.tensorRep X.obj.ρ Y.obj.ρ) Z.obj.ρ w) ∘ₗ
          (TensorProduct.assoc k X.obj.V Y.obj.V Z.obj.V).symm.toLinearMap =
      ((braiding C s X.obj.ρ Z.obj.ρ w).rTensor Y.obj.V ∘ₗ
        (TensorProduct.assoc k X.obj.V Z.obj.V Y.obj.V).symm.toLinearMap) ∘ₗ
          (braiding C s Y.obj.ρ Z.obj.ρ w).lTensor X.obj.V
    rw [braiding_tensorRep_left C s (hP _ X.property) (hP _ Y.property) (hP _ Z.property) hw]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply]

/-- On a class `P` of finite-dimensional modules of type 1 closed under tensor products and
duals, with the braiding of the R-matrix along `w`, the twist of the pivotal structure of
`K_{2ρ}` is a ribbon structure. -/
theorem isRibbon_pivotalTwist [Fact C.IsFiniteType]
    (P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))))
    [P.IsMonoidal] [Fact (∀ M, P M → P Mᘁ)] (hP : ∀ M, P M → IsTypeOne M.ρ) {w : List I}
    (hw : C.IsLongestWord w) :
    letI := braidedCategoryOfIsLongestWord C s P hP hw
    TensorCat.IsRibbon (TensorCat.pivotalTwist P.FullSubcategory
      pivotalIso pivotalIso_naturality) := by
  let _ := braidedCategoryOfIsLongestWord C s P hP hw
  refine ⟨TensorCat.isTwist_pivotalTwist _, fun X => ?_⟩
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  rw [pivotalTwist_hom_app_hom_val C s P w (fun _ => rfl) Xᘁ]
  refine (Hopf.FDRep.rightAdjointMate_val _).trans ?_
  rw [pivotalTwist_hom_app_hom_val C s P w (fun _ => rfl) X]
  exact (twist_dualRep C s (hP _ X.property) hw).symm

end Assembly

end QuantumGroup.RestrictedUq

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (ζ : kˣ)

omit [DecidableEq I] in
/-- For a Cartan datum of finite type the dual of a tilting module is a tilting module. -/
theorem isTilting_rightDual (hC : C.IsFiniteType)
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)} (h : isTilting C ζ M) :
    isTilting C ζ Mᘁ :=
  ⟨RestrictedUq.IsTypeOne.dualRep h.1, isTilting_dualRep C ζ M.ρ hC h.2⟩

/-- For a Cartan datum of finite type and a nonzero complex number `s`, the tilting modules of
the restricted quantum group at `q = s ^ D` are closed under duals, contain the trivial module
and are closed under tensor products, and they have a braiding and a ribbon structure given,
along every reduced word of the longest element, by the R-matrix and by its twist. -/
theorem exists_braidedCategory_isRibbon_of_isFiniteType (hC : C.IsFiniteType) (s : ℂˣ) :
    haveI : Fact C.IsFiniteType := ⟨hC⟩
    ∃ (_ : Fact (∀ M, isTilting C (s ^ C.index) M → isTilting C (s ^ C.index) Mᘁ))
      (_ : (isTilting C (s ^ C.index)).IsMonoidal)
      (_ : BraidedCategory (isTilting C (s ^ C.index)).FullSubcategory)
      (θ : 𝟭 (isTilting C (s ^ C.index)).FullSubcategory ≅
        𝟭 (isTilting C (s ^ C.index)).FullSubcategory),
      (∀ w, C.IsLongestWord w → ∀ X Y : (isTilting C (s ^ C.index)).FullSubcategory,
        (∀ t : TensorProduct ℂ X.obj.V Y.obj.V,
          (β_ X Y).hom.hom t = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w t) ∧
        ∀ x : X.obj.V, (θ.hom.app X).hom x = RestrictedUq.twist C s X.obj.ρ w x) ∧
      TensorCat.IsRibbon θ := by
  have hF : Fact C.IsFiniteType := ⟨hC⟩
  have hD : Fact (∀ M, isTilting C (s ^ C.index) M → isTilting C (s ^ C.index) Mᘁ) :=
    ⟨fun _ h => isTilting_rightDual C (s ^ C.index) hC h⟩
  have hM : (isTilting C (s ^ C.index)).IsMonoidal :=
    isMonoidal_isTilting_of_isFiniteType C (s ^ C.index) hC
  obtain ⟨w₀, hw₀⟩ := hC.exists_isLongestWord
  have hP : ∀ M, isTilting C (s ^ C.index) M → RestrictedUq.IsTypeOne M.ρ := fun _ h => h.1
  let br := RestrictedUq.braidedCategoryOfIsLongestWord C s (isTilting C (s ^ C.index)) hP hw₀
  refine ⟨hD, hM, br, TensorCat.pivotalTwist _
    pivotalIso pivotalIso_naturality, fun w hw X Y => ⟨fun t => ?_, fun x => ?_⟩,
    RestrictedUq.isRibbon_pivotalTwist C s (isTilting C (s ^ C.index)) hP hw₀⟩
  · exact congrFun (congrArg DFunLike.coe (RestrictedUq.braiding_eq_of_isLongestWord C s
      (hP _ X.property) (hP _ Y.property) hw₀ hw)) t
  · have h := RestrictedUq.pivotalTwist_hom_app_hom_val C s (isTilting C (s ^ C.index)) w
      (fun X => RestrictedUq.braiding_eq_of_isLongestWord C s (hP _ X.property)
        (hP _ X.property) hw₀ hw) X
    exact congrFun (congrArg DFunLike.coe h) x

end Tilting
