/-
The parity of the second factor of a Deligne product with super vector spaces.
-/
import Canon.HigherFusion.FusionTwo.Classification.Parity
import Canon.Lemmas.TensorCat.DeligneCharge
import Canon.TensorCat.SuperWittGroup

/-!
# The parity of a superization

A monoidal involution of the identity functor of `D` extends to one of the Deligne product of `C`
and `D` that is the identity on `C`.  So the parity of super vector spaces extends to `C ⊠ sVect`.

## Main results

* `HigherFusion.MonoidalInvolution.exists_of_isDeligneProduct`: the extension.
* `HigherFusion.MonoidalInvolution.exists_of_isSuperization`: the extension of the parity.
-/

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal

universe w v u₁ u₂ u₃

namespace HigherFusion.MonoidalInvolution

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalCategory P] [MonoidalPreadditive P] {T : C × D ⥤ P} [T.Monoidal]

/-- **Involutions of a factor of a Deligne product.**  A monoidal involution of the identity functor
of `D` extends to the Deligne product of `C` and `D`, with the identity on `C`. -/
theorem exists_of_isDeligneProduct (hT : IsDeligneProduct k T) (θ : MonoidalInvolution D) :
    ∃ Θ : MonoidalInvolution P, ∀ X Y, Θ.toIdInvolution.app (T.obj (X, Y)) =
      T.map (Prod.mkHom (𝟙 X) (θ.toIdInvolution.app Y)) := by
  obtain ⟨α, hα⟩ := hT.exists_natTrans_app_eq (𝟙 (𝟭 C)) θ.natIso.hom
  have hα' (X : C) (Y : D) : α.app (T.obj (X, Y)) =
    T.map (Prod.mkHom (𝟙 X) (θ.toIdInvolution.app Y)) := hα X Y
  have hsq : α ≫ α = 𝟙 (𝟭 P) := hT.natTrans_ext fun X Y => by
    rw [NatTrans.comp_app, hα', ← T.map_comp]
    exact (congrArg T.map (Prod.ext (Category.comp_id _) (θ.toIdInvolution.square Y))).trans
      (T.map_id (X, Y))
  have hμ (A B : C × D) : α.app (T.obj A ⊗ T.obj B) = (α.app (T.obj A) ⊗ₘ α.app (T.obj B)) := by
    rw [← cancel_mono (μ T A B), hα' A.1 A.2, hα' B.1 B.2, μ_natural]
    refine (α.naturality (μ T A B)).symm.trans (congrArg (μ T A B ≫ ·) ((hα' _ _).trans ?_))
    exact congrArg T.map (Prod.ext (id_tensorHom_id _ _).symm (θ.tensor A.2 B.2))
  refine ⟨⟨⟨α.app, fun f => α.naturality f, fun X => NatTrans.congr_app hsq X⟩, fun Z W => ?_, ?_⟩,
    hα'⟩
  · obtain ⟨n, X, Y, π, ι, h⟩ := hT.exists_sum_comp_eq_id Z
    obtain ⟨m, X', Y', π', ι', h'⟩ := hT.exists_sum_comp_eq_id W
    refine IsDeligneProduct.tensor_hom_ext_of_cover ι π h ι' π' h' fun a b => ?_
    refine (α.naturality (ι a ⊗ₘ ι' b)).trans ?_
    rw [hμ]
    refine (tensorHom_comp_tensorHom _ _ _ _).trans (Eq.trans ?_
      (tensorHom_comp_tensorHom _ _ _ _).symm)
    exact congrArg₂ (· ⊗ₘ ·) (α.naturality (ι a)).symm (α.naturality (ι' b)).symm
  · change α.app (𝟙_ P) = 𝟙 _
    rw [← cancel_mono (ε T), Category.id_comp]
    refine (α.naturality (ε T)).symm.trans ((congrArg (ε T ≫ ·) ((hα' _ _).trans ?_)).trans
      (Category.comp_id _))
    exact (congrArg (fun f => T.map (Prod.mkHom (𝟙 _) f)) θ.unit).trans (T.map_id _)

/-- **The parity of a superization.**  The parity of super vector spaces extends to a monoidal
involution of the identity functor of `C ⊠ sVect`. -/
theorem exists_of_isSuperization {k : Type v} [Field k] [Linear k C] [BraidedCategory C]
    [Linear k P] [BraidedCategory P] {e : (SuperVec k).1 ⥤ P} (h : IsSuperization k C e) :
    ∃ Θ : MonoidalInvolution P, ∀ V, Θ.toIdInvolution.app (e.obj V) =
      e.map ((parity k).toIdInvolution.app V) := by
  obtain ⟨T, _, hT, -, ⟨i⟩⟩ := h
  obtain ⟨Θ, hΘ⟩ := exists_of_isDeligneProduct hT (parity k)
  refine ⟨Θ, fun V => ?_⟩
  rw [← cancel_mono (i.hom.app V)]
  exact (Θ.toIdInvolution.naturality (i.hom.app V)).symm.trans ((congrArg (i.hom.app V ≫ ·)
    (hΘ _ _)).trans (i.hom.naturality ((parity k).toIdInvolution.app V)).symm)

end HigherFusion.MonoidalInvolution
