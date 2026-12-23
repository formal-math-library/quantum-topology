import Canon.HigherFusion.FusionTwo.Classification.Parity
import Canon.Lemmas.TensorCat.DeligneCharge
import Canon.TensorCat.SuperWittGroup

/-!
# The parity of a superization

Let `C` be a braided category and let the functor `e` from the super vector spaces to a braided
fusion category `P` exhibit `P` as `C ⊠ sVec` (`TensorCat.IsSuperization`).  The parity
automorphism of the super vector spaces extends to `P`: there is a monoidal involution of the
identity functor of `P` whose component at `e V` is the image of the parity of `V`
(`RefinedNotions.exists_parity_of_isSuperization`).  On a direct sum of objects `X ⊠ V` it is the
identity of `X` times the parity of `V`.
-/

universe w v u u₁ u₂

open CategoryTheory MonoidalCategory TensorCat HigherFusion
open Functor.LaxMonoidal

namespace RefinedNotions

/-- **A monoidal involution of one factor acts on a Deligne product.**  Let a monoidal functor
`T : C × D ⥤ P` exhibit `P` as the Deligne product of `C` and `D`.  A monoidal involution `σ` of
the identity functor of `D` gives one of `P`, with the component `T (𝟙, σ_Y)` at `T (X, Y)`. -/
theorem exists_monoidalInvolution_of_isDeligneProduct {k : Type w} [Field k]
    {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
    [MonoidalPreadditive P] {T : C × D ⥤ P} [T.Monoidal] (hT : IsDeligneProduct k T)
    (σ : MonoidalInvolution D) :
    ∃ θ : MonoidalInvolution P, ∀ (X : C) (Y : D), θ.toIdInvolution.app (T.obj (X, Y)) =
      T.map (Prod.mkHom (𝟙 X) (σ.toIdInvolution.app Y)) := by
  obtain ⟨α, hα⟩ := hT.exists_natTrans_app_eq (𝟙 (𝟭 C)) σ.natIso.hom
  replace hα : ∀ (X : C) (Y : D), α.app (T.obj (X, Y)) =
      T.map (Prod.mkHom (𝟙 X) (σ.toIdInvolution.app Y)) := hα
  have hnat : ∀ {Z W : P} (f : Z ⟶ W), f ≫ α.app W = α.app Z ≫ f := fun f => α.naturality f
  have hsq : α ≫ α = 𝟙 (𝟭 P) := by
    refine hT.natTrans_ext fun X Y => ?_
    rw [NatTrans.comp_app, hα, ← T.map_comp]
    exact (congrArg T.map (Prod.ext (Category.id_comp _) (σ.toIdInvolution.square Y))).trans
      (T.map_id (X, Y))
  have hpure : ∀ (X X' : C) (Y Y' : D), α.app (T.obj (X, Y) ⊗ T.obj (X', Y')) =
      (α.app (T.obj (X, Y)) ⊗ₘ α.app (T.obj (X', Y'))) := by
    intro X X' Y Y'
    rw [← cancel_mono (μ T (X, Y) (X', Y')), hα, hα, μ_natural, ← hnat]
    refine congrArg (μ T (X, Y) (X', Y') ≫ ·) ((hα (X ⊗ X') (Y ⊗ Y')).trans ?_)
    exact congrArg T.map (Prod.ext (by simp) (σ.tensor Y Y'))
  refine ⟨⟨⟨fun Z => α.app Z, fun f => hnat f, fun Z => NatTrans.congr_app hsq Z⟩, ?_, ?_⟩, hα⟩
  · intro Z Z'
    obtain ⟨n, X, Y, π, ι, h⟩ := hT.exists_sum_comp_eq_id Z
    obtain ⟨n', X', Y', π', ι', h'⟩ := hT.exists_sum_comp_eq_id Z'
    refine IsDeligneProduct.tensor_hom_ext_of_cover ι π h ι' π' h' fun a b => ?_
    calc (ι a ⊗ₘ ι' b) ≫ α.app (Z ⊗ Z')
        = (α.app (T.obj (X a, Y a)) ⊗ₘ α.app (T.obj (X' b, Y' b))) ≫ (ι a ⊗ₘ ι' b) := by
          rw [hnat, hpure]
      _ = (ι a ⊗ₘ ι' b) ≫ (α.app Z ⊗ₘ α.app Z') := by
          rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hnat, hnat]
  · have hm : Prod.mkHom (𝟙 (𝟙_ C)) (σ.toIdInvolution.app (𝟙_ D)) = 𝟙 (𝟙_ (C × D)) :=
      Prod.ext rfl σ.unit
    have hu : α.app (T.obj (𝟙_ (C × D))) = 𝟙 (T.obj (𝟙_ (C × D))) :=
      (hα (𝟙_ C) (𝟙_ D)).trans ((congrArg T.map hm).trans (T.map_id (𝟙_ (C × D))))
    have h := hnat (ε T)
    rw [hu, Category.comp_id] at h
    exact (cancel_mono (ε T)).1 (h.symm.trans (Category.id_comp _).symm)

/-- **The parity acts on `C ⊠ sVec`.**  Let the functor `e` from the super vector spaces over `k`
exhibit the braided fusion category `P` as `C ⊠ sVec`.  There is a monoidal involution of the
identity functor of `P` that is the parity on the image of `e`. -/
theorem exists_parity_of_isSuperization (k : Type v) [Field k]
    (C : Type u₁) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
    [MonoidalCategory P] [BraidedCategory P] [IsFusion k P] {e : (SuperVec k).1 ⥤ P}
    (h : IsSuperization k C e) :
    ∃ θ : MonoidalInvolution P, ∀ V, θ.toIdInvolution.app (e.obj V) =
      e.map ((parity k).toIdInvolution.app V) := by
  obtain ⟨T, _, hT, -, ⟨i⟩⟩ := h
  have := IsMultitensor.monoidalPreadditiveB k (C := P)
  obtain ⟨θ, hθ⟩ := exists_monoidalInvolution_of_isDeligneProduct hT (parity k)
  refine ⟨θ, fun V => ?_⟩
  rw [← cancel_mono (i.hom.app V), ← θ.toIdInvolution.naturality, i.hom.naturality]
  exact congrArg (i.hom.app V ≫ ·) (hθ (𝟙_ C) V)

end RefinedNotions
