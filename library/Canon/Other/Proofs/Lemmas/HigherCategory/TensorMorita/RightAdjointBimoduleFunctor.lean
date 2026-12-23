import Canon.Other.Proofs.HigherCategory.BraidedMorita.Centered
import Canon.Other.Proofs.Lemmas.Category.Action.Adjunction
import Canon.Other.Proofs.Lemmas.Category.LaxLinearRigid
import Canon.Other.Proofs.Lemmas.Category.ModuleCategory.RightAdjoint

/-!
# The right adjoint of a bimodule functor

A right adjoint of a bimodule functor is a bimodule functor when its two comparisons are
invertible, as they are for a quasi-inverse; it is centred when the functor is.
-/

universe w v₀ u₀ v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

namespace Canon

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u₄} [Category.{v₄} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  [MonoidalRightAction D N] [BimoduleCategory k C D N]
  (S : BimoduleFunctor k C D M N) {R : N ⥤ M} (adj : S.toFunctor ⊣ R)

namespace BimoduleFunctor

/-- The comparison of a right adjoint with the right actions. -/
abbrev rightAdjointμᵣ (n : N) (d : D) : R.obj n ⊙ᵣ d ⟶ R.obj (n ⊙ᵣ d) :=
  adj.homEquiv _ _ (δᵣ S.toFunctor (R.obj n) d ≫ adj.counit.app n ⊵ᵣ d)

/-- The comparison with the right actions is recovered by the counit. -/
@[reassoc]
theorem map_rightAdjointμᵣ (n : N) (d : D) :
    S.toFunctor.map (rightAdjointμᵣ S adj n d) ≫ adj.counit.app (n ⊙ᵣ d) =
      δᵣ S.toFunctor (R.obj n) d ≫ adj.counit.app n ⊵ᵣ d :=
  map_homEquiv_counit adj _

variable (hR : IsRightExactLinear k R) (hl : ∀ (c : C) (n : N), IsIso (rightAdjointμ adj c n))
  (hr : ∀ n d, IsIso (rightAdjointμᵣ S adj n d))

/-- The oplax comparisons of a bimodule functor commute past the middle isomorphisms. -/
theorem δ_middle (c : C) (m : M) (d : D) :
    δᵣ S.toFunctor (c ⊙ₗ m) d ≫ δₗ S.toFunctor c m ⊵ᵣ d ≫
        (BimoduleCategory.middle k c (S.toFunctor.obj m) d).hom =
      S.toFunctor.map (BimoduleCategory.middle k c m d).hom ≫
        δₗ S.toFunctor c (m ⊙ᵣ d) ≫ c ⊴ₗ δᵣ S.toFunctor m d := by
  rw [← cancel_mono (c ⊴ₗ μᵣ S.toFunctor m d ≫ μₗ S.toFunctor c (m ⊙ᵣ d))]
  simp only [Category.assoc]
  rw [← S.μ_middle, ← MonoidalRightAction.comp_actionHomLeft_assoc,
    Functor.LeftLinear.δₗ_comp_μₗ, MonoidalRightAction.id_actionHomLeft, Category.id_comp,
    Functor.RightLinear.δᵣ_comp_μᵣ_assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc,
    Functor.RightLinear.δᵣ_comp_μᵣ, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
    Functor.LeftLinear.δₗ_comp_μₗ, Category.comp_id]

/-- A right adjoint with invertible comparisons, as a bimodule functor. -/
noncomputable def rightAdjoint : BimoduleFunctor k C D N M where
  toFunctor := R
  rightExactLinear := hR
  leftLinear :=
    leftLinearOfIso (fun c n ↦ @asIso _ _ _ _ (rightAdjointμ adj c n) (hl c n))
      (rightAdjointμ_naturality_left adj) (fun c _ _ f ↦ rightAdjointμ_naturality_right adj c f)
      (rightAdjointμ_associativity adj) (rightAdjointμ_unitality adj)
  rightLinear :=
    letI : R.LaxRightLinear D := rightAdjointLaxRightLinear adj
    rightLinearOfIso (fun n d ↦ @asIso _ _ _ _ (μᵣ R n d) (hr n d))
      (fun n _ _ f ↦ μᵣ_naturality_right R n f) (fun f d ↦ μᵣ_naturality_left R f d)
      (μᵣ_associativity R) (μᵣ_unitality R)
  μ_middle c n d := by
    refine (adj.homEquiv _ _).symm.injective ?_
    simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
    change S.toFunctor.map (rightAdjointμ adj c n ⊵ᵣ d) ≫
        S.toFunctor.map (rightAdjointμᵣ S adj (c ⊙ₗ n) d) ≫ _ =
      _ ≫ S.toFunctor.map (c ⊴ₗ rightAdjointμᵣ S adj n d) ≫
        S.toFunctor.map (rightAdjointμ adj c (n ⊙ᵣ d)) ≫ _
    rw [adj.counit_naturality, map_rightAdjointμᵣ_assoc, map_rightAdjointμ,
      δᵣ_naturality_left_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
      map_rightAdjointμ, MonoidalRightAction.comp_actionHomLeft_assoc]
    erw [BimoduleCategory.middle_naturality]
    rw [reassoc_of% δ_middle S c (R.obj n) d,
      δₗ_naturality_right_assoc, ← MonoidalLeftAction.actionHomRight_comp,
      ← MonoidalLeftAction.actionHomRight_comp, map_rightAdjointμᵣ]

/-- The right adjoint of a centred bimodule functor is centred. -/
theorem rightAdjoint_isCentered {Z : Type u₀} [Category.{v₀} Z] [MonoidalCategory Z]
    {F : Z ⥤ DrinfeldCenter C} [F.Monoidal] {G : Z ⥤ DrinfeldCenter D} [G.Monoidal]
    {ηM : CenteredStructure k F G M} {ηN : CenteredStructure k F G N}
    (h : S.IsCentered ηM ηN) : (S.rightAdjoint adj hR hl hr).IsCentered ηN ηM := fun a n ↦ by
  have hd : δₗ S.toFunctor (F.obj a).1 (R.obj n) ≫ (ηN.iso a (S.toFunctor.obj (R.obj n))).hom =
      S.toFunctor.map (ηM.iso a (R.obj n)).hom ≫ δᵣ S.toFunctor (R.obj n) (G.obj a).1 := by
    rw [← cancel_mono (μᵣ S.toFunctor (R.obj n) (G.obj a).1), Category.assoc, Category.assoc,
      ← h a (R.obj n)]
    simp
  change rightAdjointμ adj (F.obj a).1 n ≫ R.map (ηN.iso a n).hom =
    (ηM.iso a (R.obj n)).hom ≫ rightAdjointμᵣ S adj n (G.obj a).1
  refine (adj.homEquiv _ _).symm.injective ?_
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  rw [adj.counit_naturality, map_rightAdjointμ_assoc, ηN.naturality_right, reassoc_of% hd,
    map_rightAdjointμᵣ]

/-- The comparisons of a quasi-inverse are invertible. -/
theorem isIso_rightAdjointμ [S.toFunctor.IsEquivalence] :
    (∀ (c : C) (n : N),
      IsIso (rightAdjointμ (F := S.toFunctor) S.toFunctor.asEquivalence.toAdjunction c n)) ∧
      ∀ n d, IsIso (rightAdjointμᵣ S S.toFunctor.asEquivalence.toAdjunction n d) := by
  let e := S.toFunctor.asEquivalence
  refine ⟨fun c n ↦ ?_, fun n d ↦ ?_⟩
  · exact (e.unitIso.app (c ⊙ₗ e.inverse.obj n) ≪≫ e.inverse.mapIso
      ((Functor.LeftLinear.μₗIso S.toFunctor c (e.inverse.obj n)).symm ≪≫
        (MonoidalLeftAction.actionLeft N c).mapIso (e.counitIso.app n))).isIso_hom
  · exact (e.unitIso.app (e.inverse.obj n ⊙ᵣ d) ≪≫ e.inverse.mapIso
      ((Functor.RightLinear.μᵣIso S.toFunctor (e.inverse.obj n) d).symm ≪≫
        (MonoidalRightAction.actionRight N d).mapIso (e.counitIso.app n))).isIso_hom

/-- The quasi-inverse of an equivalence of bimodule categories, as a bimodule functor. -/
noncomputable def quasiInverse [S.toFunctor.IsEquivalence]
    (hR : IsRightExactLinear k S.toFunctor.inv) : BimoduleFunctor k C D N M :=
  S.rightAdjoint S.toFunctor.asEquivalence.toAdjunction hR S.isIso_rightAdjointμ.1
    S.isIso_rightAdjointμ.2

/-- The quasi-inverse of a centred equivalence is centred. -/
theorem quasiInverse_isCentered [S.toFunctor.IsEquivalence]
    (hR : IsRightExactLinear k S.toFunctor.inv)
    {Z : Type u₀} [Category.{v₀} Z] [MonoidalCategory Z]
    {F : Z ⥤ DrinfeldCenter C} [F.Monoidal] {G : Z ⥤ DrinfeldCenter D} [G.Monoidal]
    {ηM : CenteredStructure k F G M} {ηN : CenteredStructure k F G N}
    (h : S.IsCentered ηM ηN) : (S.quasiInverse hR).IsCentered ηN ηM :=
  rightAdjoint_isCentered S _ hR _ _ h

end BimoduleFunctor

end Canon
