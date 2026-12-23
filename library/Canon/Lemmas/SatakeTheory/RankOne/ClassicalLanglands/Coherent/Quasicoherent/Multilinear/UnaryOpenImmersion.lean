import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Quasicoherent.Multilinear.Elementary

/-!
# Universal maps in one variable along open immersions

The target of a universal multilinear map in one variable is the inverse image, so along an open
immersion such a map is bijective on the sections over an open whose sections do not change by
intersection with the image.

## Main results

* `AlgebraicGeometry.Scheme.ComplexMultilinearMap.IsUniversal.bijective_app_of_isOpenImmersion`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.ComplexMultilinearMap

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} {f : Y ⟶ X} {ι : Type} [Fintype ι] [LinearOrder ι] [Unique ι]
  {K : ι → CochainComplex X.Modules ℤ} {T : CochainComplex Y.Modules ℤ}
  {u : ComplexMultilinearMap f K T}

/-- A universal map in one variable along an open immersion is bijective on sections that do not
change by intersection with the image. -/
theorem IsUniversal.bijective_app_of_isOpenImmersion (hu : u.IsUniversal) [IsOpenImmersion f]
    (U : X.Opens) (n : ℤ)
    (h : Function.Bijective (((K default).X n).res (inf_le_left : U ⊓ f.opensRange ≤ U))) :
    Function.Bijective fun v : Γ((K default).X n, U) =>
      u.app U (uniqueElim (α := fun a => GradedSection (K a) U) ⟨n, v⟩) n := by
  have hp := isUniversal_toPullback f K
  obtain ⟨H, hH, -⟩ := hp n _ (u.degreeMap (𝟙 (T.X n)))
  obtain ⟨H', hH', -⟩ := hu n _ ((toPullback f K).degreeMap (𝟙 _))
  have : IsIso H := ⟨⟨H', hp.hom_ext fun V x _ => (congrArg (H'.app _) (hH V x)).trans (hH' V x),
    hu.hom_ext fun V x _ => (congrArg (H.app _) (hH' V x)).trans (hH V x)⟩⟩
  let M := (K default).X n
  have hle : f ⁻¹ᵁ U ≤ f ⁻¹ᵁ (U ⊓ f.opensRange) := fun p hp => ⟨hp, p, rfl⟩
  have key : ∀ v : Γ(M, U),
      u.app U (uniqueElim (α := fun a => GradedSection (K a) U) ⟨n, v⟩) n =
        H.app (f ⁻¹ᵁ U) (pullbackSectionHom f M hle (M.res inf_le_left v)) := by
    intro v
    refine (hH U _).symm.trans (congrArg (H.app _) ?_)
    rw [pullbackSection_res]
    refine Eq.trans ?_ (res_self (M := (pullback f).obj M) (pullbackSec f M U v)).symm
    refine congrArg (pullbackSec f M U) ?_
    change GradedSection.component
      (uniqueElim (α := fun a => GradedSection (K a) U) (⟨n, v⟩ : GradedSection (K default) U)
        default) n = v
    rw [uniqueElim_default, GradedSection.component_self ⟨n, v⟩]
  rw [funext key]
  exact (ConcreteCategory.bijective_of_isIso (H.app (f ⁻¹ᵁ U))).comp
    ((bijective_pullbackSection_of_isOpenImmersion f M hle
      ((f.image_preimage_eq_opensRange_inf U).trans (inf_comm _ _))).comp h)

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.ComplexMultilinearMap

end
