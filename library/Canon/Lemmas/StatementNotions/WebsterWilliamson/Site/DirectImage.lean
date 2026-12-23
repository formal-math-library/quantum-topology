import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BaseChange
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Small
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StackMap
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Sites.CoverLifting

/-!
# Inverse and direct images of sheaves on quotient stacks

The charts of the source of a smooth map of quotient stacks are charts of the target. This functor
is continuous and cocontinuous, since an étale morphism to the image of a chart comes from an étale
morphism to the chart. If the fibre products with the charts of the target are charts of the source,
sheaves have a direct image, which is right adjoint to the inverse image.

## Main definitions

* `WebsterWilliamson.QuotientStack.inverseImage`: sheaves on the charts of the source as charts of
  the target.
* `WebsterWilliamson.QuotientStack.adjointSections`: the direct image.
* `WebsterWilliamson.QuotientStack.adjointSectionsAdjunction`
-/

open CategoryTheory Limits

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Chart

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T} (hφ : φ.IsSmooth)

/-- An étale morphism to the image of a chart comes from an étale morphism to the chart. -/
theorem exists_isEtale_chartMap {p : Chart S F} {q : Chart T F} (b : q ⟶ (chartMap hφ).obj p)
    (hb : IsEtale b) : ∃ (p' : Chart S F) (a : p' ⟶ p) (e : (chartMap hφ).obj p' ⟶ q), IsEtale a ∧
      e ≫ b = (chartMap hφ).map a ∧ Set.range (PrimeSpectrum.comap b.algHom.toRingHom) ⊆
        Set.range (PrimeSpectrum.comap a.algHom.toRingHom) := by
  let b' : p.ring →ₐ[k] q.ring := b.algHom
  let : Algebra p.ring q.ring := b'.toRingHom.toAlgebra
  have : Algebra.Etale p.ring q.ring := hb.etale
  let p' := p.ofEtale q.ring
  let i : q.ring →ₐ[k] ((chartMap hφ).obj p').ring :=
    ⟨RingHom.id _, fun c => (b'.commutes c).symm⟩
  refine ⟨p', p.ofEtaleMap q.ring, Hom.mk (p := (chartMap hφ).obj p') i 0 (fun c => ?_)
    (mapGroup i b.translation)⁻¹ ?_ hb.level_eq.ge, isEtale_ofEtaleMap _ _, ?_, ?_⟩
  · have h := b.algHom_frobenius c
    rw [hb.power_eq, zpow_zero, AlgEquiv.one_apply] at h
    rw [zpow_zero, AlgEquiv.one_apply]
    exact h.symm
  · rw [inv_smul_eq_iff, ← mapPoint_smul, b.translation_smul, ← mapPoint_comp]
    exact φ.onPoints_mapPoint _ _
  · exact Hom.ext rfl ((zero_add _).trans hb.power_eq)
      ((mul_inv_cancel _).trans (map_one (φ.onGroup _)).symm)
  · exact fun P hP => hP

theorem Chart.IsEtale.chartMap {p q : Chart S F} {a : p ⟶ q} (ha : IsEtale a) :
    IsEtale ((chartMap hφ).map a) := ha

theorem Chart.IsBaseChange.chartMap {p q r s : Chart S F} {h' : s ⟶ p} {f' : s ⟶ q} {g : p ⟶ r}
    {h : q ⟶ r} (H : IsBaseChange h' f' g h) :
    IsBaseChange ((chartMap hφ).map h') ((chartMap hφ).map f') ((chartMap hφ).map g)
      ((chartMap hφ).map h) :=
  ⟨by rw [← Functor.map_comp, ← Functor.map_comp, H.1], H.2⟩

theorem coverPreserving_chartMap :
    CoverPreserving (etaleTopology S F) (etaleTopology T F) (chartMap hφ) where
  cover_preserve hR P := by
    obtain ⟨q, a, ha, ha', hP⟩ := hR P
    exact ⟨_, _, Sieve.image_mem_functorPushforward _ _ ha, ha'.chartMap hφ, hP⟩

instance isCocontinuous_chartMap :
    (chartMap hφ).IsCocontinuous (etaleTopology S F) (etaleTopology T F) where
  cover_lift {p R} hR P := by
    obtain ⟨q, b, hb, hb', hP⟩ := hR P
    obtain ⟨p', a, e, ha, he, hab⟩ := exists_isEtale_chartMap hφ b hb'
    exact ⟨p', a, show R ((chartMap hφ).map a) from he ▸ R.downward_closed hb e, ha, hab hP⟩

instance isContinuous_chartMap :
    (chartMap hφ).IsContinuous (etaleTopology S F) (etaleTopology T F) where
  op_comp_isSheaf_of_types G X R hR := by
    have hG := (isSheaf_iff_isSheaf_of_type _ _).1 G.2
    let E : Presieve X := fun Y g => R g ∧ IsEtale g
    have : E.HasPairwisePullbacks := ⟨fun {Y Z} f hf g hg => by
      obtain ⟨s, h', f', hh', H⟩ := hg.2.exists_isBaseChange f
      exact (H.isPullback hh' hg.2).hasPullback⟩
    have : (chartMap hφ).PreservesPairwisePullbacks E := ⟨fun Y Z f g _ hg => by
      obtain ⟨s, h', f', hh', H⟩ := hg.2.exists_isBaseChange f
      exact preservesLimit_of_preserves_limit_cone (H.isPullback hh' hg.2).isLimit
        ((isLimitMapConePullbackConeEquiv _ H.1).symm
          ((H.chartMap hφ).isPullback (hh'.chartMap hφ) (hg.2.chartMap hφ)).isLimit)⟩
    have hE : Sieve.generate E ∈ etaleTopology S F X := fun P => by
      obtain ⟨q, f, h₁, h₂, h₃⟩ := hR P
      exact ⟨q, f, Sieve.le_generate E q f ⟨h₁, h₂⟩, h₂, h₃⟩
    refine Presieve.isSheafFor_subsieve_aux _ (S := Sieve.generate E)
      ((Sieve.generate_le_iff _ _).2 fun _ _ h => h.1) ?_ fun Y f _ => ?_
    · rw [← Presieve.isSheafFor_iff_generate,
        Presieve.IsSheafFor.comp_iff_of_preservesPairwisePullbacks,
        Presieve.isSheafFor_iff_generate, Sieve.generate_map_eq_functorPushforward]
      exact hG _ ((coverPreserving_chartMap hφ).cover_preserve hE)
    · intro x y₁ y₂ hy₁ hy₂
      apply (hG.isSeparated _ ((coverPreserving_chartMap hφ).cover_preserve
        ((etaleTopology S F).pullback_stable f hE))).ext
      rintro Y _ ⟨Z, g, h, hg, rfl⟩
      simpa using! congrArg _ ((hy₁ g hg).trans (hy₂ g hg).symm)

variable (R : Type) [CommRing R]

/-- The inverse image of sheaves for a smooth map of quotient stacks. -/
def inverseImage :
    Sheaf (etaleTopology T F) (ModuleCat.{0} R) ⥤ Sheaf (etaleTopology S F) (ModuleCat.{0} R) :=
  (chartMap hφ).sheafPushforwardContinuous _ _ _

section Adjunction

variable {hφ} {v : Chart T F ⥤ Chart S F} (adj : chartMap hφ ⊣ v)

/-- The direct image of sheaves: their sections on the fibre products with the charts. -/
def adjointSections :
    Sheaf (etaleTopology S F) (ModuleCat.{0} R) ⥤ Sheaf (etaleTopology T F) (ModuleCat.{0} R) :=
  haveI := adj.isContinuous_of_isCocontinuous (etaleTopology S F) (etaleTopology T F)
  v.sheafPushforwardContinuous _ _ _

/-- The inverse image is left adjoint to the direct image. -/
def adjointSectionsAdjunction : inverseImage (F := F) hφ R ⊣ adjointSections R adj :=
  haveI := adj.isContinuous_of_isCocontinuous (etaleTopology S F) (etaleTopology T F)
  adj.sheafPushforwardContinuous _ _

instance : (inverseImage (F := F) hφ R).Additive where

instance : (inverseImage (F := F) hφ R).Linear R where

instance : PreservesFiniteLimits (inverseImage (F := F) hφ R) := by
  have : PreservesFiniteLimits (inverseImage (F := F) hφ R ⋙ sheafToPresheaf _ _) :=
    inferInstanceAs (PreservesFiniteLimits
      (sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj (chartMap hφ).op))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf _ _)

instance : PreservesFiniteColimits (inverseImage (F := F) hφ R) := by
  have (q : (Chart T F)ᵒᵖ) : HasLimitsOfShape (StructuredArrow q (chartMap (F := F) hφ).op)
    (ModuleCat.{0} R) := hasLimitsOfShape_of_essentiallySmall.{0, 0} _ _
  have := ((chartMap hφ).sheafAdjunctionCocontinuous (ModuleCat.{0} R) (etaleTopology S F)
    (etaleTopology T F)).leftAdjoint_preservesColimits
  exact inferInstanceAs
    (PreservesFiniteColimits ((chartMap (F := F) hφ).sheafPushforwardContinuous _ _ _))

instance : (adjointSections R adj).Additive where

end Adjunction

end WebsterWilliamson.QuotientStack
