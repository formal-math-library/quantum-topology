/-
The vertical Euler class of the universal bundle in the model.
-/
import Canon.Lemmas.StableMappingClass.BoundaryTwist.Unique
import Canon.Lemmas.StableMappingClass.ExtensionClass.Transport
import Canon.Lemmas.StableMappingClass.Kappa.BundleTransport
import Canon.Lemmas.StableMappingClass.Kappa.Proofs.BundleModel

/-!
# The Euler class in the model

Let the left boundary twist act in a marking as the conjugation by the surface word to the power
`ε = ±1`.  Then the vertical Euler class of the bundle of capped surfaces exists, is unique, and
is `ε` times the pull-back along the point map of the class of the pointed group.

## Main results

* `StableMappingClass.exists_eulerModel`
-/

open Set Function groupCohomology CategoryTheory
open scoped Manifold ContDiff
open FundamentalGroup (circleLoop fromPath)
open Surface (surfaceRelator)
open Surface.Johnson (wordStabilizer)
open StableMappingClass.Kappa (pointedAct pointedGroup pointMap wordTwist)

noncomputable section

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {S' : Type} [TopologicalSpace S'] [T2Space S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡 2) S'} {e : S → S'} {x : S'}
  {g : ℕ} {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({x} : Set S')}

/-- **The vertical Euler class in the model.** -/
theorem exists_eulerModel (hS : Surface.IsOfType S g 1 0) (hS' : Surface.IsOfType S' g 0 0)
    (hg : 2 ≤ g) (hge : IsGluingOn o o' e 0 1) (hxe : x ∉ range e)
    (hcap : IsPointedExtensionHom o o' x cap e)
    {c : C(Circle, S)} (hci : Injective c) (hcr : range c = (𝓡∂ 2).boundary S)
    (hx : c 1 ∈ (𝓡∂ 2).boundary S) (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g))
    (hμ : μ (fromPath (Path.Homotopic.Quotient.mk (circleLoop c))) = surfaceRelator g)
    (E : Surface.Mod o (∅ : Set S) ≃* wordStabilizer g)
    (hE : ∀ φ, (E φ : MulAut _) = markedAction hx μ φ) (hT : Closing.TwistKernel g)
    {t : Surface.Mod o (∅ : Set S)} (ht : IsLeftBoundaryTwist o t) {ε : ℤˣ}
    (hεt : markedAction hx μ t = MulAut.conj (surfaceRelator g ^ (ε : ℤ)))
    {ψ : groupCohomology (Rep.trivial ℚ (pointedGroup g) ℚ) 2}
    (hψ : IsExtensionClass (pointedAct g).rangeRestrict (wordTwist g) ψ) :
    ∃ Φ : Kappa.SurfaceBundle ((pointedAct g).rangeRestrict.comp E.toMonoidHom) ≃*
        bundleGroup o o' x cap,
      (bundleProj o o' x cap).comp Φ.toMonoidHom = SemidirectProduct.rightHom ∧
      (∃ ev, IsVerticalEulerClass o o' x cap ev) ∧
      ∀ ev, IsVerticalEulerClass o o' x cap ev →
        groupCohomology.map Φ.toMonoidHom (𝟙 (Rep.trivial ℚ _ ℚ)) 2 ev =
          ((ε : ℤ) : ℚ) • groupCohomology.map (pointMap hT _) (𝟙 (Rep.trivial ℚ _ ℚ)) 2 ψ := by
  obtain ⟨Q, Φ, hQ, hΦ, hpoint⟩ :=
    exists_bundleModel hS hS' hg hge hxe hcap hci hcr hx μ hμ E hE hT
  have hEt : E t = wordTwist g ^ (ε : ℤ) := Subtype.ext (by
    rw [hE, hεt, SubgroupClass.coe_zpow, Kappa.coe_wordTwist, map_zpow])
  have hψε := hψ.zpow_unit ε
  have hclass := hψε.map_mulEquiv E.symm Q.symm (q' := cap) fun θ =>
    Q.injective (by rw [hQ, E.apply_symm_apply, Q.apply_symm_apply])
  rw [← hEt, E.symm_apply_apply] at hclass
  refine ⟨Φ, MonoidHom.ext hΦ, ⟨_, ⟨e, hge, hxe, hcap⟩, t, _, ht, hclass, rfl⟩, ?_⟩
  rintro _ ⟨-, t', e', ht', he', rfl⟩
  have := hS.t2Space
  have hconn : IsPreconnected ((𝓡∂ 2).boundary S) := by
    have hs : Surjective (⇑Circle.exp) := fun z => ⟨_, Circle.exp_arg z⟩
    rw [← hcr, ← hs.range_comp]
    exact isPreconnected_range (c.continuous.comp Circle.exp.continuous)
  obtain rfl := ht'.eq_of_isPreconnected hconn ht
  rw [he'.unique hclass]
  refine (map_hom_comp Φ.toMonoidHom (bundlePoint o o' x cap) _).trans
    ((map_hom_comp _ Q.symm.symm.toMonoidHom _).trans ?_)
  rw [map_smul, show Q.symm.symm.toMonoidHom.comp ((bundlePoint o o' x cap).comp Φ.toMonoidHom) =
    pointMap hT ((pointedAct g).rangeRestrict.comp E.toMonoidHom) from MonoidHom.ext hpoint]

end StableMappingClass
