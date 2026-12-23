/-
The universal bundle of capped surfaces as a semidirect product.
-/
import Canon.Lemmas.StableMappingClass.Kappa.Proofs.CappingModel

/-!
# The bundle group in the model

In genus at least two the fundamental group of the universal bundle of capped surfaces is the
semidirect product of the surface group by the base through the marked action: a pair `(w, φ)` is
`φ` in the base with the class keeping the point that acts as `conj w ∘ φ`.

## Main results

* `StableMappingClass.exists_bundleModel`: the isomorphism.
-/

open Set Function
open scoped Manifold ContDiff
open FundamentalGroup (circleLoop fromPath)
open Surface (surfaceRelator surfaceGroup)
open Surface.Johnson (wordStabilizer)
open StableMappingClass.Kappa (pointedAct pointedGroup pointedProj)

noncomputable section

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {S' : Type} [TopologicalSpace S'] [T2Space S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡 2) S'} {e : S → S'} {x : S'}
  {g : ℕ} {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({x} : Set S')}

/-- **The bundle group in the model.**  It is the bundle of the marked action, and the
classifying map to the classes keeping the point is the point map of the model. -/
theorem exists_bundleModel (hS : Surface.IsOfType S g 1 0) (hS' : Surface.IsOfType S' g 0 0)
    (hg : 2 ≤ g) (hge : IsGluingOn o o' e 0 1) (hxe : x ∉ range e)
    (hcap : IsPointedExtensionHom o o' x cap e)
    {c : C(Circle, S)} (hci : Injective c) (hcr : range c = (𝓡∂ 2).boundary S)
    (hx : c 1 ∈ (𝓡∂ 2).boundary S) (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g))
    (hμ : μ (fromPath (Path.Homotopic.Quotient.mk (circleLoop c))) = surfaceRelator g)
    (E : Surface.Mod o (∅ : Set S) ≃* wordStabilizer g)
    (hE : ∀ φ, (E φ : MulAut _) = markedAction hx μ φ) (hT : Closing.TwistKernel g) :
    ∃ (Q : Surface.Mod o' ({x} : Set S') ≃* pointedGroup g)
      (Φ : Kappa.SurfaceBundle ((pointedAct g).rangeRestrict.comp E.toMonoidHom) ≃*
        bundleGroup o o' x cap),
      (∀ φ, Q (cap φ) = (pointedAct g).rangeRestrict (E φ)) ∧
      (∀ y, bundleProj o o' x cap (Φ y) = y.right) ∧
      ∀ y, Q (bundlePoint o o' x cap (Φ y)) = Kappa.pointMap hT _ y := by
  obtain ⟨Q, hQ, hforget⟩ := exists_capModel hS hS' hg hge hxe hcap hci hcr hx μ hμ E hE
  set ρ := (pointedAct g).rangeRestrict.comp E.toMonoidHom
  have hproj : ∀ y, pointedProj g (Kappa.pointMap hT ρ y) = pointedProj g (Q (cap y.right)) :=
    fun y => (DFunLike.congr_fun (Kappa.pointedProj_comp_pointMap hT ρ) y).trans
      (congrArg (pointedProj g) (hQ y.right).symm)
  have hmem : ∀ y : Kappa.SurfaceBundle ρ,
      (y.right, Q.symm (Kappa.pointMap hT ρ y)) ∈ bundleGroup o o' x cap := fun y => by
    refine ((hforget (Q.symm _) (cap y.right)).2 ?_).symm
    rw [Q.apply_symm_apply, hproj]
  let Φ₀ : Kappa.SurfaceBundle ρ →* bundleGroup o o' x cap :=
    MonoidHom.mk' (fun y => ⟨(y.right, Q.symm (Kappa.pointMap hT ρ y)), hmem y⟩) fun y z => by
      exact Subtype.ext (Prod.ext rfl (by simp))
  have hinner : ∀ z, Kappa.pointMap hT ρ z =
      Kappa.pointedInner hT z.left * ρ z.right := fun z => by
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right z]
    rw [map_mul, Kappa.pointMap_inl, Kappa.pointMap_inr]
  have hinj : Injective Φ₀ := fun y z h => by
    have h1 : y.right = z.right := congrArg (fun p => p.1.1) h
    have h2 : Kappa.pointMap hT ρ y = Kappa.pointMap hT ρ z :=
      Q.symm.injective (congrArg (fun p => p.1.2) h)
    rw [hinner, hinner, h1] at h2
    exact SemidirectProduct.ext (Closing.conj_surfaceGroup_injective hg
      (congrArg Subtype.val (mul_right_cancel h2))) h1
  have hsur : Surjective Φ₀ := by
    rintro ⟨⟨φ, z⟩, hz⟩
    have h := (hforget z (cap φ)).1 (Eq.symm hz)
    rw [← div_eq_one, ← map_div, ← MonoidHom.mem_ker, ← Kappa.range_pointedInner hT] at h
    obtain ⟨w, hw⟩ := h
    refine ⟨⟨w, φ⟩, Subtype.ext (Prod.ext rfl (Q.injective ?_))⟩
    change Q (Q.symm (Kappa.pointMap hT ρ ⟨w, φ⟩)) = Q z
    rw [Q.apply_symm_apply, hinner, hw]
    change Q z / Q (cap φ) * ρ φ = Q z
    rw [hQ]
    exact div_mul_cancel _ _
  exact ⟨Q, MulEquiv.ofBijective Φ₀ ⟨hinj, hsur⟩, hQ, fun y => rfl,
    fun y => Q.apply_symm_apply _⟩

end StableMappingClass
