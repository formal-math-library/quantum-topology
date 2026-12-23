/-
Nested loops around a puncture: from surfaces over the half-plane to surfaces over any model.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurveTransfer
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Surface.PuncturedType

/-!
# Nested loops around a puncture: change of model

Two smooth simple closed curves of a punctured surface which bound, in the closed surface, nested
discs around the same puncture have the same class in the skein algebra.  This file reduces the
statement for a surface charted over any model with corners, on a type of any universe, to the
statement for surfaces charted over the half-plane on types of the lowest universe, where the
constructions of surface topology of this library live: the surface is replaced by its copy over
the half-plane (`Skein.exists_halfSpace_model`), the two curves and the presentation of the
punctured surface are carried along, and the classes of the curves correspond under the induced
isomorphism of skein algebras (`Skein.KCF.mapAlgEquiv_curveClass_range`).

## Main results

* `Skein.KCF.curveClass_eq_of_nested_of_forall_halfSpace`: the reduction.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- **Nested loops around a puncture: change of model.**  Suppose that on every punctured
surface charted over the half-plane, on a type of the lowest universe, two smooth simple closed
curves which bound nested discs around the puncture `v` in the closed surface `Sbar` have the
same class in the skein algebra.  Then the same holds on every punctured surface in `Sbar`,
charted over any model with corners. -/
theorem curveClass_eq_of_nested_of_forall_halfSpace {R : Type*} [CommRing R] (A : Rˣ)
    {Sbar : Type*} [TopologicalSpace Sbar] {g s : ℕ} {v : Sbar}
    (hH : ∀ (F₀ : Type) [TopologicalSpace F₀] [ChartedSpace (EuclideanHalfSpace 2) F₀]
      [IsManifold (𝓡∂ 2) ∞ F₀] [T2Space F₀] (o₀ : Manifold.Orientation (𝓡∂ 2) F₀)
      (ι₀ : F₀ → Sbar), Surface.IsPuncturedSurface ι₀ g s → v ∉ range ι₀ →
      ∀ γ γ' : C(Circle, F₀), Function.Injective γ →
      ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t : ℝ => γ (Circle.exp t)) →
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) →
      Function.Injective γ' →
      ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t : ℝ => γ' (Circle.exp t)) →
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ' (Circle.exp t)) t ≠ 0) →
      ∀ f f' : ↥(closedBall (0 : ℂ) 1) → Sbar, Topology.IsEmbedding f →
      f '' {z | ‖(z : ℂ)‖ = 1} = ι₀ '' range γ → range f ∩ (range ι₀)ᶜ = {v} →
      Topology.IsEmbedding f' → f' '' {z | ‖(z : ℂ)‖ = 1} = ι₀ '' range γ' →
      range f' ∩ (range ι₀)ᶜ = {v} → range f' ⊆ f '' {z | ‖(z : ℂ)‖ < 1} →
      curveClass o₀ R A (range γ) = curveClass o₀ R A (range γ'))
    (o : Manifold.Orientation I S) (ι : S → Sbar) (hS : Surface.IsPuncturedSurface ι g s)
    (hv : v ∉ range ι) (γ γ' : C(Circle, S)) (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (himm : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z)) (hinj' : Function.Injective γ')
    (hsm' : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ' (Circle.exp t))
    (himm' : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ' (Circle.exp t)) t ≠ 0)
    (hint' : ∀ z, I.IsInteriorPoint (γ' z))
    {f f' : ↥(closedBall (0 : ℂ) 1) → Sbar} (hf : Topology.IsEmbedding f)
    (hfC : f '' {z | ‖(z : ℂ)‖ = 1} = ι '' range γ) (hfV : range f ∩ (range ι)ᶜ = {v})
    (hf' : Topology.IsEmbedding f') (hfC' : f' '' {z | ‖(z : ℂ)‖ = 1} = ι '' range γ')
    (hfV' : range f' ∩ (range ι)ᶜ = {v}) (hnest : range f' ⊆ f '' {z | ‖(z : ℂ)‖ < 1}) :
    curveClass o R A (range γ) = curveClass o R A (range γ') := by
  -- the same surface over the half-plane, on a type of the lowest universe
  obtain ⟨F₀, _, _, _, o₀, Φ, hF₀, hΦ⟩ := exists_halfSpace_model o hS.isOfType
  have := hF₀.t2Space
  have hS₀ : Surface.IsPuncturedSurface (ι ∘ Φ.symm) g s :=
    hS.comp_homeomorph Φ.symm.toHomeomorph
  have hr : range (ι ∘ Φ.symm) = range ι := Φ.symm.surjective.range_comp ι
  -- the two curves, carried along
  let γ₀ : C(Circle, F₀) := ⟨fun z => Φ (γ z), Φ.continuous.comp γ.continuous⟩
  let γ₀' : C(Circle, F₀) := ⟨fun z => Φ (γ' z), Φ.continuous.comp γ'.continuous⟩
  have himg : ∀ c : C(Circle, S), (ι ∘ Φ.symm) '' range (fun z => Φ (c z)) = ι '' range c := by
    intro c
    rw [← range_comp, ← range_comp]
    congr 1
    funext z
    simp
  have key : curveClass o₀ R A (range γ₀) = curveClass o₀ R A (range γ₀') :=
    hH F₀ o₀ (ι ∘ Φ.symm) hS₀ (hr ▸ hv) γ₀ γ₀' (Φ.injective.comp hinj)
      (contMDiff_diffeomorph_comp_circle Φ hsm) (mfderiv_diffeomorph_comp_circle_ne_zero Φ hsm himm)
      (Φ.injective.comp hinj') (contMDiff_diffeomorph_comp_circle Φ hsm')
      (mfderiv_diffeomorph_comp_circle_ne_zero Φ hsm' himm') f f' hf
      (hfC.trans (himg γ).symm) (hr ▸ hfV) hf' (hfC'.trans (himg γ').symm) (hr ▸ hfV') hnest
  -- the classes correspond under the isomorphism of skein algebras
  refine (SkeinAlgebra.mapAlgEquiv (R := R) (A := A) Φ hΦ).injective ?_
  rw [mapAlgEquiv_curveClass_range Φ hΦ γ hinj hsm himm hint,
    mapAlgEquiv_curveClass_range Φ hΦ γ' hinj' hsm' himm' hint']
  exact key

end Skein.KCF
