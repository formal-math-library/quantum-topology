/-
Crossings of a circle on a surface with its translates.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DualClass
import Canon.Lemmas.Manifold3.PointedDiagramCongr
import Canon.Lemmas.Topology.PlanarSign

/-!
# Crossings of translates

A circle on a surface and a translate of it that cross transversally in two points cross there with
opposite signs.  A simple closed curve that is homotopic to a reparametrisation of another one is
homotopic to that one or to its reverse.

## Main results

* `Published5.crossingSign_comp_inv`: reversing the second circle changes the signs.
* `Published5.homotopic_or_of_range_eq`: two simple closed curves with one image are homotopic in
  it, up to direction.
* `Published5.crossingSign_add_eq_zero`: the two crossings with a translate cancel.
-/

open scoped Manifold ContDiff
open Set Function Topology FloerAnalysis HeegaardFloer FloerTheory.AbsoluteGrading

noncomputable section

namespace Published5

section Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A curve run backwards has the opposite velocity. -/
theorem velocity_comp_inv (γ : Circle → S) (s : Circle) :
    velocity (γ ∘ Inv.inv) s = -velocity γ s⁻¹ := by
  have h : (fun θ : ℝ => chartAt ℂ ((γ ∘ Inv.inv) s) ((γ ∘ Inv.inv) (s * Circle.exp θ))) =
      fun θ : ℝ => (fun φ : ℝ => chartAt ℂ (γ s⁻¹) (γ (s⁻¹ * Circle.exp φ))) (-θ) := by
    funext θ
    simp only [comp_apply, mul_inv_rev, Circle.exp_neg, mul_comm]
  have h' := deriv_comp_neg (fun φ : ℝ => chartAt ℂ (γ s⁻¹) (γ (s⁻¹ * Circle.exp φ))) 0
  rw [neg_zero] at h'
  unfold velocity
  rw [h]
  exact h'

/-- Reversing the second of two circles changes the signs of their crossings. -/
theorem crossingSign_comp_inv (γ γ' : Circle → S) (s t : Circle) :
    crossingSign γ (γ' ∘ Inv.inv) s t = -crossingSign γ γ' s t⁻¹ := by
  rw [crossingSign, crossingSign, velocity_comp_inv, mul_neg, Complex.neg_im, Left.sign_neg]
  simp

/-- Reversing the first of two circles changes the signs of their crossings. -/
theorem crossingSign_inv_comp (γ γ' : Circle → S) (s t : Circle) :
    crossingSign (γ ∘ Inv.inv) γ' s t = -crossingSign γ γ' s⁻¹ t := by
  rw [crossingSign, crossingSign, velocity_comp_inv, map_neg, neg_mul, Complex.neg_im,
    Left.sign_neg]
  simp

end Signs

/-- The inversion of the circle has degree `-1`. -/
theorem degree_invMap : Circle.degree Circle.invMap = -1 :=
  (Circle.degree_invMap_comp (.id Circle)).trans (congrArg Neg.neg Circle.degree_id)

/-- A homeomorphism of the circle is homotopic to the identity or to the inversion. -/
theorem homeomorph_homotopic_or (ρ : Circle ≃ₜ Circle) :
    (ρ : C(Circle, Circle)).Homotopic (.id Circle) ∨
      (ρ : C(Circle, Circle)).Homotopic Circle.invMap :=
  (Circle.degree_homeomorph ρ).imp
    (fun h => Circle.homotopic_of_degree_eq (h.trans Circle.degree_id.symm))
    fun h => Circle.homotopic_of_degree_eq (h.trans degree_invMap.symm)

/-- Two simple closed curves with the same image are homotopic in it, or one is homotopic to the
reverse of the other. -/
theorem homotopic_or_of_range_eq {M : Type*} [TopologicalSpace M] {e e' : C(Circle, M)}
    (he : IsEmbedding e) (he' : IsEmbedding e') (h : range e = range e') :
    e.Homotopic e' ∨ e.Homotopic (e'.comp Circle.invMap) := by
  obtain ⟨ρ, hρ⟩ := Manifold3.exists_circle_reparametrisation he he' h
  have h' : e = e'.comp (ρ : C(Circle, Circle)) := ContinuousMap.ext fun u => (hρ u).symm
  rcases homeomorph_homotopic_or ρ with hh | hh
  · exact Or.inl (h' ▸ (ContinuousMap.Homotopic.refl e').comp hh)
  · exact Or.inr (h' ▸ (ContinuousMap.Homotopic.refl e').comp hh)

/-- **The two crossings of a circle with a translate cancel.**  Two embedded circles of a compact
surface cross transversally in two points, and every map to the circle of degree zero along the
first has degree zero along the second.  Then the signs of the crossings are opposite. -/
theorem crossingSign_add_eq_zero {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] {γ γ' : Circle → S}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    (hγ' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ')
    (htr : ∀ s t, γ s = γ' t → crossingSign γ γ' s t ≠ 0)
    (hdeg : ∀ u, Bruschlinsky.degree (circleMap hγ) u = 0 →
      Bruschlinsky.degree (circleMap hγ') u = 0) {s t s' t' : Circle} (hs : γ s = γ' t)
    (hs' : γ s' = γ' t') (hne : γ s ≠ γ s')
    (h : range γ ∩ range γ' = {γ s, γ s'}) :
    crossingSign γ γ' s t + crossingSign γ γ' s' t' = 0 := by
  obtain ⟨u, hu, h0⟩ := exists_isDualClass hγ
  have hset : {p : Circle × Circle | γ p.1 = γ' p.2} = {(s, t), (s', t')} := by
    ext ⟨a, b⟩
    constructor
    · intro (hab : γ a = γ' b)
      have ha : γ a ∈ ({γ s, γ s'} : Set S) := h ▸ ⟨mem_range_self a, b, hab.symm⟩
      rcases ha with e | e
      · exact Or.inl (Prod.ext (hγ.isEmbedding.injective e)
          (hγ'.isEmbedding.injective ((hab.symm.trans e).trans hs)))
      · exact Or.inr (Prod.ext (hγ.isEmbedding.injective e)
          (hγ'.isEmbedding.injective ((hab.symm.trans e).trans hs')))
    · rintro (e | e) <;> cases e
      exacts [hs, hs']
  have hpair : (s, t) ≠ (s', t') := fun e => hne (congrArg γ (congrArg Prod.fst e))
  have hsum := hu γ' hγ' htr
  rw [hdeg u h0, algebraicIntersection, hset, finsum_mem_pair hpair] at hsum
  exact hsum.symm

end Published5
