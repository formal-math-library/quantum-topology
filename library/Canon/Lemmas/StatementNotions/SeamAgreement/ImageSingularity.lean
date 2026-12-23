/-
Gauge fixings with image charges in a given embedding.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.Manifold.Propagator.LocalForm
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamSetting
import Canon.Lemmas.StatementNotions.SeamAgreement.ProductShape
import Canon.Lemmas.StatementNotions.SeamAgreement.SymmetricForm

/-!
# Gauge fixings with image charges

For an embedding of product shape at a seam the two pieces have gauge fixings whose propagators have
the singularities of the angular form with image charges.

## Main results

* `StatementNotions.HasProductShape.exists_gaugeFixing`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open Manifold (IsSmoothForm IsSmoothFormOn)
open BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions

variable {n : ℕ} {P Q : PolarisedManifold n}

variable {N : ℕ} {A : AngularForm.Data (𝓡∂ (n + 1)) P.M N}

/-- **Image charges made with a bump** have the singularity of those of the symmetric angular
form. -/
theorem haveSameSingularityAt_of_germ (ho : A.orientation = P.orientation) (hs : ∀ x, A.s x = 0)
    (hg : ∀ a b, ‖a‖ = ‖b‖ → A.g a = A.g b) {f : Q.M → P.M}
    (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) {φ ψ : P.M → P.M} {W : Set P.M} (hW : IsOpen W)
    (hφ : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ φ W)
    (hψ : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ ψ W) {b : Q.M} (hb : f b ∈ W)
    {η γ : Q.PairForm n} (hγ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ)
    (hη : ∀ᶠ q in 𝓝 (b, b), η q =
      Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map f f) (meanPullback A A.e A.e -
          Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (Prod.map φ ψ) (meanPullback A A.e A.e)) q - γ q) :
    HaveSameSingularityAt b η (pairPullback f f (symmetricAngularForm A.e) -
      pairPullback (φ ∘ f) (ψ ∘ f) (symmetricAngularForm A.e)) := by
  set I := 𝓡∂ (n + 1)
  set II := I.prod I
  obtain ⟨δ, hδ, he⟩ := exists_symmetricAngularForm_eq A ho hs hg
  have hO : IsOpen ((f ⁻¹' W) ×ˢ (f ⁻¹' W)) :=
    (hW.preimage hf.continuous).prod (hW.preimage hf.continuous)
  have hφf : ∀ x ∈ f ⁻¹' W, ContMDiffAt I I ∞ (φ ∘ f) x := fun x hx =>
    (hφ.contMDiffAt (hW.mem_nhds hx)).comp x (hf x)
  have hψf : ∀ x ∈ f ⁻¹' W, ContMDiffAt I I ∞ (ψ ∘ f) x := fun x hx =>
    (hψ.contMDiffAt (hW.mem_nhds hx)).comp x (hf x)
  obtain ⟨β, hβ, hβe⟩ := ((hδ.isSmoothFormOn univ).pullback hO (f := Prod.map (φ ∘ f) (ψ ∘ f))
    (fun q hq => ((hφf _ hq.1).prodMap' (hψf _ hq.2)))
    (mapsTo_univ _ _)).exists_isSmoothForm_eventuallyEq hO (x := (b, b)) ⟨hb, hb⟩
  refine ⟨β - pairPullback f f δ - γ, (hβ.sub (hδ.pullback (hf.prodMap hf))).sub hγ, ?_⟩
  filter_upwards [hη, hβe, hO.mem_nhds ⟨hb, hb⟩] with q h1 h2 h3 _
  have hm : MDifferentiableAt II II (Prod.map φ ψ) (Prod.map f f q) :=
    (ContMDiffAt.prodMap' (p := Prod.map f f q) (hφ.contMDiffAt (hW.mem_nhds h3.1))
      (hψ.contMDiffAt (hW.mem_nhds h3.2))).mdifferentiableAt (by simp)
  have h4 : pairPullback (φ ∘ f) (ψ ∘ f) (meanPullback A A.e A.e) q =
      Manifold.pullback II II (Prod.map f f)
        (Manifold.pullback II II (Prod.map φ ψ) (meanPullback A A.e A.e)) q :=
    Manifold.BoundaryKernel.pullback_comp_apply hm ((hf.prodMap hf).mdifferentiableAt (by simp)) _
  have h5 : ∀ g h : Q.M → P.M, pairPullback g h (symmetricAngularForm A.e) q =
      pairPullback g h (meanPullback A A.e A.e) q + pairPullback g h δ q := fun g h => by
    rw [he, pairPullback, Manifold.pullback_add]
    rfl
  rw [h1, Manifold.pullback_sub]
  show pairPullback f f (meanPullback A A.e A.e) q - Manifold.pullback II II (Prod.map f f)
      (Manifold.pullback II II (Prod.map φ ψ) (meanPullback A A.e A.e)) q - γ q =
    pairPullback f f (symmetricAngularForm A.e) q -
      pairPullback (φ ∘ f) (ψ ∘ f) (symmetricAngularForm A.e) q +
        (β q - pairPullback f f δ q - γ q)
  rw [← h4, h5, h5, h2]
  show _ = _ + (pairPullback (φ ∘ f) (ψ ∘ f) δ q - _ - _)
  abel

variable {P₁ P₂ : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}

/-- **Gauge fixings with image charges** in a given embedding. -/
theorem HasProductShape.exists_gaugeFixing [Nonempty G.S] {e : P.M → EuclideanSpace ℝ (Fin N)}
    {r : P.M → P.M} (h : HasProductShape G e r) :
    ∃ (g₁ : GaugeFixing P₁) (g₂ : GaugeFixing P₂),
      let θ := symmetricAngularForm e
      let f₁ := G.fold ∘ Sum.inl
      let f₂ := G.fold ∘ Sum.inr
      ∀ s, HaveSameSingularityAt (P₁.incl (G.seam₁ s)) g₁.propagator
          (pairPullback f₁ f₁ θ - pairPullback f₁ (r ∘ f₁) θ) ∧
        HaveSameSingularityAt (P₂.incl (G.seam₂ s)) g₂.propagator
          (pairPullback f₂ f₂ θ - pairPullback (r ∘ f₂) f₂ θ) := by
  obtain ⟨A, es, t, ν, W, p, rfl, hS⟩ := h.exists_isSeamGeometry
  obtain ⟨-, -, -, -, -, ⟨hfold, -, -, -⟩, ⟨hjp, hjm, -, -⟩, -⟩ := G.isCutAlong
  have ho := (Manifold.Orientation.preserves_sum_iff _ _ _ _).1 G.preserves_fold
  have ht : ∀ s, t (G.seam s) = 0 := fun s =>
    (hS.height_eq_zero _ (hS.range_subset ⟨s, rfl⟩)).1.2 ⟨s, rfl⟩
  have hr : ∀ z ∈ range G.seam, r z = z := by
    rintro _ ⟨s, rfl⟩
    exact (hS.height_eq_zero _ (hS.range_subset ⟨s, rfl⟩)).2 (ht s)
  obtain ⟨c₁, U₁, hU₁, hbU₁, hc₁, hcb₁, hcf₁⟩ := exists_boundaryRetraction P₁
  obtain ⟨c₂, U₂, hU₂, hbU₂, hc₂, hcb₂, hcf₂⟩ := exists_boundaryRetraction P₂
  obtain ⟨g₁, γ₁, ⟨-, hγ₁, -⟩, -, -, -, hη₁⟩ := exists_seamGaugeFixing hS.frame hS.immersion_eq
    hS.contMDiffOn_reflection hS.reflection hS.shift hS.radial hS.orientation hS.range_subset hr
    (hfold.comp ContMDiff.inl) (bijective_foldTangentFst G) ho.1 G.seam₁_spec.2.2.2.1
    (by
      rintro _ ⟨s, rfl⟩
      rw [show (G.fold ∘ Sum.inl) (P₁.incl (G.seam₁ s)) = G.seam s from congrFun hjp s]
      exact ⟨⟨s, rfl⟩, ht s⟩) hU₁ hbU₁ hc₁ hcb₁ hcf₁
  obtain ⟨g₂, γ₂, ⟨-, hγ₂, -⟩, -, -, hη₂, -⟩ := exists_seamGaugeFixing hS.frame hS.immersion_eq
    hS.contMDiffOn_reflection hS.reflection hS.shift hS.radial hS.orientation hS.range_subset hr
    (hfold.comp ContMDiff.inr) (bijective_foldTangentSnd G) ho.2 G.seam₂_spec.2.2.2.1
    (by
      rintro _ ⟨s, rfl⟩
      rw [show (G.fold ∘ Sum.inr) (P₂.incl (G.seam₂ s)) = G.seam s from congrFun hjm s]
      exact ⟨⟨s, rfl⟩, ht s⟩) hU₂ hbU₂ hc₂ hcb₂ hcf₂
  refine ⟨g₁, g₂, fun s => ⟨?_, ?_⟩⟩
  · exact haveSameSingularityAt_of_germ hS.orientation hS.shift hS.radial (φ := id)
      (hfold.comp ContMDiff.inl) hS.frame.isOpen contMDiffOn_id hS.contMDiffOn_reflection
      (by
        rw [show (G.fold ∘ Sum.inl) (P₁.incl (G.seam₁ s)) = G.seam s from congrFun hjp s]
        exact hS.range_subset ⟨s, rfl⟩) hγ₁ (hη₁ _ ⟨s, rfl⟩ (G.seam₁_spec.2.2.2.2 ⟨s, rfl⟩))
  · exact haveSameSingularityAt_of_germ hS.orientation hS.shift hS.radial (ψ := id)
      (hfold.comp ContMDiff.inr) hS.frame.isOpen hS.contMDiffOn_reflection contMDiffOn_id
      (by
        rw [show (G.fold ∘ Sum.inr) (P₂.incl (G.seam₂ s)) = G.seam s from congrFun hjm s]
        exact hS.range_subset ⟨s, rfl⟩) hγ₂ (hη₂ _ ⟨s, rfl⟩ (G.seam₂_spec.2.2.2.2 ⟨s, rfl⟩))

end StatementNotions
