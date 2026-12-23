import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Exchange
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MarkedDomain

/-!
# Moving marks

A mark is moved by a diffeomorphism of the manifold, with what it leaves, and by the map of a
surgery along tubes whose cores miss it.

## Main results

* `Canon.Manifold.CollaredDomain.IsOutside.comp_diffeomorph`
* `Canon.Manifold.CollaredDomain.IsPlacement.comp_exchange`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Manifold.CollaredDomain

variable {S : ClosedOrientedManifold 2} {D : CollaredDomain 2 S.carrier}
  {C C' : ClosedOrientedManifold 3} {f : EuclideanSpace ℝ (Fin 3) → C.carrier}

/-- A mark moved by an orientation-preserving diffeomorphism leaves the same bordism. -/
theorem IsOutside.comp_diffeomorph {x : Bordism (ClosedOrientedManifold.empty 2) S}
    {j : x.carrier → C.carrier} (hx : D.IsOutside x C f j)
    (Φ : C.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ C'.carrier)
    (hΦ : IsOrientationPreserving C.orientation C'.orientation Φ) :
    D.IsOutside x C' (Φ ∘ f) (Φ ∘ j) where
  injective := Φ.injective.comp hx.injective
  contMDiff := Φ.contMDiff.comp hx.contMDiff
  isOrientationPreserving := hΦ.comp hx.isOrientationPreserving
    (Φ.mdifferentiable (by simp)) (hx.contMDiff.mdifferentiable (by simp))
  range_eq := by
    rw [range_comp, hx.range_eq, image_compl_eq (f := ⇑Φ) Φ.bijective, image_comp]
  comp_outCollar y := (hx.comp_outCollar y).fun_comp Φ

/-- The map of a surgery on tubes whose cores miss a mark moves it by a surgery step. -/
theorem IsPlacement.comp_exchange (hf : D.IsPlacement C f) {n : ℕ}
    {τ : Fin n → ℝ × ℂ → C.carrier} {σ : Fin n → ℝ × ℂ → C'.carrier}
    {ψ : C.carrier → C'.carrier} (h : IsSurgeryExchange C.orientation C'.orientation τ σ ψ)
    (hd : Disjoint (f '' D.carrier) (tubeCores τ)) :
    D.IsPlacement C' (ψ ∘ f) ∧ D.IsSurgeryStep C C' f (ψ ∘ f) := by
  refine ⟨?_, n, τ, σ, ψ, h, hd, .of_eq rfl⟩
  obtain ⟨V, hV, hDV, hinj, hloc⟩ := hf
  refine ⟨V ∩ f ⁻¹' (tubeCores τ)ᶜ,
    (ContinuousOn.isOpen_inter_preimage
      (fun v hv => (hloc v hv).1.contMDiffAt.continuousAt.continuousWithinAt) hV
      h.source_tubes.isOpen_compl_tubeCores),
    fun v hv => ⟨hDV hv, fun hm => disjoint_left.1 hd (mem_image_of_mem f hv) hm⟩,
    fun v hv w hw e => hinj hv.1 hw.1 (h.injOn hv.2 hw.2 e),
    fun v hv => ⟨(hloc v hv.1).1.comp _ _ (h.isLocalDiffeomorphAt _ hv.2),
      (h.preservesOrientationAt hv.2).comp (hloc v hv.1).2
        ((h.isLocalDiffeomorphAt _ hv.2).mdifferentiableAt (by simp))
        ((hloc v hv.1).1.mdifferentiableAt (by simp))⟩⟩

end Canon.Manifold.CollaredDomain
