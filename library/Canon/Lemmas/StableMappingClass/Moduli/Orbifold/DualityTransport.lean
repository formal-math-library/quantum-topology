/-
Duality of a cycle moved along a homeomorphism.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Union
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.UniverseTransfer

/-!
# Duality of a cycle along a homeomorphism

A homeomorphism between spaces in any universes carries the cochains with compact support in an
open set, the cocycles on it and the pairing of a cycle to those of the image, so it carries
duality of a cycle on an open set to duality of the image of the cycle.

## Main results

* `StableMappingClass.Moduli.IsCycleDualityOn.transport`: the transport.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set

universe u v w

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- The transport of a vanishing cochain vanishes on the preimage. -/
theorem isVanishingOn_transport {A : Type w} [AddCommGroup A] {f : C(X, Y)} {S : Set Y} {k : ℕ}
    {φ : singularCochain Y A k} (h : IsVanishingOn φ S) :
    IsVanishingOn (singularCochainTransport ℤ f k φ) (f ⁻¹' S) := fun σ hσ =>
  h _ fun t => by
    rw [SingularSimplex.toMap_ofMap]
    exact hσ t

/-- A homeomorphism carries cochains with compact support to such cochains. -/
theorem transport_mem_compactSupportCochains (e : X ≃ₜ Y) {W : Set Y} {k : ℕ}
    {φ : singularCochain Y ℚ k} (hφ : φ ∈ compactSupportCochains W k) :
    singularCochainTransport ℚ (e : C(X, Y)) k φ ∈ compactSupportCochains (e ⁻¹' W) k := by
  obtain ⟨K, hK, hKW, hφK⟩ := hφ
  exact ⟨e ⁻¹' K, (e.isCompact_preimage).2 hK, preimage_mono hKW,
    isVanishingOn_transport (f := (e : C(X, Y))) hφK⟩

/-- A homeomorphism carries cocycles with compact support to such cocycles. -/
theorem transport_mem_compactSupportCocycles (e : X ≃ₜ Y) {W : Set Y} {k : ℕ}
    {φ : singularCochain Y ℚ k} (hφ : φ ∈ compactSupportCocycles W k) :
    singularCochainTransport ℚ (e : C(X, Y)) k φ ∈ compactSupportCocycles (e ⁻¹' W) k :=
  mem_compactSupportCocycles.2 ⟨transport_mem_compactSupportCochains e hφ.1, by
    rw [← singularCochainTransport_singularCoboundary, (mem_compactSupportCocycles.1 hφ).2,
      map_zero]⟩

/-- A homeomorphism carries coboundaries with compact support to such coboundaries. -/
theorem transport_mem_compactSupportCoboundaries (e : X ≃ₜ Y) {W : Set Y} {k : ℕ}
    {φ : singularCochain Y ℚ k} (hφ : φ ∈ compactSupportCoboundaries W k) :
    singularCochainTransport ℚ (e : C(X, Y)) k φ ∈ compactSupportCoboundaries (e ⁻¹' W) k := by
  cases k with
  | zero =>
    rw [mem_compactSupportCoboundaries_zero.1 hφ, map_zero]
    exact Submodule.zero_mem _
  | succ m =>
    obtain ⟨η, hη, rfl⟩ := mem_compactSupportCoboundaries_succ.1 hφ
    exact mem_compactSupportCoboundaries_succ.2 ⟨_, transport_mem_compactSupportCochains e hη,
      (singularCochainTransport_singularCoboundary (R := ℚ) _ _ _).symm⟩

/-- Transport keeps cocycles on a subset. -/
theorem transport_mem_cocyclesOn (f : C(X, Y)) {W : Set Y} {j : ℕ} {ψ : singularCochain Y ℚ j}
    (hψ : ψ ∈ cocyclesOn W j) :
    singularCochainTransport ℚ f j ψ ∈ cocyclesOn (f ⁻¹' W) j := by
  refine mem_cocyclesOn.2 ?_
  rw [← singularCochainTransport_singularCoboundary]
  exact isVanishingOn_transport (f := f) (mem_cocyclesOn.1 hψ)

/-- Transport keeps coboundaries on a subset. -/
theorem transport_mem_coboundariesOn (f : C(X, Y)) {W : Set Y} {j : ℕ} {ψ : singularCochain Y ℚ j}
    (hψ : ψ ∈ coboundariesOn W j) :
    singularCochainTransport ℚ f j ψ ∈ coboundariesOn (f ⁻¹' W) j := by
  cases j with
  | zero => exact mem_coboundariesOn_zero.2 (isVanishingOn_transport (f := f)
      (mem_coboundariesOn_zero.1 hψ))
  | succ i =>
    obtain ⟨β, hβ⟩ := mem_coboundariesOn_succ.1 hψ
    refine mem_coboundariesOn_succ.2 ⟨singularCochainTransport ℚ f i β, ?_⟩
    rw [← singularCochainTransport_singularCoboundary, ← map_sub]
    exact isVanishingOn_transport (f := f) hβ

variable [T2Space X] [T2Space Y] {n : ℕ} {z : singularChain X n}

/-- The pairing of a cycle is that of its image. -/
theorem cyclePairing_transport (e : X ≃ₜ Y) (hz : singularChainBoundary X n z = 0) {W : Set Y}
    (hW : IsOpen W) {j q : ℕ} (hjq : j + q = n) {ψ : singularCochain Y ℚ j}
    (hψ : ψ ∈ cocyclesOn W j) {φ : singularCochain Y ℚ q} (hφ : φ ∈ compactSupportCocycles W q) :
    cyclePairing z (e ⁻¹' W) (singularCochainTransport ℚ (e : C(X, Y)) j ψ)
        (singularCochainTransport ℚ (e : C(X, Y)) q φ) =
      cyclePairing (singularChainTransport (e : C(X, Y)) n z) W ψ φ := by
  have hψ' := transport_mem_cocyclesOn (e : C(X, Y)) hψ
  have hφ' := transport_mem_compactSupportCocycles e hφ
  obtain ⟨K, hK, hKW, hφK⟩ := hφ.1
  obtain ⟨c, hc, hcK⟩ := exists_mem_homologousRel (z := z) (hK.isClosed.preimage e.continuous)
    (hW.preimage e.continuous) (preimage_mono hKW) (by rw [hz]; exact Submodule.zero_mem _)
  rw [cyclePairing_eq hz (hW.preimage e.continuous) hjq hψ' (mem_compactSupportCocycles.1 hφ').2
      (e.isCompact_preimage.2 hK) (preimage_mono hKW)
      (isVanishingOn_transport (f := (e : C(X, Y))) hφK) hc hcK,
    cyclePairing_eq (singularChainBoundary_transport_eq_zero _ hz) hW hjq hψ
      (mem_compactSupportCocycles.1 hφ).2 hK hKW hφK
      (singularChainTransport_mem (f := (e : C(X, Y))) (T := W) (fun _ hx => hx) hc)
      (hcK.transport (f := (e : C(X, Y))) (T := Kᶜ) fun _ hx => hx),
    ← singularCochainTransport_cochainCupAux, linearCombination_singularChainTransport (R := ℚ)]

/-- **A homeomorphism carries duality of a cycle to duality of its image.** -/
theorem IsCycleDualityOn.transport (e : X ≃ₜ Y) (hz : singularChainBoundary X n z = 0) {W : Set Y}
    (hW : IsOpen W) (h : IsCycleDualityOn z (e ⁻¹' W)) :
    IsCycleDualityOn (singularChainTransport (e : C(X, Y)) n z) W := by
  let P := fun k => singularCochainTransport ℚ (A := ℚ) (e : C(X, Y)) k
  let Q := fun k => singularCochainTransport ℚ (A := ℚ) (e.symm : C(Y, X)) k
  have hPQ : ∀ (k : ℕ) (φ : singularCochain X ℚ k), P k (Q k φ) = φ := fun k φ =>
    singularCochainTransport_leftInverse (R := ℚ) e.symm_apply_apply k φ
  have hQP : ∀ (k : ℕ) (φ : singularCochain Y ℚ k), Q k (P k φ) = φ := fun k φ =>
    singularCochainTransport_leftInverse (R := ℚ) e.apply_symm_apply k φ
  have hWW : e.symm ⁻¹' (e ⁻¹' W) = W := by ext y; simp
  refine ⟨fun {j ψ} hψ hP => ?_, fun j q hjq l hl => ?_, fun q hq φ hφ => ?_⟩
  · have h1 := h.mem_coboundariesOn (transport_mem_cocyclesOn (e : C(X, Y)) hψ) fun q hq φ hφ => by
      have hφ' : Q q φ ∈ compactSupportCocycles W q :=
        hWW ▸ transport_mem_compactSupportCocycles e.symm hφ
      rw [← hPQ q φ, cyclePairing_transport e hz hW hq hψ hφ']
      exact hP q hq _ hφ'
    have h2 := transport_mem_coboundariesOn (e.symm : C(Y, X)) h1
    rw [show ⇑(e.symm : C(Y, X)) ⁻¹' (e ⁻¹' W) = W from hWW] at h2
    exact hQP j ψ ▸ h2
  · obtain ⟨ψ, hψ, hψl⟩ := h.exists_cyclePairing_eq hjq (l ∘ₗ Q q) fun φ hφ => hl
      (hWW ▸ transport_mem_compactSupportCoboundaries e.symm hφ)
    have hψ' : Q j ψ ∈ cocyclesOn W j := hWW ▸ transport_mem_cocyclesOn (e.symm : C(Y, X)) hψ
    refine ⟨Q j ψ, hψ', fun φ hφ => ?_⟩
    rw [← cyclePairing_transport e hz hW hjq hψ' hφ]
    refine (congrArg (fun a => cyclePairing z _ a _) (hPQ j ψ)).trans
      ((hψl _ (transport_mem_compactSupportCocycles e hφ)).trans (congrArg l (hQP q φ)))
  · have h1 := h.compactSupportCocycles_le q hq (transport_mem_compactSupportCocycles e hφ)
    exact hQP q φ ▸ hWW ▸ transport_mem_compactSupportCoboundaries e.symm h1

end StableMappingClass.Moduli
