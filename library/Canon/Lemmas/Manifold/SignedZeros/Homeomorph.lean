/-
The number of zeros of a map after a change of coordinates.
-/
import Canon.Lemmas.Manifold.SignedZeros.Homotopy

/-!
# Numbers of zeros in other coordinates

An open embedding that is an affine map in the charts changes the number of zeros, counted with
signs, by the sign of its determinant.

## Main results

* `SignedZeros.HasZeroNumber.comp_isOpenEmbedding`, `SignedZeros.HasZeroNumber.comp_homeomorph`
-/

open Set Topology

noncomputable section

namespace SignedZeros

variable {X X' E : Type*} [TopologicalSpace X] [TopologicalSpace X'] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {κ : X → OpenPartialHomeomorph X E} {κ' : X' → OpenPartialHomeomorph X' E}
  {V : Set X} {f : X → E} {n : ℤ}

/-- **The number of zeros in other coordinates** of a part of the space. -/
theorem HasZeroNumber.comp_isOpenEmbedding (h : HasZeroNumber κ V f n) {Φ : X' → X}
    (hΦ : IsOpenEmbedding Φ) (hV : V ⊆ range Φ) (L : E ≃L[ℝ] E) (c : E)
    (hL : ∀ r p, Φ ((κ' r).symm p) = (κ (Φ r)).symm (L p + c))
    (hr : ∀ r, κ (Φ r) (Φ r) = L (κ' r r) + c) :
    HasZeroNumber κ' (Φ ⁻¹' V) (f ∘ Φ) (SignType.sign (L : E →L[ℝ] E).det * n) := by
  obtain ⟨K, ε, hK, hKV, hz, hε, hn⟩ := h
  have hsign (G : X → E) (r : X') : jacobianSign κ' (G ∘ Φ) r =
      SignType.sign (L : E →L[ℝ] E).det * jacobianSign κ G (Φ r) := by
    have h1 : (G ∘ Φ) ∘ (κ' r).symm = (fun q => (G ∘ (κ (Φ r)).symm) (q + c)) ∘ L :=
      funext fun p => congrArg G (hL r p)
    rw [jacobianSign, h1, ContinuousLinearEquiv.comp_right_fderiv, fderiv_comp_add_right, ← hr,
      jacobianSign, mul_comm, ← SignType.coe_mul, ← sign_mul]
    exact congrArg (fun x : ℝ => (SignType.sign x : ℤ)) (map_mul LinearMap.det _ _)
  have hKΦ : ∀ x ∈ K, ∃ r ∈ Φ ⁻¹' K, Φ r = x := fun x hx => by
    obtain ⟨r, rfl⟩ := hV (hKV hx)
    exact ⟨r, hx, rfl⟩
  refine ⟨Φ ⁻¹' K, ε, hΦ.isInducing.isCompact_preimage' hK (hKV.trans hV), preimage_mono hKV,
    fun r hr h0 => preimage_interior_subset_interior_preimage hΦ.continuous (hz (Φ r) hr h0), hε,
    fun G hG hGr hGf => ?_⟩
  obtain ⟨G, rfl⟩ : ∃ F : X → E, G = F ∘ Φ :=
    ⟨Function.extend Φ G 0, (Function.extend_comp hΦ.injective G 0).symm⟩
  rw [← hn G (fun x hx => ?_) (fun x hx h0 h1 => ?_) fun x hx => ?_]
  · rw [count, count, ← smul_eq_mul, smul_finsum]
    simp only [smul_finsum]
    refine finsum_mem_eq_of_bijOn (g := fun x => _ • jacobianSign κ G x) Φ
      ⟨fun r hr => hr, hΦ.injective.injOn, fun x hx => ?_⟩ fun r _ => hsign G r
    obtain ⟨r, hr, rfl⟩ := hKΦ x hx.1
    exact ⟨r, hx, rfl⟩
  · obtain ⟨r, hr', rfl⟩ := hKΦ x hx
    have h1 : G ∘ (κ (Φ r)).symm = ((G ∘ Φ) ∘ (κ' r).symm) ∘ fun q => L.symm (q - c) :=
      funext fun q => by simp [hL]
    rw [SmoothAt, h1]
    refine ContDiffAt.comp _ ?_ (L.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
    simpa [hr] using! hG r hr'
  · obtain ⟨r, hr', rfl⟩ := hKΦ x hx
    exact hGr r hr' h0 (by rw [hsign, h1, mul_zero])
  · obtain ⟨r, hr', rfl⟩ := hKΦ x hx
    exact hGf r hr'

/-- **The number of zeros in other coordinates.** -/
theorem HasZeroNumber.comp_homeomorph (h : HasZeroNumber κ V f n) (Φ : X' ≃ₜ X) (L : E ≃L[ℝ] E)
    (c : E) (hΦ : ∀ r p, Φ ((κ' r).symm p) = (κ (Φ r)).symm (L p + c))
    (hr : ∀ r, κ (Φ r) (Φ r) = L (κ' r r) + c) :
    HasZeroNumber κ' (Φ ⁻¹' V) (f ∘ Φ) (SignType.sign (L : E →L[ℝ] E).det * n) :=
  h.comp_isOpenEmbedding Φ.isOpenEmbedding (by simp) L c hΦ hr

end SignedZeros
