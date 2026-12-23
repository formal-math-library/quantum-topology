import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CollarAbsorption
import Canon.Other.Proofs.Lemmas.Topology.SurfaceBand

/-!
# Isotopies spread through a band

An isotopy of the middle of a band, damped in the height, is one of the space. It keeps the middle
and moves its points as the given one does.

## Main results

* `Canon.SurfaceBand.exists_spread`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Canon.SurfaceBand

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] {A₀ S : Set M}

/-- An isotopy of the middle that fixes the points in `A₀` spreads through the band to an isotopy
of the space relative to `A₀` that keeps the middle and moves it alike. -/
theorem exists_spread (u : SurfaceBand A₀ S) {g : S ≃ₜ S}
    (G : (ContinuousMap.id S).Homotopy (g : C(S, S))) (hG : ∀ t, Bijective fun x => G (t, x))
    (hA : ∀ t (x : S), (x : M) ∈ A₀ → G (t, x) = x) :
    ∃ φ : M ≃ₜ M, IsIsotopicToIdRel A₀ φ ∧ ∃ K : (ContinuousMap.id M).Homotopy (φ : C(M, M)),
      (∀ t x, K (t, x) ∈ S ↔ x ∈ S) ∧ ∀ t (x : S), K (t, (x : M)) = G (t, x) := by
  let lam : I → Icc (-2 : ℝ) 2 → I := fun t r =>
    projIcc 0 1 zero_le_one ((t : ℝ) * (1 - |(r : ℝ)|))
  let m : I → S × Icc (-2 : ℝ) 2 → S × Icc (-2 : ℝ) 2 := fun t q => (G (lam t q.2, q.1), q.2)
  let Φ : I → M → M := fun t => extend u.band (fun q => u.band (m t q)) id
  have hband : ∀ t q, Φ t (u.band q) = u.band (m t q) := fun t q =>
    u.isClosedEmbedding.injective.extend_apply _ _ q
  have hoff : ∀ t x, x ∉ range u.band → Φ t x = x := fun t x hx =>
    extend_apply' _ _ _ fun ⟨q, hq⟩ => hx ⟨q, hq⟩
  have hm : ∀ t, Bijective (m t) := fun t => by
    refine ⟨fun q q' h => ?_, fun q => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rw [h2] at h1
      exact Prod.ext ((hG _).1 h1) h2
    · obtain ⟨x, hx⟩ := (hG (lam t q.2)).2 q.1
      exact ⟨(x, q.2), Prod.ext hx rfl⟩
  have hb : ∀ t, Bijective (Φ t) := fun t => by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · by_cases hx : x ∈ range u.band <;> by_cases hy : y ∈ range u.band
      · obtain ⟨q, rfl⟩ := hx
        obtain ⟨q', rfl⟩ := hy
        rw [hband, hband] at h
        exact congrArg u.band ((hm t).1 (u.isClosedEmbedding.injective h))
      · obtain ⟨q, rfl⟩ := hx
        rw [hband, hoff t y hy] at h
        exact absurd ⟨_, h⟩ hy
      · obtain ⟨q, rfl⟩ := hy
        rw [hband, hoff t x hx] at h
        exact absurd ⟨_, h.symm⟩ hx
      · rwa [hoff t x hx, hoff t y hy] at h
    · by_cases hy : y ∈ range u.band
      · obtain ⟨q, rfl⟩ := hy
        obtain ⟨q', hq'⟩ := (hm t).2 q
        exact ⟨u.band q', by rw [hband, hq']⟩
      · exact ⟨y, hoff t y hy⟩
  -- off the inside of the band nothing moves
  let O : Set M := u.band '' {q | |(q.2 : ℝ)| < 2}
  have hO : ∀ t, ∀ x ∉ O, Φ t x = x := fun t x hx => by
    by_cases h : x ∈ range u.band
    · obtain ⟨q, rfl⟩ := h
      have h2 : 2 ≤ |(q.2 : ℝ)| := not_lt.1 fun h => hx ⟨q, h, rfl⟩
      have h0 : lam t q.2 = 0 := projIcc_of_le_left _
        (mul_nonpos_of_nonneg_of_nonpos t.2.1 (by linarith))
      rw [hband, show m t q = q from Prod.ext (by simp [m, h0]) rfl]
    · exact hoff t x h
  have hcont : Continuous fun p : I × M => Φ p.1 p.2 := by
    have hin : ContinuousOn (fun p : I × M => Φ p.1 p.2) (univ ×ˢ range u.band) := by
      have hj : IsClosedEmbedding (Prod.map id u.band : I × (S × Icc (-2 : ℝ) 2) → I × M) :=
        IsClosedEmbedding.id.prodMap u.isClosedEmbedding
      rw [show (univ : Set I) ×ˢ range u.band =
        range (Prod.map id u.band : I × (S × Icc (-2 : ℝ) 2) → I × M) by
          rw [range_prodMap, range_id]]
      rintro _ ⟨z, rfl⟩
      show Filter.Tendsto _ (𝓝[range (Prod.map id u.band)] Prod.map id u.band z) _
      rw [← hj.isInducing.map_nhds_eq, Filter.tendsto_map'_iff]
      refine (show ContinuousAt ((fun p : I × M => Φ p.1 p.2) ∘ Prod.map id u.band) z from ?_)
      rw [show (fun p : I × M => Φ p.1 p.2) ∘ Prod.map id u.band = fun z => u.band (m z.1 z.2) from
        funext fun z => hband z.1 z.2]
      exact (u.isClosedEmbedding.continuous.comp (by fun_prop)).continuousAt
    have hout : ContinuousOn (fun p : I × M => Φ p.1 p.2) (univ ×ˢ Oᶜ) :=
      continuous_snd.continuousOn.congr fun p hp => hO p.1 p.2 hp.2
    refine continuousOn_univ.1 ((hin.union_of_isClosed hout
      (isClosed_univ.prod u.isClosedEmbedding.isClosed_range)
      (isClosed_univ.prod u.isOpen_inside.isClosed_compl)).mono fun p _ => ?_)
    by_cases h : p.2 ∈ O
    · exact .inl ⟨trivial, image_subset_range _ _ h⟩
    · exact .inr ⟨trivial, h⟩
  have hS : ∀ t (x : S), Φ t x = G (t, x) := fun t x => by
    rw [← u.band_zero x, hband, ← u.band_zero (G (t, x))]
    refine congrArg u.band (Prod.ext ?_ rfl)
    simp [m, lam, projIcc_of_mem zero_le_one t.2]
  have h0 : ∀ x, Φ 0 x = x := fun x => by
    by_cases h : x ∈ range u.band
    · obtain ⟨q, rfl⟩ := h
      rw [hband, show m 0 q = q from Prod.ext (by simp [m, lam]) rfl]
    · exact hoff 0 x h
  have hkeep : ∀ t x, Φ t x ∈ S ↔ x ∈ S := fun t x => by
    by_cases h : x ∈ range u.band
    · obtain ⟨q, rfl⟩ := h
      rw [hband, band_mem_iff_mem, band_mem_iff_mem]
    · rw [hoff t x h]
  have hfix : ∀ t, ∀ x ∈ A₀, Φ t x = x := fun t x hx => by
    by_cases h : x ∈ range u.band
    · obtain ⟨q, rfl⟩ := h
      rw [hband, show m t q = q from Prod.ext (hA _ _ ((u.band_mem_iff q).1 hx)) rfl]
    · exact hoff t x h
  let φ : M ≃ₜ M := (show Continuous (Equiv.ofBijective _ (hb 1)) from
    hcont.comp (continuous_const.prodMk continuous_id)).homeoOfEquivCompactToT2
  exact ⟨φ, .of_bijective Φ hcont hb h0 (fun _ => rfl) hfix,
    ⟨⟨fun p => Φ p.1 p.2, hcont⟩, h0, fun _ => rfl⟩, hkeep, hS⟩

end Canon.SurfaceBand

end
