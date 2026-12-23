import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CompletedCusps
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CompletedFamily
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CompletedVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.TruncationCover
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.QuotientIso

/-!
# Volumes of fillings with few excluded coefficients

For every tolerance, fillings of an orientable truncated manifold avoiding finitely many
coefficients at each cusp are hyperbolic with volume within it of that of the cusped manifold.

## Main results

* `Canon.IsHoroballTruncationBy.exists_finset_volume_sub_lt`
-/

noncomputable section

open Set Topology MeasureTheory Filter
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3 DeformedEnd

variable {ι M : Type} [Finite ι] [TopologicalSpace M]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ} {a b : ι → ℂ}
  {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}

namespace IsHoroballTruncationBy

/-- The interior of the core of an orientable group is uniformized by it, orientable, and of its
finite covolume, which is its only volume. -/
theorem exists_interior_volume (H : IsHoroballTruncationBy Γ g h a b j e)
    (hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) :
    IsUniformizingGroup Γ (manifoldInterior 3 M) ∧
      ∃ s, MeasurableSet s ∧ IsFundamentalDomain Γ s hyperbolicMeasure ∧
        hyperbolicMeasure s ≠ ⊤ ∧
        HasHyperbolicVolume (manifoldInterior 3 M) (hyperbolicMeasure s).toReal ∧
        ∀ v, HasHyperbolicVolume (manifoldInterior 3 M) v →
          v = (hyperbolicMeasure s).toReal := by
  obtain ⟨φ₀, -⟩ := H.exists_interior_homeomorph
  have hX := H.isUniformizingGroup.congr φ₀.symm
  have ho : IsOrientableManifold 3 (manifoldInterior 3 M) := by
    refine (?_ : IsUniformizingGroup ((Γ.comap toIsometryEquiv).map toIsometryEquiv)
      (manifoldInterior 3 M)).isOrientableManifold
    rwa [Subgroup.map_comap_eq, inf_eq_right.2]
    exact fun x hx => hlift ⟨x, hx⟩
  obtain ⟨s, hsm, hs⟩ := hX.exists_isFundamentalDomain
  have hsf := H.hyperbolicMeasure_ne_top hs
  have hv : HasHyperbolicVolume (manifoldInterior 3 M) (hyperbolicMeasure s).toReal :=
    ⟨ENNReal.toReal_nonneg, Γ, hX, s, hs, (ENNReal.ofReal_toReal hsf).symm⟩
  exact ⟨hX, s, hsm, hs, hsf, hv, fun v hv' => H.hasHyperbolicVolume_unique hX ho hv' hv⟩

/-- Fillings avoiding finitely many coefficients are hyperbolic, with every volume near that of
the cusped manifold. -/
theorem exists_finset_volume_sub_lt (H : IsHoroballTruncationBy Γ g h a b j e)
    (hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) {v : ℝ}
    (hv : HasHyperbolicVolume (manifoldInterior 3 M) v) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : ι → Finset (ℤ × ℤ), ∀ d : ι → PrimitiveSurgeryCoefficient,
      (∀ i pq, d i = some pq → pq.1 ∉ E i) →
      ∀ (N : Type) [TopologicalSpace N], IsDehnFillingWithPrimitiveCoefficients e d N →
        IsHyperbolicThreeManifold (manifoldInterior 3 N) ∧
          (∃ w, HasHyperbolicVolume (manifoldInterior 3 N) w) ∧
          ∀ w, HasHyperbolicVolume (manifoldInterior 3 N) w → |w - v| < ε := by
  obtain ⟨-, s, -, hs, hsf, -, huniq⟩ := H.exists_interior_volume hlift
  obtain rfl := huniq v hv
  have hD := H.isCuspData (h' := fun i => h i / ‖b i‖) fun i =>
    (mul_div_cancel₀ _ (norm_ne_zero_iff.2 (H.meridian_ne_zero i))).ge
  obtain ⟨H₀, U, F, k, T, hF, hfill⟩ := H.exists_deformationFamily_fillings hlift
  obtain ⟨E, hE⟩ := hfill _ (hF.eventually_measure_near hD hs hsf hε)
  refine ⟨E, fun d hd N _ hN => ?_⟩
  obtain ⟨u, hu, hE', hΓ', hoN⟩ := hE d hd N hN
  obtain ⟨s', -, hs'⟩ := hΓ'.exists_isFundamentalDomain
  obtain ⟨hsf', hclose⟩ := hu hE' s' hs'
  refine ⟨⟨_, hΓ'⟩, ⟨_, ENNReal.toReal_nonneg, _, hΓ', s', hs',
    (ENNReal.ofReal_toReal hsf').symm⟩, ?_⟩
  rintro w ⟨hw, Δ, hΔ, t, ht, htw⟩
  obtain ⟨C⟩ := hE'.nonempty_cuspCover hD
  rw [← ENNReal.toReal_ofReal hw, ← htw, ← hΓ'.measure_eq_of_cuspCover hΔ hoN C hs' ht hsf'
    (htw ▸ ENNReal.ofReal_ne_top)]
  exact hclose

end IsHoroballTruncationBy

end Canon

end
