import Canon.Lemmas.MicrolocalSheaf.Geometry.IsotopyInverse

/-!
# Homogeneous Hamiltonian isotopies from another time

For an isotopy `Φ` over an open set of times `J` and a time `c` in `J`, the maps
`Φ (c + s) ∘ (Φ c)⁻¹` are an isotopy over the times `s` with `c + s` in `J`.

## Main statements

* `MicrolocalSheaf.IsHomogeneousHamiltonianIsotopy.shift`.
-/

open Set
open scoped Manifold ContDiff

namespace MicrolocalSheaf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {J : Set ℝ}
  {Φ : ℝ → Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M}

/-- An isotopy seen from another time is an isotopy. -/
theorem IsHomogeneousHamiltonianIsotopy.shift (hJ : IsOpen J)
    (hΦ : IsHomogeneousHamiltonianIsotopy 𝓘(ℝ, E) J Φ) {c : ℝ} (hc : c ∈ J) :
    IsHomogeneousHamiltonianIsotopy 𝓘(ℝ, E) ((c + ·) ⁻¹' J)
      fun s q => transition Φ ((c + s, c), q) where
  zero_mem := by simpa using hc
  ordConnected := hΦ.ordConnected.preimage_mono fun _ _ h => by gcongr
  contMDiffOn := (hΦ.isCotangentFamily_transition hJ).smooth.comp
    ((((contDiff_const.add contDiff_id).prodMk contDiff_const).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun _ hz => ⟨⟨hz.1, hc⟩, hz.2⟩
  apply_zero p hp := by simpa using hΦ.transition_self hc hp
  mapsTo s hs := (hΦ.isCotangentFamily_transition hJ).mapsTo (c + s, c) ⟨hs, hc⟩
  exists_inverse s hs := by
    have hA := hΦ.isCotangentFamily_transition hJ
    refine ⟨fun q => transition Φ ((c, c + s), q), hA.mapsTo (c, c + s) ⟨hc, hs⟩,
      ⟨fun q hq => ?_, fun q hq => ?_⟩, fun q hq => ?_⟩
    · have hr := hΦ.isotopyInverse_spec hc hq
      simp only [transition, hΦ.isotopyInverse_apply hs hr.1, hr.2]
    · have hr := hΦ.isotopyInverse_spec hs hq
      simp only [transition, hΦ.isotopyInverse_apply hc hr.1, hr.2]
    · exact ((hA.contMDiffAt (p := (c, c + s)) ⟨hc, hs⟩ hq).comp q
        (contMDiffAt_const.prodMk contMDiffAt_id)).contMDiffWithinAt
  homogeneous s hs := (hΦ.isCotangentFamily_transition hJ).homogeneous (c + s, c) ⟨hs, hc⟩
  preservesLiouville s hs :=
    (hΦ.isCotangentFamily_transition hJ).preservesLiouville (c + s, c) ⟨hs, hc⟩

end MicrolocalSheaf
