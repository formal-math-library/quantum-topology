/-
A curve of a level that misses an essential loop null below is a primitive power below.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.Algebra
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.Cabling
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.LevelCurves
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.AnnulusSweep.DiscOff

/-!
# A power of a primitive from a disc off a curve

The boundary of an essential disc below a level of genus two off a curve of the level splits the
group of the level into two subgroups with abelian images below, each in the powers of a member of
a basis; the curve is conjugate into one of them.

## Main results

* `Manifold3.SeifertIsotopy.exists_isPrimitivePowerIn_of_null`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology Metric FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A loop of a level of genus two off an essential loop that is null below is a power of a
member of a basis below. -/
theorem exists_isPrimitivePowerIn_of_null {h : M → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {t : ℝ}
    (hreg : ∀ x, h x = t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hG : GenusTwoSides h t)
    (c : C(Circle, {x | h x = t})) (d : C(Circle, {x | h x = t}))
    (hdc : ∀ ζ, (d ζ : M) ∉ range fun z => (c z : M)) (hdn : ¬d.Nullhomotopic)
    (hdlo : IsNullIn {x | h x ≤ t} d) :
    ∃ k : ℤ, IsPrimitivePowerIn {x | h x ≤ t} (fun ζ => c ζ) k := by
  obtain ⟨D, ⟨⟨φ, hφ, hφD, hφt⟩, hcurve⟩, hDt, hDc⟩ := exists_essential_disc_off hh hreg
    (isCompact_range (continuous_subtype_val.comp c.continuous)).isClosed
    (forall_mem_range.2 fun z => (c z).2) d hdc hdn hdlo
  let b : C(Circle, {x | h x = t}) := boundaryLoop φ hφ.continuous hφt
  have hb : IsEmbedding b := isEmbedding_boundaryLoop hφ hφt
  have hbn : ¬b.Nullhomotopic := fun hn => hcurve ⟨b, hb, by
    exact (range_boundaryLoop φ hφ.continuous hφt).trans (by rw [hφD]), hn⟩
  have hblo : IsNullIn {x | h x ≤ t} b := fun τ hτ =>
    (Circle.nullhomotopic_iff_exists_extension_closedBall _).2 ⟨⟨fun z => ⟨φ z,
      hDt (hφD ▸ mem_range_self z)⟩, hφ.continuous.subtype_mk _⟩,
      fun ζ => Subtype.ext (hτ ζ).symm⟩
  have hbc : Disjoint (range b) (range c) := disjoint_left.2 fun _ ⟨ζ, hζ⟩ ⟨z, hz⟩ =>
    hDc.le_bot ⟨hφD ▸ mem_range_self _, z, congrArg Subtype.val (hz.trans hζ.symm)⟩
  obtain ⟨β, hβ, A, B, htop, hA, hB, g, hg, hgAB⟩ :=
    exists_subgroups_of_disjoint_curves hG.isOfType b c hb.injective hbc hbn (c 1)
  let ι : C({x | h x = t}, {x | h x ≤ t}) :=
    ContinuousMap.inclusion fun x (hx : h x = t) => hx.le
  obtain ⟨e⟩ := hG.free_lo (ι (c 1))
  let f : FundamentalGroup {x | h x = t} (c 1) →* FreeGroup (Fin 2) :=
    e.toMonoidHom.comp (FundamentalGroup.map ι (c 1))
  have hβ1 : f β = 1 := e.map_eq_one_iff.2
    ((hβ.map ι).eq_one_iff_nullhomotopic.2 (hblo (ι.comp b) fun _ => rfl))
  obtain ⟨ψ, hu, hv⟩ := exists_basis_of_null f (e.surjective.comp (hG.surjective_lo _)) htop hA hB
    hβ1
  obtain ⟨i, k, hk⟩ := exists_conj_zpow hu hv (c := g) (w := 1) (by rwa [one_mul, inv_one, mul_one])
  exact ⟨k, isPrimitivePowerIn_of_representsLoop (ρ := ι.comp c) (fun _ => rfl) e (hg.map ι)
    (φ := ψ) (i := i) (v := f 1) hk⟩

end Manifold3.SeifertIsotopy

end
