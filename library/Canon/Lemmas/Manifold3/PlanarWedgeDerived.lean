/-
Derived neighbourhoods of planar wedges of circles.
-/
import Canon.Lemmas.Supplements.RegularNeighbourhood.Flattening
import Canon.Lemmas.Manifold3.PlanarWedgeKites
import Canon.Lemmas.RegularNeighbourhood.Existence
import Canon.Lemmas.RegularNeighbourhood.SmoothNeighbourhood
import Canon.Lemmas.RegularNeighbourhood.SublevelFlow

/-!
# Derived neighbourhoods of planar wedges of circles

A homeomorphism of space that is a local diffeomorphism off a set carries smooth regular
neighbourhoods of the set onto sets isotopic to the derived neighbourhoods of its image.  A wedge of
round circles in a plane is carried onto a polyhedron by such a homeomorphism.

## Main results

* `Manifold3.exists_isSmoothRegularNeighbourhood_of_homeomorph`
* `Manifold3.IsPlanarCircleWedge.exists_isSmoothRegularNeighbourhood`
-/

open ComparisonTheorems.RegularNeighbourhood Set
open scoped ContDiff

namespace Manifold3

variable {Γ R : Set (EuclideanSpace ℝ (Fin 3))}

/-- **Derived neighbourhoods of curved polyhedra.**  If a homeomorphism `f` of space is a local
diffeomorphism off `Γ` and carries `Γ` onto a compact polyhedron, then every derived neighbourhood
of the polyhedron is isotopic to the image of a smooth regular neighbourhood of `Γ`. -/
theorem exists_isSmoothRegularNeighbourhood_of_homeomorph
    {f : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ x ∉ Γ, ContDiffAt ℝ ∞ f x ∧ Function.Surjective (fderiv ℝ f x))
    (hR : IsDerivedNeighbourhood (f '' Γ) R) :
    ∃ N, IsSmoothRegularNeighbourhood Γ N ∧ Surface.IsotopicWithCompactSupport (f '' N) R := by
  obtain ⟨_, ⟨⟨h, K, hK, hh⟩, hN, ρ, ε, hε, hρ, h0, hz, rfl, hc⟩, hiso⟩ := hR.exists_smooth
  have hzero (x) : ρ (f x) = 0 ↔ x ∈ Γ := (hz _).trans f.injective.mem_set_image
  have himg (a : ℝ) : f '' {x | ρ (f x) ≤ a} = {y | ρ y ≤ a} :=
    f.surjective.image_preimage {y | ρ y ≤ a}
  have hlev := isotopic_sublevel hρ (half_le_self hε.le)
    (hN.of_isClosed_subset (isClosed_Icc.preimage hρ.continuous) fun x hx => hx.2) fun x hx =>
      hc x hx.2 fun hX => ((half_pos hε).trans_le hx.1).ne' ((hz x).2 hX)
  have hout : ∃ x, ε / 2 < ρ (f x) := by
    by_contra! hall
    refine noncompact_univ (EuclideanSpace ℝ (Fin 3)) (hN.of_isClosed_subset isClosed_univ
      fun y _ => ?_)
    have := hall (f.symm y)
    rw [f.apply_symm_apply] at this
    exact this.trans (half_le_self hε.le)
  have hreg (x) (hx : 0 < ρ (f x)) (hxε : ρ (f x) ≤ ε) :
      ContDiffAt ℝ ∞ (fun x => ρ (f x)) x ∧ fderiv ℝ (fun x => ρ (f x)) x ≠ 0 := by
    have hxΓ : x ∉ Γ := fun h => hx.ne' ((hzero x).2 h)
    obtain ⟨hfx, hfx'⟩ := hf x hxΓ
    refine ⟨hρ.contDiffAt.comp x hfx, fun hcrit => ?_⟩
    refine hc (f x) hxε (fun h => hxΓ (f.injective.mem_set_image.1 h)) ?_
    have hd := fderiv_comp x (hρ.differentiable (by simp) (f x)) (hfx.differentiableAt (by simp))
    rw [show ρ ∘ f = fun x => ρ (f x) from rfl, hcrit] at hd
    ext v
    obtain ⟨w, rfl⟩ := hfx' v
    exact (DFunLike.congr_fun hd w).symm
  obtain ⟨hNc, τ, δ, hδ, hτ, hτ0, hτz, hτN, hτc⟩ :=
    Supplements.RegularNeighbourhood.isSmoothRegularNeighbourhood_of_continuous
      (hρ.continuous.comp f.continuous) (fun x => h0 (f x)) (half_pos hε) (half_lt_self hε)
      (f.isCompact_preimage.2 hN) hreg hout
  refine ⟨{x | ρ (f x) ≤ ε / 2}, ⟨⟨f.trans h, K, hK, ?_⟩, hNc, τ, δ, hδ,
    contMDiff_iff_contDiff.1 hτ, hτ0, fun x => (hτz x).trans (hzero x), hτN, fun x hx hxΓ => ?_⟩,
    himg _ ▸ hlev.trans hiso⟩
  · rw [← hh, ← image_comp]
    rfl
  · rw [← mfderiv_eq_fderiv]
    exact hτc x hx fun h => hxΓ ((hzero x).1 h)

/-- **Derived neighbourhoods of planar wedges of circles.**  A homeomorphism `f` of space carries a
wedge `Γ` of round circles in a plane onto a polyhedron with a derived neighbourhood, and every
derived neighbourhood is isotopic to the image of a smooth regular neighbourhood of `Γ`. -/
theorem IsPlanarCircleWedge.exists_isSmoothRegularNeighbourhood {g : ℕ}
    (hΓ : IsPlanarCircleWedge g Γ) :
    ∃ f : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      (∃ R, IsDerivedNeighbourhood (f '' Γ) R) ∧ ∀ R, IsDerivedNeighbourhood (f '' Γ) R →
        ∃ N, IsSmoothRegularNeighbourhood Γ N ∧ Surface.IsotopicWithCompactSupport (f '' N) R := by
  obtain ⟨f, K, hK, hfΓ, hf⟩ := hΓ.exists_homeomorph_kites
  refine ⟨f, ?_, fun R hR => exists_isSmoothRegularNeighbourhood_of_homeomorph hf hR⟩
  obtain ⟨K', L, hK', hX, hL, hLX, hfull⟩ := exists_full_subcomplex ⟨K, hK, hfΓ.symm⟩
  exact ⟨_, K', L, _, isCentreMap_barycentre K', hK', subset_interior_iff_mem_nhdsSet.1 hX, hL, hLX,
    hfull, rfl⟩

end Manifold3
