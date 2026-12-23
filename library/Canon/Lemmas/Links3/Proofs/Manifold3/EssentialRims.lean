import Canon.Lemmas.HeegaardFloer.StandardZero
import Canon.StandardForms.CassonGordon.Proofs.Compressed

/-!
# Disc systems with essential rims

The proof of the theorem of Casson and Gordon works with systems of disjoint discs of one side of
the surface `h = 0`, and asks that no boundary circle of them spans a singular disc in the surface.
Officially a properly embedded disc of the side is essential when its boundary circle bounds no
embedded disc in the surface.  On the level of a regular function the two conditions agree, since
there a simple closed curve that spans a singular disc bounds an embedded one.

## Main results

* `Published3.Links.essentialRims_iff`
-/

open Set Metric Canon WaldhausenSphere
open scoped Manifold ContDiff

namespace Published3.Links

/-- The frontier of the side on which a function is not negative is its zero set, if zero is a
regular value. -/
private theorem frontier_nonneg_eq {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) :
    frontier {x | 0 ≤ h x} = {x | h x = 0} := by
  refine Subset.antisymm (fun x hx => (frontier_le_subset_eq continuous_const
    hh.continuous hx).symm) fun x hx => ?_
  refine ⟨subset_closure (show 0 ≤ h x from (show h x = 0 from hx).ge), fun hi =>
    hreg x hx (Manifold.mfderiv_eq_zero_of_isLocalMin hh ?_)⟩
  filter_upwards [isOpen_interior.mem_nhds hi] with y hy
  exact (show h x = 0 from hx).trans_le (interior_subset (s := {x | 0 ≤ h x}) hy)

/-- A system of discs of the side `0 ≤ h` has essential rims exactly when each of its discs is an
essential disc of that side. -/
theorem essentialRims_iff {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (D : DiscSystem h) :
    CassonGordon.EssentialRims D ↔
      ∀ i, Manifold3.IsEssentialDiscIn {x | 0 ≤ h x} (D.disc i) := by
  have hfr := frontier_nonneg_eq hh hreg
  refine ⟨fun hE i => (StandardForms.CassonGordon.isEssentialDiscIn_disc D hE rfl hfr i).1,
    fun hD i F hF hFZ => ?_⟩
  by_contra! hrim
  have himg : F '' sphere 0 1 = D.rim i := EqOn.image_eq hrim
  have hb := CassonGordon.boundsDisk_of_disc hh hreg hF hFZ fun z hz w hw e => by
    rw [hrim z hz, hrim w hw] at e
    exact congrArg Prod.fst ((D.chart i).injOn
      (D.disc_subset_source (mem_closedBall_zero_iff.1 (sphere_subset_closedBall hz)))
      (D.disc_subset_source (mem_closedBall_zero_iff.1 (sphere_subset_closedBall hw))) e)
  have hdisc : D.disc i ∩ {x | h x = 0} = D.rim i := by
    refine Subset.antisymm ?_ fun x hx => ⟨D.rim_subset_disc i hx, D.rim_subset_zeros i hx⟩
    rintro _ ⟨⟨z, hz, rfl⟩, hz0⟩
    exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2
      (((D.isMeridianChart i).eq_zero_iff _
        (D.disc_subset_source (mem_closedBall_zero_iff.1 hz))).1 hz0))
  refine (hD i).2.2 ?_
  rw [hfr]
  convert hb using 1
  rw [himg, ← hdisc]
  ext x
  exact ⟨fun hx => ⟨hx, x.2⟩, fun hx => hx.1⟩

end Published3.Links
