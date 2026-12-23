/-
Every point of the Deligne–Mumford spaces is joined to a smooth curve.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Topology
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Duality
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SmoothLocus

/-!
# Paths to the smooth curves

The smooth curves are dense and path components are open, so every point of Deligne–Mumford data
is joined to a smooth curve.  So a class of degree zero is given by its restriction to the smooth
curves.

## Main results

* `StableMappingClass.Recon.exists_smooth_joined`: the paths.
* `StableMappingClass.Recon.eq_zero_of_degreeZero_of_smooth`: classes of degree zero.
-/

open Set Topology StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g n : ℕ}

/-- **Every point is joined to a smooth curve.** -/
theorem exists_smooth_joined (hM : M.IsDeligneMumford) (h : 2 < 2 * g + n) (x : M.space g n) :
    ∃ y, y ∉ M.toModularGluingData.boundary g n ∧ Joined y x := by
  obtain ⟨e, hrel, hsep, hnonsep, -⟩ := hM
  have := locallyPathConnectedSpace_moduli (g := g) (n := n) h
  obtain ⟨y, ⟨C, hC, rfl⟩, hy⟩ := (dense_smooth exists_modelFamily).exists_mem_open
    (IsOpen.pathComponent (e g n x)) ⟨_, mem_pathComponent_self _⟩
  refine ⟨(e g n).symm (.mk C), fun hb =>
    nodes_ne_zero_of_mem_boundary M e hrel hsep hnonsep hb hC, ?_⟩
  have := (hy : Joined (e g n x) (StableNodalCurve.Moduli.mk C)).map (e g n).symm.continuous
  rw [Homeomorph.symm_apply_apply] at this
  exact this.symm

/-- **A class of degree zero vanishes if it vanishes on the smooth curves.** -/
theorem eq_zero_of_degreeZero_of_smooth (hM : M.IsDeligneMumford) (h : 2 < 2 * g + n)
    {c : ComplexCohomology (M.space g n)}
    (hc : ComplexCohomology.degreeZero (M.space g n) c = c)
    (hs : ComplexCohomology.pullback (smoothInclusion M g n) c = 0) : c = 0 := by
  refine eq_of_valueAt_eq hc (map_zero _) fun x => ?_
  obtain ⟨y, hy, hyx⟩ := exists_smooth_joined hM h x
  rw [map_zero, ← valueAt_congr hyx]
  exact (valueAt_pullback (smoothInclusion M g n) ⟨y, hy⟩ c).symm.trans (by rw [hs, map_zero])

end StableMappingClass.Recon
