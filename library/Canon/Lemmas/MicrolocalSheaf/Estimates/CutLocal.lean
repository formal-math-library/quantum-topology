/-
The micro-support of a closed cut away from the boundary of the closed set.
-/
import Canon.Lemmas.MicrolocalSheaf.Derived.StalkPlus
import Canon.Lemmas.MicrolocalSheaf.Estimates.ModelChart

/-!
# Closed cuts away from the boundary

A covector in the micro-support of a closed cut lies over the closed set, and over the interior of
the closed set it is in the micro-support of the object that is cut.

## Main results

* `MicrolocalSheaf.mem_of_mem_microSupport_cutClosed`.
* `MicrolocalSheaf.mem_microSupport_of_mem_interior`.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Set Topology
open TopCat.Sheaf.Microlocal
open scoped Manifold

noncomputable section

namespace MicrolocalSheaf

variable {k : Type u} [Ring k] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  {G : DPlus k (TopCat.of E)} {C : Closeds (TopCat.of E)} {y : E} {η : E →L[ℝ] ℝ}

/-- The base point of a covector in the micro-support of a closed cut is in the closed set. -/
theorem mem_of_mem_microSupport_cutClosed
    (h : (modelCovectorHomeomorph E).symm (y, η) ∈ microSupport 𝓘(ℝ, E)
      (DerivedCategory.Plus.ι.obj ((cutClosedPlus k C).obj G))) :
    y ∈ C := by
  by_contra hy
  let : HasDerivedCategory (ModuleCat.{u} k) := HasDerivedCategory.standard _
  obtain ⟨g, rg, r, hr, hg, hgC, hgd, hrgd, hrg, hgs, -, hrgr⟩ :=
    exists_radial_embedding y (C.isClosed.isOpen_compl.mem_nhds hy)
  have hg0 : g 0 = y := by
    obtain ⟨s, -, h⟩ := hgs 0
    simpa using h
  have h' := (mem_microSupport_inverseImagePlus_iff hg hgd hrgd hrg
    ((cutClosedPlus k C).obj G) 0 (r • η)).2 (by
      rw [hg0, hrgr.fderiv]
      convert h using 4
      ext v
      simp [hr.ne'])
  have hz : IsZero ((inverseImagePlus k (TopCat.ofHom g : TopCat.of E ⟶ TopCat.of E)).obj
      ((cutClosedPlus k C).obj G)) :=
    (isZero_iff_stalkPlus _).2 fun x =>
      (hasStalksIn_cutClosedPlus C G).inverseImage _ x fun hx => hgC (mem_range_self x) hx
  rw [microSupport_eq_empty_of_isZero (Functor.map_isZero DerivedCategory.Plus.ι hz)] at h'
  exact h'

/-- Over the interior of the closed set a covector in the micro-support of a closed cut is in that
of the object. -/
theorem mem_microSupport_of_mem_interior
    (h : (modelCovectorHomeomorph E).symm (y, η) ∈ microSupport 𝓘(ℝ, E)
      (DerivedCategory.Plus.ι.obj ((cutClosedPlus k C).obj G)))
    (hy : y ∈ interior (C : Set E)) :
    (modelCovectorHomeomorph E).symm (y, η) ∈
      microSupport 𝓘(ℝ, E) (DerivedCategory.Plus.ι.obj G) := by
  let : HasDerivedCategory (ModuleCat.{u} k) := HasDerivedCategory.standard _
  obtain ⟨g, rg, r, hr, hg, hgC, hgd, hrgd, hrg, hgs, -, hrgr⟩ :=
    exists_radial_embedding y (isOpen_interior.mem_nhds hy)
  have hg0 : g 0 = y := by
    obtain ⟨s, -, h⟩ := hgs 0
    simpa using h
  have hη : (r • η).comp (fderiv ℝ rg (g 0)) = η := by
    rw [hg0, hrgr.fderiv]
    ext v
    simp [hr.ne']
  have h' := (mem_microSupport_inverseImagePlus_iff hg hgd hrgd hrg
    ((cutClosedPlus k C).obj G) 0 (r • η)).2 (by rw [hη, hg0]; exact h)
  let G' := (inverseImagePlus k (TopCat.ofHom g : TopCat.of E ⟶ TopCat.of E)).obj G
  have : IsIso ((cutClosedPlusMap k (C.preimage g.continuous :
      Closeds (TopCat.of E))).app G') :=
    isIso_cutClosedPlusMap _ fun x hx => absurd (interior_subset (hgC (mem_range_self x))) hx
  let e := (cutClosedPlusPullbackIso (R := k) (TopCat.ofHom g : TopCat.of E ⟶ TopCat.of E)
      C).app G ≪≫
    (asIso ((cutClosedPlusMap k (C.preimage g.continuous : Closeds (TopCat.of E))).app G')).symm
  have h'' := (mem_microSupport_inverseImagePlus_iff hg hgd hrgd hrg G 0 (r • η)).1
    ((microSupport_congr (I := 𝓘(ℝ, E)) (DerivedCategory.Plus.ι.mapIso e)).subset h')
  rwa [hη, hg0] at h''

end MicrolocalSheaf
