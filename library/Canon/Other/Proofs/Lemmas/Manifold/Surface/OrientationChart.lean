import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Puncture
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Orientation
import Canon.Other.Proofs.Manifold.SurfaceOrientation

/-!
# Reading positive maps in a positively placed chart

The inverse of a chart of the orientation is positive. A continuous positive map, read in a chart
whose inverse is positive, preserves the orientation of the plane, whether or not the chart belongs
to the atlas of the orientation.
-/

open Filter Topology Set

noncomputable section

namespace Canon

/-- The inverse of a change of coordinates of the plane that preserves orientation preserves
orientation. -/
theorem isPlaneOrientationPreservingAt_symm (g : OpenPartialHomeomorph ℂ ℂ) {p : ℂ}
    (hp : p ∈ g.source) (h : IsPlaneOrientationPreservingAt g p) :
    IsPlaneOrientationPreservingAt g.symm (g p) := by
  let c := (Complex.orthonormalBasisOneI.repr).toHomeomorph.toOpenPartialHomeomorph
  have h' := isOrientationPreservingAt_symm ((c.symm.trans g).trans c)
    (p := Complex.orthonormalBasisOneI.repr p) ⟨⟨mem_univ _, by simpa [c] using hp⟩, mem_univ _⟩ h
  simpa [c, IsPlaneOrientationPreservingAt, Function.comp_def] using h'

namespace SurfaceOrientation

variable {S : Type*} [TopologicalSpace S] {o : SurfaceOrientation S}

/-- The inverse of a positive chart is positive at the interior points it reaches. -/
theorem isPositiveAt_symm {e : OpenPartialHomeomorph S ℂ} (he : e ∈ o.charts) {z : ℂ}
    (hz : z ∈ e.target) (hi : e.symm z ∈ manifoldInterior 2 S) : o.IsPositiveAt e.symm z :=
  ⟨hi, e.continuousAt_symm hz, fun c hc hp => by
    simpa [e.right_inv hz] using o.compatible e he c hc _ ⟨e.map_target hz, hp⟩⟩

/-- A continuous positive map read in a chart with positive inverse preserves the orientation of
the plane. -/
theorem isPlaneOrientationPreservingAt_chart_comp {e : OpenPartialHomeomorph S ℂ} {h : ℂ → S}
    {p : ℂ} (he : o.IsPositiveAt e.symm (e (h p))) (hh : o.IsPositiveAt h p)
    (hp : h p ∈ e.source) :
    IsPlaneOrientationPreservingAt (e ∘ h) p := by
  have hc := hh.2.1
  obtain ⟨χ, hχ, hpχ⟩ := o.exists_chart _ hh.1
  set g := e.symm.trans χ
  have hg : e (h p) ∈ g.source := ⟨e.map_source hp, by simpa [e.left_inv hp] using hpχ⟩
  have hgp : g (e (h p)) = χ (h p) := by simp [g, e.left_inv hp]
  have h₁ : IsPlaneOrientationPreservingAt g (e (h p)) :=
    he.2.2 χ hχ (by simpa [e.left_inv hp] using hpχ)
  have h₂ := isPlaneOrientationPreservingAt_symm g hg h₁
  rw [hgp] at h₂
  have hmem : χ (h p) ∈ g.target := hgp ▸ g.map_source hg
  have h₃ := (isPositiveAt_plane (g.continuousAt_symm hmem) h₂).comp (f := χ ∘ h) (hh.2.2 χ hχ hpχ)
    ((χ.continuousAt hpχ).comp hc) (g.open_target.mem_nhds hmem) g.continuousOn_symm g.symm.injOn
  refine (IsPositiveAt.preserves h₃).congr ?_
  filter_upwards [hc.eventually (χ.open_source.eventually_mem hpχ),
    hc.eventually (e.open_source.eventually_mem hp)] with z hz₁ hz₂
  simp [g, χ.left_inv hz₁]

end SurfaceOrientation

end Canon

end
