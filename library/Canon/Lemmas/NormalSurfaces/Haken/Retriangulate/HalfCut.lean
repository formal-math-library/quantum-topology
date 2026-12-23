/-
The flat surface in a union of some tetrahedra of a gluing, cut out.
-/
import Canon.Lemmas.NormalSurfaces.CutAlongCollar
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutSurface

/-!
# Cutting in a part of a gluing

The segments across the flat discs stay in their tetrahedra.  So the collar of the flat surface
keeps every union of tetrahedra, and a space embedded onto such a union is cut along its part of
the surface by its part of the slab.  A manifold with boundary is such a part of its double.

## Main results

* `NormalSurfaces.Retriangulate.isCutAlong_preimage`: a piece that a collar keeps is cut by it.
* `NormalSurfaces.Retriangulate.isCutAlong_preimage_flatSlab`.
-/

open Set Topology NormalSurface TetrahedralGluing

namespace NormalSurfaces.Retriangulate

section Piece

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set Y}

/-- **A closed piece that a collar keeps is cut by it.** -/
theorem isCutAlong_preimage {i : X → Y} (hi : IsClosedEmbedding i) {c : S × ℝ → Y}
    (hc : IsOpenEmbedding c) (h0 : ∀ z : S, c (z, 0) = z)
    (hcl : IsClosed (c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}))
    (hkeep : ∀ q : S × ℝ, c q ∈ range i ↔ (q.1 : Y) ∈ range i) :
    Manifold3.IsCutAlong (i ⁻¹' S) (i ⁻¹' (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) := by
  have hlift : ∀ q : ↥(i ⁻¹' S) × ℝ, ∃ x, i x = c (⟨i q.1, q.1.2⟩, q.2) := fun q =>
    (hkeep (⟨i q.1, q.1.2⟩, q.2)).2 (mem_range_self _)
  choose d hd using hlift
  have hincl : IsEmbedding fun q : ↥(i ⁻¹' S) × ℝ => ((⟨i q.1, q.1.2⟩ : S), q.2) :=
    IsEmbedding.prodMap ((hi.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict S fun x => x.2)
      IsEmbedding.id
  have himage : ∀ s : Set ℝ, d '' {p | p.2 ∈ s} = i ⁻¹' (c '' {p | p.2 ∈ s}) := fun s => by
    refine Subset.antisymm ?_ fun x ⟨q, hq, e⟩ => ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(_, p.2), hp, (hd p).symm⟩
    · obtain ⟨w, hw⟩ := (hkeep q).1 (e.symm ▸ mem_range_self x)
      refine ⟨(⟨w, show i w ∈ S from hw.symm ▸ q.1.2⟩, q.2), hq, hi.injective ?_⟩
      rw [hd, ← e]
      exact congrArg (fun z => c (z, q.2)) (Subtype.ext hw)
  have hemb : IsEmbedding d := (hi.isEmbedding.of_comp_iff (f := d)).1 (by
    rw [show i ∘ d = c ∘ fun q => ((⟨i q.1, q.1.2⟩ : S), q.2) from funext hd]
    exact hc.isEmbedding.comp hincl)
  rw [preimage_compl, ← himage]
  refine isCutAlong_of_collar ⟨hemb, ?_⟩ (fun x => hi.injective ?_) ?_
  · rw [← image_univ, show (univ : Set (↥(i ⁻¹' S) × ℝ)) = {p | p.2 ∈ (univ : Set ℝ)} by simp,
      himage]
    exact (hc.isOpenMap _ (by simp)).preimage hi.continuous
  · rw [hd]
    exact h0 _
  · rw [himage]
    exact hcl.preimage hi.continuous

end Piece

variable {τ : Type} {g : TetrahedralGluing τ} {y : τ × Fin 10 → ℕ}
  {ν : τ × Fin 10 × ℕ → ZMod 2}

/-- **The segments stay in their tetrahedra.** -/
theorem flatShift_mem_range_iff (hy : IsFlatCoordinates g y) (hν : IsSideChoice g y ν) {A : Set τ}
    {z : g.space} (hz : z ∈ flatSurface y g) {r : ℝ} (hr : |r| < 1 / 2) :
    flatShift g y ν r z ∈ ⋃ t ∈ A, range (toSpace g t) ↔
      z ∈ ⋃ t ∈ A, range (toSpace g t) := by
  have hband : ∀ {R : Set ℝ} {t : τ} {v : stdSimplex ℝ (Fin 4)}, (∀ s ∈ R, -s ∈ R) →
      (∀ s ∈ R, |s| < 1 / 2) → toSpace g t v ∈ flatSlab g y R → v ∈ flatBand y t R :=
    fun hneg hsmall h => (hy.tetrahedronPart_flatSlab hneg hsmall _).subset h
  have hz0 : z ∈ flatSlab g y {s | |s| ≤ 0} := by
    simpa [flatSlab, flatBand] using hy.flatSlab_singleton.superset hz
  obtain ⟨h1, h2, h3⟩ := hy.flatShift_spec hν (η := 0) (by norm_num) hz0
  rw [abs_nonpos_iff.1 h1] at h2
  simp only [mem_iUnion, mem_range, exists_prop]
  constructor
  · rintro ⟨t, ht, v, hv⟩
    have hw : toSpace g t v ∈ flatSlab g y {s | |s| ≤ |r|} := by
      rw [hv]
      exact (h3 r hr).2.2 _ (le_refl (|r|)) (show |-r| ≤ |r| by rw [abs_neg])
    obtain ⟨k, j, hj, hjv⟩ := hband (fun s hs => show |-s| ≤ |r| by rw [abs_neg]; exact hs)
      (fun s hs => (show |s| ≤ |r| from hs).trans_lt hr) hw
    refine ⟨t, ht, _, (hy.flatShift_toSpace hν hj ((show _ ≤ |r| from hjv).trans_lt hr)
      (r := 0) (by norm_num)).symm.trans ?_⟩
    rw [hv, (h3 r hr).2.1 0 (by norm_num), h2]
  · rintro ⟨t, ht, v, rfl⟩
    obtain ⟨k, j, hj, hjv⟩ := hband (R := {0}) (by simp) (by simp)
      (hy.flatSlab_singleton.superset hz)
    exact ⟨t, ht, _, (hy.flatShift_toSpace hν hj
      (by rw [show _ = (0 : ℝ) from hjv]; norm_num) hr).symm⟩

/-- **A part made of tetrahedra is cut along its part of the flat surface.** -/
theorem isCutAlong_preimage_flatSlab [Finite τ] (hy : IsFlatCoordinates g y)
    (hν : IsSideChoice g y ν) {X : Type*} [TopologicalSpace X] {i : X → g.space}
    (hi : IsClosedEmbedding i) {A : Set τ} (hA : range i = ⋃ t ∈ A, range (toSpace g t)) :
    Manifold3.IsCutAlong (i ⁻¹' flatSurface y g)
      (i ⁻¹' (flatSlab g y {r | |r| < 1 / 4})ᶜ) := by
  obtain ⟨c, hc, h0, hcl, hcut, hkeep⟩ := exists_collar_compl_flatSlab hy hν
  rw [hcut]
  refine isCutAlong_preimage hi hc h0 hcl fun q => ?_
  obtain ⟨r, hr, e⟩ := hkeep q
  rw [e, hA]
  exact flatShift_mem_range_iff hy hν q.1.2 hr

end NormalSurfaces.Retriangulate
