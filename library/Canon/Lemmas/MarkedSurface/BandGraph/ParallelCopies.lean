/-
Parallel copies of the arcs and essential loops of an oriented surface.
-/
import Canon.Lemmas.MarkedSurface.ArcCurve.Tame
import Canon.Lemmas.MarkedSurface.BandGraph.CurveIsotopy
import Canon.Lemmas.MarkedSurface.Parallel.CollarArc
import Canon.Lemmas.MarkedSurface.Parallel.CollarCircle
import Canon.Lemmas.MarkedSurface.Parallel.Copies
import Canon.Lemmas.MarkedSurface.Parallel.SlideArc
import Canon.Lemmas.MarkedSurface.Parallel.SlideCircle

/-!
# Parallel copies of arcs and loops

On an oriented surface a simple curve has a collar, along which it slides off itself. So every arc
and every essential loop has two representatives which meet only in marked points. Hence two arcs
are compatible, and two classes of curves do not cross, exactly when they have representatives that
meet only in marked points: the case of two equal classes is no exception.

## Main results

* `MarkedSurface.Arc.compatible_iff`: compatible arcs.
* `MarkedSurface.CurveClass.noncrossing_iff`: arcs and loops that do not cross.
-/

open Set
open scoped Manifold

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {M : Finset S}

/-- **A parallel copy of an arc.** The curve of an arc of an oriented surface is isotopic to one
that meets it only in marked points. -/
theorem IsSimpleArcCurve.exists_parallel (o : Manifold.Orientation (𝓡∂ 2) S) {C : Set S}
    (hC : IsSimpleArcCurve (𝓡∂ 2) M C) :
    ∃ C', AmbientIsotopic (↑M) C C' ∧ C ∩ C' ⊆ ↑M := by
  obtain ⟨⟨γ, hγ, rfl, h0, h1, hinj, hint⟩, -⟩ := hC
  set f : ℝ → S := IccExtend zero_le_one γ with hf
  have hfs : ∀ {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1), f s = γ ⟨s, hs⟩ := fun hs =>
    IccExtend_of_mem zero_le_one γ hs
  have hfM : ∀ t ∈ Ioo (0 : ℝ) 1, f t ∉ (↑M : Set S) := fun t ht => by
    rw [hfs (Ioo_subset_Icc_self ht)]
    exact (hint _ (fun e => ht.1.ne' (congrArg Subtype.val e))
      fun e => ht.2.ne (congrArg Subtype.val e)).1
  have hr : f '' Icc 0 1 = range γ := by
    rw [hf, IccExtend, image_comp, (projIcc_surjOn _).image_eq_of_mapsTo (mapsTo_univ _ _),
      image_univ]
  obtain ⟨Φ, hΦ, hΦ0, hΦW, hΦd⟩ := exists_isotopy_of_arc (M := (↑M : Set S))
    (fun hγ hγc hinj hflat h0 h1 _ _ hW hγW =>
      exists_collar_arc o (by simp) hγ hγc hinj hflat h0 h1 hW hγW)
    (fun hc hend hinj hne hopen => exists_isotopy_of_collar_arc hc hend hinj hne hopen)
    (γ := f) (hr ▸ isCurveDiagram_range hγ h0 h1 hinj hint) hγ.Icc_extend'.continuousOn
    (fun s hs t ht e => by
      rw [hfs hs, hfs ht] at e
      simpa [Subtype.ext_iff] using hinj _ _ e)
    (fun t ht => by
      rw [hr]
      exact planarAt_line_range hγ h0 h1 hinj hint (hr ▸ mem_image_of_mem f
        (Ioo_subset_Icc_self ht)) (hfM t ht))
    (by simpa [f] using h0) (by simpa [f] using h1) hfM M.finite_toSet.isClosed.isOpen_compl
    (by rintro _ ⟨t, ht, rfl⟩; exact hfM t ht) disjoint_compl_left
  refine ⟨Φ 1 '' range γ, ⟨Φ, hΦ, hΦ0, fun t x hx => hΦW t x (not_not_intro hx), rfl⟩, ?_⟩
  simpa [hr, hΦ0] using hΦd 0 1 zero_ne_one

/-- **A parallel copy of a loop.** An essential loop of an oriented surface is isotopic to one that
does not meet it. -/
theorem IsEssentialLoopCurve.exists_parallel (o : Manifold.Orientation (𝓡∂ 2) S) {L : Set S}
    (hL : IsEssentialLoopCurve (𝓡∂ 2) M L) :
    ∃ L', AmbientIsotopic (↑M) L L' ∧ L ∩ L' ⊆ ∅ := by
  obtain ⟨f, hf, rfl, hint, -⟩ := hL
  obtain ⟨Φ, hΦ, hΦ0, hΦW, hΦd⟩ := exists_isotopy_of_circle
    (fun hγ hflat _ hW hγW => exists_collar_circle o (by simp) hγ hflat hW hγW)
    (fun hc hinj hopen => exists_isotopy_of_collar_circle hc hinj hopen)
    (f.continuous.isClosedEmbedding hf).isEmbedding
    (fun z => by
      obtain ⟨E, hE, -⟩ := exists_planarChart_of_notMem_boundary (hint z).2
      exact planarAt_range_circle_of_mem_source E f.continuous hf hE)
    M.finite_toSet.isClosed.isOpen_compl (by rintro _ ⟨z, rfl⟩; exact (hint z).1)
  refine ⟨Φ 1 '' range f, ⟨Φ, hΦ, hΦ0, fun t x hx => hΦW t x (not_not_intro hx), rfl⟩, ?_⟩
  simpa [hΦ0] using hΦd 0 1 zero_ne_one

/-- **Compatible arcs.** Two arcs of an oriented surface are compatible exactly when they have
representatives that meet only in marked points. -/
theorem Arc.compatible_iff (o : Manifold.Orientation (𝓡∂ 2) S) {a b : Arc (𝓡∂ 2) M} :
    a.Compatible b ↔
      ∃ C C', a.IsRepresentative C ∧ b.IsRepresentative C' ∧ C ∩ C' ⊆ ↑M := by
  refine ⟨?_, Or.inr⟩
  rintro (rfl | h)
  · obtain ⟨⟨C, hC⟩, rfl⟩ := Quot.exists_rep a
    obtain ⟨C', hiso, hCC⟩ := hC.exists_parallel o
    exact ⟨C, C', ⟨hC, rfl⟩, Arc.IsRepresentative.of_ambientIsotopic ⟨hC, rfl⟩ hiso, hCC⟩
  · exact h

/-- **Curves that do not cross.** Two classes of arcs or essential loops of an oriented surface do
not cross exactly when they have representatives that meet only in marked points. -/
theorem CurveClass.noncrossing_iff (o : Manifold.Orientation (𝓡∂ 2) S)
    {a b : CurveClass (𝓡∂ 2) M} :
    a.Noncrossing b ↔
      ∃ C C', a.IsRepresentative C ∧ b.IsRepresentative C' ∧ C ∩ C' ⊆ ↑M := by
  refine ⟨?_, Or.inr⟩
  rintro (rfl | h)
  · rcases a with a | ℓ
    · exact (Arc.compatible_iff o).1 (Or.inl rfl)
    · obtain ⟨⟨L, hL⟩, rfl⟩ := Quot.exists_rep ℓ
      obtain ⟨L', hiso, hLL⟩ := hL.exists_parallel o
      exact ⟨L, L', ⟨hL, rfl⟩, EssentialLoop.IsRepresentative.of_ambientIsotopic ⟨hL, rfl⟩ hiso,
        hLL.trans (empty_subset _)⟩
  · exact h

end MarkedSurface
