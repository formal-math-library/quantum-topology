/-
Isotopy of links with arcs in the proofs agrees with isotopy of links of a pattern.
-/
import Canon.Lemmas.Links3.Proofs.ProperLink.Link
import Canon.Published3.ProperLink.Isotopy

/-!
# Isotopy relative to the end points

`Canon.ProperLink.IsotopyStep` joins two links with arcs by a smooth family of links that keeps the
ends of the arcs, and `Canon.ProperLink.IsIsotopic` is the equivalence relation that it generates.
The official `Published3.ProperLink.Isotopic` joins two links of one pattern by a smooth isotopy,
a family in the sense of `Published3.ProperLink.IsIsotopy`.  All three relations are the same for
links whose arcs end at smooth boundary points, so for all links in a manifold with boundary, by
`Published3.Links.isSmoothBoundaryAt_of_halfSpace`.

## Main results

* `Published3.Links.isotopyStep_iff_exists_isIsotopy`: an isotopy step is a smooth isotopy of the
  official links.
* `Published3.Links.isIsotopic_iff_isotopic`: isotopic links are those whose official links are
  isotopic.
-/

open Set Clasper
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
  {a c : ℕ} {P : Fin a × Bool → M}

/-- An isotopy step keeps the ends of the arcs. -/
theorem arc_fromEnd_eq_of_isotopyStep {L L' : Canon.ProperLink J M c a} (h : L.IsotopyStep L')
    (i : Fin a) (b : Bool) : L'.arc i (fromEnd b 0) = L.arc i (fromEnd b 0) := by
  obtain ⟨Φ, Ψ, -, -, -, hend, -, h01⟩ := h
  have h1 := (h01 i (fromEnd b 0) (fromEnd_mem_Icc (by simp))).2
  rw [← h1]
  cases b
  · simpa [fromEnd] using (hend i 1).1
  · simpa [fromEnd] using (hend i 1).2

/-- **An isotopy step is a smooth isotopy.**  Two links of the proofs with the same end points are
joined by an isotopy step exactly when a smooth isotopy, relative to the end points, is at the
official links of the two at the times `0` and `1`. -/
theorem isotopyStep_iff_exists_isIsotopy {L L' : Canon.ProperLink J M c a}
    (hP : ∀ i b, L.arc i (fromEnd b 0) = P (i, b)) (hP' : ∀ i b, L'.arc i (fromEnd b 0) = P (i, b))
    (hS : ∀ e, IsSmoothBoundaryAt J (P e)) :
    L.IsotopyStep L' ↔ ∃ F : ℝ → Link J M P c, ProperLink.IsIsotopy F ∧
      F 0 = officialLink L hP hS ∧ F 1 = officialLink L' hP' hS := by
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨Φ, Ψ, hΦ, hΨ, hfam, hend, hc01, ha01⟩
    have hPu : ∀ u i b, (⟨_, _, hfam u⟩ : Canon.ProperLink J M c a).arc i (fromEnd b 0) =
        P (i, b) := fun u i b => by
      rw [← hP]
      cases b
      · simpa [fromEnd] using (hend i u).1
      · simpa [fromEnd] using (hend i u).2
    refine ⟨fun u => officialLink ⟨_, _, hfam u⟩ (hPu u) hS, ⟨fun i => ?_, fun j => ?_⟩,
      Link.ext (fun i t => ?_) fun j s => ?_, Link.ext (fun i t => ?_) fun j s => ?_⟩
    · simp only [officialLink_arc]
      exact (hΨ i).comp_contMDiff (contMDiff_fst.prodMk_space
        (contMDiff_subtypeVal_Icc.comp contMDiff_snd)) fun p => ⟨mem_univ _, p.2.2⟩
    · simp only [officialLink_toFun]
      exact (hΦ j).comp (contMDiff_fst.prodMk_space
        ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_snd))
    · simpa using (ha01 i t t.2).1
    · simpa using (hc01 j _).1
    · simpa using (ha01 i t t.2).2
    · simpa using (hc01 j _).2
  · rintro ⟨F, hF, h0, h1⟩
    refine ⟨fun j p => (F p.1).toFun j (2 * Real.pi * p.2),
      fun i p => (F p.1).arc i (projIcc 0 1 zero_le_one p.2), fun j => ?_, fun i => ?_,
      fun u => (F u).isProperLinkFamily, fun i u => ⟨?_, ?_⟩, fun j t => ⟨?_, ?_⟩,
      fun i t ht => ⟨?_, ?_⟩⟩
    · exact (hF.contMDiff_circle j).comp (contDiff_fst.contMDiff.prodMk
        (contDiff_const.mul contDiff_snd).contMDiff)
    · exact (hF.contMDiff_arc i).comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
        (contMDiffOn_projIcc.comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2))
    · simpa [fromEnd, (F u).arc_zero] using (hP i false).symm
    · simpa [fromEnd, (F u).arc_one] using (hP i true).symm
    · simp only [h0, officialLink_toFun, inv_mul_cancel_left₀ hπ]
    · simp only [h1, officialLink_toFun, inv_mul_cancel_left₀ hπ]
    · simp [h0, projIcc_of_mem _ ht]
    · simp [h1, projIcc_of_mem _ ht]

/-- **Isotopic links of the proofs are those whose official links are isotopic**, relative to the
end points of the arcs. -/
theorem isIsotopic_iff_isotopic {L L' : Canon.ProperLink J M c a}
    (hP : ∀ i b, L.arc i (fromEnd b 0) = P (i, b)) (hP' : ∀ i b, L'.arc i (fromEnd b 0) = P (i, b))
    (hS : ∀ e, IsSmoothBoundaryAt J (P e)) :
    L.IsIsotopic L' ↔ ProperLink.Isotopic (officialLink L hP hS) (officialLink L' hP' hS) :=
  Canon.ProperLink.isIsotopic_iff_isotopyStep.trans (isotopyStep_iff_exists_isIsotopy hP hP' hS)

end Published3.Links

end
