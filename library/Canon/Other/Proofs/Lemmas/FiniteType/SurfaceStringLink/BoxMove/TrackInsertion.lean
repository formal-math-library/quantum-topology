import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.LevelDiffeomorph
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.TrackExtension
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabTangle

/-!
# Insertions drawn by level tracks

Tracks homotopic to the strands of a pure word, inside the rectangle of the slots and at rest at
the obstacles, draw an insertion of its braid.

## Main results

* `Canon.SlabTangle.exists_isInsertion_of_homotopic`
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon.SlabTangle

open PlaneMotion (Homotopic rect slots slotPoint layerTracks point shadow)
open BraidWord.Layer

/-- Tracks in the open rectangle that are homotopic to the strands of a pure word and rest at the
obstacles draw an insertion of its braid. -/
theorem exists_isInsertion_of_homotopic {M : ℕ} {u : BraidWord M}
    (hu : BraidGroup.toPerm (BraidGroup.ofWord u) = 1) {obst : Finset (Fin M)}
    {a : ℂ → ℝ → ℂ} (h : Homotopic (rect M) (slots M) (layerTracks (ofWord u)) a)
    (hint : ∀ q ∈ slots M, ∀ z, a q z ∈ interior (rect M))
    (hobst : ∀ p ∈ obst, ∀ z, a (slotPoint p) z = slotPoint p) :
    ∃ X, IsInsertion obst (BraidGroup.ofWord u) X ∧
      ∀ p : Fin M, X p = (fun z => point (a (slotPoint p) z) z) '' Icc (-1) 2 := by
  have hb : bottom (ofWord u) = 1 := by
    have e : widen le_rfl u = ofWord u := by simp [widen, ofWord]
    rw [← e]
    exact bottom_widen le_rfl hu
  -- the rectangle is squeezed, the strands and the tracks `a` staying
  set K := (Icc (1 : ℝ) M ×ℂ Icc (-(1 / 2) : ℝ) (1 / 2)) ∪
    ⋃ q ∈ slots M, a q '' Icc (0 : ℝ) 1
  have hK : IsCompact K := (isCompact_Icc.reProdIm isCompact_Icc).union
    ((finite_range _).isCompact_biUnion fun q hq =>
      isCompact_Icc.image (h.right.contDiff q hq).continuous)
  have hKm : K ⊆ interior (rect M) := by
    refine union_subset ?_ (iUnion₂_subset fun q hq => image_subset_iff.2 fun z _ => hint q hq z)
    rw [show rect M = Icc (0 : ℝ) (M + 1) ×ℂ Icc (-1 : ℝ) 1 from rfl,
      Complex.interior_reProdIm, interior_Icc, interior_Icc]
    rintro w ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨φ, C, hφ, hφi, hC, hCint, hφC, hφK⟩ := PlaneMotion.exists_squeeze_map M hK hKm
  have hlay : ∀ q ∈ slots M, ∀ z, layerTracks (ofWord u) q z ∈ K := by
    rintro _ ⟨p, rfl⟩ z
    obtain ⟨⟨h1, h2⟩, h3⟩ := bounds (ofWord u) (fun a ha => (isSigned_ofWord u a ha).le) p
      ((ofWord u).length * (1 - z))
    rw [PlaneMotion.layerTracks_slot]
    exact Or.inl ⟨⟨h1, h2⟩, abs_le.1 h3⟩
  have hfix : ∀ q ∈ slots M, φ q = q := fun q hq => by
    have := hlay q hq 0
    rw [(PlaneMotion.isTracks_layerTracks hb (isSigned_ofWord u)).ends q hq 0 (by simp)] at this
    exact hφK _ this
  have ha : ∀ q ∈ slots M, ∀ z, φ (a q z) = a q z := fun q hq z => by
    by_cases hz : z ∈ Icc (0 : ℝ) 1
    · exact hφK _ (Or.inr (mem_iUnion₂.2 ⟨q, hq, z, hz, rfl⟩))
    · rw [h.right.ends q hq z fun hm => hz (Ioo_subset_Icc_self hm), hfix q hq]
  have h' := h.map hφ hφi hfix (C' := C) fun w _ => hφC w
  obtain ⟨Φ, -, hΦout, hΦe⟩ := PlaneMotion.exists_diffeomorph_of_homotopic (finite_range _) hC
    isOpen_interior hCint h'
  have hstrand : ∀ p : Fin M, ∀ z : ℝ,
      BraidWord.strand u p z = point (layerTracks (ofWord u) (slotPoint p) z) z := fun p z => by
    rw [PlaneMotion.point_layerTracks]
    ext j
    fin_cases j <;> simp [BraidWord.strand, strands, graph, x_ofWord, y_ofWord,
      show (ofWord u).length = u.length by simp [ofWord]]
  refine ⟨fun p => (fun z => point (a (slotPoint p) z) z) '' Icc (-1) 2,
    ⟨u, Φ, rfl, fun x hx => hΦout x ?_, fun p => ?_, fun p hp => ?_⟩, fun p => rfl⟩
  · refine (em (shadow x ∈ interior (rect M))).symm.imp_right fun hm hz => hx ?_
    obtain ⟨h₀, h₁⟩ := interior_subset hm
    exact ⟨by simpa [shadow] using h₀, by simpa [shadow] using h₁,
      ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
  · rw [image_image]
    refine image_congr fun z _ => ?_
    have hm : slotPoint p ∈ slots M := ⟨p, rfl⟩
    have := hΦe _ hm z
    simp only [hφK _ (hlay _ hm z), ha _ hm z] at this
    rw [hstrand, this]
  · refine image_congr fun z _ => ?_
    simp only [hobst p hp]
    exact PlaneMotion.point_slotPoint p z

end Canon.SlabTangle
