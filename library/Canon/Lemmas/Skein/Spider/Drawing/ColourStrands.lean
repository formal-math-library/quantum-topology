/-
The strands of one colour of a drawn web.
-/
import Canon.Lemmas.Skein.Spider.Drawing.Slabs
import Canon.Lemmas.Skein.Spider.Drawing.View
import Mathlib.Topology.Perfect

/-!
# The strands of one colour of a drawn web

The strands of one colour are drawn layer by layer. If no piece has a lower end of this colour, then
they all go on to the real line. A homeomorphism that carries the labels of drawings carries the
strands of a colour that is its own dual.

## Main results

* `Skein.PlanarWebSignature.exists_isPreconnected_strandsOf`: strands that go on to the real line.
* `Skein.PlanarWebSignature.CarriesLabels.image_strandsOf`: strands are carried with the labels.
-/

open Complex Set Topology PresentedBicategory

namespace Skein.PlanarWebSignature

variable {S : PlanarWebSignature}

/-- The layers of a web below its last layer. -/
theorem isWeb_concat {s t : List S.Colour} {d : List S.Layer} {x : S.Layer}
    (h : S.IsWeb s t (d ++ [x])) :
    S.IsWeb s (x.1 ++ x.2.1.dom ++ x.2.2) d ∧ t = x.1 ++ x.2.1.cod ++ x.2.2 := by
  induction d generalizing s with
  | nil =>
    obtain ⟨-, -, hs, h'⟩ := isDiag_cons_iff.1 h
    exact ⟨isDiag_nil_iff.2 hs, (isDiag_nil_iff.1 h').symm⟩
  | cons y d ih =>
    obtain ⟨h₁, h₂, h₃, h'⟩ := isDiag_cons_iff.1 h
    exact ⟨isDiag_cons_iff.2 ⟨h₁, h₂, h₃, (ih h').1⟩, (ih h').2⟩

/-- Nothing is drawn without layers. -/
@[simp] theorem strandsOf_nil (c : S.Colour) : strandsOf c [] = ∅ := by
  simp [strandsOf, strands]

/-- A new layer is drawn on top. -/
theorem strandsOf_concat (c : S.Colour) (d : List S.Layer) (x : S.Layer) :
    strandsOf c (d ++ [x]) = (fun z => z - 2 * I) '' strandsOf c d ∪
      {z | ∃ T ∈ layerStrands x, T.2.2 = c ∧ z ∈ segment ℝ T.1 T.2.1} := by
  have key (T : ℂ × ℂ × S.Colour) (z : ℂ) : z ∈ segment ℝ (T.1 - 2 * I) (T.2.1 - 2 * I) ↔
      z + 2 * I ∈ segment ℝ T.1 T.2.1 := by
    rw [← mem_segment_translate ℝ (2 * I), add_sub_cancel, add_sub_cancel, add_comm]
  ext z
  simp only [strandsOf, strands, List.foldl_append, List.foldl_cons, List.foldl_nil, mem_union,
    mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩ | hT, hc, hz⟩
    · exact .inl ⟨z + 2 * I, ⟨T, hT, hc, (key T z).1 hz⟩, by simp⟩
    · exact .inr ⟨_, hT, hc, hz⟩
  · rintro (⟨w, ⟨T, hT, hc, hw⟩, rfl⟩ | ⟨T, hT, hc, hz⟩)
    · exact ⟨_, .inl ⟨T, hT, rfl⟩, hc, (key T _).2 (by simpa using hw)⟩
    · exact ⟨T, .inr hT, hc, hz⟩

/-- Strands of a colour that never ends from below go on to the real line. -/
theorem exists_isPreconnected_strandsOf {c : S.Colour} {s : List S.Colour} {d : List S.Layer}
    (hd : S.IsWeb [] s d) (hc : ∀ x ∈ d, c ∉ x.2.1.dom) {z : ℂ} (hz : z ∈ strandsOf c d) :
    ∃ i : ℕ, s[i]? = some c ∧ ∃ C ⊆ strandsOf c d, IsPreconnected C ∧ z ∈ C ∧ (i : ℂ) ∈ C := by
  induction d using List.reverseRecOn generalizing s z with
  | nil => simp at hz
  | append_singleton d x ih =>
    obtain ⟨hd', rfl⟩ := isWeb_concat hd
    rw [strandsOf_concat] at hz ⊢
    have hx := hc x (by simp)
    -- a strand of the new layer ends on the real line
    have key {T : ℂ × ℂ × S.Colour} (hT : T ∈ layerStrands x) (h : T.2.2 = c) :
        ∃ i : ℕ, (x.1 ++ x.2.1.cod ++ x.2.2)[i]? = some c ∧ T.2.1 = i := by
      obtain ⟨i, c', ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩⟩ := hT <;> obtain rfl := h
      · refine ⟨i, ?_, rfl⟩
        rwa [List.append_assoc, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1]
      · refine ⟨x.1.length + x.2.1.cod.length + i, ?_, by push_cast; rfl⟩
        rwa [List.getElem?_append_right (by simp), List.length_append, Nat.add_sub_cancel_left]
      · exact absurd (List.mem_of_getElem? hi) hx
      · refine ⟨x.1.length + i, ?_, by push_cast; rfl⟩
        rwa [List.append_assoc, List.getElem?_append_right (by simp), Nat.add_sub_cancel_left,
          List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1]
    rcases hz with ⟨w, hw, rfl⟩ | ⟨T, hT, h, hz⟩
    · obtain ⟨i, hi, C, hC, hpre, hwC, hiC⟩ := ih hd' (fun y hy => hc y (by simp [hy])) hw
      obtain ⟨T, hT, h, e⟩ : ∃ T ∈ layerStrands x, T.2.2 = c ∧ T.1 = i - 2 * I := by
        rcases lt_or_ge i x.1.length with h | h
        · rw [List.append_assoc, List.getElem?_append_left h] at hi
          exact ⟨_, ⟨i, c, .inl ⟨hi, rfl⟩⟩, rfl, rfl⟩
        · rw [List.append_assoc, List.getElem?_append_right h] at hi
          rcases lt_or_ge (i - x.1.length) x.2.1.dom.length with h' | h'
          · rw [List.getElem?_append_left h'] at hi
            exact absurd (List.mem_of_getElem? hi) hx
          · rw [List.getElem?_append_right h'] at hi
            refine ⟨_, ⟨_, c, .inr (.inl ⟨hi, rfl⟩)⟩, rfl, ?_⟩
            have : (i : ℂ) = x.1.length + x.2.1.dom.length +
                (i - x.1.length - x.2.1.dom.length : ℕ) := by
              norm_cast
              omega
            rw [this]
      obtain ⟨i', hi', e'⟩ := key hT h
      refine ⟨i', hi', (fun z => z - 2 * I) '' C ∪ segment ℝ T.1 T.2.1,
        union_subset_union (image_mono hC) fun z hz => ⟨T, hT, h, hz⟩,
        (hpre.image _ (by fun_prop)).union (i - 2 * I) ⟨i, hiC, rfl⟩
          (e ▸ left_mem_segment ℝ ..) (convex_segment ..).isPreconnected,
        .inl ⟨w, hwC, rfl⟩, .inr (e' ▸ right_mem_segment ℝ ..)⟩
    · obtain ⟨i', hi', e'⟩ := key hT h
      exact ⟨i', hi', segment ℝ T.1 T.2.1, fun z hz => .inr ⟨T, hT, h, hz⟩,
        (convex_segment ..).isPreconnected, hz, e' ▸ right_mem_segment ℝ ..⟩

/-- The strands belong to the drawing. -/
theorem strandsOf_subset_drawing (c : S.Colour) (d : List S.Layer) : strandsOf c d ⊆ drawing d := by
  induction d using List.reverseRecOn with
  | nil => simp
  | append_singleton d x ih =>
    rw [strandsOf_concat, drawing_concat]
    refine union_subset_union (image_mono ih) ?_
    rintro z ⟨T, ⟨i, c', ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩⟩, -, hz⟩ <;>
      have hi := (List.getElem?_eq_some_iff.1 hi).1
    · exact .inl (.inl (.inl (.inl (mem_iUnion₂.2 ⟨i, hi, hz⟩))))
    · exact .inl (.inl (.inl (.inr (mem_iUnion₂.2 ⟨i, hi, hz⟩))))
    · exact .inl (.inl (.inr (mem_iUnion₂.2 ⟨i, hi, hz⟩)))
    · exact .inl (.inr (mem_iUnion₂.2 ⟨i, hi, hz⟩))

/-- A homeomorphism that carries the labels carries the strands of a colour. -/
theorem CarriesLabels.image_strandsOf {c : S.Colour} (hc : S.dual c = c) {s : List S.Colour}
    {d d' : S.Web [] s} {ψ : ℂ ≃ₜ ℂ} (h : CarriesLabels ψ d.1 d'.1) :
    ψ '' strandsOf c d.1 = strandsOf c d'.1 := by
  have key {d d' : S.Web [] s} {ψ : ℂ ≃ₜ ℂ} (h : CarriesLabels ψ d.1 d'.1) {z : ℂ}
      (hz : z ∈ strandsOf c d.1) : ψ z ∈ strandsOf c d'.1 := by
    have hz' := strandsOf_subset_drawing _ _ hz
    obtain ⟨T, hT, hTc, hz⟩ := hz
    obtain ⟨hlt, -⟩ := exists_strandSet_of_mem_strands d hT hz
    have hp : (𝓝[segment ℝ T.1 T.2.1 \ {z}] z).NeBot :=
      accPt_principal_iff_nhdsWithin.1 <| IsPreconnected.preperfect_of_nontrivial
        ⟨_, left_mem_segment ℝ .., _, right_mem_segment ℝ .., fun e => by simp [e] at hlt⟩
        (convex_segment ..).isPreconnected z hz
    have hsub : segment ℝ T.1 T.2.1 ⊆ drawing d.1 := fun w hw =>
      strandsOf_subset_drawing c _ ⟨T, hT, hTc, hw⟩
    have hv := (h.view_eq z hz').filter_mono (nhdsWithin_mono z
      (sdiff_subset.trans hsub : segment ℝ T.1 T.2.1 \ {z} ⊆ drawing d.1))
    obtain ⟨w, hw, hwT, hne⟩ := (hv.and self_mem_nhdsWithin).exists
    have hne' : w.im ≠ z.im := fun e => hne (Complex.ext (by
      have h₁ := ((mem_segment_iff hlt).1 hwT).2.2
      have h₂ := ((mem_segment_iff hlt).1 hz).2.2
      rw [e] at h₁
      exact mul_left_cancel₀ (sub_pos.2 hlt).ne' (h₁.trans h₂.symm)) e)
    have ha : .inl c ∈ view d.1 z w := .inl ⟨T, hT, hz, hwT, by
      rcases lt_or_gt_of_ne hne' with h | h
      · exact .inr ⟨h, by rw [hTc, hc]⟩
      · exact .inl ⟨h, by rw [hTc]⟩⟩
    rw [hw] at ha
    obtain ⟨T', hT', h₁, -, ⟨-, e⟩ | ⟨-, e⟩⟩ | ⟨_, -, -, _, e, -⟩ := ha
    · exact ⟨T', hT', (Sum.inl_injective e).symm, h₁⟩
    · exact ⟨T', hT', by rw [← S.dual_dual T'.2.2, ← Sum.inl_injective e, hc], h₁⟩
    · simp at e
  exact Subset.antisymm (image_subset_iff.2 fun z hz => key h hz)
    fun z hz => ⟨ψ.symm z, key h.symm hz, ψ.apply_symm_apply z⟩

end Skein.PlanarWebSignature
