/-
The labels of a drawn web with further layers on top.
-/
import Canon.Lemmas.Skein.Spider.Drawing.Slabs
import Canon.Lemmas.Skein.Spider.Drawing.View

/-!
# The labels of a drawn web with further layers on top

Below its upper layers a drawn web shows the labels of the lower layers. A homeomorphism that
carries the labels of a drawn web can be continued to further layers on top.

## Main results

* `Skein.PlanarWebSignature.view_append`: the labels below the upper layers.
* `Skein.PlanarWebSignature.CarriesLabels.append`: the same layers put on top of two webs.
-/

open Complex Set Topology Filter

namespace Skein.PlanarWebSignature

open WebDrawing

variable {S : PlanarWebSignature} {d d' : List S.Layer}

/-- A segment that has moved down. -/
theorem mem_segment_sub_iff {p q z : ℂ} :
    z ∈ segment ℝ (p - 2 * I) (q - 2 * I) ↔ z + 2 * I ∈ segment ℝ p q := by
  rw [← mem_segment_translate ℝ (2 * I)]
  simp [add_comm]

/-- The labels that one sees when a layer is put on top. -/
theorem view_concat (d : List S.Layer) (x : S.Layer) (z w : ℂ) :
    view (d ++ [x]) z w = view d (z + 2 * I) (w + 2 * I) ∪ view [x] z w := by
  have h₁ : strands (d ++ [x]) =
      (fun T => (T.1 - 2 * I, T.2.1 - 2 * I, T.2.2)) '' strands d ∪ strands [x] := by
    simp [strands]
  have h₂ : labels (d ++ [x]) = (fun T => (T.1 - 2 * I, T.2)) '' labels d ∪ labels [x] := by
    simp [labels]
  have h₃ (u : ℂ) : w ∈ segment ℝ z (z + u) ↔
      w + 2 * I ∈ segment ℝ (z + 2 * I) (z + 2 * I + u) := by
    rw [← mem_segment_sub_iff, add_sub_cancel_right, add_right_comm, add_sub_cancel_right]
  ext a
  constructor
  · rintro (⟨T, hT, hz, hw, h⟩ | ⟨T, hT, hz, h⟩)
    · rw [h₁] at hT
      rcases hT with ⟨T, hT, rfl⟩ | hT
      · exact .inl (.inl ⟨T, hT, mem_segment_sub_iff.1 hz, mem_segment_sub_iff.1 hw,
          by simpa using h⟩)
      · exact .inr (.inl ⟨T, hT, hz, hw, h⟩)
    · rw [h₂] at hT
      rcases hT with ⟨T, hT, rfl⟩ | hT
      · exact .inl (.inr ⟨T, hT, by simp [hz], by simpa [h₃] using h⟩)
      · exact .inr (.inr ⟨T, hT, hz, h⟩)
  · rintro ((⟨T, hT, hz, hw, h⟩ | ⟨T, hT, hz, h⟩) | ⟨T, hT, h⟩ | ⟨T, hT, h⟩)
    · refine .inl ⟨(T.1 - 2 * I, T.2.1 - 2 * I, T.2.2), ?_, mem_segment_sub_iff.2 hz,
        mem_segment_sub_iff.2 hw, by simpa using h⟩
      rw [h₁]
      exact .inl ⟨T, hT, rfl⟩
    · refine .inr ⟨(T.1 - 2 * I, T.2), ?_, by simp [← hz], by simpa [h₃] using h⟩
      rw [h₂]
      exact .inl ⟨T, hT, rfl⟩
    · refine .inl ⟨T, ?_, h⟩
      rw [h₁]
      exact .inr hT
    · refine .inr ⟨T, ?_, h⟩
      rw [h₂]
      exact .inr hT

/-- One sees labels only from points of the drawing, along the drawing. -/
theorem mem_drawing_of_mem_view {z w : ℂ} {a : S.Colour ⊕ S.Vertex} (h : a ∈ view d z w) :
    z ∈ drawing d ∧ w ∈ drawing d := by
  induction d using List.reverseRecOn generalizing z w with
  | nil => rcases h with ⟨T, hT, -⟩ | ⟨T, hT, -⟩ <;> exact hT.elim
  | append_singleton d x ih =>
    rw [view_concat] at h
    rw [drawing_concat]
    rcases h with h | h
    · exact ⟨.inl ⟨_, (ih h).1, by simp⟩, .inl ⟨_, (ih h).2, by simp⟩⟩
    have hs {s : List S.Colour} {i : ℕ} {c : S.Colour} (h : s[i]? = some c) : i < s.length :=
      (List.getElem?_eq_some_iff.1 h).1
    suffices z ∈ drawLayer x ∧ w ∈ drawLayer x from ⟨.inr this.1, .inr this.2⟩
    rcases h with ⟨T, hT, hz, hw, -⟩ | ⟨T, hT, hz, i, -, hw⟩
    · have hT : T ∈ layerStrands x := by simpa [strands] using hT
      suffices segment ℝ T.1 T.2.1 ⊆ drawLayer x from ⟨this hz, this hw⟩
      intro u hu
      simp only [drawLayer, mem_union, mem_iUnion, exists_prop]
      obtain ⟨i, c, ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩⟩ := hT
      · exact .inl (.inl (.inl (.inl ⟨i, hs h, hu⟩)))
      · exact .inl (.inl (.inl (.inr ⟨i, hs h, hu⟩)))
      · exact .inl (.inl (.inr ⟨i, hs h, hu⟩))
      · exact .inl (.inr ⟨i, hs h, hu⟩)
    · obtain ⟨hv, hT⟩ : x.2.1 = .vertex T.2 ∧ T.1 = piecePoint x := by simpa [labels] using hT
      rw [hT] at hz
      subst hz
      refine ⟨.inr rfl, ?_⟩
      rcases hw with rfl | ⟨hi, hw⟩
      · exact .inr rfl
      · refine .inl (.inr (mem_iUnion₂.2 ⟨i, by simpa [hv, Piece.cod] using hi, ?_⟩))
        convert hw using 1
        simp [piecePoint, hv, Piece.dom, Piece.cod, legDirection]

/-- Labels are carried near all points of the plane. -/
theorem CarriesLabels.eventually_eq {ψ : ℂ ≃ₜ ℂ} (h : CarriesLabels ψ d d') (z : ℂ) :
    ∀ᶠ w in 𝓝 z, view d z w = view d' (ψ z) (ψ w) := by
  have key {z w : ℂ} (hz : z ∉ drawing d ∨ w ∉ drawing d) : view d z w = view d' (ψ z) (ψ w) := by
    have h₁ : view d z w = ∅ := eq_empty_of_forall_notMem fun a ha =>
      not_and_or.2 hz (mem_drawing_of_mem_view ha)
    have h₂ : view d' (ψ z) (ψ w) = ∅ := eq_empty_of_forall_notMem fun a ha => by
      have := mem_drawing_of_mem_view ha
      rw [← h.image_drawing, ψ.injective.mem_set_image, ψ.injective.mem_set_image] at this
      exact not_and_or.2 hz this
    rw [h₁, h₂]
  by_cases hz : z ∈ drawing d
  · filter_upwards [eventually_nhdsWithin_iff.1 (h.view_eq z hz)] with w hw
    by_cases hw' : w ∈ drawing d
    exacts [hw hw', key (.inr hw')]
  · exact .of_forall fun w => key (.inl hz)

/-- The labels of a layer are seen from its heights. -/
theorem im_of_mem_view {x : S.Layer} {z w : ℂ} {a : S.Colour ⊕ S.Vertex} (h : a ∈ view [x] z w) :
    -2 ≤ z.im ∧ -2 ≤ w.im := by
  have h' := mem_drawing_of_mem_view h
  simp only [drawing, List.foldl_cons, List.foldl_nil, image_empty, empty_union] at h'
  exact ⟨(im_mem_of_mem_drawLayer h'.1).1, (im_mem_of_mem_drawLayer h'.2).1⟩

/-- Labels are carried when the same layer is put on top. -/
theorem CarriesLabels.concat {ψ : ℂ ≃ₜ ℂ} (h : CarriesLabels ψ d d') (x : S.Layer) :
    CarriesLabels (((Homeomorph.addRight (2 * I)).trans ψ).trans (Homeomorph.subRight (2 * I)))
      (d ++ [x]) (d' ++ [x]) := by
  set ψ' := ((Homeomorph.addRight (2 * I)).trans ψ).trans (Homeomorph.subRight (2 * I))
  have hψ (z : ℂ) : ψ' z = ψ (z + 2 * I) - 2 * I := rfl
  have hfix (z : ℂ) (hz : -2 ≤ z.im) : ψ' z = z := by
    rw [hψ, h.fix _ (by simp; linarith), add_sub_cancel_right]
  have hlow (z : ℂ) : -2 ≤ (ψ' z).im → -2 ≤ z.im := fun hz => by
    rw [← ψ'.injective (hfix _ hz)]
    exact hz
  refine ⟨fun z hz => hfix z (by linarith), ?_, fun z hz => ?_⟩
  · rw [drawing_concat, drawing_concat, image_union]
    congr 1
    · rw [← h.image_drawing, image_image, image_image]
      simp [hψ]
    · exact (image_congr fun z hz => hfix z (im_mem_of_mem_drawLayer hz).1).trans (image_id' _)
  · have h₁ := (continuous_add_const (2 * I)).continuousAt.eventually (h.eventually_eq (z + 2 * I))
    filter_upwards [nhdsWithin_le_nhds h₁] with w hw
    rw [view_concat, view_concat, hw, hψ z, hψ w, sub_add_cancel, sub_add_cancel, ← hψ, ← hψ]
    congr 1
    by_cases h₂ : -2 ≤ z.im ∧ -2 ≤ w.im
    · rw [hfix z h₂.1, hfix w h₂.2]
    · have h₃ : view [x] z w = ∅ := eq_empty_of_forall_notMem fun a ha => h₂ (im_of_mem_view ha)
      have h₄ : view [x] (ψ' z) (ψ' w) = ∅ := eq_empty_of_forall_notMem fun a ha =>
        h₂ ((im_of_mem_view ha).imp (hlow z) (hlow w))
      rw [h₃, h₄]

/-- Labels are carried when the same layers are put on top. -/
theorem CarriesLabels.append {ψ : ℂ ≃ₜ ℂ} (h : CarriesLabels ψ d d') (e : List S.Layer) :
    ∃ ψ' : ℂ ≃ₜ ℂ, CarriesLabels ψ' (d ++ e) (d' ++ e) := by
  induction e using List.reverseRecOn with
  | nil => exact ⟨ψ, by simpa using h⟩
  | append_singleton e x ih =>
    obtain ⟨ψ', h'⟩ := ih
    rw [← List.append_assoc, ← List.append_assoc]
    exact ⟨_, h'.concat x⟩

/-- What one sees below the upper layers. -/
theorem view_append (d e : List S.Layer) {z w : ℂ} (hz : z.im < -(2 * e.length)) :
    view (d ++ e) z w = view d (z + 2 * e.length * I) (w + 2 * e.length * I) := by
  induction e using List.reverseRecOn generalizing z w with
  | nil => simp
  | append_singleton e x ih =>
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add, Nat.cast_add,
      Nat.cast_one] at hz ⊢
    have he : (0 : ℝ) ≤ e.length := Nat.cast_nonneg _
    rw [← List.append_assoc, view_concat, ih (by simp; linarith),
      eq_empty_of_forall_notMem (s := view [x] z w) fun a ha => by linarith [(im_of_mem_view ha).1],
      union_empty]
    congr 1 <;> ring

end Skein.PlanarWebSignature
