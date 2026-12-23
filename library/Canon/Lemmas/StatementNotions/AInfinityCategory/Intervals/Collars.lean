/-
Embeddings of the unit interval as collar maps.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.IntervalMaps

/-!
# Embeddings and collar maps

A collar map glues intervals on at the ends and maps the result back by a homeomorphism.  Every
embedding of the unit interval in itself is the restriction of such a homeomorphism.

## Main results

* `PLBlob.OneBall.exists_extension`: the homeomorphism.
-/

open CategoryTheory Set

namespace PLBlob.OneBall

/-- An embedding of the unit interval in itself extends to a homeomorphism from a larger interval to
the unit interval. -/
theorem exists_extension {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (f : unit ⟶ .mk hab) : ∃ (a' b' : ℝ) (ha' : a' ≤ 0) (hb' : 1 ≤ b')
      (s : mk (ha'.trans_lt (zero_lt_one.trans_le hb')) ⟶ unit), Restricts s f := by
  obtain ⟨a', ha', g, hg⟩ : ∃ (a' : ℝ) (ha' : a' ≤ 0)
      (g : mk (ha'.trans_lt zero_lt_one) ⟶ mk (ha.trans_lt hab)), Restricts g f := by
    obtain rfl | ha := ha.eq_or_lt
    · exact ⟨0, le_rfl, f, fun x y hxy => congrArg (fun y => (f.1 y : ℝ)) (Subtype.ext hxy)⟩
    · obtain ⟨e⟩ := nonempty_hom (mk (neg_one_lt_zero (R := ℝ))) (mk ha)
      obtain ⟨g, -, hg⟩ := exists_glue neg_one_lt_zero zero_lt_one ha hab e f
      exact ⟨-1, neg_one_lt_zero.le, g, hg⟩
  obtain rfl | hb := hb.eq_or_lt
  · exact ⟨a', 1, ha', le_rfl, g, hg⟩
  · obtain ⟨e⟩ := nonempty_hom (mk (one_lt_two (α := ℝ))) (mk hb)
    obtain ⟨s, hs, -⟩ := exists_glue (ha'.trans_lt zero_lt_one) one_lt_two (ha.trans_lt hab) hb g e
    exact ⟨a', 2, ha', one_le_two, s, hs.trans hg (Icc_subset_Icc_left ha')⟩

end PLBlob.OneBall
