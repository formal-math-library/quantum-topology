import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Assembly
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Class.Basic

/-!
# Good words of a setting with one lower handlebody have one class

For a layered setting, two good words which carry the lower system to systems joined by neutral
steps may replace one another at the start of every good word without changing the Kirby class of
the layered link.

## Main results

* `LayeredSetting.equivalent_append_of_reflTransGen`
-/

noncomputable section

open Set Function Relation
open scoped Manifold ContDiff

namespace Canon.LayeredSetting

open SignedBand (Positive)

variable {g : ℕ} (s : LayeredSetting g)

/-- Good words with one lower handlebody are equivalent at the start of every good word, from the
moves of layered links and the lower system. -/
theorem equivalent_append_of_reflTransGen
    (hm : s.collar.HasTwistMoves s.surface.orientation)
    (hx₀ : s.collar.IsLowerSystem s.low)
    {l l' v : List (SignedBand s.surface.carrier)} (hl : s.IsGoodWord l) (hl' : s.IsGoodWord l')
    (hv : s.IsGoodWord v)
    (h : ReflTransGen CutVertex.IsNeutralStep (s.low.map (TwistWord.toDiffeomorph l))
      (s.low.map (TwistWord.toDiffeomorph l'))) :
    s.collar.Equivalent (l ++ v) (l' ++ v) := by
  have := s.connectedSpace
  lift l to List (Positive s.surface.orientation) using fun b hb => (hl b hb).1
  lift l' to List (Positive s.surface.orientation) using fun b hb => (hl' b hb).1
  lift v to List (Positive s.surface.orientation) using fun b hb => (hv b hb).1
  rw [← List.map_append, ← List.map_append]
  exact hm.lowerEquivalent_word_iff.1 (CutVertex.lowerEquivalent_of_reflTransGen (hm := hm) hx₀
    (fun b hb => (hl _ (List.mem_map_of_mem hb)).2)
    (fun b hb => (hl' _ (List.mem_map_of_mem hb)).2) h) v

end Canon.LayeredSetting
