import Canon.Lemmas.SatakeTheory.Existence.KeptColours
import Canon.Lemmas.SatakeTheory.Existence.RepresentationSpaces.Lifts

/-!
# Representations over operators that keep colours

An operator that forgets positions and keeps the colours of the others keeps their labels, so the
spaces of representations lift backwards along the maps of operations before and after which
operators keep colours.

## Main results

* `SatakeTheory.KeepsColours.keepsLabelsAt`
-/

universe w

open LanglandsStatement

namespace SatakeTheory

/-- **An operator that keeps colours keeps their labels.** -/
theorem KeepsColours.keepsLabelsAt {Y Z : FactorisationOperad.{w + 1}} {f : Y ⟶ Z}
    (hf : KeepsColours f) {a : Fin Y.index.card} {b : Fin Z.index.card} (h : f.index a = some b) :
    KeepsLabelsAt f h where
  bijective := hf.bijective_label h
  cluster _ _ := hf.cluster h
  isHecke hb := by
    obtain ⟨a', h', -, ha', -⟩ := f.exists_eq_label b hb 0
    rwa [hf.eq_of_index h h']

end SatakeTheory
