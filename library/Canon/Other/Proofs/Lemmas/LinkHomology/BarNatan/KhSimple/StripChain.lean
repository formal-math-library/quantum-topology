import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.RadialStrips
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.TrivialPairs

/-!
# Generators along chains of strips

A generator of a characteristic of two codes gives one of the codes reached from them by one list
of strips with a crossing each: the step of Bar-Natan's Lemmas 8.7 to 8.9 from crossingless codes
to straightened trivial tangles.

## Main results

* `Canon.VirtualTangleDiagram.HasGenerator.stripChain`
-/

noncomputable section

namespace Canon.VirtualTangleDiagram

variable {m : ℕ}

/-- A strip with one crossing in a block is cancellable. -/
theorem IsBlockStrip.isCancellableStrip {B : VirtualTangleDiagram (m + m)} (h : B.IsBlockStrip) :
    B.IsCancellableStrip := by
  obtain ⟨a, ha, r, p, u, hb, rfl⟩ := h
  exact isCancellableStrip_blockCrossing ha r p hb

/-- One list of strips with a crossing each, attached to both codes, keeps a generator of a
characteristic. -/
theorem HasGenerator.stripChain {D D' E E' : VirtualTangleDiagram m}
    {Bs : List (VirtualTangleDiagram (m + m))} {χ : ℤ} (h : D.HasGenerator D' χ)
    (hBs : ∀ B ∈ Bs, B.IsBlockStrip) (hE : IsStripChain D Bs E) (hE' : IsStripChain D' Bs E') :
    E.HasGenerator E' χ := by
  induction hE generalizing D' with
  | nil e => cases hE' with | nil e' => exact h.of_isIso e e'
  | cons hs _ _ ih =>
    cases hE' with
    | cons hs' _ hc' =>
      exact ih (h.stripStep (hBs _ List.mem_cons_self).isCancellableStrip hs hs')
        (fun B hB => hBs B (List.mem_cons_of_mem _ hB)) hc'

end Canon.VirtualTangleDiagram

end
