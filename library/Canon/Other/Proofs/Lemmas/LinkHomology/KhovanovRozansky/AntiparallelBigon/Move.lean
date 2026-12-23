import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.DegreeOne
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.Invariance
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.Shapes

/-!
# The second move for strands of opposite directions

The complexes of a bigon whose strands run opposite ways and of two arcs pulled apart differ by
no shift, for all markings and every positive `n`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open VirtualTangleDiagram

/-- The complexes of a bigon of opposite strands and of two arcs differ by no shift, for all
markings. -/
theorem IsShiftedComplex.bigonAt_of_antiparallel {n : ℕ} (hn : 0 < n) {p q : Bool} {s t : Fin 4}
    (h : IsBigonShape p q s t)
    (hanti : (VirtualTangleDiagram.bigonAt p q s t h).isInward 0 ≠
      (VirtualTangleDiagram.bigonAt p q s t h).isInward 1) :
    IsShiftedComplex n (VirtualTangleDiagram.bigonAt p q s t h)
      (arcsPair ((VirtualTangleDiagram.bigonAt p q s t h).isInward 0)
        ((VirtualTangleDiagram.bigonAt p q s t h).isInward 1)) := by
  refine IsShiftedComplex.bigonAt_of_normal (fun ρ => ?_) h hanti
  obtain rfl | h2 : n = 1 ∨ 2 ≤ n := by omega
  · exact IsShiftedComplex.bigon_one ρ
  · obtain ⟨l, rfl⟩ : ∃ l, n = l + 2 := ⟨n - 2, by omega⟩
    exact AntiparallelBigon.isShiftedComplex_bigon ρ l

end Canon.LinkHomology.KhovanovRozansky
