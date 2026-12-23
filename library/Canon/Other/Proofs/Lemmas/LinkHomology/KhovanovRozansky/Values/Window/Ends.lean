import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Descending
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.Kinds
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Listing

/-!
# The ends of isotopy windows

At the first time of an isotopy window the tangle over the disc is one of descending arcs, so any
filling of it has a generator to itself.

## Main results

* `IsIsotopyWindow.hasGenerator`.
-/

noncomputable section

open Set

namespace Canon

open LinkHomology LinkHomology.KhovanovRozansky LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {m n : ℕ}

/-- Any filling of the disc of an isotopy window at its first time has a generator to itself. -/
theorem LinkCobordism.IsIsotopyWindow.hasGenerator {L : Link} {e : Fin m → PictureEnd}
    (h : T.IsIsotopyWindow c r a b) (hn : 0 < n) (hL : T.IsSliceAt a L)
    (hgen : T.IsGenericOver a univ) (F : L.HoleFilling (.disc c r) e) :
    HasGenerator n F.code F.code 0 := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 h.lt.le
  obtain ⟨k, ⟨A⟩⟩ := IsSteadilyDescendingOver.exists_descendingArcs
    h.descending_start hL h.radius_pos
    (fun p hp hpt => h.rim_transverse p hp (hpt.symm ▸ ha))
    (fun p hp q hq hpt => h.rim_injective p hp q hq (hpt.symm ▸ ha))
  exact hasGenerator_descendingArcs hn A (hL.isGeneric hgen) F.isTangleIn

end Canon

end
