import Canon.Bridge.Proofs.Diagram.TangleCode
import Canon.Lemmas.Tangle.PresentsUnique

/-!
# The undirected code of a tangle is unique

Two codes of the plane diagram of one tangle, read without directions, are the same undirected
diagram.
-/

namespace Published3.Links

variable {a b : ℕ}

/-- Two codes that differ by a relabelling are the same undirected diagram. -/
theorem isIso_toUnoriented_of_isoCarrying {P P' : TangleB.PD a b} {dir : P.toRaw.Dart → Bool}
    {dir' : P'.toRaw.Dart → Bool}
    (h : TangleB.RawPD.IsoCarrying P.toRaw P'.toRaw dir dir') :
    P.toUnoriented.IsIso P'.toUnoriented := by
  obtain ⟨hl, e, r, he, ho, -⟩ := h
  have key : ∀ (b b' : Bool) (r : ZMod 4),
      (∀ i : ZMod 4, (decide (i + r = 1 ∨ i + r = 3) == b') = (decide (i = 1 ∨ i = 3) == b)) →
        ∃ t : Bool, ∀ s : ZMod 4, s + (if t then 2 else 0) + (if b' then 0 else 1) =
          s + (if b then 0 else 1) + r := by decide
  choose t ht using fun c => key (P.oddOver c) (P'.oddOver (e c)) (r c) fun i => ho (c, i)
  have hφ : ∀ x, P'.placeMap (Sum.map (fun x : Fin P.numCrossings × Fin 4 =>
      (e x.1, x.2 + if t x.1 then 2 else 0)) id x) =
      TangleB.RawPD.dartMap (D := P.toRaw) (D' := P'.toRaw) e r (P.placeMap x) := by
    rintro (⟨c, s⟩ | i)
    · exact congrArg Sum.inl (Prod.ext rfl (ht c s))
    · rfl
  refine ⟨hl, e, t, fun x => P'.placeMap.injective ?_⟩
  refine (hφ _).trans (Eq.trans ?_ (P'.placeMap_edge_toUnoriented _).symm)
  refine (congrArg (TangleB.RawPD.dartMap (D := P.toRaw) (D' := P'.toRaw) e r)
    (P.placeMap_edge_toUnoriented x)).trans ((he _).symm.trans ?_)
  exact congrArg P'.edge (hφ x).symm

/-- Two codes of one tangle are the same undirected diagram. -/
theorem isIso_toUnoriented_of_presents {k l : ℕ} {T : TangleB k l} {P P' : TangleB.PD a b}
    {o : P.Orientation} {o' : P'.Orientation} (h : P.Presents o T) (h' : P'.Presents o' T) :
    P.toUnoriented.IsIso P'.toUnoriented :=
  isIso_toUnoriented_of_isoCarrying (TangleB.RawPD.Presents.isoCarrying (o := o.toRaw)
    (o' := o'.toRaw) h h')

end Published3.Links
