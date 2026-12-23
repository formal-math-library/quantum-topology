/-
The numbers of parallels at the crossings of a diagram, from the numbering of its code.
-/
import Canon.Lemmas.Diagram.CableComponents
import Canon.Lemmas.RefinedNotions.Satellite.CabledCode
import Canon.Lemmas.RefinedNotions.Satellite.CableLoops

/-!
# The cable of a diagram and the numbering of its code

The strands at a crossing of a framed link diagram have the names of the components of the code
through it, so the grid of the crossing in a cable has the sizes that the cable of the code has.

## Main results

* `RefinedNotions.getElem?_gridSizes`: the grids, from the names of the strands.
* `RefinedNotions.gridSizes_eq_strandMult`: **the grids, from the numbering of the code**.
* `RefinedNotions.iso_cable_numbered`: **the code of the cable** is the cable of the code.
-/

open Diagram Diagram.Layered FoamCat BarNatan

namespace RefinedNotions

variable {r : ℕ}

/-- The grids of a cable, from the names of the strands at the crossings. -/
theorem getElem?_gridSizes (m : Option (Fin r) → ℕ) : ∀ {ls : List (TangleLayer r)} {n : ℕ}
    {u v : List (TangleStrand r)} (_ : u.length = n)
    (_ : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim u ls v)
    {hf : Fits n (ls.map PlanarPiece.ofLayer)}
    {φ : Fin (wordCrossings (ls.map PlanarPiece.ofLayer)) → Fin 4 → Option (Fin r)},
    IsWordLabelling (lineName u ls) n (ls.map PlanarPiece.ofLayer) hf φ →
      ∀ c : Fin (wordCrossings (ls.map PlanarPiece.ofLayer)),
        (gridSizes m ls)[(c : ℕ)]? = some (m (φ c 0), m (φ c 1))
  | [], _, _, _, _, _, _, _, _, c => c.elim0
  | l :: ls, n, _, v, hn, ⟨hu, h⟩, hf, φ, hφ, c => by
    subst hu
    have hlen := (gridSizes_singleton m l).1
    rw [gridSizes_cons]
    refine Fin.addCases (fun q => ?_) (fun q => ?_) c
    · have h0 := hφ.1
      rw [List.length_map] at h0
      have h3 : lineName (l.dom TangleStrand.reverse PEmpty.elim) (l :: ls) (ls.length + 1) =
          rowName (l.dom TangleStrand.reverse PEmpty.elim) := by
        rw [lineName, List.length_cons, Nat.sub_self]
        rfl
      rw [h3] at h0
      obtain ⟨p, g, q'⟩ := l
      rcases g with f | x | x | ⟨x, y, o⟩
      · exact f.elim
      · exact q.elim0
      · exact q.elim0
      · obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) q 0
        have h1 := ((isConstant_crossingArcs_iff _ _ _ _).1 h0).2.2
        have hx := rowName_pair p q' x y
        rw [List.getElem?_append_left (by rw [hlen]; exact Nat.one_pos)]
        refine congrArg some (Prod.ext (congrArg m ?_) (congrArg m ?_))
        · exact ((h1 0).trans hx.2.1).symm
        · exact ((h1 1).trans hx.2.2.1).symm
    · have ih := getElem?_gridSizes m ((length_cod l).trans (congrArg _ hn)) h
        (hφ.2.congr fun j hj => (lineName_cons _ l ls (hj.trans_eq (List.length_map _))).symm) q
      rw [List.getElem?_append_right (by rw [hlen]; exact Nat.le_add_right _ _), hlen]
      exact (congrArg (fun k => (gridSizes m ls)[k]?) (Nat.add_sub_cancel_left _ _)).trans ih

/-- **The grids of a cable, from the numbering of the code of the diagram.** -/
theorem gridSizes_eq_strandMult (T : FramedTangle r [] [])
    {hf : Fits 0 (T.layers.map PlanarPiece.ofLayer)}
    {hw : wordAfter 0 (T.layers.map PlanarPiece.ofLayer) = 0}
    {e : (wordCode _ hf hw).Component ≃ Fin r}
    (he : IsWordLabelling (lineName [] T.layers) 0 _ hf
      (fun c d => some (e ((wordCode _ hf hw).componentOf (c, d))))) (m : Fin r → ℕ)
    (c : (wordCode _ hf hw).Crossing) :
    (gridSizes (cableBase m) T.layers)[(c : ℕ)]? =
      some ((wordCode _ hf hw).strandMult (fun a => m (e a)) (c, 0),
        (wordCode _ hf hw).strandMult (fun a => m (e a)) (c, 1)) := by
  have hT : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim [] T.layers [] := T.isPath
  exact getElem?_gridSizes (cableBase m) (n := 0) rfl hT he c

/-- **The code of the cable of a diagram** is the cable of its code, with the numbers of parallels
of the names. -/
theorem iso_cable_numbered (T : FramedTangle r [] [])
    {hf : Fits 0 (T.layers.map PlanarPiece.ofLayer)}
    {hw : wordAfter 0 (T.layers.map PlanarPiece.ofLayer) = 0}
    {e : (wordCode _ hf hw).Component ≃ Fin r}
    (he : IsWordLabelling (lineName [] T.layers) 0 _ hf
      (fun c d => some (e ((wordCode _ hf hw).componentOf (c, d))))) (m : Fin r → ℕ)
    {w : List PlanarPiece} {hf' : Fits 0 w} {hw' : wordAfter 0 w = 0}
    (h : w = cabledWord (cableBase m) T.layers) :
    ((wordCode _ hf hw).cable fun a => m (e a)).Iso (wordCode w hf' hw') := by
  subst h
  have hi := iso_cable_cabledWord (cableBase m) T.isPath hf hw hf' hw'
    (gridSizes_eq_strandMult T he m)
  have h1 := hi.numComponents_eq
  rw [PD.numComponents_cable, e.sum_comp m, ← numComponentsB_cabledWord T m hf' hw'] at h1
  have h2 : (wordCode (cabledWord (cableBase m) T.layers) hf' hw').loops =
      ((wordCode _ hf hw).cable fun a => m (e a)).loops := Nat.add_left_cancel h1
  rwa [← h2] at hi

end RefinedNotions
