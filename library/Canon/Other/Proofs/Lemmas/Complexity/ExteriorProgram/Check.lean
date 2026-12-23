import Canon.Other.Proofs.Lemmas.Complexity.NormalDisc.Check
import Canon.Other.Proofs.Lemmas.Complexity.Program.Offsets
import Canon.Other.Proofs.Lemmas.Complexity.Program.Table
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.Basic

/-!
# The grid exterior of a listed polygon, by programs

From a lattice polygon, given as a list, and a bound on its coordinates in unary, the Kuhn
tetrahedra of the cells of the box off the tube and the rims of the middle squares of the steps
are listed in polynomial time.

## Main definitions

* `Canon.Complexity.ExteriorList.tets`, `Canon.Complexity.ExteriorList.meridians`.

## Main results

* `Canon.Complexity.IsPolyTimeFun.exteriorTets`, `exteriorMeridians`.
-/

namespace Canon.Complexity.ExteriorList

open NormalDisc

/-- Grid points have the code of their coordinates; the shortcut keeps the instance search small. -/
instance : BitCoded GridPoint := inferInstance

/-- An integer triple as a point of the grid. -/
def toPoint (v : ℤ × ℤ × ℤ) : GridPoint := _root_.toLex (v.1, _root_.toLex (v.2.1, v.2.2))

variable (L : List (ℤ × ℤ × ℤ)) (M : ℕ)

/-- The points of the polygon, repeated periodically. -/
def pointAt (k : ℕ) : ℤ × ℤ × ℤ := (L[k % L.length]?).getD (0, 0, 0)

/-- The cells of the tube, one by one. -/
def cellAt (k : ℕ) : ℤ × ℤ × ℤ :=
  (3 * (pointAt L (k / 3)).1 +
      ((k % 3 : ℕ) : ℤ) * ((pointAt L (k / 3 + 1)).1 - (pointAt L (k / 3)).1),
    3 * (pointAt L (k / 3)).2.1 +
      ((k % 3 : ℕ) : ℤ) * ((pointAt L (k / 3 + 1)).2.1 - (pointAt L (k / 3)).2.1),
    3 * (pointAt L (k / 3)).2.2 +
      ((k % 3 : ℕ) : ℤ) * ((pointAt L (k / 3 + 1)).2.2 - (pointAt L (k / 3)).2.2))

/-- The tube. -/
def tube : List (ℤ × ℤ × ℤ) := (List.range (3 * L.length)).map (cellAt L)

/-- The radius, searched below a bound. -/
def radiusBelow : ℕ :=
  ((List.range M).filter fun m : ℕ => L.any fun v =>
    decide ((m : ℤ) < |v.1|) || decide ((m : ℤ) < |v.2.1|) || decide ((m : ℤ) < |v.2.2|)).length

/-- The coordinates of the cells of the box. -/
def interval : List ℤ :=
  (List.range (6 * radiusBelow L M + 5)).map fun m : ℕ =>
    (m : ℤ) - ((3 * radiusBelow L M + 2 : ℕ) : ℤ)

/-- The cells of the box. -/
def box : List (ℤ × ℤ × ℤ) :=
  (interval L M).flatMap fun x => (interval L M).flatMap fun y =>
    (interval L M).map fun z => (x, y, z)

/-- The cells of the box off the tube. -/
def outside : List (ℤ × ℤ × ℤ) :=
  (box L M).filter fun c => !(tube L).any fun t => decide (t = c)

/-- The corner of a cell with some coordinates raised by one. -/
def raise (c : ℤ × ℤ × ℤ) (a b d : ℕ) : GridPoint := toPoint (c.1 + a, c.2.1 + b, c.2.2 + d)

/-- The six Kuhn tetrahedra of a cell. -/
def kuhnTets (c : ℤ × ℤ × ℤ) : List (Tet GridPoint) :=
  [(raise c 0 0 0, raise c 1 0 0, raise c 1 1 0, raise c 1 1 1),
    (raise c 0 0 0, raise c 1 0 0, raise c 1 0 1, raise c 1 1 1),
    (raise c 0 0 0, raise c 0 1 0, raise c 1 1 0, raise c 1 1 1),
    (raise c 0 0 0, raise c 0 1 0, raise c 0 1 1, raise c 1 1 1),
    (raise c 0 0 0, raise c 0 0 1, raise c 1 0 1, raise c 1 1 1),
    (raise c 0 0 0, raise c 0 0 1, raise c 0 1 1, raise c 1 1 1)]

/-- The tetrahedra of the exterior. -/
def tets : List (Tet GridPoint) := (outside L M).flatMap kuhnTets

/-- The smaller of two integers. -/
def least (x y : ℤ) : ℤ := bif decide (x < y) then x else y

/-- The lower cell of the middle square of a step. -/
def middleCell (k : ℕ) : ℤ × ℤ × ℤ :=
  (least (cellAt L (3 * k + 1)).1 (cellAt L (3 * k + 2)).1,
    least (cellAt L (3 * k + 1)).2.1 (cellAt L (3 * k + 2)).2.1,
    least (cellAt L (3 * k + 1)).2.2 (cellAt L (3 * k + 2)).2.2)

/-- The rim of the middle square of a step. -/
def meridian (k : ℕ) : List (List GridPoint) :=
  bif !decide ((pointAt L (k + 1)).1 = (pointAt L k).1) then
    [[raise (middleCell L k) 1 0 0, raise (middleCell L k) 1 1 0],
      [raise (middleCell L k) 1 0 0, raise (middleCell L k) 1 0 1],
      [raise (middleCell L k) 1 1 0, raise (middleCell L k) 1 1 1],
      [raise (middleCell L k) 1 0 1, raise (middleCell L k) 1 1 1]]
  else bif !decide ((pointAt L (k + 1)).2.1 = (pointAt L k).2.1) then
    [[raise (middleCell L k) 0 1 0, raise (middleCell L k) 1 1 0],
      [raise (middleCell L k) 0 1 0, raise (middleCell L k) 0 1 1],
      [raise (middleCell L k) 1 1 0, raise (middleCell L k) 1 1 1],
      [raise (middleCell L k) 0 1 1, raise (middleCell L k) 1 1 1]]
  else
    [[raise (middleCell L k) 0 0 1, raise (middleCell L k) 1 0 1],
      [raise (middleCell L k) 0 0 1, raise (middleCell L k) 0 1 1],
      [raise (middleCell L k) 1 0 1, raise (middleCell L k) 1 1 1],
      [raise (middleCell L k) 0 1 1, raise (middleCell L k) 1 1 1]]

/-- The meridians, one for each step. -/
def meridians : List (List (List GridPoint)) := (List.range L.length).map (meridian L)

end Canon.Complexity.ExteriorList

namespace Canon.Complexity.IsPolyTimeFun

open ExteriorList

variable {W : Type} [BitCoded W] {L : W → List (ℤ × ℤ × ℤ)} {M k : W → ℕ} {c : W → ℤ × ℤ × ℤ}

theorem exteriorToPoint (hc : IsPolyTimeFun c) : IsPolyTimeFun fun w => toPoint (c w) :=
  (hc.fst.pair hc.snd.toLex).toLex

theorem exteriorPointAt (hL : IsPolyTimeFun L) (hk : IsPolyTimeFun k) :
    IsPolyTimeFun fun w => pointAt (L w) (k w) :=
  (hL.getElem? (hk.mod hL.listLength)).getD (const (0, 0, 0))

theorem exteriorCellAt (hL : IsPolyTimeFun L) (hk : IsPolyTimeFun k) :
    IsPolyTimeFun fun w => cellAt (L w) (k w) :=
  have hq : IsPolyTimeFun fun w => k w / 3 := ProgramComputableOn.unaryDiv hk (const 3)
  have hp := exteriorPointAt hL hq
  have hn := exteriorPointAt hL hq.succ
  have hr := (hk.mod (const 3)).intCast
  (((const (3 : ℤ)).intMul hp.fst).intAdd (hr.intMul (hn.fst.intSub hp.fst))).pair
    ((((const (3 : ℤ)).intMul hp.snd.fst).intAdd (hr.intMul (hn.snd.fst.intSub hp.snd.fst))).pair
      (((const (3 : ℤ)).intMul hp.snd.snd).intAdd (hr.intMul (hn.snd.snd.intSub hp.snd.snd))))

theorem exteriorTube (hL : IsPolyTimeFun L) : IsPolyTimeFun fun w => tube (L w) :=
  map (g := fun w (k : ℕ) => cellAt (L w) k) ((const 3).mul hL.listLength).listRange
    (exteriorCellAt (hL.comp id.fst) id.snd)

theorem exteriorRadiusBelow (hL : IsPolyTimeFun L) (hM : IsPolyTimeFun M) :
    IsPolyTimeFun fun w => radiusBelow (L w) (M w) :=
  (hM.listRange.filter (p := fun w (m : ℕ) => (L w).any fun v =>
      decide ((m : ℤ) < |v.1|) || decide ((m : ℤ) < |v.2.1|) || decide ((m : ℤ) < |v.2.2|))
    (any (p := fun (q : W × ℕ) (v : ℤ × ℤ × ℤ) => decide ((q.2 : ℤ) < |v.1|) ||
        decide ((q.2 : ℤ) < |v.2.1|) || decide ((q.2 : ℤ) < |v.2.2|)) (hL.comp id.fst)
      (((id.fst.snd.intCast.intLT id.snd.fst.intAbs).or
        (id.fst.snd.intCast.intLT id.snd.snd.fst.intAbs)).or
        (id.fst.snd.intCast.intLT id.snd.snd.snd.intAbs)))).listLength

theorem exteriorInterval (hL : IsPolyTimeFun L) (hM : IsPolyTimeFun M) :
    IsPolyTimeFun fun w => interval (L w) (M w) :=
  have hR := exteriorRadiusBelow hL hM
  map (g := fun w (m : ℕ) => (m : ℤ) - ((3 * radiusBelow (L w) (M w) + 2 : ℕ) : ℤ))
    (((const 6).mul hR).add (const 5)).listRange
    (id.snd.intCast.intSub ((((const 3).mul hR).add (const 2)).comp id.fst).intCast)

theorem exteriorBox (hL : IsPolyTimeFun L) (hM : IsPolyTimeFun M) :
    IsPolyTimeFun fun w => box (L w) (M w) := by
  have hI := exteriorInterval hL hM
  refine flatMap (g := fun w (x : ℤ) => (interval (L w) (M w)).flatMap fun y =>
    (interval (L w) (M w)).map fun z => (x, y, z)) hI ?_
  refine flatMap (g := fun (p : W × ℤ) (y : ℤ) =>
    (interval (L p.1) (M p.1)).map fun z => (p.2, y, z)) (hI.comp id.fst) ?_
  exact map (g := fun (p : (W × ℤ) × ℤ) (z : ℤ) => (p.1.2, p.2, z)) (hI.comp id.fst.fst)
    (id.fst.fst.snd.pair (id.fst.snd.pair id.snd))

theorem exteriorOutside (hL : IsPolyTimeFun L) (hM : IsPolyTimeFun M) :
    IsPolyTimeFun fun w => outside (L w) (M w) :=
  (exteriorBox hL hM).filter (p := fun w c => !(tube (L w)).any fun t => decide (t = c))
    (any (p := fun (q : W × ℤ × ℤ × ℤ) t => decide (t = q.2)) (exteriorTube (hL.comp id.fst))
      (id.snd.beq id.fst.snd)).not

theorem exteriorRaise (hc : IsPolyTimeFun c) (a b d : ℕ) :
    IsPolyTimeFun fun w => raise (c w) a b d :=
  exteriorToPoint ((hc.fst.intAdd (const (a : ℤ))).pair
    ((hc.snd.fst.intAdd (const (b : ℤ))).pair (hc.snd.snd.intAdd (const (d : ℤ)))))

theorem exteriorKuhnTets (hc : IsPolyTimeFun c) : IsPolyTimeFun fun w => kuhnTets (c w) :=
  have r := exteriorRaise hc
  ((r 0 0 0).pair ((r 1 0 0).pair ((r 1 1 0).pair (r 1 1 1)))).cons
  (((r 0 0 0).pair ((r 1 0 0).pair ((r 1 0 1).pair (r 1 1 1)))).cons
  (((r 0 0 0).pair ((r 0 1 0).pair ((r 1 1 0).pair (r 1 1 1)))).cons
  (((r 0 0 0).pair ((r 0 1 0).pair ((r 0 1 1).pair (r 1 1 1)))).cons
  (((r 0 0 0).pair ((r 0 0 1).pair ((r 1 0 1).pair (r 1 1 1)))).cons
  (((r 0 0 0).pair ((r 0 0 1).pair ((r 0 1 1).pair (r 1 1 1)))).cons (const []))))))

/-- The tetrahedra of the exterior. -/
theorem exteriorTets (hL : IsPolyTimeFun L) (hM : IsPolyTimeFun M) :
    IsPolyTimeFun fun w => ExteriorList.tets (L w) (M w) :=
  flatMap (g := fun (_ : W) c => kuhnTets c) (exteriorOutside hL hM) (exteriorKuhnTets id.snd)

theorem exteriorLeast {x y : W → ℤ} (hx : IsPolyTimeFun x) (hy : IsPolyTimeFun y) :
    IsPolyTimeFun fun w => least (x w) (y w) :=
  (hx.intLT hy).bite hx hy

theorem exteriorMeridian (hL : IsPolyTimeFun L) (hk : IsPolyTimeFun k) :
    IsPolyTimeFun fun w => meridian (L w) (k w) :=
  have hp := exteriorPointAt hL hk
  have hn := exteriorPointAt hL hk.succ
  have ha := exteriorCellAt hL (((const 3).mul hk).add (const 1))
  have hb := exteriorCellAt hL (((const 3).mul hk).add (const 2))
  have hc : IsPolyTimeFun fun w => middleCell (L w) (k w) :=
    (exteriorLeast ha.fst hb.fst).pair
      ((exteriorLeast ha.snd.fst hb.snd.fst).pair (exteriorLeast ha.snd.snd hb.snd.snd))
  have r := exteriorRaise hc
  have pair2 {f g : W → GridPoint} (hf : IsPolyTimeFun f) (hg : IsPolyTimeFun g) :
      IsPolyTimeFun fun w => [f w, g w] := hf.cons (hg.cons (const []))
  (hn.fst.beq hp.fst).not.bite
    ((pair2 (r 1 0 0) (r 1 1 0)).cons ((pair2 (r 1 0 0) (r 1 0 1)).cons
      ((pair2 (r 1 1 0) (r 1 1 1)).cons ((pair2 (r 1 0 1) (r 1 1 1)).cons (const [])))))
    ((hn.snd.fst.beq hp.snd.fst).not.bite
      ((pair2 (r 0 1 0) (r 1 1 0)).cons ((pair2 (r 0 1 0) (r 0 1 1)).cons
        ((pair2 (r 1 1 0) (r 1 1 1)).cons ((pair2 (r 0 1 1) (r 1 1 1)).cons (const [])))))
      ((pair2 (r 0 0 1) (r 1 0 1)).cons ((pair2 (r 0 0 1) (r 0 1 1)).cons
        ((pair2 (r 1 0 1) (r 1 1 1)).cons ((pair2 (r 0 1 1) (r 1 1 1)).cons (const []))))))

/-- The meridians of the exterior. -/
theorem exteriorMeridians (hL : IsPolyTimeFun L) :
    IsPolyTimeFun fun w => ExteriorList.meridians (L w) :=
  map (g := fun w (k : ℕ) => meridian (L w) k) hL.listLength.listRange
    (exteriorMeridian (hL.comp id.fst) id.snd)

end Canon.Complexity.IsPolyTimeFun
