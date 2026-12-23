import Canon.Other.Proofs.Lemmas.Complexity.ClassCount
import Canon.Other.Proofs.Lemmas.Complexity.Program.Binary
import Canon.Other.Proofs.Lemmas.Complexity.Program.Offsets
import Canon.Other.Proofs.Lemmas.Complexity.Program.Table

/-!
# Layouts by tables

A slot is a number, four times its crossing plus its place. From the table of partners of a code
and four tables, of columns, first places, births and caps, whether they make a valid layout and
the points of its lattice polygon are computed in polynomial time.

## Main definitions

* `Canon.Complexity.LayoutTable.isValid`, `Canon.Complexity.LayoutTable.polygon`.

## Main results

* `Canon.Complexity.IsPolyTimeFun.layoutIsValid`, `layoutPolygon`.
-/

namespace Canon.Complexity

/-- Columns, first places, births and caps. -/
abbrev LayoutTable : Type := List ℕ × List ℕ × List ℕ × List ℕ

namespace LayoutTable

/-- An entry of a table. -/
def entryAt (l : List ℕ) (j : ℕ) : ℕ := (l[j]?).getD 0

/-- The number of crossings, the table of partners and a layout. -/
abbrev Input : Type := ℕ × List ℕ × LayoutTable

variable (d : Input)

/-- The partner of a slot. -/
def partner (j : ℕ) : ℕ := entryAt d.2.1 j

/-- The column of a slot. -/
def column (j : ℕ) : ℕ := entryAt d.2.2.1 j

/-- The first place at a crossing. -/
def firstPlace (c : ℕ) : ℕ := entryAt d.2.2.2.1 c % 4

/-- The row of birth of a crossing. -/
def birth (c : ℕ) : ℕ := entryAt d.2.2.2.2.1 c

/-- The row of the cap of a slot. -/
def cap (j : ℕ) : ℕ := entryAt d.2.2.2.2.2 j

/-- The slot that is `s` places after the first one at a crossing. -/
def slotFrom (c s : ℕ) : ℕ := (firstPlace d c + s) % 4 + 4 * c

/-- The column of `z` lies strictly between those of `x` and `y`. -/
def isBetween (x y z : ℕ) : Bool :=
  (decide (column d x < column d z) && decide (column d z < column d y)) ||
    (decide (column d y < column d z) && decide (column d z < column d x))

/-- The row `t` meets the edge of `z`. -/
def standsIn (z t : ℕ) : Bool := !decide (t < birth d (z / 4)) && !decide (cap d z < t)

/-- The test of a layout. -/
def isValid : Bool :=
  (List.range (4 * d.1)).all (fun x =>
    decide (column d x < 4 * d.1) && decide (cap d x < 5 * d.1) &&
      decide (birth d (x / 4) < cap d x) && decide (cap d (partner d x) = cap d x) &&
      (List.range (4 * d.1)).all fun z =>
        (!decide (column d x = column d z) || decide (x = z)) &&
          !(isBetween d x (partner d x) z && standsIn d z (cap d x))) &&
    (List.range d.1).all fun c =>
      decide (column d (slotFrom d c 0) < column d (slotFrom d c 3)) &&
        decide (column d (slotFrom d c 3) < column d (slotFrom d c 2)) &&
        decide (column d (slotFrom d c 2) < column d (slotFrom d c 1)) &&
        (List.range (4 * d.1)).all fun z => decide (z / 4 = c) ||
          !(isBetween d (slotFrom d c 0) (slotFrom d c 1) z && standsIn d z (birth d c))

/-- The slot opposite to a slot. -/
def opposite (x : ℕ) : ℕ := (x % 4 + 2) % 4 + 4 * (x / 4)

/-- The slot by which the knot enters the `i`-th crossing from slot `0`. -/
def visit (i : ℕ) : ℕ := (fun y => partner d (opposite y))^[i] 0

/-- The abscissa of a slot. -/
def abscissa (x : ℕ) : ℤ := (4 * column d x : ℕ)

/-- The height of the cap of a slot. -/
def top (x : ℕ) : ℤ := (4 * cap d x : ℕ)

/-- The height of the bottom of the piece through a slot. -/
def bottom (x : ℕ) : ℤ :=
  bif decide (x % 4 = firstPlace d (x / 4)) || decide (x % 4 = (firstPlace d (x / 4) + 2) % 4)
  then (4 * birth d (x / 4) : ℕ) else ((4 * birth d (x / 4) : ℕ) : ℤ) - 2

/-- The corners of a passage in the plane. -/
def passageCorner (x r : ℕ) : ℤ × ℤ :=
  bif decide (r = 0) then (abscissa d x, top d x)
  else bif decide (r = 1) then (abscissa d x, bottom d x)
  else bif decide (r = 2) then (abscissa d (opposite x), bottom d x)
  else bif decide (r = 3) then (abscissa d (opposite x), top d (opposite x))
  else (abscissa d (partner d (opposite x)), top d (opposite x))

/-- The point of the plane at which a crossing is drawn. -/
def crossingPoint (c : ℕ) : ℤ × ℤ := (abscissa d (slotFrom d c 3), (4 * birth d c : ℕ))

/-- Which straight piece of a passage runs through the crossing. -/
def crossingSide (x : ℕ) : ℕ :=
  bif decide (x % 4 = (firstPlace d (x / 4) + 3) % 4) then 0
  else bif decide (x % 4 = (firstPlace d (x / 4) + 1) % 4) then 2 else 1

/-- The sign of an integer, by two comparisons. -/
def signOf (z : ℤ) : ℤ := bif decide (0 < z) then 1 else bif decide (z < 0) then -1 else 0

/-- The unit vector along the piece through the crossing. -/
def direction (x : ℕ) : ℤ × ℤ :=
  (signOf ((passageCorner d x (crossingSide d x + 1)).1 -
      (passageCorner d x (crossingSide d x)).1),
    signOf ((passageCorner d x (crossingSide d x + 1)).2 -
      (passageCorner d x (crossingSide d x)).2))

/-- The height over the crossing. -/
def height (x : ℕ) : ℤ := bif decide (x % 4 % 2 = 1) then 1 else -1

/-- The point one unit before a crossing on a passage, at a height. -/
def entryPoint (x : ℕ) (h : ℤ) : ℤ × ℤ × ℤ :=
  ((crossingPoint d (x / 4)).1 - (direction d x).1,
    (crossingPoint d (x / 4)).2 - (direction d x).2, h)

/-- The point one unit after a crossing on a passage, at a height. -/
def exitPoint (x : ℕ) (h : ℤ) : ℤ × ℤ × ℤ :=
  ((crossingPoint d (x / 4)).1 + (direction d x).1,
    (crossingPoint d (x / 4)).2 + (direction d x).2, h)

/-- The eight corners of a passage in space. -/
def passageVertex (x r : ℕ) : ℤ × ℤ × ℤ :=
  bif !decide (crossingSide d x < r) then
    ((passageCorner d x r).1, (passageCorner d x r).2, 0)
  else bif decide (r = crossingSide d x + 1) then entryPoint d x 0
  else bif decide (r = crossingSide d x + 2) then entryPoint d x (height x)
  else bif decide (r = crossingSide d x + 3) then exitPoint d x (height x)
  else bif decide (r = crossingSide d x + 4) then exitPoint d x 0
  else ((passageCorner d x (r - 4)).1, (passageCorner d x (r - 4)).2, 0)

/-- The corners of the polygon. -/
def corner (k : ℕ) : ℤ × ℤ × ℤ := passageVertex d (visit d (k / 8)) (k % 8)

/-- A number above the lengths of the segments and the sizes of the coordinates. -/
def span : ℕ := 16 * (d.2.2.1.sum + d.2.2.2.2.1.sum + d.2.2.2.2.2.sum) + 16

/-- The length of a straight run, as an integer. -/
def runLength (a b : ℤ × ℤ × ℤ) : ℤ := |b.1 - a.1| + |b.2.1 - a.2.1| + |b.2.2 - a.2.2|

/-- The integer points of a straight run, without its last point. -/
def segment (a b : ℤ × ℤ × ℤ) : List (ℤ × ℤ × ℤ) :=
  ((List.range (2 * span d)).filter fun l : ℕ => decide ((l : ℤ) < runLength a b)).map fun l : ℕ =>
    (a.1 + (l : ℤ) * signOf (b.1 - a.1), a.2.1 + (l : ℤ) * signOf (b.2.1 - a.2.1),
      a.2.2 + (l : ℤ) * signOf (b.2.2 - a.2.2))

/-- The lattice polygon. -/
def polygon : List (ℤ × ℤ × ℤ) :=
  (List.range (16 * d.1)).flatMap fun k => segment d (corner d k) (corner d (k + 1))

end LayoutTable

namespace IsPolyTimeFun

open LayoutTable

variable {W : Type} [BitCoded W] {D : W → Input} {x r c : W → ℕ}

/-- A quotient of numbers. -/
theorem natDiv {f g : W → ℕ} (hf : IsPolyTimeFun f) (hg : IsPolyTimeFun g) :
    IsPolyTimeFun fun a => f a / g a :=
  ProgramComputableOn.unaryDiv hf hg

theorem layoutEntryAt {l : W → List ℕ} (hl : IsPolyTimeFun l) (hx : IsPolyTimeFun x) :
    IsPolyTimeFun fun w => entryAt (l w) (x w) :=
  (hl.getElem? hx).getD (const 0)

theorem layoutPartner (hD : IsPolyTimeFun D) (hx : IsPolyTimeFun x) :
    IsPolyTimeFun fun w => partner (D w) (x w) :=
  layoutEntryAt hD.snd.fst hx

theorem layoutColumn (hD : IsPolyTimeFun D) (hx : IsPolyTimeFun x) :
    IsPolyTimeFun fun w => column (D w) (x w) :=
  layoutEntryAt hD.snd.snd.fst hx

theorem layoutFirstPlace (hD : IsPolyTimeFun D) (hc : IsPolyTimeFun c) :
    IsPolyTimeFun fun w => firstPlace (D w) (c w) :=
  (layoutEntryAt hD.snd.snd.snd.fst hc).mod (const 4)

theorem layoutBirth (hD : IsPolyTimeFun D) (hc : IsPolyTimeFun c) :
    IsPolyTimeFun fun w => birth (D w) (c w) :=
  layoutEntryAt hD.snd.snd.snd.snd.fst hc

theorem layoutCap (hD : IsPolyTimeFun D) (hx : IsPolyTimeFun x) :
    IsPolyTimeFun fun w => cap (D w) (x w) :=
  layoutEntryAt hD.snd.snd.snd.snd.snd hx

theorem layoutSlotFrom (hD : IsPolyTimeFun D) (hc : IsPolyTimeFun c) (s : ℕ) :
    IsPolyTimeFun fun w => slotFrom (D w) (c w) s :=
  (((layoutFirstPlace hD hc).add (const s)).mod (const 4)).add ((const 4).mul hc)

theorem layoutIsBetween {y z : W → ℕ} (hD : IsPolyTimeFun D) (hx : IsPolyTimeFun x)
    (hy : IsPolyTimeFun y) (hz : IsPolyTimeFun z) :
    IsPolyTimeFun fun w => isBetween (D w) (x w) (y w) (z w) :=
  (((layoutColumn hD hx).decideLt (layoutColumn hD hz)).and
    ((layoutColumn hD hz).decideLt (layoutColumn hD hy))).or
  (((layoutColumn hD hy).decideLt (layoutColumn hD hz)).and
    ((layoutColumn hD hz).decideLt (layoutColumn hD hx)))

theorem layoutStandsIn {z t : W → ℕ} (hD : IsPolyTimeFun D) (hz : IsPolyTimeFun z)
    (ht : IsPolyTimeFun t) : IsPolyTimeFun fun w => standsIn (D w) (z w) (t w) :=
  (ht.decideLt (layoutBirth hD (hz.natDiv (const 4)))).not.and ((layoutCap hD hz).decideLt ht).not

/-- Whether tables make a valid layout. -/
theorem layoutIsValid (hD : IsPolyTimeFun D) :
    IsPolyTimeFun fun w => LayoutTable.isValid (D w) := by
  have hn : IsPolyTimeFun fun w => 4 * (D w).1 := (const 4).mul hD.fst
  refine (all (p := fun w (x : ℕ) => decide (column (D w) x < 4 * (D w).1) &&
      decide (cap (D w) x < 5 * (D w).1) && decide (birth (D w) (x / 4) < cap (D w) x) &&
      decide (cap (D w) (partner (D w) x) = cap (D w) x) &&
      (List.range (4 * (D w).1)).all fun z =>
        (!decide (column (D w) x = column (D w) z) || decide (x = z)) &&
          !(isBetween (D w) x (partner (D w) x) z && standsIn (D w) z (cap (D w) x)))
      hn.listRange ?_).and
    (all (p := fun w (c : ℕ) =>
      decide (column (D w) (slotFrom (D w) c 0) < column (D w) (slotFrom (D w) c 3)) &&
        decide (column (D w) (slotFrom (D w) c 3) < column (D w) (slotFrom (D w) c 2)) &&
        decide (column (D w) (slotFrom (D w) c 2) < column (D w) (slotFrom (D w) c 1)) &&
        (List.range (4 * (D w).1)).all fun z => decide (z / 4 = c) ||
          !(isBetween (D w) (slotFrom (D w) c 0) (slotFrom (D w) c 1) z &&
            standsIn (D w) z (birth (D w) c))) hD.fst.listRange ?_)
  · have hd : IsPolyTimeFun fun p : W × ℕ => D p.1 := hD.comp id.fst
    have hd' : IsPolyTimeFun fun p : (W × ℕ) × ℕ => D p.1.1 := hD.comp id.fst.fst
    exact (((((layoutColumn hd id.snd).decideLt ((const 4).mul hd.fst)).and
      ((layoutCap hd id.snd).decideLt ((const 5).mul hd.fst))).and
      ((layoutBirth hd (id.snd.natDiv (const 4))).decideLt (layoutCap hd id.snd))).and
      ((layoutCap hd (layoutPartner hd id.snd)).beq (layoutCap hd id.snd))).and
      (all (p := fun (q : W × ℕ) (z : ℕ) =>
        (!decide (column (D q.1) q.2 = column (D q.1) z) || decide (q.2 = z)) &&
          !(isBetween (D q.1) q.2 (partner (D q.1) q.2) z &&
            standsIn (D q.1) z (cap (D q.1) q.2)))
        (hn.comp id.fst).listRange
        ((((layoutColumn hd' id.fst.snd).beq (layoutColumn hd' id.snd)).not.or
          (id.fst.snd.beq id.snd)).and
          ((layoutIsBetween hd' id.fst.snd (layoutPartner hd' id.fst.snd) id.snd).and
            (layoutStandsIn hd' id.snd (layoutCap hd' id.fst.snd))).not))
  · have hd : IsPolyTimeFun fun p : W × ℕ => D p.1 := hD.comp id.fst
    have hd' : IsPolyTimeFun fun p : (W × ℕ) × ℕ => D p.1.1 := hD.comp id.fst.fst
    have hcol : ∀ s, IsPolyTimeFun fun p : W × ℕ => column (D p.1) (slotFrom (D p.1) p.2 s) :=
      fun s => layoutColumn hd (layoutSlotFrom hd id.snd s)
    exact ((((hcol 0).decideLt (hcol 3)).and ((hcol 3).decideLt (hcol 2))).and
      ((hcol 2).decideLt (hcol 1))).and
      (all (p := fun (q : W × ℕ) (z : ℕ) => decide (z / 4 = q.2) ||
        !(isBetween (D q.1) (slotFrom (D q.1) q.2 0) (slotFrom (D q.1) q.2 1) z &&
          standsIn (D q.1) z (birth (D q.1) q.2)))
        (hn.comp id.fst).listRange
        (((id.snd.natDiv (const 4)).beq id.fst.snd).or
          ((layoutIsBetween hd' (layoutSlotFrom hd' id.fst.snd 0) (layoutSlotFrom hd' id.fst.snd 1)
            id.snd).and (layoutStandsIn hd' id.snd (layoutBirth hd' id.fst.snd))).not))

theorem layoutOpposite (hx : IsPolyTimeFun x) : IsPolyTimeFun fun w => opposite (x w) :=
  (((hx.mod (const 4)).add (const 2)).mod (const 4)).add ((const 4).mul (hx.natDiv (const 4)))

theorem layoutVisit (hD : IsPolyTimeFun D) (hx : IsPolyTimeFun x) :
    IsPolyTimeFun fun w => visit (D w) (x w) := by
  let f : Input × ℕ → Input × ℕ := fun s => (s.1, partner s.1 (opposite s.2))
  have hf : IsPolyTimeFun f := id.fst.pair (layoutPartner id.fst (layoutOpposite id.snd))
  have e : ∀ (d : Input) j i, f^[i] (d, j) = (d, (fun y => partner d (opposite y))^[i] j) := by
    intro d j i
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
  obtain ⟨c, hc⟩ := hD.exists_length_le
  refine ((iterateFrom (f := f) hf (hD.pair (const 0)) hx (3 * c + 2) fun w i _ => ?_).snd).congr
    fun w => by rw [e]; rfl
  rw [e]
  have hval : (fun y => partner (D w) (opposite y))^[i] 0 ≤ (code (D w).2.1).length := by
    rcases i with _ | i
    · exact Nat.zero_le _
    · rw [Function.iterate_succ_apply', partner, entryAt]
      cases h : (D w).2.1[opposite ((fun y => partner (D w) (opposite y))^[i] 0)]? with
      | none => exact Nat.zero_le _
      | some v =>
        have := length_code_le_of_mem (List.mem_of_getElem? h)
        rw [length_code_nat] at this
        exact this
  have h₁ := hc w
  rcases hDw : D w with ⟨n, L, t⟩
  simp only [hDw, length_code_prod, length_code_nat, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat] at h₁ hval ⊢
  omega

theorem layoutAbscissa (hD : IsPolyTimeFun D) (hx : IsPolyTimeFun x) :
    IsPolyTimeFun fun w => abscissa (D w) (x w) :=
  ((const 4).mul (layoutColumn hD hx)).intCast

theorem layoutTop (hD : IsPolyTimeFun D) (hx : IsPolyTimeFun x) :
    IsPolyTimeFun fun w => top (D w) (x w) :=
  ((const 4).mul (layoutCap hD hx)).intCast

theorem layoutBottom (hD : IsPolyTimeFun D) (hx : IsPolyTimeFun x) :
    IsPolyTimeFun fun w => bottom (D w) (x w) :=
  have hc := hx.natDiv (const 4)
  have hb := ((const 4).mul (layoutBirth hD hc)).intCast
  (((hx.mod (const 4)).beq (layoutFirstPlace hD hc)).or ((hx.mod (const 4)).beq
    (((layoutFirstPlace hD hc).add (const 2)).mod (const 4)))).bite hb (hb.intSub (const 2))

theorem layoutPassageCorner (hD : IsPolyTimeFun D) (hx : IsPolyTimeFun x)
    (hr : IsPolyTimeFun r) : IsPolyTimeFun fun w => passageCorner (D w) (x w) (r w) :=
  have ho := layoutOpposite hx
  (hr.beq (const 0)).bite ((layoutAbscissa hD hx).pair (layoutTop hD hx))
    ((hr.beq (const 1)).bite ((layoutAbscissa hD hx).pair (layoutBottom hD hx))
      ((hr.beq (const 2)).bite ((layoutAbscissa hD ho).pair (layoutBottom hD hx))
        ((hr.beq (const 3)).bite ((layoutAbscissa hD ho).pair (layoutTop hD ho))
          ((layoutAbscissa hD (layoutPartner hD ho)).pair (layoutTop hD ho)))))

theorem layoutCrossingSide (hD : IsPolyTimeFun D) (hx : IsPolyTimeFun x) :
    IsPolyTimeFun fun w => crossingSide (D w) (x w) :=
  have hf := layoutFirstPlace hD (hx.natDiv (const 4))
  ((hx.mod (const 4)).beq ((hf.add (const 3)).mod (const 4))).bite (const 0)
    (((hx.mod (const 4)).beq ((hf.add (const 1)).mod (const 4))).bite (const 2) (const 1))

theorem layoutSignOf {z : W → ℤ} (hz : IsPolyTimeFun z) :
    IsPolyTimeFun fun w => signOf (z w) :=
  ((const 0).intLT hz).bite (const 1) ((hz.intLT (const 0)).bite (const (-1)) (const 0))

theorem layoutDirection (hD : IsPolyTimeFun D) (hx : IsPolyTimeFun x) :
    IsPolyTimeFun fun w => direction (D w) (x w) :=
  have hg := layoutCrossingSide hD hx
  have ha := layoutPassageCorner hD hx hg.succ
  have hb := layoutPassageCorner hD hx hg
  (layoutSignOf (ha.fst.intSub hb.fst)).pair (layoutSignOf (ha.snd.intSub hb.snd))

theorem layoutCrossingPoint (hD : IsPolyTimeFun D) (hc : IsPolyTimeFun c) :
    IsPolyTimeFun fun w => crossingPoint (D w) (c w) :=
  (layoutAbscissa hD (layoutSlotFrom hD hc 3)).pair ((const 4).mul (layoutBirth hD hc)).intCast

theorem layoutHeight (hx : IsPolyTimeFun x) : IsPolyTimeFun fun w => LayoutTable.height (x w) :=
  (((hx.mod (const 4)).mod (const 2)).beq (const 1)).bite (const 1) (const (-1))

theorem layoutEntryPoint {h : W → ℤ} (hD : IsPolyTimeFun D) (hx : IsPolyTimeFun x)
    (hh : IsPolyTimeFun h) : IsPolyTimeFun fun w => entryPoint (D w) (x w) (h w) :=
  have hp := layoutCrossingPoint hD (hx.natDiv (const 4))
  have hd := layoutDirection hD hx
  (hp.fst.intSub hd.fst).pair ((hp.snd.intSub hd.snd).pair hh)

theorem layoutExitPoint {h : W → ℤ} (hD : IsPolyTimeFun D) (hx : IsPolyTimeFun x)
    (hh : IsPolyTimeFun h) : IsPolyTimeFun fun w => exitPoint (D w) (x w) (h w) :=
  have hp := layoutCrossingPoint hD (hx.natDiv (const 4))
  have hd := layoutDirection hD hx
  (hp.fst.intAdd hd.fst).pair ((hp.snd.intAdd hd.snd).pair hh)

theorem layoutPassageVertex (hD : IsPolyTimeFun D) (hx : IsPolyTimeFun x)
    (hr : IsPolyTimeFun r) : IsPolyTimeFun fun w => passageVertex (D w) (x w) (r w) :=
  have hg := layoutCrossingSide hD hx
  have hh := layoutHeight hx
  have h₀ : IsPolyTimeFun fun _ : W => (0 : ℤ) := const 0
  have hp := layoutPassageCorner hD hx hr
  have hq := layoutPassageCorner hD hx (hr.tsub (const 4))
  (hg.decideLt hr).not.bite (hp.fst.pair (hp.snd.pair h₀))
    ((hr.beq (hg.add (const 1))).bite (layoutEntryPoint hD hx h₀)
      ((hr.beq (hg.add (const 2))).bite (layoutEntryPoint hD hx hh)
        ((hr.beq (hg.add (const 3))).bite (layoutExitPoint hD hx hh)
          ((hr.beq (hg.add (const 4))).bite (layoutExitPoint hD hx h₀)
            (hq.fst.pair (hq.snd.pair h₀))))))

theorem layoutCorner (hD : IsPolyTimeFun D) (hx : IsPolyTimeFun x) :
    IsPolyTimeFun fun w => corner (D w) (x w) :=
  layoutPassageVertex hD (layoutVisit hD (hx.natDiv (const 8))) (hx.mod (const 8))

theorem layoutSpan (hD : IsPolyTimeFun D) : IsPolyTimeFun fun w => span (D w) :=
  ((const 16).mul (((listSum hD.snd.snd.fst).add (listSum hD.snd.snd.snd.snd.fst)).add
    (listSum hD.snd.snd.snd.snd.snd))).add (const 16)

theorem layoutRunLength {a b : W → ℤ × ℤ × ℤ} (ha : IsPolyTimeFun a) (hb : IsPolyTimeFun b) :
    IsPolyTimeFun fun w => runLength (a w) (b w) :=
  ((hb.fst.intSub ha.fst).intAbs.intAdd (hb.snd.fst.intSub ha.snd.fst).intAbs).intAdd
    (hb.snd.snd.intSub ha.snd.snd).intAbs

theorem layoutSegment {a b : W → ℤ × ℤ × ℤ} (hD : IsPolyTimeFun D) (ha : IsPolyTimeFun a)
    (hb : IsPolyTimeFun b) : IsPolyTimeFun fun w => segment (D w) (a w) (b w) := by
  refine map (g := fun w (l : ℕ) => ((a w).1 + (l : ℤ) * signOf ((b w).1 - (a w).1),
      (a w).2.1 + (l : ℤ) * signOf ((b w).2.1 - (a w).2.1),
      (a w).2.2 + (l : ℤ) * signOf ((b w).2.2 - (a w).2.2)))
    (((const 2).mul (layoutSpan hD)).listRange.filter
      (p := fun w (l : ℕ) => decide ((l : ℤ) < runLength (a w) (b w)))
      (id.snd.intCast.intLT (layoutRunLength (ha.comp id.fst) (hb.comp id.fst)))) ?_
  have hl : IsPolyTimeFun fun p : W × ℕ => (p.2 : ℤ) := id.snd.intCast
  have ha' : IsPolyTimeFun fun p : W × ℕ => a p.1 := ha.comp id.fst
  have hb' : IsPolyTimeFun fun p : W × ℕ => b p.1 := hb.comp id.fst
  exact (ha'.fst.intAdd (hl.intMul (layoutSignOf (hb'.fst.intSub ha'.fst)))).pair
    ((ha'.snd.fst.intAdd (hl.intMul (layoutSignOf (hb'.snd.fst.intSub ha'.snd.fst)))).pair
      (ha'.snd.snd.intAdd (hl.intMul (layoutSignOf (hb'.snd.snd.intSub ha'.snd.snd)))))

/-- The polygon of tables. -/
theorem layoutPolygon (hD : IsPolyTimeFun D) :
    IsPolyTimeFun fun w => LayoutTable.polygon (D w) :=
  flatMap (g := fun w (k : ℕ) => segment (D w) (corner (D w) k) (corner (D w) (k + 1)))
    ((const 16).mul hD.fst).listRange
    (layoutSegment (hD.comp id.fst) (layoutCorner (hD.comp id.fst) id.snd)
      (layoutCorner (hD.comp id.fst) id.snd.succ))

end IsPolyTimeFun

end Canon.Complexity
