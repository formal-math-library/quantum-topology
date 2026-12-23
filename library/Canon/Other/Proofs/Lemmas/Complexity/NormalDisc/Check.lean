import Canon.Other.Proofs.Lemmas.Complexity.ClassCount
import Canon.Other.Proofs.Lemmas.Complexity.Program.Binary

/-!
# Checking a vertex normal disc of a listed complex

A complex of tetrahedra is given by the list of its tetrahedra, each by its four vertices in
increasing order. A certificate consists of normal coordinates, one disc type and some combinations
of matching equations. Whether the coordinates are admissible, leave one point on each given loop of
edges and have Euler characteristic one, and whether the combinations show that they span the
solutions within their support, is decided in polynomial time.

## Main definitions

* `Canon.Complexity.NormalDisc.check`: the test of a certificate.

## Main results

* `Canon.Complexity.IsPolyTimeFun.normalDiscCheck`: the test is polynomial time.
-/

-- the instances on nested products of the vertices need a longer search
set_option synthInstance.maxSize 500

namespace Canon.Complexity.NormalDisc

/-- A tetrahedron by its four vertices. -/
abbrev Tet (V : Type) : Type := V × V × V × V

/-- A disc type: a tetrahedron and the vertices that are cut off. -/
abbrev DiscType (V : Type) : Type := Tet V × List V

/-- A matching equation: two tetrahedra, a common face and a corner of it. -/
abbrev Equation (V : Type) : Type := (Tet V × Tet V) × List V × V

/-- Normal coordinates type by type, a disc type and combinations of equations. -/
abbrev Certificate (V : Type) : Type :=
  List (DiscType V × ℤ) × DiscType V × List (List (Equation V × ℤ))

variable {V : Type}

/-- Tetrahedra have the code of four vertices; the shortcuts keep the instance search small. -/
instance [BitCoded V] : BitCoded (Tet V) := inferInstance

/-- Disc types have the code of their parts. -/
instance [BitCoded V] : BitCoded (DiscType V) := inferInstance

/-- Equations have the code of their parts. -/
instance [BitCoded V] : BitCoded (Equation V) := inferInstance

/-- Certificates have the code of their parts. -/
instance [BitCoded V] : BitCoded (Certificate V) := inferInstance

/-- The vertices of a tetrahedron. -/
def vertices : Tet V → List V
  | (a, b, c, d) => [a, b, c, d]

/-- The faces of a tetrahedron. -/
def faces : Tet V → List (List V)
  | (a, b, c, d) => [[a, b, c], [a, b, d], [a, c, d], [b, c, d]]

/-- The edges of a tetrahedron. -/
def edges : Tet V → List (List V)
  | (a, b, c, d) => [[a, b], [a, c], [a, d], [b, c], [b, d], [c, d]]

/-- The parts that discs cut off from a tetrahedron. -/
def parts : Tet V → List (List V)
  | (a, b, c, d) => [[a], [b], [c], [d], [a, b], [a, c], [a, d]]

/-- The disc types of a list of tetrahedra. -/
def discTypes (l : List (Tet V)) : List (DiscType V) :=
  l.flatMap fun q => (parts q).map fun U => (q, U)

variable [DecidableEq V]

/-- Membership, as a fold. -/
def isIn (U : List V) (x : V) : Bool := U.any fun y => decide (y = x)

/-- Inclusion of lists as sets. -/
def isPartOf (e U : List V) : Bool := e.all (isIn U)

/-- A part separates the ends of an edge. -/
def separates (U e : List V) : Bool := decide ((e.filter (isIn U)).length = 1)

/-- A part leaves an arc round the corner `a` of the face `F`. -/
def leavesArc (U F : List V) (a : V) : Bool :=
  (F.all fun x => decide (isIn U x = decide (x = a))) ||
    F.all fun x => decide (isIn U x = !decide (x = a))

/-- The matching equations of a list of tetrahedra. -/
def equations (l : List (Tet V)) : List (Equation V) :=
  l.flatMap fun q => l.flatMap fun r => (faces q).flatMap fun F =>
    bif isPartOf F (vertices r) then F.map fun a => ((q, r), F, a) else []

/-- The sum of the values at the disc types that pass a test. -/
def sumWhere (E : List (DiscType V × ℤ)) (p : DiscType V → Bool) : ℤ :=
  (E.map fun x => bif p x.1 then x.2 else 0).sum

/-- The points that coordinates leave on an edge of a tetrahedron. -/
def crossingIn (E : List (DiscType V × ℤ)) (q : Tet V) (e : List V) : ℤ :=
  sumWhere E fun t => decide (t.1 = q) && separates t.2 e

/-- The arcs that coordinates leave on a face of a tetrahedron round a corner. -/
def arcsIn (E : List (DiscType V × ℤ)) (q : Tet V) (F : List V) (a : V) : ℤ :=
  sumWhere E fun t => decide (t.1 = q) && leavesArc t.2 F a

/-- The points on an edge, counted in the first tetrahedron at it. -/
def weightOf (l : List (Tet V)) (E : List (DiscType V × ℤ)) (e : List V) : ℤ :=
  (((l.filter fun q => isPartOf e (vertices q)).map fun q => crossingIn E q e).head?).getD 0

/-- The coefficient of a disc type in an equation. -/
def rowEntry (r : Equation V) (t : DiscType V) : ℤ :=
  (bif decide (t.1 = r.1.1) && leavesArc t.2 r.2.1 r.2.2 then 1 else 0) -
    bif decide (t.1 = r.1.2) && leavesArc t.2 r.2.1 r.2.2 then 1 else 0

/-- The coefficient of a disc type in a combination of equations. -/
def combination (L : List (Equation V × ℤ)) (t : DiscType V) : ℤ :=
  (L.map fun p => p.2 * rowEntry p.1 t).sum

/-- The entries of a list without repetitions. -/
def withoutRepeats {β : Type} [DecidableEq β] (l : List β) : List β :=
  l.foldl (fun acc b => bif acc.any (fun c => decide (c = b)) then acc else b :: acc) []

/-- Twice the points and the discs. -/
def twicePositive (l : List (Tet V)) (E : List (DiscType V × ℤ)) : ℤ :=
  2 * ((withoutRepeats (l.flatMap edges)).map (weightOf l E)).sum + 2 * (E.map Prod.snd).sum

/-- The incidences of the points with the triangles at their edges. -/
def incidenceSum (l : List (Tet V)) (E : List (DiscType V × ℤ)) : ℤ :=
  ((withoutRepeats (l.flatMap edges)).map fun e => weightOf l E e *
    (((withoutRepeats (l.flatMap faces)).filter (isPartOf e)).length : ℤ)).sum

/-- No two kinds of quadrilateral share a tetrahedron. -/
def hasOneQuad (E : List (DiscType V × ℤ)) : Bool :=
  E.all fun x => E.all fun y => !decide (x.1.2.length = 2) || !decide (y.1.2.length = 2) ||
    !decide (x.1.1 = y.1.1) || decide (x.2 = 0) || decide (y.2 = 0) || decide (x.1.2 = y.1.2)

/-- The matching equations hold. -/
def isMatching (l : List (Tet V)) (E : List (DiscType V × ℤ)) : Bool :=
  (equations l).all fun r => decide (arcsIn E r.1.1 r.2.1 r.2.2 = arcsIn E r.1.2 r.2.1 r.2.2)

/-- Every loop carries one point. -/
def hasUnitLoops (l : List (Tet V)) (m : List (List (List V))) (E : List (DiscType V × ℤ)) : Bool :=
  m.all fun M => decide ((M.map (weightOf l E)).sum = 1)

/-- A combination uses equations of the complex only. -/
def usesEquations (l : List (Tet V)) (L : List (Equation V × ℤ)) : Bool :=
  L.all fun p => (equations l).any fun r => decide (r = p.1)

/-- A combination involves the type `j` and no type of the support but `i` and `j`. -/
def isolates (E : List (DiscType V × ℤ)) (i j : DiscType V) (L : List (Equation V × ℤ)) : Bool :=
  !decide (combination L j = 0) && E.all fun y =>
    decide (y.2 = 0) || decide (y.1 = i) || decide (y.1 = j) || decide (combination L y.1 = 0)

/-- The type `i` is listed and, for each type of the support but `i`, a combination isolates it. -/
def hasMultipliers (l : List (Tet V)) (E : List (DiscType V × ℤ)) (i : DiscType V)
    (C : List (List (Equation V × ℤ))) : Bool :=
  (E.any fun x => decide (x.1 = i)) && E.all fun x => decide (x.2 = 0) || decide (x.1 = i) ||
    C.any fun L => usesEquations l L && isolates E i x.1 L

/-- The test of a certificate against a listed complex and loops of edges. -/
def check (l : List (Tet V)) (m : List (List (List V))) (c : Certificate V) : Bool :=
  decide (c.1.map Prod.fst = discTypes l) && c.1.all (fun x => !decide (x.2 < 0)) &&
    hasOneQuad c.1 && isMatching l c.1 &&
    hasUnitLoops l m c.1 &&
    decide (twicePositive l c.1 =
      2 + incidenceSum l c.1) &&
    hasMultipliers l c.1 c.2.1 c.2.2

section programs

open IsPolyTimeFun

variable {W : Type} [BitCoded W] [BitCoded V] {E : W → List (DiscType V × ℤ)}
  {l : W → List (Tet V)} {q : W → Tet V} {e U F : W → List V} {a : W → V}

omit [DecidableEq V] in
theorem isPolyTimeFun_vertices : IsPolyTimeFun (vertices (V := V)) :=
  (id.fst.cons (id.snd.fst.cons (id.snd.snd.fst.cons (id.snd.snd.snd.cons (const []))))).congr
    fun ⟨_, _, _, _⟩ => rfl

omit [DecidableEq V] in
theorem isPolyTimeFun_faces : IsPolyTimeFun (faces (V := V)) := by
  let a : IsPolyTimeFun fun t : Tet V => t.1 := id.fst
  let b : IsPolyTimeFun fun t : Tet V => t.2.1 := id.snd.fst
  let c : IsPolyTimeFun fun t : Tet V => t.2.2.1 := id.snd.snd.fst
  let d : IsPolyTimeFun fun t : Tet V => t.2.2.2 := id.snd.snd.snd
  exact ((a.cons (b.cons (c.cons (const [])))).cons ((a.cons (b.cons (d.cons (const [])))).cons
    ((a.cons (c.cons (d.cons (const [])))).cons ((b.cons (c.cons (d.cons (const [])))).cons
      (const []))))).congr fun ⟨_, _, _, _⟩ => rfl

omit [DecidableEq V] in
theorem isPolyTimeFun_edges : IsPolyTimeFun (edges (V := V)) := by
  let a : IsPolyTimeFun fun t : Tet V => t.1 := id.fst
  let b : IsPolyTimeFun fun t : Tet V => t.2.1 := id.snd.fst
  let c : IsPolyTimeFun fun t : Tet V => t.2.2.1 := id.snd.snd.fst
  let d : IsPolyTimeFun fun t : Tet V => t.2.2.2 := id.snd.snd.snd
  exact ((a.cons (b.cons (const []))).cons ((a.cons (c.cons (const []))).cons
    ((a.cons (d.cons (const []))).cons ((b.cons (c.cons (const []))).cons
      ((b.cons (d.cons (const []))).cons ((c.cons (d.cons (const []))).cons
        (const []))))))).congr fun ⟨_, _, _, _⟩ => rfl

omit [DecidableEq V] in
theorem isPolyTimeFun_parts : IsPolyTimeFun (parts (V := V)) := by
  let a : IsPolyTimeFun fun t : Tet V => t.1 := id.fst
  let b : IsPolyTimeFun fun t : Tet V => t.2.1 := id.snd.fst
  let c : IsPolyTimeFun fun t : Tet V => t.2.2.1 := id.snd.snd.fst
  let d : IsPolyTimeFun fun t : Tet V => t.2.2.2 := id.snd.snd.snd
  exact ((a.cons (const [])).cons ((b.cons (const [])).cons ((c.cons (const [])).cons
    ((d.cons (const [])).cons ((a.cons (b.cons (const []))).cons
      ((a.cons (c.cons (const []))).cons ((a.cons (d.cons (const []))).cons
        (const [])))))))).congr fun ⟨_, _, _, _⟩ => rfl

omit [DecidableEq V] in
theorem isPolyTimeFun_discTypes (hl : IsPolyTimeFun l) :
    IsPolyTimeFun fun w => discTypes (l w) :=
  flatMap (g := fun (_ : W) q => (parts q).map fun U => (q, U)) hl
    (map (g := fun (p : W × Tet V) U => (p.2, U)) (isPolyTimeFun_parts.comp id.snd)
      (id.fst.snd.pair id.snd))

theorem isPolyTimeFun_isIn (hU : IsPolyTimeFun U) (ha : IsPolyTimeFun a) :
    IsPolyTimeFun fun w => isIn (U w) (a w) :=
  any (p := fun w y => decide (y = a w)) hU (id.snd.beq (ha.comp id.fst))

theorem isPolyTimeFun_isPartOf (he : IsPolyTimeFun e) (hU : IsPolyTimeFun U) :
    IsPolyTimeFun fun w => isPartOf (e w) (U w) :=
  all (p := fun w x => isIn (U w) x) he (isPolyTimeFun_isIn (hU.comp id.fst) id.snd)

theorem isPolyTimeFun_separates (hU : IsPolyTimeFun U) (he : IsPolyTimeFun e) :
    IsPolyTimeFun fun w => separates (U w) (e w) :=
  (he.filter (p := fun w x => isIn (U w) x)
    (isPolyTimeFun_isIn (hU.comp id.fst) id.snd)).listLength.beq (const 1)

theorem isPolyTimeFun_leavesArc (hU : IsPolyTimeFun U) (hF : IsPolyTimeFun F)
    (ha : IsPolyTimeFun a) : IsPolyTimeFun fun w => leavesArc (U w) (F w) (a w) :=
  (all (p := fun w x => decide (isIn (U w) x = decide (x = a w))) hF
    ((isPolyTimeFun_isIn (hU.comp id.fst) id.snd).beq (id.snd.beq (ha.comp id.fst)))).or
  (all (p := fun w x => decide (isIn (U w) x = !decide (x = a w))) hF
    ((isPolyTimeFun_isIn (hU.comp id.fst) id.snd).beq (id.snd.beq (ha.comp id.fst)).not))

theorem isPolyTimeFun_equations (hl : IsPolyTimeFun l) :
    IsPolyTimeFun fun w => equations (l w) := by
  refine flatMap (g := fun w q => (l w).flatMap fun r => (faces q).flatMap fun F =>
    bif isPartOf F (vertices r) then F.map (fun a => ((q, r), F, a)) else []) hl ?_
  refine flatMap (g := fun (p : W × Tet V) r => (faces p.2).flatMap fun F =>
    bif isPartOf F (vertices r) then F.map (fun a => ((p.2, r), F, a)) else [])
    (hl.comp id.fst) ?_
  refine flatMap (g := fun (p : (W × Tet V) × Tet V) F =>
    bif isPartOf F (vertices p.2) then F.map (fun a => ((p.1.2, p.2), F, a)) else [])
    (isPolyTimeFun_faces.comp id.fst.snd) ?_
  exact (isPolyTimeFun_isPartOf id.snd (isPolyTimeFun_vertices.comp id.fst.snd)).bite
    (map (g := fun (p : ((W × Tet V) × Tet V) × List V) a => ((p.1.1.2, p.1.2), p.2, a)) id.snd
      ((id.fst.fst.fst.snd.pair id.fst.fst.snd).pair (id.fst.snd.pair id.snd))) (const [])

omit [DecidableEq V] in
theorem isPolyTimeFun_sumWhere {p : W → DiscType V → Bool} (hE : IsPolyTimeFun E)
    (hp : IsPolyTimeFun fun x : W × DiscType V => p x.1 x.2) :
    IsPolyTimeFun fun w => sumWhere (E w) (p w) :=
  intSum (map (g := fun w x => bif p w x.1 then x.2 else 0) hE
    ((hp.comp (id.fst.pair id.snd.fst)).bite id.snd.snd (const 0)))

theorem isPolyTimeFun_crossingIn (hE : IsPolyTimeFun E) (hq : IsPolyTimeFun q)
    (he : IsPolyTimeFun e) : IsPolyTimeFun fun w => crossingIn (E w) (q w) (e w) :=
  isPolyTimeFun_sumWhere (p := fun w t => decide (t.1 = q w) && separates t.2 (e w)) hE
    ((id.snd.fst.beq (hq.comp id.fst)).and (isPolyTimeFun_separates id.snd.snd (he.comp id.fst)))

theorem isPolyTimeFun_arcsIn (hE : IsPolyTimeFun E) (hq : IsPolyTimeFun q) (hF : IsPolyTimeFun F)
    (ha : IsPolyTimeFun a) : IsPolyTimeFun fun w => arcsIn (E w) (q w) (F w) (a w) :=
  isPolyTimeFun_sumWhere (p := fun w t => decide (t.1 = q w) && leavesArc t.2 (F w) (a w)) hE
    ((id.snd.fst.beq (hq.comp id.fst)).and
      (isPolyTimeFun_leavesArc id.snd.snd (hF.comp id.fst) (ha.comp id.fst)))

theorem isPolyTimeFun_weightOf (hl : IsPolyTimeFun l) (hE : IsPolyTimeFun E)
    (he : IsPolyTimeFun e) : IsPolyTimeFun fun w => weightOf (l w) (E w) (e w) :=
  (map (g := fun w q => crossingIn (E w) q (e w))
    (hl.filter (p := fun w q => isPartOf (e w) (vertices q))
      (isPolyTimeFun_isPartOf (he.comp id.fst) (isPolyTimeFun_vertices.comp id.snd)))
    (isPolyTimeFun_crossingIn (hE.comp id.fst) id.snd (he.comp id.fst))).head?.getD (const 0)

theorem isPolyTimeFun_rowEntry {r : W → Equation V} {t : W → DiscType V} (hr : IsPolyTimeFun r)
    (ht : IsPolyTimeFun t) : IsPolyTimeFun fun w => rowEntry (r w) (t w) :=
  (((ht.fst.beq hr.fst.fst).and (isPolyTimeFun_leavesArc ht.snd hr.snd.fst hr.snd.snd)).bite
    (const 1) (const 0)).intSub
  (((ht.fst.beq hr.fst.snd).and (isPolyTimeFun_leavesArc ht.snd hr.snd.fst hr.snd.snd)).bite
    (const 1) (const 0))

theorem isPolyTimeFun_combination {L : W → List (Equation V × ℤ)} {t : W → DiscType V}
    (hL : IsPolyTimeFun L) (ht : IsPolyTimeFun t) :
    IsPolyTimeFun fun w => combination (L w) (t w) :=
  intSum (map (g := fun w p => p.2 * rowEntry p.1 (t w)) hL
    (id.snd.snd.intMul (isPolyTimeFun_rowEntry id.snd.fst (ht.comp id.fst))))

omit [DecidableEq V] in
theorem isPolyTimeFun_withoutRepeats {β : Type} [BitCoded β] [DecidableEq β] {f : W → List β}
    (hf : IsPolyTimeFun f) : IsPolyTimeFun fun w => withoutRepeats (f w) := by
  obtain ⟨c, hc⟩ := hf.exists_length_le
  have key : ∀ m : List β, (code (withoutRepeats m)).length ≤ (code m).length := fun m => by
    induction m using List.reverseRecOn with
    | nil => rfl
    | append_singleton m b ih =>
      rw [withoutRepeats, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (code (cond _ (withoutRepeats m) (b :: withoutRepeats m))).length ≤
        (listCode code (m ++ [b])).length
      rw [length_listCode_append]
      change _ ≤ (code m).length + (code [b]).length
      rw [← withoutRepeats]
      cases (withoutRepeats m).any fun d => decide (d = b) <;>
        simp only [cond_true, cond_false, code_cons, code_nil, length_pairCode, List.length_nil] <;>
        omega
  refine foldl (F := fun _ acc b => bif acc.any (fun c => decide (c = b)) then acc else b :: acc)
    hf (const []) ((any (p := fun (x : W × List β × β) d => decide (d = x.2.2)) id.snd.fst
      (id.snd.beq id.fst.snd.snd)).bite id.snd.fst (id.snd.snd.cons id.snd.fst)) c fun w i => ?_
  refine (key ((f w).take i)).trans (le_trans ?_ (hc w))
  conv_rhs => rw [← List.take_append_drop i (f w)]
  change (listCode code _).length ≤ (listCode code _).length
  rw [length_listCode_append]
  omega

theorem isPolyTimeFun_usesEquations {L : W → List (Equation V × ℤ)} (hl : IsPolyTimeFun l)
    (hL : IsPolyTimeFun L) : IsPolyTimeFun fun w => usesEquations (l w) (L w) :=
  all (p := fun w (p : Equation V × ℤ) =>
    (equations (l w)).any fun r => decide (r = p.1)) hL
    (any (p := fun (x : W × Equation V × ℤ) r => decide (r = x.2.1))
      (isPolyTimeFun_equations (hl.comp id.fst)) (id.snd.beq id.fst.snd.fst))

theorem isPolyTimeFun_isolates {L : W → List (Equation V × ℤ)} {i j : W → DiscType V}
    (hE : IsPolyTimeFun E) (hi : IsPolyTimeFun i) (hj : IsPolyTimeFun j) (hL : IsPolyTimeFun L) :
    IsPolyTimeFun fun w => isolates (E w) (i w) (j w) (L w) :=
  (((isPolyTimeFun_combination hL hj).beq (const 0)).not).and
    (all (p := fun w y => decide (y.2 = 0) || decide (y.1 = i w) || decide (y.1 = j w) ||
      decide (combination (L w) y.1 = 0)) hE
      ((((id.snd.snd.beq (const 0)).or (id.snd.fst.beq (hi.comp id.fst))).or
        (id.snd.fst.beq (hj.comp id.fst))).or
        ((isPolyTimeFun_combination (hL.comp id.fst) id.snd.fst).beq (const 0))))

theorem isPolyTimeFun_hasMultipliers {i : W → DiscType V}
    {C : W → List (List (Equation V × ℤ))} (hl : IsPolyTimeFun l) (hE : IsPolyTimeFun E)
    (hi : IsPolyTimeFun i) (hC : IsPolyTimeFun C) :
    IsPolyTimeFun fun w => hasMultipliers (l w) (E w) (i w) (C w) :=
  (any (p := fun w (x : DiscType V × ℤ) => decide (x.1 = i w)) hE
    (id.snd.fst.beq (hi.comp id.fst))).and <|
  all (p := fun w (x : DiscType V × ℤ) => decide (x.2 = 0) || decide (x.1 = i w) ||
    (C w).any fun L => usesEquations (l w) L && isolates (E w) (i w) x.1 L) hE
    (((id.snd.snd.beq (const 0)).or (id.snd.fst.beq (hi.comp id.fst))).or
      (any (p := fun (x : W × DiscType V × ℤ) L =>
        usesEquations (l x.1) L && isolates (E x.1) (i x.1) x.2.1 L) (hC.comp id.fst)
        ((isPolyTimeFun_usesEquations (hl.comp id.fst.fst) id.snd).and
          (isPolyTimeFun_isolates (hE.comp id.fst.fst) (hi.comp id.fst.fst) id.fst.snd.fst
            id.snd))))

theorem isPolyTimeFun_hasOneQuad (hE : IsPolyTimeFun E) :
    IsPolyTimeFun fun w => hasOneQuad (E w) := by
  refine all (p := fun w (x : DiscType V × ℤ) => (E w).all fun y => !decide (x.1.2.length = 2) ||
    !decide (y.1.2.length = 2) || !decide (x.1.1 = y.1.1) || decide (x.2 = 0) || decide (y.2 = 0) ||
      decide (x.1.2 = y.1.2)) hE ?_
  exact all (p := fun (p : W × DiscType V × ℤ) (y : DiscType V × ℤ) =>
    !decide (p.2.1.2.length = 2) || !decide (y.1.2.length = 2) || !decide (p.2.1.1 = y.1.1) ||
      decide (p.2.2 = 0) || decide (y.2 = 0) || decide (p.2.1.2 = y.1.2)) (hE.comp id.fst)
    ((((((id.fst.snd.fst.snd.listLength.beq (const 2)).not.or
      (id.snd.fst.snd.listLength.beq (const 2)).not).or
      (id.fst.snd.fst.fst.beq id.snd.fst.fst).not).or
      (id.fst.snd.snd.beq (const 0))).or (id.snd.snd.beq (const 0))).or
      (id.fst.snd.fst.snd.beq id.snd.fst.snd))

theorem isPolyTimeFun_isMatching (hl : IsPolyTimeFun l) (hE : IsPolyTimeFun E) :
    IsPolyTimeFun fun w => isMatching (l w) (E w) :=
  all (p := fun w (r : Equation V) => decide (arcsIn (E w) r.1.1 r.2.1 r.2.2 =
    arcsIn (E w) r.1.2 r.2.1 r.2.2)) (isPolyTimeFun_equations hl)
    ((isPolyTimeFun_arcsIn (hE.comp id.fst) id.snd.fst.fst id.snd.snd.fst id.snd.snd.snd).beq
      (isPolyTimeFun_arcsIn (hE.comp id.fst) id.snd.fst.snd id.snd.snd.fst id.snd.snd.snd))

theorem isPolyTimeFun_hasUnitLoops {m : W → List (List (List V))} (hl : IsPolyTimeFun l)
    (hm : IsPolyTimeFun m) (hE : IsPolyTimeFun E) :
    IsPolyTimeFun fun w => hasUnitLoops (l w) (m w) (E w) :=
  all (p := fun w (M : List (List V)) => decide ((M.map (weightOf (l w) (E w))).sum = 1)) hm
    ((intSum (map (g := fun (p : W × List (List V)) e => weightOf (l p.1) (E p.1) e) id.snd
      (isPolyTimeFun_weightOf (hl.comp id.fst.fst) (hE.comp id.fst.fst) id.snd))).beq (const 1))

theorem isPolyTimeFun_edgeList (hl : IsPolyTimeFun l) :
    IsPolyTimeFun fun w => withoutRepeats ((l w).flatMap edges) :=
  isPolyTimeFun_withoutRepeats
    (flatMap (g := fun (_ : W) q => edges q) hl (isPolyTimeFun_edges.comp id.snd))

theorem isPolyTimeFun_twicePositive (hl : IsPolyTimeFun l) (hE : IsPolyTimeFun E) :
    IsPolyTimeFun fun w => twicePositive (l w) (E w) :=
  ((const 2).intMul (intSum (map (g := fun w e => weightOf (l w) (E w) e)
    (isPolyTimeFun_edgeList hl)
    (isPolyTimeFun_weightOf (hl.comp id.fst) (hE.comp id.fst) id.snd)))).intAdd
    ((const 2).intMul (intSum (map (g := fun (_ : W) (x : DiscType V × ℤ) => x.2) hE id.snd.snd)))

theorem isPolyTimeFun_incidenceSum (hl : IsPolyTimeFun l) (hE : IsPolyTimeFun E) :
    IsPolyTimeFun fun w => incidenceSum (l w) (E w) :=
  intSum (map (g := fun w e => weightOf (l w) (E w) e *
    (((withoutRepeats ((l w).flatMap faces)).filter (isPartOf e)).length : ℤ))
    (isPolyTimeFun_edgeList hl)
    ((isPolyTimeFun_weightOf (hl.comp id.fst) (hE.comp id.fst) id.snd).intMul
      (((isPolyTimeFun_withoutRepeats (flatMap (g := fun (_ : W × List V) q => faces q)
        (hl.comp id.fst) (isPolyTimeFun_faces.comp id.snd))).filter
          (p := fun p F => isPartOf p.2 F)
          (isPolyTimeFun_isPartOf id.fst.snd id.snd)).listLength.intCast)))

/-- The test is a polynomial-time function of the complex, the loops and the certificate. -/
theorem _root_.Canon.Complexity.IsPolyTimeFun.normalDiscCheck {m : W → List (List (List V))}
    {c : W → Certificate V} (hl : IsPolyTimeFun l) (hm : IsPolyTimeFun m) (hc : IsPolyTimeFun c) :
    IsPolyTimeFun fun w => check (l w) (m w) (c w) := by
  have hE : IsPolyTimeFun fun w => (c w).1 := hc.fst
  have h₁ : IsPolyTimeFun fun w => decide ((c w).1.map Prod.fst = discTypes (l w)) :=
    (map (g := fun (_ : W) (x : DiscType V × ℤ) => x.1) hE id.snd.fst).beq
      (isPolyTimeFun_discTypes hl)
  have h₂ : IsPolyTimeFun fun w => (c w).1.all fun x => !decide (x.2 < 0) :=
    all (p := fun (_ : W) (x : DiscType V × ℤ) => !decide (x.2 < 0)) hE
      (id.snd.snd.intLT (const 0)).not
  have h₃ : IsPolyTimeFun fun w =>
      decide (twicePositive (l w) (c w).1 = 2 + incidenceSum (l w) (c w).1) :=
    (isPolyTimeFun_twicePositive hl hE).beq
      ((const 2).intAdd (isPolyTimeFun_incidenceSum hl hE))
  exact ((((((h₁.and h₂).and (isPolyTimeFun_hasOneQuad hE)).and
    (isPolyTimeFun_isMatching hl hE)).and (isPolyTimeFun_hasUnitLoops hl hm hE)).and h₃).and
    (isPolyTimeFun_hasMultipliers hl hE hc.snd.fst hc.snd.snd)).congr fun _ => rfl

end programs

end Canon.Complexity.NormalDisc
