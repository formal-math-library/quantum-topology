import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareTable.Labels
import Canon.Other.Proofs.LinkHomology.Spectrum.CupProduct

/-!
# The linear algebra of the square on the table

Equations among the values on the straight simplices of the table express the values that the
cup-one square on the twelve top generators needs as sums of twenty-eight of them. In these the
square is a quadratic form equal to the linear form of the prism of the first generator. These
facts about lists of numbers are checked by evaluation.
-/

noncomputable section

namespace Canon.LinkHomology.SquareTable

/-- The straight simplices that triangulate the prism of a generator. -/
def tops (g : Fin 48) : List (List ℕ) :=
  let A := 0 :: ((List.range 8).filter (code g).testBit).map (· + 1)
  (List.range' (left g).1 ((right g).1 - (left g).1)).flatMap fun p =>
    (List.range A.length).map fun j =>
      (A.take (j + 1)).map (4 * · + p) ++ (A.drop j).map (4 * · + (p + 1))

/-- The corners at the chosen positions. -/
def chooseCorners {m n : ℕ} (vs : List ℕ) (e : Fin m → Fin n) : List ℕ :=
  List.ofFn fun j => vs.getD (e j) 0

/-- The simplices whose values are taken as unknowns. -/
def unknowns : List (Fin 48 × List ℕ) :=
  [(13, [1, 5, 9, 30]), (13, [0, 4, 8, 29]), (13, [2, 6, 10, 31]), (32, [1, 5, 30, 34]),
    (28, [0, 4, 12, 33]), (5, [2, 14, 30, 31]), (35, [2, 15, 31, 35]), (32, [2, 6, 31, 35]),
    (1, [2, 6, 14, 15]), (26, [2, 14, 18, 30]), (26, [2, 15, 19, 31]), (20, [2, 7, 15, 31]),
    (30, [2, 6, 19, 35]), (35, [0, 13, 29, 33]), (9, [0, 4, 8, 13]), (26, [0, 13, 17, 29]),
    (30, [0, 4, 17, 33]), (26, [1, 13, 17, 29]), (30, [1, 5, 18, 34]), (7, [1, 5, 6, 34]),
    (32, [2, 6, 30, 34]), (0, [0, 4, 5, 13]), (7, [0, 4, 5, 33]), (32, [1, 5, 29, 33]),
    (30, [1, 5, 17, 33]), (30, [1, 5, 17, 34]), (30, [2, 6, 18, 34]), (30, [2, 6, 18, 35])]

/-- The simplices whose values follow from the equations, each with a simplex whose equation
gives it from the values before. -/
def derivations : List ((Fin 48 × List ℕ) × (Fin 48 × List ℕ)) :=
  [((10, [0, 4, 8, 17]), (10, [0, 4, 8, 16, 17])), ((10, [2, 7, 11, 19]), (10, [2, 3, 7, 11, 19])),
    ((10, [2, 6, 11, 19]), (10, [2, 6, 7, 11, 19])),
    ((10, [2, 6, 10, 19]), (10, [2, 6, 10, 11, 19])),
    ((10, [2, 6, 10, 18]), (10, [2, 6, 10, 18, 19])),
    ((14, [2, 7, 11, 31]), (14, [2, 3, 7, 11, 31])),
    ((14, [2, 6, 11, 31]), (14, [2, 6, 7, 11, 31])),
    ((14, [2, 6, 10, 31]), (14, [2, 6, 10, 11, 31])),
    ((14, [2, 6, 10, 30]), (14, [2, 6, 10, 30, 31])),
    ((18, [0, 5, 13, 29]), (18, [0, 1, 5, 13, 29])),
    ((18, [0, 4, 13, 29]), (18, [0, 4, 5, 13, 29])),
    ((18, [0, 4, 12, 29]), (18, [0, 4, 12, 13, 29])),
    ((21, [2, 11, 15, 31]), (21, [2, 3, 11, 15, 31])),
    ((21, [2, 10, 15, 31]), (21, [2, 10, 11, 15, 31])),
    ((21, [2, 10, 14, 31]), (21, [2, 10, 14, 15, 31])),
    ((21, [2, 10, 14, 30]), (21, [2, 10, 14, 30, 31])),
    ((24, [2, 7, 19, 31]), (24, [2, 3, 7, 19, 31])),
    ((24, [2, 6, 19, 31]), (24, [2, 6, 7, 19, 31])),
    ((24, [2, 6, 18, 31]), (24, [2, 6, 18, 19, 31])),
    ((24, [2, 6, 18, 30]), (24, [2, 6, 18, 30, 31])),
    ((25, [0, 8, 16, 29]), (25, [0, 8, 16, 28, 29])),
    ((25, [2, 11, 19, 31]), (25, [2, 3, 11, 19, 31])),
    ((25, [2, 10, 19, 31]), (25, [2, 10, 11, 19, 31])),
    ((25, [2, 10, 18, 31]), (25, [2, 10, 18, 19, 31])),
    ((25, [2, 10, 18, 30]), (25, [2, 10, 18, 30, 31])),
    ((29, [2, 11, 15, 35]), (29, [2, 3, 11, 15, 35])),
    ((29, [2, 10, 15, 35]), (29, [2, 10, 11, 15, 35])),
    ((29, [2, 10, 14, 35]), (29, [2, 10, 14, 15, 35])),
    ((29, [2, 10, 14, 34]), (29, [2, 10, 14, 34, 35])),
    ((33, [2, 11, 31, 35]), (33, [2, 3, 11, 31, 35])),
    ((33, [2, 10, 31, 35]), (33, [2, 10, 11, 31, 35])),
    ((33, [2, 10, 30, 35]), (33, [2, 10, 30, 31, 35])),
    ((33, [2, 10, 30, 34]), (33, [2, 10, 30, 34, 35])),
    ((34, [0, 12, 28, 33]), (34, [0, 12, 28, 32, 33])),
    ((34, [2, 15, 31, 35]), (34, [2, 3, 15, 31, 35])),
    ((35, [0, 12, 28, 33]), (35, [0, 12, 28, 32, 33])),
    ((10, [1, 6, 10, 18]), (10, [1, 2, 6, 10, 18])),
    ((10, [1, 5, 10, 18]), (10, [1, 5, 6, 10, 18])),
    ((10, [1, 5, 9, 18]), (10, [1, 5, 9, 10, 18])), ((10, [1, 5, 9, 17]), (10, [1, 5, 9, 17, 18])),
    ((14, [1, 6, 10, 30]), (14, [1, 2, 6, 10, 30])),
    ((14, [1, 5, 10, 30]), (14, [1, 5, 6, 10, 30])),
    ((14, [1, 5, 9, 30]), (14, [1, 5, 9, 10, 30])), ((14, [1, 5, 9, 29]), (14, [1, 5, 9, 29, 30])),
    ((21, [1, 10, 14, 30]), (21, [1, 2, 10, 14, 30])),
    ((21, [1, 9, 14, 30]), (21, [1, 9, 10, 14, 30])),
    ((21, [1, 9, 13, 30]), (21, [1, 9, 13, 14, 30])),
    ((21, [1, 9, 13, 29]), (21, [1, 9, 13, 29, 30])),
    ((24, [1, 6, 18, 30]), (24, [1, 2, 6, 18, 30])),
    ((24, [1, 5, 18, 30]), (24, [1, 5, 6, 18, 30])),
    ((24, [1, 5, 17, 30]), (24, [1, 5, 17, 18, 30])),
    ((24, [1, 5, 17, 29]), (24, [1, 5, 17, 29, 30])),
    ((25, [0, 8, 17, 29]), (25, [0, 8, 16, 17, 29])),
    ((25, [1, 10, 18, 30]), (25, [1, 2, 10, 18, 30])),
    ((25, [1, 9, 18, 30]), (25, [1, 9, 10, 18, 30])),
    ((25, [1, 9, 17, 30]), (25, [1, 9, 17, 18, 30])),
    ((25, [1, 9, 17, 29]), (25, [1, 9, 17, 29, 30])),
    ((29, [1, 10, 14, 34]), (29, [1, 2, 10, 14, 34])),
    ((29, [1, 9, 14, 34]), (29, [1, 9, 10, 14, 34])),
    ((29, [1, 9, 13, 34]), (29, [1, 9, 13, 14, 34])),
    ((29, [1, 9, 13, 33]), (29, [1, 9, 13, 33, 34])),
    ((33, [1, 10, 30, 34]), (33, [1, 2, 10, 30, 34])),
    ((33, [1, 9, 30, 34]), (33, [1, 9, 10, 30, 34])),
    ((33, [1, 9, 29, 34]), (33, [1, 9, 29, 30, 34])),
    ((33, [1, 9, 29, 33]), (33, [1, 9, 29, 33, 34])),
    ((34, [0, 12, 29, 33]), (34, [0, 12, 28, 29, 33])),
    ((13, [1, 5, 10, 30]), (13, [1, 5, 9, 10, 30])),
    ((13, [1, 5, 9, 29]), (13, [1, 5, 9, 29, 30])), ((9, [1, 5, 9, 13]), (36, [1, 5, 9, 13, 29])),
    ((9, [1, 5, 9, 14]), (36, [1, 5, 9, 14, 30])), ((9, [1, 5, 10, 14]), (36, [1, 5, 10, 14, 30])),
    ((22, [1, 9, 13, 29]), (37, [1, 5, 9, 13, 29])),
    ((22, [1, 9, 14, 30]), (37, [1, 5, 9, 14, 30])),
    ((22, [1, 10, 14, 30]), (37, [1, 5, 10, 14, 30])),
    ((9, [1, 6, 10, 14]), (37, [1, 6, 10, 14, 30])),
    ((23, [1, 5, 17, 29]), (38, [1, 5, 9, 17, 29])),
    ((35, [1, 13, 29, 33]), (47, [1, 9, 13, 29, 33])),
    ((35, [1, 14, 30, 34]), (47, [1, 9, 14, 30, 34])),
    ((9, [2, 6, 10, 14]), (9, [1, 2, 6, 10, 14])),
    ((35, [2, 14, 30, 34]), (35, [1, 2, 14, 30, 34])),
    ((35, [2, 14, 30, 35]), (35, [2, 14, 30, 34, 35])),
    ((13, [2, 6, 10, 30]), (36, [2, 6, 10, 14, 30])),
    ((23, [2, 6, 18, 30]), (38, [2, 6, 10, 18, 30])),
    ((3, [0, 4, 28, 29]), (13, [0, 4, 8, 28, 29])),
    ((15, [0, 4, 12, 29]), (15, [0, 4, 12, 28, 29])),
    ((23, [0, 4, 17, 29]), (38, [0, 4, 8, 17, 29])),
    ((4, [2, 6, 30, 31]), (13, [2, 6, 10, 30, 31])),
    ((23, [2, 6, 19, 31]), (38, [2, 6, 10, 19, 31])),
    ((32, [1, 5, 29, 34]), (32, [1, 5, 29, 30, 34])),
    ((7, [0, 4, 32, 33]), (28, [0, 4, 12, 32, 33])),
    ((32, [0, 4, 28, 33]), (32, [0, 4, 28, 32, 33])),
    ((32, [0, 4, 29, 33]), (44, [0, 4, 12, 29, 33])),
    ((27, [0, 4, 12, 33]), (45, [0, 4, 12, 28, 33])),
    ((17, [2, 6, 14, 31]), (17, [2, 6, 14, 30, 31])),
    ((20, [2, 6, 14, 31]), (20, [2, 6, 14, 30, 31])),
    ((35, [2, 14, 31, 35]), (35, [2, 14, 30, 31, 35])),
    ((5, [2, 3, 15, 31]), (35, [2, 3, 15, 31, 35])),
    ((5, [2, 14, 15, 31]), (35, [2, 14, 15, 31, 35])),
    ((17, [2, 6, 15, 31]), (17, [2, 6, 14, 15, 31])),
    ((32, [2, 6, 30, 35]), (32, [2, 6, 30, 31, 35])),
    ((27, [2, 6, 15, 35]), (45, [2, 6, 15, 31, 35])),
    ((20, [2, 6, 15, 31]), (20, [2, 6, 14, 15, 31])),
    ((11, [2, 6, 14, 18]), (40, [2, 6, 14, 18, 30])),
    ((12, [2, 6, 14, 18]), (41, [2, 6, 14, 18, 30])),
    ((11, [2, 6, 15, 19]), (40, [2, 6, 15, 19, 31])),
    ((1, [2, 3, 7, 15]), (20, [2, 3, 7, 15, 31])), ((1, [2, 6, 7, 15]), (20, [2, 6, 7, 15, 31])),
    ((31, [2, 15, 19, 35]), (42, [2, 6, 15, 19, 35])),
    ((6, [0, 1, 13, 29]), (35, [0, 1, 13, 29, 33])), ((9, [0, 4, 9, 13]), (9, [0, 4, 8, 9, 13])),
    ((0, [0, 4, 12, 13]), (9, [0, 4, 8, 12, 13])),
    ((15, [0, 4, 13, 29]), (15, [0, 4, 12, 13, 29])),
    ((27, [0, 4, 13, 33]), (27, [0, 4, 12, 13, 33])),
    ((11, [0, 4, 13, 17]), (40, [0, 4, 13, 17, 29])),
    ((31, [0, 13, 17, 33]), (42, [0, 4, 13, 17, 33])),
    ((11, [1, 5, 13, 17]), (40, [1, 5, 13, 17, 29])),
    ((12, [1, 5, 13, 17]), (41, [1, 5, 13, 17, 29])),
    ((30, [1, 6, 18, 34]), (30, [1, 5, 6, 18, 34])),
    ((32, [1, 6, 30, 34]), (32, [1, 5, 6, 30, 34])), ((7, [1, 2, 6, 34]), (32, [1, 2, 6, 30, 34])),
    ((7, [2, 6, 34, 35]), (32, [2, 6, 30, 34, 35])), ((9, [0, 5, 9, 13]), (9, [0, 4, 5, 9, 13])),
    ((0, [0, 1, 5, 13]), (9, [0, 1, 5, 9, 13])), ((30, [0, 5, 17, 33]), (30, [0, 4, 5, 17, 33])),
    ((32, [0, 5, 29, 33]), (32, [0, 4, 5, 29, 33])), ((7, [0, 1, 5, 33]), (32, [0, 1, 5, 29, 33])),
    ((7, [1, 5, 33, 34]), (32, [1, 5, 29, 33, 34])),
    ((8, [0, 1, 17, 33]), (30, [0, 1, 5, 17, 33])),
    ((8, [1, 17, 18, 34]), (30, [1, 5, 17, 18, 34])),
    ((8, [1, 17, 33, 34]), (30, [1, 5, 17, 33, 34])),
    ((8, [1, 2, 18, 34]), (30, [1, 2, 6, 18, 34])),
    ((8, [2, 18, 19, 35]), (30, [2, 6, 18, 19, 35])),
    ((8, [2, 18, 34, 35]), (30, [2, 6, 18, 34, 35]))]

/-- The combination of unknowns recorded for a simplex. -/
def lookup (T : List ((Fin 48 × List ℕ) × ℕ)) (l : Fin 48 × List ℕ) : Option ℕ :=
  (T.find? fun e => e.1 == l).map Prod.snd

/-- Whether a face is the wanted simplex, and the combination it contributes otherwise. -/
def faceTerm (T : List ((Fin 48 × List ℕ) × ℕ)) (l : Fin 48 × List ℕ) (g : Fin 48)
    (w : List ℕ) : Option (Bool × ℕ) :=
  if admissible 3 g w then
    match normalise g w with
    | none => some (false, 0)
    | some h => if (h, w) == l then some (true, 0) else (lookup T (h, w)).map (false, ·)
  else none

/-- The sum of the terms of some faces. -/
def sumTerms (T : List ((Fin 48 × List ℕ) × ℕ)) (l : Fin 48 × List ℕ) (g : Fin 48) :
    List (List ℕ) → Option (Bool × ℕ)
  | [] => some (false, 0)
  | w :: ws => match faceTerm T l g w, sumTerms T l g ws with
    | some (b, m), some (b', m') => some (b ^^ b', m ^^^ m')
    | _, _ => none

/-- The combinations of all derived simplices, if every derivation is valid. -/
def derive (T : List ((Fin 48 × List ℕ) × ℕ)) :
    List ((Fin 48 × List ℕ) × (Fin 48 × List ℕ)) → Option (List ((Fin 48 × List ℕ) × ℕ))
  | [] => some T
  | (l, e) :: rest =>
    match sumTerms T l e.1
        ((List.finRange 5).map fun i => chooseCorners e.2 (Fin.succAbove i)) with
    | some (true, m) => derive ((l, m) :: T) rest
    | _ => none

/-- The combinations of the unknowns and the derived simplices. -/
def valueTable : List ((Fin 48 × List ℕ) × ℕ) :=
  (derive (unknowns.zipIdx.map fun p => (p.1, 2 ^ p.2)) derivations).getD []

/-- The simplices of the twelve top generators. -/
def topSimplices : List (Fin 48 × List ℕ) :=
  ((List.finRange 48).filter fun g => decide (36 ≤ g.1)).flatMap fun g =>
    (tops g).map (g, ·)

/-- The sets of four positions of the square. -/
def quads : List (Finset (Fin 6)) :=
  ((List.finRange 6).sublistsLen 4).map List.toFinset

/-- The positions left when a set of two is left out, in increasing order. -/
def keep (A : Finset (Fin 6)) (j : Fin 4) : Fin 6 :=
  ((List.finRange 6).filter fun i => decide (i ∉ A)).getD j 0

/-- The two combinations whose product is one term of the square. -/
def cupTerm (g : Fin 48) (vs : List ℕ) (U : Finset (Fin 6)) : Option (ℕ × ℕ) :=
  if (CupI.part U false).card = 2 ∧ (CupI.part U true).card = 2 then
    let A := chooseCorners vs (keep (CupI.part U false))
    let B := chooseCorners vs (keep (CupI.part U true))
    if admissible 3 g A && admissible 3 g B then
      match normalise g A, normalise g B with
      | some h, some h' => match lookup valueTable (h, A), lookup valueTable (h', B) with
        | some a, some b => some (a, b)
        | _, _ => none
      | _, _ => some (0, 0)
    else none
  else some (0, 0)

/-- All terms of the square on the top simplices. -/
def cupTerms : List (Option (ℕ × ℕ)) :=
  topSimplices.flatMap fun s => quads.map fun U => cupTerm s.1 s.2 U

/-- The row of an unknown in the quadratic form of the square. -/
def formRow (terms : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  (terms.filter fun t => t.1.testBit i).foldr (fun t m => t.2 ^^^ m) 0

/-- The combination of the first prism. -/
def firstPrism : Option ℕ :=
  (tops 0).foldr (fun w m => match lookup valueTable (0, w), m with
    | some a, some b => some (a ^^^ b)
    | _, _ => none) (some 0)

/-- The faces of the top simplices that are not at the base point, in their lowest places. -/
def topFaces : List (Fin 48 × List ℕ) :=
  topSimplices.flatMap fun s => (List.finRange 6).filterMap fun i =>
    (normalise s.1 (chooseCorners s.2 (Fin.succAbove i))).map
      (·, chooseCorners s.2 (Fin.succAbove i))

/-- What is left of a list when equal entries cancel in pairs. -/
def oddPart (L : List (Fin 48 × List ℕ)) : List (Fin 48 × List ℕ) :=
  L.foldr (fun l acc => if acc.contains l then acc.erase l else l :: acc) []

/-- The derivations succeed. -/
theorem derive_ne_none :
    (derive (unknowns.zipIdx.map fun p => (p.1, 2 ^ p.2)) derivations).isSome := by
  decide +kernel

/-- Every term of the product has a derived value. -/
theorem cupTerms_ne_none : cupTerms.all Option.isSome := by decide +kernel

/-- The three simplices of the first prism. -/
theorem tops_zero : tops 0 = [[0, 1, 5, 13], [0, 4, 5, 13], [0, 4, 12, 13]] := by decide +kernel

/-- The quadratic form is symmetric off the diagonal and its diagonal is the first prism. -/
theorem form_eq_firstPrism : ∃ m, firstPrism = some m ∧
    ∀ i < unknowns.length, ∀ j < unknowns.length,
      (formRow cupTerms.reduceOption i).testBit j =
        if i = j then m.testBit i else (formRow cupTerms.reduceOption j).testBit i := by
  refine ⟨firstPrism.getD 0, ?_, ?_⟩ <;> decide +kernel

/-- Every face of a top simplex is admissible. -/
theorem topSimplices_admissible : topSimplices.all (fun s => (List.finRange 6).all fun i =>
    admissible 4 s.1 (chooseCorners s.2 (Fin.succAbove i))) := by
  decide +kernel

/-- The faces of the top simplices cancel in pairs. -/
theorem oddPart_topFaces : oddPart topFaces = [] := by decide +kernel

/-- The listed quadruples are all sets of four corners. -/
theorem quads_eq : Finset.powersetCard 4 (Finset.univ : Finset (Fin 6)) = quads.toFinset ∧
    quads.Nodup := by
  decide +kernel

/-- The retained corners increase and avoid the removed pair. -/
theorem keep_spec : ∀ A : Finset (Fin 6), A.card = 2 →
    (∀ j, keep A j ∈ Aᶜ) ∧ ∀ i j, i < j → keep A i < keep A j := by
  decide +kernel

end Canon.LinkHomology.SquareTable

end
