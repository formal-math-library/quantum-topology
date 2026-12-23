/-
Systems of discs in the category of chains of a category of oriented families.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Between

/-!
# Systems of discs

A system of discs is a choice of morphisms between sequences of intervals, one for each generating
disc of an open theory, that satisfies the relations between these discs. It is what a monoidal
functor from the category of open surfaces to chains is determined by.

## Main definitions

* `StatementNotions.OpenModuli.Universal.relationTerm`: a disc feeding another disc.
* `StatementNotions.OpenModuli.Universal.relationSum`: the A∞ relation on a path.
* `StatementNotions.OpenModuli.Universal.DiscSystem`: systems of discs.
-/

universe u

noncomputable section

namespace StatementNotions.OpenModuli.Universal

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory ChainFactorization OrientedCategory
  ChainFactorization.DerivedExtension

variable {L : Type u} {S : OrientedCategory L} {K : Type u} [CommRing K] {d : ℤ}

section Terms

variable (disc : ∀ g : Disc L, (sequence g.source : ChainCategory S K d) ⟶ sequence g.target)

/-- The disc of the block of `s` intervals at position `r` feeding the disc of the path that is
left. -/
def relationTerm (P : List L) (hP : 3 ≤ P.length) (r s : ℕ) (h : r + s < P.length) (hs : 2 ≤ s)
    (hs' : s + 2 ≤ P.length) : (sequence (Disc.mult P hP).source : ChainCategory S K d) ⟶
      sequence (Disc.mult P hP).target :=
  let g : Disc L := .mult (block P r s) (length_block P r s h hs)
  let g' : Disc L := .mult (outer P r s) (length_outer P r s h hs')
  same (show (Disc.mult P hP).source =
      (arcs (P.take (r + 1)) ++ g.source) ++ arcs (P.drop (r + s)) from arcs_eq_block P r s h) ≫
    between (arcs (P.take (r + 1))) (disc g) (arcs (P.drop (r + s))) ≫
      same (show (arcs (P.take (r + 1)) ++ g.target) ++ arcs (P.drop (r + s)) = g'.source from
        arcs_outer P r s h) ≫ disc g' ≫
          same (show g'.target = (Disc.mult P hP).target from span_outer P r s h _ _)

/-- A morphism to one interval feeding the pairing with the opposite interval. -/
def closing {a : List (L × L)} {p q : L}
    (f : (sequence a : ChainCategory S K d) ⟶ sequence [(p, q)]) :
    (sequence (a ++ [(q, p)]) : ChainCategory S K d) ⟶ sequence [] :=
  same (show a ++ [(q, p)] = ([] ++ a) ++ [(q, p)] from rfl) ≫ between [] f [(q, p)] ≫
    same (show ([] ++ [(p, q)]) ++ [(q, p)] = (Disc.pairing p q).source from rfl) ≫
      disc (.pairing p q) ≫ same (show (Disc.pairing p q).target = [] from rfl)

/-- The disc of a path feeding the pairing with the interval that closes it. -/
def closedDisc (P : List L) (h : 3 ≤ P.length) (hP : P ≠ []) :
    (sequence (arcs P ++ [(P.getLast hP, P.head hP)]) : ChainCategory S K d) ⟶ sequence [] :=
  closing disc (disc (.mult P h))

theorem closedDisc_eq (P : List L) (h : 3 ≤ P.length) (hP : P ≠ []) : closedDisc disc P h hP =
    same (show arcs P ++ [(P.getLast hP, P.head hP)] =
        ([] ++ (Disc.mult P h).source) ++ [(P.getLast hP, P.head hP)] from rfl) ≫
      between [] (disc (.mult P h)) [(P.getLast hP, P.head hP)] ≫
        same (show ([] ++ (Disc.mult P h).target) ++ [(P.getLast hP, P.head hP)] =
          (Disc.pairing (P.head hP) (P.getLast hP)).source from rfl) ≫
            disc (.pairing (P.head hP) (P.getLast hP)) ≫
              same (show (Disc.pairing (P.head hP) (P.getLast hP)).target = [] from rfl) :=
  rfl

/-- The unit at the object of index `i` feeding the disc of a path. -/
def unitDisc (P : List L) (h : 3 ≤ P.length) (i : ℕ) (hi : i + 1 < P.length)
    (e : P[i] = P[i + 1]) : (sequence (arcs (P.take (i + 1)) ++ arcs (P.drop (i + 1))) :
      ChainCategory S K d) ⟶ sequence (Disc.mult P h).target :=
  let g : Disc L := .unit P[i]
  same (show arcs (P.take (i + 1)) ++ arcs (P.drop (i + 1)) =
      (arcs (P.take (i + 1)) ++ g.source) ++ arcs (P.drop (i + 1)) from
        congrArg (· ++ _) (List.append_nil _).symm) ≫
    between (arcs (P.take (i + 1))) (disc g) (arcs (P.drop (i + 1))) ≫
      same (show (arcs (P.take (i + 1)) ++ g.target) ++ arcs (P.drop (i + 1)) =
        (Disc.mult P h).source from nil_append_arcs_unit P i hi e) ≫ disc (.mult P h)

/-- The summands of the A∞ relation on a path, with signs `(-1)^(r + s t)`, `t` intervals standing
after the block. -/
def relationSum (P : List L) (hP : 3 ≤ P.length) : (sequence (Disc.mult P hP).source :
    ChainCategory S K d) ⟶ sequence (Disc.mult P hP).target :=
  ∑ r ∈ Finset.range P.length, ∑ s ∈ Finset.range P.length,
    if h : r + s < P.length ∧ 2 ≤ s ∧ s + 2 ≤ P.length then
      (((r : ℤ) + s * ((P.length : ℤ) - 1 - r - s)).negOnePow : ℤ) •
        relationTerm disc P hP r s h.1 h.2.1 h.2.2
    else 0

end Terms

variable (S K d) in
/-- Morphisms that satisfy the relations between the generating discs of an open theory. -/
structure DiscSystem where
  /-- The morphism of a disc. -/
  disc : ∀ g : Disc L, (sequence g.source : ChainCategory S K d) ⟶ sequence g.target
  disc_mem : ∀ g, disc g ∈ homDeg _ _ (g.deg d)
  d_mult : ∀ (P : List L) (hP : 3 ≤ P.length), ChainDGCategory.d _ _ (disc (.mult P hP)) =
    -relationSum disc P hP
  d_unit : ∀ a, ChainDGCategory.d _ _ (disc (.unit a)) = 0
  d_pairing : ∀ a b, ChainDGCategory.d _ _ (disc (.pairing a b)) = 0
  d_copairing : ∀ a b, ChainDGCategory.d _ _ (disc (.copairing a b)) = 0
  unit_right : ∀ a b, unitDisc disc [a, b, b] (by simp) 1 (by simp) rfl =
    same (show arcs [a, b] ++ arcs [b] = (Disc.mult [a, b, b] (by simp)).target from rfl)
  unit_left : ∀ a b, unitDisc disc [a, a, b] (by simp) 0 (by simp) rfl =
    same (show arcs [a] ++ arcs [a, b] = (Disc.mult [a, a, b] (by simp)).target from rfl)
  unit_higher : ∀ (P : List L) (_ : 4 ≤ P.length) (i : ℕ) (hi : i + 1 < P.length)
    (e : P[i] = P[i + 1]), unitDisc disc P (by omega) i hi e = 0
  pairing_swap : ∀ a b, disc (.pairing a b) =
    same (show (Disc.pairing a b).source = [(a, b)] ++ [(b, a)] from rfl) ≫
      perm (IntervalPerm.swap [(a, b)] [(b, a)]) ≫
        same (show [(b, a)] ++ [(a, b)] = (Disc.pairing b a).source from rfl) ≫
          disc (.pairing b a) ≫
            same (show (Disc.pairing b a).target = (Disc.pairing a b).target from rfl)
  zigzag : ∀ a b, same (show [(a, b)] = [(a, b)] ++ (Disc.copairing b a).source from rfl) ≫
    beside [(a, b)] (disc (.copairing b a)) ≫
      same (show [(a, b)] ++ (Disc.copairing b a).target =
        ([] ++ (Disc.pairing a b).source) ++ [(a, b)] from rfl) ≫
        between [] (disc (.pairing a b)) [(a, b)] ≫
          same (show ([] ++ (Disc.pairing a b).target) ++ [(a, b)] = [(a, b)] from rfl) = 𝟙 _
  cyclic : ∀ (a c : L) (P : List L) (h : 3 ≤ (a :: c :: P).length)
    (h' : 3 ≤ ((c :: P) ++ [a]).length), closedDisc disc (a :: c :: P) h (List.cons_ne_nil _ _) =
      ((P.length : ℤ) + 1).negOnePow •
        (same (show arcs (a :: c :: P) ++ [((a :: c :: P).getLast (List.cons_ne_nil _ _),
            (a :: c :: P).head (List.cons_ne_nil _ _))] =
          ([] ++ arcs (a :: c :: P)) ++ [((a :: c :: P).getLast (List.cons_ne_nil _ _), a)] from
            rfl) ≫ perm (IntervalFunctor.rotateFirst a c P []) ≫
          same (show ([] ++ arcs ((c :: P) ++ [a])) ++ [(((c :: P) ++ [a]).getLast (by simp), c)] =
            arcs ((c :: P) ++ [a]) ++ [(((c :: P) ++ [a]).getLast (by simp),
              ((c :: P) ++ [a]).head (by simp))] from rfl) ≫
            closedDisc disc ((c :: P) ++ [a]) h' (by simp))

end StatementNotions.OpenModuli.Universal

end
