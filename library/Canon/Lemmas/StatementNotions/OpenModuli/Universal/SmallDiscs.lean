/-
The discs with at most three intervals and their relations.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Contraction
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.GeneratingDiscs

/-!
# The small discs

The discs with at most three intervals have only one filling system. Their chains satisfy the
relations of units, pairings and products strictly, because discs with the same order of their open
boundaries are isomorphic.

## Main definitions

* `StatementNotions.OpenModuli.Universal.smallDisc`: the chains of the small discs.

## Main results

* `StatementNotions.OpenModuli.Universal.smallDisc_zigzag`, `smallDisc_unit_left`,
  `smallDisc_unit_right`, `smallDisc_pairing_swap`, `smallDisc_cyclic`: the relations.
-/

open CategoryTheory ChainFactorization

universe u

noncomputable section

namespace StatementNotions.OpenModuli.Universal

open ChainDGCategory DGSymmetricMonoidalCategory OrientedCategory OrientedSimplicialSet
  FlaggedFamily SurfaceFamily

variable {L : Type u} {V : Type} {K : Type u} [CommRing K] {d : ℤ} {a : List (L × L)}

variable (K d) in
/-- The chains of the discs with at most three intervals. -/
def smallDisc : ∀ g : Disc L,
    (sequence g.source : ChainCategory (fillingFlags (orientationTheory L)) K d) ⟶ sequence g.target
  | .mult [p, q, r] _ => (exists_product p q r).choose
  | .mult _ _ => 0
  | .unit p => (exists_unit p).choose
  | .pairing p q => (exists_pairing p q).choose
  | .copairing p q => vertex (X := sequence []) (Y := sequence [(p, q), (q, p)])
    (exists_zigzag (exists_pairing (K := K) (d := d) q p).choose_spec).choose

section Marks

/-- The marks of the sides of the intervals of a path: the places of its objects. -/
def pathMarks (i : ℕ) (s : Bool) : ℕ := i + s.toNat

/-- The product is a disc whose sides are the three objects. -/
theorem isVertex_mult {P : List L} (hP : P.length = 3) (h : 3 ≤ P.length) :
    IsVertex pathMarks (fun _ s => 2 * s.toNat) (smallDisc K d (.mult P h)) := by
  obtain ⟨p, q, r, rfl⟩ := List.length_eq_three.1 hP
  refine (exists_product p q r).choose_spec.of_eq_imp ?_
  rintro (i | i) (i' | i') s s' h <;> exact congrArg (Fin.ofNat 3) h

/-- The unit is a disc with one side. -/
theorem isVertex_unit (v w : ℕ → Bool → V) (p : L) : IsVertex v w (smallDisc K d (.unit p)) :=
  (exists_unit p).choose_spec.of_eq_imp fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _

/-- The pairing is a disc with two sides. -/
theorem isVertex_pairing (w : ℕ → Bool → Bool) (p q : L) :
    IsVertex (fun i s => s ^^ decide (i ≠ 0)) w (smallDisc K d (.pairing p q)) := by
  have key : ∀ (i i' : Fin 2) s s', (s ^^ decide (i.val ≠ 0)) = (s' ^^ decide (i'.val ≠ 0)) →
    (if s = (i.val = 0) then (1 : Fin 2) else 0) = if s' = (i'.val = 0) then 1 else 0 := by decide
  refine (exists_pairing p q).choose_spec.of_eq_imp ?_
  rintro (i | i) (i' | i') s s' h
  exacts [key i i' s s' h, i'.elim0, i.elim0, i.elim0]

/-- The small discs are the chains of simply connected surfaces. -/
theorem exists_smallDisc_eq {g : Disc L} (hg : IsSmall g) :
    ∃ x : FlaggedFamily (orientationTheory L) (openBoundary g.source) (openBoundary g.target) 0
      (Fin (0 + 1)), SimplyConnectedSpace x.surface.carrier ∧
        smallDisc K d g = vertex (X := sequence g.source) (Y := sequence g.target) x := by
  rcases g with ⟨P, hP⟩ | p | ⟨p, q⟩ | ⟨p, q⟩
  · obtain ⟨x, hx, h⟩ := isVertex_mult (K := K) (d := d) hg hP
    exact ⟨x, hx.isPolygon.simplyConnectedSpace, h⟩
  · obtain ⟨x, hx, h⟩ := isVertex_unit (K := K) (d := d) pathMarks pathMarks p
    exact ⟨x, hx.isPolygon.simplyConnectedSpace, h⟩
  · obtain ⟨x, hx, h⟩ := isVertex_pairing (K := K) (d := d) (fun _ s => s) p q
    exact ⟨x, hx.isPolygon.simplyConnectedSpace, h⟩
  · exact ⟨_, (exists_zigzag (exists_pairing (K := K) (d := d) q p).choose_spec).choose_spec.1, rfl⟩

/-- The degrees of the small discs. -/
theorem smallDisc_mem_homDeg {g : Disc L} (hg : IsSmall g) :
    smallDisc K d g ∈ homDeg _ _ (g.deg d) := by
  obtain ⟨x, hx, h⟩ := exists_smallDisc_eq (K := K) (d := d) hg
  have h1 : g.deg d = d * (1 - (g.target.length : ℤ)) := by
    rcases g with ⟨P, hP⟩ | p | ⟨p, q⟩ | ⟨p, q⟩
    · have : P.length = 3 := hg
      simp [Disc.deg, Disc.target, this]
    all_goals simp [Disc.deg, Disc.target]
  rw [h, h1]
  exact (congrArg (fun n => _ ∈ homDeg _ _ (d * n)) x.surface.degree_of_simplyConnected).mp
    (vertex_mem (X := sequence g.source) (Y := sequence g.target) x)

/-- The small discs are cycles. -/
theorem d_smallDisc {g : Disc L} (hg : IsSmall g) :
    ChainDGCategory.d _ _ (smallDisc K d g) = 0 := by
  obtain ⟨x, -, h⟩ := exists_smallDisc_eq (K := K) (d := d) hg
  rw [h]
  exact boundary_chain _

end Marks

section Relations

/-- The pairing and its inverse form a zigzag. -/
theorem smallDisc_zigzag (p q : L) :
    same (show [(p, q)] = [(p, q)] ++ (Disc.copairing q p).source from rfl) ≫
      beside [(p, q)] (smallDisc K d (.copairing q p)) ≫
        same (show [(p, q)] ++ (Disc.copairing q p).target =
          ([] ++ (Disc.pairing p q).source) ++ [(p, q)] from rfl) ≫
          between [] (smallDisc K d (.pairing p q)) [(p, q)] ≫
            same (show ([] ++ (Disc.pairing p q).target) ++ [(p, q)] = [(p, q)] from rfl) = 𝟙 _ :=
  (exists_zigzag (exists_pairing (K := K) (d := d) p q).choose_spec).choose_spec.2

/-- A unit fed into a product is a disc. -/
theorem exists_isVertex_unitDisc {P : List L} (hP : P.length = 3) (i : ℕ) (hi : i + 1 < P.length)
    (e : P[i] = P[i + 1]) :
    ∃ v w : ℕ → Bool → Option ℕ, IsVertex v w (unitDisc (smallDisc K d) P hP.ge i hi e) := by
  have h := (isVertex_unit (K := K) (d := d) (fun _ _ => none) (fun _ _ => none) P[i]).between_comp
    (c := arcs (P.take (i + 1))) (e := arcs (P.drop (i + 1))) (((isVertex_mult (K := K) (d := d) hP
      hP.ge).map (Option.some_injective ℕ)).of_agree (agree_same_comp
        (nil_append_arcs_unit P i hi e) _)) fun k s k' s' h => by
          rcases k with k | k <;> rcases k' with k' | k' <;> cases h
  exact ⟨_, _, h.of_agree (agree_same_comp _ _)⟩

/-- The right unit law. -/
theorem smallDisc_unit_right (p q : L) :
    unitDisc (smallDisc K d) [p, q, q] (by simp) 1 (by simp) rfl =
      same (show arcs [p, q] ++ arcs [q] = (Disc.mult [p, q, q] (by simp)).target from rfl) := by
  obtain ⟨v, w, h⟩ := exists_isVertex_unitDisc (K := K) (d := d) (P := [p, q, q]) rfl 1 (by simp)
    rfl
  exact h.eq_of_le_two (isVertex_same (x := (p, q)) (y := (p, q)) rfl) le_rfl two_pos

/-- The left unit law. -/
theorem smallDisc_unit_left (p q : L) :
    unitDisc (smallDisc K d) [p, p, q] (by simp) 0 (by simp) rfl =
      same (show arcs [p] ++ arcs [p, q] = (Disc.mult [p, p, q] (by simp)).target from rfl) := by
  obtain ⟨v, w, h⟩ := exists_isVertex_unitDisc (K := K) (d := d) (P := [p, p, q]) rfl 0 (by simp)
    rfl
  exact h.eq_of_le_two (isVertex_same (x := (p, q)) (y := (p, q)) rfl) le_rfl two_pos

/-- The pairing is symmetric. -/
theorem smallDisc_pairing_swap (p q : L) : smallDisc K d (.pairing p q) =
    same (show (Disc.pairing p q).source = [(p, q)] ++ [(q, p)] from rfl) ≫
      perm (IntervalPerm.swap [(p, q)] [(q, p)]) ≫
        same (show [(q, p)] ++ [(p, q)] = (Disc.pairing q p).source from rfl) ≫
          smallDisc K d (.pairing q p) ≫
            same (show (Disc.pairing q p).target = (Disc.pairing p q).target from rfl) := by
  have h := ((isVertex_pairing (K := K) (d := d) (fun _ s => s) q p).of_agree ((agree_same_comp
    (show [(q, p)] ++ [(p, q)] = _ from rfl) _).trans (agree_comp_same _ (show _ = [] from
      rfl)))).perm_comp (IntervalPerm.swap [(p, q)] [(q, p)])
        (v' := fun i s => s ^^ decide (1 - i ≠ 0)) fun i => by fin_cases i <;> rfl
  exact (isVertex_pairing (fun _ s => s) p q).eq_of_le_two (h.of_agree (agree_same_comp _ _)) le_rfl
    two_pos

/-- A disc closed by a pairing. -/
theorem IsVertex.closing {v v' : ℕ → Bool → V} {p q : L}
    {f : (sequence a : ChainCategory (fillingFlags (orientationTheory L)) K d) ⟶ sequence [(p, q)]}
    (hf : IsVertex v v' f) (h : Function.Injective (v' 0)) (w : ℕ → Bool → V) :
    IsVertex (fun i s => if i < a.length then v i s else v' 0 !s) w
      (closing (smallDisc K d) f) := by
  have h1 := hf.between_comp (c := []) (e := [(q, p)]) ((isVertex_pairing (K := K) (d := d)
    (fun _ s => s) p q).map h) (by
      rintro k s (i | i) s' h'
      exacts [⟨_, h'.symm, (congrArg (v' 0) (Bool.xor_false _)).trans h'.symm⟩, i.elim0])
  refine (h1.of_agree ((agree_same_comp _ _).trans ((Agree.refl _).comp ((agree_same_comp _
    _).trans (agree_comp_same _ _))))).congr ?_
  rintro (i | i) s
  · simp only [endMarks, betweenMarks, Sum.elim_inl, List.length_nil, Nat.not_lt_zero, if_false,
      zero_add, Nat.sub_zero]
    split_ifs
    · rfl
    · simp
  · exact i.elim0

/-- A product closed by a pairing is a disc whose sides are the three objects. -/
theorem isVertex_closedDisc (p q r : L) (h : 3 ≤ [p, q, r].length) :
    IsVertex (fun i s => (i + s.toNat) % 3) (fun _ _ => 0)
      (closedDisc (smallDisc K d) [p, q, r] h (List.cons_ne_nil _ _)) := by
  have key : ∀ (i : Fin 3) (s : Bool), (i.val + s.toNat) % 3 =
    if i.val < 2 then pathMarks i s else 2 * (!s).toNat := by decide
  refine ((isVertex_mult (K := K) (d := d) rfl h).closing (p := p) (q := r) (by decide)
    fun _ _ => 0).congr ?_
  rintro (i | i) s
  exacts [key i s, i.elim0]

/-- The product closed by a pairing is cyclic. -/
theorem smallDisc_cyclic (p q r : L) (h : 3 ≤ [p, q, r].length)
    (h' : 3 ≤ ([q, r] ++ [p]).length) :
    closedDisc (smallDisc K d) [p, q, r] h (List.cons_ne_nil _ _) =
      same (show arcs [p, q, r] ++ [(r, p)] = ([] ++ arcs [p, q, r]) ++ [(r, p)] from rfl) ≫
        perm (IntervalFunctor.rotateFirst p q [r] []) ≫
          same (show ([] ++ arcs ([q, r] ++ [p])) ++ [(p, q)] =
            arcs ([q, r] ++ [p]) ++ [(p, q)] from rfl) ≫
            closedDisc (smallDisc K d) ([q, r] ++ [p]) h' (List.cons_ne_nil _ _) := by
  have h1 := ((isVertex_closedDisc (K := K) (d := d) q r p h').of_agree (agree_same_comp (show
    ([] ++ arcs ([q, r] ++ [p])) ++ [(p, q)] = arcs ([q, r] ++ [p]) ++ [(p, q)] from rfl)
      _)).perm_comp (IntervalFunctor.rotateFirst p q [r] [])
        (v' := fun i s => (i + 2 + s.toNat) % 3) (fun i => by
          have key : ∀ (i : Fin 3) (s : Bool), (i.val + 2 + s.toNat) % 3 =
            ((if i.val < 0 then i.val else if i.val = 0 then 0 + 1 + 1 else i.val - 1) +
              s.toNat) % 3 := by decide
          exact (funext (key i)).trans (congrArg (fun k s => (k + Bool.toNat s) % 3)
            (TheoryCalabiYau.pos_rotateFirst p q [r] [] i).symm))
  have h2 : IsVertex (fun i s => (i + s.toNat) % 3) (fun _ _ => 0) _ := h1.of_eq_imp (by
    have key : ∀ (i i' : Fin 3) (s s' : Bool), (i.val + s.toNat) % 3 = (i'.val + s'.toNat) % 3 →
      (i.val + 2 + s.toNat) % 3 = (i'.val + 2 + s'.toNat) % 3 := by decide
    rintro (i | i) (i' | i') s s' h
    exacts [key i i' s s' h, i'.elim0, i.elim0, i.elim0])
  refine (isVertex_closedDisc p q r h).eq_of_marks (h2.of_agree (agree_same_comp _ _)) ?_ le_rfl
    three_pos
  have key : ∀ i : Fin 3, ∃ i' : Fin 3, (i.val + false.toNat) % 3 = (i'.val + true.toNat) % 3 := by
    decide
  rintro (i | i)
  · obtain ⟨i', h⟩ := key i
    exact ⟨.inl i', h⟩
  · exact i.elim0

end Relations

end StatementNotions.OpenModuli.Universal
