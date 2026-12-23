/-
The cells of the homotopy colimit over the category `2^n_+`.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.ChainCell
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Cells

/-!
# The cells of the homotopy colimit over the category `2^n_+`

Let `H` be a homotopy coherent diagram of compact Hausdorff spaces on the category `2^n_+`, with a
point at the further object `∗`. For a vertex `u` other than `0 = (0, …, 0)` the cells of `u` at the
vertex `0` and at `∗` agree where the number in `[0, 1]` is `1`, and make up one cell: the product
of `[0, 1]`, of the permutohedron on the coordinates of `u` that are `1`, and of the space at `u`.
The homotopy colimit is built from these cells and from the space at `0`.

## Main definitions

* `StatementNotions.KhovanovFlow.coneCell H u`: the map of the cell at `u`.

## Main results

* `StatementNotions.KhovanovFlow.coneCell_glue`: the cell over a facet of the permutohedron.
-/

universe w

open CategoryTheory Burnside Burnside.CubePlus HomotopyCoherentDiagram

namespace StatementNotions.KhovanovFlow

variable {n : ℕ}

/-- The morphism of `2^n_+` from a vertex to `(0, …, 0)`. -/
def plusBottom (u : Cube n) : vertex u ⟶ vertex (bottom n) :=
  ⟨⟨⟨toBottom u⟩⟩⟩

/-- The morphism of `2^n_+` from a vertex other than `(0, …, 0)` to `∗`. -/
def toStar {u : Cube n} (hu : u ≠ bottom n) : vertex u ⟶ (star : CubePlus n) :=
  ⟨⟨hu⟩⟩

variable {X : CubePlus n → Type w} [∀ c, TopologicalSpace (X c)] {pt : ∀ c, X c}
  (H : HomotopyCoherentDiagram X pt) [∀ c, T2Space (X c)] [∀ c, CompactSpace (X c)]

/-- The cells at the vertex `(0, …, 0)` and at `∗` agree where the number in `[0, 1]` is `1`. -/
theorem chainCell_one {u : Cube n} (hu : u ≠ bottom n) (hu' : vertex u ≠ vertex (bottom n))
    (hu'' : vertex u ≠ star) (x : permutohedron (dropped u (bottom n))) (a : X (vertex u)) :
    chainCell H (plusBottom u) hu' ((1, x), a) = chainCell H (toStar hu) hu'' ((1, x), a) := by
  obtain ⟨p, t, hp, h0, -, hx, ht⟩ := exists_plusPoint_eq (plusBottom u) hu' 1 x
  cases p with
  | nil => exact absurd h0 (lt_irrefl 0)
  | @cons y _ p f =>
    have hp' := (noIdentity_cons p f).mp hp
    obtain ⟨v, rfl⟩ := exists_eq_vertex f hp'.2
    have hv : v ≠ bottom n := fun h => hp'.2 (congrArg vertex h) (Subsingleton.elim _ _)
    have hq : NoIdentity (p.cons (toStar hv)) :=
      (noIdentity_cons _ _).mpr ⟨hp'.1, fun h => nomatch h⟩
    rw [chainCell_eq H _ hu' hp ht hx, chainCell_eq H _ hu'' hq ht hx]
    exact (Hocolim.mk_one_last H p f t a ht).trans
      (Hocolim.mk_one_last H p (toStar hv) t a ht).symm

/-- Twice a number in `[0, 1]`, cut off at `1`. -/
noncomputable def double (s : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (2 * (s : ℝ))

theorem continuous_double : Continuous double :=
  continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)

theorem double_of_le {s : unitInterval} (h : (s : ℝ) ≤ 1 / 2) : (double s : ℝ) = 2 * s :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by linarith [s.2.1], by linarith⟩)

theorem double_of_ge {s : unitInterval} (h : 1 / 2 ≤ (s : ℝ)) : double s = 1 :=
  Set.projIcc_of_right_le zero_le_one (by linarith)

theorem double_zero : double 0 = 0 :=
  Subtype.ext ((double_of_le (by norm_num)).trans (mul_zero _))

/-- The cells at a vertex `u` with a factor `A`: the product of `[0, 1]`, or of the point `0` for
`u = (0, …, 0)`, of the permutohedron on the coordinates of `u` that are `1`, and of `A`. -/
abbrev Cone (u : Cube n) (A : Type*) : Type _ :=
  {s : unitInterval // u = bottom n → s = 0} × permutohedron (dropped u (bottom n)) × A

open Classical in
/-- **The map of the cell at a vertex `u`** of the homotopy colimit. For `u ≠ 0` its first half is
the cell of `u` at the vertex `0` and its second half that at `∗`. -/
noncomputable def coneCell (u : Cube n) : C(Cone u (X (vertex u)), (Hocolim H).right) :=
  if hu : u = bottom n then
    ⟨fun y => Hocolim.mk H (Quiver.Path.nil : Quiver.Path (vertex u) (vertex u))
      (fun j => j.elim0) y.2.2, (Hocolim.continuous_mk_nil H _).comp continuous_snd.snd⟩
  else
    ⟨fun y => if (y.1.1 : ℝ) ≤ 1 / 2 then
        chainCell H (plusBottom u) (fun h => hu (Option.some.inj h)) ((double y.1, y.2.1), y.2.2)
      else chainCell H (toStar hu) (fun h => nomatch h)
        ((double (unitInterval.symm y.1), y.2.1), y.2.2), by
      have := continuous_double
      refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
        fun y hy => ?_
      rw [double_of_ge hy.ge, double_of_ge (by rw [unitInterval.coe_symm_eq, hy]; norm_num)]
      exact chainCell_one H hu _ _ _ _⟩

/-- The cell at the vertex `0`. -/
theorem coneCell_bottom (y : Cone (bottom n) (X (vertex (bottom n)))) :
    coneCell H (bottom n) y =
      Hocolim.mk H (Quiver.Path.nil : Quiver.Path (vertex (bottom n)) (vertex (bottom n)))
        (fun j => j.elim0) y.2.2 := by
  rw [coneCell, dif_pos rfl]
  rfl

section

variable {u : Cube n} (hu : u ≠ bottom n)

/-- The first half of a cell. -/
theorem coneCell_of_le (hu' : vertex u ≠ vertex (bottom n)) {y : Cone u (X (vertex u))}
    (h : (y.1.1 : ℝ) ≤ 1 / 2) :
    coneCell H u y = chainCell H (plusBottom u) hu' ((double y.1, y.2.1), y.2.2) := by
  rw [coneCell, dif_neg fun h => hu' (congrArg vertex h)]
  exact if_pos h

/-- The second half of a cell. -/
theorem coneCell_of_ge (hu' : vertex u ≠ star) {y : Cone u (X (vertex u))}
    (h : 1 / 2 ≤ (y.1.1 : ℝ)) : coneCell H u y =
      chainCell H (toStar hu) hu' ((double (unitInterval.symm y.1), y.2.1), y.2.2) := by
  rcases h.eq_or_lt with h | h
  · rw [coneCell_of_le H (fun h => hu (Option.some.inj h)) h.ge, double_of_ge h.le,
      double_of_ge (by rw [unitInterval.coe_symm_eq, ← h]; norm_num)]
    exact chainCell_one H hu _ _ _ _
  · rw [coneCell, dif_neg hu]
    exact if_neg h.not_ge

end

/-- The points of a cell over the base point are the base point. -/
theorem coneCell_pt (u : Cube n) (s : {s : unitInterval // u = bottom n → s = 0})
    (x : permutohedron (dropped u (bottom n))) :
    coneCell H u (s, x, pt (vertex u)) = (Hocolim H).pt := by
  by_cases hu : u = bottom n
  · subst hu
    exact (coneCell_bottom H _).trans (Hocolim.mk_base H _ _)
  · rcases le_total (s.1 : ℝ) (1 / 2) with h | h
    · exact (coneCell_of_le H (fun h => hu (Option.some.inj h)) h).trans (chainCell_pt H _ _ _ _)
    · exact (coneCell_of_ge H hu (fun h => nomatch h) h).trans (chainCell_pt H _ _ _ _)

/-- The end of a cell is the base point, if the space at `∗` is a point. -/
theorem coneCell_one [Subsingleton (X star)] {u : Cube n} (y : Cone u (X (vertex u)))
    (h : y.1.1 = 1) : coneCell H u y = (Hocolim H).pt := by
  have hu : u ≠ bottom n := fun hu => zero_ne_one ((y.1.2 hu).symm.trans h)
  obtain ⟨p, t, hp, -, -, hx, -⟩ := exists_plusPoint_eq (toStar hu) (fun h => nomatch h) 0 y.2.1
  rw [coneCell_of_ge H hu (fun h => nomatch h) (by rw [h]; norm_num), h, unitInterval.symm_one,
    double_zero, ← hx,
    chainCell_zero H _ _ p hp, Subsingleton.elim (H.map p _) (pt star)]
  exact Hocolim.mk_base H _ _

/-- A nonempty sequence of non-identity morphisms does not start at `(0, …, 0)`. -/
theorem ne_bottom_of_path {u : Cube n} {z : CubePlus n} (p : Quiver.Path (vertex u) z)
    (hp : NoIdentity p) (h0 : 0 < p.length) : u ≠ bottom n := by
  rintro rfl
  have hl := length_mapPath p
  obtain ⟨i, hi⟩ := dropped_nonempty_of_path (u := bottom n) ((toCube n).toPrefunctor.mapPath p)
    (noIdentity_mapPath p hp) (h0.trans_eq hl.symm)
  exact (Bool.false_le _).not_gt (Finset.mem_filter.mp hi).2

/-- **The points of a cell over a facet of the permutohedron** are points of a smaller cell. -/
theorem coneCell_glue {u v : Cube n} {p : Quiver.Path (vertex u) (vertex v)} (hp : NoIdentity p)
    (h0 : 0 < p.length) (t : ℕ → unitInterval) {s : {s : unitInterval // u = bottom n → s = 0}}
    {s' : {s : unitInterval // v = bottom n → s = 0}} (hs : s.1 = s'.1)
    {c : permutohedron (dropped u (bottom n))} {x : permutohedron (dropped v (bottom n))}
    (hc : c.1 = StatementNotions.glue (dropped u v) (dropped v (bottom n)) (plusPoint p t) x)
    (a : X (vertex u)) :
    coneCell H u (s, c, a) = coneCell H v (s', x, H.map p (fun j => t j, a)) := by
  have hu := ne_bottom_of_path p hp h0
  by_cases hv : v = bottom n
  · subst hv
    have h : c = plusPoint p t := by
      refine Subtype.ext (hc.trans ?_)
      have hx : x.1 = 0 :=
        funext fun i => x.2.1 i (by rw [dropped_self]; exact Finset.notMem_empty i)
      rw [hx, dropped_self]
      exact glue_empty_right (plusPoint p t).2
    rw [s'.2 rfl] at hs
    rw [coneCell_bottom, coneCell_of_le H (fun h => hu (Option.some.inj h)) (by rw [hs]; norm_num),
      h, hs, double_zero]
    exact chainCell_zero H _ _ p hp t a
  · obtain ⟨s, hs₀⟩ := s
    obtain ⟨s', hs'⟩ := s'
    obtain rfl : s = s' := hs
    rcases le_total (s : ℝ) (1 / 2) with h | h
    · rw [coneCell_of_le H (fun h => hu (Option.some.inj h)) h,
        coneCell_of_le H (fun h => hv (Option.some.inj h)) h]
      exact chainCell_glue H (plusBottom u) _ (plusBottom v) _ hp h0 t (double s) x c hc a
    · rw [coneCell_of_ge H hu (fun h => nomatch h) h, coneCell_of_ge H hv (fun h => nomatch h) h]
      exact chainCell_glue H (toStar hu) _ (toStar hv) _ hp h0 t (double (unitInterval.symm s)) x c
        hc a

end StatementNotions.KhovanovFlow
