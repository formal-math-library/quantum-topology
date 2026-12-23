/-
The homotopy colimit over the category `2^n_+` is built from its cells.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.ConeCell
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Cells

/-!
# The homotopy colimit over the category `2^n_+` is built from its cells

Let `H` be a homotopy coherent diagram of compact Hausdorff spaces on the category `2^n_+` with a
point at the further object `∗`. Every point of the homotopy colimit other than the base point is
the image of exactly one point of the cells of `H` outside their boundaries, because it is given by
exactly one sequence of non-identity morphisms with parameters between `0` and `1`.

## Main definitions

* `StatementNotions.KhovanovFlow.coneBoundary u B`: the boundary of a cell.

## Main results

* `StatementNotions.KhovanovFlow.isCellular_coneCell`: the homotopy colimit is built from the cells.
-/

universe w

open CategoryTheory Burnside Burnside.CubePlus HomotopyCoherentDiagram

namespace StatementNotions.KhovanovFlow

variable {n : ℕ}

/-- The boundary of the cells at `u` with a factor `A`, for a boundary `B` of `A`: the two ends of
`[0, 1]`, the facets of the permutohedron, and `B`. -/
def coneBoundary (u : Cube n) {A : Type*} (B : Set A) : Set (Cone u A) :=
  {y | (u ≠ bottom n ∧ (y.1.1 = 0 ∨ y.1.1 = 1)) ∨
    (∃ T ⊂ dropped u (bottom n), T.Nonempty ∧ slack y.2.1 T = 0) ∨ y.2.2 ∈ B}

/-- A point of the permutohedron outside the facets is the point of a sequence of non-identity
morphisms with a given last parameter, whose other parameters lie between `0` and `1`. -/
theorem exists_plusPoint_eq_of_interior {u : Cube n} {z : CubePlus n} (f : vertex u ⟶ z)
    (hf : vertex u ≠ z) (r : unitInterval) (x : permutohedron (dropped u (toVertex z)))
    (hx : ¬ ∃ T ⊂ dropped u (toVertex z), T.Nonempty ∧ slack x T = 0) :
    ∃ (p : Quiver.Path (vertex u) z) (t : ℕ → unitInterval), NoIdentity p ∧ 0 < p.length ∧
      (∀ j, j + 1 < p.length → 0 < t j ∧ t j < 1) ∧ plusPoint p t = x ∧ t (p.length - 1) = r := by
  obtain ⟨p, t, hp, h0, ht, rfl, hr⟩ := exists_plusPoint_eq f hf r x
  have hl := length_mapPath p
  have h := exists_slack_eq_zero_iff ((toCube n).toPrefunctor.mapPath p) t (noIdentity_mapPath p hp)
    fun j hj => ht j (hj.trans_eq hl)
  exact ⟨p, t, hp, h0, fun j hj => ⟨unitInterval.pos_iff_ne_zero.mpr fun h' =>
    hx (h.mpr ⟨j, hj.trans_eq hl.symm, h'⟩), unitInterval.lt_one_iff_ne_one.mpr (ht j hj)⟩, rfl, hr⟩

/-- An identity at the end does not change the point of a sequence. -/
theorem chainPoint_cons_self {u v : Cube n} (p : Quiver.Path u v) (f : v ⟶ v)
    (t : ℕ → unitInterval) : chainPoint (p.cons f) t = chainPoint p t := by
  rw [chainPoint_cons, dropped_self]
  funext i
  by_cases hi : i ∈ dropped u v
  · simp [StatementNotions.glue, hi]
  · simp [StatementNotions.glue, hi, (chainPoint_mem_permutohedron p t).1 i hi]

open Classical in
/-- The number in `[0, 1]` of a point of a cell, given by a sequence of morphisms to `z` with the
last parameter `r`. -/
noncomputable def level (z : CubePlus n) (r : ℝ) : ℝ :=
  if z = star then 1 - r / 2 else if z = vertex (bottom n) then r / 2 else 1 / 2

theorem level_vertex {u : Cube n} (hu : u ≠ bottom n) (r : ℝ) : level (vertex u) r = 1 / 2 :=
  (if_neg fun h => nomatch h).trans (if_neg fun h => hu (Option.some.inj h))

variable {X : CubePlus n → Type w} [∀ c, TopologicalSpace (X c)] {pt : ∀ c, X c}
  (H : HomotopyCoherentDiagram X pt) [∀ c, T2Space (X c)] [∀ c, CompactSpace (X c)]

/-- A point of a cell outside the boundary is given by a sequence of non-identity morphisms with
parameters between `0` and `1`, which determine it. -/
theorem exists_eq_mk {u : Cube n} {y : Cone u (X (vertex u))}
    (hy : y ∉ coneBoundary u {pt (vertex u)}) :
    ∃ (z : CubePlus n) (p : Quiver.Path (vertex u) z) (t : ℕ → unitInterval), NoIdentity p ∧
      (∀ j, j < p.length → 0 < t j ∧ t j < 1) ∧
      coneCell H u y = Hocolim.mk H p (fun j => t j) y.2.2 ∧
      (u ≠ bottom n → (y.1.1 : ℝ) = level z (t (p.length - 1))) ∧
      y.2.1.1 =
        chainPoint (((toCube n).toPrefunctor.mapPath p).cons (toBottom (toVertex z))) t := by
  obtain ⟨⟨s, hs⟩, x, a⟩ := y
  have hx : ¬ ∃ T ⊂ dropped u (bottom n), T.Nonempty ∧ slack x T = 0 :=
    fun h => hy (Or.inr (Or.inl h))
  -- the parameters, if the last one lies between `0` and `1`
  have hpar : ∀ {l : ℕ} {t : ℕ → unitInterval}, (∀ j, j + 1 < l → 0 < t j ∧ t j < 1) →
      0 < t (l - 1) → t (l - 1) < 1 → ∀ j, j < l → 0 < t j ∧ t j < 1 := fun {l t} h h0 h1 j hj => by
    rcases Nat.lt_or_ge (j + 1) l with hj' | hj'
    · exact h j hj'
    · rw [show j = l - 1 by omega]
      exact ⟨h0, h1⟩
  by_cases hu : u = bottom n
  · subst hu
    refine ⟨vertex (bottom n), Quiver.Path.nil, fun _ => 0, noIdentity_nil _, fun j hj =>
      absurd hj (Nat.not_lt_zero j), (coneCell_bottom H _).trans (Hocolim.mk_nil_eq H _ _ _),
      fun h => absurd rfl h, ?_⟩
    have hx : x.1 = 0 := funext fun i => x.2.1 i (by rw [dropped_self]; exact Finset.notMem_empty i)
    exact hx.trans
      (chainPoint_cons_self (Quiver.Path.nil : Quiver.Path (bottom n) (bottom n)) (𝟙 _) _).symm
  · have hs0 : 0 < s := unitInterval.pos_iff_ne_zero.mpr fun h => hy (Or.inl ⟨hu, Or.inl h⟩)
    have hs1 : s < 1 := unitInterval.lt_one_iff_ne_one.mpr fun h => hy (Or.inl ⟨hu, Or.inr h⟩)
    have hv : vertex u ≠ vertex (bottom n) := fun h => hu (Option.some.inj h)
    rcases lt_trichotomy (s : ℝ) (1 / 2) with h | h | h
    · obtain ⟨p, t, hp, h0, ht, hx, hr⟩ :=
        exists_plusPoint_eq_of_interior (plusBottom u) hv (double s) x hx
      have hd := double_of_le h.le
      refine ⟨_, p, t, hp, hpar ht ?_ ?_, ?_, fun _ => ?_, ?_⟩
      · rw [hr, ← Subtype.coe_lt_coe, hd]
        exact mul_pos two_pos hs0
      · rw [hr, ← Subtype.coe_lt_coe, hd]
        change 2 * (s : ℝ) < 1
        linarith
      · exact (coneCell_of_le H hv h.le).trans (chainCell_eq H _ hv hp hr hx a)
      · rw [level, if_neg (fun h => nomatch h), if_pos rfl, hr, hd]
        exact (mul_div_cancel_left₀ _ two_ne_zero).symm
      · rw [← hx]
        exact
          (chainPoint_cons_self (v := bottom n) ((toCube n).toPrefunctor.mapPath p) (𝟙 _) t).symm
    · obtain ⟨p, t, hp, h0, ht, hx, hr⟩ :=
        exists_plusPoint_eq_of_interior (plusBottom u) hv 1 x hx
      cases p with
      | nil => exact absurd h0 (lt_irrefl 0)
      | @cons y _ p f =>
        have hp' := (noIdentity_cons p f).mp hp
        obtain ⟨v, rfl⟩ := exists_eq_vertex f hp'.2
        refine ⟨vertex v, p, t, hp'.1, fun j hj => ht j (Nat.succ_lt_succ hj), ?_, fun _ => ?_, ?_⟩
        · exact (coneCell_of_le H hv h.le).trans ((chainCell_eq H _ hv hp
            (hr.trans (double_of_ge h.ge).symm) hx a).trans (Hocolim.mk_one_last H p f t a hr))
        · rw [level, if_neg (fun h => nomatch h), if_neg fun h => hp'.2 h (Subsingleton.elim _ _)]
          exact h
        · rw [← hx]
          rfl
    · obtain ⟨p, t, hp, h0, ht, hx, hr⟩ :=
        exists_plusPoint_eq_of_interior (toStar hu) (fun h => nomatch h)
          (double (unitInterval.symm s)) x hx
      have hd := double_of_le (s := unitInterval.symm s)
        (by rw [unitInterval.coe_symm_eq]; linarith)
      rw [unitInterval.coe_symm_eq] at hd
      refine ⟨star, p, t, hp, hpar ht ?_ ?_, ?_, fun _ => ?_, ?_⟩
      · rw [hr, ← Subtype.coe_lt_coe, hd]
        exact mul_pos two_pos (sub_pos.mpr hs1)
      · rw [hr, ← Subtype.coe_lt_coe, hd]
        change 2 * (1 - (s : ℝ)) < 1
        linarith
      · exact (coneCell_of_ge H hu (fun h => nomatch h) h.le).trans
          (chainCell_eq H (toStar hu) _ hp hr hx a)
      · rw [level, if_pos rfl, hr, hd]
        change (s : ℝ) = _
        ring
      · rw [← hx]
        exact
          (chainPoint_cons_self (v := bottom n) ((toCube n).toPrefunctor.mapPath p) (𝟙 _) t).symm

/-- The points of sequences with parameters between `0` and `1` do not lie in a facet. -/
theorem plusPoint_notMem_facet {u : Cube n} {z : CubePlus n} (p : Quiver.Path (vertex u) z)
    (t : ℕ → unitInterval) (hp : NoIdentity p) (ht : ∀ j, j + 1 < p.length → 0 < t j ∧ t j < 1) :
    ¬ ∃ T ⊂ dropped u (toVertex z), T.Nonempty ∧ slack (plusPoint p t) T = 0 := by
  have hl := length_mapPath p
  intro h
  obtain ⟨j, hj, h0⟩ := (exists_slack_eq_zero_iff ((toCube n).toPrefunctor.mapPath p) t
    (noIdentity_mapPath p hp) fun j hj => (ht j (hj.trans_eq hl)).2.ne).mp h
  exact (ht j (hj.trans_eq hl)).1.ne' h0

/-- Half a number in `[0, 1]`. -/
noncomputable def half (r : unitInterval) : unitInterval :=
  ⟨r / 2, div_nonneg r.2.1 two_pos.le, by linarith [r.2.2]⟩

theorem double_half (r : unitInterval) : double (half r) = r :=
  Subtype.ext ((double_of_le (by change (r : ℝ) / 2 ≤ 1 / 2; linarith [r.2.2])).trans
    (mul_div_cancel₀ _ two_ne_zero))

/-- The points of the homotopy colimit given by a sequence of morphisms to the vertex `0` with
parameters between `0` and `1`, the last of which may be `1`, are points of cells outside the
boundary. -/
theorem exists_coneCell_eq_of_bottom {u : Cube n} (p : Quiver.Path (vertex u) (vertex (bottom n)))
    (t : ℕ → unitInterval) (hp : NoIdentity p) (h0 : 0 < p.length)
    (ht : ∀ j, j + 1 < p.length → 0 < t j ∧ t j < 1) (hr : 0 < t (p.length - 1))
    {a : X (vertex u)} (ha : a ≠ pt (vertex u)) :
    ∃ y ∉ coneBoundary u {pt (vertex u)}, coneCell H u y = Hocolim.mk H p (fun j => t j) a := by
  have hu := ne_bottom_of_path p hp h0
  have hr' := hr
  rw [← Subtype.coe_lt_coe] at hr'
  have h1 := (t (p.length - 1)).2.2
  refine ⟨(⟨half (t (p.length - 1)), fun h => absurd h hu⟩, plusPoint p t, a), ?_, ?_⟩
  · rintro (⟨-, h | h⟩ | h | h)
    · have := congrArg Subtype.val h
      change (t (p.length - 1) : ℝ) / 2 = 0 at this
      change (0 : ℝ) < _ at hr'
      linarith
    · have := congrArg Subtype.val h
      change (t (p.length - 1) : ℝ) / 2 = 1 at this
      linarith
    · exact plusPoint_notMem_facet p t hp ht h
    · exact ha h
  · rw [coneCell_of_le H (fun h => hu (Option.some.inj h))
      (by change (t (p.length - 1) : ℝ) / 2 ≤ 1 / 2; linarith), double_half]
    exact chainCell_eq H (plusBottom u) _ hp rfl rfl a

/-- The points of the homotopy colimit that are given by sequences of non-identity morphisms with
parameters between `0` and `1` are points of cells outside the boundary. -/
theorem exists_coneCell_eq {u : Cube n} {z : CubePlus n} (p : Quiver.Path (vertex u) z)
    (t : ℕ → unitInterval) (hp : NoIdentity p) (ht : ∀ j, j < p.length → 0 < t j ∧ t j < 1)
    {a : X (vertex u)} (ha : a ≠ pt (vertex u)) :
    ∃ y ∉ coneBoundary u {pt (vertex u)}, coneCell H u y = Hocolim.mk H p (fun j => t j) a := by
  have h0 : vertex u ≠ z → 0 < p.length := fun h => Nat.pos_of_ne_zero fun h' =>
    h (Quiver.Path.eq_of_length_zero p h')
  cases z with
  | star =>
    have h0 := h0 fun h => nomatch h
    have hu := ne_bottom_of_path p hp h0
    obtain ⟨hr0, hr1⟩ := ht (p.length - 1) (by omega)
    rw [← Subtype.coe_lt_coe] at hr0 hr1
    refine ⟨(⟨unitInterval.symm (half (t (p.length - 1))), fun h => absurd h hu⟩, plusPoint p t, a),
      ?_, ?_⟩
    · rintro (⟨-, h | h⟩ | h | h)
      · have := congrArg Subtype.val h
        change 1 - (t (p.length - 1) : ℝ) / 2 = 0 at this
        change _ < (1 : ℝ) at hr1
        linarith
      · have := congrArg Subtype.val h
        change 1 - (t (p.length - 1) : ℝ) / 2 = 1 at this
        change (0 : ℝ) < _ at hr0
        linarith
      · exact plusPoint_notMem_facet p t hp (fun j hj => ht j (by omega)) h
      · exact ha h
    · rw [coneCell_of_ge H hu (fun h => nomatch h)
        (by change 1 / 2 ≤ 1 - (t (p.length - 1) : ℝ) / 2; change _ < (1 : ℝ) at hr1; linarith),
        unitInterval.symm_symm, double_half]
      exact chainCell_eq H (toStar hu) _ hp rfl rfl a
  | vertex v =>
    by_cases hv : v = bottom n
    · subst hv
      by_cases hu : u = bottom n
      · cases p with
        | nil =>
          refine ⟨(⟨0, fun _ => rfl⟩, ⟨0, by rw [dropped_self]; exact zero_mem_permutohedron_empty⟩,
            a), ?_, (coneCell_bottom H _).trans (Hocolim.mk_nil_eq H _ _ _)⟩
          rintro (h | ⟨T, hT, hne, -⟩ | h)
          · exact h.1 rfl
          · rw [dropped_self] at hT
            exact Finset.not_ssubset_empty T hT
          · exact ha h
        | cons p f => exact absurd hu (ne_bottom_of_path _ hp (Nat.succ_pos _))
      · have h0 := h0 fun h => hu (Option.some.inj h)
        exact exists_coneCell_eq_of_bottom H p t hp h0 (fun j hj => ht j (by omega))
          (ht _ (by omega)).1 ha
    · have hl : (p.cons (plusBottom v)).length = p.length + 1 := rfl
      obtain ⟨y, hy, h⟩ := exists_coneCell_eq_of_bottom H (p.cons (plusBottom v))
        (Function.update t p.length 1)
        ((noIdentity_cons _ _).mpr ⟨hp, fun h => absurd (Option.some.inj h) hv⟩) (Nat.succ_pos _)
        (fun j hj => by
          rw [Function.update_of_ne (by omega)]
          exact ht j (by omega)) (by
          rw [hl, Nat.add_sub_cancel, Function.update_self]
          exact zero_lt_one) ha
      refine ⟨y, hy, h.trans ((Hocolim.mk_one_last H p (plusBottom v) _ a
        (Function.update_self _ _ _)).trans ?_)⟩
      exact congrArg (fun s => Hocolim.mk H p s a) (funext fun j =>
        Function.update_of_ne j.2.ne _ _)

/-- A point of a cell outside the boundary does not go to the base point. -/
theorem coneCell_ne_pt {u : Cube n} {y : Cone u (X (vertex u))}
    (hy : y ∉ coneBoundary u {pt (vertex u)}) : coneCell H u y ≠ (Hocolim H).pt := by
  obtain ⟨z, p, t, hp, ht, h, -, -⟩ := exists_eq_mk H hy
  rw [h]
  exact (Hocolim.uniqueReduced CubePlus.eq_of_hom H).1 ⟨⟨vertex u, z, p⟩, fun j => t j, y.2.2⟩
    ⟨hp, fun j => ht j j.2, fun h => hy (Or.inr (Or.inr h))⟩

/-- Points of the cells outside the boundaries are not identified with each other. -/
theorem sigma_eq_of_coneCell_eq {u u' : Cube n} {y : Cone u (X (vertex u))}
    {y' : Cone u' (X (vertex u'))} (hy : y ∉ coneBoundary u {pt (vertex u)})
    (hy' : y' ∉ coneBoundary u' {pt (vertex u')}) (h : coneCell H u y = coneCell H u' y') :
    (⟨u, y⟩ : Σ u, Cone u (X (vertex u))) = ⟨u', y'⟩ := by
  obtain ⟨z, p, t, hp, ht, h₁, hs, hx⟩ := exists_eq_mk H hy
  obtain ⟨z', p', t', hp', ht', h₁', hs', hx'⟩ := exists_eq_mk H hy'
  have h₂ := (Hocolim.uniqueReduced CubePlus.eq_of_hom H).2
    ⟨⟨vertex u, z, p⟩, fun j => t j, y.2.2⟩ ⟨⟨vertex u', z', p'⟩, fun j => t' j, y'.2.2⟩
    ⟨hp, fun j => ht j j.2, fun h => hy (Or.inr (Or.inr h))⟩
    ⟨hp', fun j => ht' j j.2, fun h => hy' (Or.inr (Or.inr h))⟩ (h₁.symm.trans (h.trans h₁'))
  have h₃ := congrArg Sigma.fst h₂
  obtain rfl : u = u' := Option.some.inj (congrArg Sigma.fst h₃)
  have h₄ := eq_of_heq (Sigma.mk.inj h₃).2
  obtain rfl : z = z' := congrArg Sigma.fst h₄
  obtain rfl : p = p' := eq_of_heq (Sigma.mk.inj h₄).2
  have h₅ := eq_of_heq (Sigma.mk.inj h₂).2
  have h₆ : ∀ j, j < p.length → t j = t' j := fun j hj =>
    congrFun (congrArg Prod.fst h₅) ⟨j, hj⟩
  refine congrArg (Sigma.mk u)
    (Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Prod.mk.inj h₅).2))
  · by_cases hu : u = bottom n
    · exact (y.1.2 hu).trans (y'.1.2 hu).symm
    · refine Subtype.ext ((hs hu).trans (Eq.trans ?_ (hs' hu).symm))
      cases p with
      | nil => exact (level_vertex hu _).trans (level_vertex hu _).symm
      | cons p f => exact congrArg (fun r : unitInterval => level z r) (h₆ _ (Nat.lt_succ_self _))
  · rw [hx, hx']
    refine chainPoint_congr _ fun j hj => h₆ j ?_
    have h₈ := length_mapPath p
    change j + 1 < ((toCube n).toPrefunctor.mapPath p).length + 1 at hj
    omega

/-- The boundary of a cell goes to the base point and to cells of lower levels. -/
theorem coneCell_boundary [Subsingleton (X star)] {u : Cube n} {y : Cone u (X (vertex u))}
    (hy : y ∈ coneBoundary u {pt (vertex u)}) : coneCell H u y = (Hocolim H).pt ∨
      ∃ v : Cube n, v.weight < u.weight ∧ ∃ y', coneCell H v y' = coneCell H u y := by
  obtain ⟨s, x, a⟩ := y
  -- a point over a facet of the permutohedron
  have key : ∀ (v : Cube n) (f : u ⟶ v) (s' : {s : unitInterval // v = bottom n → s = 0}),
      s.1 = s'.1 → (dropped u v).Nonempty → slack x (dropped v (bottom n)) = 0 →
      ∃ v : Cube n, v.weight < u.weight ∧ ∃ y', coneCell H v y' = coneCell H u (s, x, a) := by
    intro v f s' hs hne hx
    obtain ⟨b, hb, c, hc, hbc⟩ := exists_glue_eq (disjoint_dropped u v (bottom n))
      (by rw [dropped_union_dropped f (toBottom v)]; exact x.2) hx
    have huv : u ≠ v := by
      rintro rfl
      rw [dropped_self] at hne
      exact Finset.not_nonempty_empty hne
    obtain ⟨p, t, hp, h0, -, hpt, -⟩ := exists_plusPoint_eq (z := vertex v) ⟨⟨⟨f⟩⟩⟩
      (fun h => huv (Option.some.inj h)) 0 ⟨b, hb⟩
    refine ⟨v, Cube.weight_lt_of_hom f fun h _ => huv h, (s', ⟨c, hc⟩, H.map p (fun j => t j, a)),
      (coneCell_glue H hp h0 t hs ?_ a).symm⟩
    rw [hpt]
    exact hbc.symm
  rcases hy with ⟨hu, h | h⟩ | ⟨T, hT, hne, h⟩ | h
  · refine Or.inr (key (bottom n) (toBottom u) ⟨0, fun _ => rfl⟩ h
      (dropped_nonempty (toBottom u) fun h _ => hu h) ?_)
    rw [dropped_self]
    simp [slack]
  · exact Or.inl (coneCell_one H _ h)
  · obtain ⟨v, f, g, rfl⟩ := exists_dropped_eq (toBottom u) hT.subset
    refine Or.inr (key v f ⟨s, fun h => ?_⟩ rfl ?_ h)
    · subst h
      rw [dropped_self] at hne
      exact absurd hne Finset.not_nonempty_empty
    · refine Finset.nonempty_iff_ne_empty.mpr fun h' => hT.2 ?_
      have := dropped_union_dropped f g
      rw [h', Finset.empty_union] at this
      exact this.ge
  · obtain rfl : a = pt (vertex u) := h
    exact Or.inl (coneCell_pt H u s x)

/-- **The homotopy colimit over the category `2^n_+` is built from its cells**, if the space at `∗`
is a point and the space at every vertex is a wedge of quotients of cells `K u x` by their
boundaries. -/
theorem isCellular_coneCell [Subsingleton (X star)] {κ : Cube n → Type*} {K : ∀ u, κ u → Type*}
    [∀ u x, TopologicalSpace (K u x)] {B : ∀ u x, Set (K u x)} {φ : ∀ u x, K u x → X (vertex u)}
    (hφ : ∀ u, IsCellular (fun _ => 0) (B u) (pt (vertex u)) (φ u)) :
    IsCellular (fun c : Σ u, κ u => c.1.weight) (fun c => coneBoundary c.1 (B c.1 c.2))
      (Hocolim H).pt fun c y => coneCell H c.1 (y.1, y.2.1, φ c.1 c.2 y.2.2) := by
  have hpt : ∀ u x, ∀ b ∈ B u x, φ u x b = pt (vertex u) := fun u x b hb =>
    ((hφ u).boundary x b hb).resolve_right fun ⟨_, h, _⟩ => lt_irrefl 0 h
  have hB : ∀ {u : Cube n} {x : κ u} {y : Cone u (K u x)}, y ∉ coneBoundary u (B u x) →
      (y.1, y.2.1, φ u x y.2.2) ∉ coneBoundary u {pt (vertex u)} := by
    rintro u x y hy (h | h | h)
    · exact hy (Or.inl h)
    · exact hy (Or.inr (Or.inl h))
    · exact (hφ u).ne_pt x _ (fun h' => hy (Or.inr (Or.inr h'))) h
  refine ⟨fun c => (coneCell H c.1).continuous.comp (by
    have := (hφ c.1).continuous c.2
    fun_prop), fun q hq => ?_, fun c y hy => coneCell_ne_pt H (hB hy), fun c c' y hy y' hy' h => ?_,
    fun c y hy => ?_⟩
  · induction q using Hocolim.induction_on H with
    | base => exact absurd rfl hq
    | @mk x y p t a =>
      rcases Hocolim.exists_reduced H (fun _ => Set.univ) (fun _ _ _ _ => trivial) p t a with
        h | ⟨x', y', p', t', a', h₁, h₂, h₃, h₄, -, -⟩
      · exact absurd h hq
      · cases x' with
        | star => exact absurd (Subsingleton.elim _ _) h₃
        | vertex u =>
          obtain ⟨t', rfl⟩ := exists_eq_restrict t'
          obtain ⟨y, hy, h⟩ := exists_coneCell_eq H p' t' h₁ (fun j hj => h₂ ⟨j, hj⟩) h₃
          obtain ⟨x, b, hb, hxb⟩ := (hφ u).exists_eq y.2.2 fun h => hy (Or.inr (Or.inr h))
          refine ⟨⟨u, x⟩, (y.1, y.2.1, b), ?_, ?_⟩
          · rintro (h | h | h)
            · exact hy (Or.inl h)
            · exact hy (Or.inr (Or.inl h))
            · exact hb h
          · dsimp only
            rw [hxb, h₄]
            exact h
  · obtain ⟨u, x⟩ := c
    obtain ⟨u', x'⟩ := c'
    have h₁ := sigma_eq_of_coneCell_eq H (hB hy) (hB hy') h
    obtain rfl : u = u' := congrArg Sigma.fst h₁
    have h₂ := eq_of_heq (Sigma.mk.inj h₁).2
    obtain ⟨h₃, h₄⟩ := Prod.mk.inj h₂
    obtain ⟨h₄, h₅⟩ := Prod.mk.inj h₄
    have h₆ := (hφ u).sigma_eq x x' _ (fun h => hy (Or.inr (Or.inr h))) _
      (fun h => hy' (Or.inr (Or.inr h))) h₅
    obtain rfl : x = x' := congrArg Sigma.fst h₆
    exact congrArg (Sigma.mk _) (Prod.ext h₃ (Prod.ext h₄ (eq_of_heq (Sigma.mk.inj h₆).2)))
  · obtain ⟨u, x⟩ := c
    by_cases h₁ : coneCell H u (y.1, y.2.1, φ u x y.2.2) = (Hocolim H).pt
    · exact Or.inl h₁
    · refine Or.inr ?_
      have h₂ : (y.1, y.2.1, φ u x y.2.2) ∈ coneBoundary u {pt (vertex u)} :=
        hy.imp id (Or.imp id (hpt u x _))
      obtain ⟨v, hv, ⟨s, x', a⟩, h⟩ := (coneCell_boundary H h₂).resolve_left h₁
      obtain ⟨x'', b, -, rfl⟩ := (hφ v).exists_eq a fun h' => h₁ (by
        rw [← h, h']
        exact coneCell_pt H v s x')
      exact ⟨⟨v, x''⟩, hv, (s, x', b), h⟩

end StatementNotions.KhovanovFlow
