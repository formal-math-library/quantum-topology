import Canon.Lemmas.PointedMorita.Members

/-!
# Positions of the rows of families of cells

Let `T` be a family of boxes and let some families of cells over its members be given.  Their rows
can be put at real numbers in the sides of the members, in the given order and at the places that
their labels allow.  If every side of a member meets at most one hyperplane, these positions form a
nonempty convex set, and there are positions in all intervals that respect the order and the labels.

## Main definitions and results

* `FactorizationHomology.RnBox.IsBasic`: boxes that meet at most one of the hyperplanes
  perpendicular to each axis.
* `FactorizationHomology.BoxTuple.positions`: the positions, with `BoxTuple.convex_positions`,
  `BoxTuple.nonempty_positions` and `BoxTuple.exists_mem_positions`.
-/

universe u

open CategoryTheory Set

namespace FactorizationHomology

variable {n : ℕ} {K : Fin n → SimplexCategory}

theorem stopLabel_le_startLabel_of_forall {m : ℕ} {s : Fin m → ℝ} {x y : ℝ}
    (h : ∀ i, s i < x → s i ≤ y) : stopLabel s x ≤ startLabel s y :=
  Finset.card_le_card (Finset.monotone_filter_right Finset.univ fun i _ => h i)

/-- An interval with at most one of the points of `s` inside has a point that lies at the inner
point of `s`, if there is one. -/
theorem exists_stopLabel_le {m : ℕ} (s : Fin m → ℝ) {l h : ℝ} (hlh : l < h)
    (hs : (stopLabel s h : ℕ) ≤ startLabel s l + 1) :
    ∃ x ∈ Ioo l h, stopLabel s x ≤ startLabel s l ∧ stopLabel s h ≤ startLabel s x := by
  by_cases hi : ∃ i, s i ∈ Ioo l h
  · obtain ⟨i, hi⟩ := hi
    have heq := Finset.eq_of_subset_of_card_le
      (s := (Finset.univ.filter fun j => s j ≤ l) ∪ {i}) (t := Finset.univ.filter fun j => s j < h)
      (fun j => by
        simp only [Finset.mem_union, Finset.mem_filter_univ, Finset.mem_singleton]
        rintro (hj | rfl)
        · exact hj.trans_lt hlh
        · exact hi.2) (by
        rw [Finset.card_union_of_disjoint (by simpa using hi.1), Finset.card_singleton]
        exact hs)
    have key : ∀ j, s j < h → s j ≤ l ∨ j = i := fun j hj => by
      simpa [or_comm] using heq.ge (by simpa using hj : j ∈ Finset.univ.filter fun j => s j < h)
    exact ⟨s i, hi, stopLabel_le_startLabel_of_forall fun j hj =>
        (key j (hj.trans hi.2)).resolve_right fun e => (e ▸ hj).false,
      stopLabel_le_startLabel_of_forall fun j hj =>
        (key j hj).elim (fun h' => h'.trans hi.1.le) fun e => e ▸ le_rfl⟩
  · obtain ⟨x, hx⟩ := exists_between hlh
    have key : ∀ j, s j < h → s j ≤ l := fun j hj => not_lt.1 fun h' => hi ⟨j, h', hj⟩
    exact ⟨x, hx, stopLabel_le_startLabel_of_forall fun j hj => key j (hj.trans hx.2),
      stopLabel_le_startLabel_of_forall fun j hj => (key j hj).trans hx.1.le⟩

/-- A box is *basic* if it meets at most one of the hyperplanes perpendicular to each axis. -/
def RnBox.IsBasic (s : ∀ d, Fin (K d).len → ℝ) (c : RnBox n) : Prop :=
  ∀ d, (stopLabel (s d) (c.hi d) : ℕ) ≤ startLabel (s d) (c.lo d) + 1

theorem RnBox.IsBasic.of_le {s : ∀ d, Fin (K d).len → ℝ} {b c : RnBox n} (hc : c.IsBasic s)
    (h : b ≤ c) : b.IsBasic s := fun d =>
  (Fin.le_def.1 (stopLabel_mono (s d) (h d).2)).trans ((hc d).trans
    (Nat.succ_le_succ (startLabel_mono (s d) (h d).1)))

namespace BoxTuple

variable {T : BoxTuple n} (s : ∀ d, Fin (K d).len → ℝ) {ι : Type} {j : ι → Fin T.card}
  (p : ∀ i, Over (memberCell.{u} s (j i)))

/-- The positions of the rows of families of cells over members of `T`: numbers in the sides of the
members that keep the order of the rows and their labels. -/
def positions : Set ((Σ i, Fin (p i).left.obj.card) × Fin n → ℝ) :=
  {x | ∀ i a d, x (⟨i, a⟩, d) ∈ {t | t ∈ Ioo ((T.box (j i)).lo d) ((T.box (j i)).hi d) ∧
      stopLabel (s d) t ≤ (p i).left.obj.lo a d ∧ (p i).left.obj.hi a d ≤ startLabel (s d) t} ∧
    ∀ a', (p i).left.obj.row a d ≤ (p i).left.obj.row a' d → x (⟨i, a⟩, d) ≤ x (⟨i, a'⟩, d)}

theorem convex_positions : Convex ℝ (positions s p) := by
  intro x hx y hy α β hα hβ hαβ i a d
  refine ⟨?_, fun a' h => add_le_add (mul_le_mul_of_nonneg_left ((hx i a d).2 a' h) hα)
    (mul_le_mul_of_nonneg_left ((hy i a d).2 a' h) hβ)⟩
  have hc : OrdConnected {t | t ∈ Ioo ((T.box (j i)).lo d) ((T.box (j i)).hi d) ∧
      stopLabel (s d) t ≤ (p i).left.obj.lo a d ∧ (p i).left.obj.hi a d ≤ startLabel (s d) t} :=
    ⟨fun t ht t' ht' r hr => ⟨⟨ht.1.1.trans_le hr.1, hr.2.trans_lt ht'.1.2⟩,
      (stopLabel_mono _ hr.2).trans ht'.2.1, ht.2.2.trans (startLabel_mono _ hr.1)⟩⟩
  exact hc.convex (hx i a d).1 (hy i a d).1 hα hβ hαβ

variable {s p}

/-- Intervals that keep the order of the rows and their labels hold positions of the rows. -/
theorem exists_mem_positions {l h : (Σ i, Fin (p i).left.obj.card) × Fin n → ℝ}
    (hlh : ∀ r, l r < h r)
    (hs : ∀ r, (stopLabel (s r.2) (h r) : ℕ) ≤ startLabel (s r.2) (l r) + 1)
    (hl : ∀ i a d, (T.box (j i)).lo d ≤ l (⟨i, a⟩, d) ∧
      startLabel (s d) (l (⟨i, a⟩, d)) ≤ (p i).left.obj.lo a d)
    (hh : ∀ i a d, h (⟨i, a⟩, d) ≤ (T.box (j i)).hi d ∧
      (p i).left.obj.hi a d ≤ stopLabel (s d) (h (⟨i, a⟩, d)))
    (hrow : ∀ i a a' d, (p i).left.obj.row a d ≤ (p i).left.obj.row a' d →
      l (⟨i, a⟩, d) = l (⟨i, a'⟩, d) ∧ h (⟨i, a⟩, d) = h (⟨i, a'⟩, d) ∨
        h (⟨i, a⟩, d) ≤ l (⟨i, a'⟩, d)) :
    ∃ x ∈ positions s p, ∀ r, x r ∈ Ioo (l r) (h r) := by
  have hc (d : Fin n) (y z : ℝ) : ∃ x, y < z →
      (stopLabel (s d) z : ℕ) ≤ startLabel (s d) y + 1 →
        x ∈ Ioo y z ∧ stopLabel (s d) x ≤ startLabel (s d) y ∧
          stopLabel (s d) z ≤ startLabel (s d) x := by
    by_cases hyz : y < z ∧ (stopLabel (s d) z : ℕ) ≤ startLabel (s d) y + 1
    · obtain ⟨x, hx⟩ := exists_stopLabel_le (s d) hyz.1 hyz.2
      exact ⟨x, fun _ _ => hx⟩
    · exact ⟨0, fun h h' => absurd ⟨h, h'⟩ hyz⟩
  choose c hc using hc
  have hx (r) := hc r.2 (l r) (h r) (hlh r) (hs r)
  refine ⟨fun r => c r.2 (l r) (h r), fun i a d => ⟨?_, fun a' ha => ?_⟩, fun r => (hx r).1⟩
  · have hx := hx (⟨i, a⟩, d)
    exact ⟨⟨(hl i a d).1.trans_lt hx.1.1, hx.1.2.trans_le (hh i a d).1⟩,
      hx.2.1.trans (hl i a d).2, (hh i a d).2.trans hx.2.2⟩
  · rcases hrow i a a' d ha with h' | h'
    · exact (congrArg₂ (c d) h'.1 h'.2).le
    · exact ((hx (⟨i, a⟩, d)).1.2.trans_le (h'.trans (hx (⟨i, a'⟩, d)).1.1.le)).le

theorem nonempty_positions (hT : ∀ i, (T.box (j i)).IsBasic s) : (positions s p).Nonempty := by
  have key (i) (a : Fin (p i).left.obj.card) (d) :
      startLabel (s d) ((T.box (j i)).lo d) ≤ (p i).left.obj.lo a d ∧
        (p i).left.obj.hi a d ≤ stopLabel (s d) ((T.box (j i)).hi d) := by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 ((p i).hom.property a)
    exact (p i).hom.hom.2.1 a b hb d
  obtain ⟨x, hx, -⟩ := exists_mem_positions (p := p) (l := fun r => (T.box (j r.1.1)).lo r.2)
    (h := fun r => (T.box (j r.1.1)).hi r.2) (fun r => (T.box (j r.1.1)).lo_lt_hi r.2)
    (fun r => hT r.1.1 r.2) (fun i a d => ⟨le_rfl, (key i a d).1⟩)
    (fun i a d => ⟨le_rfl, (key i a d).2⟩) fun _ _ _ _ _ => .inl ⟨rfl, rfl⟩
  exact ⟨x, hx⟩

end BoxTuple

end FactorizationHomology
