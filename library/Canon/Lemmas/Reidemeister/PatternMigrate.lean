/-
The migration of a crossing across a corner of a polygon does not change the signed Gauss code.
-/
import Canon.Lemmas.Reidemeister.PatternCode
import Canon.Lemmas.Reidemeister.CyclicPolygon

/-!
# Migration of a crossing across a corner

When a corner of a polygonal configuration passes across an edge `b` from one side to the other,
the crossing of the edge `a` before the corner with `b` is replaced by a crossing of the edge
after the corner with `b` (`Reidemeister.Pattern.Migrate`).  The signed Gauss codes of the two
patterns (`Reidemeister.PatternCode`) differ only by the names of the crossings.

* `Reidemeister.Pattern.migrateVisit`: the visit that takes the place of a visit.
* `Reidemeister.PatternCode.exists_equiv_of_migrate`: the crossings of the two codes correspond.
* `Reidemeister.PatternCode.exists_map_of_migrate`: the two codes are isomorphic, by a bijection
  that keeps the polygons.
-/

namespace Reidemeister

namespace Pattern

variable {ι : Type*} {next : ι → ι} {P Q : Pattern ι} {a b : ι}

/-- The visit that takes the place of the visit `x` when the crossing of the edges `a` and `b`
migrates to the edge `next a`: the visit of `a` to `b` becomes the visit of `next a` to `b`, the
visit of `b` to `a` becomes the visit of `b` to `next a`, and all other visits stay. -/
def migrateVisit [DecidableEq ι] (next : ι → ι) (a b : ι) (x : ι × ι) : ι × ι :=
  if x = (a, b) then (next a, b) else if x = (b, a) then (b, next a) else x

/-- The replacement of visits in a migration commutes with the exchange of the two edges of a
visit. -/
theorem migrateVisit_swap [DecidableEq ι] (hab : b ≠ a) (x : ι × ι) :
    migrateVisit next a b x.swap = (migrateVisit next a b x).swap := by
  obtain ⟨c, d⟩ := x
  simp only [migrateVisit, Prod.swap_prod_mk, Prod.mk.injEq]
  by_cases h1 : c = a ∧ d = b
  · obtain ⟨rfl, rfl⟩ := h1
    simp [hab]
  · by_cases h2 : c = b ∧ d = a
    · obtain ⟨rfl, rfl⟩ := h2
      simp [hab]
    · have h3 : ¬ (d = a ∧ c = b) := fun h => h2 ⟨h.2, h.1⟩
      have h4 : ¬ (d = b ∧ c = a) := fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h2, h3, h4]

/-- In a migration, the visits of the first pattern are replaced by visits of the second. -/
theorem Migrate.cross_migrateVisit [DecidableEq ι] (hP : P.IsValid next) (hQ : Q.IsValid next)
    (hM : P.Migrate next Q a b) {c d : ι} (h : P.cross c d) :
    Q.cross (migrateVisit next a b (c, d)).1 (migrateVisit next a b (c, d)).2 := by
  simp only [migrateVisit, Prod.mk.injEq]
  by_cases h1 : c = a ∧ d = b
  · rw [if_pos h1]
    exact hM.cross_new.2
  · rw [if_neg h1]
    by_cases h2 : c = b ∧ d = a
    · rw [if_pos h2]
      exact hQ.cross_symm _ _ hM.cross_new.2
    · rw [if_neg h2]
      refine (hM.cross c d h1 h2 ?_ ?_).1 h
      · rintro ⟨rfl, rfl⟩
        exact hM.cross_old.2 h
      · rintro ⟨rfl, rfl⟩
        exact hM.cross_old.2 (hP.cross_symm _ _ h)

/-- In a migration, every visit of the second pattern replaces a visit of the first. -/
theorem Migrate.exists_migrateVisit_eq [DecidableEq ι] (hP : P.IsValid next)
    (hQ : Q.IsValid next) (hM : P.Migrate next Q a b) {c d : ι} (h : Q.cross c d) :
    ∃ c₀ d₀, P.cross c₀ d₀ ∧ migrateVisit next a b (c₀, d₀) = (c, d) := by
  by_cases h1 : c = next a ∧ d = b
  · obtain ⟨rfl, rfl⟩ := h1
    exact ⟨a, d, hM.cross_old.1, by simp [migrateVisit]⟩
  · by_cases h2 : c = b ∧ d = next a
    · obtain ⟨rfl, rfl⟩ := h2
      refine ⟨c, a, hP.cross_symm _ _ hM.cross_old.1, ?_⟩
      simp [migrateVisit, hM.ne.1]
    · have h3 : ¬ (c = a ∧ d = b) := by
        rintro ⟨rfl, rfl⟩
        exact hM.cross_new.1 h
      have h4 : ¬ (c = b ∧ d = a) := by
        rintro ⟨rfl, rfl⟩
        exact hM.cross_new.1 (hQ.cross_symm _ _ h)
      refine ⟨c, d, (hM.cross c d h3 h4 h1 h2).2 h, ?_⟩
      simp [migrateVisit, h3, h4]

/-- The replacement of visits in a migration is injective on the visits of the first pattern. -/
theorem Migrate.migrateVisit_injective [DecidableEq ι] (hP : P.IsValid next)
    (hM : P.Migrate next Q a b) {c d c' d' : ι} (h : P.cross c d) (h' : P.cross c' d')
    (he : migrateVisit next a b (c, d) = migrateVisit next a b (c', d')) : (c, d) = (c', d') := by
  have key : ∀ {c d : ι}, P.cross c d → (c, d) ≠ (a, b) → (c, d) ≠ (b, a) →
      migrateVisit next a b (c, d) = (c, d) ∧ (c, d) ≠ (next a, b) ∧ (c, d) ≠ (b, next a) := by
    intro c d h h1 h2
    refine ⟨by simp only [migrateVisit, if_neg h1, if_neg h2], ?_, ?_⟩
    · intro h3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      exact hM.cross_old.2 h
    · intro h3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      exact hM.cross_old.2 (hP.cross_symm _ _ h)
  have e1 : migrateVisit next a b (a, b) = (next a, b) := by simp [migrateVisit]
  have e2 : migrateVisit next a b (b, a) = (b, next a) := by simp [migrateVisit, hM.ne.1]
  have n1 : ((next a, b) : ι × ι) ≠ (b, next a) := fun h => hM.ne.2.1 (Prod.mk.inj h).2
  by_cases h1 : (c, d) = (a, b)
  · by_cases h1' : (c', d') = (a, b)
    · rw [h1, h1']
    · exfalso
      rw [h1, e1] at he
      by_cases h2' : (c', d') = (b, a)
      · rw [h2', e2] at he
        exact n1 he
      · obtain ⟨k1, k2, k3⟩ := key h' h1' h2'
        rw [k1] at he
        exact k2 he.symm
  · by_cases h2 : (c, d) = (b, a)
    · by_cases h2' : (c', d') = (b, a)
      · rw [h2, h2']
      · exfalso
        rw [h2, e2] at he
        by_cases h1' : (c', d') = (a, b)
        · rw [h1', e1] at he
          exact n1 he.symm
        · obtain ⟨k1, k2, k3⟩ := key h' h1' h2'
          rw [k1] at he
          exact k3 he.symm
    · obtain ⟨k1, k2, k3⟩ := key h h1 h2
      rw [k1] at he
      by_cases h1' : (c', d') = (a, b)
      · rw [h1', e1] at he
        exact absurd he k2
      · by_cases h2' : (c', d') = (b, a)
        · rw [h2', e2] at he
          exact absurd he k3
        · rw [(key h' h1' h2').1] at he
          exact he

/-- In a migration, a visit of the first pattern and the visit that replaces it have the same
upper edge. -/
theorem Migrate.over_migrateVisit [DecidableEq ι] (hP : P.IsValid next) (hQ : Q.IsValid next)
    (hM : P.Migrate next Q a b) {c d : ι} (h : P.cross c d) :
    P.over c d ↔ Q.over (migrateVisit next a b (c, d)).1 (migrateVisit next a b (c, d)).2 := by
  have hc := hM.cross_migrateVisit hP hQ h
  by_cases h1 : (c, d) = (a, b)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    simp only [migrateVisit, if_pos]
    exact hM.over_new.1
  · by_cases h2 : (c, d) = (b, a)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      simp only [migrateVisit, if_neg h1, if_pos]
      exact hM.over_new.2
    · simp only [migrateVisit, if_neg h1, if_neg h2] at hc ⊢
      exact hM.over c d h hc

/-- In a migration, a visit of the first pattern and the visit that replaces it are crossed from
the same side. -/
theorem Migrate.left_migrateVisit [DecidableEq ι] (hP : P.IsValid next) (hQ : Q.IsValid next)
    (hM : P.Migrate next Q a b) {c d : ι} (h : P.cross c d) :
    P.left c d ↔ Q.left (migrateVisit next a b (c, d)).1 (migrateVisit next a b (c, d)).2 := by
  have hc := hM.cross_migrateVisit hP hQ h
  by_cases h1 : (c, d) = (a, b)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    simp only [migrateVisit, if_pos]
    exact hM.left_new.1
  · by_cases h2 : (c, d) = (b, a)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      simp only [migrateVisit, if_neg h1, if_pos]
      exact hM.left_new.2
    · simp only [migrateVisit, if_neg h1, if_neg h2] at hc ⊢
      exact hM.left c d h hc

/-- In a migration the order of the visits along every edge is kept, the visit of `b` to `a`
being replaced by the visit of `b` to `next a`. -/
theorem Migrate.before_iff_of_cross [DecidableEq ι] (hP : P.IsValid next) (hQ : Q.IsValid next)
    (hM : P.Migrate next Q a b) {c d d' δ δ' : ι} (h1 : P.cross c d) (h2 : P.cross c d')
    (h3 : Q.cross c δ) (h4 : Q.cross c δ') (e1 : δ = if c = b ∧ d = a then next a else d)
    (e2 : δ' = if c = b ∧ d' = a then next a else d') : P.before c d d' ↔ Q.before c δ δ' := by
  by_cases hcb : c = b
  · subst hcb
    by_cases k1 : d = a
    · rw [if_pos ⟨rfl, k1⟩] at e1
      by_cases k2 : d' = a
      · rw [if_pos ⟨rfl, k2⟩] at e2
        rw [e1, e2, k1, k2]
        exact iff_of_false (hP.before_irrefl _ _) (hQ.before_irrefl _ _)
      · rw [if_neg (fun h => k2 h.2)] at e2
        rw [e1, e2, k1]
        exact (hM.place _ h2 k2).2
    · rw [if_neg (fun h => k1 h.2)] at e1
      by_cases k2 : d' = a
      · rw [if_pos ⟨rfl, k2⟩] at e2
        rw [e1, e2, k2]
        exact (hM.place _ h1 k1).1
      · rw [if_neg (fun h => k2 h.2)] at e2
        subst e1 e2
        exact hM.before _ _ _ h1 h2 h3 h4
  · rw [if_neg (fun h => hcb h.1)] at e1 e2
    subst e1 e2
    exact hM.before _ _ _ h1 h2 h3 h4

end Pattern

namespace PatternCode

variable {K : Type*} {m : ℕ} {C C' : Type*} {P Q : Pattern (K × ZMod m)}
  {θ θ' : K × ZMod m → K × ZMod m → ℝ} {G : GaussCode C} {G' : GaussCode C'}
  {edge : C → Bool → K × ZMod m} {edge' : C' → Bool → K × ZMod m}
  {next : K × ZMod m → K × ZMod m} {a b : K × ZMod m}

/-- In a migration the crossings of the two codes correspond: the pair of edges of a crossing of
the second code is the pair that replaces the pair of the corresponding crossing of the first
code. -/
theorem exists_equiv_of_migrate [DecidableEq K] (hP : PatternCode P θ G edge)
    (hQ : PatternCode Q θ' G' edge') (hPv : P.IsValid next) (hQv : Q.IsValid next)
    (hM : P.Migrate next Q a b) :
    ∃ ε : C ≃ C', ∀ c, (edge' (ε c) true, edge' (ε c) false) =
      Pattern.migrateVisit next a b (edge c true, edge c false) := by
  have hex : ∀ c, ∃ c', edge' c' true =
      (Pattern.migrateVisit next a b (edge c true, edge c false)).1 ∧
      edge' c' false = (Pattern.migrateVisit next a b (edge c true, edge c false)).2 := fun c =>
    hQ.exists_crossing _ _ (hM.cross_migrateVisit hPv hQv (hP.cross c))
      ((hM.over_migrateVisit hPv hQv (hP.cross c)).1 (hP.over c))
  choose f hf using hex
  have hf' : ∀ c, (edge' (f c) true, edge' (f c) false) =
      Pattern.migrateVisit next a b (edge c true, edge c false) :=
    fun c => Prod.ext (hf c).1 (hf c).2
  refine ⟨Equiv.ofBijective f ⟨fun c c' hcc => ?_, fun c' => ?_⟩, hf'⟩
  · have h1 := hM.migrateVisit_injective hPv (hP.cross c) (hP.cross c')
      (by rw [← hf', ← hf', hcc])
    exact hP.injective c c' (Prod.mk.inj h1).1 (Prod.mk.inj h1).2
  · obtain ⟨c₀, d₀, h1, h2⟩ := hM.exists_migrateVisit_eq hPv hQv (hQ.cross c')
    have ho : P.over c₀ d₀ := by
      rw [hM.over_migrateVisit hPv hQv h1, h2]
      exact hQ.over c'
    obtain ⟨c, hc1, hc2⟩ := hP.exists_crossing c₀ d₀ h1 ho
    have h3 := hf' c
    rw [hc1, hc2, h2] at h3
    exact ⟨c, hQ.injective _ _ (Prod.mk.inj h3).1 (Prod.mk.inj h3).2⟩

/-- The correspondence of the crossings in a migration, read on the passages: the visit of the
image of a passage is the visit that replaces the visit of the passage. -/
theorem migrateVisit_passage [DecidableEq K] {ε : C → C'} (hab : b ≠ a)
    (hε : ∀ c, (edge' (ε c) true, edge' (ε c) false) =
      Pattern.migrateVisit next a b (edge c true, edge c false)) (q : C × Bool) :
    (edge' (ε q.1) q.2, edge' (ε q.1) (!q.2)) =
      Pattern.migrateVisit next a b (edge q.1 q.2, edge q.1 (!q.2)) := by
  obtain ⟨c, β⟩ := q
  cases β
  · have h1 := Pattern.migrateVisit_swap (next := next) hab (edge c true, edge c false)
    rw [← hε c] at h1
    exact h1.symm
  · exact hε c

/-- **A migration does not change the code.**  Let `G` and `G'` be the codes of two valid
patterns on closed polygons such that the second arises from the first by the migration of the
crossing of the edges `a` and `b` to the edge after `a`.  Then `G` and `G'` differ only by the
names of the crossings, and corresponding passages lie on the same polygon. -/
theorem exists_map_of_migrate [Finite K] [NeZero m] (hP : PatternCode P θ G edge)
    (hQ : PatternCode Q θ' G' edge') (hPv : P.IsValid (cyclicNext K m))
    (hQv : Q.IsValid (cyclicNext K m)) (hM : P.Migrate (cyclicNext K m) Q a b) :
    ∃ ε : C ≃ C', G' = G.map ε ∧ ∀ c β, (edge' (ε c) β).1 = (edge c β).1 := by
  classical
  obtain ⟨ε, hε⟩ := exists_equiv_of_migrate hP hQ hPv hQv hM
  have hvis := migrateVisit_passage hM.ne.1 hε
  obtain ⟨hba, hbn, han⟩ := hM.ne
  -- the turns given to the passages of the second code
  set N : C' × Bool → ℤ := fun c =>
    if (edge' c.1 c.2, edge' c.1 (!c.2)) = (cyclicNext K m a, b) then (a.2.val : ℤ) + 1
    else ((edge' c.1 c.2).2.val : ℤ) with hNdef
  have hN : ∀ c : C' × Bool, ((N c : ℤ) : ZMod m) = (edge' c.1 c.2).2 := by
    intro c
    simp only [hNdef]
    split_ifs with h
    · rw [(Prod.mk.inj h).1]
      simp [cyclicNext]
    · simp
  -- the image of a passage
  have key : ∀ q : C × Bool,
      (edge q.1 q.2 = a ∧ edge q.1 (!q.2) = b ∧ edge' (ε q.1) q.2 = cyclicNext K m a ∧
        edge' (ε q.1) (!q.2) = b ∧ N (ε q.1, q.2) = (a.2.val : ℤ) + 1) ∨
      (¬ (edge q.1 q.2 = a ∧ edge q.1 (!q.2) = b) ∧ edge' (ε q.1) q.2 = edge q.1 q.2 ∧
        N (ε q.1, q.2) = ((edge q.1 q.2).2.val : ℤ) ∧
        edge' (ε q.1) (!q.2) =
          if edge q.1 q.2 = b ∧ edge q.1 (!q.2) = a then cyclicNext K m a
          else edge q.1 (!q.2)) := by
    intro q
    have h1 := hvis q
    have hc := hP.cross_passage hPv q
    by_cases hu : edge q.1 q.2 = a ∧ edge q.1 (!q.2) = b
    · left
      rw [hu.1, hu.2] at h1
      simp only [Pattern.migrateVisit, if_pos] at h1
      obtain ⟨h2, h3⟩ := Prod.mk.inj h1
      refine ⟨hu.1, hu.2, h2, h3, ?_⟩
      simp only [hNdef]
      rw [if_pos (by rw [h2, h3])]
    · right
      have hu' : ¬ (edge q.1 q.2, edge q.1 (!q.2)) = (a, b) := fun h => hu (Prod.mk.inj h)
      by_cases hb : edge q.1 q.2 = b ∧ edge q.1 (!q.2) = a
      · have hb' : (edge q.1 q.2, edge q.1 (!q.2)) = (b, a) := Prod.ext hb.1 hb.2
        simp only [Pattern.migrateVisit, if_neg hu', if_pos hb'] at h1
        obtain ⟨h2, h3⟩ := Prod.mk.inj h1
        refine ⟨hu, h2.trans hb.1.symm, ?_, by rw [if_pos hb]; exact h3⟩
        simp only [hNdef]
        rw [if_neg, h2, hb.1]
        rw [h2, h3]
        intro h4
        exact hbn (Prod.mk.inj h4).1
      · have hb' : ¬ (edge q.1 q.2, edge q.1 (!q.2)) = (b, a) := fun h => hb (Prod.mk.inj h)
        simp only [Pattern.migrateVisit, if_neg hu', if_neg hb'] at h1
        obtain ⟨h2, h3⟩ := Prod.mk.inj h1
        refine ⟨hu, h2, ?_, by rw [if_neg hb]; exact h3⟩
        simp only [hNdef]
        rw [if_neg, h2]
        rw [h2, h3]
        intro h4
        rw [(Prod.mk.inj h4).1, (Prod.mk.inj h4).2] at hc
        exact hM.cross_old.2 hc
  -- the order of the visits
  have hord : ∀ (q q' : C × Bool) (k : ℤ), (edge q'.1 q'.2).1 = (edge q.1 q.2).1 →
      ((((edge q.1 q.2).2.val : ℤ) < (edge q'.1 q'.2).2.val + k * m ∨
        (((edge q.1 q.2).2.val : ℤ) = (edge q'.1 q'.2).2.val + k * m ∧
          θ (edge q.1 q.2) (edge q.1 (!q.2)) < θ (edge q'.1 q'.2) (edge q'.1 (!q'.2)))) ↔
      (N (ε q.1, q.2) < N (ε q'.1, q'.2) + k * m ∨ (N (ε q.1, q.2) = N (ε q'.1, q'.2) + k * m ∧
          θ' (edge' (ε q.1) q.2) (edge' (ε q.1) (!q.2)) <
            θ' (edge' (ε q'.1) q'.2) (edge' (ε q'.1) (!q'.2))))) := by
    intro q q' k hq
    have cP := hP.cross_passage hPv q
    have cP' := hP.cross_passage hPv q'
    have cQ := hQ.cross_passage hQv (ε q.1, q.2)
    have cQ' := hQ.cross_passage hQv (ε q'.1, q'.2)
    simp only at cQ cQ'
    rcases key q with ⟨u1, u2, u3, u4, u5⟩ | ⟨nu, v3, v5, v4⟩
    · rcases key q' with ⟨u1', u2', u3', u4', u5'⟩ | ⟨nu', v3', v5', v4'⟩
      · -- both passages are the migrating one
        have hqq : q = q' := hP.passage_ext hPv (u1.trans u1'.symm) (u2.trans u2'.symm)
        subst hqq
        simp only [lt_irrefl, and_false, or_false]
        constructor <;> intro h <;> linarith
      · -- the first passage is the migrating one
        rw [u5, v5', u3, u4, v3', u1, u2]
        rw [u1] at hq
        by_cases hA : (a.2.val : ℤ) = (edge q'.1 q'.2).2.val + k * m
        · have hown : edge q'.1 q'.2 = a :=
            Prod.ext hq ((zmod_val_eq_add_mul_iff _ _ _).1 hA).2.symm
          have hθ : ¬ θ a b < θ (edge q'.1 q'.2) (edge q'.1 (!q'.2)) := by
            rw [hown] at cP' nu' ⊢
            have hne : edge q'.1 (!q'.2) ≠ b := fun h => nu' ⟨rfl, h⟩
            exact not_lt.2 ((hP.before_iff _ _ _ cP' hM.cross_old.1).1 (hM.last _ cP' hne)).le
          constructor
          · rintro (h | h)
            · omega
            · exact absurd h.2 hθ
          · rintro (h | h) <;> omega
        · by_cases hA1 : (a.2.val : ℤ) + 1 = (edge q'.1 q'.2).2.val + k * m
          · have hown : edge q'.1 q'.2 = cyclicNext K m a := by
              refine Prod.ext hq ?_
              have h3 := (zmod_intCast_eq_iff ((a.2.val : ℤ) + 1) (edge q'.1 q'.2).2).2 ⟨k, hA1⟩
              simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one] at h3
              exact h3.symm
            have hθ : θ' (cyclicNext K m a) b <
                θ' (edge q'.1 q'.2) (edge' (ε q'.1) (!q'.2)) := by
              rw [v3'] at cQ'
              rw [hown] at cP' v4' cQ' ⊢
              rw [if_neg (fun h => hbn h.1.symm)] at v4'
              rw [v4'] at cQ' ⊢
              have hne : edge q'.1 (!q'.2) ≠ b := by
                intro h
                rw [h] at cP'
                exact hM.cross_old.2 cP'
              exact (hQ.before_iff _ _ _ hM.cross_new.2 cQ').1 (hM.first _ cQ' hne)
            constructor
            · intro _
              exact Or.inr ⟨hA1, hθ⟩
            · intro _
              left
              omega
          · constructor
            · rintro (h | h)
              · left
                omega
              · exact absurd h.1 hA
            · rintro (h | h)
              · left
                omega
              · exact absurd h.1 hA1
    · rcases key q' with ⟨u1', u2', u3', u4', u5'⟩ | ⟨nu', v3', v5', v4'⟩
      · -- the second passage is the migrating one
        rw [v5, u5', v3, u3', u4', u1', u2']
        rw [u1'] at hq
        by_cases hA : ((edge q.1 q.2).2.val : ℤ) = a.2.val + k * m
        · have hown : edge q.1 q.2 = a :=
            Prod.ext hq.symm ((zmod_val_eq_add_mul_iff _ _ _).1 hA).2
          have hθ : θ (edge q.1 q.2) (edge q.1 (!q.2)) < θ a b := by
            rw [hown] at cP nu ⊢
            have hne : edge q.1 (!q.2) ≠ b := fun h => nu ⟨rfl, h⟩
            exact (hP.before_iff _ _ _ cP hM.cross_old.1).1 (hM.last _ cP hne)
          constructor
          · intro _
            left
            omega
          · intro _
            exact Or.inr ⟨hA, hθ⟩
        · by_cases hA1 : ((edge q.1 q.2).2.val : ℤ) = a.2.val + 1 + k * m
          · have hown : edge q.1 q.2 = cyclicNext K m a := by
              refine Prod.ext hq.symm ?_
              have h3 := (zmod_intCast_eq_iff ((a.2.val : ℤ) + 1) (edge q.1 q.2).2).2
                ⟨-k, by rw [hA1]; ring⟩
              simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one] at h3
              exact h3.symm
            have hθ : ¬ θ' (edge q.1 q.2) (edge' (ε q.1) (!q.2)) < θ' (cyclicNext K m a) b := by
              rw [v3] at cQ
              rw [hown] at cP v4 cQ ⊢
              rw [if_neg (fun h => hbn h.1.symm)] at v4
              rw [v4] at cQ ⊢
              have hne : edge q.1 (!q.2) ≠ b := by
                intro h
                rw [h] at cP
                exact hM.cross_old.2 cP
              exact not_lt.2 ((hQ.before_iff _ _ _ hM.cross_new.2 cQ).1 (hM.first _ cQ hne)).le
            constructor
            · rintro (h | h) <;> omega
            · rintro (h | h)
              · omega
              · exact absurd h.2 hθ
          · constructor
            · rintro (h | h)
              · left
                omega
              · exact absurd h.1 hA
            · rintro (h | h)
              · left
                omega
              · exact absurd h.1 hA1
      · -- neither passage is the migrating one
        rw [v5, v5', v3, v3']
        refine or_congr Iff.rfl (and_congr_right fun hX => ?_)
        have hown : edge q'.1 q'.2 = edge q.1 q.2 :=
          Prod.ext hq ((zmod_val_eq_add_mul_iff _ _ _).1 hX).2.symm
        rw [v3] at cQ
        rw [v3', hown] at cQ'
        rw [hown] at cP' v4' ⊢
        rw [← hP.before_iff _ _ _ cP cP', ← hQ.before_iff _ _ _ cQ cQ']
        exact hM.before_iff_of_cross hPv hQv cP cP' cQ cQ' v4 v4'
  have hfst : ∀ q : C × Bool, (edge' (ε q.1) q.2).1 = (edge q.1 q.2).1 := fun q => by
    rcases key q with ⟨u1, -, u3, -, -⟩ | ⟨-, v3, -, -⟩
    · rw [u3, u1]
      rfl
    · rw [v3]
  obtain ⟨e1, e2⟩ := killList_nxt_map_of_lift hP hQ hPv hQv List.nodup_nil
    (fun q => (ε q.1, q.2)) (fun q => by simp) (fun c _ => ⟨(ε.symm c.1, c.2), by simp⟩) N hN
    hfst hord
  refine ⟨ε, GaussCode.eq_map_of_forall ε e1 (fun c => ?_) e2.symm, fun c β => hfst (c, β)⟩
  have h1 := hQ.sgn_iff (ε c)
  have h2 := hM.left_migrateVisit hPv hQv (hP.cross c)
  rw [← hε c] at h2
  exact Bool.eq_iff_iff.2 (h1.trans (h2.symm.trans (hP.sgn_iff c).symm))

end PatternCode

end Reidemeister
