/-
Simple closed paths of chords on surfaces given by chord systems.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.CutFlags
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.EulerCount
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Orientation

/-!
# Cutting a sheet along a closed path of chords

A closed path of chords through different interior points cuts off a piece which is a disc.  On a
disc there is also an orientation: a sign of the flags that changes with the end, the side and, off
the rim, the polygon.

## Main definitions

* `LowDimensionalTopology.Matching.Sheet.Path`: a closed path of chords through different interior points.
* `LowDimensionalTopology.Matching.Sheet.Path.flags`: the flags of its chords.

## Main results

* `LowDimensionalTopology.Matching.Sheet.Path.exists_piece`: **the disc that it cuts off**.
* `LowDimensionalTopology.Matching.Sheet.exists_orientation`: the orientation.
-/

namespace LowDimensionalTopology.Matching.Sheet

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness

variable {n : ℕ} {R : Rim n} (S : Sheet R)

/-- A closed path of `m + 2` chords through different interior points: the chord at the level
`level i` runs from `pt i` to `pt (i + 1)`. -/
structure Path (m : ℕ) where
  /-- The points. -/
  pt : Fin (m + 2) → Fin n × ℤ
  /-- The levels of the chords. -/
  level : Fin (m + 2) → ZMod n
  /-- The points are of the surface. -/
  pt_mem : ∀ i, pt i ∈ S.pts
  /-- The points differ. -/
  pt_injective : Function.Injective pt
  /-- The chords join successive points. -/
  mate_pt : ∀ i, S.mate (level i) (.inl (pt i)) = .inl (pt (i + 1))
  /-- Successive chords have different levels. -/
  level_ne : ∀ i, level i ≠ level (i + 1)

variable {S} {m : ℕ} (P : S.Path m)

/-- The flags of the chords of a path. -/
def Path.flags : Set (R.Flag S.pts) :=
  {x | ∃ i, x.1.1 = P.level i ∧ (x.1.2.1 = .inl (P.pt i) ∨ x.1.2.1 = .inl (P.pt (i + 1)))}

/-- The chord before a point of the path. -/
theorem Path.mate_succ (i : Fin (m + 2)) :
    S.mate (P.level i) (.inl (P.pt (i + 1))) = .inl (P.pt i) := by
  rw [← P.mate_pt i, S.mate_mate _ _ ((R.inl_mem_levelPts S.pts _).2 (P.pt_mem i))]

/-- Two flags of one point are at the same place. -/
theorem circle_point {x y : R.Flag S.pts}
    (h : circleSetoid (R.changeSide S.pts) (R.changePolygon S.pts) x y) {p : Fin n × ℤ}
    (hx : x.1.2.1 = .inl p) : y.1.2.1 = .inl p := by
  have hle : circleSetoid (R.changeSide S.pts) (R.changePolygon S.pts) ≤
      Setoid.ker fun u : R.Flag S.pts => u.1.2.1 = .inl p := by
    refine circleSetoid_le (fun u => propext ?_) fun u => propext ?_
    · obtain ⟨⟨k, q, b⟩, hu⟩ := u
      cases b <;> dsimp only <;> rw [Rim.changeSide_val] <;> rcases q with q | q <;>
        simp [Rim.stepFlag]
    · dsimp only
      rw [Rim.changePolygon_val]
      split <;> rfl
  exact (Iff.of_eq (hle h)).1 hx

/-- An interior point is off the boundary. -/
theorem changePolygon_ne {x : R.Flag S.pts} {p : Fin n × ℤ} (hx : x.1.2.1 = .inl p) :
    R.changePolygon S.pts x ≠ x := fun e => by
  rw [Rim.changePolygon_eq_self_iff, hx] at e
  exact e (R.meets_inl p _)

/-- The flags at one point are joined. -/
theorem circle_of_point [NeZero n] {x y : R.Flag S.pts} {p : Fin n × ℤ} (hx : x.1.2.1 = .inl p)
    (hy : y.1.2.1 = .inl p) :
    circleSetoid (R.changeSide S.pts) (R.changePolygon S.pts) x y := by
  set c := circleSetoid (R.changeSide S.pts) (R.changePolygon S.pts)
  have hsame : ∀ u v : R.Flag S.pts, u.1.1 = v.1.1 → u.1.2.1 = .inl p → v.1.2.1 = .inl p →
      c u v := by
    rintro ⟨⟨k, q, b⟩, hu⟩ ⟨⟨k', q', b'⟩, hv⟩ e e₁ e₂
    dsimp only at e e₁ e₂
    subst e e₁ e₂
    by_cases hb : b' = b
    · subst hb; exact Setoid.refl' c _
    · obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
      have e : R.changePolygon S.pts ⟨(k, .inl p, b), hu⟩ = ⟨(k, .inl p, !b), hv⟩ :=
        Subtype.ext (by rw [Rim.changePolygon_val, if_pos hv.2])
      exact e ▸ circleSetoid_right _ _ _
  have hp : p ∈ S.pts := (R.inl_mem_levelPts S.pts x.1.1).1 (hx ▸ x.2.1)
  have hlev : ∀ (j : ℕ) (v : R.Flag S.pts), v.1.1 = j → v.1.2.1 = .inl p →
      c ⟨((0 : ZMod n), .inl p, true), by simpa using hp, R.meets_inl p _⟩ v := by
    intro j
    induction j with
    | zero => exact fun v hv hv' => hsame _ v (by simp [hv]) rfl hv'
    | succ j ih =>
      intro v hv hv'
      let w : R.Flag S.pts := ⟨((j : ZMod n), .inl p, true), by simpa using hp, R.meets_inl p _⟩
      refine Setoid.trans' c (ih w rfl rfl)
        (Setoid.trans' c (circleSetoid_left (R.changeSide S.pts) (R.changePolygon S.pts) w)
          (hsame _ _ ?_ ?_ hv'))
      · simp [Rim.changeSide_val, Rim.stepFlag, w, hv]
      · simp [Rim.changeSide_val, Rim.stepFlag, w]
  exact Setoid.trans' c
    (Setoid.symm' c (hlev x.1.1.val x (ZMod.natCast_zmod_val _).symm hx))
    (hlev y.1.1.val y (ZMod.natCast_zmod_val _).symm hy)

/-- **The flags of a path are those of a simple closed path off the boundary.** -/
theorem Path.isCutCycle [NeZero n] :
    IsCutCycle S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts) P.flags where
  apply₀ := by
    rintro x ⟨i, hk, hp⟩
    refine ⟨i, hk, ?_⟩
    rcases hp with hp | hp <;> simp only [changeEnd_val, hk, hp]
    · exact Or.inr (P.mate_pt i)
    · exact Or.inl (P.mate_succ i)
  apply₂ := by
    rintro x ⟨i, hk, hp⟩
    refine ⟨i, ?_, ?_⟩ <;> rw [Rim.changePolygon_val] <;> split <;> assumption
  interior := by
    rintro x ⟨i, -, hp | hp⟩ y hxy <;> exact changePolygon_ne (circle_point hxy hp)
  card_point := by
    rintro x ⟨i, -, hp⟩
    obtain ⟨j, hj⟩ : ∃ j, x.1.2.1 = .inl (P.pt (j + 1)) := by
      rcases hp with hp | hp
      · exact ⟨i - 1, by rw [hp, sub_add_cancel]⟩
      · exact ⟨i, hp⟩
    let f : Bool × Bool → {y // y ∈ P.flags ∧
        circleSetoid (R.changeSide S.pts) (R.changePolygon S.pts) x y} := fun q =>
      ⟨⟨(cond q.1 (P.level j) (P.level (j + 1)), .inl (P.pt (j + 1)), q.2),
          (R.inl_mem_levelPts S.pts _).2 (P.pt_mem _), R.meets_inl _ _⟩,
        by
          cases q.1
          · exact ⟨j + 1, rfl, Or.inl rfl⟩
          · exact ⟨j, rfl, Or.inr rfl⟩, circle_of_point hj rfl⟩
    have hf : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · rintro ⟨_ | _, b⟩ ⟨_ | _, b'⟩ e <;>
          simp only [f, Subtype.mk.injEq, Prod.mk.injEq, cond_true, cond_false, true_and] at e
        all_goals first
          | rw [e]
          | exact absurd e.1 (P.level_ne j).symm
          | exact absurd e.1 (P.level_ne j)
      · rintro ⟨y, ⟨l, hk, hl⟩, hxy⟩
        have hy := circle_point hxy hj
        obtain ⟨⟨k, q, b⟩, hq⟩ := y
        dsimp only at hk hl hy
        subst hk hy
        rcases hl with e | e <;> have e' := P.pt_injective (Sum.inl_injective e)
        · exact ⟨(false, b), Subtype.ext (Subtype.ext (by simp [f, e']))⟩
        · obtain rfl := add_right_cancel e'
          exact ⟨(true, b), Subtype.ext (Subtype.ext (by simp [f]))⟩
    rw [← Nat.card_eq_of_bijective f hf]
    simp
  connected := by
    set E := Relation.EqvGen fun a b : R.Flag S.pts => a ∈ P.flags ∧ b ∈ P.flags ∧
      (b = S.changeEnd a ∨ b = R.changePolygon S.pts a ∨
        circleSetoid (R.changeSide S.pts) (R.changePolygon S.pts) a b)
    let base : Fin (m + 2) → R.Flag S.pts := fun i =>
      ⟨(P.level i, .inl (P.pt i), true), (R.inl_mem_levelPts S.pts _).2 (P.pt_mem i),
        R.meets_inl _ _⟩
    let top : Fin (m + 2) → R.Flag S.pts := fun i =>
      ⟨(P.level i, .inl (P.pt (i + 1)), true), (R.inl_mem_levelPts S.pts _).2 (P.pt_mem _),
        R.meets_inl _ _⟩
    have hbase : ∀ i, base i ∈ P.flags := fun i => ⟨i, rfl, Or.inl rfl⟩
    have htop : ∀ i, top i ∈ P.flags := fun i => ⟨i, rfl, Or.inr rfl⟩
    have hend : ∀ i, E (base i) (top i) := fun i => Relation.EqvGen.rel _ _
      ⟨hbase i, htop i, Or.inl (Subtype.ext (by simp [changeEnd_val, base, top, P.mate_pt]))⟩
    have hnext : ∀ i, E (top i) (base (i + 1)) := fun i => Relation.EqvGen.rel _ _
      ⟨htop i, hbase _, Or.inr (Or.inr (circle_of_point (p := P.pt (i + 1)) rfl rfl))⟩
    have hall : ∀ i : Fin (m + 2), E (base 0) (base i) := by
      refine Fin.induction (Relation.EqvGen.refl _) fun i ih => ?_
      rw [← Fin.coeSucc_eq_succ]
      exact (ih.trans _ _ _ (hend _)).trans _ _ _ (hnext _)
    have hany : ∀ x ∈ P.flags, E (base 0) x := by
      intro x hx
      obtain ⟨i, hk, hp | hp⟩ := hx
      · refine (hall i).trans _ _ _ (Relation.EqvGen.rel _ _
          ⟨hbase i, ⟨i, hk, Or.inl hp⟩, Or.inr (Or.inr (circle_of_point rfl hp))⟩)
      · refine ((hall i).trans _ _ _ (hend i)).trans _ _ _ (Relation.EqvGen.rel _ _
          ⟨htop i, ⟨i, hk, Or.inr hp⟩, Or.inr (Or.inr (circle_of_point rfl hp))⟩)
    exact fun x hx y hy => ((hany x hx).symm _ _).trans _ _ _ (hany y hy)

/-- **The disc that a path cuts off.** -/
theorem Path.exists_piece [NeZero n] (hS : S.IsSpherical) (hc : S.IsConnected) :
    ∃ K, ∃ hK : IsPiece S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)
        S.isBorderedSurface.invol₂ K,
      (∀ x, ¬ (x ∈ K ↔ R.changePolygon S.pts x ∈ K) ↔ x ∈ P.flags) ∧
      FlagSurface.IsConnected (S.changeEnd.subtypePerm hK.mem₀)
        ((R.changeSide S.pts).subtypePerm hK.mem₁)
        ((cutPerm _ S.isBorderedSurface.invol₂ K).subtypePerm (cutPerm_mem_iff _)) ∧
      eulerChar (S.changeEnd.subtypePerm hK.mem₀) ((R.changeSide S.pts).subtypePerm hK.mem₁)
        ((cutPerm _ S.isBorderedSurface.invol₂ K).subtypePerm (cutPerm_mem_iff _)) = 1 := by
  obtain ⟨x₀, -, hx₀⟩ := S.exists_boundary_flag ⟨0, NeZero.pos n⟩
  exact P.isCutCycle.exists_piece S.isBorderedSurface hc (S.eulerChar_eq_one hS hc) hx₀
    (m := ⟨(P.level 0, .inl (P.pt 0), true), (R.inl_mem_levelPts S.pts _).2 (P.pt_mem 0),
      R.meets_inl _ _⟩) ⟨0, rfl, Or.inl rfl⟩

/-- **A sheet that is a disc is oriented.** -/
theorem exists_orientation (S : Sheet R) [NeZero n] (hS : S.IsSpherical) (hc : S.IsConnected) :
    ∃ ε : R.Flag S.pts → Bool, (∀ x, ε (S.changeEnd x) = !ε x) ∧
      (∀ x, ε (R.changeSide S.pts x) = !ε x) ∧
      ∀ x, R.changePolygon S.pts x ≠ x → ε (R.changePolygon S.pts x) = !ε x := by
  obtain ⟨x₀, -, hx₀⟩ := S.exists_boundary_flag ⟨0, NeZero.pos n⟩
  refine Matching.exists_orientation S.isBorderedSurface hc (S.eulerChar_eq_one hS hc) hx₀
    (t := fun x => x.1.2.2) (s := R.sign S.pts) (fun x => ?_) (fun x hx => ?_)
    S.sign_changeEnd (R.sign_changeSide S.pts)
  · obtain ⟨⟨k, p, b⟩, hx⟩ := x
    cases b <;> rfl
  · rw [Rim.changePolygon_val]
    split
    · rfl
    · exact absurd (Subtype.ext (by rw [Rim.changePolygon_val, if_neg ‹_›])) hx

end LowDimensionalTopology.Matching.Sheet
