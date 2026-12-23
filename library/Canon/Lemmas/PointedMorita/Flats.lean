import Canon.Lemmas.PointedMorita.BoxLabels

/-!
# Boxes that meet the same flats

Let `ℝⁿ` be cut by hyperplanes perpendicular to the axes.  Two boxes that meet the same flats of the
flag, the intersections of hyperplanes in the directions before some `d`, need not meet the same
hyperplanes: in the directions after one in which they meet none they may differ.

## Main results

* `FactorizationHomology.Stratification.exists_of_meetSameFlats_lowerSets`,
  `FactorizationHomology.Stratification.MeetSameFlats.lowerSets`
-/

universe u

open Set

noncomputable section

namespace FactorizationHomology

namespace RnBox

variable {n : ℕ}

theorem openSet_mono {a b : RnBox n} (h : a ≤ b) : a.openSet.{u} ≤ b.openSet :=
  fun _ hx => RnBox.set_mono h hx

/-- The box with another side in the direction `d`. -/
def withSide (a : RnBox n) (d : Fin n) {x y : ℝ} (h : x < y) : RnBox n :=
  RnBox.ofEnds (Function.update a.lo d x) (Function.update a.hi d y) fun e => by
    rcases eq_or_ne e d with rfl | he
    · simpa using h
    · simpa [he] using a.lo_lt_hi e

end RnBox

namespace Stratification

variable {n m : ℕ} {X : Stratification n m} {a b : RnBox n}

theorem meetSameFlats_openSet_iff {𝒯 : Set (Set (Fin n))} :
    X.MeetSameFlats 𝒯 a.openSet.{u} b.openSet ↔ ∀ T ∈ 𝒯, ∀ x : Fin n → ℝ,
      (∀ d ∈ T, x d ∈ range (X.cut d)) → ((∀ d ∈ T, x d ∈ Ioo (a.lo d) (a.hi d)) ↔
        ∀ d ∈ T, x d ∈ Ioo (b.lo d) (b.hi d)) :=
  forall₂_congr fun _ _ => ULift.up_surjective.forall.trans <| forall₂_congr fun _ _ =>
    iff_congr RnBox.exists_mem_openSet_iff RnBox.exists_mem_openSet_iff

/-- Two boxes meet the same flats in single directions if they meet the same hyperplanes. -/
theorem meetSameFlats_singletons_iff :
    X.MeetSameFlats (range ({·})) a.openSet.{u} b.openSet ↔
      ∀ d i, X.cut d i ∈ Ioo (a.lo d) (a.hi d) ↔ X.cut d i ∈ Ioo (b.lo d) (b.hi d) := by
  rw [meetSameFlats_openSet_iff, forall_mem_range]
  simp only [mem_singleton_iff, forall_eq]
  exact forall_congr' fun d => ⟨fun h i => h (fun _ => X.cut d i) ⟨i, rfl⟩,
    fun h x ⟨i, hi⟩ => hi ▸ h i⟩

/-- If two boxes meet the same flats of the flag, they meet the same hyperplanes in all directions
before one in which the larger meets none. -/
theorem exists_of_meetSameFlats_lowerSets (hab : a ≤ b)
    (h : X.MeetSameFlats {T | IsLowerSet T} a.openSet.{u} b.openSet) :
    X.MeetSameFlats (range ({·})) a.openSet.{u} b.openSet ∨
      ∃ d, (∀ i, X.cut d i ∉ Ioo (b.lo d) (b.hi d)) ∧ ∀ e < d, ∀ i,
        X.cut e i ∈ Ioo (a.lo e) (a.hi e) ↔ X.cut e i ∈ Ioo (b.lo e) (b.hi e) := by
  rw [meetSameFlats_openSet_iff] at h
  rw [meetSameFlats_singletons_iff]
  -- a lower set of directions in each of which `b` meets a hyperplane
  have key (T : Set (Fin n)) (hT : IsLowerSet T)
      (hT' : ∀ d ∈ T, ∃ t ∈ range (X.cut d), t ∈ Ioo (b.lo d) (b.hi d)) (d) (hd : d ∈ T) (i) :
      X.cut d i ∈ Ioo (a.lo d) (a.hi d) ↔ X.cut d i ∈ Ioo (b.lo d) (b.hi d) := by
    refine ⟨fun hi => ⟨(hab d).1.trans_lt hi.1, hi.2.trans_le (hab d).2⟩, fun hi => ?_⟩
    choose! f hf hf' using hT'
    have hx (P : Fin n → ℝ → Prop) (h₀ : P d (X.cut d i)) (h₁ : ∀ e ∈ T, P e (f e)) (e)
        (he : e ∈ T) : P e (Function.update f d (X.cut d i) e) := by
      rcases eq_or_ne e d with rfl | hne
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hne]
        exact h₁ e he
    have := (h T hT _ (hx (fun e t => t ∈ range (X.cut e)) ⟨i, rfl⟩ hf)).2
      (hx (fun e t => t ∈ Ioo (b.lo e) (b.hi e)) hi hf') d hd
    rwa [Function.update_self] at this
  by_cases hb : ∀ d, ∃ t ∈ range (X.cut d), t ∈ Ioo (b.lo d) (b.hi d)
  · exact .inl fun d i => key univ isLowerSet_univ (fun d _ => hb d) d trivial i
  push Not at hb
  obtain ⟨d, hd, hmin⟩ :=
    wellFounded_lt.has_min {d | ∀ t ∈ range (X.cut d), t ∉ Ioo (b.lo d) (b.hi d)} hb
  refine .inr ⟨d, fun i => hd _ ⟨i, rfl⟩, fun e he =>
    key (Iio d) (isLowerSet_Iio d) (fun e he => ?_) e he⟩
  by_contra! h
  exact hmin e h he

/-- Two boxes that meet the same hyperplanes meet the same flats. -/
theorem MeetSameFlats.of_singletons (h : X.MeetSameFlats (range ({·})) a.openSet.{u} b.openSet)
    (𝒯 : Set (Set (Fin n))) : X.MeetSameFlats 𝒯 a.openSet.{u} b.openSet :=
  meetSameFlats_openSet_iff.2 fun _ _ x hx => forall₂_congr fun d hd => by
    obtain ⟨i, hi⟩ := hx d hd
    exact hi ▸ meetSameFlats_singletons_iff.1 h d i

/-- If a stratification has no hyperplanes in the direction `d`, two boxes that meet the same
hyperplanes in the directions before `d` meet the same flats of the flag. -/
theorem MeetSameFlats.lowerSets {Y : Stratification n m} {d : Fin n}
    (hd : ∀ t, t ∉ range (X.cut d)) (h : ∀ e < d, range (X.cut e) ⊆ range (Y.cut e))
    (hab : Y.MeetSameFlats (range ({·})) a.openSet.{u} b.openSet) :
    X.MeetSameFlats {T | IsLowerSet T} a.openSet.{u} b.openSet := by
  rw [meetSameFlats_singletons_iff] at hab
  refine meetSameFlats_openSet_iff.2 fun T hT x hx => forall₂_congr fun e he => ?_
  obtain ⟨i, hi⟩ := h e (not_le.1 fun h => hd _ (hx d (hT h he))) (hx e he)
  exact hi ▸ hab e i

end Stratification

end FactorizationHomology
