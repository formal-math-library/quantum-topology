/-
Framings of flow categories with further coordinates.
-/
import Canon.Lemmas.StatementNotions.FlowRealization.Framing

/-!
# Further coordinates for a framed flow category

The space in which the morphisms of a flow category are immersed can be enlarged by further
coordinates.  A family of numbers for every morphism, additive for the composition, gives the new
coordinates of the points of the morphisms; the frames are enlarged by the unit vectors of the new
coordinates.

## Main definitions

* `StatementNotions.KhovanovFlow.Shift C g e`: additive families of numbers for the morphisms.
* `StatementNotions.FlowFraming.extend I κ`: the framing with the new coordinates `κ`.

## Main results

* `StatementNotions.FlowFraming.tube_extend`: the points of the tube.
-/

universe v u

open CategoryTheory

namespace StatementNotions

variable {C : Type u} [Category.{v} C] [∀ x y : C, TopologicalSpace (x ⟶ y)] {g : C → ℕ} {N : ℕ}
  {d e : Fin N → ℕ}

namespace KhovanovFlow

/-- A continuous family of numbers for the morphisms of a flow category that is additive for the
composition: one number for every coordinate `k` of the spaces `ℝ^{eᵢ}`, zero unless the level `i`
lies between the levels of the two objects. -/
structure Shift (C : Type u) [Category.{v} C] [∀ x y : C, TopologicalSpace (x ⟶ y)] (g : C → ℕ)
    (e : Fin N → ℕ) where
  /-- The numbers of a morphism. -/
  shift : ∀ ⦃x y : C⦄, (x ⟶ y) → (Σ i : Fin N, Fin (e i)) → ℝ
  continuous_shift : ∀ x y : C, Continuous fun f : x ⟶ y => shift f
  shift_eq_zero : ∀ ⦃x y : C⦄ (f : x ⟶ y) (k : Σ i : Fin N, Fin (e i)),
    ¬ (g y ≤ k.1 ∧ k.1 < g x) → shift f k = 0
  shift_comp : ∀ ⦃x y z : C⦄ (f : x ⟶ y) (h : y ⟶ z), shift (f ≫ h) = shift f + shift h

/-- The point of the larger space with given old and new coordinates. -/
noncomputable def join (v : FlowSpace d) (w : (Σ i : Fin N, Fin (e i)) → ℝ) :
    FlowSpace fun i => d i + e i :=
  WithLp.toLp 2 (Sum.elim (fun i => v (.inl i)) fun k =>
    Fin.append (fun j => v (.inr ⟨k.1, j⟩)) (fun j => w ⟨k.1, j⟩) k.2)

/-- The old coordinates of a family of numbers. -/
def old (b : (Σ i : Fin N, Fin (d i + e i)) → ℝ) (k : Σ i : Fin N, Fin (d i)) : ℝ :=
  b ⟨k.1, Fin.castAdd _ k.2⟩

/-- The new coordinates of a family of numbers. -/
def new (b : (Σ i : Fin N, Fin (d i + e i)) → ℝ) (k : Σ i : Fin N, Fin (e i)) : ℝ :=
  b ⟨k.1, Fin.natAdd _ k.2⟩

@[simp]
theorem join_inl (v : FlowSpace d) (w : (Σ i : Fin N, Fin (e i)) → ℝ) (i : Fin N) :
    join v w (.inl i) = v (.inl i) :=
  rfl

@[simp]
theorem join_castAdd (v : FlowSpace d) (w : (Σ i : Fin N, Fin (e i)) → ℝ) (i : Fin N)
    (j : Fin (d i)) : join v w (.inr ⟨i, Fin.castAdd _ j⟩) = v (.inr ⟨i, j⟩) :=
  Fin.append_left (fun j => v (.inr ⟨i, j⟩)) (fun j => w ⟨i, j⟩) j

@[simp]
theorem join_natAdd (v : FlowSpace d) (w : (Σ i : Fin N, Fin (e i)) → ℝ) (i : Fin N)
    (j : Fin (e i)) : join v w (.inr ⟨i, Fin.natAdd _ j⟩) = w ⟨i, j⟩ :=
  Fin.append_right (fun j => v (.inr ⟨i, j⟩)) (fun j => w ⟨i, j⟩) j

/-- The family of numbers with given old and new coordinates. -/
def both (v : (Σ i : Fin N, Fin (d i)) → ℝ) (w : (Σ i : Fin N, Fin (e i)) → ℝ)
    (k : Σ i : Fin N, Fin (d i + e i)) : ℝ :=
  Fin.append (fun j => v ⟨k.1, j⟩) (fun j => w ⟨k.1, j⟩) k.2

@[simp]
theorem old_both (v : (Σ i : Fin N, Fin (d i)) → ℝ) (w : (Σ i : Fin N, Fin (e i)) → ℝ) :
    old (both v w) = v :=
  funext fun k => Fin.append_left (fun j => v ⟨k.1, j⟩) (fun j => w ⟨k.1, j⟩) k.2

@[simp]
theorem new_both (v : (Σ i : Fin N, Fin (d i)) → ℝ) (w : (Σ i : Fin N, Fin (e i)) → ℝ) :
    new (both v w) = w :=
  funext fun k => Fin.append_right (fun j => v ⟨k.1, j⟩) (fun j => w ⟨k.1, j⟩) k.2

/-- A property of the old and of the new coordinates is one of all coordinates. -/
theorem forall_coordinates {P : (Σ i : Fin N, Fin (d i + e i)) → Prop} :
    (∀ k, P k) ↔ (∀ k : Σ i : Fin N, Fin (d i), P ⟨k.1, Fin.castAdd _ k.2⟩) ∧
      ∀ k : Σ i : Fin N, Fin (e i), P ⟨k.1, Fin.natAdd _ k.2⟩ :=
  ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun h ⟨i, j⟩ =>
    Fin.addCases (fun j => h.1 ⟨i, j⟩) (fun j => h.2 ⟨i, j⟩) j⟩

/-- Two points of the larger space with the same old and new coordinates are equal. -/
theorem ext_coordinates {v w : FlowSpace fun i => d i + e i}
    (h₁ : ∀ i, v (.inl i) = w (.inl i))
    (h₂ : ∀ i (j : Fin (d i)), v (.inr ⟨i, Fin.castAdd _ j⟩) = w (.inr ⟨i, Fin.castAdd _ j⟩))
    (h₃ : ∀ i (j : Fin (e i)), v (.inr ⟨i, Fin.natAdd _ j⟩) = w (.inr ⟨i, Fin.natAdd _ j⟩)) :
    v = w := by
  ext κ
  rcases κ with i | ⟨i, j⟩
  · exact h₁ i
  · exact Fin.addCases (h₂ i) (h₃ i) j

/-- A point of the larger space determines its old and its new coordinates. -/
theorem join_eq_join {v v' : FlowSpace d} {w w' : (Σ i : Fin N, Fin (e i)) → ℝ} :
    join v w = join v' w' ↔ v = v' ∧ w = w' := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [h.1, h.2]⟩
  · ext κ
    rcases κ with i | ⟨i, j⟩
    · exact congrArg (fun v : FlowSpace fun i => d i + e i => v (.inl i)) h
    · have h₁ := congrArg (fun v : FlowSpace fun i => d i + e i => v (.inr ⟨i, Fin.castAdd _ j⟩)) h
      simpa only [join_castAdd] using h₁
  · funext ⟨i, j⟩
    have h₁ := congrArg (fun v : FlowSpace fun i => d i + e i => v (.inr ⟨i, Fin.natAdd _ j⟩)) h
    simpa only [join_natAdd] using h₁

theorem join_add (v v' : FlowSpace d) (w w' : (Σ i : Fin N, Fin (e i)) → ℝ) :
    join (v + v') (w + w') = join v w + join v' w' :=
  ext_coordinates (fun i => by simp) (fun i j => by simp) fun i j => by simp

theorem join_smul (c : ℝ) (v : FlowSpace d) (w : (Σ i : Fin N, Fin (e i)) → ℝ) :
    join (c • v) (c • w) = c • join v w :=
  ext_coordinates (fun i => by simp) (fun i j => by simp) fun i j => by simp

theorem join_zero : join (0 : FlowSpace d) (0 : (Σ i : Fin N, Fin (e i)) → ℝ) = 0 :=
  ext_coordinates (fun i => by simp) (fun i j => by simp) fun i j => by simp

theorem join_sum {ι : Type*} (s : Finset ι) (v : ι → FlowSpace d)
    (w : ι → (Σ i : Fin N, Fin (e i)) → ℝ) :
    join (∑ i ∈ s, v i) (∑ i ∈ s, w i) = ∑ i ∈ s, join (v i) (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, join_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi,
      join_add, ih]

theorem continuous_join {X : Type*} [TopologicalSpace X] {v : X → FlowSpace d}
    {w : X → (Σ i : Fin N, Fin (e i)) → ℝ} (hv : Continuous v) (hw : Continuous w) :
    Continuous fun x => join (v x) (w x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun κ => ?_)
  rcases κ with i | ⟨i, j⟩
  · exact (PiLp.continuous_apply 2 _ _).comp hv
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Sum.elim_inr, Fin.append_left]
      exact (PiLp.continuous_apply 2 _ _).comp hv
    · simp only [Sum.elim_inr, Fin.append_right]
      exact (continuous_apply _).comp hw

theorem isBetween_join {a b : ℕ} {v : FlowSpace d} {w : (Σ i : Fin N, Fin (e i)) → ℝ}
    (hv : v.IsBetween a b) (hw : ∀ k, ¬ (a ≤ k.1 ∧ k.1 < b) → w k = 0) :
    (join v w).IsBetween a b := by
  refine ⟨hv.1, fun ⟨i, j⟩ hk => ?_⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [join_castAdd]
    exact hv.2 ⟨i, j⟩ hk
  · rw [join_natAdd]
    exact hw ⟨i, j⟩ hk

open Classical in
/-- The unit vector of a new coordinate if its level lies between two levels, and zero otherwise. -/
noncomputable def unit (a b : ℕ) (k : Σ i : Fin N, Fin (e i)) : (Σ i : Fin N, Fin (e i)) → ℝ :=
  if a ≤ k.1 ∧ k.1 < b then Pi.single k 1 else 0

theorem unit_apply_eq_zero {a b : ℕ} (k : Σ i : Fin N, Fin (e i)) {l : Σ i : Fin N, Fin (e i)}
    (hl : ¬ (a ≤ l.1 ∧ l.1 < b)) : unit a b k l = 0 := by
  rw [unit]
  split_ifs with hk
  · refine Pi.single_eq_of_ne ?_ 1
    rintro rfl
    exact hl hk
  · rfl

theorem unit_add_unit {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (k : Σ i : Fin N, Fin (e i)) :
    unit b c k + unit a b k = unit a c k := by
  rw [unit, unit, unit]
  by_cases h : b ≤ k.1
  · rw [if_neg (c := a ≤ k.1 ∧ k.1 < b) fun h' => absurd h'.2 (not_lt.2 h), add_zero]
    exact if_congr ⟨fun h' => ⟨hab.trans h'.1, h'.2⟩, fun h' => ⟨h, h'.2⟩⟩ rfl rfl
  · rw [if_neg (c := b ≤ k.1 ∧ k.1 < c) fun h' => h h'.1, zero_add]
    exact if_congr ⟨fun h' => ⟨h'.1, h'.2.trans_le hbc⟩, fun h' => ⟨h'.1, not_le.1 h⟩⟩ rfl rfl

/-- A combination of the unit vectors between two levels. -/
theorem sum_smul_unit (a b : ℕ) (w : (Σ i : Fin N, Fin (e i)) → ℝ) :
    ∑ k, w k • unit a b k = fun k => if a ≤ k.1 ∧ k.1 < b then w k else 0 := by
  funext l
  rw [Finset.sum_apply, Finset.sum_eq_single l]
  · rw [Pi.smul_apply, unit]
    split_ifs with hl
    · rw [Pi.single_eq_same, smul_eq_mul, mul_one]
    · rw [Pi.zero_apply, smul_zero]
  · intro k _ hk
    rw [Pi.smul_apply, unit]
    split_ifs with hl
    · rw [Pi.single_eq_of_ne hk.symm, smul_zero]
    · rw [Pi.zero_apply, smul_zero]
  · exact fun hl => absurd (Finset.mem_univ l) hl

end KhovanovFlow

namespace FlowFraming

open KhovanovFlow

/-- A morphism does not raise the level. -/
theorem level_le_of_hom (I : FlowFraming C g d) {x y : C} (f : x ⟶ y) : g y ≤ g x := by
  rcases I.eq_id_or_lt f with h | h
  · exact (congrArg (fun z : Σ y : C, x ⟶ y => g z.1) h).le
  · exact h.le

/-- The framing with further coordinates `κ`. -/
noncomputable def extend (I : FlowFraming C g d) (κ : Shift C g e) :
    FlowFraming C g fun i => d i + e i where
  immersion _ _ f := join (I.immersion f) (κ.shift f)
  frame x y f k := Fin.append (fun j => join (I.frame f ⟨k.1, j⟩) 0)
    (fun j => join 0 (unit (g y) (g x) ⟨k.1, j⟩)) k.2
  finite := I.finite
  compactSpace := I.compactSpace
  eq_id_or_lt := I.eq_id_or_lt
  level_le := I.level_le
  continuous_immersion x y := continuous_join (I.continuous_immersion x y) (κ.continuous_shift x y)
  continuous_frame x y k := by
    obtain ⟨i, j⟩ := k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]
      exact continuous_join (I.continuous_frame x y ⟨i, j⟩) continuous_const
    · simp only [Fin.append_right]
      exact continuous_const
  isBetween_immersion x y f := isBetween_join (I.isBetween_immersion f) (κ.shift_eq_zero f)
  isBetween_frame x y f k := by
    obtain ⟨i, j⟩ := k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]
      exact isBetween_join (I.isBetween_frame f ⟨i, j⟩) fun _ _ => rfl
    · simp only [Fin.append_right]
      exact isBetween_join ⟨fun _ _ => rfl, fun _ _ => rfl⟩ fun k hk => unit_apply_eq_zero _ hk
  frame_eq_zero x y f k hk := by
    obtain ⟨i, j⟩ := k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]
      rw [I.frame_eq_zero f ⟨i, j⟩ hk, join_zero]
    · simp only [Fin.append_right]
      rw [unit, if_neg hk, join_zero]
  immersion_comp x y z f h := by
    rw [I.immersion_comp, κ.shift_comp, join_add]
  frame_comp x y z f h k := by
    obtain ⟨i, j⟩ := k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]
      rw [I.frame_comp, ← join_add, add_zero]
    · simp only [Fin.append_right]
      rw [← join_add, add_zero, unit_add_unit (I.level_le_of_hom h) (I.level_le_of_hom f)]
  immersion_nonneg x y f i := I.immersion_nonneg f i
  immersion_eq_zero_iff x y f i := I.immersion_eq_zero_iff f i

theorem frame_extend_castAdd (I : FlowFraming C g d) (κ : Shift C g e) {x y : C} (f : x ⟶ y)
    (i : Fin N) (j : Fin (d i)) :
    (I.extend κ).frame f ⟨i, Fin.castAdd _ j⟩ = join (I.frame f ⟨i, j⟩) 0 :=
  Fin.append_left (fun j => join (I.frame f ⟨i, j⟩) 0)
    (fun j : Fin (e i) => join (0 : FlowSpace d) (unit (g y) (g x) ⟨i, j⟩)) j

theorem frame_extend_natAdd (I : FlowFraming C g d) (κ : Shift C g e) {x y : C} (f : x ⟶ y)
    (i : Fin N) (j : Fin (e i)) :
    (I.extend κ).frame f ⟨i, Fin.natAdd _ j⟩ = join 0 (unit (g y) (g x) ⟨i, j⟩) :=
  Fin.append_right (fun j => join (I.frame f ⟨i, j⟩) (0 : (Σ i : Fin N, Fin (e i)) → ℝ))
    (fun j : Fin (e i) => join (0 : FlowSpace d) (unit (g y) (g x) ⟨i, j⟩)) j

/-- The points of the tube of the framing with further coordinates. -/
theorem tube_extend (I : FlowFraming C g d) (κ : Shift C g e) {x y : C} (f : x ⟶ y)
    (b : (Σ i : Fin N, Fin (d i + e i)) → ℝ) :
    (I.extend κ).tube f b = join (I.tube f (old b))
      fun k => κ.shift f k + if g y ≤ k.1 ∧ k.1 < g x then new b k else 0 := by
  have h : ∀ i : Fin N, ∑ j, b ⟨i, j⟩ • (I.extend κ).frame f ⟨i, j⟩ =
      join (∑ j, old b ⟨i, j⟩ • I.frame f ⟨i, j⟩)
        (∑ j, new b ⟨i, j⟩ • unit (g y) (g x) ⟨i, j⟩) := fun i => by
    have h₁ : ∀ j : Fin (d i), b ⟨i, Fin.castAdd _ j⟩ • (I.extend κ).frame f ⟨i, Fin.castAdd _ j⟩ =
        join (old b ⟨i, j⟩ • I.frame f ⟨i, j⟩) 0 := fun j => by
      rw [← smul_zero (old b ⟨i, j⟩), join_smul]
      exact congrArg (old b ⟨i, j⟩ • ·) (I.frame_extend_castAdd κ f i j)
    have h₂ : ∀ j : Fin (e i), b ⟨i, Fin.natAdd _ j⟩ • (I.extend κ).frame f ⟨i, Fin.natAdd _ j⟩ =
        join 0 (new b ⟨i, j⟩ • unit (g y) (g x) ⟨i, j⟩) := fun j => by
      rw [← smul_zero (new b ⟨i, j⟩), join_smul]
      exact congrArg (new b ⟨i, j⟩ • ·) (I.frame_extend_natAdd κ f i j)
    rw [Fin.sum_univ_add, Finset.sum_congr rfl fun j _ => h₁ j,
      Finset.sum_congr rfl fun j _ => h₂ j, ← join_sum, ← join_sum, ← join_add]
    simp only [Finset.sum_const_zero, zero_add, add_zero]
  rw [tube, Fintype.sum_sigma, Finset.sum_congr rfl fun i _ => h i, ← join_sum,
    ← Fintype.sum_sigma (fun k : Σ i : Fin N, Fin (e i) => new b k • unit (g y) (g x) k),
    sum_smul_unit, tube, Fintype.sum_sigma]
  exact (join_add _ _ _ _).symm

end FlowFraming

end StatementNotions
