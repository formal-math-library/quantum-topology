/-
Gluing of the cells of a framed flow category.
-/
import Canon.Lemmas.StatementNotions.FlowRealization.Framing
import Mathlib.Logic.Relation

/-!
# Gluing of the cells of a framed flow category

A point of a cell that is glued to points of two other cells is glued to a point of the lower one
through the other one.  So the realisation of a framed flow category consists of the base point and
of the interior points of the cells, each of them once.
-/

universe v u

open CategoryTheory Topology

namespace StatementNotions

variable {N : ℕ} {d : Fin N → ℕ}

/-- The coordinates of a vector of the part between two levels are zero for the other levels. -/
theorem FlowSpace.IsBetween.apply_eq_zero {a b : ℕ} {v : FlowSpace d} (h : v.IsBetween a b)
    {κ : FlowCoordinate d} (hκ : ¬ (a ≤ κ.level ∧ κ.level < b)) : v κ = 0 := by
  rcases κ with i | k
  · exact h.1 i fun hi => hκ ⟨hi.1.le, hi.2⟩
  · exact h.2 k hκ

/-- The part of the space between two levels is closed under sums. -/
theorem FlowSpace.IsBetween.add {a b : ℕ} {v w : FlowSpace d} (h : v.IsBetween a b)
    (h' : w.IsBetween a b) : (v + w).IsBetween a b :=
  ⟨fun i hi => by simp [h.1 i hi, h'.1 i hi], fun k hk => by simp [h.2 k hk, h'.2 k hk]⟩

/-- The part of the space between two levels is closed under linear combinations. -/
theorem FlowSpace.IsBetween.sum_smul {a b : ℕ} {ι : Type*} {s : Finset ι} {c : ι → ℝ}
    {v : ι → FlowSpace d} (h : ∀ i ∈ s, (v i).IsBetween a b) :
    (∑ i ∈ s, c i • v i).IsBetween a b := by
  constructor
  · intro i hi
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun j hj => by simp [(h j hj).1 i hi]
  · intro k hk
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun j hj => by simp [(h j hj).2 k hk]

namespace FlowFraming

variable {C : Type u} [Category.{v} C] [∀ x y : C, TopologicalSpace (x ⟶ y)] {g : C → ℕ}
  (I : FlowFraming C g d)

/-- The tube of the morphisms from `x` to `y` lies between the levels of `y` and `x`. -/
theorem isBetween_tube {x y : C} (f : x ⟶ y) (b : (Σ i : Fin N, Fin (d i)) → ℝ) :
    (I.tube f b).IsBetween (g y) (g x) :=
  (I.isBetween_immersion f).add (.sum_smul fun k _ => I.isBetween_frame f k)

/-- The tube of a composite is the sum of the tubes. -/
theorem tube_comp {x y z : C} (f : x ⟶ y) (h : y ⟶ z) (b : (Σ i : Fin N, Fin (d i)) → ℝ) :
    I.tube (f ≫ h) b = I.tube f b + I.tube h b := by
  simp only [tube, I.immersion_comp, I.frame_comp, smul_add, Finset.sum_add_distrib]
  abel

/-- The points of the tube depend only on the numbers `bₖ` for the levels between those of the two
objects. -/
theorem tube_congr {x y : C} (f : x ⟶ y) {b b' : (Σ i : Fin N, Fin (d i)) → ℝ}
    (h : ∀ k : Σ i : Fin N, Fin (d i), g y ≤ k.1 → k.1 < g x → b k = b' k) :
    I.tube f b = I.tube f b' := by
  refine congrArg (I.immersion f + ·) (Finset.sum_congr rfl fun k _ => ?_)
  by_cases hk : g y ≤ k.1 ∧ k.1 < g x
  · rw [h k hk.1 hk.2]
  · rw [I.frame_eq_zero f k hk, smul_zero, smul_zero]

namespace Thickening

variable {I} (T : I.Thickening)

variable {T} in
/-- Gluing is transitive. -/
theorem Glues.trans {x y z : C} {a : T.cell (g x)} {b : T.cell (g y)} {c : T.cell (g z)}
    (h : T.Glues a b) (h' : T.Glues b c) : T.Glues a c := by
  obtain ⟨hxy, f, hf⟩ := h
  obtain ⟨hyz, f', hf'⟩ := h'
  refine ⟨hyz.trans hxy, f ≫ f', fun κ => ?_⟩
  have hbc : I.tube f (fun k => b.1 (.inr k)) = I.tube f fun k => c.1 (.inr k) :=
    I.tube_congr f fun k hk _ => (hf' (.inr k)).trans (if_neg fun h => absurd h.2 (not_lt.2 hk))
  rw [hf κ, hf' κ, hbc, I.tube_comp, PiLp.add_apply]
  by_cases h1 : g y ≤ κ.level
  · rw [(I.isBetween_tube f' _).apply_eq_zero fun h => absurd h.2 (not_lt.2 h1), add_zero]
    by_cases h2 : (κ.level : ℕ) < g x
    · rw [if_pos ⟨h1, h2⟩, if_pos ⟨hyz.le.trans h1, h2⟩]
    · rw [if_neg fun h => h2 h.2, if_neg fun h => absurd h.2 (not_lt.2 h1), if_neg fun h => h2 h.2]
  · rw [(I.isBetween_tube f _).apply_eq_zero fun h => h1 h.1, zero_add, if_neg fun h => h1 h.1]
    have h2 : (κ.level : ℕ) < g y := not_le.1 h1
    by_cases h3 : g z ≤ κ.level
    · rw [if_pos ⟨h3, h2⟩, if_pos ⟨h3, h2.trans hxy⟩]
    · rw [if_neg fun h => h3 h.1, if_neg fun h => h3 h.1]

variable {T} in
/-- The coordinates `rᵢ` of the points of a cell of level `m` are zero for `i ≥ m`. -/
theorem apply_inl_eq_zero {m : ℕ} {a : FlowSpace d} (ha : a ∈ T.cell m) {i : Fin N} (hi : m ≤ i) :
    a (.inl i) = 0 := by
  have h := (ha i).1
  rwa [if_neg (not_lt.2 hi)] at h

variable {T} in
/-- The other coordinates of the points of a cell of level `m` are at most `ε` for the levels
`i ≥ m`. -/
theorem abs_apply_inr_le {m : ℕ} {a : FlowSpace d} (ha : a ∈ T.cell m) {k : Σ i : Fin N, Fin (d i)}
    (hk : m ≤ k.1) : |a (.inr k)| ≤ T.radius := by
  have h := (ha k.1).2 k.2
  rwa [if_neg (not_lt.2 hk)] at h

/-- The family of numbers with the coordinates of a point of a cell for the levels `i ≥ m`, and `0`
for the others. -/
private def upper (m : ℕ) (b : FlowSpace d) (k : Σ i : Fin N, Fin (d i)) : ℝ :=
  if m ≤ k.1 then b (.inr k) else 0

private theorem upper_apply {m : ℕ} (b : FlowSpace d) {k : Σ i : Fin N, Fin (d i)} (hk : m ≤ k.1) :
    upper m b k = b (.inr k) :=
  if_pos hk

variable {T} in
private theorem abs_upper_le {m m' : ℕ} {b : FlowSpace d} (hb : b ∈ T.cell m) (hm : m ≤ m')
    (k : Σ i : Fin N, Fin (d i)) : |upper m' b k| ≤ T.radius := by
  rw [upper]
  split_ifs with hk
  · exact abs_apply_inr_le hb (hm.trans hk)
  · rw [abs_zero]
    exact T.radius_pos.le

private theorem tube_upper {x y : C} (f : x ⟶ y) {m : ℕ} (hm : m ≤ g y) (b : FlowSpace d) :
    I.tube f (upper m b) = I.tube f fun k => b (.inr k) :=
  I.tube_congr f fun _ hk _ => if_pos (hm.trans hk)

variable {T} in
/-- A point of a cell that is glued to points of two cells of the same level is glued to only one
point. -/
theorem Glues.eq {x y z : C} {a : T.cell (g x)} {b : T.cell (g y)} {c : T.cell (g z)}
    (h : T.Glues a b) (h' : T.Glues a c) (hyz : g y = g z) :
    (⟨y, b⟩ : Σ x : C, T.cell (g x)) = ⟨z, c⟩ := by
  obtain ⟨hyx, f, hf⟩ := h
  obtain ⟨hzx, f', hf'⟩ := h'
  have key : I.tube f (upper (g y) b) = I.tube f' (upper (g z) c) := by
    rw [tube_upper f le_rfl, tube_upper f' le_rfl]
    ext κ
    by_cases hκ : g y ≤ κ.level ∧ κ.level < g x
    · have h1 := hf κ
      have h2 := hf' κ
      rw [if_pos hκ] at h1
      rw [if_pos ⟨hyz ▸ hκ.1, hκ.2⟩] at h2
      exact h1.symm.trans h2
    · rw [(I.isBetween_tube f _).apply_eq_zero hκ,
        (I.isBetween_tube f' _).apply_eq_zero fun h => hκ ⟨hyz ▸ h.1, h.2⟩]
  obtain ⟨h1, h2⟩ := T.tube_injective f f' _ _ rfl hyz hyx (abs_upper_le b.2 le_rfl)
    (abs_upper_le c.2 le_rfl) key
  cases h1
  refine congrArg _ (Subtype.ext ?_)
  ext κ
  by_cases hκ : g y ≤ κ.level ∧ κ.level < g x
  · rcases κ with i | k
    · exact (apply_inl_eq_zero b.2 hκ.1).trans (apply_inl_eq_zero c.2 hκ.1).symm
    · exact (upper_apply _ hκ.1).symm.trans ((h2 k hκ.1 hκ.2).trans (upper_apply _ hκ.1))
  · have h3 := hf κ
    have h4 := hf' κ
    rw [if_neg hκ] at h3 h4
    exact h3.symm.trans h4

variable {T} in
/-- If a point is glued to points of two cells of different levels, then the upper one of these is
glued to the lower one. -/
theorem Glues.glues {x y z : C} {a : T.cell (g x)} {b : T.cell (g y)} {c : T.cell (g z)}
    (h : T.Glues a b) (h' : T.Glues a c) (hyz : g y < g z) : T.Glues c b := by
  obtain ⟨hyx, f, hf⟩ := h
  obtain ⟨hzx, f', hf'⟩ := h'
  let i : Fin N := ⟨g z, hzx.trans_le (I.level_le x)⟩
  have h0 : I.tube f (upper (g y) b) (.inl i) = 0 := by
    have h1 := hf (.inl i)
    have h2 := hf' (.inl i)
    rw [if_pos ⟨hyz.le, hzx⟩] at h1
    rw [if_pos ⟨le_rfl, hzx⟩, (I.isBetween_tube f' _).1 i fun h => lt_irrefl _ h.1] at h2
    rw [tube_upper f le_rfl, ← h1, h2]
  obtain ⟨w, p, q, hw, rfl⟩ := (I.immersion_eq_zero_iff f i hyz hzx).1
    ((T.tube_nonneg f _ hyx (abs_upper_le b.2 le_rfl) i).2 h0)
  have hw : g w = g z := hw
  have hlow : ∀ κ : FlowCoordinate d, κ.level < g z →
      I.tube (p ≫ q) (fun k => b.1 (.inr k)) κ = I.tube q (fun k => b.1 (.inr k)) κ := by
    intro κ hκ
    rw [I.tube_comp, PiLp.add_apply,
      (I.isBetween_tube p _).apply_eq_zero fun h => absurd hκ (not_lt.2 (hw ▸ h.1)), zero_add]
  have key : I.tube p (upper (g z) b) = I.tube f' (upper (g z) c) := by
    rw [tube_upper p hw.ge, tube_upper f' le_rfl]
    ext κ
    by_cases hκ : g z ≤ κ.level ∧ κ.level < g x
    · have h1 := hf κ
      have h2 := hf' κ
      rw [if_pos ⟨hyz.le.trans hκ.1, hκ.2⟩, I.tube_comp, PiLp.add_apply,
        (I.isBetween_tube q _).apply_eq_zero fun h => absurd h.2 (not_lt.2 (hw ▸ hκ.1)),
        add_zero] at h1
      rw [if_pos hκ] at h2
      exact h1.symm.trans h2
    · rw [(I.isBetween_tube p _).apply_eq_zero fun h => hκ (hw ▸ h),
        (I.isBetween_tube f' _).apply_eq_zero hκ]
  obtain ⟨h1, h2⟩ := T.tube_injective p f' _ _ rfl hw (hw ▸ hzx) (abs_upper_le b.2 hyz.le)
    (abs_upper_le c.2 le_rfl) key
  cases h1
  refine ⟨hyz, q, fun κ => ?_⟩
  have h3 := hf κ
  have h4 := hf' κ
  by_cases hκ : κ.level < g z
  · rw [if_neg fun h => absurd hκ (not_lt.2 h.1)] at h4
    rw [← h4, h3, hlow κ hκ]
    by_cases hκ' : g y ≤ κ.level
    · rw [if_pos ⟨hκ', hκ.trans hzx⟩, if_pos ⟨hκ', hκ⟩]
    · rw [if_neg fun h => hκ' h.1, if_neg fun h => hκ' h.1]
  · rw [if_neg fun h => hκ h.2]
    have hκ1 : g z ≤ κ.level := not_lt.1 hκ
    by_cases hκ2 : κ.level < g x
    · rcases κ with i | k
      · exact (apply_inl_eq_zero c.2 hκ1).trans (apply_inl_eq_zero b.2 (hyz.le.trans hκ1)).symm
      · exact ((upper_apply _ hκ1).symm.trans ((h2 k hκ1 hκ2).trans (upper_apply _ hκ1))).symm
    · rw [if_neg fun h => hκ2 h.2] at h3 h4
      exact h4.symm.trans h3

end Thickening

end FlowFraming

end StatementNotions
