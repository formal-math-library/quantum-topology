/-
A triangulated surface has one closure by discs.
-/
import Canon.TuraevViro.Extended.DiscClosure

/-!
# The closure by discs is unique

The 2-cells of a closure by discs are forced: a dart lies in a triangle when it is one of its
sides, and the other darts are sides of discs, of which one starts at each vertex at most.  So a
triangulated surface with marked vertices has at most one closure by discs.

## Main results

* `ShortProofs.TuraevViro.subsingleton_discClosure`: the closure is unique.
-/

noncomputable section

namespace ShortProofs.TuraevViro

open PreAbstractSimplicialComplex
open _root_.TuraevViro

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}

open Classical in
/-- The dart is a side of a triangle in the positive direction. -/
def IsTriangleSide (P : Set (Fin 3 → Fin n)) (d : K.Dart) : Prop :=
  ∃ (t : K.OrdTriangle) (i : Fin 3),
    t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i = d

open Classical in
/-- The sides of a triangle lie in its 2-cell. -/
theorem face_triangle_side (S : DiscClosure K P v) (t : K.OrdTriangle) (i : Fin 3) :
    S.face (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i) = Sum.inl t := by
  have step : ∀ i : Fin 3, S.face (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) (i + 1)) =
      S.face (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i) := fun i =>
    ((S.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]; exact S.next_side t i⟩).symm
  fin_cases i
  exacts [S.face_side t, (step 0).trans (S.face_side t),
    ((step 1).trans (step 0)).trans (S.face_side t)]

open Classical in
/-- A dart in the 2-cell of a triangle is one of its sides. -/
theorem isTriangleSide_of_face (S : DiscClosure K P v) {d : K.Dart} {t : K.OrdTriangle}
    (h : S.face d = Sum.inl t) : IsTriangleSide P d := by
  have hc : (S.rot⁻¹ * Dart.flip K).SameCycle
      (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) 0) d :=
    (S.face_eq_iff _ _).1 ((S.face_side t).trans h.symm)
  obtain ⟨m, hm⟩ := hc.exists_nat_pow_eq
  have key : ∀ m : ℕ, IsTriangleSide P (((S.rot⁻¹ * Dart.flip K) ^ m)
      (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) 0)) ∧ ∃ i,
        ((S.rot⁻¹ * Dart.flip K) ^ m) (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) 0) =
          t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i := by
    intro m
    induction m with
    | zero => exact ⟨⟨t, 0, rfl⟩, 0, rfl⟩
    | succ m ih =>
      obtain ⟨-, i, hi⟩ := ih
      rw [pow_succ', Equiv.Perm.mul_apply, hi, S.next_side t i]
      exact ⟨⟨t, i + 1, rfl⟩, i + 1, rfl⟩
  exact hm ▸ (key m).1

/-- A dart is a side of a disc exactly when it is not a side of a triangle. -/
theorem exists_face_inr_iff (S : DiscClosure K P v) (d : K.Dart) :
    (∃ j, S.face d = Sum.inr j) ↔ ¬ IsTriangleSide P d := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨j, hj⟩ ⟨t, i, rfl⟩
    rw [face_triangle_side S t i] at hj
    exact Sum.inl_ne_inr hj
  · rcases hd : S.face d with t | j
    · exact absurd (isTriangleSide_of_face S hd) h
    · exact ⟨j, rfl⟩

/-- The next side of a 2-cell is forced. -/
theorem next_eq (S S' : DiscClosure K P v) (d : K.Dart) :
    (S.rot⁻¹ * Dart.flip K) d = (S'.rot⁻¹ * Dart.flip K) d := by
  by_cases h : IsTriangleSide P d
  · obtain ⟨t, i, rfl⟩ := h
    rw [S.next_side, S'.next_side]
  obtain ⟨j, hj⟩ := (exists_face_inr_iff S d).2 h
  obtain ⟨j', hj'⟩ := (exists_face_inr_iff S' d).2 h
  have hn : ∀ (R : DiscClosure K P v) {i : ι}, R.face d = Sum.inr i →
      R.face ((R.rot⁻¹ * Dart.flip K) d) = Sum.inr i ∧
        ((R.rot⁻¹ * Dart.flip K) d).1.1 = d.1.2 := fun R i hi =>
    ⟨((R.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm.trans hi,
      (R.vert_eq_iff _ d.swap).2 ⟨1, by
        rw [zpow_one, Equiv.Perm.mul_apply]
        exact R.rot.apply_symm_apply _⟩⟩
  obtain ⟨hS, hS₀⟩ := hn S hj
  obtain ⟨hS', hS₀'⟩ := hn S' hj'
  obtain ⟨i, hi⟩ := (exists_face_inr_iff S _).2 ((exists_face_inr_iff S' _).1 ⟨_, hS'⟩)
  exact S.disc_vertex_inj _ _ _ _ hS hi (hS₀.trans hS₀'.symm)

/-- **A triangulated surface with marked vertices has one closure by discs.** -/
theorem subsingleton_discClosure : Subsingleton (DiscClosure K P v) := ⟨fun S S' => by
  have hrot : S.rot = S'.rot := by
    have h : S.rot⁻¹ * Dart.flip K = S'.rot⁻¹ * Dart.flip K := Equiv.ext (next_eq S S')
    exact inv_injective (mul_right_cancel h)
  have hbase : S.discBase = S'.discBase := funext fun j => by
    obtain ⟨i, hi⟩ :=
      (exists_face_inr_iff S _).2 ((exists_face_inr_iff S' _).1 ⟨j, S'.face_discBase j⟩)
    exact S.disc_vertex_inj _ _ _ _ (S.face_discBase j) hi
      ((S.vert_discBase j).trans (S'.vert_discBase j).symm)
  have hface : S.face = S'.face := funext fun d => by
    rcases h : S.face d with t | j
    · obtain ⟨t', i, rfl⟩ := isTriangleSide_of_face S h
      rw [face_triangle_side] at h ⊢
      exact h.symm
    · have hc := (S.face_eq_iff _ _).1 (h.trans (S.face_discBase j).symm)
      rw [hrot] at hc
      rw [(S'.face_eq_iff _ _).2 hc, hbase]
      exact (S'.face_discBase j).symm
  cases S
  cases S'
  cases hrot
  cases hbase
  cases hface
  rfl⟩

end ShortProofs.TuraevViro
