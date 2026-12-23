/-
The convex cells for closing a gluing: boxes and hexagons.
-/
import Canon.Lemmas.NormalSurfaces.Closing.Cells
import Canon.Lemmas.NormalSurfaces.Closing.Polyhedra

/-!
# Boxes in the tetrahedron

A box keeps each coordinate between two bounds and each pair of them at least `1 / 16`: the core,
a core cut off some faces and half a plate are boxes, so balls.  Their sections parallel to a face
are hexagons.

## Main results

* `NormalSurfaces.isBallPair_box`: boxes are balls.
* `NormalSurfaces.isBallPair_hexagon`: the hexagons, with their rims.

This file contains lemmas and auxiliary definitions only.
-/

open Set NormalSurface

namespace NormalSurfaces

/-- The forms of a box: `y a - lo a`, `hi a - y a`, and pair sums less `1 / 16`, in the values
at the vertices. -/
noncomputable def boxCoeff (lo hi : Fin 4 → ℝ) : CoreSide → Fin 4 → ℝ
  | .inl a, e => (if e = a then 1 else 0) - lo a
  | .inr (.inl a), e => hi a - if e = a then 1 else 0
  | .inr (.inr P), e => (if e ∈ P.1 then 1 else 0) - 1 / 16

/-- The box. -/
def boxBody (lo hi : Fin 4 → ℝ) : Set (stdSimplex ℝ (Fin 4)) :=
  formBody (boxCoeff lo hi)

/-- The values of the forms of a box on the plane of coordinate sum one. -/
theorem sum_boxCoeff {lo hi y : Fin 4 → ℝ} (hy : ∑ e, y e = 1) :
    (∀ a, ∑ e, boxCoeff lo hi (.inl a) e * y e = y a - lo a) ∧
      (∀ a, ∑ e, boxCoeff lo hi (.inr (.inl a)) e * y e = hi a - y a) ∧
      ∀ P, ∑ e, boxCoeff lo hi (.inr (.inr P)) e * y e = ∑ e ∈ P.1, y e - 1 / 16 := by
  refine ⟨fun a => ?_, fun a => ?_, fun P => ?_⟩ <;>
    simp only [boxCoeff, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hy, mul_one, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- The forms of a box at a point of the plane, with the pairs named by their members. -/
theorem forall_boxCoeff_iff {lo hi y : Fin 4 → ℝ} (hy : ∑ e, y e = 1) {r : ℝ → ℝ → Prop} :
    (∀ i, r 0 (∑ e, boxCoeff lo hi i e * y e)) ↔
      (∀ a, r 0 (y a - lo a)) ∧ (∀ a, r 0 (hi a - y a)) ∧
        ∀ a b, a ≠ b → r 0 (y a + y b - 1 / 16) := by
  obtain ⟨h1, h2, h3⟩ := sum_boxCoeff (lo := lo) (hi := hi) hy
  constructor
  · intro h
    refine ⟨fun a => h1 a ▸ h (.inl a), fun a => h2 a ▸ h (.inr (.inl a)), fun a b hab => ?_⟩
    have := h (.inr (.inr ⟨{a, b}, Finset.card_pair hab⟩))
    rwa [h3, Finset.sum_pair hab] at this
  · rintro ⟨g1, g2, g3⟩ (a | a | ⟨P, hP⟩)
    · exact (h1 a).symm ▸ g1 a
    · exact (h2 a).symm ▸ g2 a
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hP
      rw [h3, Finset.sum_pair hab]
      exact g3 a b hab

/-- Membership in a box. -/
theorem mem_boxBody_iff {lo hi : Fin 4 → ℝ} {x : stdSimplex ℝ (Fin 4)} :
    x ∈ boxBody lo hi ↔ (∀ a, lo a ≤ (x : Fin 4 → ℝ) a ∧ (x : Fin 4 → ℝ) a ≤ hi a) ∧
      ∀ a b, a ≠ b → 1 / 16 ≤ (x : Fin 4 → ℝ) a + (x : Fin 4 → ℝ) b := by
  refine (forall_boxCoeff_iff (r := (· ≤ ·)) x.2.2).trans ?_
  simp only [sub_nonneg]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨fun a => ⟨h1 a, h2 a⟩, h3⟩,
    fun ⟨h1, h3⟩ => ⟨fun a => (h1 a).1, fun a => (h1 a).2, h3⟩⟩

/-- The walls of a box. -/
theorem mem_boxWalls_iff {lo hi : Fin 4 → ℝ} {x : stdSimplex ℝ (Fin 4)} :
    x ∈ formWalls (boxCoeff lo hi) ↔
      (∃ a, (x : Fin 4 → ℝ) a = lo a) ∨ (∃ a, (x : Fin 4 → ℝ) a = hi a) ∨
        ∃ a b, a ≠ b ∧ (x : Fin 4 → ℝ) a + (x : Fin 4 → ℝ) b = 1 / 16 := by
  rw [← not_iff_not]
  simp only [formWalls, mem_ofPred_eq, not_exists, not_or, not_and]
  refine (forall_boxCoeff_iff (r := fun u v => ¬v = u) x.2.2).trans ?_
  simp only [sub_eq_zero]
  exact and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun a => not_congr eq_comm

/-- A box with nonnegative lower bounds and a point strictly inside is a ball. -/
theorem isBallPair_box {lo hi : Fin 4 → ℝ} (hlo : ∀ a, 0 ≤ lo a) {y : Fin 4 → ℝ}
    (hy : ∑ e, y e = 1) (hyb : ∀ a, lo a < y a ∧ y a < hi a)
    (hyp : ∀ a b, a ≠ b → 1 / 16 < y a + y b) :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (boxBody lo hi)
      (formWalls (boxCoeff lo hi)) := by
  refine isBallPair_formBody _ (fun z hz h a => ?_) ⟨y, hy,
    (forall_boxCoeff_iff (r := (· < ·)) hy).2 ⟨fun a => sub_pos.2 (hyb a).1,
      fun a => sub_pos.2 (hyb a).2, fun a b hab => sub_pos.2 (hyp a b hab)⟩⟩
  linarith [((forall_boxCoeff_iff (r := (· ≤ ·)) hz).1 h).1 a, hlo a]

/-- The core is a box. -/
theorem crushedCore_eq_boxBody : crushedCore = boxBody 0 fun _ => 3 / 4 := by
  ext x
  rw [mem_crushedCore_iff, mem_boxBody_iff]
  exact and_congr_left fun _ => ⟨fun h a => ⟨x.2.1 a, h a⟩, fun h a => (h a).2⟩

/-- The lower bounds of the core cut off the faces in `S`. -/
noncomputable def cutFloor (S : Finset (Fin 4)) (a : Fin 4) : ℝ :=
  if a ∈ S then 1 / 64 else 0

/-- A cut core is a box. -/
theorem mem_cutBox_iff {S : Finset (Fin 4)} {x : stdSimplex ℝ (Fin 4)} :
    x ∈ boxBody (cutFloor S) (fun _ => 3 / 4) ↔
      x ∈ crushedCore ∧ ∀ a ∈ S, 1 / 64 ≤ (x : Fin 4 → ℝ) a := by
  rw [mem_crushedCore_iff, mem_boxBody_iff]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨⟨fun a => (h a).2, h'⟩, fun a ha => by simpa [cutFloor, ha] using (h a).1⟩
  · rintro ⟨⟨h, h'⟩, hS⟩
    refine ⟨fun a => ⟨?_, h a⟩, h'⟩
    unfold cutFloor
    split_ifs with ha
    exacts [hS a ha, x.2.1 a]

/-- A cut core is a ball. -/
theorem isBallPair_cutBox (S : Finset (Fin 4)) :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (boxBody (cutFloor S) fun _ => 3 / 4)
      (formWalls (boxCoeff (cutFloor S) fun _ => 3 / 4)) :=
  isBallPair_box (y := fun _ => 1 / 4) (fun a => by unfold cutFloor; split_ifs <;> norm_num)
    (by simp) (fun a => ⟨by unfold cutFloor; split_ifs <;> norm_num, by norm_num⟩)
    fun _ _ _ => by norm_num

/-- The upper bounds of half a plate at the face `a`. -/
noncomputable def plateRoof (a : Fin 4) : Fin 4 → ℝ :=
  Function.update (fun _ => 3 / 4) a (1 / 64)

/-- Half a plate is a box. -/
theorem plateHalf_eq_boxBody (a : Fin 4) : plateHalf a = boxBody 0 (plateRoof a) := by
  ext x
  simp only [plateHalf, mem_ofPred_eq]
  rw [mem_crushedCore_iff, mem_boxBody_iff]
  constructor
  · rintro ⟨⟨h, h'⟩, ha⟩
    refine ⟨fun b => ⟨x.2.1 b, ?_⟩, h'⟩
    rcases eq_or_ne b a with rfl | hne
    · simpa [plateRoof] using ha
    · simpa [plateRoof, hne] using h b
  · rintro ⟨h, h'⟩
    have ha : (x : Fin 4 → ℝ) a ≤ 1 / 64 := by simpa [plateRoof] using (h a).2
    refine ⟨⟨fun b => ?_, h'⟩, ha⟩
    rcases eq_or_ne b a with rfl | hne
    · linarith
    · simpa [plateRoof, hne] using (h b).2

/-- Half a plate is a ball. -/
theorem isBallPair_plateBox (a : Fin 4) :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (boxBody 0 (plateRoof a))
      (formWalls (boxCoeff 0 (plateRoof a))) := by
  refine isBallPair_box (y := fun b => if b = a then 1 / 128 else 127 / 384) (fun _ => le_rfl) ?_
    (fun b => ⟨?_, ?_⟩) fun b c hbc => ?_
  · rw [Finset.sum_ite, Finset.filter_eq', if_pos (Finset.mem_univ a), Finset.filter_ne',
      Finset.sum_singleton, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
    norm_num
  · dsimp only [Pi.zero_apply]
    split_ifs <;> norm_num
  · rcases eq_or_ne b a with rfl | hne
    · simp [plateRoof]
      norm_num
    · simp [plateRoof, hne]
      norm_num
  · split_ifs with h1 h2 h2
    · exact absurd (h1.trans h2.symm) hbc
    all_goals norm_num

/-- The hexagon at height `c` over the face `a`. -/
def hexagon (a : Fin 4) (c : ℝ) : Set (stdSimplex ℝ (Fin 4)) :=
  {x | x ∈ crushedCore ∧ (x : Fin 4 → ℝ) a = c}

/-- The rim of a hexagon. -/
def hexagonRim : Set (stdSimplex ℝ (Fin 4)) :=
  {x | (∃ b, (x : Fin 4 → ℝ) b = 3 / 4) ∨
    ∃ b e, b ≠ e ∧ (x : Fin 4 → ℝ) b + (x : Fin 4 → ℝ) e = 1 / 16}

/-- **A hexagon near a face is a disc.** -/
theorem isBallPair_hexagon (a : Fin 4) {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 64) :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 2)) (hexagon a c) hexagonRim := by
  set lo : Fin 4 → ℝ := Function.update 0 a (-1 / 32) with hlo
  have hfl : ∀ y : Fin 4 → ℝ, ∑ e, y e = 1 →
      ∑ e, ((if e = a then 1 else 0) - c) * y e = y a - c := fun y hy => by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hy, mul_one, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hnonneg : ∀ z : Fin 4 → ℝ, (∀ b, 0 ≤ z b - lo b) → ∀ b, b ≠ a → 0 ≤ z b := fun z h b hne =>
      by
    simpa [hlo, hne] using h b
  have htest : ∀ s : ℝ, 0 ≤ s + 1 / 32 → s ≤ 1 / 4 →
      (∑ b : Fin 4, if b = a then s else (1 - s) / 3) = 1 ∧
        (∀ b, lo b < (if b = a then s else (1 - s) / 3) ∨ b = a) ∧
        ∀ b, (if b = a then s else (1 - s) / 3) < 3 / 4 := fun s hs hs' => by
    refine ⟨?_, fun b => ?_, fun b => by split_ifs <;> linarith⟩
    · rw [Finset.sum_ite, Finset.filter_eq', if_pos (Finset.mem_univ a), Finset.filter_ne',
        Finset.sum_singleton, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin]
      simp
      ring
    · rcases eq_or_ne b a with rfl | hne
      · exact Or.inr rfl
      · left
        simp [hlo, hne]
        linarith
  obtain ⟨h1, h1', h1''⟩ := htest (c - 1 / 64) (by linarith) (by linarith)
  obtain ⟨h2, h2', h2''⟩ := htest (c + 1 / 64) (by linarith) (by linarith)
  obtain ⟨φ, hφ⟩ := isBallPair_formSection (boxCoeff lo fun _ => 3 / 4)
    (fun e => (if e = a then 1 else 0) - c) (R := 1 / 32)
    (fun z hz h b => by
      have hb := ((forall_boxCoeff_iff (r := (· ≤ ·)) hz).1 h).1 b
      rcases eq_or_ne b a with rfl | hne
      · simp [hlo] at hb
        linarith
      · linarith [hnonneg z ((forall_boxCoeff_iff (r := (· ≤ ·)) hz).1 h).1 b hne])
    (fun z hz h hza b => by
      rcases eq_or_ne b a with rfl | hne
      · linarith [hfl z hz]
      · exact hnonneg z ((forall_boxCoeff_iff (r := (· ≤ ·)) hz).1 h).1 b hne)
    ⟨_, h1, (forall_boxCoeff_iff (r := (· < ·)) h1).2 ⟨fun b => by
      rcases h1' b with h | rfl
      · linarith
      · simp [hlo]
        linarith, fun b => sub_pos.2 (h1'' b), fun b e hbe => by
      split_ifs with hb he he
      · exact absurd (hb.trans he.symm) hbe
      all_goals linarith⟩, by rw [hfl _ h1, if_pos rfl]; linarith⟩
    ⟨_, h2, (forall_boxCoeff_iff (r := (· ≤ ·)) h2).2 ⟨fun b => by
      rcases h2' b with h | rfl
      · linarith
      · simp [hlo]
        linarith, fun b => (sub_pos.2 (h2'' b)).le, fun b e hbe => by
      split_ifs with hb he he
      · exact absurd (hb.trans he.symm) hbe
      all_goals linarith⟩, by rw [hfl _ h2, if_pos rfl]; linarith⟩
  have hset : hexagon a c = formBody (boxCoeff lo fun _ => 3 / 4) ∩
      {x | affineValue (fun e => (if e = a then 1 else 0) - c) x = 0} := by
    ext x
    have hx : affineValue (fun e => (if e = a then 1 else 0) - c) x =
        (x : Fin 4 → ℝ) a - c := hfl _ x.2.2
    simp only [hexagon, mem_inter_iff, mem_ofPred_eq, hx, sub_eq_zero]
    refine and_congr_left fun ha => ?_
    rw [crushedCore_eq_boxBody]
    show x ∈ boxBody _ _ ↔ x ∈ boxBody _ _
    rw [mem_boxBody_iff, mem_boxBody_iff]
    refine and_congr_left fun _ => forall_congr' fun b => and_congr_left fun _ => ?_
    rcases eq_or_ne b a with rfl | hne
    · simp [hlo]
      linarith
    · simp [hlo, hne]
  rw [hset]
  refine ⟨φ, fun x => (Iff.trans ?_ (hφ x))⟩
  have hx := hset.symm.subset x.2
  obtain ⟨hcore, ha⟩ := hx
  rw [mem_boxWalls_iff]
  simp only [hexagonRim, mem_ofPred_eq]
  refine ⟨Or.inr, ?_⟩
  rintro (⟨b, hb⟩ | h)
  · rcases eq_or_ne b a with rfl | hne
    · simp [hlo] at hb
      linarith
    · have := (mem_crushedCore_iff.1 hcore).2 a b hne.symm
      simp [hlo, hne] at hb
      linarith
  · exact h

end NormalSurfaces
