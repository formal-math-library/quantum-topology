import Canon.Bridge.Proofs.Skein.Marked.ColumnPictures
import Canon.Bridge.Proofs.Skein.Marked.SmoothingProfiles
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.CrossingStrips
import Canon.Lemmas.Skein.BigonStrip.Standing

/-!
# The middles of the standard ribbons

The ribbons of the standard crossing and of its two smoothings stand vertically over curves.  In the
coordinates of the cube these curves are the models of a crossing and of its smoothings.

## Main definitions and results

* `Published3.Links.Tangles.cubeModel`: the models of a crossing and of its smoothings.
* `Published3.Links.Tangles.forall_mem_stdRibbon_iff`: the middles of the ribbons.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.Tangles

open Canon.Skein Skein.MarkedBridge
open Skein (hill standardBall)
open Skein.Bigon (stdRibbon)
open Skein.OtherBridge (smoothingCores acrossCoord alongCoord)

/-- The models of a crossing and of its two smoothings, with the profiles of the standard
pictures. -/
def cubeModel : Fin 3 → Set (EuclideanSpace ℝ (Fin 3)) :=
  ![crossingModel, profileModel 1 (cubeExcess (1 / 3)) (cubePlane (1 / 3)),
    profileModel (-1) (cubeExcess (1 / 3)) (cubePlane (1 / 3))]

/-- The standing segment of height `1/2` around a point. -/
def standAt (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0, q 1, q 2 + t / 4]

@[simp] theorem standAt_apply_zero (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    standAt q t 0 = q 0 := rfl

@[simp] theorem standAt_apply_one (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    standAt q t 1 = q 1 := rfl

@[simp] theorem standAt_apply_two (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    standAt q t 2 = q 2 + t / 4 := rfl

theorem standAt_zero (q : EuclideanSpace ℝ (Fin 3)) : standAt q 0 = q := by
  ext i
  fin_cases i <;> simp [standAt]

/-- A number which stays within `1/4` of `h` after adding up to `1/4` is `h`. -/
private theorem eq_of_abs_le {z h : ℝ} (h1 : |z + 1 / 4 - h| ≤ 1 / 4)
    (h2 : |z + -1 / 4 - h| ≤ 1 / 4) : z = h := by
  obtain ⟨a, b⟩ := abs_le.1 h1
  obtain ⟨a', b'⟩ := abs_le.1 h2
  linarith

/-- The two heights of the crossing are far from each other. -/
private theorem not_abs_le_of_ne {z h : ℝ} (hh : |h| = 1) (h1 : |z + 1 / 4 - h| ≤ 1 / 4)
    (h2 : |z + -1 / 4 + h| ≤ 1 / 4) : False := by
  obtain ⟨a, b⟩ := abs_le.1 h1
  obtain ⟨a', b'⟩ := abs_le.1 h2
  rcases (abs_eq zero_le_one).1 hh with rfl | rfl <;> linarith

/-- The points of the models of the smoothings in the cube. -/
private theorem cubeMap_mem_profileModel_iff (κ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    cubeMap (1 / 3) q ∈ profileModel κ (cubeExcess (1 / 3)) (cubePlane (1 / 3)) ↔
      q ∈ smoothingCores κ := by
  rw [← cubeMap_image_smoothingCores (by norm_num),
    (bijective_cubeMap (k := 1 / 3) (by norm_num)).1.mem_set_image]

/-- The middles of the ribbons of a smoothing. -/
private theorem forall_standing_iff {P : ℝ → ℝ → Prop} (q : EuclideanSpace ℝ (Fin 3)) :
    (∀ t ∈ Icc (-1 : ℝ) 1, |standAt q t 2| ≤ 1 / 4 ∧ P (standAt q t 0) (standAt q t 1)) ↔
      q 2 = 0 ∧ P (q 0) (q 1) := by
  constructor
  · intro h
    obtain ⟨h1, hP⟩ := h 1 (by norm_num)
    obtain ⟨h2, -⟩ := h (-1) (by norm_num)
    exact ⟨eq_of_abs_le (by simpa [standAt] using h1) (by simpa [standAt] using h2), hP⟩
  · rintro ⟨h, hP⟩ t ht
    refine ⟨?_, hP⟩
    rw [standAt_apply_two, h, abs_le]
    constructor <;> linarith [ht.1, ht.2]

/-- The points of the model of the crossing in the cube. -/
private theorem cubeMap_mem_crossingModel_iff' (q : EuclideanSpace ℝ (Fin 3)) :
    cubeMap (1 / 3) q ∈ crossingModel ↔
      (q 1 = 0 ∧ q 2 = hill (q 0)) ∨ (q 0 = 0 ∧ q 2 = -hill (q 1)) := by
  rw [cubeMap_mem_crossingModel_iff (by norm_num)]
  constructor
  · rintro ⟨i, X, rfl⟩
    fin_cases i
    exacts [.inl ⟨by simp [crossStrip, Skein.overStrip], rfl⟩,
      .inr ⟨by simp [crossStrip, Skein.underStrip], rfl⟩]
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨0, q 0, ?_⟩
      ext i
      fin_cases i <;> simp [crossStrip, Skein.overStrip, h1, h2]
    · refine ⟨1, q 1, ?_⟩
      ext i
      fin_cases i <;> simp [crossStrip, Skein.underStrip, h1, h2]

private theorem hill_zero' : hill 0 = 1 := by simp [hill, Real.smoothTransition.one_of_one_le]

/-- **The middles of the standard ribbons** are the models in the coordinates of the cube. -/
theorem forall_mem_stdRibbon_iff (k : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) :
    (∀ t ∈ Icc (-1 : ℝ) 1, standAt q t ∈ stdRibbon k) ↔ cubeMap (1 / 3) q ∈ cubeModel k := by
  fin_cases k
  · refine Iff.trans ?_ (cubeMap_mem_crossingModel_iff' q).symm
    have h0 := hill_zero'
    have hm : ∀ t, standAt q t ∈ stdRibbon 0 ↔ (q 1 = 0 ∧ |q 2 + t / 4 - hill (q 0)| ≤ 1 / 4) ∨
        (q 0 = 0 ∧ |q 2 + t / 4 - -hill (q 1)| ≤ 1 / 4) := fun t => by
      rw [sub_neg_eq_add]
      rfl
    constructor
    · intro h
      rcases (hm 1).1 (h 1 (by norm_num)) with ⟨e1, h1⟩ | ⟨e1, h1⟩ <;>
        rcases (hm (-1)).1 (h (-1) (by norm_num)) with ⟨e2, h2⟩ | ⟨e2, h2⟩
      · exact .inl ⟨e1, eq_of_abs_le h1 h2⟩
      · rw [e2, h0] at h1
        rw [e1, h0, sub_neg_eq_add] at h2
        exact (not_abs_le_of_ne (abs_one) h1 h2).elim
      · rw [e2, h0] at h1
        rw [e1, h0] at h2
        exact (not_abs_le_of_ne (by simp) h1 (by rwa [← sub_eq_add_neg])).elim
      · exact .inr ⟨e1, eq_of_abs_le h1 h2⟩
    · intro h t ht
      have h4 : |t / 4| ≤ 1 / 4 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine (hm t).2 (h.imp (fun h => ⟨h.1, ?_⟩) fun h => ⟨h.1, ?_⟩) <;>
        rwa [h.2, add_sub_cancel_left]
  · refine Iff.trans ?_ (cubeMap_mem_profileModel_iff 1 q).symm
    refine (forall_standing_iff (P := fun x y => |y - x| = Skein.smoothAbs (x + y)) q).trans ?_
    simp [smoothingCores, acrossCoord, alongCoord, add_comm]
  · refine Iff.trans ?_ (cubeMap_mem_profileModel_iff (-1) q).symm
    refine (forall_standing_iff (P := fun x y => |x + y| = Skein.smoothAbs (y - x)) q).trans ?_
    simp [smoothingCores, acrossCoord, alongCoord, add_comm, sub_eq_add_neg]

/-- Middles of one ribbon over one point of the plane at almost the same height agree. -/
theorem eq_of_standing {k : Fin 3} {q : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hq : cubeMap (1 / 3) q ∈ cubeModel k)
    (hq' : cubeMap (1 / 3) (standAt q t) ∈ cubeModel k) : standAt q t = q := by
  suffices t = 0 by rw [this, standAt_zero]
  obtain ⟨a, b⟩ := ht
  fin_cases k
  · have h0 := hill_zero'
    have h1 := (cubeMap_mem_crossingModel_iff' q).1 hq
    have h2 := (cubeMap_mem_crossingModel_iff' _).1 hq'
    simp only [standAt_apply_zero, standAt_apply_one, standAt_apply_two] at h2
    rcases h1 with ⟨e1, h1⟩ | ⟨e1, h1⟩ <;> rcases h2 with ⟨e2, h2⟩ | ⟨e2, h2⟩
    · linarith
    · rw [e1, h0] at h2
      rw [e2, h0] at h1
      linarith
    · rw [e1, h0] at h2
      rw [e2, h0] at h1
      linarith
    · linarith
  · have h1 := ((cubeMap_mem_profileModel_iff 1 q).1 hq).1
    have h2 := ((cubeMap_mem_profileModel_iff 1 _).1 hq').1
    rw [standAt_apply_two] at h2
    linarith
  · have h1 := ((cubeMap_mem_profileModel_iff (-1) q).1 hq).1
    have h2 := ((cubeMap_mem_profileModel_iff (-1) _).1 hq').1
    rw [standAt_apply_two] at h2
    linarith

/-- The models are axial outside the middle of the cube. -/
theorem isAxialOutside_cubeModel (k : Fin 3) : IsAxialOutside (cubeModel k) := by
  fin_cases k
  exacts [isAxialOutside_crossingModel,
    isAxialOutside_profileModel (.inl rfl) (by norm_num) le_rfl,
    isAxialOutside_profileModel (.inr rfl) (by norm_num) le_rfl]

/-- The ribbons are in the middle heights. -/
theorem abs_le_of_mem_stdRibbon {k : Fin 3} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ stdRibbon k) : |q 2| ≤ 5 / 4 := by
  have hb : ∀ x : ℝ, 0 ≤ hill x ∧ hill x ≤ 1 := fun x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  fin_cases k
  · rcases hq with ⟨-, h⟩ | ⟨-, h⟩
    · change |q 2 - hill (q 0)| ≤ 1 / 4 at h
      rw [abs_le] at h ⊢
      constructor <;> linarith [hb (q 0)]
    · change |q 2 + hill (q 1)| ≤ 1 / 4 at h
      rw [abs_le] at h ⊢
      constructor <;> linarith [hb (q 1)]
  · exact hq.1.trans (by norm_num)
  · exact hq.1.trans (by norm_num)

end Published3.Links.Tangles
