import Canon.Lemmas.FurtherTheorems.AnnularNets.HeightMap
import Canon.Lemmas.Published5.StringNet.StrandPieces

/-!
# Legs on the annulus under changes of the height

Two changes of the height of the cylinder squeeze the annulus, with the loose ends of the legs below
or above it, into its upper and its lower half. Near the circle that stays where it is the legs only
run at other times.

## Main definitions

* `Published5.StringNet.squeezeUp`, `squeezeDown`: the two changes of the height.

## Main results

* `Published5.StringNet.legs_squeezeUp`, `legs_squeezeDown`: the legs near the circles.
-/

open CategoryTheory MonoidalCategory Set OrderDual
open BordismPresentation.StringNet BordismPresentation.StringNets
open FurtherTheorems.AnnularNets

universe v u

namespace Published5.StringNet

/-- The heights from `-1` to `1` squeezed to those from `1 / 2` to `1`; the ones above stay. -/
noncomputable def squeezeUp : ℝ ≃o ℝ where
  toFun y := max y ((y + 3) / 4)
  invFun y := min y (4 * y - 3)
  left_inv y := by
    rcases le_total y 1 with h | h
    · simp only [max_eq_right (show y ≤ (y + 3) / 4 by linarith)]
      rw [min_eq_right (by linarith)]
      ring
    · simp only [max_eq_left (show (y + 3) / 4 ≤ y by linarith)]
      exact min_eq_left (by linarith)
  right_inv y := by
    rcases le_total y 1 with h | h
    · simp only [min_eq_right (show 4 * y - 3 ≤ y by linarith)]
      rw [max_eq_right (by linarith)]
      ring
    · simp only [min_eq_left (show y ≤ 4 * y - 3 by linarith)]
      exact max_eq_left (by linarith)
  map_rel_iff' {x y} := by
    refine (StrictMono.le_iff_le (f := fun y : ℝ => max y ((y + 3) / 4)) fun x y h => ?_)
    exact max_lt_max h (by linarith)

/-- The heights from `0` to `2` squeezed to those from `0` to `1 / 2`; the ones below stay. -/
noncomputable def squeezeDown : ℝ ≃o ℝ where
  toFun y := min y (y / 4)
  invFun y := max y (4 * y)
  left_inv y := by
    rcases le_total 0 y with h | h
    · simp only [min_eq_right (show y / 4 ≤ y by linarith)]
      rw [max_eq_right (by linarith)]
      ring
    · simp only [min_eq_left (show y ≤ y / 4 by linarith)]
      exact max_eq_left (by linarith)
  right_inv y := by
    rcases le_total 0 y with h | h
    · simp only [max_eq_right (show y ≤ 4 * y by linarith)]
      rw [min_eq_right (by linarith)]
      ring
    · simp only [max_eq_left (show 4 * y ≤ y by linarith)]
      exact min_eq_left (by linarith)
  map_rel_iff' {x y} := by
    refine (StrictMono.le_iff_le (f := fun y : ℝ => min y (y / 4)) fun x y h => ?_)
    exact min_lt_min h (by linarith)

theorem squeezeUp_apply (y : ℝ) : squeezeUp y = max y ((y + 3) / 4) := rfl

theorem squeezeDown_apply (y : ℝ) : squeezeDown y = min y (y / 4) := rfl

theorem isSurfaceAut_squeezeUp : IsSurfaceAut orientation (heightMap squeezeUp) :=
  isSurfaceAut_heightMap squeezeUp (α := 1 / 4) (β := 3 / 4) (by norm_num) fun y =>
    (max_choice y ((y + 3) / 4)).imp_right fun h => h.trans (by ring)

theorem isSurfaceAut_squeezeDown : IsSurfaceAut orientation (heightMap squeezeDown) :=
  isSurfaceAut_heightMap squeezeDown (α := 1 / 4) (β := 0) (by norm_num) fun y =>
    (min_choice y (y / 4)).imp_right fun h => h.trans (by ring)

variable {C : Type u}

/-- The vertical strand downwards at a coloured point with given heights. -/
noncomputable def fallingStrand (η : ℝ ≃o ℝᵒᵈ) (x : ℝ × C) : (ℝ → Cylinder) × C :=
  (fun t => proj ⟨x.1, ofDual (η t)⟩, x.2)

/-- The heights of a straight way down. -/
noncomputable def straightFall {a b : ℝ} (h : b < a) : ℝ ≃o ℝᵒᵈ where
  toFun t := toDual (a + t * (b - a))
  invFun y := (a - ofDual y) / (a - b)
  left_inv t := by
    have : a - b ≠ 0 := by linarith
    simp only [ofDual_toDual]
    field_simp
    ring
  right_inv y := by
    have : a - b ≠ 0 := by linarith
    refine ofDual.injective ?_
    simp only [ofDual_toDual]
    field_simp
    ring
  map_rel_iff' {s t} := by
    change a + t * (b - a) ≤ a + s * (b - a) ↔ s ≤ t
    constructor <;> intro h' <;> nlinarith

theorem straightFall_zero {a b : ℝ} (h : b < a) : straightFall h 0 = toDual a :=
  congrArg toDual (show a + 0 * (b - a) = a by ring)

theorem straightFall_one {a b : ℝ} (h : b < a) : straightFall h 1 = toDual b :=
  congrArg toDual (show a + 1 * (b - a) = b by ring)

theorem fallingStrand_straightFall {a b : ℝ} (h : b < a) (x : ℝ × C) :
    fallingStrand (straightFall h) x = vertical a b x := by
  refine Prod.ext (funext fun t => congrArg proj (Complex.ext ?_ ?_)) rfl
  · rw [lineMap_re]
    simp
  · rw [lineMap_im]
    rfl

variable [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {P P' Q Q' : List (ℝ × C)} {η η' ζ ζ' : ℝ ≃o ℝᵒᵈ} {m : ℝ}

/-- Above a height only the strands from above matter, at any times. -/
theorem fallingStrand_occursOutside_top (h0 : η 0 = η' 0) (h1 : ofDual (η 1) ≤ m)
    (h1' : ofDual (η' 1) ≤ m) (hζ : ofDual (ζ 0) ≤ m) :
    (strands (P.map (fallingStrand η) ++ Q.map (fallingStrand ζ))).OccursOutside
      (strands (P.map (fallingStrand η') ++ Q'.map (fallingStrand ζ'))) {x | x.2 ≤ m} := by
  refine strands_occursOutside fun p hp a b ha hab hb hn => ?_
  have hn' : ∀ t ∈ Icc a b, m < (p.1 t).2 := fun t ht => not_le.1 (hn t ht)
  rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
  · refine ⟨_, List.mem_append_left _ (List.mem_map_of_mem hx), rfl, η.trans η'.symm, fun t =>
      congrArg (fun y => proj ⟨x.1, ofDual y⟩) (η'.apply_symm_apply (η t)), ?_, ?_, fun _ => ?_,
      fun h => ?_⟩
    · exact η'.le_symm_apply.2 (h0 ▸ η.monotone ha)
    · exact η'.symm_apply_le.2 (ofDual_le_ofDual.1 (h1'.trans (hn' b ⟨hab, le_rfl⟩).le))
    · exact η'.symm_apply_eq.2 h0
    · exact (h1.not_gt (h ▸ hn' b ⟨hab, le_rfl⟩)).elim
  · exact (((ofDual_le_ofDual.2 (ζ.monotone ha)).trans hζ).not_gt (hn' a ⟨le_rfl, hab⟩)).elim

/-- Below a height only the strands from below matter, at any times. -/
theorem fallingStrand_occursOutside_bottom (h1 : ζ 1 = ζ' 1) (h0 : m ≤ ofDual (ζ 0))
    (h0' : m ≤ ofDual (ζ' 0)) (hη : m ≤ ofDual (η 1)) :
    (strands (P.map (fallingStrand η) ++ Q.map (fallingStrand ζ))).OccursOutside
      (strands (P'.map (fallingStrand η') ++ Q.map (fallingStrand ζ'))) {x | m ≤ x.2} := by
  refine strands_occursOutside fun p hp a b ha hab hb hn => ?_
  have hn' : ∀ t ∈ Icc a b, (p.1 t).2 < m := fun t ht => not_le.1 (hn t ht)
  rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
  · exact ((hη.trans (ofDual_le_ofDual.2 (η.monotone hb))).not_gt (hn' b ⟨hab, le_rfl⟩)).elim
  · refine ⟨_, List.mem_append_right _ (List.mem_map_of_mem hx), rfl, ζ.trans ζ'.symm, fun t =>
      congrArg (fun y => proj ⟨x.1, ofDual y⟩) (ζ'.apply_symm_apply (ζ t)), ?_, ?_, fun h => ?_,
      fun _ => ?_⟩
    · exact ζ'.le_symm_apply.2 (ofDual_le_ofDual.1 ((hn' a ⟨le_rfl, hab⟩).le.trans h0'))
    · exact ζ'.symm_apply_le.2 (h1 ▸ ζ.monotone hb)
    · exact (h0.not_gt (h ▸ hn' a ⟨le_rfl, hab⟩)).elim
    · exact ζ'.symm_apply_eq.2 h1

/-- Above a height strands from above may have other times, and strands below do not matter. -/
theorem fallingStrand_agreeOutside_top (h0 : η 0 = η' 0) (h1 : ofDual (η 1) ≤ m)
    (h1' : ofDual (η' 1) ≤ m) (hζ : ofDual (ζ 0) ≤ m) :
    (strands (P.map (fallingStrand η) ++ Q.map (fallingStrand ζ))).AgreeOutside
      (strands (P.map (fallingStrand η'))) {x | x.2 ≤ m} := by
  have h := fallingStrand_occursOutside_top (P := P) (Q := Q) (Q' := []) (ζ' := ζ) h0 h1 h1' hζ
  have h' :=
    fallingStrand_occursOutside_top (P := P) (Q := []) (Q' := Q) (ζ' := ζ) h0.symm h1' h1 hζ
  rw [List.map_nil, List.append_nil] at h h'
  exact ⟨h, h'⟩

/-- Below a height strands from below may have other times, and strands above do not matter. -/
theorem fallingStrand_agreeOutside_bottom (h1 : ζ 1 = ζ' 1) (h0 : m ≤ ofDual (ζ 0))
    (h0' : m ≤ ofDual (ζ' 0)) (hη : m ≤ ofDual (η 1)) :
    (strands (P.map (fallingStrand η) ++ Q.map (fallingStrand ζ))).AgreeOutside
      (strands (Q.map (fallingStrand ζ'))) {x | m ≤ x.2} := by
  have h := fallingStrand_occursOutside_bottom (P := P) (Q := Q) (P' := []) (η' := η) h1 h0 h0' hη
  have h' :=
    fallingStrand_occursOutside_bottom (P := []) (Q := Q) (P' := P) (η' := η) h1.symm h0' h0 hη
  rw [List.map_nil, List.nil_append] at h h'
  exact ⟨h, h'⟩

end Published5.StringNet
