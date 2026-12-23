/-
The space outside the balls and the slab of a flat surface with links.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.FlatMainSlab

/-!
# The outer set

Outside the open balls round the vertices and the open slab about the main part lies the outer
set.  A point is in it when one, equivalently each, of its readings is at level above `1 - η` from
all corners and is off the open slabs about all discs, links included.  Its boundary is where some
difference of levels is `η`.

## Main definitions and results

* `NormalSurfaces.outerSet`, `NormalSurfaces.outerBoundary`.
* `NormalSurfaces.IsFlatCoordinates.mk_mem_outerSet_iff`: one reading decides.
* `NormalSurfaces.IsFlatCoordinates.mem_outerSet_iff`: outside the balls and the slab.
* `NormalSurfaces.mem_outerBoundary_iff`: the spheres.

This file contains lemmas and auxiliary definitions only.
-/

open Set Topology NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ} {t : τ} {η : ℝ}

/-- A reading above level `1 - η` from all corners and off all open slabs. -/
def IsOuterPoint (x : τ × Fin 10 → ℕ) (η : ℝ) (t : τ) (y : stdSimplex ℝ (Fin 4)) : Prop :=
  (∀ a, 1 - η < cornerLevel (withLinks x) t a y) ∧ y ∉ flatBand (withLinks x) t {r | |r| < η}

/-- The points all whose readings are outer. -/
def outerSet (g : TetrahedralGluing τ) (x : τ × Fin 10 → ℕ) (η : ℝ) : Set g.space :=
  {z | ∀ t y, toSpace g t y = z → IsOuterPoint x η t y}

/-- The points of the outer set at distance `η` from a disc. -/
def outerBoundary (g : TetrahedralGluing τ) (x : τ × Fin 10 → ℕ) (η : ℝ) : Set g.space :=
  outerSet g x η ∩ flatSlab g (withLinks x) {r | |r| = η}

variable (hx : IsFlatCoordinates g x)

include hx

/-- The small levels from corners are the same in all readings. -/
theorem IsFlatCoordinates.exists_cornerLevel_eq {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (h : Quot.mk g.Glued p = Quot.mk g.Glued q) {a : Fin 4}
    (ha : cornerLevel (withLinks x) p.1 a p.2 < 3 / 2) :
    ∃ b, cornerLevel (withLinks x) q.1 b q.2 = cornerLevel (withLinks x) p.1 a p.2 := by
  obtain ⟨b, -, hb⟩ := hx.exists_cornerLevel_le (η := cornerLevel (withLinks x) p.1 a p.2 - 1)
    (by linarith) h (a := a) (add_sub_cancel 1 _).ge
  rw [add_sub_cancel] at hb
  obtain ⟨c, -, hc⟩ := hx.exists_cornerLevel_le (η := cornerLevel (withLinks x) q.1 b q.2 - 1)
    (by linarith) h.symm (a := b) (add_sub_cancel 1 _).ge
  rw [add_sub_cancel] at hc
  obtain rfl := hx.eq_of_cornerLevel_lt (a := c) (b := a) ((hc.trans hb).trans_lt ha) ha
  exact ⟨b, hb.antisymm hc⟩

/-- **One reading decides.** -/
theorem IsFlatCoordinates.mk_mem_outerSet_iff (hη : 0 < η) (hη' : η < 1 / 2)
    {y : stdSimplex ℝ (Fin 4)} :
    toSpace g t y ∈ outerSet g x η ↔ IsOuterPoint x η t y := by
  refine ⟨fun h => h t y rfl, fun h u y' he => ⟨fun a => ?_, fun hb => h.2 ?_⟩⟩
  · by_contra ha
    push Not at ha
    obtain ⟨b, hb⟩ := hx.exists_cornerLevel_eq (p := ⟨u, y'⟩) (q := ⟨t, y⟩) he (a := a)
      (show cornerLevel (withLinks x) u a y' < 3 / 2 by linarith)
    dsimp only at hb
    linarith [h.1 b]
  · obtain ⟨S, hS⟩ := hx.addLinks.exists_flatBand (R := {r | |r| < η})
      (fun r hr => show |-r| < η by rwa [abs_neg]) fun r hr => (show |r| < η from hr).trans hη'
    have h' : toSpace g u y' ∈ S := (hS u).superset hb
    rw [he] at h'
    exact (hS t).subset h'

/-- **The outer set is outside the balls and the slab.** -/
theorem IsFlatCoordinates.mem_outerSet_iff (hη : 0 < η) (hη' : η < 1 / 2) {z : g.space} :
    z ∈ outerSet g x η ↔ z ∉ mainSlab g x {r | |r| < η} ∧
      ∀ v, z ∈ levelBall g x v (1 + η) → z ∈ levelSphere g x v (1 + η) := by
  refine Quot.inductionOn z fun p => ?_
  obtain ⟨t, y⟩ := p
  show toSpace g t y ∈ _ ↔ toSpace g t y ∉ _ ∧
    ∀ v, toSpace g t y ∈ levelBall g x v (1 + η) → toSpace g t y ∈ levelSphere g x v (1 + η)
  constructor
  · intro h
    refine ⟨fun hm => ?_, fun v hv => ?_⟩
    · obtain ⟨u, k, j, y', hj, -, hr, he⟩ := mem_mainSlab_iff.1 hm
      exact (h u y' he).2 ⟨k, j, hj, hr⟩
    · simp only [levelBall, mem_iUnion, mem_image, mem_ofPred_eq] at hv
      obtain ⟨u, y', ⟨a, ha, hle⟩, he⟩ := hv
      obtain ⟨h1, h2⟩ := h u y' he
      refine mem_levelSphere_iff.2 ⟨u, a, y', ha, hle.antisymm (not_lt.1 fun hlt => h2 ?_), he⟩
      refine ⟨⟨a.val, by omega⟩, 0, by simp [withLinks, a.isLt], ?_⟩
      simp only [mem_ofPred_eq, discLevel, a.isLt, dif_pos, Nat.cast_zero, zero_add]
      exact abs_lt.2 ⟨by linarith [h1 a], by linarith⟩
  · rintro ⟨hm, hv⟩
    have hball : ∀ a, ¬cornerLevel (withLinks x) t a y < 1 + η := fun a ha => by
      have hsph := hv (g.vertex t a) (mem_iUnion.2 ⟨t, y, ⟨a, rfl, ha.le⟩, rfl⟩)
      obtain ⟨u, b, y', -, hb, he⟩ := mem_levelSphere_iff.1 hsph
      obtain ⟨c, hc⟩ := hx.exists_cornerLevel_eq (p := ⟨t, y⟩) (q := ⟨u, y'⟩) he.symm (a := a)
        (show cornerLevel (withLinks x) t a y < 3 / 2 by linarith)
      dsimp only at hc
      obtain rfl := hx.eq_of_cornerLevel_lt (t := u) (y := y') (a := c) (b := b) (by linarith)
        (by linarith)
      linarith
    refine (hx.mk_mem_outerSet_iff hη hη').2 ⟨fun a => by linarith [not_lt.1 (hball a)], ?_⟩
    rintro ⟨k, j, hj, hr⟩
    by_cases hl : IsLinkDisc (t, k.castLE (by norm_num), j)
    · obtain ⟨hk, h0⟩ := hl
      simp only [Fin.val_castLE] at hk h0
      subst h0
      simp only [mem_ofPred_eq, discLevel, dif_pos hk, Nat.cast_zero, zero_add] at hr
      exact hball _ (by linarith [(abs_lt.1 hr).2])
    · exact hm (mem_mainSlab_iff.2 ⟨t, k, j, y, hj, hl, hr, rfl⟩)

omit hx in
/-- **The boundary of the outer set is on the spheres.** -/
theorem mem_outerBoundary_iff (hη : 0 < η) {z : g.space} :
    z ∈ outerBoundary g x η ↔ z ∈ outerSet g x η ∧
      (z ∈ mainSlab g x {r | |r| = η} ∨ ∃ v, z ∈ levelSphere g x v (1 + η)) := by
  refine and_congr_right fun hz => ⟨fun h => ?_, ?_⟩
  · simp only [flatSlab, mem_iUnion, mem_image] at h
    obtain ⟨t, y, ⟨k, j, hj, hr⟩, rfl⟩ := h
    by_cases hl : IsLinkDisc (t, k.castLE (by norm_num), j)
    · obtain ⟨hk, h0⟩ := hl
      simp only [Fin.val_castLE] at hk h0
      subst h0
      simp only [mem_ofPred_eq, discLevel, dif_pos hk, Nat.cast_zero, zero_add] at hr
      refine .inr ⟨g.vertex t ⟨k.val, hk⟩, mem_levelSphere_iff.2 ⟨t, ⟨k.val, hk⟩, y, rfl, ?_, rfl⟩⟩
      have h1 := (hz t y rfl).1 ⟨k.val, hk⟩
      rcases abs_choice (cornerLevel (withLinks x) t ⟨k.val, hk⟩ y - 1) with e | e <;>
        rw [e] at hr <;> linarith
    · exact .inl (mem_mainSlab_iff.2 ⟨t, k, j, y, hj, hl, hr, rfl⟩)
  · rintro (h | ⟨v, h⟩)
    · obtain ⟨t, k, j, y, hj, -, hr, rfl⟩ := mem_mainSlab_iff.1 h
      exact mem_iUnion.2 ⟨t, y, ⟨k, j, hj, hr⟩, rfl⟩
    · obtain ⟨t, a, y, -, ha, rfl⟩ := mem_levelSphere_iff.1 h
      refine mem_iUnion.2 ⟨t, y, ⟨⟨a.val, by omega⟩, 0, by simp [withLinks, a.isLt], ?_⟩, rfl⟩
      simp only [mem_ofPred_eq, discLevel, a.isLt, dif_pos, Nat.cast_zero, zero_add, ha]
      rw [add_sub_cancel_left, abs_of_pos hη]

end NormalSurfaces
