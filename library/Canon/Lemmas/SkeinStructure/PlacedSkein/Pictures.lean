/-
The pictures at a crossing as sets of points, in a cube and in the squeezed cube inside it.
-/
import Canon.Lemmas.Homfly.TanglePush
import Canon.Lemmas.Skein.Kauffman.ColumnGeometry
import Canon.Lemmas.Skein.Kauffman.StandardCrossing
import Canon.Lemmas.SkeinStructure.PlacedSkein.Squeeze

/-!
# Pictures at a crossing, squeezed

A link shows the standard crossing, the crossing with its heights exchanged or the oriented
smoothing in a coordinate cube.  These pictures are the same off the middle of the cube and keep
their shape under a squeeze, so a change inside the squeezed cube is a change inside the cube.

## Main results

* `SkeinStructure.PlacedSkein.fst_image_pictures`: the points of the pictures.
* `SkeinStructure.PlacedSkein.mem_changed_iff`: a change of the crossing inside the squeezed cube.
-/

open Set Function Homfly Skein
open Skein.KauffmanSphere (crossArcs oppositeArcs zeroArcs)

noncomputable section

namespace SkeinStructure.PlacedSkein

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {φ : R3 → R3} {P : Set (R3 × R3 × R3)} {L L' : FramedCurves}

/-- The points of curves that show a picture. -/
theorem fst_image_inter_of_showsPicture (h : ShowsPicture φ P L) :
    Prod.fst '' L.points ∩ φ '' standardBall = φ '' (Prod.fst '' P ∩ standardBall) := by
  rw [← image_inter_preimage, h, image_image, ← image_inter_preimage, image_image]

/-- The points of curves that agree off a cube. -/
theorem fst_image_sdiff_of_agreeOff (h : AgreeOff φ L L') :
    Prod.fst '' L.points \ φ '' standardBall = Prod.fst '' L'.points \ φ '' standardBall := by
  rw [← image_sdiff_preimage, h, image_sdiff_preimage]

/-- The points of the pictures at a crossing. -/
theorem fst_image_pictures : Prod.fst '' positiveCrossing = crossArcs ∧
    Prod.fst '' negativeCrossing = oppositeArcs ∧ Prod.fst '' orientedSmoothing = zeroArcs := by
  simp only [positiveCrossing, negativeCrossing, orientedSmoothing, image_union,
    fst_image_framedPointsOn, image_univ]
  refine ⟨?_, ?_, ?_⟩ <;> ext p <;> constructor
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact Or.inl ⟨by simp [Knot.overArc], by simp [Knot.overArc]⟩
    · exact Or.inr ⟨by simp [Knot.underArc], by simp [Knot.underArc]⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨p 0, by ext k; fin_cases k <;> simp [Knot.overArc, h1, h2]⟩
    · exact Or.inr ⟨p 1, by ext k; fin_cases k <;> simp [Knot.underArc, h1, h2]⟩
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact Or.inl ⟨by simp [Knot.overArc, Knot.mirrorMap_apply],
        by simp [Knot.overArc, Knot.mirrorMap_apply]⟩
    · exact Or.inr ⟨by simp [Knot.underArc, Knot.mirrorMap_apply],
        by simp [Knot.underArc, Knot.mirrorMap_apply]⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨p 0, by
        ext k; fin_cases k <;> simp [Knot.overArc, Knot.mirrorMap_apply, h1, h2]⟩
    · exact Or.inr ⟨p 1, by
        ext k; fin_cases k <;> simp [Knot.underArc, Knot.mirrorMap_apply, h1, h2]⟩
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> refine ⟨by simp [Homfly.smoothingArc], ?_⟩ <;>
      simp only [Homfly.smoothingArc, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    · rw [show (t + 1 * smoothAbs t) / 2 - (t - 1 * smoothAbs t) / 2 = smoothAbs t by ring,
        show (t - 1 * smoothAbs t) / 2 + (t + 1 * smoothAbs t) / 2 = t by ring,
        abs_of_pos (smoothAbs_pos t)]
    · rw [show (t + -1 * smoothAbs t) / 2 - (t - -1 * smoothAbs t) / 2 = -smoothAbs t by ring,
        show (t - -1 * smoothAbs t) / 2 + (t + -1 * smoothAbs t) / 2 = t by ring, abs_neg,
        abs_of_pos (smoothAbs_pos t)]
  · rintro ⟨h2, h⟩
    rcases abs_cases (p 1 - p 0) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h
    · exact Or.inl ⟨p 0 + p 1, by
        ext k; fin_cases k <;> simp [Homfly.smoothingArc, ← h, h2] <;> ring⟩
    · exact Or.inr ⟨p 0 + p 1, by
        ext k; fin_cases k <;> simp [Homfly.smoothingArc, ← h, h2] <;> ring⟩

/-- The hill is low. -/
theorem abs_hill_le (t : ℝ) : |hill t| ≤ 2 ∧ |-hill t| ≤ 2 := by
  rw [abs_neg, abs_of_nonneg (hill_nonneg t)]
  constructor <;> linarith [hill_le_one t]

/-- Off the middle of the cube the pictures at a crossing are the same. -/
theorem mem_pictures_iff {q : R3} (h : ∃ k, 2 < |q k|) :
    (q ∈ oppositeArcs ↔ q ∈ crossArcs) ∧ (q ∈ zeroArcs ↔ q ∈ crossArcs) := by
  have key (t : ℝ) (ht : 2 < |t|) : hill t = 0 ∧ t ≠ 0 :=
    ⟨hill_of_one_le (by linarith), fun e => by norm_num [e] at ht⟩
  by_cases h01 : 2 < |q 0| ∨ 2 < |q 1|
  · refine ⟨?_, KauffmanSphere.zeroArcs_inter_iff h01⟩
    rcases h01 with h | h <;> simp [oppositeArcs, crossArcs, key _ h]
  · obtain ⟨k, hk⟩ := h
    have h2 : 2 < |q 2| := by
      fin_cases k
      exacts [(h01 (Or.inl hk)).elim, (h01 (Or.inr hk)).elim, hk]
    have hn (t : ℝ) : q 2 ≠ hill t ∧ q 2 ≠ -hill t :=
      ⟨fun e => by linarith [(e ▸ abs_hill_le t).1], fun e => by linarith [(e ▸ abs_hill_le t).2]⟩
    simp [oppositeArcs, crossArcs, zeroArcs, hn, (key _ h2).2]

section Squeeze

variable {s : ℝ → ℝ} (hm : StrictMono s) (hs : ∀ t, |t| ≤ 2 → s t = t)
include hm hs

/-- The squeeze of the line keeps the middle. -/
private theorem squeeze_eq_iff {t c : ℝ} (hc : |c| ≤ 2) : s t = c ↔ t = c := by
  rw [← hm.injective.eq_iff (a := t), hs c hc]

/-- The squeeze of the line keeps the ends off the middle. -/
private theorem two_lt_abs_squeeze {t : ℝ} (h : 2 < |t|) : 2 < |s t| := by
  rcases lt_abs.1 h with h | h
  · exact lt_abs.2 (Or.inl (by simpa [hs 2 (by simp)] using hm h))
  · exact lt_abs.2 (Or.inr (by
      have := hm (show t < -2 by linarith)
      rw [hs (-2) (by simp)] at this
      linarith))

/-- The squeeze of the line keeps the hill. -/
theorem hill_squeeze (t : ℝ) : hill (s t) = hill t := by
  by_cases h : |t| ≤ 2
  · rw [hs t h]
  · have h := not_le.1 h
    rw [hill_of_one_le (by linarith [two_lt_abs_squeeze hm hs h]), hill_of_one_le (by linarith)]

/-- The pictures at a crossing keep their shape under a squeeze. -/
theorem coordMap_mem_iff (q : R3) : (coordMap s q ∈ crossArcs ↔ q ∈ crossArcs) ∧
    (coordMap s q ∈ oppositeArcs ↔ q ∈ oppositeArcs) ∧
      (coordMap s q ∈ zeroArcs ↔ q ∈ zeroArcs) := by
  have h0 (t : ℝ) := squeeze_eq_iff hm hs (t := t) (show |(0 : ℝ)| ≤ 2 by simp)
  have h1 (t x : ℝ) := squeeze_eq_iff hm hs (t := t) (abs_hill_le x).1
  have h2 (t x : ℝ) := squeeze_eq_iff hm hs (t := t) (abs_hill_le x).2
  have hc : coordMap s q ∈ crossArcs ↔ q ∈ crossArcs := by
    simp only [crossArcs, mem_union, mem_ofPred_eq, coordMap_apply, hill_squeeze hm hs, h0, h1, h2]
  refine ⟨hc, ?_, ?_⟩
  · simp only [oppositeArcs, mem_union, mem_ofPred_eq, coordMap_apply, hill_squeeze hm hs, h0, h1,
      h2]
  · by_cases h : ∃ k, 2 < |q k|
    · rw [(mem_pictures_iff h).2, (mem_pictures_iff (h.imp fun k hk => by
        simpa using two_lt_abs_squeeze hm hs hk)).2, hc]
    · push Not at h
      rw [show coordMap s q = q from PiLp.ext fun k => by simp [hs _ (h k)]]

/-- **A change of a crossing inside the squeezed cube** is the change inside the cube: the points of
the changed link are the old ones off the squeezed cube and the points of the new picture in it. -/
theorem mem_changed_iff (h3 : ∀ t, |s t| ≤ 3) (hφ : InjOn φ standardBall)
    (hL : ShowsPicture φ positiveCrossing L) (hL' : ShowsPicture φ P L') (ha : AgreeOff φ L L')
    (hP : P = negativeCrossing ∨ P = orientedSmoothing) (x : R3) :
    x ∈ Prod.fst '' L'.points ↔
      (x ∈ Prod.fst '' L.points ∧ ∀ q ∈ standardBall, φ (coordMap s q) ≠ x) ∨
        ∃ q ∈ Prod.fst '' P ∩ standardBall, φ (coordMap s q) = x := by
  have hb (q : R3) : coordMap s q ∈ standardBall := fun k => h3 (q k)
  have hmem {P : Set (R3 × R3 × R3)} {L : FramedCurves} (h : ShowsPicture φ P L) {p : R3}
      (hp : p ∈ standardBall) : φ p ∈ Prod.fst '' L.points ↔ p ∈ Prod.fst '' P := by
    have e : φ p ∈ Prod.fst '' L.points ∩ φ '' standardBall ↔ _ :=
      Set.ext_iff.1 (fst_image_inter_of_showsPicture h) (φ p)
    rw [mem_inter_iff, and_iff_left (mem_image_of_mem φ hp)] at e
    refine e.trans ⟨fun ⟨q, hq, eq⟩ => hφ hq.2 hp eq ▸ hq.1, fun hq => ⟨p, ⟨hq, hp⟩, rfl⟩⟩
  have hP1 (q : R3) : coordMap s q ∈ Prod.fst '' P ↔ q ∈ Prod.fst '' P := by
    rcases hP with rfl | rfl
    · rw [fst_image_pictures.2.1]; exact (coordMap_mem_iff hm hs q).2.1
    · rw [fst_image_pictures.2.2]; exact (coordMap_mem_iff hm hs q).2.2
  have hP2 {q : R3} (h : ∃ k, 2 < |q k|) :
      q ∈ Prod.fst '' P ↔ q ∈ Prod.fst '' positiveCrossing := by
    rw [fst_image_pictures.1]
    rcases hP with rfl | rfl
    · rw [fst_image_pictures.2.1]; exact (mem_pictures_iff h).1
    · rw [fst_image_pictures.2.2]; exact (mem_pictures_iff h).2
  by_cases hx : x ∈ φ '' standardBall
  · obtain ⟨p, hp, rfl⟩ := hx
    rw [hmem hL hp, hmem hL' hp]
    by_cases h : ∃ q ∈ standardBall, coordMap s q = p
    · obtain ⟨q, hq, rfl⟩ := h
      rw [hP1]
      refine ⟨fun h => Or.inr ⟨q, ⟨h, hq⟩, rfl⟩, ?_⟩
      rintro (⟨-, h⟩ | ⟨q', h, e⟩)
      · exact (h q hq rfl).elim
      · exact injective_coordMap hm.injective (hφ (hb q') (hb q) e) ▸ h.1
    · have h2 : ∃ k, 2 < |p k| := by
        by_contra hn
        push Not at hn
        exact h ⟨p, hp, PiLp.ext fun k => by simp [hs _ (hn k)]⟩
      rw [hP2 h2]
      refine ⟨fun h' => Or.inl ⟨h', fun q hq e => h ⟨q, hq, hφ (hb q) hp e⟩⟩, ?_⟩
      rintro (⟨h', -⟩ | ⟨q', h', e⟩)
      · exact h'
      · exact (h ⟨q', h'.2, hφ (hb q') hp e⟩).elim
  · have e : x ∈ Prod.fst '' L.points \ φ '' standardBall ↔ _ :=
      Set.ext_iff.1 (fst_image_sdiff_of_agreeOff ha) x
    rw [mem_sdiff, mem_sdiff, and_iff_left hx, and_iff_left hx] at e
    rw [← e]
    refine ⟨fun h => Or.inl ⟨h, fun q _ e => hx ⟨_, hb q, e⟩⟩, ?_⟩
    rintro (⟨h, -⟩ | ⟨q, -, e⟩)
    · exact h
    · exact (hx ⟨_, hb q, e⟩).elim

end Squeeze

end SkeinStructure.PlacedSkein
