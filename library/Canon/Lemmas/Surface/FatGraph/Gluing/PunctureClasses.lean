/-
The points of the long sides in the classes of glued points.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.Classes
import Canon.Lemmas.Surface.FatGraph.Gluing.GluedProngs
import Canon.Lemmas.Surface.FatGraph.Gluing.PeriodicPoint

/-!
# Long sides in the glued surface

Two points of long sides are glued exactly when the folding of the long sides identifies them, so
the punctures of different boundary cycles differ, and they differ from those of marked vertices.
Without marked vertices there are as many punctures as boundary cycles.

* `Surface.FatGraph.FatMap.Folding.along_rel_of_related`: glued points of long sides.
* `Surface.FatGraph.FatMap.Folding.not_related_shortPt_longPt`: punctures on and off the graph.
* `Surface.FatGraph.FatMap.Folding.ncard_punctures`: the number of punctures.
* `Surface.FatGraph.FatMap.Folding.isPeak_of_tailImage`: the corners which go to leaves.
-/

noncomputable section

open Set

namespace Surface

namespace FatGraph

namespace FatMap

variable {G : FatGraph} {g : FatMap G G}

namespace Folding

open Rectangles

variable (R : g.Folding)

/-- A point of a long side at a corner is identified with it along the long sides. -/
theorem along_rel_of_atCorner {a : G.Dart × ℝ} (ha : a.2 ∈ Icc 0 (R.len a.1)) {c : G.Dart}
    (h : R.AtCorner (longPt a) c) : R.along.Rel a (c, 0) := by
  rcases h with ⟨p, q, hp, hq, hpq, hpa, hqb⟩ | ⟨p, q, -, -, hpq, hpa, hqb⟩
  · obtain rfl := shortPt_unique hqb (Or.inl rfl : R.SamePoint (shortPt (c, 0)) _)
    obtain ⟨e, he, he'⟩ := exists_corner hpa (Or.inl rfl : R.SamePoint (longPt a) _)
    obtain rfl : c = e := R.corner_unique c e
      (R.cross.rel_trans R.wid_pos ⟨le_rfl, (R.wid_pos _).le⟩ hp ⟨le_rfl, (R.wid_pos _).le⟩
        (Or.symm hpq) he)
    exact he'
  · obtain rfl := longPt_unique hpa (Or.inl rfl : R.SamePoint (longPt a) _)
    obtain rfl := longPt_unique hqb (Or.inl rfl : R.SamePoint (longPt (c, 0)) _)
    exact hpq

/-- **Glued points of long sides** are identified along the long sides. -/
theorem along_rel_of_related {a b : G.Dart × ℝ} (ha : a.2 ∈ Icc 0 (R.len a.1))
    (hb : b.2 ∈ Icc 0 (R.len b.1)) (h : R.Related (longPt a) (longPt b)) : R.along.Rel a b := by
  have hz : ∀ d, (0 : ℝ) ∈ Icc 0 (R.len d) := fun d => ⟨le_rfl, (R.len_pos d).le⟩
  rcases (R.related_iff (inRect_longPt ha)).1 h with
    h | ⟨p, q, hp, hq, hpq, hpa, hqb⟩ | ⟨p, q, -, -, hpq, hpa, hqb⟩ | ⟨c, c', h1, h2, h3⟩
  · obtain rfl := longPt_unique h (Or.inl rfl : R.SamePoint (longPt b) _)
    exact R.along.rel_refl R.len_pos ha
  · obtain ⟨e, he, he'⟩ := exists_corner hpa (Or.inl rfl : R.SamePoint (longPt a) _)
    obtain ⟨f, hf, hf'⟩ := exists_corner hqb (Or.inl rfl : R.SamePoint (longPt b) _)
    have hz' : ∀ d, (0 : ℝ) ∈ Icc 0 (R.wid d) := fun d => ⟨le_rfl, (R.wid_pos d).le⟩
    obtain rfl : e = f := R.corner_unique e f (R.cross.rel_trans R.wid_pos (hz' _) hp (hz' _)
      (Or.symm he) (R.cross.rel_trans R.wid_pos hp hq (hz' _) hpq hf))
    exact R.along.rel_trans R.len_pos ha (hz e) hb he' (Or.symm hf')
  · obtain rfl := longPt_unique hpa (Or.inl rfl : R.SamePoint (longPt a) _)
    obtain rfl := longPt_unique hqb (Or.inl rfl : R.SamePoint (longPt b) _)
    exact hpq
  · exact R.along.rel_trans R.len_pos ha (hz c) hb (R.along_rel_of_atCorner ha h1)
      (R.along.rel_trans R.len_pos (hz c) (hz c') hb h3
        (Or.symm (R.along_rel_of_atCorner hb h2)))

/-- Glued points of long sides are on one boundary cycle. -/
theorem face_eq_of_related {a b : G.Dart × ℝ} (ha : a.2 ∈ Icc 0 (R.len a.1))
    (hb : b.2 ∈ Icc 0 (R.len b.1)) (h : R.Related (longPt a) (longPt b)) :
    G.face a.1 = G.face b.1 :=
  Quotient.sound (Contour.sameCycle_of_rel (R.along_rel_of_related ha hb h))

/-- The puncture of a marked vertex is on no long side. -/
theorem not_related_shortPt_longPt {a b : G.Dart × ℝ} (hm : b.1 ∈ G.marked)
    (hb : b.2 ∈ Icc 0 (R.wid b.1)) (hb0 : R.cross.height b.1 b.2 = 0) :
    ¬ R.Related (shortPt b) (longPt a) := by
  have bad : ∀ c, R.cross.Rel b (c, 0) → False := fun c hc =>
    R.corner_ne_zero c ((SameVertex.mem_marked (G := G) (Contour.sameCycle_of_rel hc)).1 hm)
      ((Contour.height_eq_of_rel hc).trans hb0)
  have long : ∀ q, R.SamePoint (longPt q) (shortPt b) → False := fun q hq => by
    obtain ⟨c, hc, -⟩ := exists_corner (Or.inl rfl : R.SamePoint (shortPt b) _) hq
    exact bad c hc
  intro h
  rcases (R.related_iff (inRect_shortPt hb)).1 h with
    h | ⟨p, q, hp, hq, hpq, hpa, hqb⟩ | ⟨p, q, -, -, -, hpa, -⟩ | ⟨c, c', h1, -, -⟩
  · exact long a h.symm
  · obtain rfl := shortPt_unique hpa (Or.inl rfl : R.SamePoint (shortPt b) _)
    obtain ⟨c, hc, -⟩ := exists_corner hqb (Or.inl rfl : R.SamePoint (longPt a) _)
    exact bad c (R.cross.rel_trans R.wid_pos hp hq ⟨le_rfl, (R.wid_pos _).le⟩ hpq hc)
  · exact long p hpa
  · rcases h1 with ⟨p, q, -, -, hpq, hpa, hqb⟩ | ⟨p, q, -, -, -, hpa, -⟩
    · obtain rfl := shortPt_unique hpa (Or.inl rfl : R.SamePoint (shortPt b) _)
      obtain rfl := shortPt_unique hqb (Or.inl rfl : R.SamePoint (shortPt (c, 0)) _)
      exact bad c hpq
    · exact long p hpa

/-- The point of a zero of the long sides is a puncture. -/
theorem pt_longPt_mem_punctures {a : G.Dart × ℝ} (ha : a.2 ∈ Icc 0 (R.len a.1))
    (h0 : R.along.height a.1 a.2 = 0) :
    R.panels.pt (R.point (longPt a) (inRect_longPt ha)) ∈ R.punctures :=
  mem_punctures_of (inRect_longPt ha) (Or.inl ⟨a, ha, h0, rfl⟩)
    (by rw [R.unzee_point]; exact .refl _)

/-- Zeros on one boundary cycle are one point of the glued surface. -/
theorem related_of_height_eq_zero {a b : G.Dart × ℝ} (ha : a.2 ∈ Icc 0 (R.len a.1))
    (hb : b.2 ∈ Icc 0 (R.len b.1)) (hf : G.face a.1 = G.face b.1)
    (ha0 : R.along.height a.1 a.2 = 0) (hb0 : R.along.height b.1 b.2 = 0) :
    R.Related (longPt a) (longPt b) :=
  .rel _ _ (Glued.long a.1 b.1 a.2 b.2 ha hb
    (Contour.rel_of_height_eq_zero R.len_pos (sameCycle_of_face_eq hf) ha hb ha0 hb0))

/-- **As many punctures as boundary cycles** when no vertex is marked. -/
theorem ncard_punctures (hmarked : G.marked = ∅) : R.punctures.ncard = Nat.card G.Face := by
  have h : ∀ O : G.Face, ∃ a : G.Dart × ℝ, G.face a.1 = O ∧ a.2 ∈ Icc 0 (R.len a.1) ∧
      R.along.height a.1 a.2 = 0 := by
    intro O
    obtain ⟨d, rfl⟩ := Quotient.exists_rep O
    obtain ⟨a, hd, ha, h0⟩ := R.exists_zero_along d
    exact ⟨a, Quotient.sound hd.symm, Ico_subset_Icc_self ha, h0⟩
  choose z hz hzm hz0 using h
  rw [← Set.ncard_univ]
  refine (Set.ncard_congr (fun O _ => R.panels.pt (R.point (longPt (z O))
    (inRect_longPt (hzm O)))) (fun O _ => R.pt_longPt_mem_punctures (hzm O) (hz0 O))
    (fun O O' _ _ e => ?_) fun x hx => ?_).symm
  · rw [← hz O, ← hz O']
    exact R.face_eq_of_related (hzm O) (hzm O') ((R.pt_eq_pt_iff _ _).1 e)
  · obtain ⟨p, rfl, ⟨a, ha, h0, e⟩ | ⟨a, ha, -⟩⟩ := hx
    · refine ⟨G.face a.1, mem_univ _, R.panels.pt_eq_pt.2 (R.gluedSetoid_iff.2 ?_)⟩
      rw [R.unzee_point, e]
      exact R.related_of_height_eq_zero (hzm _) ha (hz _) (hz0 _) h0
    · simp [hmarked] at ha

/-- The strand which runs highest over its dart is unique. -/
theorem eq_of_highest {s t : g.Strands} (h : s.over = t.over)
    (hs : g.widthBefore R.wid R.r s + R.wid s.1 / R.r = R.wid s.over)
    (ht : g.widthBefore R.wid R.r t + R.wid t.1 / R.r = R.wid t.over) : s = t := by
  obtain ⟨s', hs'⟩ := g.toWalkMap.exists_isRev s
  obtain ⟨t', ht'⟩ := g.toWalkMap.exists_isRev t
  have key : s' = t' := R.eq_of_lowest
    (by rw [g.toWalkMap.over_of_isRev hs', g.toWalkMap.over_of_isRev ht', h])
    (by linarith [R.widthBefore_rev hs']) (by linarith [R.widthBefore_rev ht'])
  subst key
  exact g.toWalkMap.isRev_unique (g.toWalkMap.isRev_symm hs') (g.toWalkMap.isRev_symm ht')

/-- A corner whose image is a leaf is a leaf, unless its vertex is marked. -/
theorem isPeak_of_tailImage {d d' : G.Dart} (hd : R.tailImage (d, 0) = (d', 0))
    (hm : d ∉ G.marked) (hpk : R.cross.IsPeak d') : R.cross.IsPeak d := by
  have hz : ∀ e, (0 : ℝ) ∈ Icc 0 (R.wid e) := fun e => ⟨le_rfl, (R.wid_pos e).le⟩
  have hlone := Contour.isLone_of_isLocalMax R.wid_pos (a := (d', 0)) (hz d') hpk
  obtain ⟨hd1, hd2⟩ := Prod.ext_iff.1 hd
  simp only [tailImage, zero_div, add_zero] at hd1 hd2
  -- the images of the points identified with the corner
  have cases : ∀ p : G.Dart × ℝ, p.2 ∈ Icc 0 (R.wid p.1) → R.cross.Rel (d, 0) p →
      p = (d, 0) ∨ ((g.first p.1).over = G.σ.symm d' ∧ p.2 = R.wid p.1 ∧
        g.widthBefore R.wid R.r (g.first p.1) + R.wid (g.first p.1).1 / R.r =
          R.wid (g.first p.1).over) := by
    intro p hp hrel
    have h := R.cross_invariant d p.1 0 (hz d) p.2 hp hrel
    rw [hd] at h
    have hle := R.widthBefore_add_le (g.first p.1)
    have hnn := R.widthBefore_nonneg (g.first p.1)
    have hr := R.r_pos
    have h0 : 0 ≤ p.2 / R.r := div_nonneg hp.1 hr.le
    have h1 : p.2 / R.r ≤ R.wid p.1 / R.r := div_le_div_of_nonneg_right hp.2 hr.le
    rcases hlone _ (R.tailImage_mem hp) h with e | ⟨e, -⟩ | ⟨e, e'⟩
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      simp only [tailImage] at e1 e2
      left
      have hu : g.first p.1 = g.first d := R.eq_of_lowest (e1.trans hd1.symm) (by linarith) hd2
      refine Prod.ext (congrArg Sigma.fst hu) ?_
      exact (div_eq_zero_iff.1 (show p.2 / R.r = 0 by linarith)).resolve_right hr.ne'
    · exact absurd e.symm (R.wid_pos d').ne'
    · simp only [tailImage, Prod.mk.injEq] at e e'
      have hfst : (g.first p.1).1 = p.1 := rfl
      rw [hfst] at hle ⊢
      refine Or.inr ⟨G.σ.injective (by rw [← e'.1, Equiv.apply_symm_apply]), ?_, by linarith⟩
      exact (div_left_inj' hr.ne').1 (show p.2 / R.r = R.wid p.1 / R.r by linarith)
  -- so the corner is identified with nothing else
  obtain ⟨⟨e, u⟩, hn⟩ := R.cross.exists_isNext R.wid_pos (a := (d, 0)) ⟨le_rfl, R.wid_pos d⟩
  have hmem := hn.mem.2
  have hend : R.cross.Rel (d, 0) (G.σ.symm d, R.wid (G.σ.symm d)) := by
    have h := cross_rel_end (R := R.toRectangles) (G.σ.symm d)
    rw [Equiv.apply_symm_apply] at h
    exact Or.symm h
  rcases cases (e, u) (Ioc_subset_Icc_self hmem) (hn.rel R.wid_pos) with h | ⟨h1, h2, h3⟩
  · exact absurd (congrArg Prod.snd h) hmem.1.ne'
  rcases cases (G.σ.symm d, R.wid (G.σ.symm d)) ⟨(R.wid_pos _).le, le_rfl⟩ hend with
    h | ⟨h1', -, h3'⟩
  · exact absurd (congrArg Prod.snd h) (R.wid_pos _).ne'
  simp only at h1 h2 h3 h1' h3'
  obtain rfl : e = G.σ.symm d :=
    congrArg Sigma.fst (R.eq_of_highest (h1.trans h1'.symm) h3 h3')
  refine (R.isLocalMax_of_isNext_short hn (Or.inr ⟨h2, ?_⟩)).resolve_right fun h => hm h.1
  rw [Equiv.apply_symm_apply]

end Folding

end FatMap

end FatGraph

end Surface

end
