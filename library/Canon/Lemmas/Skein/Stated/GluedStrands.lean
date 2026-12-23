import Canon.Lemmas.Skein.Stated.GluedBigons
import Canon.Lemmas.Skein.Stated.OneStrand

/-!
# A strand across two glued bigons

The vertical strand of the bigon, from its lower to its upper edge, and the same strand cut in the
middle: one vertical strand in each of the two bigons that are glued to one. With `tilt` the strands
rise; then the two ends on the seam lie at different heights, and the two strands come from no cut.

## Main definitions

* `GluedBigons.strand`: the vertical strand of the bigon.
* `GluedBigons.cutStrand`: the two strands into which the seam cuts it.
* `GluedBigons.statedStrand`: the vertical strand with a state at each end.
-/

noncomputable section

open Set unitInterval
open scoped Manifold

namespace GluedBigons

open ArcMarkedSurface.TwoStrands
open SquareEdgeChart (Square)

/-- An end of the vertical strand is the middle of an edge of the bigon. -/
theorem solo_end_eq (tilt e : Bool) (s : I) :
    (solo tilt false (s, cond e 1 0, mid)).1 = side e mid := by
  rw [solo_end]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · show 2 * (1 / 2 : ℝ) - 1 = sgn e * (2 * (1 / 2 : ℝ) - 1)
    norm_num
  · show cond e (1 : ℝ) (-1) = -sgn e
    cases e <;> simp [sgn]

/-- A point of the strand lies inside the thickening. -/
theorem abs_solo_lt (tilt : Bool) (y : I × I × I) : |((solo tilt false y).2 : ℝ)| < 1 :=
  abs_lt.2 (soloZ_mem tilt y)

/-- The framing of the strand runs upwards. -/
theorem strictMono_solo (tilt : Bool) (t u : I) :
    StrictMono fun s => ((solo tilt false (s, t, u)).2 : ℝ) := by
  intro s₁ s₂ h
  have h' : (s₁ : ℝ) < s₂ := h
  show soloZ tilt _ < soloZ tilt _
  simp only [soloZ]
  linarith

/-- The vertical strand of the bigon, from the lower to the upper edge. -/
def strand (tilt : Bool) : bigon.Tangle where
  link := FramedLink.empty _
  κ := Unit
  arc _ := solo tilt false
  injective := solo_injective tilt false
  disjoint k := Empty.elim k
  link_mem k := Empty.elim k
  arc_mem _ := solo_mem tilt false
  end_mem _ e s := ⟨⟨e, mid, (solo_end_eq tilt e s).symm⟩, abs_solo_lt tilt _⟩
  end_vertical _ e s := (solo_end_eq tilt e s).trans (solo_end_eq tilt e mid).symm
  end_up _ e := strictMono_solo tilt _ _
  heights_ne a e a' e' b hne h h' := by
    obtain ⟨t, ht⟩ := h
    obtain ⟨t', ht'⟩ := h'
    have he : e = e' := (congrArg Prod.fst (bigon.injective (a₁ := (b, t)) (a₂ := (e, mid))
      (ht.trans (solo_end_eq tilt e mid)))).symm.trans (congrArg Prod.fst
        (bigon.injective (a₁ := (b, t')) (a₂ := (e', mid)) (ht'.trans (solo_end_eq tilt e' mid))))
    exact absurd (by rw [he]) hne

/-- The place of a point in the first bigon, for `false`, or in the second one, for `true`. -/
def place (k : Bool) : C(Square, Square ⊕ Square) :=
  ⟨cond k Sum.inr Sum.inl, by cases k; exacts [continuous_inl, continuous_inr]⟩

/-- The edge `e` of the first bigon, for `false`, or of the second one, for `true`. -/
def placeEdge (k e : Bool) : (bigon.sum bigon).Edge := cond k (Sum.inr e) (Sum.inl e)

theorem edge_placeEdge (k e : Bool) (t : I) :
    (bigon.sum bigon).edge (placeEdge k e) t = place k (side e t) := by
  cases k <;> rfl

theorem eq_of_place_eq {k k' : Bool} {v w : Square} (h : place k v = place k' w) :
    k = k' ∧ v = w := by
  cases k <;> cases k' <;> first | exact ⟨rfl, Sum.inl_injective h⟩ |
    exact ⟨rfl, Sum.inr_injective h⟩ | exact nomatch h

/-- An edge of the two bigons which contains the middle of another one is that edge. -/
theorem eq_placeEdge {k e : Bool} {b : (bigon.sum bigon).Edge} {t : I}
    (h : (bigon.sum bigon).edge b t = place k (side e mid)) : b = placeEdge k e :=
  congrArg Prod.fst ((bigon.sum bigon).injective (a₁ := (b, t)) (a₂ := (placeEdge k e, mid))
    (h.trans (edge_placeEdge k e mid).symm))

theorem placeEdge_injective {k e k' e' : Bool} (h : placeEdge k e = placeEdge k' e') :
    k = k' ∧ e = e' := by
  cases k <;> cases k' <;> first | exact ⟨rfl, Sum.inl_injective h⟩ |
    exact ⟨rfl, Sum.inr_injective h⟩ | exact nomatch h

/-- A vertical strand in each of the two bigons: without `tilt` these are the two strands into which
the seam cuts the vertical strand of the glued bigon. -/
def cutStrand (tilt : Bool) : (bigon.sum bigon).Tangle where
  link := FramedLink.empty _
  κ := Bool
  arc k := ((place k).prodMap (.id _)).comp (solo tilt false)
  injective := by
    rintro ⟨k, y⟩ ⟨k', y'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨rfl, h1⟩ := eq_of_place_eq h1
    obtain rfl : y = y' := congrArg Prod.snd
      (solo_injective tilt false (a₁ := ((), y)) (a₂ := ((), y')) (Prod.ext h1 h2))
    rfl
  disjoint k := Empty.elim k
  link_mem k := Empty.elim k
  arc_mem k y h0 h1 := by
    have h := solo_mem tilt false y h0 h1
    rw [ModelWithCorners.interior_prod, mem_prod] at h ⊢
    refine ⟨?_, h.2⟩
    rw [ModelWithCorners.interior_disjointUnion]
    cases k
    · exact Or.inl ⟨_, h.1, rfl⟩
    · exact Or.inr ⟨_, h.1, rfl⟩
  end_mem k e s := ⟨⟨placeEdge k e, mid, (edge_placeEdge k e mid).trans
    (congrArg (place k) (solo_end_eq tilt e s).symm)⟩, abs_solo_lt tilt _⟩
  end_vertical k e s :=
    congrArg (place k) ((solo_end_eq tilt e s).trans (solo_end_eq tilt e mid).symm)
  end_up _ e := strictMono_solo tilt _ _
  heights_ne a e a' e' b hne h h' := by
    obtain ⟨t, ht⟩ := h
    obtain ⟨t', ht'⟩ := h'
    obtain ⟨rfl, rfl⟩ := placeEdge_injective
      ((eq_placeEdge (ht.trans (congrArg (place a) (solo_end_eq tilt e mid)))).symm.trans
        (eq_placeEdge (ht'.trans (congrArg (place a') (solo_end_eq tilt e' mid)))))
    exact absurd rfl hne

/-- The end `e` of the strand in the bigon `k` lies on the edge `e` there. -/
theorem mem_range (tilt k e : Bool) : ((cutStrand tilt).arc k (mid, cond e 1 0, mid)).1 ∈
    range ((bigon.sum bigon).edge (placeEdge k e)) :=
  ⟨mid, (edge_placeEdge k e mid).trans (congrArg (place k) (solo_end_eq tilt e mid).symm)⟩

/-- The end `e` of the strand in the bigon `k` is the only end on the edge `e` there. -/
theorem eq_of_mem_range {tilt k e k' e' : Bool}
    (h : ((cutStrand tilt).arc k' (mid, cond e' 1 0, mid)).1 ∈
      range ((bigon.sum bigon).edge (placeEdge k e))) : k' = k ∧ e' = e := by
  obtain ⟨t, ht⟩ := h
  exact placeEdge_injective (eq_placeEdge
    (ht.trans (congrArg (place k') (solo_end_eq tilt e' mid)))).symm

/-- The projection takes the old ends of the two strands to the ends of the strand of the glued
bigon: the start of the first strand to its start, the finish of the second one to its finish. -/
theorem proj_old (tilt e : Bool) :
    proj.prodMap (.id _) ((cutStrand tilt).arc e (mid, cond e 1 0, mid)) =
      (strand tilt).arc () (mid, cond e 1 0, mid) := by
  have h : proj (place e (side e mid)) = half e (side e mid) := by cases e <;> rfl
  exact Prod.ext ((congrArg (fun v => proj (place e v)) (solo_end_eq tilt e mid)).trans
    ((h.trans (half_side e mid)).trans (solo_end_eq tilt e mid).symm)) rfl

/-- The time of the glued strand at the time `t` of the strand in the first or second bigon. -/
def gluedTime (k : Bool) (t : I) : I :=
  ⟨((t : ℝ) + cond k 1 0) / 2, by
    cases k <;> constructor <;> simp only [cond_true, cond_false] <;> linarith [t.2.1, t.2.2]⟩

/-- The two strands are run onto the two halves of the vertical strand. -/
theorem proj_cutStrand (k : Bool) (s t : I) :
    proj.prodMap (.id _) ((cutStrand false).arc k (s, t, mid)) =
      (strand false).arc () (s, gluedTime k t, mid) := by
  have h : proj (place k (solo false false (s, t, mid)).1) =
      half k (solo false false (s, t, mid)).1 := by cases k <;> rfl
  refine Prod.ext (h.trans (Prod.ext rfl (Subtype.ext ?_))) rfl
  show ((2 * (t : ℝ) - 1) - sgn k) / 2 = 2 * (((t : ℝ) + cond k 1 0) / 2) - 1
  cases k <;> simp only [sgn, cond_true, cond_false] <;> ring

/-- The two strands are the vertical strand of the glued bigon, cut along the seam. -/
theorem image_cutStrand :
    proj.prodMap (.id _) '' (cutStrand false).ribbon = (strand false).ribbon := by
  ext x
  constructor
  · rintro ⟨_, (⟨k, -⟩ | ⟨k, s, t, rfl⟩), rfl⟩
    · exact k.elim
    · exact Or.inr ⟨(), s, gluedTime k t, (proj_cutStrand k _ t).symm⟩
  · rintro (⟨k, -⟩ | ⟨-, s, t, rfl⟩)
    · exact k.elim
    · obtain ⟨k, t', ht⟩ : ∃ k t', gluedTime k t' = t := by
        by_cases h : (t : ℝ) ≤ 1 / 2
        · refine ⟨false, ⟨2 * t, by linarith [t.2.1], by linarith⟩, Subtype.ext ?_⟩
          show (2 * (t : ℝ) + 0) / 2 = t
          ring
        · refine ⟨true, ⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩, Subtype.ext ?_⟩
          show (2 * (t : ℝ) - 1 + 1) / 2 = t
          ring
      exact ⟨_, Or.inr ⟨k, s, t', rfl⟩, (proj_cutStrand k _ t').trans (by rw [ht]; rfl)⟩

/-- Without `tilt` the projection takes the two ends on the seam to one point. -/
theorem proj_new : proj.prodMap (.id _) ((cutStrand false).arc false (mid, 1, mid)) =
    proj.prodMap (.id _) ((cutStrand false).arc true (mid, 0, mid)) := by
  rw [proj_cutStrand, proj_cutStrand]
  congr 3
  exact Subtype.ext (by simp [gluedTime])

/-- With `tilt` the two ends on the seam lie at different heights. -/
theorem proj_new_ne : proj.prodMap (.id _) ((cutStrand true).arc false (mid, 1, mid)) ≠
    proj.prodMap (.id _) ((cutStrand true).arc true (mid, 0, mid)) := fun h => by
  have h : soloZ true (mid, 1, mid) = soloZ true (mid, 0, mid) :=
    congrArg (fun x : Square × Icc (-1 : ℝ) 1 => (x.2 : ℝ)) h
  norm_num [soloZ] at h

/-- The vertical strand with the state `i` at its lower end and `j` at its upper end. -/
def statedStrand (tilt : Bool) (i j : ℤˣ) : bigon.StatedTangle := ⟨strand tilt, fun _ e => cond e j i⟩

/-- An end of the stated strand has its own state and no other. -/
theorem hasState_statedStrand (tilt : Bool) (i j v : ℤˣ) (e : Bool) :
    (statedStrand tilt i j).HasState ((strand tilt).arc () (mid, cond e 1 0, mid)) v ↔
      v = cond e j i := by
  constructor
  · rintro ⟨a, e', s, h, rfl⟩
    have h := congrArg (fun p : Unit × (I × I × I) => p.2.2.1)
      (solo_injective tilt false (a₁ := ((), _)) (a₂ := ((), _)) h)
    obtain rfl : e' = e := by
      cases e' <;> cases e <;> first | rfl | exact absurd h (by simp)
    rfl
  · rintro rfl
    have hb : FramedLink.band mid = mid := Subtype.ext (by
      show (1 + 2 * (1 / 2 : ℝ)) / 4 = 1 / 2
      norm_num)
    exact ⟨(), e, mid, by rw [hb]; rfl, rfl⟩

/-- The state of the two strands with `i` at the start of the first one, `j` at the finish of the
second one, and `k` at both ends on the seam. -/
def cutState (i j k : ℤˣ) : (cutStrand false).κ → Bool → ℤˣ :=
  fun (a e : Bool) => cond a (cond e j k) (cond e k i)

theorem cutState_injective (i j : ℤˣ) : Function.Injective (cutState i j) := fun _ _ h =>
  congrFun (congrFun h (false : Bool)) true

end GluedBigons
