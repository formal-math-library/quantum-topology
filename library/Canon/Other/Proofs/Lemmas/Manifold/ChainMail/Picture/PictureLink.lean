import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.PictureUnion

/-!
# The picture of the rings is a link

The legs, the arches, the meridians and the arcs of the blocks are smooth, overlap where they
meet, and are run in the directions of the word: a strand along its leg as its side says, a
meridian against its angle.

## Main results

* `Canon.ChainMail.exists_pictureLink`: there is a link that is the picture of the rings.
-/

open Set Real Filter
open scoped Topology ContDiff

noncomputable section

namespace Canon.ChainMail

attribute [local instance high] instBEqOfDecidableEq

theorem injective_blockArcEdge (b : Bool) : Function.Injective (blockArcEdge b) := by
  cases b <;> decide

/-- The arcs of the rings of two edges of a tetrahedron are apart. -/
theorem blockRing_eq_of_mem {i j i' j' : Fin 4} (h : i < j) (h' : i' < j') {w : Fin 4 → ℝ}
    (hw : w ∈ blockRing i j) (hw' : w ∈ blockRing i' j') : i = i' ∧ j = j' := by
  obtain ⟨-, e, hle, -⟩ := hw
  obtain ⟨-, e', hle', -⟩ := hw'
  rcases eq_or_ne i i' with rfl | hi
  · rcases eq_or_ne j' j with rfl | hj
    · exact ⟨rfl, rfl⟩
    · linarith [hle j' h'.ne' hj, hle' j h.ne' hj.symm]
  rcases eq_or_ne i j' with rfl | hi'
  · rcases eq_or_ne i' j with rfl | hj
    · exact absurd h h'.not_gt
    · linarith [hle i' hi.symm hj, hle' j (Ne.symm hj) h.ne']
  rcases eq_or_ne i' j with rfl | hj
  · linarith [hle j' hi'.symm h'.ne', hle' i hi hi']
  · linarith [hle i' hi.symm hj, hle' i hi hi']

variable {V : Type} [DecidableEq V] [Fintype V] (T : OrientedSingularManifold V)

/-- The arcs of the picture. -/
private abbrev ArcIndex :=
  ((T.Simplex 2 × Bool) × Fin 3) ⊕ (T.Simplex 2 × Fin 3) ⊕ T.Simplex 2 ⊕ (T.Simplex 3 × Fin 6)

private def arcCurve : ArcIndex T → ℝ → EuclideanSpace ℝ (Fin 3) :=
  Sum.elim (fun p => legStrand strandDisc (blockRow T) (capRow T) p.1 p.2)
    (Sum.elim (fun p => archStrand strandDisc (capRow T) (p.1, true) p.2)
      (Sum.elim (fun c => pairMeridian (capRow T) ((capRow T).idxOf (c, true)))
        fun p => placedArc T p.1 p.2))

private def arcDomain : ArcIndex T → Set ℝ :=
  Sum.elim (fun p => legInterval (blockRow T) (capRow T) p.1 p.2)
    (Sum.elim (fun _ => Ioo (-(3 / 2)) (3 / 2))
      (Sum.elim (fun _ => univ) fun _ => Ioo (3 / 16) (13 / 16)))

private def arcDir : ArcIndex T → Bool :=
  Sum.elim (fun p => strandForward p.1.2 p.2)
    (Sum.elim (fun p => strandForward true p.2)
      (Sum.elim (fun _ => false) fun p => arcForward (isPositive T p.1) p.2))

/-- Compact parts of the arcs that cover the picture. -/
private def arcCore : ArcIndex T → Set ℝ :=
  Sum.elim (fun p => Icc (legHeight (holeOf (blockRow T) p.1) (17 / 16) (strandDisc p.2).1)
      (archHeight (capRow T) - archRadius ((capRow T).idxOf p.1) (strandDisc p.2).1 - 1))
    (Sum.elim (fun _ => Icc (-(5 / 4)) (5 / 4))
      (Sum.elim (fun _ => Icc 0 (2 * π)) fun _ => Icc (7 / 32) (25 / 32)))

/-- A point of an arc that is on a leg, where the arc continues the leg in its direction. -/
private def OnLeg (a : ArcIndex T) (v : ℝ) : Prop :=
  ∃ (x : T.Simplex 2 × Bool) (m : Fin 3) (h c : ℝ), h ∈ legInterval (blockRow T) (capRow T) x m ∧
    0 < dirSign (strandForward x.2 m) * c * dirSign (arcDir T a) ∧
    ∀ᶠ w in 𝓝 v, arcCurve T a w = legStrand strandDisc (blockRow T) (capRow T) x m (h + c * (w - v))

/-- The places that no leg reaches: the middle of an arch, a meridian and the middle of an arc of a
block. -/
private def IsMiddle : ArcIndex T → ℝ → Prop :=
  Sum.elim (fun _ _ => False)
    (Sum.elim (fun _ v => |v| ≤ 1)
      (Sum.elim (fun _ _ => True) fun _ v => v ∈ Icc (1 / 4 : ℝ) (3 / 4)))

variable {T}

private theorem onLeg_arch (c : T.Simplex 2) (m : Fin 3) {v : ℝ} (h1 : 1 < |v|)
    (h2 : |v| < 3 / 2) :
    OnLeg T (.inr (.inl (c, m))) v := by
  obtain ⟨hx, hy⟩ := idxOf_capRow c
  set x : T.Simplex 2 × Bool := (c, true)
  set r := archRadius ((capRow T).idxOf x) (strandDisc m).1 with hr
  obtain ⟨r0, r1⟩ := archRadius_mem ((capRow T).idxOf x) (abs_strandDisc_fst_le m)
  rw [← hr] at r0 r1
  have eH : archHeight (capRow T) = stepStart (capRow T).length + 16 := rfl
  have h25 := twentyFive_le_stepStart (capRow T).length
  have hev : ∀ᶠ w in 𝓝 v, |w| < 3 / 2 ∧ 1 < |w| :=
    (continuous_abs.continuousAt.eventually (eventually_lt_nhds h2)).and
      (continuous_abs.continuousAt.eventually (eventually_gt_nhds h1))
  have low : ∀ w : ℝ, |w| < 3 / 2 → stepStart (capRow T).length ≤
      archHeight (capRow T) - r * |w| := fun w hw => by
    nlinarith
  obtain ⟨lx, lx'⟩ := legHeight_one_mem (holeOf (blockRow T) x) (abs_strandDisc_fst_le m)
  have hhigh : r < r * |v| := lt_mul_of_one_lt_right (by linarith) h1
  have hlow := low v h2
  have branch := fun w hw => archStrand_eq_legStrand (blockRow_perm_capRow T) hx hy m (t := w)
    (low w hw)
  rcases le_or_gt v 0 with hv | hv
  · rw [abs_of_nonpos hv] at h1 hhigh hlow
    refine ⟨x, m, archHeight (capRow T) + r * v, r, ⟨by linarith, ?_⟩, ?_, ?_⟩
    · show _ < archHeight (capRow T) - r
      linarith
    · show 0 < dirSign (strandForward true m) * r * dirSign (strandForward true m)
      rw [mul_comm (dirSign _) r, mul_assoc, dirSign_mul_self]
      linarith
    · filter_upwards [hev, eventually_lt_nhds (show v < 0 by linarith)] with w hw hw0
      show archStrand strandDisc (capRow T) x m w = _
      rw [(branch w hw.1).1 (by linarith [abs_of_neg hw0, hw.2]), ← hr]
      congr 1
      ring
  · rw [abs_of_pos hv] at h1 hhigh hlow
    obtain ⟨ly, ly'⟩ := legHeight_one_mem (holeOf (blockRow T) ((c, false) : T.Simplex 2 × Bool))
      (abs_strandDisc_fst_le m.rev)
    refine ⟨(c, false), m.rev, archHeight (capRow T) - r * v, -r, ⟨by linarith, ?_⟩, ?_, ?_⟩
    · have hry : archRadius ((capRow T).idxOf ((c, false) : T.Simplex 2 × Bool))
          (strandDisc m.rev).1 = r := by
        rw [(strandDisc_rev m).1, hr, archRadius, archRadius, if_neg (by omega), if_pos hx,
          sub_eq_add_neg]
      rw [hry]
      linarith
    · show 0 < dirSign (strandForward false m.rev) * -r * dirSign (strandForward true m)
      have := strandForward_rev m.rev
      rw [Fin.rev_rev] at this
      rw [this, dirSign_not]
      nlinarith [dirSign_mul_self (strandForward false m.rev)]
    · filter_upwards [hev, eventually_gt_nhds hv] with w hw hw0
      show archStrand strandDisc (capRow T) x m w = _
      rw [(branch w hw.1).2 (by linarith [abs_of_pos hw0, hw.2]), ← hr]
      congr 1
      ring

/-- The height on a straight leg is affine and rising. -/
private theorem exists_legHeight_affine (k : Fin 4) (u : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ s s', legHeight k s' u = legHeight k s u + a * (s' - s) := by
  refine ⟨![2, 4, 4, 2] k, by fin_cases k <;> norm_num, fun s s' => ?_⟩
  fin_cases k <;> simp [legHeight] <;> ring

private theorem onLeg_placedArc (t : T.Simplex 3) (n : Fin 6) {v : ℝ}
    (hv : v ∈ Ioo (3 / 16 : ℝ) (1 / 4) ∨ v ∈ Ioo (3 / 4 : ℝ) (13 / 16)) :
    OnLeg T (.inr (.inr (.inr (t, n)))) v := by
  obtain ⟨e₁, e₂⟩ := arcForward_ends (isPositive T t) n
  rcases hv with hv | hv
  · obtain ⟨a, ha, hA⟩ :=
      exists_legHeight_affine (blockArcEnds n).1.1 (strandDisc (blockArcEnds n).1.2).1
    refine ⟨holeSide T t (blockArcEnds n).1.1, (blockArcEnds n).1.2, _, -(4 * a),
      legHeight_mem_legInterval t _ _ (s := 2 - 4 * v) (by linarith [hv.2]) (by linarith [hv.1]),
      ?_, ?_⟩
    · rw [holeSide_eq]
      show 0 < dirSign (strandForward _ _) * _ * dirSign (arcForward _ _)
      rw [e₁, dirSign_not]
      nlinarith [dirSign_mul_self (arcForward (isPositive T t) n)]
    · filter_upwards [Ioo_mem_nhds hv.1 hv.2] with w hw
      show placedArc T t n w = _
      rw [placedArc_left t n (by linarith [hw.1]) hw.2.le, hA (2 - 4 * v) (2 - 4 * w)]
      congr 1
      ring
  · obtain ⟨a, ha, hA⟩ :=
      exists_legHeight_affine (blockArcEnds n).2.1 (strandDisc (blockArcEnds n).2.2).1
    refine ⟨holeSide T t (blockArcEnds n).2.1, (blockArcEnds n).2.2, _, 4 * a,
      legHeight_mem_legInterval t _ _ (s := 4 * v - 2) (by linarith [hv.1]) (by linarith [hv.2]),
      ?_, ?_⟩
    · rw [holeSide_eq]
      show 0 < dirSign (strandForward _ _) * _ * dirSign (arcForward _ _)
      rw [e₂]
      nlinarith [dirSign_mul_self (arcForward (isPositive T t) n)]
    · filter_upwards [Ioo_mem_nhds hv.1 hv.2] with w hw
      show placedArc T t n w = _
      rw [placedArc_right t n hw.1.le (by linarith [hw.2]), hA (4 * v - 2) (4 * w - 2)]
      congr 1
      ring

private theorem onLeg_or_isMiddle {a : ArcIndex T} {v : ℝ} (hv : v ∈ arcDomain T a) :
    OnLeg T a v ∨ IsMiddle T a v := by
  obtain ⟨x, m⟩ | ⟨c, m⟩ | c | ⟨t, n⟩ := a
  · refine .inl ⟨x, m, v, 1, hv, ?_, .of_forall fun w => ?_⟩
    · show 0 < dirSign (strandForward x.2 m) * 1 * dirSign (strandForward x.2 m)
      rw [mul_one, dirSign_mul_self]
      exact one_pos
    · rw [one_mul, add_sub_cancel]
      rfl
  · rcases le_or_gt |v| 1 with h | h
    · exact .inr h
    · exact .inl (onLeg_arch c m h (abs_lt.2 hv))
  · exact .inr trivial
  · rcases lt_or_ge v (1 / 4) with h | h
    · exact .inl (onLeg_placedArc t n (.inl ⟨hv.1, h⟩))
    rcases le_or_gt v (3 / 4) with h' | h'
    · exact .inr ⟨h, h'⟩
    · exact .inl (onLeg_placedArc t n (.inr ⟨h', hv.2⟩))

variable [Nontrivial V]

private theorem leg_ne_middle {x : T.Simplex 2 × Bool} {m : Fin 3} {h : ℝ}
    (hh : h ∈ legInterval (blockRow T) (capRow T) x m) {a : ArcIndex T} {v : ℝ}
    (ha : IsMiddle T a v) :
    legStrand strandDisc (blockRow T) (capRow T) x m h ≠ arcCurve T a v := by
  have hp := blockRow_perm_capRow T
  obtain ⟨y, k⟩ | ⟨c, k⟩ | c | ⟨t, n⟩ := a
  · exact ha.elim
  · obtain ⟨c', b⟩ := x
    obtain ⟨e0, e1⟩ := idxOf_capRow c'
    have z0 := (idxOf_capRow c).1
    have hm := mem_capRow ((c, true) : T.Simplex 2 × Bool)
    exact legStrand_ne_archStrand hp (y := ((c', true) : T.Simplex 2 × Bool))
      (y' := (c', false)) e0 (by cases b <;> simp) e1 hh ha _ hm z0
  · exact legStrand_ne_pairMeridian hp capRow_nodup (mem_blockRow x) (mem_blockRow _) hh
  · exact legStrand_ne_core (pos := tetPlace T) hh.1 t
      (isModelPoint_coreArc t n ⟨by linarith [ha.1], by linarith [ha.2]⟩)
      (coreArc_mem_coreRegion _ _ ha)

omit [Nontrivial V] in
private theorem overlap_self {a : ArcIndex T} (v : ℝ) :
    Link.Overlap (runCurve (arcCurve T a) (arcDir T a)) (runCurve (arcCurve T a) (arcDir T a))
      (dirSign (arcDir T a) * v) (dirSign (arcDir T a) * v) :=
  Link.Overlap.refl _ _

private theorem overlap_middle {a b : ArcIndex T} {v w : ℝ} (ha : IsMiddle T a v)
    (hb : IsMiddle T b w) (e : arcCurve T a v = arcCurve T b w) :
    Link.Overlap (runCurve (arcCurve T a) (arcDir T a)) (runCurve (arcCurve T b) (arcDir T b))
      (dirSign (arcDir T a) * v) (dirSign (arcDir T b) * w) := by
  obtain ⟨y, k⟩ | ⟨c, k⟩ | c | ⟨t, n⟩ := a
  · exact ha.elim
  all_goals obtain ⟨y', k'⟩ | ⟨c', k'⟩ | c' | ⟨t', n'⟩ := b
  all_goals first | exact hb.elim | skip
  · have hx2 := (idxOf_capRow c).1
    have hm := mem_capRow ((c, true) : T.Simplex 2 × Bool)
    obtain ⟨ec, rfl, rfl⟩ := archStrand_inj hm hx2 (idxOf_capRow c').1 e
    obtain rfl : c = c' := congrArg Prod.fst ec
    exact overlap_self _
  · exact absurd e (archStrand_ne_pairMeridian _ _ _ ha _)
  · exact absurd e (archStrand_ne_core (pos := tetPlace T) _ _ ha t'
      (isModelPoint_coreArc t' n' ⟨by linarith [hb.1], by linarith [hb.2]⟩))
  · exact absurd e.symm (archStrand_ne_pairMeridian _ _ _ hb _)
  · obtain ⟨ec, k, hk⟩ := pairMeridian_inj e
    obtain rfl : c = c' := congrArg Prod.fst ((List.idxOf_inj (mem_capRow _)).1 ec)
    refine overlap_runCurve (c := 1) (by rw [mul_one, dirSign_mul_self]; exact one_pos)
      (.of_forall fun u => ?_)
    show pairMeridian _ _ u = pairMeridian _ _ _
    rw [one_mul, hk, show u = v + (u - (v + k * (2 * π))) + k * (2 * π) by ring,
      (pairMeridian_periodic _).int_mul k]
    congr 1
    ring
  · exact absurd e (pairMeridian_ne_core (pos := tetPlace T) _ _ t'
      (isModelPoint_coreArc t' n' ⟨by linarith [hb.1], by linarith [hb.2]⟩))
  · exact absurd e.symm (archStrand_ne_core (pos := tetPlace T) _ _ hb t
      (isModelPoint_coreArc t n ⟨by linarith [ha.1], by linarith [ha.2]⟩))
  · exact absurd e.symm (pairMeridian_ne_core (pos := tetPlace T) _ _ t
      (isModelPoint_coreArc t n ⟨by linarith [ha.1], by linarith [ha.2]⟩))
  · have hv : v ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hw : w ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    obtain ⟨rfl, eq⟩ := core_inj (pos := tetPlace T) tetPlace_injective
      (isModelPoint_coreArc t n hv) (isModelPoint_coreArc t' n' hw) e
    obtain ⟨p, hp, e₁⟩ := (coreArc_image_Icc (isPositive T t) n).subset ⟨v, hv, rfl⟩
    obtain ⟨q, hq, e₂⟩ := (coreArc_image_Icc (isPositive T t) n').subset ⟨w, hw, rfl⟩
    obtain rfl : p = q := blockMap_injOn _ hp.1 hq.1 (e₁.trans (eq.trans e₂.symm))
    obtain ⟨h₁, h₂⟩ := blockRing_eq_of_mem (blockArcEdge_lt _ n) (blockArcEdge_lt _ n') hp hq
    obtain rfl : n = n' := injective_blockArcEdge _ (Prod.ext h₁ h₂)
    obtain rfl : v = w := coreArc_shadow_injective (isPositive T t) n
      (congrArg (fun q : EuclideanSpace ℝ (Fin 3) => (q 0, q 1)) eq)
    exact overlap_self _

private theorem overlap_arcs {a b : ArcIndex T} {v w : ℝ} (hv : v ∈ arcDomain T a)
    (hw : w ∈ arcDomain T b) (e : arcCurve T a v = arcCurve T b w) :
    Link.Overlap (runCurve (arcCurve T a) (arcDir T a)) (runCurve (arcCurve T b) (arcDir T b))
      (dirSign (arcDir T a) * v) (dirSign (arcDir T b) * w) := by
  have leg : ∀ {a : ArcIndex T} {v : ℝ} {x m h c}, 0 < dirSign (strandForward x.2 m) * c *
        dirSign (arcDir T a) →
      (∀ᶠ w in 𝓝 v, arcCurve T a w = legStrand strandDisc (blockRow T) (capRow T) x m
          (h + c * (w - v))) →
      Link.Overlap (runCurve (legStrand strandDisc (blockRow T) (capRow T) x m)
          (strandForward x.2 m))
        (runCurve (arcCurve T a) (arcDir T a)) (dirSign (strandForward x.2 m) * h)
        (dirSign (arcDir T a) * v) := fun hc hev => overlap_runCurve hc hev
  rcases onLeg_or_isMiddle hv with ⟨x, m, h, c, hh, hc, hev⟩ | ha <;>
    rcases onLeg_or_isMiddle hw with ⟨x', m', h', c', hh', hc', hev'⟩ | hb
  · have e₁ := hev.self_of_nhds
    have e₂ := hev'.self_of_nhds
    simp only [sub_self, mul_zero, add_zero] at e₁ e₂
    obtain ⟨rfl, rfl, rfl⟩ := legStrand_inj (blockRow_perm_capRow T) capRow_nodup (mem_blockRow x)
      (mem_blockRow x') (legInterval_bounds hh).1.le (e₁.symm.trans (e.trans e₂))
    exact (leg hc hev).symm.trans (leg hc' hev')
  · have e₁ := hev.self_of_nhds
    simp only [sub_self, mul_zero, add_zero] at e₁
    exact absurd (e₁.symm.trans e) (leg_ne_middle hh hb)
  · have e₂ := hev'.self_of_nhds
    simp only [sub_self, mul_zero, add_zero] at e₂
    exact absurd (e₂.symm.trans e.symm) (leg_ne_middle hh' ha)
  · exact overlap_middle ha hb e

omit [Nontrivial V] in
private theorem arcCore_subset (a : ArcIndex T) : arcCore T a ⊆ arcDomain T a := by
  obtain ⟨x, m⟩ | ⟨c, m⟩ | c | ⟨t, n⟩ := a
  · obtain ⟨a, ha, hA⟩ := exists_legHeight_affine (holeOf (blockRow T) x) (strandDisc m).1
    refine Icc_subset_Ioo ?_ ?_
    · rw [hA 1 (17 / 16)]
      linarith
    · linarith
  · exact Icc_subset_Ioo (by norm_num) (by norm_num)
  · exact subset_univ _
  · exact Icc_subset_Ioo (by norm_num) (by norm_num)

omit [Nontrivial V] in
private theorem legHeight_mem_arcCore (t : T.Simplex 3) (k : Fin 4) (m : Fin 3) {s : ℝ}
    (h₁ : 17 / 16 ≤ s) (h₂ : s ≤ 2) :
    legHeight k s (strandDisc m).1 ∈ arcCore T (.inl (holeSide T t k, m)) := by
  show _ ∈ Icc _ _
  rw [(blockMiddle_leg (idxOf_holeSide (T := T)) t k).2]
  have := abs_le.1 (abs_strandDisc_le m).1
  have hr := (archRadius_mem ((capRow T).idxOf (holeSide T t k)) (abs_strandDisc_fst_le m)).2
  generalize archRadius _ _ = r at hr ⊢
  have := twentyFive_le_stepStart (capRow T).length
  constructor <;> fin_cases k <;> simp [legHeight, archHeight] <;> linarith

omit [Nontrivial V] in
private theorem arc_subset_cores (a : ArcIndex T) :
    arcCurve T a '' arcDomain T a ⊆ ⋃ b, arcCurve T b '' arcCore T b := by
  have h25 := twentyFive_le_stepStart (capRow T).length
  have eH : archHeight (capRow T) = stepStart (capRow T).length + 16 := rfl
  rintro _ ⟨v, hv, rfl⟩
  refine mem_iUnion.2 ?_
  obtain ⟨⟨c, b⟩, m⟩ | ⟨c, m⟩ | c | ⟨t, n⟩ := a
  · rcases lt_or_ge v
      (legHeight (holeOf (blockRow T) (c, b)) (17 / 16) (strandDisc m).1) with hlo | hlo
    · obtain ⟨t, k, hx⟩ := exists_holeSide_eq (c, b) (mem_blockRow (c, b))
      have hk := (blockMiddle_leg (idxOf_holeSide (T := T)) t k).2
      rw [hx] at hk
      obtain ⟨a, ha, hA⟩ := exists_legHeight_affine k (strandDisc m).1
      have hv1 : legHeight k 1 (strandDisc m).1 < v := hk ▸ hv.1
      rw [hk, hA 1 (17 / 16)] at hlo
      obtain ⟨s, hs⟩ : ∃ s, s = 1 + (v - legHeight k 1 (strandDisc m).1) / a := ⟨_, rfl⟩
      have es : legHeight k s (strandDisc m).1 = v := by
        rw [hA 1 s, hs, add_sub_cancel_left, mul_div_cancel₀ _ ha.ne', add_sub_cancel]
      have hs1 : 1 ≤ s := hs ▸ le_add_of_nonneg_right (div_nonneg (by linarith) ha.le)
      have hs2 : s ≤ 17 / 16 := by
        have : (v - legHeight k 1 (strandDisc m).1) / a ≤ 1 / 16 := by
          rw [div_le_iff₀ ha]
          linarith
        linarith
      show ∃ i, legStrand strandDisc (blockRow T) (capRow T) (c, b) m v ∈ _
      obtain ⟨n, hn | hn, -⟩ := existsUnique_blockArcEnds k m
      · refine ⟨.inr (.inr (.inr (t, n))), (2 - s) / 4, ⟨by linarith, by linarith⟩, ?_⟩
        show placedArc T t n _ = _
        rw [placedArc_left t n (by linarith) (by linarith), hn,
          show 2 - 4 * ((2 - s) / 4) = s by ring, es, hx]
      · refine ⟨.inr (.inr (.inr (t, n))), (2 + s) / 4, ⟨by linarith, by linarith⟩, ?_⟩
        show placedArc T t n _ = _
        rw [placedArc_right t n (by linarith) (by linarith), hn,
          show 4 * ((2 + s) / 4) - 2 = s by ring, es, hx]
    rcases le_or_gt v
      (archHeight (capRow T) - archRadius ((capRow T).idxOf (c, b)) (strandDisc m).1 - 1)
      with hhi | hhi
    · exact ⟨.inl ((c, b), m), v, ⟨hlo, hhi⟩, rfl⟩
    obtain ⟨hx, hy⟩ := idxOf_capRow c
    obtain ⟨r0, r1⟩ := archRadius_mem ((capRow T).idxOf (c, b)) (abs_strandDisc_fst_le m)
    have hlow : stepStart (capRow T).length ≤ v := by linarith
    show ∃ i, legStrand strandDisc (blockRow T) (capRow T) (c, b) m v ∈ _
    rw [legStrand_eq_archStrand isStrandPlacement_strandDisc (blockRow_perm_capRow T) _ m hlow
        hv.2.le]
    set r := archRadius ((capRow T).idxOf (c, b)) (strandDisc m).1 with hr
    have ht : (archHeight (capRow T) - v) / r ∈ Icc (1 : ℝ) (5 / 4) := by
      have := hv.2
      constructor
      · rw [one_le_div (by linarith)]; linarith
      · rw [div_le_iff₀ (by linarith)]; linarith
    cases b
    · refine ⟨.inr (.inl (c, m.rev)), (archHeight (capRow T) - v) / r,
        ⟨by linarith [ht.1], ht.2⟩, ?_⟩
      show archStrand strandDisc (capRow T) (c, true) m.rev _ = _
      have hy2 : (capRow T).idxOf ((c, false) : T.Simplex 2 × Bool) % 2 ≠ 0 := by omega
      rw [if_neg hy2, one_mul, ← archStrand_mirror isStrandPlacement_strandDisc hx hy m.rev,
          Fin.rev_rev]
    · refine ⟨.inr (.inl (c, m)), -1 * ((archHeight (capRow T) - v) / r),
        ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      show archStrand strandDisc (capRow T) (c, true) m _ = _
      rw [if_pos hx]
  · rcases le_or_gt |v| (5 / 4) with h | h
    · exact ⟨.inr (.inl (c, m)), v, abs_le.1 h, rfl⟩
    obtain ⟨hx, hy⟩ := idxOf_capRow c
    set r := archRadius ((capRow T).idxOf ((c, true) : T.Simplex 2 × Bool)) (strandDisc m).1
      with hr
    obtain ⟨r0, r1⟩ := archRadius_mem ((capRow T).idxOf ((c, true) : T.Simplex 2 × Bool))
      (abs_strandDisc_fst_le m)
    rw [← hr] at r0 r1
    have hv' : |v| < 3 / 2 := abs_lt.2 hv
    have h₁ : r * (5 / 4) ≤ r * |v| := mul_le_mul_of_nonneg_left h.le (by linarith)
    have h₂ : r * |v| ≤ r * (3 / 2) := mul_le_mul_of_nonneg_left hv'.le (by linarith)
    have hlow : stepStart (capRow T).length ≤ archHeight (capRow T) - r * |v| := by linarith
    have branch := archStrand_eq_legStrand (blockRow_perm_capRow T) hx hy m (t := v) hlow
    have top : ∀ x : T.Simplex 2 × Bool, ∀ k : Fin 3,
        legHeight (holeOf (blockRow T) x) (17 / 16) (strandDisc k).1 ≤ 5 := fun x k => by
      have := abs_le.1 (abs_strandDisc_le k).1
      generalize holeOf (blockRow T) x = j
      fin_cases j <;> simp [legHeight] <;> linarith
    show ∃ i, archStrand strandDisc (capRow T) (c, true) m v ∈ _
    rcases le_or_gt v 0 with hneg | hpos
    · rw [abs_of_nonpos hneg] at h hlow h₁ h₂
      refine ⟨.inl ((c, true), m), _, ⟨?_, ?_⟩, ((branch.1 (by linarith))).symm⟩
      · linarith [top (c, true) m]
      · show _ ≤ archHeight (capRow T) - r - 1
        linarith
    · rw [abs_of_pos hpos] at h hlow h₁ h₂
      refine ⟨.inl ((c, false), m.rev), _, ⟨?_, ?_⟩, ((branch.2 (by linarith))).symm⟩
      · linarith [top (c, false) m.rev]
      · have hry : archRadius ((capRow T).idxOf ((c, false) : T.Simplex 2 × Bool))
            (strandDisc m.rev).1 = r := by
          rw [(strandDisc_rev m).1, hr, archRadius, archRadius, if_neg (by omega), if_pos hx,
            sub_eq_add_neg]
        show _ ≤ archHeight (capRow T) - archRadius _ _ - 1
        rw [hry]
        linarith
  · obtain ⟨u, hu, e⟩ := (pairMeridian_periodic (L' := capRow T)
      ((capRow T).idxOf (c, true))).exists_mem_Ico₀ two_pi_pos v
    exact ⟨.inr (.inr (.inl c)), u, Ico_subset_Icc_self hu, e.symm⟩
  · obtain ⟨v0, v1⟩ := hv
    rcases le_or_gt (7 / 32) v with h | h
    · rcases le_or_gt v (25 / 32) with h' | h'
      · exact ⟨.inr (.inr (.inr (t, n))), v, ⟨h, h'⟩, rfl⟩
      show ∃ i, placedArc T t n v ∈ _
      rw [placedArc_right t n (by linarith) (by linarith)]
      refine ⟨.inl (_, _), _, ?_, rfl⟩
      exact legHeight_mem_arcCore t _ _ (by linarith) (by linarith)
    · show ∃ i, placedArc T t n v ∈ _
      rw [placedArc_left t n (by linarith) (by linarith)]
      refine ⟨.inl (_, _), _, ?_, rfl⟩
      exact legHeight_mem_arcCore t _ _ (by linarith) (by linarith)

/-- **The picture of the rings is a link that runs in the directions of the word.** -/
theorem exists_pictureLink : ∃ L, IsPictureLink T L := by
  have hcont : ∀ a, ContDiff ℝ ∞ (runCurve (arcCurve T a) (arcDir T a)) := fun a => by
    refine ContDiff.comp ?_ (contDiff_const.mul contDiff_id)
    obtain ⟨x, m⟩ | ⟨c, m⟩ | c | ⟨t, n⟩ := a
    exacts [contDiff_legStrand x m, contDiff_archStrand _ m, contDiff_pairMeridian _,
      contDiff_placedArc t n]
  have hne : ∀ a t, deriv (runCurve (arcCurve T a) (arcDir T a)) t ≠ 0 := fun a t => by
    rw [deriv_runCurve]
    refine smul_ne_zero (dirSign_ne_zero _) ?_
    obtain ⟨x, m⟩ | ⟨c, m⟩ | c | ⟨τ, n⟩ := a
    exacts [deriv_legStrand_ne_zero x m _, deriv_archStrand_ne_zero _ m _,
      deriv_pairMeridian_ne_zero _ _, deriv_placedArc_ne_zero τ n _]
  obtain ⟨L, hL, hrun⟩ := Link.exists_of_overlaps
    (γ := fun a => runCurve (arcCurve T a) (arcDir T a))
    (I := fun a => (dirSign (arcDir T a) * ·) ⁻¹' arcDomain T a)
    (K := fun a => (dirSign (arcDir T a) * ·) ⁻¹' arcCore T a)
    (fun a => by
      refine IsOpen.preimage (continuous_const_mul _) ?_
      obtain ⟨x, m⟩ | ⟨c, m⟩ | c | ⟨τ, n⟩ := a
      exacts [isOpen_Ioo, isOpen_Ioo, isOpen_univ, isOpen_Ioo])
    (fun a => (hcont a).contDiffOn) (fun a t _ => hne a t)
    (fun a => by
      refine (Homeomorph.mulLeft₀ _ (dirSign_ne_zero _)).isCompact_preimage.2 ?_
      obtain ⟨x, m⟩ | ⟨c, m⟩ | c | ⟨τ, n⟩ := a
      exacts [isCompact_Icc, isCompact_Icc, isCompact_Icc, isCompact_Icc])
    (fun a => preimage_mono (arcCore_subset a))
    (fun a => by simpa only [image_runCurve] using arc_subset_cores a)
    (fun a b s hs t ht e => by
      simpa only [← mul_assoc, dirSign_mul_self, one_mul] using overlap_arcs hs ht e)
  refine ⟨L, ?_, fun x m => runsAlong_of_runCurve (hrun (.inl (x, m))),
    fun c m => runsAlong_of_runCurve (hrun (.inr (.inl (c, m)))),
    fun c => runsAlong_of_runCurve (hrun (.inr (.inr (.inl c)))),
    fun t n => runsAlong_of_runCurve (hrun (.inr (.inr (.inr (t, n)))))⟩
  simp only [hL, image_runCurve, pictureRings_eq, iUnion_sum, iUnion_prod', arcCurve, arcDomain,
    Sum.elim_inl, Sum.elim_inr, image_univ, union_assoc]

end Canon.ChainMail

end
