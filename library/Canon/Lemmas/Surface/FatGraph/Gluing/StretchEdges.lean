/-
The stretched map carries an edge along the image of its dart.
-/
import Canon.Lemmas.Surface.FatGraph.BlowUpMap
import Canon.Lemmas.Surface.FatGraph.Gluing.StretchTails

/-!
# The images of edges

A straight segment along a rectangle at a regular height goes under the stretched map through
the rectangles under the strands of its dart, and where two of them meet their tethers differ by
the junction.  So the pushed edge and the image of the dart with its junctions differ by the
pushed tethers of the two ends.

These are auxiliary results for the proof of the classification of mapping classes.

* `Surface.FatGraph.FatMap.Folding.Identification.sameClass_edge_tailPath`.
-/

noncomputable section

open Set unitInterval
open scoped Topology Classical

namespace Surface

namespace FatGraph

namespace FatMap

theorem isRev_strandRev {G H : FatGraph} (g : FatMap G H) (s : g.Strands) :
    s.IsRev (g.strandRev s) := by
  refine ⟨rfl, ?_⟩
  have := s.2.2
  simp only [strandRev]
  omega

variable {G : FatGraph} {g : FatMap G G}

/-- The walk of the strands of a dart up to one of them, between the roots. -/
theorem isWalk_innerWord_strandRev (s : g.Strands) :
    G.blowUp.IsWalk (.inl (g.first s.1).over) (g.innerWord s.1 (s.2 + 1))
      (.inl (g.strandRev s).over) := by
  rw [g.over_strandRev]
  exact g.isWalk_innerWord _ s.2.2

theorem isWalk_innerWord_length (d : G.Dart) :
    G.blowUp.IsWalk (.inl (g.first d).over) (g.innerWord d (g.word d).length)
      (.inl (g.first (G.τ d)).over) := by
  have hlen := List.length_pos_of_ne_nil (g.word_ne_nil d)
  have h := isWalk_innerWord_strandRev (g := g)
    ⟨d, ⟨(g.word d).length - 1, Nat.sub_lt hlen one_pos⟩⟩
  rw [show g.strandRev ⟨d, ⟨(g.word d).length - 1, Nat.sub_lt hlen one_pos⟩⟩ = g.first (G.τ d) from
    strand_ext rfl (by simp [strandRev, first])] at h
  simp only at h
  rwa [show (g.word d).length - 1 + 1 = (g.word d).length by omega] at h

namespace Folding

open Rectangles

variable {R : g.Folding}

variable (R) in
/-- Where the strand at place `k` starts along a rectangle. -/
def cut (d : G.Dart) (k : ℕ) : ℝ :=
  (((g.word d).take k).map R.len).sum / R.r

theorem cut_zero (d : G.Dart) : R.cut d 0 = 0 := by simp [cut]

theorem cut_length (d : G.Dart) : R.cut d (g.word d).length = R.len d := by
  rw [cut, List.take_length, show (((g.word d).map R.len).sum) = g.stretch R.len d from rfl,
    R.stretch_len, mul_div_cancel_left₀ _ R.r_pos.ne']

theorem cut_eq (s : g.Strands) : R.cut s.1 s.2 = g.before R.len s / R.r :=
  rfl

theorem cut_succ (s : g.Strands) :
    R.cut s.1 (s.2 + 1) = (g.before R.len s + R.len s.over) / R.r := by
  rw [cut, List.take_succ_eq_append_getElem s.2.2, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]
  rfl

theorem cut_mem {d : G.Dart} {k : ℕ} (hk : k ≤ (g.word d).length) :
    R.cut d k ∈ Icc 0 (R.len d) := by
  rcases hk.eq_or_lt with rfl | hk
  · rw [cut_length]
    exact ⟨(R.len_pos d).le, le_rfl⟩
  · rw [cut_eq (R := R) ⟨d, ⟨k, hk⟩⟩]
    refine ⟨div_nonneg (R.before_nonneg _) R.r_pos.le, ?_⟩
    rw [div_le_iff₀ R.r_pos, mul_comm]
    have := R.before_add_len_le_mul (⟨d, ⟨k, hk⟩⟩ : g.Strands)
    exact le_trans (le_add_of_nonneg_right (R.len_pos _).le) this

variable (R) in
theorem injOn_ends (d : G.Dart) (y : ℝ) : InjOn Prod.fst
    ({(0, y), (R.len d, R.wid d - (R.wid d - y))} : Set (ℝ × ℝ)) := by
  rintro u (rfl | rfl) v (rfl | rfl) h
  exacts [rfl, absurd h (R.len_pos d).ne, absurd h (R.len_pos d).ne', rfl]

variable {d : G.Dart} {y : ℝ} (ha : R.IsRegular (d, y))
  (hb : R.IsRegular (G.τ d, R.wid d - y))

/-- The point of the segment along a rectangle. -/
def linePoint {x : ℝ} (hx : x ∈ Icc 0 (R.len d)) :
    R.chamber d {(0, y), (R.len d, R.wid d - (R.wid d - y))} :=
  ⟨(x, y), by
    rcases hx.1.eq_or_lt with h | h0
    · exact .inr ⟨.inl (by rw [← h]), .inl ⟨h.symm, ha⟩⟩
    rcases hx.2.eq_or_lt with h | h1
    · refine .inr ⟨.inr ?_, .inr ⟨h, hb⟩⟩
      rw [h, sub_sub_cancel]
      rfl
    · exact .inl ⟨⟨h0, h1⟩, ha.1⟩⟩

namespace Identification

variable (J : R.Identification)

/-- The segment along a rectangle in the thickening. -/
def linePath {x x' : ℝ} (hx : x ∈ Icc 0 (R.len d)) (hx' : x' ∈ Icc 0 (R.len d)) :
    Path (J.map (R.chamberMap d _ (linePoint ha hb hx)))
      (J.map (R.chamberMap d _ (linePoint ha hb hx'))) :=
  ((R.chamberSegment (R.injOn_ends _ _) (linePoint ha hb hx) (linePoint ha hb hx')).map
    (R.chamberMap d _).continuous).map J.map.continuous

theorem linePath_trans {x x' x'' : ℝ} (hx : x ∈ Icc 0 (R.len d)) (hx' : x' ∈ Icc 0 (R.len d))
    (hx'' : x'' ∈ Icc 0 (R.len d)) :
    ((J.linePath ha hb hx hx').trans (J.linePath ha hb hx' hx'')).SameClass
      (J.linePath ha hb hx hx'') := by
  set S : Set (ℝ × ℝ) := {(0, y), (R.len d, R.wid d - (R.wid d - y))}
  let γ := R.chamberSegment (R.injOn_ends _ _) (linePoint ha hb hx) (linePoint ha hb hx')
  let δ := R.chamberSegment (R.injOn_ends _ _) (linePoint ha hb hx') (linePoint ha hb hx'')
  refine Path.SameClass.trans (Path.sameClass_of_forall
    (q := ((γ.trans δ).map (R.chamberMap d S).continuous).map J.map.continuous)
    fun t => trans_factor (fun z => J.map (R.chamberMap d S z)) (p := γ) (q := δ)
      (fun _ => rfl) (fun _ => rfl) t) ?_
  exact (R.sameClass_chamber d (R.injOn_ends _ _) (γ.trans δ)
    (R.chamberSegment (R.injOn_ends _ _) (linePoint ha hb hx) (linePoint ha hb hx''))
    (γ' := (γ.trans δ).map (R.chamberMap d S).continuous) (fun _ => rfl)
    (δ' := (R.chamberSegment _ _ _).map (R.chamberMap d S).continuous) fun _ => rfl).image
      (⟨J.map, J.map.continuous⟩ : C(↥(R.puncturesᶜ), G.blowUp.Thickening))

variable [T2Space G.blowUp.Thickening] [LocallyCompactSpace G.blowUp.Thickening]

/-- The image of the segment under one strand. -/
theorem sameClass_piece (s : g.Strands) (hs : s.1 = d)
    (ha' : R.IsRegular (R.strandPoint s y))
    (hb' : R.IsRegular (G.τ s.over, (R.strandPoint (g.strandRev s) (R.wid d - y)).2))
    (hx : R.cut d s.2 ∈ Icc 0 (R.len d)) (hx' : R.cut d (s.2 + 1) ∈ Icc 0 (R.len d)) :
    ((J.linePath ha hb hx hx').map J.push.continuous).SameClass
      (((J.tether ha').trans (edgePath s.over)).trans (J.tether hb').symm) := by
  subst hs
  have hr := R.r_pos
  set o := s.over
  set Y := (R.strandPoint s y).2 with hY
  set Y' := (R.strandPoint (g.strandRev s) (R.wid s.1 - y)).2 with hY'
  have hsum : R.wid o - Y' = Y := by
    have := R.widthBefore_rev (g.isRev_strandRev s)
    simp only [hY, hY', strandPoint, o, sub_div]
    linarith
  have hS : InjOn Prod.fst ({(0, Y), (R.len o, R.wid o - Y')} : Set (ℝ × ℝ)) := by
    rintro u (rfl | rfl) v (rfl | rfl) h
    exacts [rfl, absurd h (R.len_pos o).ne, absurd h (R.len_pos o).ne', rfl]
  let p : R.chamber o {(0, Y), (R.len o, R.wid o - Y')} :=
    ⟨(0, Y), .inr ⟨.inl rfl, .inl ⟨rfl, ha'⟩⟩⟩
  let q : R.chamber o {(0, Y), (R.len o, R.wid o - Y')} :=
    ⟨(R.len o, R.wid o - Y'), .inr ⟨.inr rfl, .inr ⟨rfl, by rwa [sub_sub_cancel]⟩⟩⟩
  let γ := R.chamberSegment hS p q
  refine Path.SameClass.trans (Path.sameClass_of_forall fun u => ?_)
    (J.sameClass_across (y := Y) ha' hb' (p := p) (q := q) rfl rfl γ)
  show J.push (J.map (R.chamberMap s.1 _ _)) = J.map (R.chamberMap o _ (γ u))
  rw [J.push_map]
  set γ₀ := R.chamberSegment (R.injOn_ends _ _) (linePoint ha hb hx) (linePoint ha hb hx')
  have e : (γ₀ u).1 = ((g.before R.len s + u * R.len o) / R.r, y) := by
    show (AffineMap.lineMap ((R.cut s.1 s.2, y) : ℝ × ℝ) (R.cut s.1 (s.2 + 1), y) (u : ℝ)) = _
    rw [cut_eq, cut_succ]
    simp only [AffineMap.lineMap_apply_module, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
      Prod.mk.injEq]
    constructor <;> ring
  refine congrArg J.map (Subtype.ext (R.stretch_spot (chamber_inRect (γ₀ u).2)
    ⟨s, rfl, ?_, ?_⟩)) <;> rw [e]
  · simp only [mul_div_cancel₀ _ hr.ne', add_sub_cancel_left, mem_Icc]
    exact ⟨mul_nonneg u.2.1 (R.len_pos o).le, mul_le_of_le_one_left (R.len_pos o).le u.2.2⟩
  · show (o, (AffineMap.lineMap p.1 q.1 (u : ℝ)).1, (AffineMap.lineMap p.1 q.1 (u : ℝ)).2) = _
    simp only [p, q, AffineMap.lineMap_apply_module, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
      hsum, mul_div_cancel₀ _ hr.ne', add_sub_cancel_left]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp [hY, strandPoint, o]
    ring

/-- The image of the segment up to a strand. -/
theorem sameClass_pieces
    (hs : ∀ s : g.Strands, (s.1 = d → R.IsRegular (R.strandPoint s y)) ∧
      (s.1 = G.τ d → R.IsRegular (R.strandPoint s (R.wid d - y)))) :
    ∀ (k : ℕ) (hk : k < (g.word d).length),
      ((J.linePath ha hb (cut_mem (R := R) (Nat.zero_le _))
          (cut_mem (R := R) (Nat.succ_le_of_lt hk))).map J.push.continuous).SameClass
        (((J.tether ((hs (g.first d)).1 rfl)).trans
            (rootWalk (isWalk_innerWord_strandRev (g := g) ⟨d, ⟨k, hk⟩⟩))).trans
          (J.tether ((hs (g.strandRev ⟨d, ⟨k, hk⟩⟩)).2 rfl)).symm) := by
  have hpiece : ∀ (k : ℕ) (hk : k < (g.word d).length),
      ((J.linePath ha hb (cut_mem (R := R) hk.le)
          (cut_mem (R := R) (Nat.succ_le_of_lt hk))).map J.push.continuous).SameClass
        (((J.tether ((hs ⟨d, ⟨k, hk⟩⟩).1 rfl)).trans
            (rootWalk (a := Strand.over (⟨d, ⟨k, hk⟩⟩ : g.Strands))
              (b := (g.strandRev ⟨d, ⟨k, hk⟩⟩).over) (l := [.inl ((g.word d)[k])])
              (by rw [g.over_strandRev]; exact isWalk_singleton (G := G.blowUp) _))).trans
          (J.tether ((hs (g.strandRev ⟨d, ⟨k, hk⟩⟩)).2 rfl)).symm) := by
    intro k hk
    set s : g.Strands := ⟨d, ⟨k, hk⟩⟩
    set o := s.over
    have ho : (g.strandRev s).over = G.τ o := g.over_strandRev s
    have hab : R.strandPoint (g.strandRev s) (R.wid d - y) =
        (G.τ o, (R.strandPoint (g.strandRev s) (R.wid d - y)).2) := Prod.ext ho rfl
    refine (J.sameClass_piece ha hb s rfl ((hs s).1 rfl)
      (hab ▸ (hs (g.strandRev s)).2 rfl) _ _).trans ?_
    exact ((Path.SameClass.refl _).comp ((rootWalk_singleton o).symm.trans
      (rootWalk_congr _ _ rfl ho.symm (.refl _)))).comp
        (J.tether_congr _ _ hab.symm).reverse
  intro k
  induction k with
  | zero =>
    intro hk
    refine (hpiece 0 hk).trans (((Path.SameClass.refl _).comp ?_).comp (Path.SameClass.refl _))
    refine rootWalk_congr _ _ rfl rfl ?_
    rw [innerWord_succ g hk, junctionAt_zero]
    exact .refl _
  | succ k ih =>
    intro hk
    have hk' : k < (g.word d).length := by omega
    set s : g.Strands := ⟨d, ⟨k + 1, hk⟩⟩
    set t : g.Strands := g.strandRev ⟨d, ⟨k, hk'⟩⟩ with ht
    have htx : t = g.strandCross s k.succ_ne_zero := strand_ext rfl (by
      simp only [t, s, strandRev, strandCross]
      omega)
    have hxy : t.SameVertex s := htx ▸ g.sameVertex_strandCross k.succ_ne_zero
    have hx : ¬ t.IsMarked := g.not_isMarked_of_ne_zero (by
      simp only [t, strandRev]
      omega)
    have hA := (hs s).1 rfl
    have hB := (hs t).2 rfl
    have hrel : R.cross.Rel (R.strandPoint t (R.wid d - y)) (R.strandPoint s y) := by
      have h := R.junction ⟨d, ⟨k, hk'⟩⟩ s rfl rfl y (Ioo_subset_Icc_self ha.1)
      have hw := R.widthBefore_rev (g.isRev_strandRev ⟨d, ⟨k, hk'⟩⟩)
      convert h using 1
      swap
      · rfl
      simp only [t, strandPoint, g.over_strandRev, sub_div]
      simp only at hw
      exact Prod.ext rfl (by simp only; linarith)
    have hab := sidePoint_eq hB hA hrel
    have hmid : ((J.tether hB).symm.trans ((J.tether hA).cast (congrArg J.map hab) rfl)).SameClass
        (rootWalk (g.isWalk_junction (g.sameVertex_over hxy))) :=
      J.sameClass_tie_junction hxy hx (by
        show R.wid d - y ∈ Ioo 0 (R.wid (G.τ d))
        exact hb.1) ha.1 hB hA hrel hab
    have hwalk : G.blowUp.IsWalk (.inl s.over) [.inl ((g.word d)[k + 1])]
        (.inl (g.strandRev s).over) := by
      rw [g.over_strandRev]
      exact isWalk_singleton (G := G.blowUp) _
    have hcut := J.linePath_trans ha hb (cut_mem (R := R) (d := d) (Nat.zero_le _))
      (cut_mem (R := R) (Nat.succ_le_of_lt hk')) (cut_mem (R := R) (Nat.succ_le_of_lt hk))
    set W := rootWalk (isWalk_innerWord_strandRev (g := g) ⟨d, ⟨k, hk'⟩⟩)
    set A := J.tether ((hs (g.first d)).1 rfl)
    set E := rootWalk hwalk
    set C := J.tether ((hs (g.strandRev s)).2 rfl)
    refine ((hcut.symm.image J.push).trans ?_)
    rw [Path.map_trans]
    refine ((ih hk').comp ((hpiece (k + 1) hk).trans
      ((((Path.sameClass_cast (J.tether hA) (congrArg J.map hab) rfl).symm).comp
        (Path.SameClass.refl E)).comp (Path.SameClass.refl C.symm)))).trans ?_
    refine Path.SameClass.trans ?_
      (((Path.SameClass.refl A).comp ((((Path.SameClass.refl W).comp
        (((hmid.comp (Path.SameClass.refl E))).trans (rootWalk_append _ hwalk).symm)).trans
          (rootWalk_append _ _).symm).trans (rootWalk_congr _
            (isWalk_innerWord_strandRev (g := g) s) rfl rfl ?_))).comp (Path.SameClass.refl C.symm))
    · set Q := (J.tether hA).cast (congrArg J.map hab) rfl
      set B := J.tether hB
      exact (Path.sameClass_assoc _ _ _).trans (((Path.SameClass.refl _).comp
        ((Path.sameClass_assoc _ _ _).symm.trans (((Path.sameClass_assoc _ _ _).symm).comp
          (Path.SameClass.refl _)))).trans ((Path.sameClass_assoc _ _ _).symm.trans
            ((Path.sameClass_assoc _ _ _).comp (Path.SameClass.refl _))))
    · show G.blowUp.PathEquiv _ (g.innerWord d (k + 1 + 1))
      rw [innerWord_succ g hk, g.junctionAt_of_pos k.succ_pos hk, htx]

/-- **The pushed edge and the image of its dart** differ by the tail paths of the two ends. -/
theorem sameClass_edge_tailPath (d : G.Dart) :
    (((edgePath d).map J.push.continuous).trans (J.tailPath (G.τ d))).SameClass
      ((J.tailPath d).trans (rootWalk (isWalk_innerWord_length (g := g) d))) := by
  obtain ⟨y, -, ha, hb, hs⟩ := R.exists_regular_strands d (B := ∅) finite_empty
  have hlen := List.length_pos_of_ne_nil (g.word_ne_nil d)
  set k := (g.word d).length - 1
  have hk : k < (g.word d).length := Nat.sub_lt hlen one_pos
  have hrev : g.strandRev ⟨d, ⟨k, hk⟩⟩ = g.first (G.τ d) :=
    strand_ext rfl (by simp [strandRev, first, k])
  have hfull : (J.linePath ha hb (cut_mem (R := R) (d := d) (Nat.zero_le _))
      (cut_mem (R := R) (Nat.succ_le_of_lt hk))).SameClass
        (((J.tether ha).trans (edgePath d)).trans (J.tether hb).symm) :=
    J.sameClass_across ha hb (Prod.ext (cut_zero d) rfl) (Prod.ext (by
      show R.cut d (k + 1) = R.len d
      rw [show k + 1 = (g.word d).length by omega, cut_length]) (sub_sub_cancel _ _).symm) _
  have hC := (hs (g.first (G.τ d))).2 rfl
  have h : ((((J.tether ha).map J.push.continuous).trans
      ((edgePath d).map J.push.continuous)).trans
        ((J.tether hb).map J.push.continuous).symm).SameClass
      (((J.tether ((hs (g.first d)).1 rfl)).trans
        (rootWalk (isWalk_innerWord_length (g := g) d))).trans (J.tether hC).symm) := by
    rw [Path.map_symm, ← Path.map_trans, ← Path.map_trans]
    refine (hfull.symm.image J.push).trans ((J.sameClass_pieces ha hb hs k hk).trans
      (((Path.SameClass.refl _).comp (rootWalk_congr _ _ rfl (by rw [hrev]) ?_)).comp
        (J.tether_congr _ hC (by rw [hrev])).reverse))
    show G.blowUp.PathEquiv (g.innerWord d (k + 1)) _
    rw [show k + 1 = (g.word d).length by omega]
  exact ((Path.SameClass.refl _).comp (J.sameClass_tailPath hb hC).symm).trans
    (h.swap₃.trans ((J.sameClass_tailPath ha _).comp (Path.SameClass.refl _)))

end Identification

end Folding

end FatMap

end FatGraph

end Surface

end
