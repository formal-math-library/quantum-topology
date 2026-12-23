/-
The stretched map carries the tethers round a vertex along the junctions and circle arcs.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.StretchEdges

/-!
# The images at vertices

Where two regular points of the short sides round a vertex are tied, the arc between their darts
and the pushed tethers make a square with the arc between the tethers of the images.  Ties lead
round every corner, so at an unmarked vertex the tail paths differ by the junctions of the first
strands and at a marked one the pushed circle arcs go to the forward arcs.

These are auxiliary results for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.FatGraph.FatMap.Folding.Identification.sameClass_tailPath_junction`.
* `Surface.FatGraph.FatMap.Folding.Identification.sameClass_tailPath_circle`.
-/

noncomputable section

open Set unitInterval
open scoped Topology Classical

namespace Path.SameClass

/-- A square is turned over. -/
theorem square_symm {X : Type*} [TopologicalSpace X] {a b a' b' : X} {p : Path a b}
    {q : Path a' b'} {t : Path a a'} {u : Path b b'} (h : (p.trans u).SameClass (t.trans q)) :
    (p.symm.trans t).SameClass (u.trans q.symm) := by
  refine ((Path.SameClass.refl _).comp ((Path.sameClass_trans_refl t).symm.trans
    ((Path.SameClass.refl t).comp (Path.sameClass_trans_symm q).symm))).trans ?_
  refine ((Path.SameClass.refl _).comp ((Path.sameClass_assoc _ _ _).symm.trans
    (h.symm.comp (Path.SameClass.refl _)))).trans ?_
  refine ((Path.SameClass.refl _).comp (Path.sameClass_assoc _ _ _)).trans ?_
  exact (Path.sameClass_assoc _ _ _).symm.trans
    (((Path.sameClass_symm_trans p).comp (Path.SameClass.refl _)).trans
      (Path.sameClass_refl_trans _))

/-- Two squares side by side make one. -/
theorem square_trans {X : Type*} [TopologicalSpace X] {a b c a' b' c' : X}
    {p : Path a b} {p' : Path b c} {q : Path a' b'} {q' : Path b' c'} {t : Path a a'}
    {u : Path b b'} {v : Path c c'} (h : (p.trans u).SameClass (t.trans q))
    (h' : (p'.trans v).SameClass (u.trans q')) :
    ((p.trans p').trans v).SameClass (t.trans (q.trans q')) :=
  (Path.sameClass_assoc _ _ _).trans (((Path.SameClass.refl p).comp h').trans
    ((Path.sameClass_assoc _ _ _).symm.trans ((h.comp (Path.SameClass.refl q')).trans
      (Path.sameClass_assoc _ _ _))))

end Path.SameClass

namespace Surface

namespace FatGraph

variable {G : FatGraph}

theorem cover_rootPt_one (d : G.Dart) :
    G.cover d (rootPt d 1) = G.cover (G.σ d) (rootPt (G.σ d) 0) := by
  rw [cover_rootPt, cover_rootPt_zero, zpow_one]

theorem cover_rootPt_zpow {d a : G.Dart} {k : ℤ} (h : (G.σ ^ k) d = a) :
    G.cover a (rootPt a 0) = G.cover d (rootPt d k) := by
  rw [cover_rootPt d k, cover_rootPt_zero, h]

/-- The path along the collar of `d` between the roots of two darts of its vertex. -/
def rootArc {d a b : G.Dart} {k l : ℤ} (ha : (G.σ ^ k) d = a) (hb : (G.σ ^ l) d = b) :
    Path (G.cover a (rootPt a 0)) (G.cover b (rootPt b 0)) :=
  (rootPath d k l).cast (cover_rootPt_zpow ha) (cover_rootPt_zpow hb)

theorem rootArc_self {d a : G.Dart} {k : ℤ} (ha : (G.σ ^ k) d = a) :
    (rootArc ha ha).SameClass (Path.refl (G.cover a (rootPt a 0))) :=
  (Path.sameClass_cast _ _ _).trans ((coverPath_self _).trans
    (Path.sameClass_of_forall fun _ => (cover_rootPt_zpow ha).symm))

theorem rootArc_symm {d a b : G.Dart} {k l : ℤ} (ha : (G.σ ^ k) d = a) (hb : (G.σ ^ l) d = b) :
    (rootArc hb ha).SameClass (rootArc ha hb).symm :=
  (Path.sameClass_cast _ _ _).trans ((coverPath_symm _ _).symm.trans
    (Path.sameClass_cast _ _ _).symm.reverse)

theorem rootArc_trans {d a b c : G.Dart} {k l m : ℤ} (ha : (G.σ ^ k) d = a)
    (hb : (G.σ ^ l) d = b) (hc : (G.σ ^ m) d = c) :
    ((rootArc ha hb).trans (rootArc hb hc)).SameClass (rootArc ha hc) :=
  ((Path.sameClass_cast _ _ _).comp (Path.sameClass_cast _ _ _)).trans
    ((coverPath_trans _ _ _).trans (Path.sameClass_cast _ _ _).symm)

theorem rootArc_of_notMem {d a b : G.Dart} {k l : ℤ} (ha : (G.σ ^ k) d = a)
    (hb : (G.σ ^ l) d = b) (hd : d ∉ G.marked) :
    (rootArc ha hb).SameClass (Path.refl (G.cover a (rootPt a 0))) :=
  (Path.sameClass_cast _ _ _).trans ((rootPath_of_notMem hd k l).trans
    (Path.sameClass_of_forall fun _ => (cover_rootPt_zpow ha).symm))

/-- Read from its first dart an arc starts at `0`. -/
theorem rootArc_shift {d a b : G.Dart} {k l : ℤ} (ha : (G.σ ^ k) d = a) (hb : (G.σ ^ l) d = b)
    {j : ℤ} (hj : k + j = l) : (rootPath a 0 j).SameClass (rootArc ha hb) := by
  subst ha hj
  have h := rootPath_zpow d k 0 j
  rw [zero_add, add_comm j] at h
  exact h.trans (Path.sameClass_cast _ _ _).symm

theorem sameVertex_zpow {d a b : G.Dart} {k l : ℤ} (ha : (G.σ ^ k) d = a)
    (hb : (G.σ ^ l) d = b) : G.SameVertex a b :=
  ⟨l - k, by rw [← ha, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel, hb]⟩

theorem sameVertex_over_first_σ (g : FatMap G G) (d : G.Dart) :
    G.SameVertex (g.first d).over (g.first (G.σ d)).over :=
  g.sameVertex_over (g.sameVertex_first (sameVertex_σ d))

namespace FatMap

namespace Folding

variable {g : FatMap G G} (R : g.Folding)

/-- Outside a finite set of heights the points of the short sides and their images are regular. -/
theorem exists_tieBound : ∃ B : Set ℝ, B.Finite ∧
    ∀ (e : G.Dart) (t : ℝ), t ∈ Ioo 0 (R.wid e) → R.cross.height e t ∉ B →
      R.IsRegular (e, t) ∧ R.IsRegular (R.strandPoint (g.first e) t) := by
  have hr := R.r_pos
  refine ⟨R.levels ∪ ⋃ e, R.cross.height e '' {t | (R.strandPoint (g.first e) t).2 ∈
    Icc 0 (R.wid (g.first e).over) ∧
      R.cross.height (g.first e).over (R.strandPoint (g.first e) t).2 ∈ R.levels},
    R.finite_levels.union (finite_iUnion fun e => Finite.image _ ?_), fun e t ht hB => ?_⟩
  · refine ((R.finite_levels.biUnion fun h _ =>
      (R.cross.line R.wid_pos (g.first e).over).finite_level h 0 (R.wid (g.first e).over)).preimage
      (f := fun t => (R.strandPoint (g.first e) t).2) fun u _ v _ h => ?_).subset
        fun t ht => mem_iUnion₂.2 ⟨_, ht.2, ht.1, rfl⟩
    exact (div_left_inj' hr.ne').1 (add_left_cancel h)
  · simp only [mem_union, mem_iUnion, mem_image, not_or, not_exists, not_and] at hB
    have hm := R.strandPoint_mem (s := g.first e) ht
    exact ⟨⟨ht, hB.1⟩, hm, fun h => hB.2 e t ⟨Ioo_subset_Icc_self hm, h⟩ rfl⟩

/-- Round a corner a chain of ties leads between the arcs of the dart and of the next one, both
lifted to the line of the next one. -/
theorem exists_eqvGen_σ (d : G.Dart) {B : Set ℝ} (hB : B.Finite) :
    ∃ k l : ℤ, (G.σ ^ k) (G.σ d) = d ∧ (G.σ ^ l) (G.σ d) = G.σ d ∧
      Relation.EqvGen (R.cross.TieStep R.wid_pos (G.σ d) B) k l ∧
      (R.cross.height (G.σ d) 0 ≠ 0 → k = -1 ∧ l = 0) := by
  set D := G.σ d
  have hd : (G.σ ^ (-1 : ℤ)) D = d := by simp [D]
  have hu : ∀ k : ℤ,
      (R.cross.line R.wid_pos D).LineRel 0 (Contour.arcStart G.σ R.wid D k) →
        (G.σ ^ k) D = D := fun k h =>
    (R.corner_unique D ((G.σ ^ k) D) (Contour.rel_of_lineRel R.wid_pos (a := (D, 0))
      (b := ((G.σ ^ k) D, 0)) ⟨le_rfl, (R.wid_pos _).le⟩ ⟨le_rfl, (R.wid_pos _).le⟩ rfl
        (by rwa [add_zero]))).symm
  by_cases h0 : R.cross.height D 0 = 0
  · have hv := SameVertex.refl G D
    set N := G.steps D D
    refine ⟨N - 1, 0, ?_, rfl, .symm _ _ (Contour.eqvGen_tieStep_of_zero hu hB h0 (steps_pos hv)
      (pow_steps hv) fun i hi hiN h => absurd (steps_le hi h) (not_le.2 hiN)),
      fun h => absurd h0 h⟩
    rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, zpow_natCast, pow_steps hv]
    exact hd
  · exact ⟨-1, 0, hd, rfl, Contour.eqvGen_tieStep_of_ne_zero hu hB h0, fun _ => ⟨rfl, rfl⟩⟩

namespace Identification

variable {R} (J : R.Identification) [T2Space G.blowUp.Thickening]
  [LocallyCompactSpace G.blowUp.Thickening]

/-- At tied points the pushed tethers and those of the images make a square with the tail
paths. -/
theorem sameClass_tie_tailPath {x y : G.Dart} {t t' : ℝ} (ha : R.IsRegular (x, t))
    (hb : R.IsRegular (y, t')) (ha' : R.IsRegular (R.strandPoint (g.first x) t))
    (hb' : R.IsRegular (R.strandPoint (g.first y) t')) (hab : sidePoint ha = sidePoint hb)
    (hab' : sidePoint ha' = sidePoint hb') :
    ((((J.tether ha).symm.trans ((J.tether hb).cast (congrArg J.map hab) rfl)).map
        J.push.continuous).trans (J.tailPath y)).SameClass
      ((J.tailPath x).trans
        ((J.tether ha').symm.trans ((J.tether hb').cast (congrArg J.map hab') rfl))) := by
  set A := (J.tether ha).map J.push.continuous
  set B := (J.tether hb).map J.push.continuous
  set A' := J.tether ha'
  set B' := J.tether hb'
  set A'₀ : Path _ _ := A'.cast (J.push_sidePoint ha ha') rfl
  set B'₀ : Path _ _ := B'.cast (J.push_sidePoint hb hb') rfl
  have hx : (J.tailPath x).SameClass (A.symm.trans A'₀) := (J.sameClass_tailPath ha ha').symm
  have hy : (J.tailPath y).SameClass (B.symm.trans B'₀) := (J.sameClass_tailPath hb hb').symm
  have hsrc : (((J.tether ha).symm.trans ((J.tether hb).cast (congrArg J.map hab) rfl)).map
      J.push.continuous).SameClass
        (A.symm.trans (B.cast (congrArg J.push (congrArg J.map hab)) rfl)) :=
    Path.sameClass_of_forall fun u => by rw [Path.map_trans, Path.map_symm]; rfl
  have htgt : (A'.symm.trans (B'.cast (congrArg J.map hab') rfl)).SameClass
      (A'₀.symm.trans (B'.cast ((J.push_sidePoint ha ha').trans (congrArg J.map hab')) rfl)) :=
    (Path.sameClass_cast A' _ _).symm.reverse.comp
      ((Path.sameClass_cast _ _ _).trans (Path.sameClass_cast _ _ _).symm)
  set Bc := B.cast (congrArg J.push (congrArg J.map hab)) rfl
  set B'c := B'.cast ((J.push_sidePoint ha ha').trans (congrArg J.map hab')) rfl
  have h1 : (((J.tether ha).symm.trans ((J.tether hb).cast (congrArg J.map hab) rfl)).map
      J.push.continuous |>.trans (J.tailPath y)).SameClass (A.symm.trans B'c) := by
    refine (hsrc.comp hy).trans ((Path.sameClass_assoc _ _ _).trans
      ((Path.SameClass.refl _).comp ?_))
    exact (Path.sameClass_assoc _ _ _).symm.trans (((((Path.sameClass_cast B _ _).comp
      (Path.SameClass.refl _)).trans (Path.sameClass_trans_symm B)).comp
        (Path.SameClass.refl B'₀)).trans ((Path.sameClass_refl_trans _).trans
          ((Path.sameClass_cast _ _ _).trans (Path.sameClass_cast _ _ _).symm)))
  refine h1.trans ((hx.comp htgt).trans ((Path.sameClass_assoc _ _ _).trans
    ((Path.SameClass.refl _).comp ?_))).symm
  exact (Path.sameClass_assoc _ _ _).symm.trans
    (((Path.sameClass_trans_symm A'₀).comp (Path.SameClass.refl _)).trans
      (Path.sameClass_refl_trans _))

/-- A family of arcs between the images of the roots which agrees with the tethers at every tie
makes squares with the pushed arcs along chains of ties. -/
theorem sameClass_square_of_ties {D : G.Dart} {B : Set ℝ}
    (hB : ∀ (e : G.Dart) (t : ℝ), t ∈ Ioo 0 (R.wid e) → R.cross.height e t ∉ B →
      R.IsRegular (e, t) ∧ R.IsRegular (R.strandPoint (g.first e) t))
    (W : ∀ k l : ℤ, Path
      (G.cover (g.first ((G.σ ^ k) D)).over (rootPt (g.first ((G.σ ^ k) D)).over 0))
      (G.cover (g.first ((G.σ ^ l) D)).over (rootPt (g.first ((G.σ ^ l) D)).over 0)))
    (hrefl : ∀ k, (W k k).SameClass (Path.refl
      (G.cover (g.first ((G.σ ^ k) D)).over (rootPt (g.first ((G.σ ^ k) D)).over 0))))
    (hsymm : ∀ k l, (W l k).SameClass (W k l).symm)
    (htrans : ∀ k l m, ((W k l).trans (W l m)).SameClass (W k m))
    (htie : ∀ (k l : ℤ) (t t' : ℝ), t ∈ Ioo 0 (R.wid ((G.σ ^ k) D)) →
      t' ∈ Ioo 0 (R.wid ((G.σ ^ l) D)) → R.cross.height ((G.σ ^ k) D) t ≠ 0 →
      (R.cross.line R.wid_pos D).LineRel (Contour.arcStart G.σ R.wid D k + t)
        (Contour.arcStart G.σ R.wid D l + t') →
      ∀ (ha : R.IsRegular (R.strandPoint (g.first ((G.σ ^ k) D)) t))
        (hb : R.IsRegular (R.strandPoint (g.first ((G.σ ^ l) D)) t'))
        (_ : R.cross.Rel (R.strandPoint (g.first ((G.σ ^ k) D)) t)
          (R.strandPoint (g.first ((G.σ ^ l) D)) t'))
        (hab : sidePoint ha = sidePoint hb),
        ((J.tether ha).symm.trans ((J.tether hb).cast (congrArg J.map hab) rfl)).SameClass
          (W k l))
    {k l : ℤ} (h : Relation.EqvGen (R.cross.TieStep R.wid_pos D B) k l) :
    (((rootArc (k := k) (l := l) (d := D) rfl rfl).map J.push.continuous).trans
        (J.tailPath ((G.σ ^ l) D))).SameClass ((J.tailPath ((G.σ ^ k) D)).trans (W k l)) := by
  induction h with
  | rel k l h =>
    obtain ⟨x, hx, y, hy, hxy, hxB⟩ := h
    set A := Contour.arcStart G.σ R.wid D with hA
    have hnext : ∀ i : ℤ, A (i + 1) = A i + R.wid ((G.σ ^ i) D) :=
      fun i => Contour.arcStart_add_one D i
    rw [hnext] at hx hy
    have ht : x - A k ∈ Ioo 0 (R.wid ((G.σ ^ k) D)) :=
      ⟨sub_pos.2 hx.1, sub_lt_iff_lt_add'.2 hx.2⟩
    have ht' : y - A l ∈ Ioo 0 (R.wid ((G.σ ^ l) D)) :=
      ⟨sub_pos.2 hy.1, sub_lt_iff_lt_add'.2 hy.2⟩
    have hk : R.cross.height ((G.σ ^ k) D) (x - A k) = R.cross.height D x := by
      rw [R.cross.height_zpow, ← hA, add_sub_cancel]
    have hl : R.cross.height ((G.σ ^ l) D) (y - A l) = R.cross.height D x := by
      rw [R.cross.height_zpow, ← hA, add_sub_cancel]
      exact hxy.1.symm
    obtain ⟨ha, ha'⟩ := hB _ _ ht (hk ▸ hxB)
    obtain ⟨hb, hb'⟩ := hB _ _ ht' (hl ▸ hxB)
    have hlk : (G.σ ^ (l - k)) ((G.σ ^ k) D) = (G.σ ^ l) D := by
      rw [← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]
    have hline : (R.cross.line R.wid_pos ((G.σ ^ k) D)).LineRel (x - A k)
        (Contour.arcStart G.σ R.wid ((G.σ ^ k) D) (l - k) + (y - A l)) := by
      rw [R.cross.lineRel_zpow R.wid_pos, ← add_assoc, ← Contour.arcStart_add,
        add_sub_cancel k l, ← hA, add_sub_cancel, add_sub_cancel]
      exact hxy
    have hrel : R.cross.Rel ((G.σ ^ k) D, x - A k) ((G.σ ^ l) D, y - A l) :=
      Contour.rel_of_lineRel R.wid_pos ha.mem_Icc hb.mem_Icc hlk hline
    have himg : R.cross.Rel (R.strandPoint (g.first ((G.σ ^ k) D)) (x - A k))
        (R.strandPoint (g.first ((G.σ ^ l) D)) (y - A l)) :=
      R.cross_invariant _ _ _ ha.mem_Icc _ hb.mem_Icc hrel
    have hab := sidePoint_eq ha hb hrel
    have hab' := sidePoint_eq ha' hb' himg
    refine Path.SameClass.trans ?_ ((J.sameClass_tie_tailPath ha hb ha' hb' hab hab').trans
      ((Path.SameClass.refl _).comp (htie k l _ _ ht ht' ha.height_ne_zero
        (by simpa [hA] using hxy) ha' hb' himg hab')))
    exact (((J.sameClass_tie ha hb hlk hline hab).trans
      (rootArc_shift rfl rfl (add_sub_cancel k l))).symm.image J.push).comp
        (Path.SameClass.refl _)
  | refl k =>
    exact ((((rootArc_self rfl).image J.push).trans
      (Path.sameClass_of_forall (q := Path.refl _) fun _ => rfl)).comp
        (Path.SameClass.refl _)).trans ((Path.sameClass_refl_trans _).trans
          ((Path.sameClass_trans_refl _).symm.trans
            ((Path.SameClass.refl _).comp (hrefl k).symm)))
  | symm k l _ ih =>
    refine ((((rootArc_symm _ _).image J.push).trans ?_).comp (Path.SameClass.refl _)).trans
      (ih.square_symm.trans ((Path.SameClass.refl _).comp (hsymm k l).symm))
    rw [Path.map_symm]
    exact Path.SameClass.refl _
  | trans k l m _ _ ih ih' =>
    refine ((((rootArc_trans _ (rfl : (G.σ ^ l) D = _) _).symm.image J.push).trans ?_).comp
      (Path.SameClass.refl _)).trans
      ((ih.square_trans ih').trans ((Path.SameClass.refl _).comp (htrans k l m)))
    rw [Path.map_trans]
    exact Path.SameClass.refl _

theorem sameClass_tailPath_junction_σ {d : G.Dart} (hd : d ∉ G.marked) :
    ((J.tailPath d).trans
        (rootWalk (g.isWalk_junction (sameVertex_over_first_σ g d)))).SameClass
      (J.tailPath (G.σ d)) := by
  set D := G.σ d
  obtain ⟨B, hBf, hB⟩ := R.exists_tieBound
  obtain ⟨k, l, hk, hl, hc, -⟩ := R.exists_eqvGen_σ d hBf
  have hD : ∀ i : ℤ, (G.σ ^ i) D ∉ G.marked := fun i h =>
    hd ((G.σ_mem_marked d).1 ((marked_zpow D i).1 h))
  have sv : ∀ i j : ℤ, G.SameVertex ((G.σ ^ i) D) ((G.σ ^ j) D) :=
    fun i j => sameVertex_zpow rfl rfl
  have hm : ∀ i : ℤ, ¬ (g.first ((G.σ ^ i) D)).IsMarked :=
    fun i h => hD i (g.isMarked_first_iff.1 h)
  have h := J.sameClass_square_of_ties hB
    (fun i j => rootWalk (g.isWalk_junction (g.sameVertex_over (g.sameVertex_first (sv i j)))))
    (fun i => rootWalk_nil _ (g.junction_self _))
    (fun i j => (rootWalk_congr _ (g.isWalk_junction
        (g.sameVertex_over (g.sameVertex_first (sv i j)))).revWalk rfl rfl
        (by rw [g.revWalk_junction (g.sameVertex_first (sv i j)) (hm i)])).trans
      (rootWalk_revWalk _))
    (fun i j k => (rootWalk_append _ _).symm.trans (rootWalk_congr _ _ rfl rfl
      (g.junction_trans (g.sameVertex_first (sv i j)) (g.sameVertex_first (sv j k)) (hm i))))
    (fun i j t t' ht ht' _ _ ha hb hr hab => J.sameClass_tie_junction
      (g.sameVertex_first (sv i j)) (hm i) (by exact ht) (by exact ht') ha hb hr hab) hc
  have key : ∀ {a b : G.Dart} (ha : (G.σ ^ k) D = a) (hb : (G.σ ^ l) D = b)
      (hv : G.SameVertex (g.first a).over (g.first b).over),
      ((J.tailPath a).trans (rootWalk (g.isWalk_junction hv))).SameClass (J.tailPath b) := by
    rintro a b rfl rfl hv
    refine h.symm.trans ?_
    have hflat : ((rootArc (k := k) (l := l) (d := D) rfl rfl).map J.push.continuous).SameClass
        (Path.refl (J.push (G.cover ((G.σ ^ k) D) (rootPt ((G.σ ^ k) D) 0)))) :=
      ((rootArc_of_notMem rfl rfl (fun hh => hD 0 (by simpa using hh))).image J.push).trans
        (Path.sameClass_of_forall fun _ => rfl)
    refine (hflat.comp (Path.sameClass_cast (J.tailPath ((G.σ ^ l) D)) hflat.right_eq.symm
      rfl).symm).trans ?_
    exact (Path.sameClass_refl_trans _).trans (Path.sameClass_cast _ _ _)
  exact key hk hl (sameVertex_over_first_σ g d)

/-- **At an unmarked vertex** the tail paths differ by the junctions of the first strands. -/
theorem sameClass_tailPath_junction {d e : G.Dart} (h : G.SameVertex d e) (hd : d ∉ G.marked) :
    ((J.tailPath d).trans
        (rootWalk (g.isWalk_junction (g.sameVertex_over (g.sameVertex_first h))))).SameClass
      (J.tailPath e) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  induction n with
  | zero =>
    have key : ∀ {b : G.Dart} (hb : d = b) (hv : G.SameVertex d b),
        ((J.tailPath d).trans
          (rootWalk (g.isWalk_junction (g.sameVertex_over (g.sameVertex_first hv))))).SameClass
            (J.tailPath b) := by
      rintro b rfl hv
      exact ((Path.SameClass.refl _).comp (rootWalk_nil _ (g.junction_self _))).trans
        (Path.sameClass_trans_refl _)
    exact key rfl h
  | succ n ih =>
    have h1 := sameVertex_σ_pow d n
    have hn : (G.σ ^ n) d ∉ G.marked := fun hm => hd (h1.mem_marked.2 hm)
    have hpow : (G.σ ^ (n + 1)) d = G.σ ((G.σ ^ n) d) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    have key : ∀ {b : G.Dart} (hb : G.σ ((G.σ ^ n) d) = b) (hv : G.SameVertex d b),
        ((J.tailPath d).trans
          (rootWalk (g.isWalk_junction (g.sameVertex_over (g.sameVertex_first hv))))).SameClass
            (J.tailPath b) := by
      rintro b rfl hv
      refine Path.SameClass.trans ?_ (((ih h1).comp (Path.SameClass.refl _)).trans
        (J.sameClass_tailPath_junction_σ hn))
      refine Path.SameClass.trans ?_ (Path.sameClass_assoc _ _ _).symm
      exact (Path.SameClass.refl _).comp ((rootWalk_congr _ _ rfl rfl
        (g.junction_trans (g.sameVertex_first h1) (g.sameVertex_first (sameVertex_σ _))
          fun hm => hd (g.isMarked_first_iff.1 hm)).symm).trans (rootWalk_append _ _))
    exact key hpow.symm h

/-- **At a marked vertex** the pushed circle arc goes to the forward arc. -/
theorem sameClass_tailPath_circle {d : G.Dart} (hd : d ∈ G.marked) :
    (((rootPath d 0 1).map J.push.continuous).trans
        ((J.tailPath (G.σ d)).cast (congrArg J.push (cover_rootPt_one d)) rfl)).SameClass
      ((J.tailPath d).trans
        (rootWalk (g.isWalk_forwardArc (sameVertex_over_first_σ g d)))) := by
  set D := G.σ d
  have hD : D ∈ G.marked := (G.σ_mem_marked d).2 hd
  obtain ⟨B, hBf, hB⟩ := R.exists_tieBound
  obtain ⟨k, l, hk, hl, hc, hkl⟩ := R.exists_eqvGen_σ d hBf
  obtain ⟨rfl, rfl⟩ := hkl (R.corner_ne_zero D hD)
  have hμ : ∀ i : ℤ,
      (G.σ ^ g.markedTurn D i) (g.base D) = (g.first ((G.σ ^ i) D)).over :=
    fun i => by rw [g.zpow_markedTurn, g.over_first]
  have h := J.sameClass_square_of_ties hB (fun i j => rootArc (hμ i) (hμ j))
    (fun i => rootArc_self _) (fun i j => rootArc_symm _ _) (fun i j k => rootArc_trans _ _ _)
    (fun i j t t' ht ht' hne hs ha hb hr hab => by
      obtain ⟨n, hn, hl⟩ := Contour.exists_lineRel_of_rel R.wid_pos ha.mem_Icc hb.mem_Icc hr
      have hturn := R.eq_markedTurn hD ht ht' hne hs hn hl
      exact (J.sameClass_tie ha hb hn hl hab).trans
        (rootArc_shift (hμ i) (hμ j) (by omega))) hc
  have key : ∀ {a b : G.Dart} (ha : (G.σ ^ (-1 : ℤ)) D = a) (hb : (G.σ ^ (0 : ℤ)) D = b)
      (hv : G.SameVertex (g.first a).over (g.first b).over)
      (e : G.cover a (rootPt a 1) = G.cover b (rootPt b 0)),
      (((rootPath a 0 1).map J.push.continuous).trans
          ((J.tailPath b).cast (congrArg J.push e) rfl)).SameClass
        ((J.tailPath a).trans (rootWalk (g.isWalk_forwardArc hv))) := by
    rintro a b rfl rfl hv e
    refine Path.SameClass.trans ?_ (h.trans ((Path.SameClass.refl _).comp ?_))
    · exact ((rootArc_shift (d := D) (k := -1) (l := 0) rfl rfl (j := 1) (by norm_num)).image
        J.push).comp (Path.sameClass_cast _ _ _)
    · refine (rootArc_shift (hμ (-1)) (hμ 0)
        (j := (g.arcLen (g.first ((G.σ ^ (-1 : ℤ)) D)) (g.first ((G.σ ^ (0 : ℤ)) D)) : ℤ))
          ?_).symm.trans (rootWalk_forwardArc hv).symm
      have h1 := g.markedTurn_add_one D (-1)
      rw [neg_add_cancel] at h1
      exact h1.symm
  exact key hk hl (sameVertex_over_first_σ g d) (cover_rootPt_one d)

end Identification

end Folding

end FatMap

end FatGraph

end Surface

end
