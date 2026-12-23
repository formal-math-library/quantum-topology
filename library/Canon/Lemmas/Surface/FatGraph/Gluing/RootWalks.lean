/-
Walks between the roots of the thickening and the turns of folded pairs.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.Tethers
import Canon.Lemmas.Surface.FatGraph.Gluing.Turns

/-!
# Walks between roots

A walk of the blown up graph between the vertices of two edges is a path between their roots.
The tethers of two glued points in strands which start at one unmarked vertex differ by the
junction of the two strands.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.FatGraph.rootWalk`: the paths.
* `Surface.Contour.exists_lineRel_of_rel`, `rel_of_lineRel`: identified points on the line.
* `Surface.FatGraph.FatMap.Folding.Identification.sameClass_tie_junction`.
-/

noncomputable section

open Set
open scoped Topology Classical

namespace Surface

namespace Contour

variable {D : Type} [Finite D] {π : Equiv.Perm D} {ℓ : D → ℝ} {c : Contour π ℓ}
  (hℓ : ∀ d, 0 < ℓ d) {a b : D × ℝ}

/-- Identified points of arcs have lifts which are one point of the tree of the line. -/
theorem exists_lineRel_of_rel (ha : a.2 ∈ Icc 0 (ℓ a.1)) (hb : b.2 ∈ Icc 0 (ℓ b.1))
    (h : c.Rel a b) : ∃ n : ℤ, (π ^ n) a.1 = b.1 ∧
      (c.line hℓ a.1).LineRel a.2 (arcStart π ℓ a.1 n + b.2) := by
  obtain ⟨n, k, hn, hl⟩ := (c.rel_iff hℓ ha hb).1 h
  obtain ⟨r, q, hr, rfl⟩ : ∃ (r : ℕ) (q : ℕ), r < orderOf π ∧ n = r + q * orderOf π :=
    ⟨n % orderOf π, n / orderOf π, Nat.mod_lt _ (orderOf_pos π), (Nat.mod_add_div' n _).symm⟩
  have hfix : (π ^ (q * orderOf π)) = 1 := by rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  rw [pow_add, hfix, mul_one] at hn
  refine ⟨(r : ℤ) + (q + k : ℤ) * orderOf π, ?_, ?_⟩
  · rw [zpow_add, mul_comm ((q : ℤ) + k), zpow_mul, zpow_natCast, zpow_natCast,
      pow_orderOf_eq_one, one_zpow, mul_one, hn]
  · rw [arcStart_eq _ r _ hr]
    have e : arcSum π ℓ a.1 (r + q * orderOf π) =
        arcSum π ℓ a.1 r + q * linePeriod π ℓ a.1 := by
      have := arcStart_eq (π := π) (ℓ := ℓ) a.1 r q hr
      rwa [← Nat.cast_mul, ← Nat.cast_add, arcStart_natCast, Int.cast_natCast] at this
    convert hl using 1
    push_cast
    rw [e]
    ring

/-- Lifts which are one point of the tree of the line are identified. -/
theorem rel_of_lineRel (ha : a.2 ∈ Icc 0 (ℓ a.1)) (hb : b.2 ∈ Icc 0 (ℓ b.1)) {n : ℤ}
    (hn : (π ^ n) a.1 = b.1)
    (h : (c.line hℓ a.1).LineRel a.2 (arcStart π ℓ a.1 n + b.2)) : c.Rel a b := by
  refine (c.rel_iff hℓ ha hb).2 ⟨(n % orderOf π).toNat, n / orderOf π, ?_, ?_⟩
  · rw [← zpow_apply_eq π a.1 n, hn]
  · convert h using 1
    rw [arcStart]
    ring

end Contour

namespace FatGraph

variable {G : FatGraph}

/-- A walk between the vertices of two edges as a path between their roots. -/
def rootWalk {a b : G.Dart} {l : List G.blowUp.Dart}
    (h : G.blowUp.IsWalk (.inl a) l (.inl b)) :
    Path (G.cover a (rootPt a 0)) (G.cover b (rootPt b 0)) :=
  (h.toPath.map G.blowUp.toThickening.continuous).cast (cover_rootPt_zero a) (cover_rootPt_zero b)

theorem sameClass_rootWalk {a b : G.Dart} {l : List G.blowUp.Dart}
    (h : G.blowUp.IsWalk (.inl a) l (.inl b)) :
    (rootWalk h).SameClass (h.toPath.map G.blowUp.toThickening.continuous) :=
  Path.sameClass_cast _ _ _

theorem rootWalk_congr {a b a' b' : G.Dart} {l m : List G.blowUp.Dart}
    (h : G.blowUp.IsWalk (.inl a) l (.inl b)) (h' : G.blowUp.IsWalk (.inl a') m (.inl b'))
    (ha : a = a') (hb : b = b') (he : G.blowUp.PathEquiv l m) :
    (rootWalk h).SameClass (rootWalk h') := by
  subst ha hb
  exact (sameClass_rootWalk h).trans
    (((Path.sameClass_of_homotopic (h.homotopic_toPath h' he)).image _).trans
      (sameClass_rootWalk h').symm)

theorem rootWalk_append {a b c : G.Dart} {l m : List G.blowUp.Dart}
    (h : G.blowUp.IsWalk (.inl a) l (.inl b)) (h' : G.blowUp.IsWalk (.inl b) m (.inl c)) :
    (rootWalk (h.append h')).SameClass ((rootWalk h).trans (rootWalk h')) := by
  refine (sameClass_rootWalk _).trans
    (Path.SameClass.trans ?_ ((sameClass_rootWalk h).symm.comp (sameClass_rootWalk h').symm))
  rw [← Path.map_trans]
  exact (Path.sameClass_of_homotopic (h.homotopic_toPath_append h')).image _

theorem rootWalk_revWalk {a b : G.Dart} {l : List G.blowUp.Dart}
    (h : G.blowUp.IsWalk (.inl a) l (.inl b)) :
    (rootWalk h.revWalk).SameClass (rootWalk h).symm := by
  refine (sameClass_rootWalk _).trans (Path.SameClass.trans ?_ (sameClass_rootWalk h).symm.reverse)
  exact Path.sameClass_of_forall fun t =>
    congrArg G.blowUp.toThickening (DFunLike.congr_fun h.toPath_revWalk t)

theorem rootWalk_nil {a b : G.Dart} {l : List G.blowUp.Dart}
    (h : G.blowUp.IsWalk (.inl a) l (.inl b)) (hl : l = []) :
    (rootWalk h).SameClass (Path.refl (G.cover a (rootPt a 0))) :=
  (sameClass_rootWalk h).trans (sameClass_nil (d := a) h hl)

theorem rootWalk_singleton (a : G.Dart) :
    (rootWalk (a := a) (b := G.τ a) (isWalk_singleton (G := G.blowUp) (.inl a))).SameClass
      ((halfEdge a).trans ((halfEdge (G.τ a)).symm.cast (cover_midPt_τ a).symm rfl)) :=
  (sameClass_rootWalk _).trans (sameClass_edge a)

theorem rootWalk_circleArc {a b : G.Dart} {k : ℕ} (hb : (G.σ ^ k) a = b)
    (h : G.blowUp.IsWalk (.inl a) (G.circleArc k a) (.inl b)) :
    (rootWalk h).SameClass (rootPath a 0 k) := by
  subst hb
  exact (sameClass_rootWalk h).trans (sameClass_circleArc k a)

theorem rootWalk_forwardArc {g : FatMap G G} {x y : g.Strands}
    (h : G.SameVertex x.over y.over) :
    (rootWalk (g.isWalk_forwardArc h)).SameClass (rootPath x.over 0 (g.arcLen x y)) := by
  have hw : G.blowUp.IsWalk (.inl x.over) (G.circleArc (g.arcLen x y) x.over) (.inl y.over) :=
    g.forwardArc_eq x y ▸ g.isWalk_forwardArc h
  exact (rootWalk_congr _ hw rfl rfl (g.forwardArc_eq x y ▸ .refl _)).trans
    (rootWalk_circleArc (g.pow_arcLen h) hw)

namespace FatMap

namespace Folding

open Rectangles

variable {g : FatMap G G} {R : g.Folding}

variable (R) in
/-- The place of a point of the short side of a dart in the rectangle under one of its strands. -/
def strandPoint (s : g.Strands) (t : ℝ) : G.Dart × ℝ :=
  (s.over, g.widthBefore R.wid R.r s + t / R.r)

/-- The junction of two strands is the arc by which a folded pair in them turns. -/
theorem sameClass_junction {x y : g.Strands} (hxy : x.SameVertex y) (hx : ¬ x.IsMarked)
    {t t' : ℝ} (ht : t ∈ Ioo 0 (R.wid x.1)) (ht' : t' ∈ Ioo 0 (R.wid y.1))
    (hne : R.cross.height (R.strandPoint x t).1 (R.strandPoint x t).2 ≠ 0) {n : ℤ}
    (hn : (G.σ ^ n) x.over = y.over)
    (hl : (R.cross.line R.wid_pos x.over).LineRel (R.strandPoint x t).2
      (Contour.arcStart G.σ R.wid x.over n + (R.strandPoint y t').2)) :
    (rootWalk (g.isWalk_junction (g.sameVertex_over hxy))).SameClass (rootPath x.over 0 n) := by
  by_cases hv : x.over ∈ G.marked
  swap
  · exact (rootWalk_nil _ (g.junction_of_notMem hxy hv)).trans
      (rootPath_of_notMem hv 0 n).symm
  have hv' := g.sameVertex_over hxy
  rcases R.eq_junctionTurn hxy hx hv ht ht' hne hn hl with ⟨rfl, rfl⟩ | ⟨h, hf, rfl⟩ |
    ⟨h, hf, rfl⟩
  · exact (rootWalk_nil _ (g.junction_self x)).trans (coverPath_self (rootPt x.over 0)).symm
  · refine (rootWalk_congr _ (g.isWalk_forwardArc hv') rfl rfl ?_).trans (rootWalk_forwardArc hv')
    rw [FatMap.junction, if_neg h, if_pos hf]
  · refine (rootWalk_congr _ (g.isWalk_forwardArc hv'.symm).revWalk rfl rfl ?_).trans ?_
    · rw [FatMap.junction, if_neg h, if_neg hf]
    set m : ℤ := ((g.arcLen y x : ℕ) : ℤ)
    have he : (G.σ ^ (-m)) x.over = y.over := hn
    refine ((rootWalk_revWalk _).trans (rootWalk_forwardArc hv'.symm).reverse).trans ?_
    have h2 := rootPath_zpow x.over (-m) 0 m
    rw [he, zero_add, add_neg_cancel] at h2
    exact h2.reverse.trans (coverPath_symm _ _)

namespace Identification

variable (J : R.Identification) [T2Space G.blowUp.Thickening]
  [LocallyCompactSpace G.blowUp.Thickening]

/-- The tethers of a glued pair differ by the junction of their strands. -/
theorem sameClass_tie_junction {x y : g.Strands} (hxy : x.SameVertex y) (hx : ¬ x.IsMarked)
    {t t' : ℝ} (ht : t ∈ Ioo 0 (R.wid x.1)) (ht' : t' ∈ Ioo 0 (R.wid y.1))
    (ha : R.IsRegular (R.strandPoint x t)) (hb : R.IsRegular (R.strandPoint y t'))
    (h : R.cross.Rel (R.strandPoint x t) (R.strandPoint y t'))
    (hab : sidePoint ha = sidePoint hb) :
    ((J.tether ha).symm.trans ((J.tether hb).cast (congrArg J.map hab) rfl)).SameClass
      (rootWalk (g.isWalk_junction (g.sameVertex_over hxy))) := by
  obtain ⟨n, hn, hl⟩ := Contour.exists_lineRel_of_rel R.wid_pos ha.mem_Icc hb.mem_Icc h
  exact (J.sameClass_tie ha hb hn hl hab).trans
    (R.sameClass_junction hxy hx ht ht' ha.height_ne_zero hn hl).symm

end Identification

end Folding

end FatMap

end FatGraph

end Surface

end
