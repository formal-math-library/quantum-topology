import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LetterMapWebs
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LevelClosing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.StrandsLevels

/-!
# The maps of the letters after the outer strands are split

The maps between the levels of a coloured braid word do not change the outer edges of the open webs.
After the strands of these edges are split, they are still the maps of the complexes of the
crossings.

## Main results

* `WebsterWilliamson.LevelWebs.exists_isStrandsMap`
-/

open Soergel Soergel.Singular Braid Braid.BraidGroup

noncomputable section

universe w

namespace WebsterWilliamson.LevelWebs

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)} {R : Type} [CommRing R]
  [IsDomain R]

instance (I : Levels μ w) : Fintype ((opened.flagsAt outerEdges).web I).Edge :=
  inferInstanceAs (Fintype (Fin _))

section Next

variable {I J : Levels μ w} {t : Fin w.length} (h : I.IsNext t J)

/-- The move between two levels, after the strands of the outer edges are split. -/
abbrev strandsMove : ((opened.flagsAt outerEdges).web I).Move ((opened.flagsAt outerEdges).web J) :=
  (opened.flagsAt outerEdges).move h

/-- The map to the move before the strands are split. -/
abbrev fromStrands : (strandsMove h).Hom (opened.move h) :=
  (opened.move h).fromFlagsAt (outerEdges.mem_iff h) (outerEdges.left_notMem h)
    (outerEdges.right_notMem h)

theorem rank_strandsMove : (strandsMove h).rank = I t + 1 :=
  (fromStrands h).rank_eq.trans (rank_move h)

/-- The strands of the middle edges of a letter are not split. -/
theorem edge_leftEdge : (strandsWeb _ μ w I).edge (opened.move h).leftEdge =
    (opened.web I).edge (opened.move h).leftEdge :=
  Web.flagsAt_edge_of_notMem fun h' ↦ outerEdges.left_notMem h ((outerEdges.mem_iff h _).1 h')

theorem edge_rightEdge : (strandsWeb _ μ w I).edge (opened.move h).rightEdge =
    (opened.web I).edge (opened.move h).rightEdge :=
  Web.flagsAt_edge_of_notMem fun h' ↦ outerEdges.right_notMem h ((outerEdges.mem_iff h _).1 h')

theorem strandSize_left_strandsMove : ((opened.flagsAt outerEdges).web I).strandSize
    (strandsMove h).leftEdge (strandsMove h).index = endColours (w.take t) μ (lo n w[t].1) - I t :=
  ((fromStrands h).strandSize_leftEdge fun i j hij ↦
    (congrFun (edge_leftEdge h) i).trans (hij.trans (congrFun (edge_leftEdge h) j).symm)).symm.trans
    (strandSize_left h)

theorem strandSize_right_strandsMove : (strandsMove h).leftWeb.strandSize
    (strandsMove h).rightEdge (strandsMove h).index =
      endColours (w.take t) μ (hi n w[t].1) - I t :=
  ((fromStrands h).strandSize_rightEdge fun i j hij ↦
    (congrFun (edge_rightEdge h) i).trans
      (hij.trans (congrFun (edge_rightEdge h) j).symm)).symm.trans (strandSize_right h)

/-- The classes of the edges come from the webs of both levels. -/
theorem ringMap_edgeClass_strandsMove (x : Fin (2 * w.length + 2))
    {p : MvPolynomial (Fin (∑ r, μ r)) R} (hp : p ∈ blockInvariants R ((strandsWeb _ μ w I).edge x))
    (hp' : p ∈ blockInvariants R ((strandsWeb _ μ w J).edge x)) :
    (strandsMove h).toOld.ringMap R ((strandsWeb _ μ w I).edgeClass R x ⟨p, hp⟩) =
      (strandsMove h).target.ringMap R ((strandsWeb _ μ w J).edgeClass R x ⟨p, hp'⟩) :=
  have := blockInvariants_mono ((strandsMove h).toOld.edge_eq x) hp
  ((strandsMove h).toOld.ringMap_edgeClass x ⟨p, hp⟩ this).trans
    ((strandsMove h).target.ringMap_edgeClass x ⟨p, hp'⟩ this).symm

omit h in
theorem inner_edgeClass (x : Fin (2 * w.length + 2)) {p : MvPolynomial (Fin (∑ r, μ r)) R}
    (hp : p ∈ blockInvariants R ((levelWeb _ μ w I).edge x)) :
    strandsWeb.inner R I ((levelWeb _ μ w I).edgeClass R x ⟨p, hp⟩) =
      (strandsWeb _ μ w I).edgeClass R x ⟨p, blockInvariants_mono
        (((levelWeb _ μ w I).fromFlagsAt _).edge_eq x) hp⟩ :=
  ((levelWeb _ μ w I).fromFlagsAt _).ringMap_edgeClass x ⟨p, hp⟩ _

end Next

variable {k : Type} [Field k] {T : QuotientStack.FlagTheory.{w} k R} (u : T.UnitClass)
  (D : T.PivotImage)

variable (μ w) in
/-- **The maps of the letters** after the strands of the outer edges are split. -/
theorem exists_isStrandsMap : ∃ c : Fin w.length → ℕ → Rˣ, ∀ t (I J : Levels μ w), I.IsStep t J →
    IsStrandsMap t (.id R _) (.id R _) ((if w[t].2 then c t (J t) else 1) •
      (u.ringEquiv (isOpen_flagsAt_outerEdges J)).symm.toLinearMap ∘ₗ
        (opened.flagsAt outerEdges).letterMap D t I J ∘ₗ
          (u.ringEquiv (isOpen_flagsAt_outerEdges I)).toLinearMap) := by
  let c (t : Fin w.length) (i : ℕ) : Rˣ := (-1) ^ (indexRange (∑ r, μ r)
    (∑ r ∈ Finset.Iio (lo n w[t].1), endColours (w.take t) μ r + i + 1)
    (∑ r ∈ Finset.Iio (lo n w[t].1), endColours (w.take t) μ r +
      endColours (w.take t) μ (lo n w[t].1) + endColours (w.take t) μ (hi n w[t].1))).card
  refine ⟨c, fun t I J h ↦ ?_⟩
  rw [Levels.IsStep] at h
  obtain hw | hw := Bool.eq_false_or_eq_true w[t].2
  · rw [if_pos hw] at h
    have hf : (opened.flagsAt outerEdges).letterMap D t I J = (strandsMove h).raise D := by
      rw [letterMap, WebsterWilliamson.letterMap, if_pos hw, dif_pos h]
    rw [hf, if_pos hw]
    change IsStrandsMap t _ _ (c t (J t) • (strandsMove h).raiseRing u D
      (isOpen_flagsAt_outerEdges J) (isOpen_flagsAt_outerEdges I))
    have hm (x : Fin (2 * w.length + 2)) (p) (hp hp') :
        ((strandsWeb _ μ w I).edgeClass R x ⟨p, hp⟩, (strandsWeb _ μ w J).edgeClass R x ⟨p, hp'⟩) ∈
          multipliers (c t (J t) • (strandsMove h).raiseRing u D (isOpen_flagsAt_outerEdges J)
            (isOpen_flagsAt_outerEdges I)) := fun v ↦
      (congrArg (c t (J t) • ·) ((strandsMove h).raiseRing_mul u D _ _
        (ringMap_edgeClass_strandsMove h x hp' hp) v)).trans (mul_smul_comm ..).symm
    refine ⟨⟨fun x _ _ p hp hp' ↦ ?_, fun hw' ↦ absurd hw' (ne_false_of_eq_true hw),
      fun _ i hI hJ ha hb θ θ' hθ hθ' x ↦ ?_⟩, fun s ↦ hm _ _ _ _, fun s ↦ hm _ _ _ _⟩
    · exact (congrArg (· ∈ multipliers _) (congrArg₂ Prod.mk (inner_edgeClass x hp)
        (inner_edgeClass x hp'))).mpr (hm _ _ _ _)
    · subst hJ
      refine (congrArg (c t (J t) • ·) ((strandsMove h).raiseRing_eq_squareDown u D _ _ ha hb
        (index_move h) (strandSize_left_strandsMove h) (strandSize_right_strandsMove h)
          (vertex_eq_index_iff h) (hθ'.of_ringMap _) (hθ.of_ringMap _) x)).trans ?_
      rw [Units.smul_def, smul_smul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
        ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  · rw [if_neg (ne_true_of_eq_false hw)] at h
    have hf : (opened.flagsAt outerEdges).letterMap D t I J = (strandsMove h).lower T := by
      rw [letterMap, WebsterWilliamson.letterMap, if_neg (ne_true_of_eq_false hw), dif_pos h]
    rw [hf, if_neg (ne_true_of_eq_false hw), one_smul]
    change IsStrandsMap t _ _ ((strandsMove h).lowerRing u (isOpen_flagsAt_outerEdges I)
      (isOpen_flagsAt_outerEdges J))
    have hm (x : Fin (2 * w.length + 2)) (p) (hp hp') :
        ((strandsWeb _ μ w I).edgeClass R x ⟨p, hp⟩, (strandsWeb _ μ w J).edgeClass R x ⟨p, hp'⟩) ∈
          multipliers ((strandsMove h).lowerRing u (isOpen_flagsAt_outerEdges I)
            (isOpen_flagsAt_outerEdges J)) :=
      (strandsMove h).lowerRing_mul u _ _ (ringMap_edgeClass_strandsMove h x hp hp')
    refine ⟨⟨fun x _ _ p hp hp' ↦ ?_, fun _ i hI hJ ha hb θ θ' hθ hθ' x ↦ ?_,
      fun hw' ↦ absurd hw' (ne_true_of_eq_false hw)⟩, fun s ↦ hm _ _ _ _, fun s ↦ hm _ _ _ _⟩
    · exact (congrArg (· ∈ multipliers _) (congrArg₂ Prod.mk (inner_edgeClass x hp)
        (inner_edgeClass x hp'))).mpr (hm _ _ _ _)
    · subst hI
      exact (strandsMove h).lowerRing_eq_squareUp u _ _ ha hb (index_move h) (rank_strandsMove h)
        (hθ.of_ringMap _) (hθ'.of_ringMap _) x

end WebsterWilliamson.LevelWebs
