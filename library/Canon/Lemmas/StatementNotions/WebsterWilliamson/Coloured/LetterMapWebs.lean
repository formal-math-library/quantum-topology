import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LetterSquareDown
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WordTerms

/-!
# The letters of a word as maps of webs

The maps between the cohomology of the open webs of neighbouring levels are the maps of the letters
of a coloured braid word, up to units.

## Main results

* `WebsterWilliamson.LevelWebs.exists_isLetterMap`: the maps between the rings of the webs.
-/

open Soergel Soergel.Singular Braid Braid.BraidGroup

noncomputable section

universe w

namespace WebsterWilliamson

variable {n N : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)}

namespace levelWeb

variable (hN : ∑ a, μ a = N) (I : Levels μ w) (t : Fin w.length)

include hN in
theorem sum_levelColours_eq : ∑ a, levelColours (endColours (w.take t) μ) w[t].1 (I t) a = N :=
  sum_univ_levelColours (sum_endColours μ hN _) (by
    have := (I t).2
    simp only [maxLevel] at this
    omega)

/-- The partition of the middle vertex of a letter. -/
theorem vertex_middle_eq_iff {x y : Fin N} : (levelWeb N μ w I).vertex (letterMiddle w t) x =
    (levelWeb N μ w I).vertex (letterMiddle w t) y ↔ cableBlock _ (sum_levelColours_eq hN I t) x =
      cableBlock _ (sum_levelColours_eq hN I t) y := by
  rw [← intervals_colourStarts_eq_iff]
  exact .of_eq (congrArg (fun ν ↦ intervals (colourStarts ν) x = intervals (colourStarts ν) y)
    (wordColours_letterMiddle μ w _ t))

/-- The partition of the edge on the left of the middle vertex of a letter. -/
theorem left_middle_eq_iff {x y : Fin N} :
    (levelWeb N μ w I).edge ((levelWeb N μ w I).left (letterMiddle w t)) x =
      (levelWeb N μ w I).edge ((levelWeb N μ w I).left (letterMiddle w t)) y ↔
        cableBlock _ (sum_endColours μ hN (w.take t)) x =
          cableBlock _ (sum_endColours μ hN (w.take t)) y ∧
        cableBlock _ (sum_levelColours_eq hN I t) x =
          cableBlock _ (sum_levelColours_eq hN I t) y := by
  refine (openWeb.edge_eq_iff _).trans ⟨fun h ↦ ⟨?_, ?_⟩, fun h a ha ↦ ?_⟩
  · rw [← intervals_colourStarts_eq_iff]
    have := h (letterStart w t.castSucc) (.inr (Fin.ext rfl))
    rwa [wordColours_letterStart] at this
  · exact (vertex_middle_eq_iff hN I t).1 (h (letterMiddle w t) (.inl rfl))
  · obtain ha | ha := ha
    · obtain rfl := Fin.castSucc_injective _ ha
      exact (vertex_middle_eq_iff hN I t).2 h.2
    · have ha' : a.succ = (letterMiddle w t).castSucc := ha
      obtain rfl : a = letterStart w t.castSucc :=
        Fin.ext (Nat.succ_injective (congrArg Fin.val ha'))
      rw [wordColours_letterStart]
      exact (intervals_colourStarts_eq_iff _).2 h.1

/-- The partition of the edge on the right of the middle vertex of a letter. -/
theorem right_middle_eq_iff {x y : Fin N} :
    (levelWeb N μ w I).edge ((levelWeb N μ w I).right (letterMiddle w t)) x =
      (levelWeb N μ w I).edge ((levelWeb N μ w I).right (letterMiddle w t)) y ↔
        cableBlock _ (sum_adjSwap _ (sum_endColours μ hN (w.take t)) w[t].1) x =
          cableBlock _ (sum_adjSwap _ (sum_endColours μ hN (w.take t)) w[t].1) y ∧
        cableBlock _ (sum_levelColours_eq hN I t) x =
          cableBlock _ (sum_levelColours_eq hN I t) y := by
  refine (openWeb.edge_eq_iff _).trans ⟨fun h ↦ ⟨?_, ?_⟩, fun h a ha ↦ ?_⟩
  · rw [← intervals_colourStarts_eq_iff, ← endColours_take_succ]
    have := h (letterStart w t.succ) (.inl (Fin.ext rfl))
    rwa [wordColours_letterStart] at this
  · exact (vertex_middle_eq_iff hN I t).1 (h (letterMiddle w t) (.inr rfl))
  · obtain ha | ha := ha
    · have ha' := Fin.ext_iff.1 (show a.castSucc = (letterMiddle w t).succ from ha)
      obtain rfl : a = letterStart w t.succ := Fin.ext ha'
      rw [wordColours_letterStart, Fin.val_succ, endColours_take_succ]
      exact (intervals_colourStarts_eq_iff _).2 h.1
    · have ha' : a.succ = (letterMiddle w t).succ := ha
      obtain rfl := Fin.succ_injective _ ha'
      exact (vertex_middle_eq_iff hN I t).2 h.2

end levelWeb

namespace LevelWebs

instance (I : Levels μ w) : Fintype (opened.web I).Edge :=
  inferInstanceAs (Fintype (Fin _))

variable {I J : Levels μ w} {t : Fin w.length} (h : I.IsNext t J)

/-- The index that is moved between two levels of a letter. -/
theorem index_move : ((opened.move h).index : ℕ) =
    ∑ r ∈ Finset.Iio (lo n w[t].1), endColours (w.take t) μ r + I t := rfl

include h

theorem cableBlock_index : cableBlock _ (sum_endColours μ rfl (w.take t)) (opened.move h).index =
    lo n w[t].1 := by
  have := lt_maxLevel h
  simp only [maxLevel] at this
  rw [cableBlock_eq_iff, index_move]
  omega

theorem cableBlock_adjSwap_index : cableBlock _ (sum_adjSwap _ (sum_endColours μ rfl (w.take t))
    w[t].1) (opened.move h).index = lo n w[t].1 := by
  have := lt_maxLevel h
  simp only [maxLevel] at this
  have h₀ := sum_Iio_lo (ν := endColours (w.take t) μ ∘ adjSwap n w[t].1) w[t].1 fun r hr hr' ↦
    congrArg (endColours (w.take t) μ) (adjSwap_apply_of_ne w[t].1 hr hr')
  rw [cableBlock_eq_iff, index_move, h₀, colour_swap_lo]
  omega

theorem cableBlock_level_index : cableBlock _ (levelWeb.sum_levelColours_eq rfl I t)
    (opened.move h).index = hi n w[t].1 := by
  have := lt_maxLevel h
  simp only [maxLevel] at this
  rw [cableBlock_eq_iff, index_move, sum_Iio_hi, levelColours_lo, levelColours_hi,
    sum_Iio_lo w[t].1 fun r ↦ levelColours_of_ne _ w[t].1 (I t)]
  omega

theorem cableBlock_next_index : cableBlock _ (levelWeb.sum_levelColours_eq rfl J t)
    (opened.move h).index = lo n w[t].1 := by
  rw [cableBlock_eq_iff, index_move, levelColours_lo,
    sum_Iio_lo w[t].1 fun r ↦ levelColours_of_ne _ w[t].1 (J t), h.1]
  omega

/-- In the next level, the index belongs to the first strand in the middle of the letter. -/
theorem rank_move : (opened.move h).rank = I t + 1 := by
  have key (x : Fin (∑ r, μ r)) := cableBlock_levelColours (sum_endColours μ rfl (w.take t)) rfl
    (levelWeb.sum_levelColours_eq rfl J t) (by have := (J t).2; simp only [maxLevel] at this; omega)
      x
  rw [Web.Move.rank, ← h.1, ← levelColours_lo (endColours (w.take t) μ) w[t].1 (J t),
    ← card_cableBlock _ (levelWeb.sum_levelColours_eq rfl J t)]
  refine congrArg Finset.card (Finset.filter_congr fun x _ ↦
    (levelWeb.left_middle_eq_iff rfl J t).trans ?_)
  rw [cableBlock_index h, cableBlock_next_index h]
  have := key x
  have := lo_ne_hi n w[t].1
  grind

theorem strandSize_left : (opened.web I).strandSize (opened.move h).leftEdge
    (opened.move h).index = endColours (w.take t) μ (lo n w[t].1) - I t := by
  have key (x : Fin (∑ r, μ r)) := cableBlock_levelColours (sum_endColours μ rfl (w.take t)) rfl
    (levelWeb.sum_levelColours_eq rfl I t) (by have := (I t).2; simp only [maxLevel] at this; omega)
      x
  have h₀ := card_first (lo_ne_hi n w[t].1) key
  rw [card_cableBlock, card_cableBlock, levelColours_lo] at h₀
  rw [Web.strandSize, ← h₀]
  refine congrArg Finset.card (Finset.filter_congr fun x _ ↦
    (levelWeb.left_middle_eq_iff rfl I t).trans ?_)
  rw [cableBlock_index h, cableBlock_level_index h]

theorem strandSize_right : (opened.move h).leftWeb.strandSize (opened.move h).rightEdge
    (opened.move h).index = endColours (w.take t) μ (hi n w[t].1) - I t := by
  have key (x : Fin (∑ r, μ r)) := cableBlock_levelColours
    (sum_adjSwap _ (sum_endColours μ rfl (w.take t)) w[t].1) levelColours_adjSwap.symm
      (levelWeb.sum_levelColours_eq rfl I t) (by
        have := (I t).2
        simp only [maxLevel] at this
        rw [colour_swap_lo]
        omega) x
  have h₀ := card_first (lo_ne_hi n w[t].1) key
  rw [card_cableBlock, card_cableBlock, levelColours_lo, colour_swap_lo] at h₀
  have h₁ : (opened.move h).leftWeb.edge (opened.move h).rightEdge =
      (opened.web I).edge (opened.move h).rightEdge :=
    (opened.web I).splitEdge_of_ne _ _ (opened.move h).left_ne_right'.symm
  refine (congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)).trans h₀
  rw [h₁]
  refine (levelWeb.right_middle_eq_iff rfl I t).trans ?_
  rw [cableBlock_adjSwap_index h, cableBlock_level_index h]

theorem vertex_eq_index_iff (x : Fin (∑ r, μ r)) :
    (opened.web I).vertex ((opened.move h).vertex (opened.move h).center) x =
      (opened.web I).vertex ((opened.move h).vertex (opened.move h).center) (opened.move h).index ↔
        x ∈ indexRange _ (∑ r ∈ Finset.Iio (lo n w[t].1), endColours (w.take t) μ r + I t)
          (∑ r ∈ Finset.Iio (lo n w[t].1), endColours (w.take t) μ r +
            endColours (w.take t) μ (lo n w[t].1) + endColours (w.take t) μ (hi n w[t].1)) := by
  have := (I t).2
  simp only [maxLevel] at this
  refine (levelWeb.vertex_middle_eq_iff rfl I t).trans ?_
  rw [cableBlock_level_index h, cableBlock_eq_iff, sum_Iio_hi, levelColours_lo, levelColours_hi,
    sum_Iio_lo w[t].1 fun r ↦ levelColours_of_ne _ w[t].1 (I t), indexRange, Finset.mem_filter_univ]
  omega

variable {R : Type} [CommRing R] [IsDomain R]

/-- The classes of the edges come from the webs of both levels. -/
theorem ringMap_edgeClass_eq (x : Fin (2 * w.length + 2)) {p : MvPolynomial (Fin (∑ r, μ r)) R}
    (hp : p ∈ blockInvariants R ((levelWeb _ μ w I).edge x))
    (hp' : p ∈ blockInvariants R ((levelWeb _ μ w J).edge x)) :
    (opened.move h).toOld.ringMap R ((levelWeb _ μ w I).edgeClass R x ⟨p, hp⟩) =
      (opened.move h).target.ringMap R ((levelWeb _ μ w J).edgeClass R x ⟨p, hp'⟩) :=
  have := blockInvariants_mono ((opened.move h).toOld.edge_eq x) hp
  ((opened.move h).toOld.ringMap_edgeClass x ⟨p, hp⟩ this).trans
    ((opened.move h).target.ringMap_edgeClass x ⟨p, hp'⟩ this).symm

omit h

variable {k : Type} [Field k] {T : QuotientStack.FlagTheory.{w} k R}
  (u : T.UnitClass) (D : T.PivotImage)

variable (μ w) in
/-- **The maps of the letters**, between the rings of the open webs, are the maps of the complexes
of the crossings, up to units. -/
theorem exists_isLetterMap : ∃ c : Fin w.length → ℕ → Rˣ, ∀ t (I J : Levels μ w), I.IsStep t J →
    IsLetterMap t (.id R _) (.id R _) ((if w[t].2 then c t (J t) else 1) •
      (u.ringEquiv (isOpen_openWeb _)).symm.toLinearMap ∘ₗ opened.letterMap D t I J ∘ₗ
        (u.ringEquiv (isOpen_openWeb _)).toLinearMap) := by
  let c (t : Fin w.length) (i : ℕ) : Rˣ := (-1) ^ (indexRange (∑ r, μ r)
    (∑ r ∈ Finset.Iio (lo n w[t].1), endColours (w.take t) μ r + i + 1)
    (∑ r ∈ Finset.Iio (lo n w[t].1), endColours (w.take t) μ r +
      endColours (w.take t) μ (lo n w[t].1) + endColours (w.take t) μ (hi n w[t].1))).card
  refine ⟨c, fun t I J h ↦ ?_⟩
  rw [Levels.IsStep] at h
  obtain hw | hw := Bool.eq_false_or_eq_true w[t].2
  · rw [if_pos hw] at h
    have hf : opened.letterMap D t I J = (opened.move h).raise D := by
      rw [letterMap, WebsterWilliamson.letterMap, if_pos hw, dif_pos h]
    rw [hf, if_pos hw]
    change IsLetterMap t _ _
      (c t (J t) • (opened.move h).raiseRing u D (isOpen_openWeb _) (isOpen_openWeb _))
    refine ⟨fun x _ _ p hp hp' v ↦ ?_, fun hw' ↦ ?_, fun _ i hI hJ ha hb θ θ' hθ hθ' x ↦ ?_⟩
    · exact (congrArg (c t (J t) • ·) ((opened.move h).raiseRing_mul u D _ _
        (ringMap_edgeClass_eq h x hp' hp) v)).trans (mul_smul_comm ..).symm
    · exact absurd hw' (ne_false_of_eq_true hw)
    · subst hJ
      refine (congrArg (c t (J t) • ·) ((opened.move h).raiseRing_eq_squareDown u D _ _ ha hb
        (index_move h) (strandSize_left h) (strandSize_right h) (vertex_eq_index_iff h) hθ' hθ
          x)).trans ?_
      rw [Units.smul_def, smul_smul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
        ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  · rw [if_neg (ne_true_of_eq_false hw)] at h
    have hf : opened.letterMap D t I J = (opened.move h).lower T := by
      rw [letterMap, WebsterWilliamson.letterMap, if_neg (ne_true_of_eq_false hw), dif_pos h]
    rw [hf, if_neg (ne_true_of_eq_false hw), one_smul]
    change IsLetterMap t _ _ ((opened.move h).lowerRing u (isOpen_openWeb _) (isOpen_openWeb _))
    refine ⟨fun x _ _ p hp hp' ↦ (opened.move h).lowerRing_mul u _ _
      (ringMap_edgeClass_eq h x hp hp'), fun _ i hI hJ ha hb θ θ' hθ hθ' x ↦ ?_, fun hw' ↦ ?_⟩
    · subst hI
      exact (opened.move h).lowerRing_eq_squareUp u _ _ ha hb (index_move h) (rank_move h) hθ hθ' x
    · exact absurd hw' (ne_true_of_eq_false hw)

end LevelWebs

end WebsterWilliamson
