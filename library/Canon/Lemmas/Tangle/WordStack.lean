import Canon.Lemmas.Tangle.EndRays
import Canon.Lemmas.Tangle.FramedStacking
import Canon.Lemmas.Tangle.FramedStraighten
import Canon.Lemmas.Tangle.FramedTensorIsotopy
import Canon.Lemmas.Tangle.FramedTensorUnit
import Canon.Lemmas.Tangle.LevelCut
import Canon.Lemmas.Tangle.MorseWordInvariance
import Canon.Lemmas.Tangle.MorseWordPieces
import Canon.Lemmas.Tangle.MorseWordStandard

/-!
# Every typed word of slabs is the word of a framed tangle

A word of slabs in the generators of `TangleB.RibbonCat.sig` that is a path from the sign word
`v` to the sign word `w` is read on the diagram of a framed tangle from `v` to `w`
(`TangleB.exists_isMorseWord_of_isPath`).  The tangle carries the blackboard framing and its arcs
are vertical near their end points, so that it is in the normal form in which framed tangles are
stacked.

The tangle is built by induction on the word.  One slab is read on the elementary tangle of its
generator between vertical strands (`TangleB.exists_isMorseWord_slab`).  Two framed tangles in
normal form, the word on the bottom line of the first being the word on the top line of the
second, are stacked without changing their words
(`FramedTangleB.exists_isotopic_isProduct_isMorseWord`): the width of the upper one is rescaled
so that the end points match, both are reparametrised so that their ends are straight, and they
are glued.

## Main results

* `TangleB.IsProduct.hasVerticalEnds`, `TangleB.tensor_hasVerticalEnds`: products and tensor
  products of tangles with vertical ends have vertical ends.
* `FramedTangleB.isBlackboard_iff_forall_mem_framing`: the blackboard framing in terms of the
  framing as a set of points with vectors.
* `FramedTangleB.exists_isotopic_isProduct_isMorseWord`,
  `FramedTangleB.exists_isProduct_isMorseWord`: stacking two framed tangles in normal form.
* `TangleB.exists_isMorseWord_slab`: the framed tangle of one slab.
* `TangleB.exists_isMorseWord_of_isPath`: the framed tangle of a typed word of slabs.
-/

open Set Autonomous.WordCat

namespace TangleB

variable {a c a₁ c₁ a₂ c₂ : ℕ}

/-! ### Vertical ends -/

/-- A tangle whose arcs are upright has vertical ends. -/
theorem hasVerticalEnds_of_isUpright {T : TangleB a c} {b₀ b₁ : Fin a → Bool}
    (h : ∀ i, Curve.IsUpright (T.arc i) (b₀ i) (b₁ i)) : T.HasVerticalEnds :=
  (hasStraightEnds_of_isUpright h).hasVerticalEnds fun i => by
    rw [(h i).deriv_zero, (h i).deriv_one]
    exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- Two tangles with vertical ends, side by side, form a tangle with vertical ends. -/
theorem tensor_hasVerticalEnds {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    (h : T₁.height = T₂.height) (h₁ : T₁.HasVerticalEnds) (h₂ : T₂.HasVerticalEnds) :
    (tensor T₁ T₂ h).HasVerticalEnds := by
  intro i
  induction i using Fin.addCases with
  | left i =>
    rw [tensor_arc_castAdd]
    exact h₁ i
  | right i =>
    rw [tensor_arc_natAdd]
    obtain ⟨ε, hε, hc⟩ := h₂ i
    refine ⟨ε, hε, fun t ht => ?_⟩
    rw [deriv_add_const]
    exact hc t ht

/-- A product of two tangles with vertical ends has vertical ends. -/
theorem IsProduct.hasVerticalEnds {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂} {T : TangleB a c}
    (h : IsProduct T₁ T₂ T) (h₁ : T₁.HasVerticalEnds) (h₂ : T₂.HasVerticalEnds) :
    T.HasVerticalEnds := by
  obtain ⟨-, -, hh, -, hoc⟩ := h
  obtain ⟨δ₁, hδ₁, H₁⟩ := (h₁.isVerticalAt (Or.inr rfl)).exists_forall_orientedCarrier
  obtain ⟨δ₂, hδ₂, H₂⟩ := (h₂.isVerticalAt (Or.inl rfl)).exists_forall_orientedCarrier
  refine hasVerticalEnds_of_isVerticalAt ?_ ?_
  · refine ⟨min δ₂ T₂.height, lt_min hδ₂ T₂.height_pos, fun j hj hlt => ?_⟩
    have hj' := T.jets_subset_orientedCarrier hj
    rw [hoc] at hj'
    rw [sub_zero] at hlt
    rcases hj' with hj' | ⟨q, hq, rfl⟩
    · have h3 := H₂ j hj' (by rw [sub_zero]; exact hlt.trans_le (min_le_left _ _))
      exact ⟨h3.1, h3.2.1, h3.2.2⟩
    · exfalso
      have h0 := (T₁.snd_snd_mem_Icc_of_mem_orientedCarrier hq).1
      have h4 : |q.1.2.2 + T₂.height| < min δ₂ T₂.height := hlt
      have h5 := (abs_lt.1 h4).2
      linarith [min_le_right δ₂ T₂.height]
  · refine ⟨min δ₁ T₁.height, lt_min hδ₁ T₁.height_pos, fun j hj hlt => ?_⟩
    have hj' := T.jets_subset_orientedCarrier hj
    rw [hoc] at hj'
    rw [hh] at hlt
    rcases hj' with hj' | ⟨q, hq, rfl⟩
    · exfalso
      have h0 := (T₂.snd_snd_mem_Icc_of_mem_orientedCarrier hj').2
      have h5 := (abs_lt.1 hlt).1
      linarith [min_le_right δ₁ T₁.height]
    · have h4 : |q.1.2.2 + T₂.height - (T₁.height + T₂.height)| < min δ₁ T₁.height := hlt
      rw [add_sub_add_right_eq_sub] at h4
      have h3 := H₁ q hq (h4.trans_le (min_le_left _ _))
      refine ⟨?_, h3.2.1, h3.2.2⟩
      show q.1.2.1 + 0 = 0
      rw [add_zero]
      exact h3.1

end TangleB

namespace FramedTangleB

variable {a c a₁ c₁ a₂ c₂ : ℕ}

/-! ### The blackboard framing as a set of points with vectors -/

/-- A framed tangle carries the blackboard framing exactly when all the vectors of its framing
are `(0, -1, 0)`. -/
theorem isBlackboard_iff_forall_mem_framing {T : FramedTangleB a c} :
    T.IsBlackboard ↔ ∀ q ∈ T.framing, q.2 = (0, -1, 0) := by
  constructor
  · rintro h q (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · exact h.1 i t ht
    · exact h.2 j t
  · intro h
    exact ⟨fun i t ht => h _ (Or.inl ⟨i, t, ht, rfl⟩), fun j t => h _ (Or.inr ⟨j, t, rfl⟩)⟩

/-- The framed vertical strands carry the blackboard framing. -/
theorem strands_isBlackboard (v : List Bool) : (strands v).IsBlackboard :=
  ⟨fun _ _ _ => rfl, fun j => j.elim0⟩

/-- A rescaling of the box keeps the blackboard framing. -/
theorem IsBlackboard.rescale {T : FramedTangleB a c} (h : T.IsBlackboard) {f g : ℝ → ℝ}
    (hf : TangleB.IsIncrDiffeo f) (hg : TangleB.IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    (T.rescale f g hf hg hf0 hg0).IsBlackboard := by
  refine ⟨fun i t ht => ?_, fun j t => ?_⟩
  · show (deriv f (T.arc i t).1 * (T.arcFrame i t).1, (T.arcFrame i t).2.1,
      deriv g (T.arc i t).2.2 * (T.arcFrame i t).2.2) = (0, -1, 0)
    rw [h.1 i t ht]
    simp
  · show (deriv f (T.circle j t).1 * (T.circleFrame j t).1, (T.circleFrame j t).2.1,
      deriv g (T.circle j t).2.2 * (T.circleFrame j t).2.2) = (0, -1, 0)
    rw [h.2 j t]
    simp

/-- A change of parametrisation keeps the blackboard framing. -/
theorem IsBlackboard.of_isReparam {T T' : FramedTangleB a c} (h : T.IsBlackboard)
    (hr : T.IsReparam T') : T'.IsBlackboard := by
  rw [isBlackboard_iff_forall_mem_framing] at h ⊢
  rw [← hr.framing_eq]
  exact h

/-- A product of two framed tangles with the blackboard framing carries the blackboard
framing. -/
theorem IsProduct.isBlackboard {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
    {T : FramedTangleB a c} (h : T₁.IsProduct T₂ T) (h₁ : T₁.IsBlackboard)
    (h₂ : T₂.IsBlackboard) : T.IsBlackboard := by
  rw [isBlackboard_iff_forall_mem_framing] at h₁ h₂ ⊢
  rw [h.2]
  rintro q (hq | ⟨q', hq', rfl⟩)
  · exact h₂ q hq
  · exact h₁ q' hq'

/-! ### Stacking framed tangles in normal form -/

/-- **Stacking keeps the words, up to isotopy of the factors.**  Let two framed tangles carry
the blackboard framing and have arcs that are vertical near their end points, and let the word
of signs on the bottom line of the first be the word on the top line of the second.  Then the
two are isotopic to framed tangles that have a product, the first on top of the second; the
product carries the blackboard framing, has vertical ends, and its diagram reads the word of
the second followed by the word of the first. -/
theorem exists_isotopic_isProduct_isMorseWord {T₁ : FramedTangleB a₁ c₁}
    {T₂ : FramedTangleB a₂ c₂} (h : T₁.botWord = T₂.topWord) (hb₁ : T₁.IsBlackboard)
    (hv₁ : T₁.toTangleB.HasVerticalEnds) (hb₂ : T₂.IsBlackboard)
    (hv₂ : T₂.toTangleB.HasVerticalEnds) {W₁ W₂ : List (Slab TangleB.RibbonCat.sig)}
    (hW₁ : T₁.toTangleB.IsMorseWord W₁) (hW₂ : T₂.toTangleB.IsMorseWord W₂) :
    ∃ (S₁ : FramedTangleB a₁ c₁) (S₂ : FramedTangleB a₂ c₂) (m n : ℕ) (T : FramedTangleB m n),
      T₁.IsotopicB S₁ ∧ T₂.IsotopicB S₂ ∧ S₁.IsProduct S₂ T ∧ T.IsBlackboard ∧
        T.toTangleB.HasVerticalEnds ∧ T.toTangleB.IsMorseWord (W₂ ++ W₁) := by
  -- the width of the first is rescaled so that the end points match
  obtain ⟨f, hf, hf0, hfw, hm⟩ := TangleB.exists_isIncrDiffeo_ends_match T₁.toTangleB T₂.toTangleB h
  obtain ⟨R, hR, hRw, hRv, hRb, hRW, hRarc⟩ : ∃ R : FramedTangleB a₁ c₁, T₁.IsRescaling R ∧
      R.width = f T₁.width ∧ R.toTangleB.HasVerticalEnds ∧ R.IsBlackboard ∧
      R.toTangleB.IsMorseWord W₁ ∧
      ∀ i t, R.arc i t = (f (T₁.arc i t).1, (T₁.arc i t).2.1, (T₁.arc i t).2.2) :=
    ⟨T₁.rescale f (fun t => t) hf TangleB.isIncrDiffeo_id hf0 rfl,
      isRescaling_rescale T₁ hf TangleB.isIncrDiffeo_id hf0 rfl, rfl,
      hv₁.rescale hf TangleB.isIncrDiffeo_id hf0 rfl,
      hb₁.rescale hf TangleB.isIncrDiffeo_id hf0 rfl,
      hW₁.rescale hf TangleB.isIncrDiffeo_id hf0 rfl, fun _ _ => rfl⟩
  have hend : ∀ (x' : ℝ) (s : Bool),
      (∃ i, R.arc i (if s = false then 0 else 1) = (x', 0, 0)) ↔
        ∃ i, T₂.arc i (if s = true then 0 else 1) = (x', 0, T₂.height) := by
    intro x' s
    obtain ⟨x, rfl⟩ := hf.surjective x'
    rw [← hm x s]
    refine exists_congr fun i => ?_
    rw [hRarc]
    constructor
    · intro e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact Prod.ext (hf.strictMono.injective e1) e2
    · intro e
      rw [e]
  -- both are reparametrised so that their ends are straight
  obtain ⟨S₁, hRS₁, hs₁, hvS₁, hbS₁, he₁⟩ :=
    R.exists_isReparam_hasStraightEnds hRv hRb.hasBlackboardEnds
  obtain ⟨S₂, hTS₂, hs₂, hvS₂, hbS₂, he₂⟩ :=
    T₂.exists_isReparam_hasStraightEnds hv₂ hb₂.hasBlackboardEnds
  have hh : S₂.height = T₂.height := hTS₂.toTangleB.height_eq.symm
  have hw : S₁.width = S₂.width :=
    hRS₁.toTangleB.width_eq.symm.trans (hRw.trans (hfw.trans hTS₂.toTangleB.width_eq))
  have hends := TangleB.ends_iff_of_hasStraightEnds hs₁ hs₂ hvS₁.deriv_ends hvS₂.deriv_ends
    (fun x => by
      simp only [fun i => (he₁ i).1, fun i => (he₂ i).2, hh]
      simpa using hend x false)
    (fun x => by
      simp only [fun i => (he₁ i).2, fun i => (he₂ i).1, hh]
      simpa using hend x true)
  -- and they are glued
  obtain ⟨m, n, T, -, -, hP⟩ := exists_isProduct hw hends hs₁ hs₂ hbS₁ hbS₂
  have hS₁W : S₁.toTangleB.IsMorseWord W₁ :=
    hRW.of_orientedCarrier_eq hRS₁.toTangleB.width_eq hRS₁.toTangleB.height_eq
      hRS₁.toTangleB.orientedCarrier_eq.symm
  have hS₂W : S₂.toTangleB.IsMorseWord W₂ :=
    hW₂.of_orientedCarrier_eq hTS₂.toTangleB.width_eq hTS₂.toTangleB.height_eq
      hTS₂.toTangleB.orientedCarrier_eq.symm
  exact ⟨S₁, S₂, m, n, T, ⟨R, hR, hRS₁.fixedEndIsotopic⟩, hTS₂.fixedEndIsotopic.isotopic, hP,
    hP.isBlackboard (hRb.of_isReparam hRS₁) (hb₂.of_isReparam hTS₂),
    hP.1.hasVerticalEnds hvS₁ hvS₂, hP.1.isMorseWord hS₁W hS₂W⟩

/-- **Stacking keeps the words.**  Let two framed tangles carry the blackboard framing and have
arcs that are vertical near their end points, and let the word of signs on the bottom line of
the first be the word on the top line of the second.  Then some framed tangle with the blackboard
framing and vertical ends goes from the bottom word of the second to the top word of the first,
and its diagram reads the word of the second followed by the word of the first. -/
theorem exists_isProduct_isMorseWord {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
    (h : T₁.botWord = T₂.topWord) (hb₁ : T₁.IsBlackboard) (hv₁ : T₁.toTangleB.HasVerticalEnds)
    (hb₂ : T₂.IsBlackboard) (hv₂ : T₂.toTangleB.HasVerticalEnds)
    {W₁ W₂ : List (Slab TangleB.RibbonCat.sig)} (hW₁ : T₁.toTangleB.IsMorseWord W₁)
    (hW₂ : T₂.toTangleB.IsMorseWord W₂) :
    ∃ (m n : ℕ) (T : FramedTangleB m n), T.IsBlackboard ∧ T.toTangleB.HasVerticalEnds ∧
      T.botWord = T₂.botWord ∧ T.topWord = T₁.topWord ∧ T.toTangleB.IsMorseWord (W₂ ++ W₁) := by
  obtain ⟨S₁, S₂, m, n, T, i₁, i₂, hP, hb, hv, hW⟩ :=
    exists_isotopic_isProduct_isMorseWord h hb₁ hv₁ hb₂ hv₂ hW₁ hW₂
  exact ⟨m, n, T, hb, hv, hP.1.botWord_eq.trans i₂.freeEndIsotopic.botWord_eq.symm,
    hP.1.topWord_eq.trans i₁.freeEndIsotopic.topWord_eq.symm, hW⟩

end FramedTangleB

namespace TangleB

/-! ### The framed tangle of a word -/

/-- A generator is the word of its elementary framed tangle: a crossing, a cup or a cap, in
the box of height `1`, with the blackboard framing and vertical ends. -/
theorem exists_isMorseWord_gen (g : Gen RibbonCat.sig) :
    ∃ (a c : ℕ) (T : FramedTangleB a c), T.IsBlackboard ∧ T.toTangleB.HasVerticalEnds ∧
      T.height = 1 ∧ T.HasEnds g.dom g.cod ∧ T.toTangleB.IsMorseWord [⟨[], g, []⟩] := by
  rcases g with ⟨p, s, t⟩ | s | s
  · exact ⟨_, _, FramedTangleB.crossing p (!s) (!t), ⟨fun _ _ _ => rfl, fun j => j.elim0⟩,
      hasVerticalEnds_of_isUpright (isUpright_crossing_arc p (!s) (!t)), rfl,
      ⟨(crossing_botWord p (!s) (!t)).trans (by simp [Gen.dom]),
        (crossing_topWord p (!s) (!t)).trans (by simp [Gen.cod])⟩,
      isMorseWord_crossing p s t⟩
  · exact ⟨_, _, FramedTangleB.cup s, ⟨fun _ _ _ => rfl, fun j => j.elim0⟩,
      hasVerticalEnds_of_isUpright (isUpright_cup_arc s), rfl,
      ⟨cup_botWord s, cup_topWord s⟩, isMorseWord_cup s⟩
  · exact ⟨_, _, FramedTangleB.cap s, ⟨fun _ _ _ => rfl, fun j => j.elim0⟩,
      hasVerticalEnds_of_isUpright (isUpright_cap_arc s), rfl,
      ⟨cap_botWord s, cap_topWord s⟩, isMorseWord_cap s⟩

/-- A slab is the word of a framed tangle with the blackboard framing and vertical ends: the
elementary tangle of its generator between the vertical strands of its two words. -/
theorem exists_isMorseWord_slab (s : Slab RibbonCat.sig) :
    ∃ (a c : ℕ) (T : FramedTangleB a c), T.IsBlackboard ∧ T.toTangleB.HasVerticalEnds ∧
      T.HasEnds s.src s.tgt ∧ T.toTangleB.IsMorseWord [s] := by
  obtain ⟨L, g, R⟩ := s
  obtain ⟨a₀, c₀, G, hGb, hGv, hG1, hGe, hGW⟩ := exists_isMorseWord_gen g
  have h₁ : (FramedTangleB.strands L).height = G.height := hG1.symm
  have hA := FramedTangleB.isTensor_tensor (FramedTangleB.strands L) G h₁
  have h₂ : ((FramedTangleB.strands L).tensor G h₁).height = (FramedTangleB.strands R).height := rfl
  have hB := FramedTangleB.isTensor_tensor ((FramedTangleB.strands L).tensor G h₁)
    (FramedTangleB.strands R) h₂
  refine ⟨_, _, ((FramedTangleB.strands L).tensor G h₁).tensor (FramedTangleB.strands R) h₂,
    FramedTangleB.tensor_isBlackboard
      (FramedTangleB.tensor_isBlackboard (FramedTangleB.strands_isBlackboard L) hGb h₁)
      (FramedTangleB.strands_isBlackboard R) h₂,
    tensor_hasVerticalEnds h₂ (tensor_hasVerticalEnds h₁ (strands_hasVerticalEnds L) hGv)
      (strands_hasVerticalEnds R), ?_, ?_⟩
  · have e := hB.hasEnds (hA.hasEnds (FramedTangleB.strands_hasEnds L) hGe)
      (FramedTangleB.strands_hasEnds R)
    simpa [Slab.src, Slab.tgt] using e
  · have e := hB.1.isMorseWord_of_right (hA.1.isMorseWord_of_left (isMorseWord_strands L) hGW)
      (isMorseWord_strands R)
    rw [show (FramedTangleB.strands L).toTangleB.botWord = L from strands_botWord L,
      show (FramedTangleB.strands R).toTangleB.botWord = R from strands_botWord R] at e
    simpa [Slab.addLeft, Slab.addRight] using e

/-- Every typed word of slabs is the word of a framed tangle in the blackboard
framing that is vertical near its end points. -/
theorem exists_isMorseWord_of_isPath {v w : List Bool} (W : List (Slab RibbonCat.sig))
    (h : IsPath v W w) :
    ∃ (a c : ℕ) (T : FramedTangleB a c), T.IsBlackboard ∧ T.toTangleB.HasVerticalEnds ∧
      T.HasEnds v w ∧ T.toTangleB.IsMorseWord W := by
  induction W generalizing v with
  | nil =>
    obtain rfl : v = w := h
    exact ⟨_, _, FramedTangleB.strands v, FramedTangleB.strands_isBlackboard v,
      strands_hasVerticalEnds v, FramedTangleB.strands_hasEnds v, isMorseWord_strands v⟩
  | cons s W ih =>
    obtain ⟨rfl, h'⟩ := h
    obtain ⟨a₁, c₁, T₁, hb₁, hv₁, he₁, hW₁⟩ := ih h'
    obtain ⟨a₂, c₂, T₂, hb₂, hv₂, he₂, hW₂⟩ := exists_isMorseWord_slab s
    obtain ⟨m, n, T, hb, hv, hbot, htop, hW⟩ :=
      FramedTangleB.exists_isProduct_isMorseWord (he₁.1.trans he₂.2.symm) hb₁ hv₁ hb₂ hv₂ hW₁ hW₂
    exact ⟨m, n, T, hb, hv, ⟨hbot.trans he₂.1, htop.trans he₁.2⟩, hW⟩

end TangleB
