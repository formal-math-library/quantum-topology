import Canon.Lemmas.Tangle.FramedFlip
import Canon.Lemmas.Tangle.FramedRound
import Canon.Tangle.FramedElementary

/-!
# Curls of framed tangles for all crossings, sides and directions

A curl on a vertical strand (a cup, a crossing and a cap that make the strand cross itself
once) with the blackboard framing is isotopic to the strand whose framing makes one full turn.
`Canon.Lemmas.Tangle.FramedRound` proves this for the curl to the right with the crossing `X₊`
on a strand directed downwards. The mirror image and the reflections of framed tangles
(`Canon.Lemmas.Tangle.FramedFlip`) carry that one isotopy to the other seven curls: the turn is
right-handed for `X₊` and left-handed for `X₋`, on whichever side the curl lies and whichever
way the strand is directed. Turns of the framing add up along a strand of either direction, so
a curl with `X₊` followed by a curl with `X₋` is the straight strand.

## Main results

* `FramedTangleB.freeEndIsotopic_of_isProduct_rightCurl`,
  `FramedTangleB.freeEndIsotopic_of_isProduct_leftCurl`: the eight curls.
* `FramedTangleB.exists_isProduct_turns_freeEndIsotopic`: the strand with `m` turns on top of
  the strand with `n` turns is isotopic to the strand with `m + n` turns, for both directions
  of the strand.
-/

open Set

namespace TangleB.Curve

/-- The mirror image turns the turning frame the other way. -/
theorem mirrorVec_turningFrame (n : ℤ) (t : ℝ) :
    FramedTangleB.mirrorVec (turningFrame n t) = turningFrame (-n) t := by
  simp [FramedTangleB.mirrorVec, turningFrame, Real.sin_neg, Real.cos_neg]

/-- The exchange of left and right turns the turning frame the other way. -/
theorem flipVec_true_turningFrame (fz : Bool) (n : ℤ) (t : ℝ) :
    flipVec true fz (turningFrame n t) = turningFrame (-n) t := by
  cases fz <;> simp [flipVec, negParam, turningFrame, Real.sin_neg, Real.cos_neg]

end TangleB.Curve

namespace FramedTangleB

/-- The curl to the right with a positive crossing, on a strand directed downwards, is the
strand with one full right-handed turn of the framing. -/
theorem freeEndIsotopic_of_isProduct_rightCurl_pos {a₁ c₁ a₂ c₂ a₃ c₃ a c : ℕ}
    {A : TangleB a₁ c₁} {B : TangleB a₂ c₂} {C : TangleB a₃ c₃} {P : TangleB a c}
    {U V : FramedTangleB 1 0} (hU : U.IsBlackboard)
    (hA : (TangleB.strands [true]).IsTensor (TangleB.cap false) A)
    (hB : (TangleB.crossing true false false).IsTensor (TangleB.strands [false]) B)
    (hC : (TangleB.strands [true]).IsTensor (TangleB.cup true) C) (hP : B.IsProduct C P)
    (hQ : A.IsProduct P U.toTangleB) (hV : V.toTangleB = TangleB.strands [true])
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, V.arcFrame 0 t = TangleB.Curve.turningFrame 1 t) :
    U.FreeEndIsotopic V := by
  obtain ⟨hw, hh, ho⟩ := hP.unique (TangleB.isProduct_posCurlBase hB hC)
  have hQ' : A.IsProduct TangleB.posCurlBase U.toTangleB :=
    (TangleB.isProduct_iff_of_eq rfl rfl rfl hw hh ho rfl rfl rfl).1 hQ
  have hr : U.toTangleB.IsReparam posCurl.toTangleB :=
    TangleB.isReparam_iff_orientedCarrier_eq.2 (hQ'.unique (TangleB.isProduct_posCurl hA))
  exact (isReparam_of_isBlackboard hU posCurl_isBlackboard
    hr).fixedEndIsotopic.isotopic.freeEndIsotopic.trans (freeEndIsotopic_posCurl hV hF)

/-- The curl to the right on a strand directed downwards, with a positive crossing (`p = true`)
or a negative one, is the strand with one full turn of the framing, right-handed for the
positive crossing and left-handed for the negative one. -/
theorem freeEndIsotopic_of_isProduct_rightCurl_down (p : Bool) {a₁ c₁ a₂ c₂ a₃ c₃ a c : ℕ}
    {A : TangleB a₁ c₁} {B : TangleB a₂ c₂} {C : TangleB a₃ c₃} {P : TangleB a c}
    {U V : FramedTangleB 1 0} (hU : U.IsBlackboard)
    (hA : (TangleB.strands [true]).IsTensor (TangleB.cap false) A)
    (hB : (TangleB.crossing p false false).IsTensor (TangleB.strands [false]) B)
    (hC : (TangleB.strands [true]).IsTensor (TangleB.cup true) C) (hP : B.IsProduct C P)
    (hQ : A.IsProduct P U.toTangleB) (hV : V.toTangleB = TangleB.strands [true])
    (hF : ∀ t ∈ Icc (0 : ℝ) 1,
      V.arcFrame 0 t = TangleB.Curve.turningFrame (if p then 1 else -1) t) :
    U.FreeEndIsotopic V := by
  cases p
  · have hA' := hA.mirror
    have hB' := hB.mirror
    have hC' := hC.mirror
    rw [TangleB.mirror_strands, TangleB.mirror_cap] at hA'
    rw [TangleB.mirror_crossing, TangleB.mirror_strands] at hB'
    rw [TangleB.mirror_strands, TangleB.mirror_cup] at hC'
    have h := freeEndIsotopic_of_isProduct_rightCurl_pos hU.mirror hA' hB' hC' hP.mirror
      hQ.mirror (V := V.mirror) (by rw [mirror_toTangle, hV, TangleB.mirror_strands])
      (fun t ht => by
        show mirrorVec (V.arcFrame 0 t) = _
        rw [hF t ht, TangleB.Curve.mirrorVec_turningFrame]
        rfl)
    have h2 := h.mirror
    rwa [mirror_mirror, mirror_mirror] at h2
  · exact freeEndIsotopic_of_isProduct_rightCurl_pos hU hA hB hC hP hQ hV hF

/-- The two lower levels of a curl to the right on a strand directed downwards have a
product. -/
theorem exists_isProduct_rightCurl_down (p : Bool) {a₂ c₂ a₃ c₃ : ℕ} {B : TangleB a₂ c₂}
    {C : TangleB a₃ c₃}
    (hB : (TangleB.crossing p false false).IsTensor (TangleB.strands [false]) B)
    (hC : (TangleB.strands [true]).IsTensor (TangleB.cup true) C) :
    ∃ P : TangleB 2 0, B.IsProduct C P := by
  cases p
  · exact ⟨_, TangleB.isProduct_mirror_posCurlBase hB hC⟩
  · exact ⟨_, TangleB.isProduct_posCurlBase hB hC⟩

/-- The curl to the left on a strand directed upwards, with a positive crossing (`p = true`) or
a negative one, is the strand with one full turn of the framing, right-handed for the positive
crossing and left-handed for the negative one. -/
theorem freeEndIsotopic_of_isProduct_leftCurl_up (p : Bool) {a₁ c₁ a₂ c₂ a₃ c₃ a c : ℕ}
    {A : TangleB a₁ c₁} {B : TangleB a₂ c₂} {C : TangleB a₃ c₃} {P : TangleB a c}
    {U V : FramedTangleB 1 0} (hU : U.IsBlackboard)
    (hA : (TangleB.cap false).IsTensor (TangleB.strands [false]) A)
    (hB : (TangleB.strands [true]).IsTensor (TangleB.crossing p true true) B)
    (hC : (TangleB.cup true).IsTensor (TangleB.strands [false]) C) (hP : B.IsProduct C P)
    (hQ : A.IsProduct P U.toTangleB) (hV : V.toTangleB = TangleB.strands [false])
    (hF : ∀ t ∈ Icc (0 : ℝ) 1,
      V.arcFrame 0 t = TangleB.Curve.turningFrame (if p then -1 else 1) t) :
    U.FreeEndIsotopic V := by
  have hA' := hA.flip_true true
  have hB' := hB.flip_true true
  have hC' := hC.flip_true true
  rw [TangleB.flip_true_strands_singleton, TangleB.flip_true_cap] at hA'
  rw [TangleB.flip_true_true_crossing, TangleB.flip_true_strands_singleton] at hB'
  rw [TangleB.flip_true_strands_singleton, TangleB.flip_true_cup] at hC'
  obtain ⟨P₀, hP₀⟩ := exists_isProduct_rightCurl_down p hB' hA'
  have hQ' := (TangleB.IsProduct.assoc (hP.flip_true true) hP₀).1 (hQ.flip_true true)
  have h := freeEndIsotopic_of_isProduct_rightCurl_down p (hU.flip true true) hC' hB' hA' hP₀
    hQ' (V := V.flip true true)
    (by rw [flip_toTangle, hV, TangleB.flip_true_strands_singleton]; rfl)
    (fun t ht => by
      show TangleB.flipVec true true (V.arcFrame 0 t) = _
      rw [hF t ht, TangleB.Curve.flipVec_true_turningFrame]
      cases p <;> rfl)
  have h2 := h.flip true true
  rwa [flip_flip, flip_flip] at h2

/-- The curl to the right on a strand directed upwards, with a positive crossing (`p = true`)
or a negative one, is the strand with one full turn of the framing, right-handed for the
positive crossing and left-handed for the negative one. -/
theorem freeEndIsotopic_of_isProduct_rightCurl_up (p : Bool) {a₁ c₁ a₂ c₂ a₃ c₃ a c : ℕ}
    {A : TangleB a₁ c₁} {B : TangleB a₂ c₂} {C : TangleB a₃ c₃} {P : TangleB a c}
    {U V : FramedTangleB 1 0} (hU : U.IsBlackboard)
    (hA : (TangleB.strands [false]).IsTensor (TangleB.cap true) A)
    (hB : (TangleB.crossing p true true).IsTensor (TangleB.strands [true]) B)
    (hC : (TangleB.strands [false]).IsTensor (TangleB.cup false) C) (hP : B.IsProduct C P)
    (hQ : A.IsProduct P U.toTangleB) (hV : V.toTangleB = TangleB.strands [false])
    (hF : ∀ t ∈ Icc (0 : ℝ) 1,
      V.arcFrame 0 t = TangleB.Curve.turningFrame (if p then -1 else 1) t) :
    U.FreeEndIsotopic V := by
  have hA' := hA.flip_true false
  have hB' := (hB.flip_true false).of_isReparam (TangleB.IsReparam.refl _)
    (TangleB.flip_true_false_crossing_isReparam p true true) (TangleB.IsReparam.refl _)
  have hC' := hC.flip_true false
  rw [TangleB.flip_false_strands_singleton, TangleB.flip_false_cap] at hA'
  rw [TangleB.flip_false_strands_singleton] at hB'
  rw [TangleB.flip_false_strands_singleton, TangleB.flip_false_cup] at hC'
  have h := freeEndIsotopic_of_isProduct_leftCurl_up (!p) (hU.flip true false) hA' hB' hC'
    (hP.flip_false true) (hQ.flip_false true) (V := V.flip true false)
    (by rw [flip_toTangle, hV, TangleB.flip_false_strands_singleton])
    (fun t ht => by
      show TangleB.flipVec true false (V.arcFrame 0 t) = _
      rw [hF t ht, TangleB.Curve.flipVec_true_turningFrame]
      cases p <;> rfl)
  have h2 := h.flip true false
  rwa [flip_flip, flip_flip] at h2

/-- The curl to the left on a strand directed downwards, with a positive crossing (`p = true`)
or a negative one, is the strand with one full turn of the framing, right-handed for the
positive crossing and left-handed for the negative one. -/
theorem freeEndIsotopic_of_isProduct_leftCurl_down (p : Bool) {a₁ c₁ a₂ c₂ a₃ c₃ a c : ℕ}
    {A : TangleB a₁ c₁} {B : TangleB a₂ c₂} {C : TangleB a₃ c₃} {P : TangleB a c}
    {U V : FramedTangleB 1 0} (hU : U.IsBlackboard)
    (hA : (TangleB.cap true).IsTensor (TangleB.strands [true]) A)
    (hB : (TangleB.strands [false]).IsTensor (TangleB.crossing p false false) B)
    (hC : (TangleB.cup false).IsTensor (TangleB.strands [true]) C) (hP : B.IsProduct C P)
    (hQ : A.IsProduct P U.toTangleB) (hV : V.toTangleB = TangleB.strands [true])
    (hF : ∀ t ∈ Icc (0 : ℝ) 1,
      V.arcFrame 0 t = TangleB.Curve.turningFrame (if p then 1 else -1) t) :
    U.FreeEndIsotopic V := by
  have hA' := hA.flip_true false
  have hB' := (hB.flip_true false).of_isReparam
    (TangleB.flip_true_false_crossing_isReparam p false false) (TangleB.IsReparam.refl _)
    (TangleB.IsReparam.refl _)
  have hC' := hC.flip_true false
  rw [TangleB.flip_false_strands_singleton, TangleB.flip_false_cap] at hA'
  rw [TangleB.flip_false_strands_singleton] at hB'
  rw [TangleB.flip_false_strands_singleton, TangleB.flip_false_cup] at hC'
  have h := freeEndIsotopic_of_isProduct_rightCurl_down (!p) (hU.flip true false) hA' hB' hC'
    (hP.flip_false true) (hQ.flip_false true) (V := V.flip true false)
    (by rw [flip_toTangle, hV, TangleB.flip_false_strands_singleton])
    (fun t ht => by
      show TangleB.flipVec true false (V.arcFrame 0 t) = _
      rw [hF t ht, TangleB.Curve.flipVec_true_turningFrame]
      cases p <;> rfl)
  have h2 := h.flip true false
  rwa [flip_flip, flip_flip] at h2

/-- **The first Reidemeister move for framed tangles, curls to the right.** Let the strand have
the letter `s`. A strand with a cap beside it, on top of a crossing with a strand beside it, on
top of a strand with a cup beside it, with the directions that make these three levels one arc
with a curl on its right, carrying the blackboard framing, is isotopic with free ends to the
vertical strand of the letter `s` whose framing makes one full turn: a right-handed turn for the
crossing `X₊` (`p = true`) and a left-handed one for `X₋`. On a strand directed downwards the
right-handed turn is `TangleB.Curve.turningFrame 1`, and on a strand directed upwards it is
`TangleB.Curve.turningFrame (-1)`. -/
theorem freeEndIsotopic_of_isProduct_rightCurl (p s : Bool) {a₁ c₁ a₂ c₂ a₃ c₃ a c : ℕ}
    {A : TangleB a₁ c₁} {B : TangleB a₂ c₂} {C : TangleB a₃ c₃} {P : TangleB a c}
    {U V : FramedTangleB 1 0} (hU : U.IsBlackboard)
    (hA : (TangleB.strands [s]).IsTensor (TangleB.cap (!s)) A)
    (hB : (TangleB.crossing p (!s) (!s)).IsTensor (TangleB.strands [!s]) B)
    (hC : (TangleB.strands [s]).IsTensor (TangleB.cup s) C) (hP : B.IsProduct C P)
    (hQ : A.IsProduct P U.toTangleB) (hV : V.toTangleB = TangleB.strands [s])
    (hF : ∀ t ∈ Icc (0 : ℝ) 1,
      V.arcFrame 0 t = TangleB.Curve.turningFrame (if p = s then 1 else -1) t) :
    U.FreeEndIsotopic V := by
  cases s
  · exact freeEndIsotopic_of_isProduct_rightCurl_up p hU hA hB hC hP hQ hV
      (fun t ht => by rw [hF t ht]; cases p <;> rfl)
  · exact freeEndIsotopic_of_isProduct_rightCurl_down p hU hA hB hC hP hQ hV hF

/-- **The first Reidemeister move for framed tangles, curls to the left.** Let the strand have
the letter `s`. A cap with a strand beside it, on top of a strand with a crossing beside it, on
top of a cup with a strand beside it, with the directions that make these three levels one arc
with a curl on its left, carrying the blackboard framing, is isotopic with free ends to the
vertical strand of the letter `s` whose framing makes one full turn: a right-handed turn for the
crossing `X₊` (`p = true`) and a left-handed one for `X₋`, as for the curl to the right. -/
theorem freeEndIsotopic_of_isProduct_leftCurl (p s : Bool) {a₁ c₁ a₂ c₂ a₃ c₃ a c : ℕ}
    {A : TangleB a₁ c₁} {B : TangleB a₂ c₂} {C : TangleB a₃ c₃} {P : TangleB a c}
    {U V : FramedTangleB 1 0} (hU : U.IsBlackboard)
    (hA : (TangleB.cap s).IsTensor (TangleB.strands [s]) A)
    (hB : (TangleB.strands [!s]).IsTensor (TangleB.crossing p (!s) (!s)) B)
    (hC : (TangleB.cup (!s)).IsTensor (TangleB.strands [s]) C) (hP : B.IsProduct C P)
    (hQ : A.IsProduct P U.toTangleB) (hV : V.toTangleB = TangleB.strands [s])
    (hF : ∀ t ∈ Icc (0 : ℝ) 1,
      V.arcFrame 0 t = TangleB.Curve.turningFrame (if p = s then 1 else -1) t) :
    U.FreeEndIsotopic V := by
  cases s
  · exact freeEndIsotopic_of_isProduct_leftCurl_up p hU hA hB hC hP hQ hV
      (fun t ht => by rw [hF t ht]; cases p <;> rfl)
  · exact freeEndIsotopic_of_isProduct_leftCurl_down p hU hA hB hC hP hQ hV hF

/-! ### Turns of the framing add up, for both directions of the strand -/

/-- For each letter `s` and each integer `k` there is a framed vertical strand of the letter
`s` whose framing makes `k` full turns, in the sense of `TangleB.Curve.turningFrame`. -/
theorem exists_turningFrame (s : Bool) (k : ℤ) :
    ∃ V : FramedTangleB 1 0, V.toTangleB = TangleB.strands [s] ∧
      ∀ t ∈ Icc (0 : ℝ) 1, V.arcFrame 0 t = TangleB.Curve.turningFrame k t := by
  cases s
  · refine ⟨(twist (-k)).flip true true, ?_, fun t _ => ?_⟩
    · rw [flip_toTangle]
      exact TangleB.flip_true_strands_singleton true true
    · show TangleB.flipVec true true (TangleB.Curve.turningFrame (-k) t) = _
      rw [TangleB.Curve.flipVec_true_turningFrame, neg_neg]
  · exact ⟨twist k, rfl, fun _ _ => rfl⟩

/-- **Turns of the framing add up.** Let `Y₁`, `Y₂` and `Y₃` be the vertical strand of the
letter `s` with the framings `TangleB.Curve.turningFrame m`, `TangleB.Curve.turningFrame n` and
`TangleB.Curve.turningFrame (m + n)`. There is a framed tangle `W` that is `Y₁` on top of `Y₂`
(its tangle is a product of the two strands, and its pairs of a point and the framing vector
there are those of `Y₂` and those of `Y₁` moved up by the height of `Y₂`) and is isotopic with
free ends to `Y₃`. -/
theorem exists_isProduct_turns_freeEndIsotopic (s : Bool) (m n : ℤ) {Y₁ Y₂ Y₃ : FramedTangleB 1 0}
    (h₁ : Y₁.toTangleB = TangleB.strands [s])
    (hF₁ : ∀ t ∈ Icc (0 : ℝ) 1, Y₁.arcFrame 0 t = TangleB.Curve.turningFrame m t)
    (h₂ : Y₂.toTangleB = TangleB.strands [s])
    (hF₂ : ∀ t ∈ Icc (0 : ℝ) 1, Y₂.arcFrame 0 t = TangleB.Curve.turningFrame n t)
    (h₃ : Y₃.toTangleB = TangleB.strands [s])
    (hF₃ : ∀ t ∈ Icc (0 : ℝ) 1, Y₃.arcFrame 0 t = TangleB.Curve.turningFrame (m + n) t) :
    ∃ W : FramedTangleB 1 0,
      (TangleB.strands [s]).IsProduct (TangleB.strands [s]) W.toTangleB ∧
      ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (W.arc i t, W.arcFrame i t)} ∪
          {q | ∃ j, ∃ t : ℝ, q = (W.circle j t, W.circleFrame j t)} :
        Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) =
        ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (Y₂.arc i t, Y₂.arcFrame i t)} ∪
          {q | ∃ j, ∃ t : ℝ, q = (Y₂.circle j t, Y₂.circleFrame j t)}) ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, Y₂.height), q.2)) ''
          ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (Y₁.arc i t, Y₁.arcFrame i t)} ∪
            {q | ∃ j, ∃ t : ℝ, q = (Y₁.circle j t, Y₁.circleFrame j t)}) ∧
      W.FreeEndIsotopic Y₃ := by
  cases s
  · have e : ∀ {Y : FramedTangleB 1 0} {k : ℤ}, Y.toTangleB = TangleB.strands [false] →
        (∀ t ∈ Icc (0 : ℝ) 1, Y.arcFrame 0 t = TangleB.Curve.turningFrame k t) →
        (Y.flip true true).toTangleB = TangleB.strands [true] ∧
          ∀ t ∈ Icc (0 : ℝ) 1,
            (Y.flip true true).arcFrame 0 t = TangleB.Curve.turningFrame (-k) t := by
      intro Y k hY hF
      refine ⟨by rw [flip_toTangle, hY, TangleB.flip_true_strands_singleton]; rfl, fun t ht => ?_⟩
      show TangleB.flipVec true true (Y.arcFrame 0 t) = _
      rw [hF t ht, TangleB.Curve.flipVec_true_turningFrame]
    have hw : ∀ {Y : FramedTangleB 1 0}, Y.toTangleB = TangleB.strands [false] →
        Y.width = 1 ∧ Y.height = 1 := fun hY =>
      ⟨(congrArg TangleB.width hY).trans (TangleB.strands_singleton_width false),
        congrArg TangleB.height hY⟩
    refine ⟨(twistTwist (-n) (-m)).flip true true, ?_, ?_, ?_⟩
    · have h := (isProduct_toTangle_twistTwist (-n) (-m)).flip_true true
      rw [TangleB.flip_true_strands_singleton] at h
      exact h
    · rw [pairs_flip, pairs_twistTwist (-n) (-m) (e h₂ hF₂).1 (e h₂ hF₂).2 (e h₁ hF₁).1
        (e h₁ hF₁).2, pairs_flip, pairs_flip, image_union, image_image, image_image, image_image,
        union_comm]
      have hZw : (twistTwist (-n) (-m)).width = 1 := rfl
      have hZh : (twistTwist (-n) (-m)).height = 2 := rfl
      have hfh : (Y₁.flip true true).height = 1 := (hw h₁).2
      rw [hZw, hZh, hfh, (hw h₁).1, (hw h₁).2, (hw h₂).1, (hw h₂).2]
      congr 1
      · refine (image_congr fun q _ => ?_).trans (image_id _)
        refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (TangleB.flipVec_flipVec true true _)
        · show (1 : ℝ) - ((1 - q.1.1) + 0) = q.1.1
          ring
        · show q.1.2.1 + 0 = q.1.2.1
          ring
        · show (2 : ℝ) - ((1 - q.1.2.2) + 1) = q.1.2.2
          ring
      · refine image_congr fun q _ => ?_
        refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (TangleB.flipVec_flipVec true true _)
        · show (1 : ℝ) - (1 - q.1.1) = q.1.1 + 0
          ring
        · show q.1.2.1 = q.1.2.1 + 0
          ring
        · show (2 : ℝ) - (1 - q.1.2.2) = q.1.2.2 + 1
          ring
    · have h := (twistTwist_freeEndIsotopic (-n) (-m) (e h₃ hF₃).1 (fun t ht => by
        rw [(e h₃ hF₃).2 t ht, neg_add_rev])).flip true true
      rwa [flip_flip] at h
  · exact ⟨twistTwist m n, isProduct_toTangle_twistTwist m n,
      pairs_twistTwist m n h₁ hF₁ h₂ hF₂, twistTwist_freeEndIsotopic m n h₃ hF₃⟩

end FramedTangleB
