import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Conjugation
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Shear
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.ChordBundle
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.RealisesTransport
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.StageCoords
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.StageLoops

/-!
# A tree of degree one in standard position

Coordinates drop the slot at `3` east of the leaf at `2` to the height of the segment beside
the leaf, and draw the leaf out to standard position. The turn of that slot round the leaf
becomes a loop of the slot at `1` round the axis alone: out on one side of the axis, back on the
other, above the side segment both ways. So it has the class of the narrow twist followed by the
wide one backwards, or of the inverse.

## Main results

* `Canon.Clasper.exists_stageChord`
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Canon.Clasper

open ChordBundle (leafMaps eastClasp plan placeX placeY placeZ placeX_eq placeY_eq)
open PlaneMotion (slots slotPoint shearIm IsTracks Homotopic TrackGroup moveOne)

/-- The drop east of the leaf, as a function of the abscissa. -/
private def dropStep (x : ℝ) : ℝ := -(2411 / 400) * smoothTransition ((x - 53 / 25) * 10)

/-- The abscissa in standard position. -/
private def stageX (x : ℝ) : ℝ :=
  100 / 101 * (x - 199 / 100) - (9 / 8 - 33 / 1010) * smoothTransition ((397 / 200 - x) * 50) -
    (3 / 8 - 6 / 505) * smoothTransition ((391 / 200 - x) * 100)

/-- The ordinate in standard position. -/
private def stageY (y : ℝ) : ℝ := 2 + 800 / 2411 * y

/-- The maps of the leaf of the tree of degree one in standard position. -/
private def chordLeaf : Fin 3 → ℝ → ℝ :=
  ![fun a => stageX (leafMaps 0 a), fun b => stageY (placeY b), placeZ]

/-- The place of a point of the plan in standard position. -/
private def chordPlace (v : ℂ) : ℂ := ⟨stageX v.re, stageY (v.im + dropStep v.re)⟩

private theorem contDiff_dropStep : ContDiff ℝ ∞ dropStep :=
  contDiff_const.mul (smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).mul contDiff_const))

private theorem dropStep_of_le {x : ℝ} (h : x ≤ 53 / 25) : dropStep x = 0 := by
  rw [dropStep, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

private theorem dropStep_of_ge {x : ℝ} (h : 111 / 50 ≤ x) : dropStep x = -(2411 / 400) := by
  rw [dropStep, smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem contDiff_stageX : ContDiff ℝ ∞ stageX :=
  ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub (contDiff_const.mul
    (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).mul contDiff_const)))).sub
    (contDiff_const.mul
      (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).mul contDiff_const)))

private theorem deriv_stageX_pos (t : ℝ) : 0 < deriv stageX t := by
  have hσ : Differentiable ℝ smoothTransition :=
    (smoothTransition.contDiff (n := (1 : ℕ))).differentiable (by simp)
  have hd := fun u => smoothTransition.monotone.deriv_nonneg (x := u)
  have hb : ∀ a b : ℝ, HasDerivAt (fun x : ℝ => (a - x) * b) (-1 * b) t := fun a b =>
    ((hasDerivAt_id t).const_sub a).mul_const b
  have h : HasDerivAt stageX (100 / 101 * 1 -
      (9 / 8 - 33 / 1010) * (deriv smoothTransition ((397 / 200 - t) * 50) * (-1 * 50)) -
      (3 / 8 - 6 / 505) * (deriv smoothTransition ((391 / 200 - t) * 100) * (-1 * 100))) t :=
    ((((hasDerivAt_id t).sub_const _).const_mul (100 / 101)).sub
      (((hσ _).hasDerivAt.comp t (hb (397 / 200) 50)).const_mul _)).sub
      (((hσ _).hasDerivAt.comp t (hb (391 / 200) 100)).const_mul _)
  rw [h.deriv]
  nlinarith [hd ((397 / 200 - t) * 50), hd ((391 / 200 - t) * 100)]

private theorem strictMono_stageX : StrictMono stageX := strictMono_of_deriv_pos deriv_stageX_pos

private theorem strictMono_stageY : StrictMono stageY := fun a b h => by
  unfold stageY
  linarith

private theorem surjective_stageX : Function.Surjective stageX := fun y => by
  have h : ∀ u, 100 / 101 * (u - 199 / 100) - 2 ≤ stageX u ∧
      stageX u ≤ 100 / 101 * (u - 199 / 100) := fun u => by
    have a := smoothTransition.nonneg ((397 / 200 - u) * 50)
    have a' := smoothTransition.le_one ((397 / 200 - u) * 50)
    have b := smoothTransition.nonneg ((391 / 200 - u) * 100)
    have b' := smoothTransition.le_one ((391 / 200 - u) * 100)
    unfold stageX
    constructor <;> linarith
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc
    (show 199 / 100 + 101 / 100 * y ≤ 199 / 100 + 101 / 100 * (y + 2) by linarith)
    contDiff_stageX.continuous.continuousOn
    (show y ∈ Icc (stageX (199 / 100 + 101 / 100 * y))
      (stageX (199 / 100 + 101 / 100 * (y + 2))) from
      ⟨by linarith [(h (199 / 100 + 101 / 100 * y)).2],
        by linarith [(h (199 / 100 + 101 / 100 * (y + 2))).1]⟩)
  exact ⟨u, hu⟩

/-- The first map of the leaf near the leaf. -/
private theorem leafMaps_zero {a : ℝ} (ha : a ≤ 8) : leafMaps 0 a = 2 + (a - 1) / 100 := by
  show placeX (a - 10) = _
  rw [placeX_eq.1 (a - 10) (by linarith)]
  ring

private theorem isStageLeaf_chordLeaf : IsStageLeaf chordLeaf := by
  have hx : ∀ a : ℝ, a ≤ 8 → chordLeaf 0 a = stageX (2 + (a - 1) / 100) := fun a ha => by
    show stageX (leafMaps 0 a) = _
    rw [leafMaps_zero ha]
  have hy : ∀ b : ℝ, chordLeaf 1 b = 2 + 800 / 2411 * placeY b := fun b => rfl
  constructor
  · rw [hx 0 (by norm_num), stageX, smoothTransition.zero_of_nonpos (by norm_num),
      smoothTransition.zero_of_nonpos (by norm_num)]
    norm_num
  · have a := smoothTransition.le_one ((397 / 200 - (2 + ((-5 : ℝ) - 1) / 100)) * 50)
    have b := smoothTransition.le_one ((391 / 200 - (2 + ((-5 : ℝ) - 1) / 100)) * 100)
    rw [hx _ (by norm_num), stageX]
    linarith
  · rw [hx _ (by norm_num), stageX, smoothTransition.one_of_one_le (by norm_num),
      smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  · rw [hx _ (by norm_num), stageX, smoothTransition.one_of_one_le (by norm_num),
      smoothTransition.zero_of_nonpos (by norm_num)]
    norm_num
  · rw [hx _ (by norm_num), stageX, smoothTransition.zero_of_nonpos (by norm_num),
      smoothTransition.zero_of_nonpos (by norm_num)]
    norm_num
  · rw [hx _ (by norm_num), stageX, smoothTransition.zero_of_nonpos (by norm_num),
      smoothTransition.zero_of_nonpos (by norm_num)]
    norm_num
  · rw [hy, placeY_eq.2 (-4 : ℝ) (by norm_num)]
    norm_num
  · rw [hy, placeY_eq.2 (-3 : ℝ) (by norm_num)]
    norm_num
  · rw [hy, placeY_eq.2 (-11 / 4 : ℝ) (by norm_num)]
    norm_num
  · rw [hy, placeY_eq.2 (-5 / 2 : ℝ) (by norm_num)]
    norm_num
  · rw [hy, placeY_eq.1 (-2 : ℝ) (by norm_num)]
    norm_num
  · rw [hy, placeY_eq.1 (0 : ℝ) (by norm_num)]
    norm_num
  · rw [hy, placeY_eq.1 (4 : ℝ) (by norm_num)]
    norm_num

/-- Where the turning slot is, in standard position. -/
private def chordPath (n : ℤ) (z : ℝ) : ℂ :=
  chordPlace ⟨9 / 4 + 3 / 4 * cos (2 * π * (n * smoothTransition z)),
    3 / 4 * sin (2 * π * (n * smoothTransition z))⟩

private theorem slots_one : slots 1 = {1} := by
  rw [slots, range_unique]
  simp only [Fin.default_eq_zero, Fin.val_zero, singleton_eq_singleton_iff]
  apply Complex.ext <;> simp [slotPoint]

private theorem mem_window {w : ℂ} (hx : w.re ∈ Icc (-200 : ℝ) 2) (hy : |w.im| ≤ 200) :
    w ∈ stageWindow 1 :=
  ⟨⟨hx.1, by norm_num; linarith [hx.2]⟩, abs_le.1 hy⟩

private theorem window_subset : Icc (-200 : ℝ) 2 ×ℂ Icc (-200 : ℝ) 200 ⊆ stageWindow 1 :=
  fun _ h => mem_window h.1 (abs_le.2 h.2)

private theorem convex_window : Convex ℝ (stageWindow 1) :=
  ((convex_Icc _ _).linear_preimage Complex.reLm).inter
    ((convex_Icc _ _).linear_preimage Complex.imLm)

/-- A tree of degree one in standard position realises a motion that keeps the leaf and its side
at rest and moves the slot at `1` along the path. -/
private theorem exists_realises_path {n : ℤ} (hn : n = 1 ∨ n = -1) :
    ∃ T v C F, T.treeDegree = 1 ∧ stageWindow 1 ⊆ C ∧ IsCompact C ∧
      Realises T v chordLeaf C (slots 1) F ∧
      (∀ w ∈ leafAxis chordLeaf ∪ leafSide chordLeaf, ∀ z, F.toFun z w = w) ∧
      ∀ z, F.toFun z 1 = chordPath n z := by
  obtain ⟨P, hP, -⟩ := PlaneMotion.exists_product contDiff_stageX
    (contDiff_const.add (contDiff_const.mul contDiff_id)) deriv_stageX_pos
    (fun t => by
      rw [show stageY = fun y => 2 + 800 / 2411 * id y from rfl,
        (((hasDerivAt_id t).const_mul (800 / 2411 : ℝ)).const_add 2).deriv]
      norm_num)
    surjective_stageX (g₁ := stageY) fun y => ⟨(y - 2) * (2411 / 800), by simp [stageY]; ring⟩
  set G := (shearIm dropStep contDiff_dropStep).trans P
  have hG : ∀ v, G.toFun 1 v = chordPlace v := fun v => by
    rw [PlaneMotion.trans_toFun_one, PlaneMotion.shearIm_toFun_one, hP]
    rfl
  have hbox : ∀ a ∈ Icc (-5 : ℝ) 7, ∀ b : ℝ,
      G.toFun 1 ⟨leafMaps 0 a, leafMaps 1 b⟩ = ⟨chordLeaf 0 a, chordLeaf 1 b⟩ := fun a ha b => by
    rw [hG, chordPlace, dropStep_of_le (by
      rw [leafMaps_zero (by linarith [ha.2])]
      linarith [ha.2]), add_zero]
    rfl
  have hcd : ∀ i, ContDiff ℝ ∞ (chordLeaf i) := fun i => by
    fin_cases i
    exacts [contDiff_stageX.comp (ChordBundle.contDiff_leafMaps 0),
      (contDiff_const.add (contDiff_const.mul (ChordBundle.contDiff_leafMaps 1))),
      ChordBundle.contDiff_leafMaps 2]
  have hmono : ∀ i, StrictMono (chordLeaf i) := fun i => by
    fin_cases i
    exacts [strictMono_stageX.comp (ChordBundle.strictMono_leafMaps 0),
      strictMono_stageY.comp (ChordBundle.strictMono_leafMaps 1),
      ChordBundle.strictMono_leafMaps 2]
  obtain ⟨T, v, hT, hdeg⟩ := (ChordBundle.realises_tree hn).exists_changeCoordinates G hcd hmono
    rfl fun a ha b _ => hbox a ha b
  have hslot : G.toFun 1 (slotPoint 2) = 1 := by
    rw [hG, ChordBundle.slotPoint_two, chordPlace]
    simp only
    rw [dropStep_of_ge (by norm_num), stageX, smoothTransition.zero_of_nonpos (by norm_num),
      smoothTransition.zero_of_nonpos (by norm_num)]
    apply Complex.ext <;> simp [stageY] <;> norm_num
  rw [image_singleton, hslot, show ({1} : Set ℂ) = slots 1 from slots_one.symm] at hT
  have hin : ({slotPoint 2} ∪ leafAxis leafMaps ∪ leafSide leafMaps : Set ℂ) ⊆ interior plan := by
    rintro w ((rfl | ⟨a, ⟨ha, ha'⟩, rfl⟩) | ⟨b, ⟨hb, hb'⟩, rfl⟩)
    · exact ChordBundle.mem_interior_plan (by norm_num [ChordBundle.slotPoint_two])
        (by norm_num [ChordBundle.slotPoint_two])
    · refine ChordBundle.mem_interior_plan ?_ ?_ <;> rw [abs_le] <;>
        simp [leafMaps, placeX_eq.1 (a - 10) (by linarith), placeY_eq.1 0 (by norm_num)]
      · constructor <;> linarith
      · norm_num
    · refine ChordBundle.mem_interior_plan ?_ ?_ <;> rw [abs_le] <;>
        simp [leafMaps, placeX_eq.1 (-10) (by norm_num),
          placeY_eq.2 b (by linarith : b ≤ -(5 / 2))] <;>
        constructor <;> linarith
  set C : Set ℂ := stageWindow 1 ∪ G.toFun 1 '' plan
  have hC : IsCompact C := (isCompact_stageWindow 1).union hT.upright.isCompact
  refine ⟨T, v, C, (eastClasp n).changeCoordinates G, hdeg.trans (ChordBundle.treeDegree_tree _),
    subset_union_left, hC, hT.mono subset_union_right hC ?_, ?_, fun z => ?_⟩
  · have hsub : slots 1 ∪ leafAxis chordLeaf ∪ leafSide chordLeaf ⊆
        G.toFun 1 '' interior plan := by
      rintro w ((hw | ⟨a, ha, rfl⟩) | ⟨b, hb, rfl⟩)
      · rw [slots_one, mem_singleton_iff] at hw
        exact ⟨_, hin (.inl (.inl rfl)), hw ▸ hslot⟩
      · exact ⟨_, hin (.inl (.inr ⟨a, ha, rfl⟩)),
          hbox a ⟨by linarith [ha.1], by linarith [ha.2]⟩ 0⟩
      · exact ⟨_, hin (.inr ⟨b, hb, rfl⟩), hbox 0 (by norm_num) b⟩
    exact hsub.trans (G.endHomeomorph.image_interior plan).subset
  · rintro w (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) z
    · beta_reduce
      rw [← hbox a ⟨by linarith [ha.1], by linarith [ha.2]⟩ 0,
        PlaneMotion.changeCoordinates_toFun, G.left_inv,
        ChordBundle.eastClasp_fixed n (.inl (leafAxis_subset_planRect ⟨a, ha, rfl⟩))]
    · beta_reduce
      rw [← hbox 0 (by norm_num) b, PlaneMotion.changeCoordinates_toFun, G.left_inv,
        ChordBundle.eastClasp_fixed n (.inr ⟨b, hb, rfl⟩)]
  · rw [← hslot, PlaneMotion.changeCoordinates_toFun, G.left_inv, hG,
      ChordBundle.eastClasp_slot]
    rfl


/-- The points about which the loop is taken: the slot, the axis and the side segment. -/
private def IsChordPoint (q : ℂ) : Prop :=
  q = 1 ∨ (|q.re| ≤ 1 / 8 ∧ q.im = 2) ∨ (q.re = 0 ∧ |q.im| ≤ 1 / 16)

/-- The window off the rectangle of a leaf in standard position and off its side. -/
private def stageRoom : Set ℂ :=
  stageWindow 1 \ ({w | w.re ∈ Icc (-2 : ℝ) (1 / 8) ∧ w.im ∈ Icc (1 : ℝ) 6} ∪
    {w | w.re = 0 ∧ |w.im| ≤ 1 / 16})

variable {f : Fin 3 → ℝ → ℝ} {P : Set ℂ}

private theorem IsChordPoint.mem_window {q : ℂ} (h : IsChordPoint q) : q ∈ stageWindow 1 := by
  rcases h with rfl | ⟨a, b⟩ | ⟨a, b⟩
  · exact Clasper.mem_window (by norm_num) (by norm_num)
  · exact Clasper.mem_window
      ⟨by linarith [(abs_le.1 a).1], by linarith [(abs_le.1 a).2]⟩ (by norm_num [b])
  · exact Clasper.mem_window (by norm_num [a]) (by linarith)

private theorem IsChordPoint.cases {q : ℂ} (h : IsChordPoint q) : q = 1 ∨ q ∉ stageRoom := by
  rcases h with h | ⟨a, b⟩ | h
  · exact .inl h
  · rw [abs_le] at a
    exact .inr fun hq => hq.2 (.inl ⟨⟨by linarith, by linarith⟩, by norm_num [b]⟩)
  · exact .inr fun hq => hq.2 (.inr h)

/-- Both twists act in the room. -/
private theorem supportedIn_room :
    wideTwist.SupportedIn stageRoom ∧ narrowTwist.SupportedIn stageRoom := by
  refine ⟨fun z v hv => ?_, fun z v hv => ?_⟩ <;> by_cases hd : v ∈ stageWindow 1
  · refine wideTwist_toFun_eq_self (.inl ?_) z
    rcases not_not.1 fun h => hv ⟨hd, h⟩ with ⟨⟨a, a'⟩, b, b'⟩ | ⟨a, b⟩
    · nlinarith
    · rw [abs_le] at b
      rw [a]
      nlinarith
  · exact (supportedIn_twists window_subset).1 z v hd
  · refine narrowTwist_toFun_eq_self ?_ z
    rcases not_not.1 fun h => hv ⟨hd, h⟩ with ⟨-, b, -⟩ | ⟨a, b⟩
    · right; nlinarith
    · left
      rw [abs_le] at b
      rw [a]
      nlinarith
  · exact (supportedIn_twists window_subset).2 z v hd

private theorem isTracks_room {X : PlaneMotion} (hX : X.SupportedIn stageRoom)
    (h1 : X.toFun 1 1 = 1) (hP : ∀ q ∈ P, IsChordPoint q) :
    IsTracks (stageWindow 1) P X.tracks :=
  PlaneMotion.isTracks_tracks (hX.mono sdiff_subset) (fun q hq => (hP q hq).mem_window)
    fun q hq => (hP q hq).cases.elim (fun e => by rw [e, h1]) fun h => hX 1 q h

private theorem contDiff_chordPath (n : ℤ) : ContDiff ℝ ∞ (chordPath n) := by
  have hθ : ContDiff ℝ ∞ fun z => 2 * π * (n * smoothTransition z) :=
    contDiff_const.mul (contDiff_const.mul smoothTransition.contDiff)
  have hx : ContDiff ℝ ∞ fun z => 9 / 4 + 3 / 4 * cos (2 * π * (n * smoothTransition z)) :=
    contDiff_const.add (contDiff_const.mul hθ.cos)
  exact PlaneMotion.contDiff_graphPoint
    (contDiff_const.add (contDiff_const.mul
      ((contDiff_const.mul hθ.sin).add (contDiff_dropStep.comp hx)))) (contDiff_stageX.comp hx)

private theorem chordPath_ends (n : ℤ) {z : ℝ} (hz : z ∉ Ioo (0 : ℝ) 1) :
    chordPath n z = 1 := by
  have h : cos (2 * π * (n * smoothTransition z)) = 1 ∧
      sin (2 * π * (n * smoothTransition z)) = 0 := by
    rcases not_and_or.1 hz with h | h <;> rw [not_lt] at h
    · simp [smoothTransition.zero_of_nonpos h]
    · rw [smoothTransition.one_of_one_le h, mul_one, mul_comm]
      exact ⟨Real.cos_int_mul_two_pi n, by
        simpa [mul_assoc] using Real.sin_int_mul_pi (n * 2)⟩
  rw [chordPath, h.1, h.2, chordPlace]
  simp only
  rw [dropStep_of_ge (by norm_num), stageX, smoothTransition.zero_of_nonpos (by norm_num),
    smoothTransition.zero_of_nonpos (by norm_num)]
  apply Complex.ext <;> norm_num [stageY]

/-- The path lies in the strip, and over a point near `0` it passes north of `1`, below the axis
in the first half and above it in the second. -/
private theorem chordPath_facts (z : ℝ) :
    (chordPath (-1) z).re ∈ Icc (stageX (3 / 2)) 1 ∧ (chordPath (-1) z).im ∈ Icc (-1 : ℝ) 3 ∧
      (|(chordPath (-1) z).re| ≤ 1 / 8 →
        (smoothTransition z ≤ 1 / 2 → (chordPath (-1) z).im ∈ Ico (1 : ℝ) 2) ∧
        (1 / 2 ≤ smoothTransition z → (chordPath (-1) z).im ∈ Ioc (2 : ℝ) 3)) := by
  set φ := 2 * π * smoothTransition z with hφ
  have e : 2 * π * (((-1 : ℤ) : ℝ) * smoothTransition z) = -φ := by
    rw [hφ]
    push_cast
    ring
  simp only [chordPath, chordPlace, e, cos_neg, sin_neg]
  set x := 9 / 4 + 3 / 4 * cos φ with hx
  have hσ0 := smoothTransition.nonneg ((x - 53 / 25) * 10)
  have hσ1 := smoothTransition.le_one ((x - 53 / 25) * 10)
  have hd : dropStep x ∈ Icc (-(2411 / 400) : ℝ) 0 := by
    unfold dropStep
    constructor <;> linarith
  have hsx := neg_one_le_sin φ
  have hsx' := sin_le_one φ
  have hone : stageX 3 = 1 := by
    rw [stageX, smoothTransition.zero_of_nonpos (by norm_num),
      smoothTransition.zero_of_nonpos (by norm_num)]
    norm_num
  refine ⟨⟨strictMono_stageX.monotone (by linarith [neg_one_le_cos φ]),
    hone ▸ strictMono_stageX.monotone (by linarith [cos_le_one φ])⟩, ?_, fun hre => ?_⟩
  · unfold stageY
    constructor <;> linarith [hd.1, hd.2]
  obtain ⟨hre, hre'⟩ := abs_le.1 hre
  have hlo : stageX (3 / 2) < -1 / 8 := by
    rw [stageX, smoothTransition.one_of_one_le (by norm_num),
      smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  have hhi : (1 / 8 : ℝ) < stageX (53 / 25) := by
    rw [stageX, smoothTransition.zero_of_nonpos (by norm_num),
      smoothTransition.zero_of_nonpos (by norm_num)]
    norm_num
  have h1 : 3 / 2 < x := strictMono_stageX.lt_iff_lt.1 (by linarith)
  have h2 : x < 53 / 25 := strictMono_stageX.lt_iff_lt.1 (by linarith)
  have hne : sin φ ≠ 0 := fun h => by
    have := sin_sq_add_cos_sq φ
    have h' : (cos φ - 1) * (cos φ + 1) = 0 := by rw [h] at this; linarith
    rcases mul_eq_zero.1 h' with h'' | h'' <;> linarith
  rw [dropStep_of_le h2.le, stageY]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hs : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi
      (by have := smoothTransition.nonneg z; positivity) (by nlinarith [pi_pos])
    have := hs.lt_of_ne' hne
    constructor <;> linarith
  · have hs : sin φ ≤ 0 := by
      rw [← sin_sub_two_pi]
      exact sin_nonpos_of_nonpos_of_neg_pi_le
        (by nlinarith [pi_pos, smoothTransition.le_one z]) (by nlinarith [pi_pos])
    have := hs.lt_of_ne hne
    constructor <;> linarith

private theorem stageX_three_halves : stageX (3 / 2) ∈ Icc (-199 : ℝ) (-3 / 2) := by
  rw [stageX, smoothTransition.one_of_one_le (by norm_num),
    smoothTransition.one_of_one_le (by norm_num)]
  norm_num

private theorem isTracks_chordPath (hP : ∀ q ∈ P, IsChordPoint q) :
    IsTracks (stageWindow 1) P (moveOne 1 (chordPath (-1))) := by
  refine PlaneMotion.isTracks_moveOne (fun q hq => (hP q hq).mem_window) (contDiff_chordPath _)
    (fun z hz => chordPath_ends _ hz) fun z => ?_
  obtain ⟨hre, him, hnear⟩ := chordPath_facts z
  refine ⟨mem_window ⟨?_, by linarith [hre.2]⟩
    (abs_le.2 ⟨by linarith [him.1], by linarith [him.2]⟩), fun hq => ?_⟩
  · linarith [hre.1, stageX_three_halves.1]
  rcases hP _ hq with h | ⟨a, b⟩ | ⟨a, b⟩
  · exact h
  · rcases le_total (smoothTransition z) (1 / 2) with h | h
    · linarith [((hnear a).1 h).2]
    · linarith [((hnear a).2 h).1]
  · have b' := (abs_le.1 b).2
    rcases le_total (smoothTransition z) (1 / 2) with h | h
    · linarith [((hnear (by norm_num [a])).1 h).1]
    · linarith [((hnear (by norm_num [a])).2 h).1]

/-- The loop is the narrow twist followed by the wide one backwards. -/
private theorem mk_chordPath {hS : P ⊆ stageWindow 1} (hP : ∀ q ∈ P, IsChordPoint q) :
    (TrackGroup.mk (isTracks_chordPath hP) : TrackGroup hS) =
      TrackGroup.mk (isTracks_room supportedIn_room.2 twists_toFun_one_one.2 hP) *
        (TrackGroup.mk (isTracks_room supportedIn_room.1 twists_toFun_one_one.1 hP))⁻¹ := by
  have hσ : ∀ z : ℝ, (z ≤ 1 / 2 → smoothTransition z ≤ 1 / 2) ∧
      (1 / 2 ≤ z → 1 / 2 ≤ smoothTransition z) := fun z =>
    ⟨fun h => smoothTransition_half ▸ smoothTransition.monotone h,
      fun h => smoothTransition_half ▸ smoothTransition.monotone h⟩
  have hmid : (chordPath (-1) (1 / 2)).re = stageX (3 / 2) := by
    have hφ : 2 * π * (((-1 : ℤ) : ℝ) * (1 / 2)) = -π := by push_cast; ring
    simp only [chordPath, chordPlace, smoothTransition_half, hφ, cos_neg, cos_pi]
    norm_num
  obtain ⟨_, _, h⟩ := mk_moveOne_eq_narrowTwist_mul (P := P) convex_window
    window_subset hS (fun q hq => (hP q hq).imp_right .inr) (isTracks_chordPath hP)
    stageX_three_halves hmid (fun z => (chordPath_facts z).1)
    (fun q _ ha _ z hx =>
      have k := (chordPath_facts z).2.2 (hx ▸ ha)
      ⟨fun h => (k.1 ((hσ z).1 h)).2, fun h => (k.2 ((hσ z).2 h)).1⟩)
    fun q _ ha hb z hx => by
      obtain ⟨k, k'⟩ := (chordPath_facts z).2.2 (hx ▸ by norm_num [ha])
      rcases le_total z (1 / 2) with h | h
      · linarith [(k ((hσ z).1 h)).1, (abs_le.1 hb).2]
      · linarith [(k' ((hσ z).2 h)).1, (abs_le.1 hb).2]
  exact h

private theorem chordPath_one (z : ℝ) : chordPath 1 z = chordPath (-1) (1 - z) := by
  have h1 : 2 * π * (((-1 : ℤ) : ℝ) * smoothTransition (1 - z)) =
      2 * π * (((1 : ℤ) : ℝ) * smoothTransition z) - 2 * π := by
    rw [smoothTransition_one_sub]
    push_cast
    ring
  simp only [chordPath, h1, cos_sub_two_pi, sin_sub_two_pi]

/-- A motion of the room with the class of the realised one is realised. -/
private theorem Realises.congr_room {T : GraphClasper (standardOrientation 3)}
    {v : Fin T.numConstituents} {C : Set ℂ} {F X : PlaneMotion}
    (h : Realises T v f C (slots 1) F) (hl : IsStageLeaf f) (hC : stageWindow 1 ⊆ C)
    (hX : X.SupportedIn stageRoom) (hX1 : X.toFun 1 1 = 1)
    (hom : ∀ P ⊆ slots 1 ∪ (leafAxis f ∪ leafSide f), (∀ q ∈ P, IsChordPoint q) →
      Homotopic (stageWindow 1) P F.tracks X.tracks) :
    Realises T v f C (slots 1) X := by
  have m := fun i => (h.upright.strictMono i).monotone
  have hrect : ∀ w ∈ planRect f (-3) 6 (-2) 2, w ∉ stageRoom := by
    rintro _ ⟨⟨a, b⟩, ⟨⟨ha, ha'⟩, hb, hb'⟩, rfl⟩ hw
    refine hw.2 (.inl ⟨⟨?_, ?_⟩, ?_, ?_⟩)
    · linarith [hl.west_le, m 0 (show (-5 : ℝ) ≤ a by linarith)]
    · linarith [hl.east_le, m 0 (show a ≤ (7 : ℝ) by linarith)]
    · linarith [hl.rect_lo, m 1 hb]
    · linarith [hl.north_le, m 1 (show b ≤ (4 : ℝ) by linarith)]
  have hside : ∀ q ∈ leafSide f, q.re = 0 ∧ |q.im| ≤ 1 / 16 := by
    rintro _ ⟨b, ⟨hb, hb'⟩, rfl⟩
    refine ⟨hl.centre, abs_le.2 ⟨?_, ?_⟩⟩
    · linarith [hl.side_lo, m 1 hb.le]
    · linarith [hl.side_hi, m 1 hb'.le]
  have haxis : ∀ q ∈ leafAxis f, |q.re| ≤ 1 / 8 ∧ q.im = 2 := by
    rintro _ ⟨a, ⟨ha, ha'⟩, rfl⟩
    refine ⟨abs_le.2 ⟨?_, ?_⟩, hl.axis⟩
    · linarith [hl.axis_lo, m 0 ha.le]
    · linarith [hl.east_le, m 0 (show a ≤ (7 : ℝ) by linarith)]
  refine h.congr (hX.mono fun w hw => ⟨hC hw.1, fun hr => hrect w hr hw⟩)
    (fun w hw => hX 1 w fun hr => hr.2 (.inr (hside w hw))) (fun w hw => ?_)
    fun R hR Q hQ _ => ?_
  · rw [slots_one, mem_singleton_iff] at hw
    rw [hw, hX1]
  · refine (hom _ ?_ ?_).mono hC
    · rw [union_assoc]
      exact union_subset_union_right _ (union_subset_union hR hQ)
    · rintro q ((hq | hq) | hq)
      · rw [slots_one, mem_singleton_iff] at hq
        exact .inl hq
      · exact .inr (.inl (haxis q (hR hq)))
      · exact .inr (.inr (hside q (hQ hq)))

/-- For either sign a tree of degree one in standard position realises the loop of the slot at
`1` round the axis: the wide twist and the narrow one backwards, or both the other way round. -/
theorem exists_stageChord (pos : Bool) : ∃ T v f C, T.treeDegree = 1 ∧ IsStageLeaf f ∧
    stageWindow 1 ⊆ C ∧ IsCompact C ∧ Realises T v f C (slots 1)
      (if pos then wideTwist.trans narrowTwist.symm else wideTwist.symm.trans narrowTwist) := by
  obtain ⟨T, v, C, F, hdeg, hC, hcomp, hT, hfix, hpath⟩ :=
    exists_realises_path (n := if pos then 1 else -1) (by cases pos <;> simp)
  have htracks : ∀ P ⊆ slots 1 ∪ (leafAxis chordLeaf ∪ leafSide chordLeaf), ∀ q ∈ P,
      F.tracks q = moveOne 1 (chordPath (if pos then 1 else -1)) q := fun P hP q hq => by
    funext z
    rcases eq_or_ne q 1 with rfl | hne
    · rw [PlaneMotion.moveOne_self]
      exact hpath z
    · rw [PlaneMotion.moveOne_of_ne hne]
      refine hfix q ((hP hq).resolve_left fun h => hne ?_) z
      rwa [slots_one, mem_singleton_iff] at h
  have hwn : ∀ {P : Set ℂ} (hP : ∀ q ∈ P, IsChordPoint q), P ⊆ stageWindow 1 :=
    fun hP q hq => (hP q hq).mem_window
  obtain ⟨hw, hn⟩ := supportedIn_room
  obtain ⟨hw1, hn1⟩ := twists_toFun_one_one
  have hwi : wideTwist.invFun 1 1 = 1 :=
    wideTwist.injective 1 (by rw [wideTwist.right_inv, hw1])
  have hni : narrowTwist.invFun 1 1 = 1 :=
    narrowTwist.injective 1 (by rw [narrowTwist.right_inv, hn1])
  cases pos
  · -- first the narrow twist and the wide one backwards, then conjugate by the wide one
    simp only [Bool.false_eq_true, ↓reduceIte] at htracks ⊢
    have hY1 : (narrowTwist.trans wideTwist.symm).toFun 1 1 = 1 := by
      rw [PlaneMotion.trans_toFun_one, hn1, PlaneMotion.symm_toFun_one, hwi]
    have hY := hn.trans hw.symm
    have hT' := hT.congr_room isStageLeaf_chordLeaf hC hY hY1
        fun P hsub hP => by
      refine (Homotopic.of_eq (isTracks_chordPath hP) fun q hq => ((htracks P hsub q hq).symm :
        _ = F.tracks q)).symm.trans
          ((TrackGroup.mk_eq_mk (hS := hwn hP) (isTracks_chordPath hP)
            (isTracks_room hY hY1 hP)).1 ?_)
      rw [mk_chordPath hP, TrackGroup.mk_trans (isTracks_room hn hn1 hP)
          (isTracks_room hw.symm (by rw [PlaneMotion.symm_toFun_one, hwi]) hP)
          (isTracks_room hY hY1 hP),
        TrackGroup.mk_symm (isTracks_room hw hw1 hP)]
    have hbox : ∀ a ∈ Icc (-5 : ℝ) 7, ∀ b : ℝ, |b| ≤ 4 →
        wideTwist.toFun 1 ⟨chordLeaf 0 a, chordLeaf 1 b⟩ = ⟨chordLeaf 0 a, chordLeaf 1 b⟩ := by
      intro a ha b hb
      obtain ⟨hb, hb'⟩ := abs_le.1 hb
      have m := fun i => (hT.upright.strictMono i).monotone
      have hl := isStageLeaf_chordLeaf
      exact wideTwist_fixed ⟨hl.west_le.trans (m 0 ha.1), (m 0 ha.2).trans hl.east_le⟩
        (abs_le.2 ⟨hl.south_le.trans (m 1 hb), (m 1 hb').trans hl.north_le⟩) 1
    obtain ⟨T', v', hT'', hdeg'⟩ := hT'.exists_changeCoordinates wideTwist hT.upright.contDiff
      hT.upright.strictMono rfl hbox
    rw [show wideTwist.toFun 1 '' slots 1 = slots 1 by rw [slots_one, image_singleton, hw1]]
      at hT''
    have hC' : stageWindow 1 ⊆ wideTwist.toFun 1 '' C := fun w hw' =>
      ⟨wideTwist.invFun 1 w, hC (by simpa using (hw.mono sdiff_subset).symm.mem 1 hw'),
        wideTwist.right_inv 1 w⟩
    refine ⟨T', v', chordLeaf, _, hdeg'.trans hdeg, isStageLeaf_chordLeaf,
      hC', hT''.upright.isCompact,
      hT''.congr_room isStageLeaf_chordLeaf hC' (hw.symm.trans hn)
        (by rw [PlaneMotion.trans_toFun_one, PlaneMotion.symm_toFun_one, hwi, hn1])
        fun P _ hP => ?_⟩
    have hYt := (isTracks_room hY hY1 hP).changeCoordinates (hw.mono sdiff_subset) fun q hq =>
      (hP q hq).cases.elim (fun e => by rw [e, hw1]) fun h => hw 1 q h
    refine (TrackGroup.mk_eq_mk (hS := hwn hP) hYt
      (isTracks_room (hw.symm.trans hn) (by
        rw [PlaneMotion.trans_toFun_one, PlaneMotion.symm_toFun_one, hwi, hn1]) hP)).1 ?_
    have hws := isTracks_room hw.symm (by rw [PlaneMotion.symm_toFun_one, hwi]) hP
    rw [TrackGroup.mk_changeCoordinates (isTracks_room hY hY1 hP) (isTracks_room hw hw1 hP)
        (hY.mono sdiff_subset) (hw.mono sdiff_subset),
      TrackGroup.mk_trans (isTracks_room hn hn1 hP) hws,
      TrackGroup.mk_trans hws (isTracks_room hn hn1 hP),
      TrackGroup.mk_symm (isTracks_room hw hw1 hP)]
    group
  · simp only [↓reduceIte] at htracks ⊢
    have hX := hw.trans hn.symm
    have hX1 : (wideTwist.trans narrowTwist.symm).toFun 1 1 = 1 := by
      rw [PlaneMotion.trans_toFun_one, hw1, PlaneMotion.symm_toFun_one, hni]
    refine ⟨T, v, chordLeaf, C, hdeg, isStageLeaf_chordLeaf, hC, hcomp,
      hT.congr_room isStageLeaf_chordLeaf hC hX hX1 fun P hsub hP => ?_⟩
    have hrev : ∀ q ∈ P, PlaneMotion.reverse (moveOne 1 (chordPath (-1))) q = F.tracks q :=
      fun q hq => by
      rw [htracks P hsub q hq]
      funext z
      rcases eq_or_ne q 1 with rfl | hne
      · simp only [PlaneMotion.reverse, PlaneMotion.moveOne_self, chordPath_one]
      · simp only [PlaneMotion.reverse, PlaneMotion.moveOne_of_ne hne]
    refine (Homotopic.of_eq (isTracks_chordPath hP).reverse hrev).symm.trans
      ((TrackGroup.mk_eq_mk (hS := hwn hP) (isTracks_chordPath hP).reverse
        (isTracks_room hX hX1 hP)).1 ?_)
    rw [← TrackGroup.mk_inv (isTracks_chordPath hP), mk_chordPath hP,
      TrackGroup.mk_trans (isTracks_room hw hw1 hP)
        (isTracks_room hn.symm (by rw [PlaneMotion.symm_toFun_one, hni]) hP)
        (isTracks_room hX hX1 hP),
      TrackGroup.mk_symm (isTracks_room hn hn1 hP), mul_inv_rev, inv_inv]

end Canon.Clasper
