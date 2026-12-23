import Canon.CobordismGeneral.Values.Proofs.LowerUnits.TargetUnits
import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.Steps
import Canon.Lemmas.Supplements.CobordismAction.Proofs.AttachedPairs
import Canon.Lemmas.Supplements.CobordismAction.Proofs.BeadGrid

/-!
# Balls and discs with a bead

The balls with a bead are attached to the bordisms without beads exactly when the discs are.  For a
ball with a bead, cut through its middle, is a configuration of a cancelling pair: the disc is its
first box and the ball the long one.  Its old data have no bead, and in a target with adjoints they
carry a unit, because their corner is that of two zigzags.

## Main definitions

* `Supplements.ballMap e`: the configuration of a ball with a bead.
* `Supplements.ballOld e`: its old data.

## Main results

* `Supplements.classesOver_ballOld`: the unit among the old data.
* `Supplements.areAttached_ball_iff_disc`: balls and discs with a bead.
-/

open CategoryTheory Opposite HigherCat CobordismLow
open CobordismGeneral.Generation (cubeOld cubeRegion cubeOld_le cubeCell_le cubeLong_le cubeIndex
  cubeBox exists_isPushout_cubeCell exists_isPushout_cubeLong cubeFaces_le_cubeWith)
open CobordismGeneral.Values CobordismSingularities
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (elementMap)
open Canon (mapSpace)
open HigherBord HigherFusion
open Supplements.AxisStrand (beadInterval beaded resting)
open scoped Simplicial

noncomputable section

namespace Supplements

variable {len : Fin 3 → ℕ}

/-- The configuration of a ball with a bead. -/
def ballMap (e : GapBead len) : (Local.part (cubeRegion 1)).toDiagram ⟶ pictureDiagram len :=
  (BallCuts.elements isGoodOn_ballGrid (beaded e)).toHom

/-- The simplices of the old data of a ball with a bead. -/
def ballOldElements (e : GapBead len) :
    FaceElements (cubeOld 1) (withoutBeads len).toDiagram 0 :=
  (BallCuts.elements (s := cubeOld 1) (fun g hg => isGoodOn_ballGrid g hg.1) (beaded e)).lift
    (withoutBeads len) fun _ hg => BallCuts.toTuple_misses fun hl _ hq =>
      notMem_beadInterval hg hl hq

/-- The old data of a ball with a bead. -/
abbrev ballOld (e : GapBead len) :
    (Local.part (cubeOld 1)).toDiagram ⟶ (withoutBeads len).toDiagram :=
  (ballOldElements e).toHom

/-- The strand at rest below a bead. -/
abbrev restingBelow (e : GapBead len) : AxisStrand len ∅ := resting (e.1, e.2.castSucc)

/-- The old data are part of the configuration. -/
theorem ballOld_comp_ι (e : GapBead len) : ballOld e ≫ (withoutBeads len).ι =
    Local.Sub.homOfLE (Local.part_mono ((cubeOld_le 1).trans (cubeCell_le 1))) ≫ ballMap e := by
  ext d L x
  rfl

/-- Below the bead a strand with a bead is one at rest. -/
theorem toTuple_beaded_eq {k : Fin 3 → ℕ} {l m : ℕ} {X : BallCuts k l} {c : Fin (m + 1)}
    (e : GapBead len) (hX : c ≠ 0 → X.IsGood beadInterval) (hX' : c ≠ 0 → X.IsGood ∅)
    (h : ∀ p ∈ halfPlane X.intervals (BallCuts.rate l) X.height, p.1 < 1 / 8 → p.2.1 ≤ 11 / 10) :
    (X.toFlat (beaded e) c hX).toTuple = (X.toFlat (restingBelow e) c hX').toTuple := by
  refine BallCuts.toTuple_congr (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl rfl
    fun p hp hp' => ⟨?_, ?_⟩
  · change 4 * ((e.2 : ℕ) : ℝ) - 2 + 4 * AxisStrand.beadStep p.2.1 = 4 * ((e.2 : ℕ) : ℝ) - 2
    rw [AxisStrand.beadStep_of_le (h p hp hp'), mul_zero, add_zero]
  · exact ((beaded e).deriv_eq_zero _ fun h' => h'.1.not_ge (h p hp hp')).trans
      ((resting _).deriv_eq_zero _ id).symm

/-- The corner of the old data of a ball with a bead lies below the bead. -/
theorem cubePartMap_comp_ballOld (e : GapBead len) :
    cubePartMap 1 Local.pairCorner_le_old ≫
        cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) 1 ≫ ballOld e =
      cubeAll Local.pairCorner 1 ≫
        (BallCuts.restElements (restingBelow e) isCorner_ballGrid.isGoodOn).toHom := by
  ext d L x
  let y := ((cubeAll Local.pairCorner 1).app d).app L x
  refine congrArg (((withoutBeads len).toDiagram.obj d).map (L.unop.const ⦋0⦌ 0).op)
    (Subtype.ext (toTuple_beaded_eq e _ _ fun p hp _ => ?_))
  let n := Local.vertexMap (y.1 : Local.Index.mk 1 _ ⟶ d) 2 (Fin.last _)
  obtain ⟨h₀, -, -, h₁⟩ := BallCuts.of_mem_halfPlane _ hp
  replace h₁ : p.1 + cubicValue 0 1 p.2.1 < zigzagCut 2 n + 1 / 2 := h₁
  have h₂ : n ∈ ({0, 1} : Finset (Fin 3)) :=
    y.2.1.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have h₃ : ∀ n ∈ ({0, 1} : Finset (Fin 3)), zigzagCut 2 n ≤ 0 := fun n hn => by
    rw [zigzagCut_two]
    fin_cases n
    exacts [by norm_num, by norm_num, absurd hn (by decide)]
  have h₄ := h₃ _ h₂
  rw [cubicValue] at h₁
  nlinarith

/-- Cuts before a ball, and those through and behind it at times above its middle, are good for
strands at rest. -/
theorem hasGoodCuts_shell {k : Fin 3 → ℕ} {c : ∀ i : Fin 3, Fin (k i + 1) → ℝ}
    (h₀ : ∀ j, 15 ≤ abs (c 0 j))
    (h₁ : (∀ j, c 1 j = -2) ∨ (∀ y, 0 ≤ c 2 y) ∧ ∀ j, c 1 j = 0 ∨ c 1 j = 2)
    (h₂ : ∀ j, c 2 j ≤ 7 / 2) : HasGoodCuts c 0 1 ∅ := by
  have e : ∀ h, cubicValue 0 1 h = 3 * h ^ 2 - 2 := fun h => by
    rw [cubicValue]
    ring
  refine ⟨by norm_num, by norm_num, h₀, fun j => ?_, h₂, fun j h hh => ?_,
    fun j h t ht₀ ht₁ hh₀ hh₁ hh => ⟨fun hs => ?_, id⟩⟩
  · rcases h₁ with h₁ | ⟨-, h₁⟩
    · rw [h₁]
      norm_num
    · rcases h₁ j with h | h <;> rw [h] <;> norm_num
  · rw [e]
    obtain ⟨h₃, h₄⟩ := abs_le.1 hh
    rcases h₁ with h₁ | ⟨h₅, h₁⟩
    · rw [h₁] at h₃ h₄
      exact .inl (by nlinarith [h₂ (Fin.last _)])
    · rcases h₁ j with h' | h' <;> rw [h'] at h₃ h₄
      · exact .inr (by nlinarith [h₅ 0])
      · exact .inl (by nlinarith [h₂ (Fin.last _)])
  · have h₃ : h = 0 := by
      rw [cubicSlope] at hs
      linarith
    rw [e, h₃] at hh
    rcases h₁ with h₁ | ⟨h₁, -⟩
    · rw [h₁, h₃] at hh₁
      norm_num at hh₁
    · linarith [(abs_le.1 hh).1, h₁ j]

/-- A box of the old data of a ball with a bead is regular when it lies before the ball, or behind
its middle at times above the middle. -/
theorem exists_regular_ballOld (e : GapBead len) {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌} (h)
    (hcut : (∀ j, α.toOrderHom j ≤ 1) ∨ (∀ y, 1 ≤ β.toOrderHom y) ∧ ∀ j, 2 ≤ α.toOrderHom j) :
    ∃ z, SSet.π₀.mk (((toLastTwo 1 (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) 1 ≫
        ballOld e)).app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) ⟨pairFace α β, h⟩) =
      SSet.π₀.mk (((Functor.whiskerLeft (lastTwo 1)
        (degenerateLast (withoutBeads len).toDiagram)).app
          (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z) := by
  let X := ballGrid.reindex (Local.vertexMap (lastTwoFace α β))
  have hlow : ∀ n : Fin 4, n ≤ 1 → ballGrid.cut 1 n 1 = -2 := fun n hn => by
    rw [ballGrid_cut_one]
    fin_cases n
    exacts [by norm_num, by norm_num, absurd hn (by decide), absurd hn (by decide)]
  have hhigh : ∀ n : Fin 4, 2 ≤ n → ballGrid.cut 1 n 1 = 0 ∨ ballGrid.cut 1 n 1 = 2 :=
    fun n hn => by
      rw [ballGrid_cut_one]
      fin_cases n
      exacts [absurd hn (by decide), absurd hn (by decide), .inl (by norm_num),
        .inr (by norm_num)]
  have hlevel : ∀ n : Fin 3, zigzagCut 2 n ≤ 7 / 2 ∧ (1 ≤ n → 0 ≤ zigzagCut 2 n) := fun n => by
    rw [zigzagCut_two]
    fin_cases n <;> norm_num
  have hgood : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasGoodCuts
      (fun i j => if i = 2 then between (X.cut i j 1) 0 t else X.cut i j 1) (X.fst 1)
        (between (X.snd 1) 1 t) ∅ := fun t ht => by
    change HasGoodCuts _ 0 (between 1 1 t) ∅
    rw [between_self]
    refine hasGoodCuts_shell (fun j => le_abs_zigzagCut _)
      (hcut.imp (fun h j => hlow _ (h j)) fun h => ⟨fun y => ?_, fun j => hhigh _ (h.2 j)⟩)
      fun y => ?_
    · have h' := (between_mem_Icc ht (u := 0) (v := 7 / 2)
        ⟨(hlevel (β.toOrderHom y)).2 (h.1 y), (hlevel (β.toOrderHom y)).1⟩
          (y := 0) ⟨le_rfl, by norm_num⟩).1
      exact h'
    · have h' := between_le_between ht (hlevel (β.toOrderHom y)).1
        (by norm_num : (0 : ℝ) ≤ 7 / 2)
      exact h'.trans_eq (between_self _ _)
  have hX : X.IsGood ∅ := fun s => by
    have h' := hgood 0 ⟨le_rfl, zero_le_one⟩
    simp only [between, zero_mul, add_zero, ite_self] at h'
    exact h'
  obtain ⟨z, hz⟩ := BallCuts.exists_degenerateLast (restingBelow e) hX hgood
  refine ⟨z, (congrArg SSet.π₀.mk ?_).trans hz⟩
  refine ((ballOldElements e).toHom_app (lastTwoFace α β)
    (cubeFaces_le_cubeWith 1 (Local.pairOld_le.trans Local.pairCell_le) h)).trans
      (Subtype.ext (toTuple_beaded_eq e _ _ fun p hp _ => ?_))
  obtain ⟨h₀, ⟨h₁, h₂⟩, -, h₃⟩ := BallCuts.of_mem_halfPlane _ hp
  replace h₁ : ballGrid.cut 1 (α.toOrderHom 0) 1 - 1 / 4 < -p.2.1 := h₁
  replace h₂ : -p.2.1 < ballGrid.cut 1 (α.toOrderHom (Fin.last _)) 1 + 1 / 4 := h₂
  replace h₃ : p.1 + cubicValue 0 1 p.2.1 < zigzagCut 2 (β.toOrderHom (Fin.last _)) + 1 / 2 := h₃
  rcases hcut with hcut | ⟨-, hcut⟩
  · rw [hlow _ (hcut _)] at h₂
    have h₄ := (hlevel (β.toOrderHom (Fin.last _))).1
    rw [cubicValue] at h₃
    nlinarith
  · rcases hhigh _ (hcut 0) with h₄ | h₄ <;> rw [h₄] at h₁ <;> linarith

/-- The regular boxes of the old data of a ball with a bead. -/
theorem hasRegularBoxes_ballOld (e : GapBead len) :
    HasRegularBoxes (toLastTwo 1 (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) 1 ≫
      ballOld e)) (Functor.whiskerLeft (lastTwo 1) (degenerateLast (withoutBeads len).toDiagram)) :=
  ⟨exists_regular_ballOld e _ (.inl (by decide)),
    exists_regular_ballOld e _ (.inr ⟨by decide, by decide⟩)⟩

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- **A unit among the old data of a ball with a bead.** -/
theorem classesOver_ballOld (hC : IsSymmetricMonoidalComplete C) (hA : HasAdjoints (C.obj (1 : ℕ)))
    (e : GapBead len) :
    Local.classesOver (ballOld e) (boundaryUnitClasses (j := 1) hC) = Set.univ := by
  refine classesOver_boundaryUnitClasses_eq_univ hC hA (isConstantLast_forgetLast _)
    (hasRegularBoxes_ballOld e) (isBirthMember_zigzag (restingBelow e))
    (isMirroredMember_zigzag (restingBelow e)) (π₀_mk_cornerShift_zigzag (restingBelow e)) ?_
  rw [cubePartMap_comp_ballOld, cubePartMap_comp_toHom _ _ isGoodOn_pairRegion
    isCorner_zigzag.isGoodOn]
  exact mapSpace.π₀_mk_ofHom_comp_left _ (BallCuts.π₀_mk_restElements_eq _
    (isCorner_ballGrid.path isCorner_zigzag).isGoodOn isCorner_ballGrid.isGoodOn
      isCorner_zigzag.isGoodOn)

/-- The configuration of a ball with a bead on a box. -/
theorem comp_ballMap (e : GapBead len) {v : ∀ i, Fin 2 ↪o Fin ((Local.pairIndex i).len + 1)}
    {u : Local.corep (Local.Index.mk 1 (cubeIndex 3)) ⟶ (Local.part (cubeRegion 1)).toDiagram}
    (hu : u ≫ (Local.part (cubeRegion 1)).ι = Local.faceMap (cubeBox 1 v) (.refl (Fin 1)))
    {X : BallCuts (fun _ => 1) 0} (hX : X.IsGood beadInterval)
    (hcut : ∀ i j s, ballGrid.cut i (cubeBox 1 v i j) s = X.cut i j s) (hfst : ∀ s, 0 = X.fst s)
    (hsnd : ∀ s, 1 = X.snd s) :
    u ≫ ballMap e = elementMap (F := pictureDiagram len) (d := Local.Index.mk 1 fun _ => ⦋1⦌)
      (X.toFlat (beaded e) 1 fun _ => hX).toTuple := by
  have key : ∀ g, g = Local.vertexIndex 1 (fun i => .mk (cubeBox 1 v i).toOrderHom) →
      ∀ hs, (BallCuts.elements isGoodOn_ballGrid (beaded e)).val
        (d := Local.Index.mk 1 fun _ => ⦋1⦌) g hs =
          (X.toFlat (beaded e) 1 fun _ => hX).toTuple := by
    rintro _ rfl hs
    exact BallCuts.toTuple_congr (fun i j s => hcut i j s.1) (fun s => hfst s.1)
      (fun s => hsnd s.1) rfl rfl fun _ _ _ => ⟨rfl, rfl⟩
  exact (FaceElements.comp_toHom _ hu).trans (congrArg elementMap (key _
    (Local.faceHom_refl _ (fun i => .mk (cubeBox 1 v i).toOrderHom) fun _ _ => rfl) _))

/-- **Balls with a bead are attached** to the bordisms without beads exactly when the discs with a
bead are. -/
theorem areAttached_ball_iff_disc (hC : IsSymmetricMonoidalComplete C)
    (hA : HasAdjoints (C.obj (1 : ℕ))) {S S' : Local.Diagram 3} {r : S ⟶ S'} [Mono r]
    {e : pictureDiagram len ⟶ S'} {f : (withoutBeads len).toDiagram ⟶ S}
    (hf : f ≫ r = (withoutBeads len).ι ≫ e) {J : Type} (b : J → GapBead len) :
    AreAttached C r (Local.part (Local.boundary 1 fun _ => .mk 1)).ι
        (fun j => elementMap ((e.app (Local.Index.mk 1 fun _ => .mk 1)).app (op (.mk 0))
          (beadBall (b j)))) ↔
      AreAttached C r (Local.part (Local.boundary 1 fun _ => .mk 1)).ι
        (fun j => elementMap ((e.app (Local.Index.mk 1 fun _ => .mk 1)).app (op (.mk 0))
          (beadDisc (b j)))) := by
  obtain ⟨-, c, -, hc, -⟩ := exists_isPushout_cubeCell 1
  obtain ⟨-, c', -, hc', -⟩ := exists_isPushout_cubeLong 1
  have key := areAttached_upperLeft_iff_long (m := 1) (r := r) (a := fun j => ballMap (b j) ≫ e)
    hC (s := fun j => ballOld (b j) ≫ f)
    (fun j => by rw [Category.assoc, hf, ← Category.assoc, ballOld_comp_ι, Category.assoc])
    (fun j => by
      rw [Local.classesOver_comp, classesOver_ballOld hC hA]
      rfl)
    (u := c ≫ Local.Sub.homOfLE (Local.part_mono (cubeCell_le 1)))
    (l := c' ≫ Local.Sub.homOfLE (Local.part_mono (cubeLong_le 1))) hc hc'
  have hcut : ∀ i j s, ballGrid.cut i (cubeBox 1 Local.upperLeftVertices i j) s =
      discCuts.cut i j s := fun i j s => by
    match i with
    | 0 =>
      refine (zigzagCut_zero (j : Fin 2)).trans (?_ : _ = (![-15, 15] : Fin 2 → ℝ) j)
      fin_cases j <;> norm_num
    | 1 =>
      refine (ballGrid_cut_one ((![0, 2] : Fin 2 → Fin 4) j) s).trans
        (?_ : _ = (![-2, 0] : Fin 2 → ℝ) j)
      fin_cases j <;> norm_num
    | 2 =>
      refine (zigzagCut_two ((![1, 2] : Fin 2 → Fin 3) j)).trans
        (?_ : _ = (![0, 7 / 2] : Fin 2 → ℝ) j)
      fin_cases j <;> norm_num
  have hcut' : ∀ i j s, ballGrid.cut i (cubeBox 1 Local.longVertices i j) s =
      ballCuts.cut i j s := fun i j s => by
    match i with
    | 0 =>
      refine (zigzagCut_zero (j : Fin 2)).trans (?_ : _ = (![-15, 15] : Fin 2 → ℝ) j)
      fin_cases j <;> norm_num
    | 1 =>
      refine (ballGrid_cut_one ((![0, 3] : Fin 2 → Fin 4) j) s).trans
        (?_ : _ = (![-2, 2] : Fin 2 → ℝ) j)
      fin_cases j <;> norm_num
    | 2 =>
      refine (zigzagCut_two ((![0, 2] : Fin 2 → Fin 3) j)).trans
        (?_ : _ = (![-(7 / 2), 7 / 2] : Fin 2 → ℝ) j)
      fin_cases j <;> norm_num
  have hdisc : ∀ j, (c ≫ Local.Sub.homOfLE (Local.part_mono (cubeCell_le 1))) ≫ ballMap (b j) ≫ e =
      elementMap ((e.app (Local.Index.mk 1 fun _ => .mk 1)).app (op (.mk 0)) (beadDisc (b j))) :=
    fun j => (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e) (comp_ballMap (b j) hc
      isGood_discCuts hcut (fun _ => rfl) fun _ => rfl)).trans (Local.elementMap_comp _ e))
  have hball : ∀ j, (c' ≫ Local.Sub.homOfLE (Local.part_mono (cubeLong_le 1))) ≫ ballMap (b j) ≫
      e = elementMap ((e.app (Local.Index.mk 1 fun _ => .mk 1)).app (op (.mk 0))
        (beadBall (b j))) :=
    fun j => (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e) (comp_ballMap (b j) hc'
      isGood_ballCuts hcut' (fun _ => rfl) fun _ => rfl)).trans (Local.elementMap_comp _ e))
  simp only [hdisc, hball] at key
  exact key.symm

end Supplements
