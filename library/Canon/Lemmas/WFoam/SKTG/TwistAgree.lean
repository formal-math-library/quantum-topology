import Canon.Lemmas.WFoam.SKTG.TwistHexagon
import Canon.Lemmas.WFoam.SKTG.TwistValue
import Canon.Lemmas.WFoam.Unique.TwistChord
import Canon.Lemmas.WFoam.Unique.TwistSeries

/-!
# The values of an expansion on the twisted bubbles

A homomorphic expansion of knotted graphs with a horizontal chord associator as its value on
the associator is drawn on the twisted bubbles with `exp (± t / 2)`, `t` the two arrows between
their middle edges: the two series solve the hexagon equation, are inverse to each other with
one turned over, and their difference in degree one is the chord of the crossing, so they are
these exponentials.

## Main results

* `WFoamB.SKTG.isDrawn_twistDiagram`.
* `WFoamB.SKTG.mk_alphaLin_twistDiagram`.
-/

namespace WFoamB

open Diagram StrandDiagram
open IsFoamOf (toFoam)
open GradedCompletion (component exp ofHomogeneous)
open ArrowAlgebra (Series degreePart)
open StrandWords (chordArrows)

namespace SKTG

open IsHomomorphicExpansionU (resolve chords resolution)

variable {K : Type*} [Field K] [CharZero K]
  {Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}

theorem isFrame_toFoam_middleFrame : (toFoam (middleFrame 2 1)).IsFrame 2 :=
  toFoam_middleFrame ▸ isFrame_twistFrame

omit [CharZero K] in
theorem fill_toFoam_twist_injective :
    Function.Injective (ArrowSpace.fill K true (n := 2) (toFoam (middleFrame 2 1))) :=
  toFoam_middleFrame ▸ ArrowSpace.fill_twistFrame_injective true

theorem resolve_twistDiagram_spec (up : Bool) (T : Finset ℕ) :
    IsDiagram (resolve (twistDiagram up) T) ∧
      ((resolve (twistDiagram up) T).skeleton : Diagram Unit) =
        ((twistDiagram up).skeleton : Diagram Unit) := by
  obtain ⟨b, hb⟩ := resolve_twistDiagram up T
  rw [hb]
  exact ⟨isDiagram_twistDiagram b, by rw [skeleton_twistDiagram, skeleton_twistDiagram]⟩

omit [CharZero K] in
/-- The two twisted bubbles differ in degree one by the chord of their crossing. -/
theorem IsDrawn.component_one_sub (hZ : IsHomomorphicExpansionU K Z) {E E' : Series K 2}
    (hE : IsDrawn Z (twistDiagram true) (middleFrame 2 1) E)
    (hE' : IsDrawn Z (twistDiagram false) (middleFrame 2 1) E') :
    component (degreePart K 2) 1 E - component (degreePart K 2) 1 E' =
      (chordArrows K (0 : Fin 2) 1 : ArrowAlgebra K 2) := by
  have hd := isDiagram_twistDiagram true
  have hd' := isDiagram_twistDiagram false
  have hF := ChordSpace.isChordFrame_middleFrame (x := 2) (y := 1) (Or.inr ⟨rfl, rfl⟩)
  let g := singularOf hd (k := 1) {0} (by decide) rfl (resolve_twistDiagram_spec true)
  have hz := extend_resolution hZ (α := (ofDiagram _ hd).1) g
  let x' : sKTG.Obj (ofDiagram _ hd).1 := ⟨Quot.mk _ (twistDiagram false),
    ((ofDiagram _ hd').2.2.1), by
      rw [quot_skeleton_twistDiagram]
      exact (ofDiagram _ hd').2.2.2.trans (quot_skeleton_twistDiagram false)⟩
  have hr : resolution K 1 (ofDiagram _ hd).1.1 g =
      Finsupp.single (ofDiagram _ hd).2 (1 : K) + Finsupp.single x' (-1 : K) := by
    rw [resolution]
    change ∑ T ∈ ({0} : Finset ℕ).powerset, _ = _
    rw [show ({0} : Finset ℕ).powerset = {∅, {0}} by decide, Finset.sum_pair (by decide)]
    refine congrArg₂ (fun u v => u + v)
      (congrArg₂ Finsupp.single (Subtype.ext ?_) ((Finset.prod_singleton _ _).trans ?_))
      (congrArg₂ Finsupp.single (Subtype.ext ?_) ((Finset.prod_singleton _ _).trans ?_))
    · exact congrArg (Quot.mk _) (IsHomomorphicExpansionU.resolve_empty _)
    · exact if_pos (show sgn (resolve (twistDiagram true) ∅) 0 = true by decide)
    · exact congrArg (Quot.mk _)
        (show resolve (twistDiagram true) {0} = twistDiagram false by decide)
    · exact if_neg (show ¬sgn (resolve (twistDiagram true) {0}) 0 = true by decide)
  rw [hr] at hz
  have hsum : sKTG.extend K Z (ofDiagram _ hd).1
      (Finsupp.single (ofDiagram _ hd).2 (1 : K) + Finsupp.single x' (-1 : K)) 1 =
        Z _ (ofDiagram _ hd).2 1 + -Z _ x' 1 := by
    rw [AlgStructure.extend, Finsupp.sum_add_index' (h := fun a c => c • Z _ a 1)
      (fun _ => zero_smul K _) (fun _ _ _ => add_smul _ _ _),
      Finsupp.sum_single_index (h := fun a c => c • Z _ a 1) (zero_smul K _),
      Finsupp.sum_single_index (h := fun a c => c • Z _ a 1) (zero_smul K _),
      one_smul]
    exact congrArg _ (Subtype.ext (neg_one_smul K _))
  rw [hsum, Submodule.coe_add, Submodule.coe_neg] at hz
  obtain ⟨c, hc⟩ := Submodule.mkQ_surjective (ChordRel K) (Z _ (ofDiagram _ hd).2 1).1
  obtain ⟨c', hc'⟩ := Submodule.mkQ_surjective (ChordRel K) (Z _ x' 1).1
  have hs : ChordSpace.sumDirs K (Finsupp.single (arrow (0 : Fin 2) 1) (1 : K)) =
      (chordArrows K (0 : Fin 2) 1 : ArrowAlgebra K 2) := by
    rw [ChordSpace.sumDirs, Finsupp.linearCombination_single, one_smul,
      show (arrow (0 : Fin 2) 1).degree = 1 by decide,
      show (Finset.range 1).powerset = {∅, {0}} by decide, Finset.sum_pair (by decide),
      show flipDirs ∅ (arrow (0 : Fin 2) 1) = arrow 0 1 by decide,
      show flipDirs {0} (arrow (0 : Fin 2) 1) = arrow 1 0 by decide]
    rfl
  have hcc : ChordSpace.mk K (c + -c') =
      ChordSpace.fillChord K (middleFrame 2 1) (Finsupp.single (arrow (0 : Fin 2) 1) 1) := by
    rw [map_add, map_neg, ChordSpace.fillChord, Finsupp.linearCombination_single, one_smul]
    exact (congrArg₂ (fun a b => a + -b) hc hc').trans
      (hz.trans (show ChordSpace.of K (chords (twistDiagram true) {0}) = _ from
        ChordRel.cls_relisted (by decide +kernel)))
  have h := mk_alphaLin_fillChord hF isFrame_toFoam_middleFrame (d := 1)
    (by rw [hs]; exact (chordArrows K (0 : Fin 2) 1).2) hcc
  rw [map_add, map_neg, map_add, map_neg,
    (hE _ (ofDiagram _ hd).2 rfl).mk_alphaLin hF isFrame_toFoam_middleFrame hc,
    (hE' _ x' rfl).mk_alphaLin hF isFrame_toFoam_middleFrame hc', hs] at h
  refine fill_toFoam_twist_injective ?_
  rw [map_sub, sub_eq_add_neg]
  exact h

/-- **The values on the twisted bubbles are drawn with `exp (± t / 2)`.** -/
theorem isDrawn_twistDiagram (hZ : IsHomomorphicExpansionU K Z) {Φ : KV.Ass K (Fin 3)}
    (hA : IsHorizontalChordAssociator Φ) (h : IsHorizontalSeries K (Z _ sKTG.rightAssociator.2) Φ)
    (up : Bool) :
    IsDrawn Z (twistDiagram up) (middleFrame 2 1) (exp ((if up then (1 / 2 : K) else -(1 / 2)) •
      ofHomogeneous (degreePart K 2) 1 (chordArrows K 0 1))) := by
  set P := KV.Ass.evalGen
    ![chordArrows K (0 : Fin 3) 1, chordArrows K 0 2, chordArrows K 1 2] Φ with hP
  have hPd : IsDrawn Z associatorDiagram wordFrame P :=
    isDrawn_associatorDiagram (fun i => by fin_cases i <;> rfl) h
  have hP0 : component (degreePart K 3) 0 P = 1 := by
    obtain ⟨Ψ, hΨ, hΦ⟩ := hA
    have h0 : component (FreeAlgebra.gradedPart K (Fin 2)) 0 Ψ = 1 := by
      have e := KV.Ass.component_zero_eq_zero_iff.mpr
        (show KV.Ass.coeff [] (Ψ - 1) = 0 by
          rw [map_sub, KV.Ass.coeff_one, if_pos rfl, hΨ.1.1, sub_self])
      rwa [map_sub, GradedCompletion.component_zero_one, sub_eq_zero] at e
    rw [hP, StrandWords.evalGen_chords_eq hΦ, KV.Ass.component_evalGen, h0, map_one]
  obtain ⟨E, hE, hf⟩ := exists_isDrawn (Z := Z) (isDiagram_twistDiagram true) (Or.inr ⟨rfl, rfl⟩)
    (quot_skeleton_twistDiagram true)
  obtain ⟨E', hE', -⟩ := exists_isDrawn (Z := Z) (isDiagram_twistDiagram false)
    (Or.inr ⟨rfl, rfl⟩) (quot_skeleton_twistDiagram false)
  have h0 : ∀ {b : Bool} {X : Series K 2}, IsDrawn Z (twistDiagram b) (middleFrame 2 1) X →
      component (degreePart K 2) 0 X = 1 := fun {b X} hX =>
    hX.component_zero hZ (isDiagram_twistDiagram b) (Or.inr ⟨rfl, rfl⟩)
      isFrame_toFoam_middleFrame fill_toFoam_twist_injective (resolve_twistDiagram_spec b)
      (ChordRel.cls_relisted (by cases b <;> decide +kernel))
  have hinv := IsDrawn.join_twist hZ hE hE' (isDrawn_bubbleDiagram hZ)
    (Quot.sound isotopic_twist_twist) isDiagram_bubbleDiagram
  obtain ⟨e, e'⟩ := StrandWords.eq_exp_chord_of_isHexagonSeries hP0
    (StrandWords.component_one_evalGen_eq_zero hA)
    (StrandWords.hexagon_exp_chord hA (Or.inl rfl)) (StrandWords.hexagon_exp_chord hA (Or.inr rfl))
    (h0 hE) (h0 hE') (hexagon hZ hPd true hE) (hexagon hZ hPd false hE') hinv.symm hf
    (hE.component_one_sub hZ hE')
  cases up
  · rw [if_neg Bool.false_ne_true, ← e']
    exact hE'
  · rw [if_pos rfl, ← e]
    exact hE

/-- **The image under `α` of the values on the twisted bubbles.** -/
theorem mk_alphaLin_twistDiagram (hZ : IsHomomorphicExpansionU K Z) {Φ : KV.Ass K (Fin 3)}
    (hA : IsHorizontalChordAssociator Φ) (h : IsHorizontalSeries K (Z _ sKTG.rightAssociator.2) Φ)
    {up : Bool}
    {α : sKTGSig.Kind} {x : sKTG.Obj α} (hx : x.1 = Quot.mk _ (twistDiagram up)) {m : ℕ}
    {c : ChordRel.Diag →₀ K} (hc : ChordSpace.mk K c = (Z α x m).1) :
    ArrowSpace.mk K true (IsCompatible.alphaLin K c) =
      ArrowSpace.fillSeries K true twistFrame (exp ((if up then (1 / 2 : K) else -(1 / 2)) •
        ofHomogeneous (degreePart K 2) 1 (chordArrows K 0 1))) m := by
  rw [← toFoam_middleFrame]
  exact (isDrawn_twistDiagram hZ hA h up α x hx).mk_alphaLin
    (ChordSpace.isChordFrame_middleFrame (Or.inr ⟨rfl, rfl⟩)) isFrame_toFoam_middleFrame hc

end SKTG

end WFoamB
