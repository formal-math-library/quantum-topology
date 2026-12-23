import Canon.Other.Proofs.Lemmas.FiniteType.KZ.NilpotentSpan
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.LetterValue
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.Middle
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.ModelArcs
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.ArcPath
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.GluedWords

/-!
# The operators of the model of a closed braid and the glued series of the braid

The circles of the closure run through the strands in the order in which the components of the
model run through its arcs. So an element that realises a series at the operators of the pairs of
strands reads off as the glued part of the series, and a product of values of letters that realise
their series reads off as the glued series of the braid.

## Main definitions

* `Canon.Kontsevich.ClosedBraid.wordOperator`: the product of the operators of the letters of a
  word.

## Main results

* `Canon.Kontsevich.ClosedBraid.followsArcs_closureGluing`: the gluing follows the arcs.
* `Canon.Kontsevich.ClosedBraid.realizes_wordValue`: products of letters.
* `Canon.Kontsevich.ClosedBraid.readOff_eq_glue_closure`: the read-off value.
* `Canon.Kontsevich.ClosedBraid.readOff_wordOperator_eq_glue`: that of the operators of the
  letters.
-/

noncomputable section

namespace Canon.Kontsevich.ClosedBraid

open FiniteType FiniteType.CupTree Gluing

variable {n m : ℕ} {w : BraidWord n} {ε : ℝ}

/-- The strand and the direction of the `k`-th piece of a circle, from its first falling one. -/
def circlePiece (π : Equiv.Perm (Fin n)) (x : Fin n) (k : ℕ) : Fin (n + n) × Bool :=
  if k % 2 = 0 then (leftStrand ((π ^ (k / 2)) x), false) else (rightStrand ((π ^ (k / 2)) x), true)

/-- The list of pairs of pieces as a list of pieces. -/
theorem flatMap_range_eq_map (π : Equiv.Perm (Fin n)) (x : Fin n) (j : ℕ) :
    ((List.range j).flatMap fun i =>
      [(leftStrand ((π ^ i) x), false), (rightStrand ((π ^ i) x), true)]) =
      (List.range (2 * j)).map (circlePiece π x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (2 * j + 1) / 2 = j := by omega
    rw [List.range_succ, List.flatMap_append, ih, show 2 * (j + 1) = 2 * j + 1 + 1 by ring,
      List.range_succ, List.range_succ, List.map_append, List.map_append, List.append_assoc]
    simp [circlePiece, h]

/-- The gluing of the closure follows the arcs of the model. -/
theorem followsArcs_closureGluing :
    Mesh.FollowsArcs ((modelMesh w).GoesUp (modelCurves w ε)) (strandArc w)
      (closureGluing (BraidWord.track w).perm (startPos w)) := by
  classical
  intro c
  set π := (BraidWord.track w).perm
  set x := startPos w c
  have hper : (π ^ turns w c) x = x := by
    rw [← Equiv.Perm.iterate_eq_pow]
    exact Function.iterate_minimalPeriod
  have hpos : ∀ (k : Fin ((modelMesh w).num c)),
      ((strandArc w).symm ⟨c, k⟩, decide ((modelMesh w).GoesUp (modelCurves w ε) ⟨c, k⟩)) =
        circlePiece π x (((k : ℕ) + 1) % (2 * turns w c)) := by
    intro k
    have hk : (k : ℕ) < 2 * turns w c := k.isLt
    obtain ⟨s, hs⟩ : ∃ s, strandArc w s = ⟨c, k⟩ := (strandArc w).surjective _
    rw [← hs, Equiv.symm_apply_apply]
    induction s using Fin.addCases with
    | left q =>
      rw [show Fin.castAdd n q = leftStrand q from rfl, strandArc_leftStrand] at hs ⊢
      rw [decide_eq_false (not_goesUp_leftArc q)]
      obtain ⟨rfl, hv⟩ : circleOf w (π.symm q) = c ∧ 2 * (turnOf w (π.symm q) : ℕ) + 1 = k := by
        obtain ⟨c', k'⟩ := (⟨c, k⟩ : (modelMesh w).Arc)
        exact ⟨congrArg Sigma.fst hs, congrArg (fun a : (modelMesh w).Arc => (a.2 : ℕ)) hs⟩
      have hq : (π ^ ((turnOf w (π.symm q) : ℕ) + 1)) x = q := by
        rw [pow_succ', Equiv.Perm.mul_apply, pow_turnOf, Equiv.apply_symm_apply]
      rcases (show (k : ℕ) + 1 < 2 * turns w (circleOf w (π.symm q)) ∨ (k : ℕ) + 1 = 2 * turns w
          (circleOf w (π.symm q)) by omega) with h | h
      · rw [Nat.mod_eq_of_lt h, circlePiece, if_pos (by omega),
          show ((k : ℕ) + 1) / 2 = (turnOf w (π.symm q) : ℕ) + 1 by omega, hq]
      · rw [h, Nat.mod_self, circlePiece, if_pos (by omega), Nat.zero_div, pow_zero,
          Equiv.Perm.one_apply,
          show x = q by
            rw [← hq, show (turnOf w (π.symm q) : ℕ) + 1 = turns w (circleOf w (π.symm q)) by omega,
              hper]]
    | right p =>
      rw [show Fin.natAdd n p = rightStrand p from rfl, strandArc_rightStrand] at hs ⊢
      rw [decide_eq_true (goesUp_rightArc p)]
      obtain ⟨rfl, hv⟩ : circleOf w p = c ∧ 2 * (turnOf w p : ℕ) = k :=
        ⟨congrArg Sigma.fst hs, congrArg (fun a : (modelMesh w).Arc => (a.2 : ℕ)) hs⟩
      rw [Nat.mod_eq_of_lt (by omega), circlePiece, if_neg (by omega),
        show ((k : ℕ) + 1) / 2 = (turnOf w p : ℕ) by omega, pow_turnOf]
  rw [closureGluing, flatMap_range_eq_map]
  refine ⟨1, List.ext_getElem ?_ fun i h₁ h₂ => ?_⟩
  · simp only [List.length_rotate, List.length_map, List.length_range, List.length_finRange]
    rfl
  · rw [List.getElem_rotate, List.getElem_map, List.getElem_map, List.getElem_range,
      List.getElem_finRange, hpos]
    simp only [List.length_map, List.length_range]
    rfl

variable {B : Type*} [Ring B] [Algebra ℂ B]

/-- Products of values of letters that realise their series realise the series of the word. -/
theorem realizes_wordValue {T : Fin (n + n) → Fin (n + n) → B} {Φ : ChordSeries ℂ 3}
    {V : Equiv.Perm (Fin n) → Fin (n - 1) × Bool → B}
    (hV : ∀ σ l, ChordSeries.Realizes m (permFamily σ T) (V σ l) (letterValue Φ l.1 l.2))
    {val : Equiv.Perm (Fin n) → BraidWord n → B} (hnil : ∀ σ, val σ [] = 1)
    (hcons : ∀ σ l w, val σ (l :: w) = val (σ * letterPerm l) w * V σ l) (u : BraidWord n) :
    ∀ σ, ChordSeries.Realizes m (permFamily σ T) (val σ u) (braidValue Φ u) := by
  induction u with
  | nil => exact fun σ => hnil σ ▸ ChordSeries.Realizes.one
  | cons l u ih =>
    intro σ
    rw [hcons, braidValue]
    refine ((ChordSeries.Realizes.extendStrands _ ?_)).mul (hV σ l)
    have h := ih (σ * letterPerm l)
    rw [← permFamily_mul] at h
    exact h

/-- What realises a series at the operators of the strands of the model reads off as the glued
part of the series. -/
theorem readOff_eq_glue_closure
    {Y : ((modelMesh w).pairMap ((modelMesh w).GoesUp (modelCurves w ε)) m).Operator}
    {y : ChordSeries ℂ (n + n)}
    (h : ChordSeries.Realizes m (fun a b => (modelMesh w).pairOp
      ((modelMesh w).GoesUp (modelCurves w ε)) m (strandArc w a) (strandArc w b)) Y y) :
    ((modelMesh w).pairMap ((modelMesh w).GoesUp (modelCurves w ε)) m).readOff Y =
      ChordSpace.ofFramed ℂ (FramedChordSpace.glue (isGluing_closureGluing w)
        (ChordSeries.component ℂ (n + n) m y)) :=
  Mesh.readOff_eq_glue_of_realizes _ followsArcs_closureGluing h

/-- The product of the values of the letters of a word reads off as the glued series of the
word. -/
theorem readOff_wordValue_eq_glue {Φ : ChordSeries ℂ 3}
    {T : Fin (n + n) → Fin (n + n) →
      ((modelMesh w).pairMap ((modelMesh w).GoesUp (modelCurves w ε)) m).Operator}
    (hT : T = fun a b => (modelMesh w).pairOp
      ((modelMesh w).GoesUp (modelCurves w ε)) m (strandArc w a) (strandArc w b))
    {V : Equiv.Perm (Fin n) → Fin (n - 1) × Bool → _}
    (hV : ∀ σ l, ChordSeries.Realizes m (permFamily σ T) (V σ l) (letterValue Φ l.1 l.2))
    {val : Equiv.Perm (Fin n) → BraidWord n → _} (hnil : ∀ σ, val σ [] = 1)
    (hcons : ∀ σ l u, val σ (l :: u) = val (σ * letterPerm l) u * V σ l) :
    ((modelMesh w).pairMap ((modelMesh w).GoesUp (modelCurves w ε)) m).readOff (val 1 w) =
      ChordSpace.ofFramed ℂ (FramedChordSpace.glue (isGluing_closureGluing w)
        (ChordSeries.component ℂ (n + n) m (braidValue Φ w))) := by
  have h := realizes_wordValue hV hnil hcons w 1
  have e : permFamily (1 : Equiv.Perm (Fin n)) T = T := by
    funext a b
    simp [permFamily, rightPerm]
  rw [e, hT] at h
  exact readOff_eq_glue_closure h

section Operator

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- The product of the operators of the letters of a word, the first letter at the bottom, the
strands renamed after each letter. -/
def wordOperator (T : Fin (n + n) → Fin (n + n) → 𝔸) : Equiv.Perm (Fin n) → BraidWord n → 𝔸
  | _, [] => 1
  | σ, l :: u => wordOperator T (σ * letterPerm l) u * letterOperator (permFamily σ T) l.1 l.2

end Operator

set_option maxSynthPendingDepth 3 in
/-- The operators of the letters at the scaled operators of the model read off as the glued
series that the KZ associator gives to the braid. -/
theorem readOff_wordOperator_eq_glue :
    ((modelMesh w).pairMap ((modelMesh w).GoesUp (modelCurves w ε)) m).readOff
        (wordOperator ((modelMesh w).scaledFamily ((modelMesh w).GoesUp (modelCurves w ε)) m
          (strandArc w) (2 * Real.pi * Complex.I : ℂ)⁻¹) 1 w) =
      ChordSpace.ofFramed ℂ (FramedChordSpace.glue (isGluing_closureGluing w)
        (ChordSeries.component ℂ (n + n) m (braidValue kzAssociator w))) := by
  have hR : ∀ a b, (modelMesh w).pairOp ((modelMesh w).GoesUp (modelCurves w ε)) m
      (strandArc w a) (strandArc w b) ∈
        ((modelMesh w).pairMap ((modelMesh w).GoesUp (modelCurves w ε)) m).letters := fun a b => by
    simpa [Mesh.scaledFamily] using Mesh.scaledFamily_mem (M := modelMesh w)
      (up := (modelMesh w).GoesUp (modelCurves w ε)) (m := m) (e := strandArc w) (c := 1) a b
  refine readOff_wordValue_eq_glue rfl
    (V := fun σ l => letterOperator (permFamily σ ((modelMesh w).scaledFamily
      ((modelMesh w).GoesUp (modelCurves w ε)) m (strandArc w) (2 * Real.pi * Complex.I : ℂ)⁻¹)) l.1
          l.2)
    (fun σ l => ?_) (fun _ => rfl) fun _ _ _ => rfl
  obtain ⟨J, hle, hJ⟩ :=
    NilpotentODE.exists_isNilpotentSpace ((modelMesh w).pairMap _ m).letters_pow_eq_bot
  exact realizes_letterOperator hJ (fun a b => hle (hR _ _)) l.1 l.2

end Canon.Kontsevich.ClosedBraid
