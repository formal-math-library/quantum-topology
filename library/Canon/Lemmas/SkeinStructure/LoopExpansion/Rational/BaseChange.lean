import Canon.Jacobi.ChordSpace
import Canon.Jacobi.LoopPart
import Canon.Lemmas.ChordDiagram.CoeffChange
import Canon.Lemmas.SkeinStructure.LoopExpansion.Beads.Expand
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.CircleClass
import Canon.Lemmas.Jacobi.OfChordSpace
import Canon.Lemmas.SkeinStructure.LoopExpansion.MarkedSpan
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Change of coefficients of the spaces of Jacobi diagrams on sites

A homomorphism of commutative rings carries combinations of Jacobi diagrams on any sites to
combinations of the same diagrams; this respects all relations. It commutes with the
symmetrisation, with the maps from chord diagrams, with the selection of a loop degree and with
the expansion of marks, and from the rational numbers to a field of characteristic zero it is
injective.

## Main definitions

* `SkeinStructure.LoopExpansion.baseChange φ κ`: the semilinear map of the spaces of diagrams.

## Main results

* `SkeinStructure.LoopExpansion.baseChange_symmetrizationAt`,
  `SkeinStructure.LoopExpansion.baseChange_ofChordSpace`,
  `SkeinStructure.LoopExpansion.baseChange_circleClass`,
  `SkeinStructure.LoopExpansion.baseChange_loopComponent`: compatibility.
* `SkeinStructure.LoopExpansion.baseChange_mem_loopGraphSpan`: marked loop graphs with rational
  coefficients give marked loop graphs.
* `SkeinStructure.LoopExpansion.baseChange_rat_injective`: injectivity.
-/

noncomputable section

open Jacobi

namespace SkeinStructure.LoopExpansion

section ring

variable {R K : Type*} [CommRing R] [CommRing K] (φ : R →+* K) {S : Type} (κ : S → SiteKind)

/-- The change of coefficients of a space of diagrams along `φ`: the class of a diagram goes to
the class of the same diagram. -/
def baseChange : TangleSpace R κ →ₛₗ[φ] TangleSpace K κ :=
  letI : Module R (TangleSpace K κ) := Module.compHom _ φ
  { toFun := TangleSpace.lift (k := R) (fun D => TangleSpace.of K κ D)
      (fun _ _ h => TangleSpace.of_iso h)
      (fun D v _ _ hij => TangleSpace.of_swapSlots D v hij)
      (fun D _ _ hD hvw => TangleSpace.of_ihx D hD hvw)
      (fun D _ _ _ _ _ hpq hs hl => TangleSpace.of_stu D hpq hs hl)
      (fun D _ _ hs hℓ => TangleSpace.of_link D hs hℓ)
    map_add' := fun x y => map_add _ x y
    map_smul' := fun r x => map_smul _ r x }

/-- The class of a diagram goes to the class of the same diagram. -/
@[simp]
theorem baseChange_of (D : TangleDiagram S) :
    baseChange φ κ (TangleSpace.of R κ D) = TangleSpace.of K κ D :=
  letI : Module R (TangleSpace K κ) := Module.compHom _ φ
  TangleSpace.lift_of (k := R) (fun D => TangleSpace.of K κ D)
    (fun _ _ h => TangleSpace.of_iso h)
    (fun D v _ _ hij => TangleSpace.of_swapSlots D v hij)
    (fun D _ _ hD hvw => TangleSpace.of_ihx D hD hvw)
    (fun D _ _ _ _ _ hpq hs hl => TangleSpace.of_stu D hpq hs hl)
    (fun D _ _ hs hℓ => TangleSpace.of_link D hs hℓ) D

/-- The change of coefficients commutes with the selection of a loop degree. -/
theorem baseChange_loopComponent (n : ℕ) (x : OpenSpace R) :
    baseChange φ _ (loopComponent R n x) = loopComponent K n (baseChange φ _ x) := by
  classical
  induction x using TangleSpace.induction_on with
  | h0 => simp only [map_zero]
  | hof D => simp only [loopComponent_of, baseChange_of, apply_ite (baseChange φ _), map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, map_smulₛₗ, hx]

/-- The classes of chord diagrams generate: an additive statement need only be checked on their
multiples. -/
theorem chordSpace_induction {n : ℕ} {P : ChordDiagram.Space R n → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hof : ∀ (r : R) (w : Fin n → List ℕ) (hw : ChordDiagram.IsCode w),
      P (r • ChordDiagram.Space.of R (ChordDiagram.OnCircles.mk w hw)))
    (x : ChordDiagram.Space R n) : P x := by
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective (ChordDiagram.fourTerm R n) x
  induction f using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact h0
  | add f g hf hg =>
    rw [map_add]
    exact hadd _ _ hf hg
  | single D r =>
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    have e : Finsupp.single (ChordDiagram.OnCircles.mk w hw) r =
        r • Finsupp.single (ChordDiagram.OnCircles.mk w hw) (1 : R) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul]
    exact hof r w hw

/-- The change of coefficients commutes with the map from chord diagrams on a circle. -/
theorem baseChange_ofChordSpace (x : ChordDiagram.Space R 1) :
    baseChange φ _ (ofChordSpace R x) =
      ofChordSpace K (ChordDiagram.Space.mapCoeff φ x) := by
  induction x using chordSpace_induction with
  | h0 => simp only [map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hof r w hw =>
    rw [map_smul, map_smulₛₗ, ChordDiagram.Space.mapCoeff_smul,
      ChordDiagram.Space.mapCoeff_of, map_smul, ofChordSpace_of_mk, ofChordSpace_of_mk,
      baseChange_of]

/-- The change of coefficients commutes with the map from chord diagrams on several circles. -/
theorem baseChange_circleClass {n : ℕ} (x : ChordDiagram.Space R n) :
    baseChange φ _ (circleClass R n x) =
      circleClass K n (ChordDiagram.Space.mapCoeff φ x) := by
  induction x using chordSpace_induction with
  | h0 => simp only [map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hof r w hw =>
    rw [map_smul, map_smulₛₗ, ChordDiagram.Space.mapCoeff_smul,
      ChordDiagram.Space.mapCoeff_of, map_smul, circleClass_of_mk, circleClass_of_mk,
      baseChange_of]

/-- A marked open diagram with the coefficients changed along `φ`. -/
def mapMarks (M : MarkedOpenDiagram R) : MarkedOpenDiagram K where
  V := M.V
  E := M.E
  fintypeV := M.fintypeV
  decEqV := M.decEqV
  fintypeE := M.fintypeE
  decEqE := M.decEqE
  glue := M.glue
  glue_glue := M.glue_glue
  glue_slot := M.glue_slot
  glue_end := M.glue_end
  series e := PowerSeries.map φ (M.series e)

/-- The change of coefficients commutes with the expansion of a marked open diagram. -/
theorem baseChange_expand (M : MarkedOpenDiagram R) (d : ℕ) :
    baseChange φ _ (M.expand.1 d : OpenSpace R) = ((mapMarks φ M).expand.1 d : OpenSpace K) := by
  simp only [MarkedOpenDiagram.expand, map_sum, map_smulₛₗ, map_prod]
  refine Finset.sum_congr rfl fun n _ => congrArg₂ _ (Finset.prod_congr rfl fun e _ => ?_) ?_
  · exact (PowerSeries.coeff_map φ (n e) (M.series e)).symm
  · change baseChange φ _ (M.term n) = (mapMarks φ M).term n
    unfold MarkedOpenDiagram.term
    by_cases h : M.HasLegs n
    · rw [dif_pos h, dif_pos (show (mapMarks φ M).HasLegs n from h), baseChange_of]
      rfl
    · rw [dif_neg h, dif_neg (show ¬(mapMarks φ M).HasLegs n from h), map_zero]

end ring

section field

variable {F L : Type*} [Field F] [CharZero F] [Field L] [CharZero L] (φ : F →+* L)
  {S : Type} {κ κ' : S → SiteKind}

/-- The change of coefficients commutes with the symmetrisation at a site. -/
theorem baseChange_symmetrizationAt [DecidableEq S] {s : S}
    (hs : (κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval) ∨
      ((κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) ∧ κ' s = SiteKind.circle))
    (hκ : ∀ t, t ≠ s → κ' t = κ t) (x : TangleSpace F κ) :
    baseChange φ κ' (symmetrizationAt F s κ κ' hs hκ x) =
      symmetrizationAt L s κ κ' hs hκ (baseChange φ κ x) := by
  induction x using TangleSpace.induction_on with
  | h0 => simp only [map_zero]
  | hof D =>
    rw [baseChange_of]
    refine ((congrArg (baseChange φ κ') (TangleSpace.lift_of _ _ _ _ _ _ D)).trans ?_).trans
      (TangleSpace.lift_of _ _ _ _ _ _ D).symm
    rw [map_smulₛₗ, map_inv₀, map_natCast, map_list_sum, List.map_map]
    simp only [Function.comp_def, baseChange_of]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, map_smulₛₗ, hx]

/-- Marked loop graphs with marks in `S` go to marked loop graphs with the images of these
marks. -/
theorem baseChange_mem_loopGraphSpan {n : ℕ} {P : Submodule ℚ (PowerSeries F)}
    {Q : Submodule ℚ (PowerSeries L)} (hPQ : ∀ a ∈ P, PowerSeries.map φ a ∈ Q)
    {f : ℕ → OpenSpace F} (hf : f ∈ loopGraphSpan n P) :
    (fun d => baseChange φ _ (f d)) ∈ loopGraphSpan n Q := by
  induction hf using AddSubmonoid.closure_induction with
  | mem f hf =>
    obtain ⟨M, hM, hS, rfl⟩ := hf
    simp only [baseChange_expand]
    exact expand_mem_loopGraphSpan (M := mapMarks φ M) (isLoopGraph_remark hM _) fun e =>
      hPQ _ (hS e)
  | zero =>
    have e : (fun d => baseChange φ _ ((0 : ℕ → OpenSpace F) d)) = 0 :=
      funext fun d => map_zero _
    rw [e]
    exact zero_mem _
  | add f g _ _ hf hg =>
    have e : (fun d => baseChange φ _ ((f + g) d)) =
        (fun d => baseChange φ _ (f d)) + fun d => baseChange φ _ (g d) :=
      funext fun d => map_add _ _ _
    rw [e]
    exact add_mem hf hg

/-- **The change of coefficients from the rational numbers is injective**: a linear form over
the rational numbers extends. -/
theorem baseChange_rat_injective (κ : S → SiteKind) :
    Function.Injective (baseChange (algebraMap ℚ L) κ) := by
  intro x y hxy
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℚ]
  intro f
  let g : TangleSpace L κ →ₗ[L] L := TangleSpace.lift (fun D =>
      ((f (TangleSpace.of ℚ κ D) : ℚ) : L))
    (fun D E h => by rw [TangleSpace.of_iso h])
    (fun D v i j hij => by rw [TangleSpace.of_swapSlots D v hij, map_neg, Rat.cast_neg])
    (fun D v w hD hvw => by rw [TangleSpace.of_ihx D hD hvw, map_add, Rat.cast_add])
    (fun D s l₁ l₂ p q hpq hs hl => by
      rw [TangleSpace.of_stu D hpq hs hl, map_sub, Rat.cast_sub])
    (fun D s ℓ hs hℓ => by
      have h := congrArg (fun z => ((f z : ℚ) : L)) (TangleSpace.of_link (k := ℚ) D hs hℓ)
      simp only [map_sum, map_zero, Rat.cast_zero, Rat.cast_sum] at h
      refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) h
      split_ifs <;> simp)
  have key : ∀ z, g (baseChange (algebraMap ℚ L) κ z) = ((f z : ℚ) : L) := fun z => by
    induction z using TangleSpace.induction_on with
    | h0 => simp
    | hof D =>
      rw [baseChange_of]
      exact TangleSpace.lift_of _ _ _ _ _ _ D
    | hadd a b ha hb => simp only [map_add, ha, hb, Rat.cast_add]
    | hsmul r a ha => simp [map_smulₛₗ, ha]
  have h := key (x - y)
  rw [map_sub, hxy, sub_self, map_zero] at h
  exact_mod_cast h.symm

end field

end SkeinStructure.LoopExpansion

end
