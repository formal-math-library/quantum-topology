/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.Markov.StepSpaces

/-!
# The factorisations of a step on three copies

The two sides of a step, before the middle copy is forgotten: a factorisation of rank `n` on the
outer frames with two of rank `n + 1` on the other pairs of the three, and two of rank `n` through
the middle frame of rank `n` with one of rank `n + 1` on the outer pair.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.blockThree`, `OblomkovRozansky.Markov.threeCover`.
* `OblomkovRozansky.Markov.blockMid`, `OblomkovRozansky.Markov.midCover`.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace
open LinearAlgebraicGroup (regularFunctions)

namespace OblomkovRozansky.Markov

variable {n : ℕ}

/-- Along a map whose part in the strongly acting group is the first projection constants extend
as constants. -/
theorem exists_constantLift {ℓ ℓ' : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    {S' : BorelSpace G R₀ n ℓ'} {S : BorelSpace G R₀ n ℓ} {φ : CopyMap S' S}
    (hφ : φ.groupPart = MonoidHom.fst _ _) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup G n ℓ) W) (w : W) :
    ∃ f ∈ regularMaps S.ring W,
      (∀ (r : Root n ℓ') t, S.mapRep ρ (φ.rootPart r t) f = f) ∧ ∀ z, f (φ.toFun z) = w :=
  ⟨fun _ => w, const_mem_regularMaps w, fun r t => funext fun z => by
    rw [mapRep_apply, show φ.rootPart r t = 1 by rw [CopyMap.rootPart, hφ]; rfl, map_one]
    rfl, fun _ => rfl⟩

theorem potential_blockThree (z : (threeStrands n).Point) :
    (potential n ((framedBlock n).toFun ((threeOuter n).toFun z)) +
          (0 : (framedStrands n).Point → ℂ) ((threeOuter n).toFun z)) +
        (potential (n + 1) ((threePair n ![2, 1]).toFun z) +
          potential (n + 1) ((threePair n ![1, 0]).toFun z)) = 0 := by
  rw [Pi.zero_apply, add_zero, potential_framedBlock]
  let A : Fin 3 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun k =>
    (z.1.config.g k).val * z.1.config.Y k * ((z.1.config.g k)⁻¹).val
  show Matrix.trace (z.1.config.X * (A 0 - A 2)) + (Matrix.trace (z.1.config.X * (A 2 - A 1)) +
    Matrix.trace (z.1.config.X * (A 1 - A 0))) = 0
  rw [← Matrix.trace_add, ← Matrix.trace_add, ← mul_add, ← mul_add,
    show A 0 - A 2 + (A 2 - A 1 + (A 1 - A 0)) = 0 by abel, mul_zero, Matrix.trace_zero]

/-- `X` of rank `n` on the outer frames, `E` and `G` of rank `n + 1` on the other two pairs. -/
def blockThree (X : MixedFactorization (configurationSpace n 2) (potential n))
    (E G : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))) :
    MixedFactorization (threeStrands n) (0 : (threeStrands n).Point → ℂ) :=
  EquivariantFactorization.ofPotentialEqObj potential_blockThree
    (EquivariantFactorization.tensorObj
      ((threeOuter n).pullbackObj
        (EquivariantFactorization.tensorObj (blockPullback X) (ratioObj n))
        (exists_constantLift rfl _))
      (EquivariantFactorization.tensorObj
        ((threePair n ![2, 1]).pullbackObj E (exists_constantLift rfl _))
        ((threePair n ![1, 0]).pullbackObj G (exists_constantLift rfl _))))

variable (n) in
/-- The minors of the frame of the last copy on the three frames. -/
def threeCover : (threeStrands n).CoverFamily (ChartIndex (n + 1)) :=
  CoverFamily.pull (threeOuter n) (strandsCover n)

variable (n) in
/-- The outer frames of a middle frame of rank `n`. -/
def midOuter : CopyMap (midStrands n) (framedStrands n) where
  toFun p := p.1
  copies := (1 : Fin 3).succAbove
  groupPart := MonoidHom.fst _ _
  groupPart_regular _ := fst_mem_equivGroupRing
  regular _ ha := fst_mem_prodRing ha
  map_smul _ _ := rfl

theorem midTotal_g_two (p : (midStrands n).Point) :
    ConfigPoint.g ((midTotal n).toFun p) 2 = 1 := by
  show Fin.insertNth (α := fun _ => GL (Fin n) ℂ) (1 : Fin 3) (p.2.1.g 0)
    (ConfigPoint.g ((framedBlock n).toFun p.1)) ((1 : Fin 3).succAbove 1) = 1
  rw [Fin.insertNth_apply_succAbove]
  exact framedBlock_g_one p.1

theorem potential_blockMid (p : (midStrands n).Point) :
    potential n ((proj13 n).toMorphism.toFun ((midTotal n).toFun p)) +
        ((0 : (framedStrands n).Point → ℂ) ((midOuter n).toFun p) +
          potential (n + 1)
            (((forgetVector (n + 1) 2).comp (framedSwap (n + 1))).toFun
              ((midOuter n).toFun p).1)) = 0 := by
  have e : (proj13 n).toMorphism.toFun ((midTotal n).toFun p) = (framedBlock n).toFun p.1 :=
    congrArg Prod.fst ((proj13 n).equiv.apply_symm_apply ((framedBlock n).toFun p.1, p.2))
  rw [e, ← add_assoc]
  exact potential_framedBlock_swap p.1

/-- Two factorisations of rank `n` through the middle frame and one of rank `n + 1` on the
exchanged outer pair. -/
def blockMid (G X : MixedFactorization (configurationSpace n 2) (potential n))
    (E : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))) :
    MixedFactorization (midStrands n) (0 : (midStrands n).Point → ℂ) :=
  EquivariantFactorization.ofPotentialEqObj potential_blockMid
    (EquivariantFactorization.tensorObj
      ((midTotal n).pullbackObj (inflateObj (convolutionKernel G X)) fun w => by
        obtain ⟨f, hf, hfix, hw⟩ := exists_fixedLiftAt 2 (convolutionKernel G X).rational w
        refine ⟨f, hf, fun r t => ?_, fun z => hw _ (midTotal_g_two z)⟩
        refine (mapRep_inflate (S := configurationSpace n 3) (ρ := (convolutionKernel G X).rep) _
          f).trans ?_
        refine Eq.trans (congrArg (fun g => (configurationSpace n 3).mapRep
          (convolutionKernel G X).rep g f) ?_) (hfix ((midTotal n).groupPart (rootSubgroup r t)))
        exact Prod.ext rfl (Prod.ext (funext fun _ => map_one borelDropFirst) rfl))
      ((midOuter n).pullbackObj
        (EquivariantFactorization.tensorObj (ratioObj n)
          ((strandsInclusion n).pullbackObj
            (frameObj (φ := (forgetVector (n + 1) 2).comp (framedSwap (n + 1))) rfl E)
            (exists_constantLift rfl _)))
        (exists_constantLift rfl _)))

variable (n) in
/-- The minors of the frame of the last copy on a middle frame of rank `n`. -/
def midCover : (midStrands n).CoverFamily (ChartIndex (n + 1)) :=
  CoverFamily.pull (midOuter n) (strandsCover n)

end OblomkovRozansky.Markov
