/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.StrictMap
import Canon.Lemmas.OblomkovRozansky.CyclicProduct
import Canon.Lemmas.OblomkovRozansky.FinitenessUnfoldWindow
import Canon.Lemmas.OblomkovRozansky.FrameMinors
import Canon.Lemmas.OblomkovRozansky.GeneratorExistence
import Canon.Lemmas.OblomkovRozansky.Markov.Locus

/-!
# Factorisations of rank `n` against factorisations of rank `n + 1`

On the framed configurations of rank `n + 1` over the locus of the last strands a factorisation
`X` of the potential of rank `n` pulls back to one of the potential of rank `n + 1`, to be twisted
by the character by which the bottoms of the two units differ.  Its tensor product with a
factorisation `E` of rank `n + 1` on the exchanged copies is a factorisation of zero.  The Markov
step compares its Čech homology with that of the cyclic product of `E` and the factorisation of a
word on the last strands.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.blockTrace`: this factorisation of zero.
* `OblomkovRozansky.Markov.strandsCover`: its cover by the minors of a frame.
* `OblomkovRozansky.Markov.IsBlockInduced`: the property of a word proved by induction.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace
open LinearAlgebraicGroup (regularFunctions)

namespace OblomkovRozansky.Markov

variable {n : ℕ}

variable (n) in
/-- The framed configurations over the locus of the last strands, as an invariant subset. -/
def strandsLocus : SubMulAction (EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2)
    (framedSpace (n + 1) 2).Point where
  carrier := {z | z.config ∈ lastStrandsLocus n}
  smul_mem' h z hz := (lastStrandsLocus n).smul_mem' h (x := z.config) hz

instance : Fact ((framedSpace (n + 1) 2).IsClosedLocus (strandsLocus n)) :=
  ⟨fun z h => Fact.out (p := IsClosedLocus _ (lastStrandsLocus n)) z.config fun _ ha h0 =>
    h _ (config_mem_framedRing ha) fun _ hy => h0 _ hy⟩

variable (n) in
/-- The framed configurations over the locus of the last strands. -/
abbrev framedStrands :
    BorelSpace (GL (Fin (n + 1)) ℂ) (regularFunctions (Fin (n + 1)) ℂ) (n + 1) 2 :=
  (framedSpace (n + 1) 2).restrictSpace (strandsLocus n)

variable (n) in
/-- The inclusion in the framed configurations. -/
def strandsInclusion : CopyMap (framedStrands n) (framedSpace (n + 1) 2) where
  toFun z := z.1
  copies := id
  groupPart := MonoidHom.fst _ _
  groupPart_regular _ := fst_mem_equivGroupRing
  regular a ha := ⟨a, ha, rfl⟩
  map_smul _ _ := rfl

variable (n) in
/-- Forgetting the vector. -/
def strandsForget : CopyMap (framedStrands n) (lastStrandsSpace n) where
  toFun z := ⟨z.1.config, z.2⟩
  copies := id
  groupPart := MonoidHom.fst _ _
  groupPart_regular _ := fst_mem_equivGroupRing
  regular := by
    rintro a ⟨b, hb, rfl⟩
    exact ⟨_, config_mem_framedRing hb, rfl⟩
  map_smul _ _ := rfl

variable (n) in
/-- The point of rank `n`. -/
def framedBlock : CopyMap (framedStrands n) (configurationSpace n 2).inflate :=
  (blockMap n).comp (strandsForget n)

theorem potential_framedBlock (z : (framedStrands n).Point) :
    potential n ((framedBlock n).toFun z) = potential (n + 1) z.1.config :=
  potential_blockMap ((strandsForget n).toFun z)

variable (n) in
/-- The character by which the bottom of the unit of rank `n + 1` exceeds that of rank `n`, read
on the second copy. -/
def bottomRatio : StrongGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2 →* ℂˣ :=
  (∏ j : Fin n, torusEntry _ 1 j.succ * (torusEntry _ 1 0)⁻¹) *
    ((scaleCharacter _ (n + 1) 2)⁻¹ ^ (2 * n) * (muCharacter _ (n + 1) 2)⁻¹ ^ n)

theorem bottomRatio_mem : bottomRatio n ∈
    regularCharacters (regularFunctions (Fin (n + 1)) ℂ) (n + 1) 2 :=
  mul_mem (prod_mem fun _ _ => mul_mem (torusEntry_mem _ _) (inv_mem (torusEntry_mem _ _)))
    (mul_mem (pow_mem (inv_mem scaleCharacter_mem) _) (pow_mem (inv_mem muCharacter_mem) _))

variable (n) in
/-- The line of this character as a factorisation of zero. -/
def ratioObj : MixedFactorization (framedStrands n) (0 : (framedStrands n).Point → ℂ) :=
  EquivariantFactorization.constantObj (framedStrands n) (diagRep fun _ : Unit => bottomRatio n)
    (isRationalRep_diagRep fun _ => bottomRatio_mem.2.1)

theorem framedBlock_g_one (z : (framedStrands n).Point) :
    ConfigPoint.g ((framedBlock n).toFun z) 1 = 1 :=
  rfl

/-- A factorisation of rank `n`, pulled back to the framed configurations over the locus: constants
extend as the second frame is `1`. -/
def blockPullback (X : MixedFactorization (configurationSpace n 2) (potential n)) :
    MixedFactorization (framedStrands n) fun z => potential n ((framedBlock n).toFun z) :=
  (framedBlock n).pullbackObj (inflateObj X) fun w => by
    obtain ⟨f, hf, hfix, hw⟩ := exists_fixedLiftAt 1 X.rational w
    refine ⟨f, hf, fun r t => ?_, fun z => hw _ (framedBlock_g_one z)⟩
    refine (mapRep_inflate (S := configurationSpace n 2) (ρ := X.rep) _ f).trans ?_
    refine Eq.trans (congrArg (fun g => (configurationSpace n 2).mapRep X.rep g f) ?_)
      (hfix ((framedBlock n).groupPart (rootSubgroup r t)))
    exact Prod.ext rfl (Prod.ext (funext fun _ => map_one borelDropFirst) rfl)

theorem potential_framedBlock_swap (z : (framedStrands n).Point) :
    potential n ((framedBlock n).toFun z) + (0 : (framedStrands n).Point → ℂ) z +
        potential (n + 1)
          (((forgetVector (n + 1) 2).comp (framedSwap (n + 1))).toFun z.1) = 0 := by
  rw [Pi.zero_apply, add_zero, potential_framedBlock]
  exact potential_framedSwap z.1

/-- The factorisation of zero of `X` of rank `n` and `E` of rank `n + 1` on the exchanged
copies. -/
def blockTrace (X : MixedFactorization (configurationSpace n 2) (potential n))
    (E : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))) :
    MixedFactorization (framedStrands n) (0 : (framedStrands n).Point → ℂ) :=
  EquivariantFactorization.ofPotentialEqObj potential_framedBlock_swap
    (EquivariantFactorization.tensorObj
      (EquivariantFactorization.tensorObj (blockPullback X) (ratioObj n))
      ((strandsInclusion n).pullbackObj
        (frameObj (φ := (forgetVector (n + 1) 2).comp (framedSwap (n + 1))) rfl E)
        fun w => ⟨fun _ => w, const_mem_regularMaps w, fun r t => funext fun z => by
          rw [mapRep_apply]
          refine (congrArg (fun g => E.rep g w) ?_).trans
            (LinearMap.congr_fun (map_one E.rep) w)
          rfl, fun _ => rfl⟩))

variable (n) in
/-- The minors of the frame of the second copy on the locus. -/
def strandsCover : (framedStrands n).CoverFamily (ChartIndex (n + 1)) :=
  CoverFamily.pull (strandsInclusion n) (frameCover 1)

/-- The statement of the Markov step for a word: against every factorisation `E` of rank `n + 1`
the factorisation `X'` behaves as the factorisation `X` of rank `n` on the locus of the last
strands, the parity shifted by `n`. -/
def IsBlockInduced (X' : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1)))
    (X : MixedFactorization (configurationSpace n 2) (potential n)) : Prop :=
  ∀ (E : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))) (q t : ℤ)
    (ε : ZMod 2),
    Nonempty (((cyclicObj X' E).cechModule (frameCover 1)).Homology Finset.univ
        (cochainDegree (n + 1) 2 q t ε) ≃ₗ[ℂ]
      ((blockTrace X E).cechModule (strandsCover n)).Homology Finset.univ
        (cochainDegree (n + 1) 2 q t (ε + n)))

end OblomkovRozansky.Markov
