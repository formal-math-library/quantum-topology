/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ExteriorMoves
import Canon.Lemmas.OblomkovRozansky.FinitenessUnfoldBaseChange
import Canon.Lemmas.OblomkovRozansky.FinitenessUnfoldCech
import Canon.Lemmas.OblomkovRozansky.Markov.Induction

/-!
# A convolution of rank `n + 1` unfolds to three copies

On the exchanged copies of the locus of the last strands a convolution is the derived quotient of
the kernel on three frames by the middle one: base change along the exchange and the projection
formula identify its Čech homology with that of the three factors.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.threeProjection`: forgetting the middle of three frames.

## Main results

* `OblomkovRozansky.Markov.canUnfoldRight`.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace
open MatrixFactorization.EquivariantFactorization (tensorObj ofPotentialEqObj)
open LinearAlgebraicGroup (regularFunctions)

namespace OblomkovRozansky.Markov

variable {n : ℕ}

variable (n) in
/-- Three frames as the outer two and the middle one. -/
def threeSplit : (threeStrands n).Point ≃ (framedStrands n).Point × flagFibre (n + 1) where
  toFun z := ((threeOuter n).toFun z, (splitCopy (1 : Fin 3) z.1.config).2)
  invFun p := ⟨⟨(splitCopy (1 : Fin 3)).symm (p.1.1.config, p.2), p.1.1.v⟩, by
    show (framedSelect (n := n + 1) (![0, 2] : Fin 2 → Fin 3)).toFun _ ∈ strandsLocus n
    convert p.1.2 using 1
    refine FramedPoint.ext (ConfigPoint.ext rfl (funext fun k => ?_) (funext fun k => ?_)) rfl <;>
      fin_cases k <;> rfl⟩
  left_inv z := Subtype.ext (FramedPoint.ext
    (ConfigPoint.ext rfl
      (funext fun k => by fin_cases k <;> rfl) (funext fun k => by fin_cases k <;> rfl)) rfl)
  right_inv p := by
    refine Prod.ext (Subtype.ext (FramedPoint.ext (ConfigPoint.ext rfl
      (funext fun k => by fin_cases k <;> rfl) (funext fun k => by fin_cases k <;> rfl)) rfl)) ?_
    exact (congrArg Prod.snd ((splitCopy (1 : Fin 3)).apply_symm_apply (p.1.1.config, p.2)) :)

theorem threeSplit_symm_mem {a : (threeStrands n).Point → ℂ} (ha : a ∈ (threeStrands n).ring) :
    (fun p => a ((threeSplit n).symm p)) ∈
      prodRing (framedStrands n).ring ((configRing (n + 1) 1).map (restrictFlag (n + 1))) := by
  obtain ⟨b, hb, rfl⟩ := ha
  change b ∈ framedRing (n + 1) 3 at hb
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨c, hc, rfl⟩ | ⟨i, rfl⟩
    · suffices ∀ f ∈ prodRing (configRing (n + 1) 2) ((configRing (n + 1) 1).map
          (restrictFlag (n + 1))),
          (fun p : (framedStrands n).Point × flagFibre (n + 1) => f (p.1.1.config, p.2)) ∈
            prodRing (framedStrands n).ring
              ((configRing (n + 1) 1).map (restrictFlag (n + 1))) from
        this _ (splitCopy_symm_mem (1 : Fin 3) hc)
      intro f hf
      induction hf using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
        · exact fst_mem_prodRing (show (fun z : (framedStrands n).Point => d z.1.config) ∈
            (framedStrands n).ring from ⟨_, config_mem_framedRing hd, rfl⟩)
        · exact snd_mem_prodRing hd
      | algebraMap r => exact Subalgebra.algebraMap_mem _ r
      | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
    · exact fst_mem_prodRing (show (fun z : (framedStrands n).Point => z.1.v i) ∈
        (framedStrands n).ring from ⟨_, v_mem_framedRing i, rfl⟩)
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

theorem threeSplit_mem {f : (framedStrands n).Point × flagFibre (n + 1) → ℂ}
    (hf : f ∈ prodRing (framedStrands n).ring
      ((configRing (n + 1) 1).map (restrictFlag (n + 1)))) :
    (fun z => f (threeSplit n z)) ∈ (threeStrands n).ring := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact (threeOuter n).regular a ha
    · exact ⟨_, config_mem_framedRing (splitCopy_mem (1 : Fin 3)
        (snd_mem_prodRing (R := configRing (n + 1) 2) hb)), rfl⟩
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

variable (n) in
/-- Forgetting the middle of three frames. -/
def threeProjection : (threeStrands n).Projection (framedStrands n) where
  copy := 1
  fibre := copyFibre (n + 1) 2 1
  equiv := threeSplit n
  equiv_smul h z := by
    refine Prod.ext (((threeOuter n).toFun_smul h z).trans (congrArg (· • (threeOuter n).toFun z)
      (Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)))) ?_
    · fin_cases k <;> rfl
    · exact (congrArg Prod.snd ((forgetCopy (n + 1) 2 (1 : Fin 3)).equiv_smul h z.1.config) :)
  ring_iff a := ⟨threeSplit_symm_mem, fun h => by
    have h' := threeSplit_mem h
    exact (funext fun w => congrArg a ((threeSplit n).symm_apply_apply w) :
      (fun w => a ((threeSplit n).symm (threeSplit n w))) = a) ▸ h'⟩

variable (n) in
/-- The outer two frames exchanged, without the vector. -/
abbrev swappedPair : CopyMap (framedStrands n) (configurationSpace (n + 1) 2) :=
  ((forgetVector (n + 1) 2).comp (framedSwap (n + 1))).comp (strandsInclusion n)

variable (n) in
/-- Three frames in the opposite order. -/
def threeReverse : CopyMap (threeStrands n) (configurationSpace (n + 1) 3) where
  toFun z := (selectCopies ![2, 1, 0]).toFun z.1.config
  copies := ![2, 1, 0]
  groupPart := MonoidHom.fst _ _
  groupPart_regular _ := fst_mem_equivGroupRing
  regular a ha := ⟨_, config_mem_framedRing ((selectCopies ![2, 1, 0]).regular a ha), rfl⟩
  map_smul _ _ := rfl

variable (n) in
/-- The square of forgetting the middle frame and the exchange. -/
def threeSquare : CopyBaseChange (threeProjection n) (proj13 (n + 1)) where
  base := swappedPair n
  total := threeReverse n
  fibreMap := Equiv.refl _
  equiv_total z := by
    refine Prod.ext (ConfigPoint.ext rfl (funext fun k => ?_) (funext fun k => ?_)) ?_
    · fin_cases k <;> rfl
    · fin_cases k <;> rfl
    · exact Subtype.ext (ConfigPoint.ext rfl rfl rfl)
  copies_outer k := by fin_cases k <;> rfl
  copies_inner := rfl
  groupPart_restrict _ := rfl
  fibre_smul h y := by
    refine congrArg (· • y.1) (Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl) :
      restrictHom _ _ (innerCopy (1 : Fin 3)) h =
        restrictHom _ _ (innerCopy (1 : Fin 3)) ((threeReverse n).groupHom h)) |> Subtype.ext
    fin_cases k
    rfl
  fibre_ring _ := Iff.rfl

/-- The kernel of a convolution on the three frames in the opposite order. -/
def reverseKernelIso (E G : MixedFactorization (configurationSpace (n + 1) 2)
      (potential (n + 1))) :
    ConstantIso
      ((threeSquare n).totalPullback (convolutionKernel E G) (exists_constantLift rfl _))
      (tensorObj ((threePair n ![2, 1]).pullbackObj E (exists_constantLift rfl _))
        ((threePair n ![1, 0]).pullbackObj G (exists_constantLift rfl _))) :=
  (ConstantIso.ofPotentialEq
      ((threeReverse n).pullbackObj (convolutionKernel E G) (exists_constantLift rfl _))
      (threeSquare n).potential_total).trans
    ((ConstantIso.ofStrict (LinearEquiv.refl ℂ _) (fun _ _ => rfl) (fun _ => rfl)
        (fun _ _ _ => rfl) :
      ConstantIso ((threeReverse n).pullbackObj (convolutionKernel E G) (exists_constantLift rfl _))
        ((threeReverse n).pullbackObj
          (tensorObj ((proj12 (n + 1)).pullbackObj E) ((proj23 (n + 1)).pullbackObj G))
          (exists_constantLift rfl _))).trans
      (((threeReverse n).pullbackTensorIso ((proj12 (n + 1)).pullbackObj E)
          ((proj23 (n + 1)).pullbackObj G) (exists_constantLift rfl _) (exists_constantLift rfl _)
          (exists_constantLift rfl _)).trans
        (((threeReverse n).pullbackMorphismIso E (proj12 (n + 1)) (threePair n ![2, 1])
            (fun z => ConfigPoint.ext rfl (funext fun k => by fin_cases k <;> rfl)
              (funext fun k => by fin_cases k <;> rfl))
            (fun k => by fin_cases k <;> rfl) (fun _ => rfl) (exists_constantLift rfl _)
            (exists_constantLift rfl _)).tensor
          ((threeReverse n).pullbackMorphismIso G (proj23 (n + 1)) (threePair n ![1, 0])
            (fun z => ConfigPoint.ext rfl (funext fun k => by fin_cases k <;> rfl)
              (funext fun k => by fin_cases k <;> rfl))
            (fun k => by fin_cases k <;> rfl) (fun _ => rfl) (exists_constantLift rfl _)
            (exists_constantLift rfl _)))))

/-- A pullback along the projection as one along the outer two frames. -/
def outerPullbackIso {F : (framedStrands n).Point → ℂ}
    (A : MixedFactorization (framedStrands n) F) :
    ConstantIso ((threeProjection n).toMorphism.pullbackObj A)
      ((threeOuter n).pullbackObj A (exists_constantLift rfl _)) := by
  have hc : ∀ k, (threeProjection n).toMorphism.copies k = (threeOuter n).copies k := fun k => by
    fin_cases k <;> rfl
  refine ConstantIso.ofStrict (LinearEquiv.refl ℂ A.carrier) (fun h v => ?_) (fun _ => rfl)
    fun U z v => ?_
  · show A.rep (restrictHom _ _ (threeProjection n).toMorphism.copies h) v =
      A.rep ((threeOuter n).groupHom h) v
    rw [show restrictHom _ _ (threeProjection n).toMorphism.copies h = (threeOuter n).groupHom h
      from Prod.ext rfl (Prod.ext (funext fun k => congrArg h.2.1 (hc k)) rfl)]
  · show (threeProjection n).toMorphism.comap A.diff U z v = (threeOuter n).pull A.diff U z v
    rw [Morphism.comap, CopyMap.pull, Forms.comap_eq_reindex _ _ (Root.mapCopy_strictMono _),
      show ⇑(Root.mapCopy (n := n + 1) (threeProjection n).toMorphism.copies) =
        (threeOuter n).rootMap from funext fun a => Root.ext' (hc a.copy) rfl rfl]
    rfl

/-- The kernel of a convolution on three frames, over the potential of the exchanged outer two. -/
abbrev reverseKernel (E G : MixedFactorization (configurationSpace (n + 1) 2)
      (potential (n + 1))) :
    MixedFactorization (threeStrands n) fun z =>
      (fun x => potential (n + 1) ((swappedPair n).toFun x))
        ((threeProjection n).toMorphism.toFun z) :=
  (threeSquare n).totalPullback (convolutionKernel E G) (exists_constantLift rfl _)

/-- A convolution on the exchanged copies is pushed forward from three frames. -/
def swappedConvolutionIso (E G : MixedFactorization (configurationSpace (n + 1) 2)
      (potential (n + 1))) :
    ConstantIso
      ((strandsInclusion n).pullbackObj
        (frameObj (φ := (forgetVector (n + 1) 2).comp (framedSwap (n + 1))) rfl
          (convolutionObj E G)) (exists_constantLift rfl _))
      ((threeProjection n).pushObj (F := fun x => potential (n + 1) ((swappedPair n).toFun x))
        (reverseKernel E G)) :=
  (EquivariantFactorization.pullPullIso (convolutionObj E G) (strandsInclusion n)
      ((forgetVector (n + 1) 2).comp (framedSwap (n + 1))) (swappedPair n) (fun _ => rfl)
      (by rw [CopyMap.pull, CopyMap.pull, Forms.reindex_reindex]; rfl)
      _ (exists_constantLift rfl _) (exists_constantLift rfl _)).trans
    ((threeSquare n).constantIso (convolutionKernel E G) (exists_constantLift rfl _)
      (exists_constantLift rfl _))

variable (X : MixedFactorization (configurationSpace n 2) (potential n))
  (E G : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1)))

/-- The factors of rank `n` and the kernel on three frames. -/
abbrev threeFactors :=
  (threeProjection n).pullTensor (F := fun x => potential (n + 1) ((swappedPair n).toFun x))
    (reverseKernel E G) (tensorObj (blockPullback X) (ratioObj n))

/-- The trace of a convolution is pushed forward from three frames. -/
def blockTraceConvolutionIso :
    ConstantIso (blockTrace X (convolutionObj E G))
      ((threeProjection n).pushObj (threeFactors X E G)) :=
  (ConstantIso.ofPotentialEq _ potential_framedBlock_swap).trans
    (((ConstantIso.refl (tensorObj (blockPullback X) (ratioObj n))).tensor
        (swappedConvolutionIso E G)).trans
      ((threeProjection n).pushTensorIso
        (F := fun x => potential (n + 1) ((swappedPair n).toFun x)) (reverseKernel E G)
        (tensorObj (blockPullback X) (ratioObj n))))

/-- The factors of rank `n` and the kernel on three frames are the three factors. -/
def threeFactorsIso : ConstantIso (threeFactors X E G) (blockThree X E G) :=
  (ConstantIso.ofPotentialEq (tensorObj
      ((threeProjection n).toMorphism.pullbackObj (tensorObj (blockPullback X) (ratioObj n)))
      (reverseKernel E G)) fun _ => rfl).trans
    (((outerPullbackIso (tensorObj (blockPullback X) (ratioObj n))).tensor
        (reverseKernelIso E G)).trans
      (ConstantIso.ofPotentialEq _ potential_blockThree).symm)

variable (n) in
theorem threeCover_weight (i : ChartIndex (n + 1)) (s : ScaledTorus (n + 1) 3) :
    (threeCover n).weight i s = (strandsCover n).weight i
      (restrictTorus (n + 1) (Fin.succAboveOrderEmb (threeProjection n).copy) s) :=
  congrArg ((strandsCover n).weight i) (Prod.ext (funext fun k => by fin_cases k <;> rfl) rfl)

/-- **Unfolding on the side of rank `n + 1`.** -/
theorem canUnfoldRight (n : ℕ) : CanUnfoldRight n := fun X E G q t ε => by
  obtain ⟨e₁⟩ := EquivariantFactorization.nonempty_cechHomology_constantIso
    (blockTraceConvolutionIso X E G) (strandsCover n) (cochainDegree (n + 1) 2 q t ε)
  obtain ⟨e₂⟩ := EquivariantFactorization.nonempty_cechHomology_push (threeProjection n)
    (threeFactors X E G) (strandsCover n) (threeCover n) (fun _ _ => rfl) (threeCover_weight n)
    (cochainDegree (n + 1) 2 q t ε)
  obtain ⟨e₃⟩ := EquivariantFactorization.nonempty_cechHomology_constantIso
    (threeFactorsIso X E G) (threeCover n) (cochainDegree (n + 1) 3 q t ε)
  rw [cochainDegree_signedTorusMap (fun _ => rfl)] at e₂
  exact ⟨e₁.trans (e₂.trans e₃)⟩

end OblomkovRozansky.Markov
