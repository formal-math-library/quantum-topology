/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FinitenessUnfoldCech
import Canon.Lemmas.OblomkovRozansky.Markov.BlockIso
import Canon.Lemmas.OblomkovRozansky.Markov.Induction
import Canon.Lemmas.OblomkovRozansky.Markov.InflatePush

/-!
# A convolution of rank `n` unfolded

Against a factorisation of rank `n + 1` a convolution of rank `n` unfolds to a middle frame of rank
`n`: pulling it back to the framed configurations over the locus of the last strands is pushing
forward from the space with the middle frame, and the push-forward leaves the Čech complexes.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `OblomkovRozansky.Markov.canUnfoldLeft`.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace
open MatrixFactorization.EquivariantFactorization (tensorObj)
open LinearAlgebraicGroup (regularFunctions)

namespace MatrixFactorization.BorelSpace

variable {n ℓ ℓ' : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {S' : BorelSpace G R₀ n ℓ'} {F : S.Point → ℂ}

/-- A map of copies with the effect of a map of spaces pulls back alike. -/
def CopyMap.morphismPullbackIso (φ : CopyMap S' S) (p : Morphism S' S)
    (hf : ∀ z, φ.toFun z = p.toFun z) (hc : ∀ k, φ.copies k = p.copies k)
    (hg : ∀ h, φ.groupPart h = h.1) (X : MixedFactorization S F)
    (hφ : ∀ w, ∃ f ∈ regularMaps S.ring X.carrier,
      (∀ (r : Root n ℓ') t, S.mapRep X.rep (φ.rootPart r t) f = f) ∧ ∀ z, f (φ.toFun z) = w) :
    ConstantIso (p.pullbackObj X) (φ.pullbackObj X hφ) :=
  ConstantIso.ofStrict (LinearEquiv.refl ℂ X.carrier)
    (fun h v => by
      have e : restrictHom G n p.copies h = φ.groupHom h :=
        Prod.ext (hg h).symm (Prod.ext (funext fun k => by simp [CopyMap.groupHom, hc]) rfl)
      show X.rep (restrictHom G n p.copies h) v = X.rep (φ.groupHom h) v
      rw [e])
    (fun _ => rfl) fun U z v => by
      show p.comap X.diff U z v = φ.pull X.diff U z v
      rw [CopyMap.pull, Morphism.comap,
        Forms.comap_eq_reindex _ _ (Root.mapCopy_strictMono p.copies),
        show φ.rootMap = Root.mapCopy p.copies from funext fun a =>
          Root.ext' (hc a.copy) rfl rfl,
        show φ.toFun = p.toFun from funext hf]

end MatrixFactorization.BorelSpace

namespace OblomkovRozansky.Markov

variable {n : ℕ}

variable (n) in
/-- The square of forgetting the middle frame and of `π₁₃` in one rank more. -/
def midSquare : CopyBaseChange (midProjection n) (proj13 n).inflate where
  base := framedBlock n
  total := midTotal n
  fibreMap := Equiv.refl _
  equiv_total p := (proj13 n).equiv.apply_symm_apply ((framedBlock n).toFun p.1, p.2)
  copies_outer _ := rfl
  copies_inner := rfl
  groupPart_restrict _ := rfl
  fibre_smul _ _ := rfl
  fibre_ring _ := Iff.rfl

/-- Along a map to configurations in one rank more with a frame equal to `1`, constants have fixed
lifts. -/
theorem exists_inflateLift {m l' : ℕ} {G' : Type} [Group G'] {R₀' : Subalgebra ℂ (G' → ℂ)}
    {T : BorelSpace G' R₀' (n + 1) l'} (φ : CopyMap T (configurationSpace n m).inflate) (k : Fin m)
    (hk : ∀ z, ConfigPoint.g (φ.toFun z) k = 1) {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n m) W}
    (hρ : IsRationalRep (regularFunctions (Fin n) ℂ) ρ) (w : W) :
    ∃ a ∈ regularMaps (configurationSpace n m).inflate.ring W,
      (∀ (r : Root (n + 1) l') t, (configurationSpace n m).inflate.mapRep
          (ρ.comp (dropHom (GL (Fin n) ℂ) n m)) (φ.rootPart r t) a = a) ∧
        ∀ z, a (φ.toFun z) = w := by
  obtain ⟨a, ha, hfix, hw⟩ := exists_fixedLiftAt k hρ w
  refine ⟨a, ha, fun r t => ?_, fun z => hw _ (hk z)⟩
  refine (mapRep_inflate (S := configurationSpace n m) (ρ := ρ) _ a).trans ?_
  refine Eq.trans (congrArg (fun h => (configurationSpace n m).mapRep ρ h a) ?_)
    (hfix (φ.groupPart (rootSubgroup r t)))
  exact Prod.ext rfl (Prod.ext (funext fun _ => map_one borelDropFirst) rfl)

variable (G X : MixedFactorization (configurationSpace n 2) (potential n))

/-- The kernel of a convolution on the space with the middle frame. -/
abbrev midKernel :
    MixedFactorization (midStrands n) fun z =>
      (fun x => potential n ((framedBlock n).toFun x)) ((midProjection n).toMorphism.toFun z) :=
  (midSquare n).totalPullback (F := potential n)
    ((proj13 n).inflateSource (F := potential n) (convolutionKernel G X))
    (exists_inflateLift (midTotal n) 2 midTotal_g_two (convolutionKernel G X).rational)

theorem exists_basePushLift
    (w : ((proj13 n).inflate.pushObj (F := potential n)
      ((proj13 n).inflateSource (F := potential n) (convolutionKernel G X))).carrier) :
    ∃ a ∈ regularMaps (configurationSpace n 2).inflate.ring
        ((proj13 n).inflate.pushObj (F := potential n)
          ((proj13 n).inflateSource (F := potential n) (convolutionKernel G X))).carrier,
      (∀ (r : Root (n + 1) 2) t, (configurationSpace n 2).inflate.mapRep
          ((proj13 n).inflate.pushObj (F := potential n)
            ((proj13 n).inflateSource (F := potential n) (convolutionKernel G X))).rep
          ((framedBlock n).rootPart r t) a = a) ∧
        ∀ z, a ((framedBlock n).toFun z) = w := by
  let e := (proj13 n).inflatePushIso (F := potential n) (convolutionKernel G X)
  obtain ⟨v, rfl⟩ := e.toEquiv.surjective w
  obtain ⟨a, ha, hfix, hv⟩ := exists_inflateLift (framedBlock n) 1 framedBlock_g_one
    ((proj13 n).pushObj (convolutionKernel G X)).rational v
  refine ⟨fun z => e.toEquiv (a z), linearMap_comp_mem_regularMaps e.toEquiv.toLinearMap ha,
    fun r t => funext fun z => ?_, fun z => congrArg e.toEquiv (hv z)⟩
  exact (e.isConstant.map_rep _ _).symm.trans (congrArg e.toEquiv (congrFun (hfix r t) z))

/-- A convolution pulled back to the locus is pushed forward from the middle frame. -/
def blockConvolutionIso : blockPullback (convolutionObj G X) ≅
    (midProjection n).pushObj (F := fun x => potential n ((framedBlock n).toFun x))
      (midKernel G X) :=
  (framedBlock n).pullbackIso _ (exists_basePushLift G X)
      ((proj13 n).inflatePushIso (F := potential n) (convolutionKernel G X)).iso ≪≫
    ((midSquare n).constantIso (F := potential n)
      ((proj13 n).inflateSource (F := potential n) (convolutionKernel G X))
      (exists_basePushLift G X)
      (exists_inflateLift (midTotal n) 2 midTotal_g_two (convolutionKernel G X).rational)).iso

variable (E : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1)))

/-- The factor of rank `n + 1` with the line of the bottoms. -/
abbrev outerFactors :=
  tensorObj (ratioObj n) ((strandsInclusion n).pullbackObj
    (frameObj (φ := (forgetVector (n + 1) 2).comp (framedSwap (n + 1))) rfl E)
    (exists_constantLift rfl _))

/-- The trace of a convolution, reassociated. -/
def blockTraceAssocIso : ConstantIso (blockTrace (convolutionObj G X) E)
    (tensorObj (blockPullback (convolutionObj G X)) (outerFactors E)) :=
  (ConstantIso.ofPotentialEq _ potential_framedBlock_swap).trans
    (ConstantIso.assoc (blockPullback (convolutionObj G X)) (ratioObj n) _)

/-- The kernel and the outer factors are the factorisation of the middle frame. -/
def midFactorsIso : ConstantIso
    ((midProjection n).tensorPull (F := fun x => potential n ((framedBlock n).toFun x))
      (midKernel G X) (outerFactors E))
    (blockMid G X E) :=
  (ConstantIso.ofPotentialEq (tensorObj (midKernel G X)
      ((midProjection n).toMorphism.pullbackObj (outerFactors E))) fun _ => rfl).trans
    (((ConstantIso.ofPotentialEq _ _).tensor
        ((midOuter n).morphismPullbackIso (midProjection n).toMorphism (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (outerFactors E) (exists_constantLift rfl _))).trans
      (ConstantIso.ofPotentialEq _ potential_blockMid).symm)

/-- **A convolution of rank `n` unfolds to a middle frame.** -/
theorem canUnfoldLeft (n : ℕ) : CanUnfoldLeft n := fun G X E q t ε => by
  obtain ⟨e₁⟩ := EquivariantFactorization.nonempty_cechHomology_constantIso
    (blockTraceAssocIso G X E) (strandsCover n) (cochainDegree (n + 1) 2 q t ε)
  obtain ⟨e₂⟩ := EquivariantFactorization.nonempty_cechHomology_of_catIso
    (EquivariantFactorization.tensorIso (blockConvolutionIso G X)
      (CategoryTheory.Iso.refl (outerFactors E))) (strandsCover n)
    (cochainDegree (n + 1) 2 q t ε)
  obtain ⟨e₃⟩ := EquivariantFactorization.nonempty_cechHomology_constantIso
    ((midProjection n).tensorPushIso (F := fun x => potential n ((framedBlock n).toFun x))
      (midKernel G X) (outerFactors E))
    (strandsCover n) (cochainDegree (n + 1) 2 q t ε)
  obtain ⟨e₄⟩ := EquivariantFactorization.nonempty_cechHomology_push (midProjection n)
    ((midProjection n).tensorPull (F := fun x => potential n ((framedBlock n).toFun x))
      (midKernel G X) (outerFactors E)) (strandsCover n) (midCover n) (fun _ _ => rfl)
    (fun _ _ => rfl) (cochainDegree (n + 1) 2 q t ε)
  rw [cochainDegree_signedTorusMap (fun _ => rfl)] at e₄
  obtain ⟨e₅⟩ := EquivariantFactorization.nonempty_cechHomology_constantIso
    (midFactorsIso G X E) (midCover n) (cochainDegree (n + 1) 3 q t ε)
  exact ⟨(((e₁.trans e₂).trans e₃).trans e₄).trans e₅⟩

end OblomkovRozansky.Markov
