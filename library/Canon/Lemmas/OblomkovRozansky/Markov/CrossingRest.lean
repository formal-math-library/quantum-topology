/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ConvolutionClosure
import Canon.Lemmas.OblomkovRozansky.ExteriorMoves
import Canon.Lemmas.OblomkovRozansky.KoszulQuotient
import Canon.Lemmas.OblomkovRozansky.Markov.CrossingFactors
import Canon.Lemmas.OblomkovRozansky.Markov.Torsor

/-!
# The other factors of the step of a crossing

The two sides of the step of a crossing are the crossing tensored with the other factors, in this
order.  On the graphs of the crossings the torsor of the moved crossing carries the other factors
of rank `n` to those of rank `n + 1`, so the two have the same Čech homology.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `OblomkovRozansky.Markov.nonempty_blockThree_factors`,
  `OblomkovRozansky.Markov.nonempty_blockMid_factors`: the order of the factors.
* `OblomkovRozansky.Markov.nonempty_cech_rest`: the other factors on the two graphs.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace
open MatrixFactorization.EquivariantFactorization (tensorObj ofPotentialEqObj paritySwapIso)

namespace MatrixFactorization.BorelSpace

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {W W' V V' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

/-- A field acting on the left factor in one rank more. -/
theorem inflateForms_leftField (f : S.Field W W') :
    inflateForms (S.leftField V f) = S.inflate.leftField V (inflateForms f) := by
  funext T z
  refine TensorProduct.ext' fun w v => ?_
  simp [leftField, inflateForms, Forms.reindex_apply, LinearMap.sum_apply,
    TensorProduct.sum_tmul, TensorProduct.smul_tmul']

/-- A field acting on the right factor in one rank more. -/
theorem inflateForms_rightField (σ : W →ₗ[ℂ] W) (p : ℤ) (g : S.Field V V') :
    inflateForms (S.rightField σ p g) = S.inflate.rightField σ p (inflateForms g) := by
  funext T z
  refine TensorProduct.ext' fun w v => ?_
  simp only [rightField, inflateForms, Forms.reindex_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, TensorProduct.map_tmul, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases h : Forms.reindexCoeff Root.succ A T = 0
  · simp [h]
  · rw [(Forms.eq_image_of_reindexCoeff_ne_zero _ h).2, TensorProduct.tmul_smul]

variable {ℓ' ℓ'' : ℕ} {G' : Type} [Group G'] {R₀' : Subalgebra ℂ (G' → ℂ)}
  {R : BorelSpace G R₀ n ℓ''} {S' : BorelSpace G' R₀' (n + 1) ℓ'} {F F' : R.Point → ℂ}

/-- A tensor product of pullbacks read in one rank more and carried along a map. -/
def inflatePullTensorIso (φ : CopyMap S' S.inflate) {P Q : S.Point → ℂ}
    (A : MixedFactorization S P) (B : MixedFactorization S Q) {F₀ : S.Point → ℂ}
    (h : ∀ z, P z + Q z = F₀ z) (h₁ h₂ h₃) :
    ConstantIso (φ.pullbackObj (inflateObj (ofPotentialEqObj h (tensorObj A B))) h₁)
      (tensorObj (φ.pullbackObj (inflateObj A) h₂) (φ.pullbackObj (inflateObj B) h₃)) :=
  ConstantIso.ofStrict (LinearEquiv.refl ℂ _) (fun _ _ => rfl) (fun _ => rfl) fun U z v => by
    show φ.pull (inflateForms (EquivariantFactorization.tensorDiff A B)) U z v = _
    rw [EquivariantFactorization.tensorDiff, map_add, map_add, inflateForms_leftField,
      inflateForms_rightField, CopyMap.pull_leftField, CopyMap.pull_rightField]
    rfl

/-- A pullback along a map of spaces read in one rank more and carried is carried along the
composite. -/
def inflatePullIso (φ : CopyMap S' S.inflate) (p : Morphism S R) (χ : CopyMap S' R.inflate)
    (hf : ∀ z, χ.toFun z = p.toFun (φ.toFun z)) (hc : ∀ k, χ.copies k = φ.copies (p.copies k))
    (hg : ∀ h, χ.groupPart h = φ.groupPart h) (Z : MixedFactorization R F) (h₁ h₂) :
    ConstantIso (φ.pullbackObj (inflateObj (p.pullbackObj Z)) h₁)
      (χ.pullbackObj (inflateObj Z) h₂) :=
  ConstantIso.ofStrict (LinearEquiv.refl ℂ Z.carrier)
    (fun h v => by
      show Z.rep (restrictHom G n p.copies (dropHom G n ℓ (φ.groupHom h))) v =
        Z.rep (dropHom G n ℓ'' (χ.groupHom h)) v
      refine congrArg (fun g => Z.rep g v) ?_
      refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) rfl)
      · exact (hg h).symm
      · simp [CopyMap.groupHom, dropHom, hc, restrictHom])
    (fun _ => rfl) fun U z v => by
      show φ.pull (inflateForms (p.comap Z.diff)) U z v = χ.pull (inflateForms Z.diff) U z v
      simp only [inflateForms, CopyMap.pull, Morphism.comap,
        Forms.comap_eq_reindex _ _ (Root.mapCopy_strictMono _), Forms.reindex_reindex]
      rw [show φ.rootMap ∘ Root.succ ∘ Root.mapCopy (n := n) p.copies = χ.rootMap ∘ Root.succ from
          funext fun a => Root.ext' (hc a.copy).symm rfl rfl,
        show (p.toFun ∘ id) ∘ φ.toFun = id ∘ χ.toFun from funext fun z => (hf z).symm]

end MatrixFactorization.BorelSpace

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F F₁ : S.Point → ℂ} {X : MixedFactorization S F} {Y : MixedFactorization S F₁}

/-- An isomorphism with constant coefficients on an invariant subset. -/
def ConstantIso.restrict (Z : SubMulAction (EquivGroup G n ℓ) S.Point)
    [Fact (S.IsClosedLocus Z)] (e : ConstantIso X Y) :
    ConstantIso (X.restrict Z) (Y.restrict Z) where
  toEquiv := e.toEquiv
  isConstant :=
    { map_rep := e.isConstant.map_rep
      map_sign := e.isConstant.map_sign
      map_total := fun v T z => by
        have hX := congrFun (congrFun (EquivariantFactorization.restrictForm_total (Z := Z)
          (X := X) (const_mem_cochains v)) T) z
        have hY := congrFun (congrFun (EquivariantFactorization.restrictForm_total (Z := Z)
          (X := Y) (const_mem_cochains (e.toEquiv v))) T) z
        rw [restrictForm_apply, restrictForm_single] at hX hY
        exact (congrArg e.toEquiv hX.symm).trans ((e.isConstant.map_total v T z.1).trans hY) }

/-- A tensor product on an invariant subset. -/
def ConstantIso.restrictTensor (Z : SubMulAction (EquivGroup G n ℓ) S.Point)
    [Fact (S.IsClosedLocus Z)] (A : MixedFactorization S F)
    (B : MixedFactorization S F₁) :
    ConstantIso ((tensorObj A B).restrict Z) (tensorObj (A.restrict Z) (B.restrict Z)) :=
  ConstantIso.ofStrict (LinearEquiv.refl ℂ _) (fun _ _ => rfl) (fun _ => rfl) fun _ _ _ => rfl

namespace BorelSpace.CopyMap

variable {ℓ₁ ℓ' : ℕ} {G' G'' : Type} [Group G'] [Group G''] {R₀' : Subalgebra ℂ (G' → ℂ)}
  {R₀'' : Subalgebra ℂ (G'' → ℂ)} {S₀ : BorelSpace G' R₀' n ℓ'} {T : BorelSpace G'' R₀'' n ℓ₁}
  {Z : SubMulAction (EquivGroup G n ℓ) S.Point} [Fact (S.IsClosedLocus Z)]
  {Z₀ : SubMulAction (EquivGroup G' n ℓ') S₀.Point} [Fact (S₀.IsClosedLocus Z₀)]

/-- Two carried factorisations agree on invariant subsets matched by a map along which the two
maps are read alike. -/
def restrictPullIso (τ : CopyMap (S₀.restrictSpace Z₀) (S.restrictSpace Z)) (ψ : CopyMap S T)
    (χ : CopyMap S₀ T) (hf : ∀ z : Z₀, ψ.toFun (τ.toFun z).1 = χ.toFun z.1)
    (hc : ∀ k, τ.copies (ψ.copies k) = χ.copies k)
    (hg : ∀ h, ψ.groupPart (τ.groupHom h) = χ.groupPart h) {F₀ : T.Point → ℂ}
    (D : MixedFactorization T F₀) (h₁ h₂ h₃) :
    ConstantIso (τ.pullbackObj ((ψ.pullbackObj D h₁).restrict Z) h₂)
      ((χ.pullbackObj D h₃).restrict Z₀) :=
  ConstantIso.ofStrict (LinearEquiv.refl ℂ D.carrier)
    (fun h v => by
      show D.rep (ψ.groupHom (τ.groupHom h)) v = D.rep (χ.groupHom h) v
      refine congrArg (fun g => D.rep g v) ?_
      exact Prod.ext (hg h) (Prod.ext (funext fun k => congrArg h.2.1 (hc k)) rfl))
    (fun _ => rfl) fun U z v => by
      have e : τ.pull (S.restrictField Z (ψ.pull D.diff)) =
          Forms.reindex χ.rootMap (fun w : Z₀ => χ.toFun w.1) D.diff := by
        rw [show S.restrictField Z (ψ.pull D.diff) =
            Forms.reindex ψ.rootMap (fun w : Z => ψ.toFun w.1) D.diff from
          funext fun A => funext fun w => by simp [restrictField, Forms.reindex_apply]]
        rw [CopyMap.pull, Forms.reindex_reindex,
          show τ.rootMap ∘ ψ.rootMap = χ.rootMap from funext fun a =>
            Root.ext' (hc a.copy) rfl rfl,
          show (fun w : Z => ψ.toFun w.1) ∘ τ.toFun = fun w : Z₀ => χ.toFun w.1 from
            funext hf]
      show τ.pull (S.restrictField Z (ψ.pull D.diff)) U z v = χ.pull D.diff U z.1 v
      rw [e, CopyMap.pull, Forms.reindex_apply, Forms.reindex_apply]

/-- Three factors on an invariant subset, carried along a map. -/
def restrictTensorPullIso (τ : CopyMap (S₀.restrictSpace Z₀) (S.restrictSpace Z))
    {F₀ F₀' : S.Point → ℂ} (A : MixedFactorization S F) (B : MixedFactorization S F₀)
    (C : MixedFactorization S F₀') {F' : Z → ℂ}
    (hF : ∀ z : Z, F z.1 + (F₀ z.1 + F₀' z.1) = F' z) (h₁ h₂ h₃ h₄) :
    ConstantIso
      (τ.pullbackObj (ofPotentialEqObj hF ((tensorObj A (tensorObj B C)).restrict Z)) h₁)
      (tensorObj (τ.pullbackObj (A.restrict Z) h₂)
        (tensorObj (τ.pullbackObj (B.restrict Z) h₃) (τ.pullbackObj (C.restrict Z) h₄))) :=
  ConstantIso.ofStrict (LinearEquiv.refl ℂ _) (fun _ _ => rfl) (fun _ => rfl) fun U z v => by
    have e₂ := (_root_.map_add τ.pull
        ((S.restrictSpace Z).leftField C.carrier (S.restrictField Z B.diff))
        ((S.restrictSpace Z).rightField B.sign 1 (S.restrictField Z C.diff))).trans
      (congrArg₂ (· + ·) (τ.pull_leftField _) (τ.pull_rightField _ _ _))
    have e₁ := (_root_.map_add τ.pull
        ((S.restrictSpace Z).leftField (TensorProduct ℂ B.carrier C.carrier)
          (S.restrictField Z A.diff))
        ((S.restrictSpace Z).rightField A.sign 1
          (S.restrictField Z (EquivariantFactorization.tensorDiff B C)))).trans
      (congrArg₂ (· + ·) (τ.pull_leftField _) ((τ.pull_rightField _ _ _).trans
        (congrArg ((S₀.restrictSpace Z₀).rightField A.sign 1) e₂)))
    exact LinearMap.congr_fun (congrFun (congrFun e₁ U) z) v

end BorelSpace.CopyMap

end MatrixFactorization

namespace OblomkovRozansky.Markov

variable {n : ℕ} (X : MixedFactorization (configurationSpace n 2) (potential n))
  (E G' : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1)))
  {G : MixedFactorization (configurationSpace n 2) (potential n)}

/-- The factors of rank `n + 1` reassociated and exchanged. -/
def threeFactorsSwapIso : ConstantIso
    (tensorObj ((threeOuter n).pullbackObj (tensorObj (blockPullback X) (ratioObj n))
        (exists_constantLift rfl _))
      (tensorObj ((threePair n ![2, 1]).pullbackObj E (exists_constantLift rfl _))
        (threeFactor G')))
    (tensorObj (threeFactor G') (threeRest X E)) :=
  (ConstantIso.assoc _ _ _).symm.trans (paritySwapIso _ _)

/-- The three factors as a tensor product. -/
def blockThreeTensorIso : ConstantIso (blockThree X E G')
    (tensorObj ((threeOuter n).pullbackObj (tensorObj (blockPullback X) (ratioObj n))
        (exists_constantLift rfl _))
      (tensorObj ((threePair n ![2, 1]).pullbackObj E (exists_constantLift rfl _))
        (threeFactor G'))) :=
  ConstantIso.ofPotentialEq _ potential_blockThree

/-- The crossing beside the other factors of rank `n + 1`, in its potential or as a tensor
product. -/
def threeTensorIso : ConstantIso
    (ofPotentialEqObj potential_threeFactor (tensorObj (threeFactor G') (threeRest X E)))
    (tensorObj (threeFactor G') (threeRest X E)) :=
  ConstantIso.ofPotentialEq _ _

/-- **The factors of rank `n + 1` reordered.** -/
theorem nonempty_blockThree_factors (w : ScaledTorus (n + 1) 3 × ℤˣ →* ℂˣ) :
    Nonempty (((blockThree X E G').cechModule (threeCover n)).Homology Finset.univ w ≃ₗ[ℂ]
      ((ofPotentialEqObj potential_threeFactor
        (tensorObj (threeFactor G') (threeRest X E))).cechModule (threeCover n)).Homology
          Finset.univ w) :=
  EquivariantFactorization.nonempty_cechHomology_constantIso
    ((blockThreeTensorIso X E G').trans ((threeFactorsSwapIso X E G').trans
      (threeTensorIso X E G').symm))
    (threeCover n) w

/-- The kernel through the middle frame, as the crossing and the other factor. -/
def midKernelIso (hG : G.LeftTrivial) :
    ConstantIso ((midTotal n).pullbackObj (inflateObj (convolutionKernel G X))
        (exists_inflateLift (midTotal n) 2 midTotal_g_two (convolutionKernel G X).rational))
      (tensorObj (midFactor G hG)
        ((midTotal n).pullbackObj (inflateObj ((proj23 n).pullbackObj X))
          (exists_inflateLift (midTotal n) 2 midTotal_g_two
            ((proj23 n).pullbackObj X).rational))) :=
  (inflatePullTensorIso (midTotal n) ((proj12 n).pullbackObj G) ((proj23 n).pullbackObj X)
      (potential_proj_add n) _
      (exists_inflateLift (midTotal n) 2 midTotal_g_two
        ((proj12 n).pullbackObj G).rational) _).trans
    ((inflatePullIso (midTotal n) (proj12 n) (midPair n) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) G _ _).tensor (ConstantIso.refl _))

/-- The factors through the middle frame, as a tensor product. -/
def blockMidTensorIso : ConstantIso (blockMid G X E)
    (tensorObj ((midTotal n).pullbackObj (inflateObj (convolutionKernel G X))
        (exists_inflateLift (midTotal n) 2 midTotal_g_two (convolutionKernel G X).rational))
      ((midOuter n).pullbackObj (outerFactors E) (exists_constantLift rfl _))) :=
  ConstantIso.ofPotentialEq _ potential_blockMid

/-- The crossing beside the other factors of rank `n`, in its potential or as a tensor product. -/
def midTensorIso (hG : G.LeftTrivial) : ConstantIso
    (ofPotentialEqObj potential_midFactor (tensorObj (midFactor G hG) (midRest X E)))
    (tensorObj (midFactor G hG) (midRest X E)) :=
  ConstantIso.ofPotentialEq _ _

/-- The factors through the middle frame reordered. -/
def midFactorsSwapIso (hG : G.LeftTrivial) : ConstantIso
    (tensorObj ((midTotal n).pullbackObj (inflateObj (convolutionKernel G X))
        (exists_inflateLift (midTotal n) 2 midTotal_g_two (convolutionKernel G X).rational))
      ((midOuter n).pullbackObj (outerFactors E) (exists_constantLift rfl _)))
    (tensorObj (midFactor G hG) (midRest X E)) :=
  ((midKernelIso X hG).tensor (ConstantIso.refl _)).trans (ConstantIso.assoc _ _ _)

/-- **The factors of rank `n` reordered.** -/
theorem nonempty_blockMid_factors (hG : G.LeftTrivial) (w : ScaledTorus (n + 1) 3 × ℤˣ →* ℂˣ) :
    Nonempty (((blockMid G X E).cechModule (midCover n)).Homology Finset.univ w ≃ₗ[ℂ]
      ((ofPotentialEqObj potential_midFactor
        (tensorObj (midFactor G hG) (midRest X E))).cechModule (midCover n)).Homology
          Finset.univ w) :=
  EquivariantFactorization.nonempty_cechHomology_constantIso
    ((blockMidTensorIso X E).trans ((midFactorsSwapIso X E hG).trans
      (midTensorIso X E hG).symm)) (midCover n) w

variable (n) in
/-- The middle and last frames, in rank `n`, of a middle frame of rank `n`. -/
def midSecond : CopyMap (midStrands n) (configurationSpace n 2).inflate where
  toFun p := (proj23 n).toFun ((midTotal n).toFun p)
  copies k := (proj23 n).copies k
  groupPart := (midTotal n).groupPart
  groupPart_regular := (midTotal n).groupPart_regular
  regular a ha := (midTotal n).regular _ ((proj23 n).regular a ha)
  map_smul h p :=
    (congrArg (proj23 n).toFun ((midTotal n).map_smul h p)).trans ((proj23 n).map_smul _ _)

variable (n) in
/-- The exchanged outer frames over a middle frame of rank `n`, without the vector. -/
def midOuterPair : CopyMap (midStrands n) (configurationSpace (n + 1) 2) :=
  ((forgetVector (n + 1) 2).comp (framedSwap (n + 1))).comp
    ((strandsInclusion n).comp (midOuter n))

variable (n) in
/-- The point of rank `n` of the outer frames. -/
def outerBlock : CopyMap (threeStrands n) (configurationSpace n 2).inflate :=
  (framedBlock n).comp (threeOuter n)

theorem midSecond_g_one (p : (midStrands n).Point) :
    ConfigPoint.g ((midSecond n).toFun p) 1 = 1 :=
  midTotal_g_two p

theorem outerBlock_g_one (z : (threeStrands n).Point) :
    ConfigPoint.g ((outerBlock n).toFun z) 1 = 1 :=
  rfl

/-- The other factors of rank `n`, each pulled back along one map. -/
abbrev midRestSplit :=
  tensorObj
    ((midSecond n).pullbackObj (inflateObj X)
      (exists_inflateLift (midSecond n) 1 midSecond_g_one X.rational))
    (tensorObj ((midOuter n).pullbackObj (ratioObj n) (exists_constantLift rfl _))
      ((midOuterPair n).pullbackObj E (exists_constantLift (MonoidHom.ext fun _ => rfl) _)))

/-- The other factors of rank `n + 1`, each pulled back along one map. -/
abbrev threeRestSplit :=
  tensorObj
    (tensorObj
      ((outerBlock n).pullbackObj (inflateObj X)
        (exists_inflateLift (outerBlock n) 1 outerBlock_g_one X.rational))
      ((threeOuter n).pullbackObj (ratioObj n) (exists_constantLift rfl _)))
    ((threePair n ![2, 1]).pullbackObj E (exists_constantLift rfl _))

/-- The outer factors of rank `n`, each pulled back along one map. -/
def midOuterIso : ConstantIso
    ((midOuter n).pullbackObj (outerFactors E) (exists_constantLift rfl _))
    (tensorObj ((midOuter n).pullbackObj (ratioObj n) (exists_constantLift rfl _))
      ((midOuterPair n).pullbackObj E (exists_constantLift (MonoidHom.ext fun _ => rfl) _))) :=
  ((midOuter n).pullbackTensorIso (ratioObj n) _ (exists_constantLift rfl _)
      (exists_constantLift rfl _) _).trans
    ((ConstantIso.refl _).tensor
      ((EquivariantFactorization.pullPullIso _ (midOuter n) (strandsInclusion n)
          ((strandsInclusion n).comp (midOuter n)) (fun _ => rfl)
          (by rw [CopyMap.pull, CopyMap.pull, Forms.reindex_reindex]; rfl)
          _ _ (exists_constantLift (MonoidHom.ext fun _ => rfl) _)).trans
        (EquivariantFactorization.pullPullIso E ((strandsInclusion n).comp (midOuter n))
          ((forgetVector (n + 1) 2).comp (framedSwap (n + 1))) (midOuterPair n) (fun _ => rfl)
          (by rw [CopyMap.pull, CopyMap.pull, Forms.reindex_reindex]; rfl) _ _ _)))

/-- The other factors of rank `n` as those pulled back along one map each. -/
def midRestIso : ConstantIso (midRest X E) (midRestSplit X E) :=
  (inflatePullIso (midTotal n) (proj23 n) (midSecond n) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) X _ _).tensor (midOuterIso E)

/-- The other factors of rank `n + 1` as those pulled back along one map each. -/
def threeRestIso : ConstantIso (threeRest X E) (threeRestSplit X E) :=
  (((threeOuter n).pullbackTensorIso (blockPullback X) (ratioObj n) (exists_constantLift rfl _)
      (exists_constantLift rfl _) _).trans
    ((EquivariantFactorization.pullPullIso (inflateObj X) (threeOuter n) (framedBlock n)
        (outerBlock n) (fun _ => rfl)
        (by rw [CopyMap.pull, CopyMap.pull, Forms.reindex_reindex]; rfl) _ _ _).tensor
      (ConstantIso.refl _))).tensor (ConstantIso.refl _)

variable (i : Fin (n - 1))

/-- The other factors of rank `n` on the graph of the crossing. -/
abbrev midRestGraph :
    MixedFactorization (crossingMid i) (0 : (crossingMid i).Point → ℂ) :=
  ofPotentialEqObj (fun p => potential_midRest p.2) ((midRest X E).restrict (midGraph i))

/-- The other factors of rank `n + 1` on the graph of the crossing. -/
abbrev threeRestGraph :
    MixedFactorization (crossingThree i) (0 : (crossingThree i).Point → ℂ) :=
  ofPotentialEqObj (fun z => potential_threeRest z.2)
    ((threeRest X E).restrict (threeGraph (nextCrossing i)))

/-- The same, with each factor pulled back along one map. -/
abbrev midSplitGraph :
    MixedFactorization (crossingMid i) (0 : (crossingMid i).Point → ℂ) :=
  ofPotentialEqObj (fun p => potential_midRest p.2) ((midRestSplit X E).restrict (midGraph i))

/-- The block is carried to the block. -/
def blockLeafIso : ConstantIso
    ((crossingTorsor i).pullbackObj
      (((midSecond n).pullbackObj (inflateObj X)
        (exists_inflateLift (midSecond n) 1 midSecond_g_one X.rational)).restrict (midGraph i))
      (exists_constantLift rfl _))
    (((outerBlock n).pullbackObj (inflateObj X)
      (exists_inflateLift (outerBlock n) 1 outerBlock_g_one X.rational)).restrict
        (threeGraph (nextCrossing i))) :=
  (crossingTorsor i).restrictPullIso (midSecond n) (outerBlock n)
    (fun z => ConfigPoint.ext rfl (funext fun k => by fin_cases k <;> rfl)
      (funext fun k => by fin_cases k <;> rfl))
    (fun k => by fin_cases k <;> rfl) (fun h => rfl) _ _ _ _

/-- The line of the bottoms is carried to itself. -/
def ratioLeafIso : ConstantIso
    ((crossingTorsor i).pullbackObj
      (((midOuter n).pullbackObj (ratioObj n) (exists_constantLift rfl _)).restrict (midGraph i))
      (exists_constantLift rfl _))
    (((threeOuter n).pullbackObj (ratioObj n) (exists_constantLift rfl _)).restrict
      (threeGraph (nextCrossing i))) :=
  ConstantIso.ofStrict (LinearEquiv.refl ℂ (Unit → ℂ))
    (fun h v => by
      show diagRep (fun _ : Unit => bottomRatio n)
          ((midOuter n).groupHom ((crossingTorsor i).groupHom h)) v =
        diagRep (fun _ : Unit => bottomRatio n) ((threeOuter n).groupHom h) v
      funext u
      refine congrArg (fun c : ℂˣ => (c : ℂ) • v u) ?_
      simp only [bottomRatio, MonoidHom.mul_apply, MonoidHom.finsetProd_apply, MonoidHom.pow_apply,
        MonoidHom.inv_apply, torusEntry_apply, scaleCharacter_apply, muCharacter_apply]
      rfl)
    (fun _ => rfl) fun U z v => by
      have h₁ : (midOuter n).pull (0 : (framedStrands n).Field (Unit → ℂ) (Unit → ℂ)) = 0 :=
        _root_.map_zero _
      have h₂ : (threeOuter n).pull (0 : (framedStrands n).Field (Unit → ℂ) (Unit → ℂ)) = 0 :=
        _root_.map_zero _
      have h₃ : (crossingTorsor i).pull
          (0 : (crossingMid i).Field (Unit → ℂ) (Unit → ℂ)) = 0 := _root_.map_zero _
      show (crossingTorsor i).pull ((midStrands n).restrictField (midGraph i)
          ((midOuter n).pull (0 : (framedStrands n).Field (Unit → ℂ) (Unit → ℂ)))) U z v =
        (threeOuter n).pull (0 : (framedStrands n).Field (Unit → ℂ) (Unit → ℂ)) U z.1 v
      rw [h₁, h₂]
      exact LinearMap.congr_fun (congrFun (congrFun h₃ U) z) v

/-- The factor of rank `n + 1` is carried to itself. -/
def outerLeafIso : ConstantIso
    ((crossingTorsor i).pullbackObj
      (((midOuterPair n).pullbackObj E
        (exists_constantLift (MonoidHom.ext fun _ => rfl) _)).restrict (midGraph i))
      (exists_constantLift rfl _))
    (((threePair n ![2, 1]).pullbackObj E (exists_constantLift rfl _)).restrict
      (threeGraph (nextCrossing i))) :=
  (crossingTorsor i).restrictPullIso (midOuterPair n) (threePair n ![2, 1])
    (fun z => ConfigPoint.ext rfl (funext fun k => by fin_cases k <;> rfl)
      (funext fun k => by fin_cases k <;> rfl))
    (fun k => by fin_cases k <;> rfl) (fun h => rfl) _ _ _ _

/-- The torsor carries the other factors of rank `n` to those of rank `n + 1`. -/
def restIso : ConstantIso
    ((crossingTorsor i).pullbackObj (midSplitGraph X E i) (exists_constantLift rfl _))
    ((threeRestSplit X E).restrict (threeGraph (nextCrossing i))) :=
  ((crossingTorsor i).restrictTensorPullIso _ _ _ (fun p => potential_midRest p.2) _
      (exists_constantLift rfl _) (exists_constantLift rfl _) (exists_constantLift rfl _)).trans
    (((blockLeafIso X i).tensor ((ratioLeafIso i).tensor (outerLeafIso E i))).trans
      ((ConstantIso.assoc _ _ _).symm.trans
        ((((ConstantIso.restrictTensor _ _ _).symm).tensor (ConstantIso.refl _)).trans
          (ConstantIso.restrictTensor _ _ _).symm)))

/-- The other factors of rank `n` on the graph as those pulled back along one map each. -/
def midGraphIso : ConstantIso (midRestGraph X E i) (midSplitGraph X E i) :=
  (ConstantIso.ofPotentialEq ((midRest X E).restrict (midGraph i))
      (fun p => potential_midRest p.2)).trans
    (((midRestIso X E).restrict (midGraph i)).trans
      (ConstantIso.ofPotentialEq ((midRestSplit X E).restrict (midGraph i))
        (F' := (0 : (crossingMid i).Point → ℂ)) (fun p => potential_midRest p.2)).symm)

/-- The torsor carries the other factors on the graph to those on the graph. -/
def graphTorsorIso : ConstantIso
    ((crossingTorsor i).pullbackObj (midSplitGraph X E i) (exists_constantLift rfl _))
    (threeRestGraph X E i) :=
  (restIso X E i).trans
    (((threeRestIso X E).restrict (threeGraph (nextCrossing i))).symm.trans
      (ConstantIso.ofPotentialEq ((threeRest X E).restrict (threeGraph (nextCrossing i)))
        (fun z => potential_threeRest z.2)).symm)

/-- The cover of the middle frame on the graph of the crossing. -/
abbrev midGraphCover : (crossingMid i).CoverFamily (ChartIndex (n + 1)) :=
  (midCover n).along Subtype.val (fun _ _ => rfl) fun a ha => ⟨a, ha, rfl⟩

/-- The cover of the three frames on the graph of the crossing. -/
abbrev threeGraphCover : (crossingThree i).CoverFamily (ChartIndex (n + 1)) :=
  (threeCover n).along Subtype.val (fun _ _ => rfl) fun a ha => ⟨a, ha, rfl⟩

theorem pull_midGraphCover_fn (j : ChartIndex (n + 1)) (z : (crossingThree i).Point) :
    ((CoverFamily.pull (crossingTorsor i) (midGraphCover i)).fn j : _ → ℂ) z =
      ((threeGraphCover i).fn j : _ → ℂ) z :=
  rfl

theorem pull_midGraphCover_weight (j : ChartIndex (n + 1)) :
    (CoverFamily.pull (crossingTorsor i) (midGraphCover i)).weight j =
      (threeGraphCover i).weight j :=
  MonoidHom.ext fun _ => rfl

/-- The cover of the middle frame on the graph is carried to that of the three frames. -/
theorem pull_midGraphCover :
    CoverFamily.pull (crossingTorsor i) (midGraphCover i) = threeGraphCover i := by
  have h₁ : (CoverFamily.pull (crossingTorsor i) (midGraphCover i)).fn = (threeGraphCover i).fn :=
    funext fun j => Subtype.ext (funext fun z => pull_midGraphCover_fn i j z)
  have h₂ : (CoverFamily.pull (crossingTorsor i) (midGraphCover i)).weight =
      (threeGraphCover i).weight := funext fun j => pull_midGraphCover_weight i j
  generalize CoverFamily.pull (crossingTorsor i) (midGraphCover i) = A at h₁ h₂
  generalize threeGraphCover i = B at h₁ h₂
  cases A
  cases B
  cases h₁
  cases h₂
  rfl

theorem midRestSplit_rep_eq_one {b : borelSubgroup (n + 1)} (hb : borelDropFirst b = 1) :
    (midRestSplit X E).rep (1, Pi.mulSingle 1 b, 1) = 1 := by
  set h : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 3 := (1, Pi.mulSingle 1 b, 1)
  have e₀ : restrictHom (GL (Fin (n + 1)) ℂ) (n + 1) (Fin.succAboveOrderEmb (1 : Fin 3)) h = 1 :=
    Prod.ext rfl (Prod.ext (funext fun k => by fin_cases k <;> rfl) rfl)
  have e₁ : dropHom (GL (Fin n) ℂ) n 2 ((midSecond n).groupHom h) = 1 :=
    Prod.ext ((congrArg (framedBlock n).groupPart e₀).trans (map_one _))
      (Prod.ext (funext fun k => by
        fin_cases k
        · exact hb
        · exact map_one borelDropFirst) rfl)
  have e₂ : (midOuter n).groupHom h = 1 :=
    Prod.ext rfl (Prod.ext (funext fun k => by fin_cases k <;> rfl) rfl)
  have e₃ : (midOuterPair n).groupHom h = 1 :=
    Prod.ext rfl (Prod.ext (funext fun k => by fin_cases k <;> rfl) rfl)
  show TensorProduct.map (X.rep (dropHom (GL (Fin n) ℂ) n 2 ((midSecond n).groupHom h)))
    (TensorProduct.map ((ratioObj n).rep ((midOuter n).groupHom h))
      (E.rep ((midOuterPair n).groupHom h))) = 1
  rw [e₁, e₂, e₃, map_one, map_one, map_one, TensorProduct.map_one, TensorProduct.map_one]

theorem midGraphCover_weight_rowTorus (j : ChartIndex (n + 1)) (t : ℂˣ) :
    (midGraphCover i).weight j (rowTorus 1 t) = 1 := by
  show (strandsCover n).weight j ((midOuter n).torusHom (rowTorus 1 t)) = 1
  rw [show (midOuter n).torusHom (rowTorus 1 t) = 1 from
    Prod.ext (funext fun k => by fin_cases k <;> rfl) rfl, map_one]

/-- **The other factors on the graphs of the two crossings.** -/
theorem nonempty_cech_rest (w : ScaledTorus (n + 1) 3 × ℤˣ →* ℂˣ)
    (hw : ∀ t, w (rowTorus 1 t, 1) = 1) :
    Nonempty (((midRestGraph X E i).cechModule (midGraphCover i)).Homology Finset.univ w ≃ₗ[ℂ]
      ((threeRestGraph X E i).cechModule (threeGraphCover i)).Homology Finset.univ
          (w.comp (signedTorusMap (crossingTorsor i).torusHom))) := by
  obtain ⟨e₁⟩ := EquivariantFactorization.nonempty_cechHomology_constantIso
    (midGraphIso X E i) (midGraphCover i) w
  obtain ⟨e₃⟩ := EquivariantFactorization.nonempty_cechHomology_constantIso
    (graphTorsorIso X E i) (CoverFamily.pull (crossingTorsor i) (midGraphCover i))
    (w.comp (signedTorusMap (crossingTorsor i).torusHom))
  obtain ⟨e₂⟩ := isRowTorsor_crossingTorsor.nonempty_homology_equiv
    (P := midSplitGraph X E i) (fun x hx => by
      obtain ⟨b, hb, rfl⟩ := eq_mulSingle_of_mem_rowGroup hx
      rw [groupHom_mulSingle]
      exact midRestSplit_rep_eq_one X E hb)
    (exists_constantLift rfl _) (midGraphCover i)
    (fun j u => by rw [torusHom_rowTorus]; exact midGraphCover_weight_rowTorus i j u) w
    fun u => by rw [torusHom_rowTorus]; exact hw u
  have e := e₁.trans (e₂.trans e₃)
  rw [pull_midGraphCover] at e
  exact ⟨e⟩

end OblomkovRozansky.Markov
