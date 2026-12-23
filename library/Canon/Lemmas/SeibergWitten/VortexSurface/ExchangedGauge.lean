/-
Gauge transformations which are one in the cores, and the exchange of two copies.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ComplexTurns
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedSides
import Canon.Lemmas.SeibergWitten.VortexSurface.GaugedPaths

/-!
# The exchange of two copies and gauge transformations

Two copies of a three-manifold have a complex structure which exchanges the fields in the cores.
Elsewhere it turns the fields, and on the spinors this is the complex structure of the monopole
equations.  So both structures agree where a gauge transformation is not one, if it is one in the
cores.

## Main result

* `SeibergWitten.VortexSurface.ExchangeSide.AreSides.actsAs`: **both structures agree.**
-/

open ContinuousLinearMap (adjoint)
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (completionCongr)
open FloerAnalysis Manifold MonopoleFloer UniformSpace WithLp
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open FurtherProofs.MonopoleKnot.SliceDatum
open scoped Matrix Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

section Abstract

variable {H H' S S' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [CompleteSpace S] [NormedAddCommGroup S'] [InnerProductSpace ℝ S']
  [CompleteSpace S'] {w : H →L[ℝ] H} {w' : H' →L[ℝ] H'} {a : H →L[ℝ] H'} {k I p : S →L[ℝ] S}
  {k' : S' →L[ℝ] S'} {e : S →L[ℝ] S'}

/-- Values of the first copy which are not exchanged. -/
private theorem copiesExchange_comp (hk : k ∘L p = I ∘L p) (he : e ∘L p = 0) :
    copiesExchange w w' a k k' e ∘L (lpInl (WithLp 2 (H × S)) (WithLp 2 (H' × S')) ∘L lpInr H S) ∘L
      p = (lpInl (WithLp 2 (H × S)) (WithLp 2 (H' × S')) ∘L lpInr H S) ∘L I ∘L p := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 : k (p x) = I (p x) := DFunLike.congr_fun hk x
  have h2 : e (p x) = 0 := DFunLike.congr_fun he x
  have h3 : blockTerm w 0 0 k (toLp 2 (0, p x)) = toLp 2 (0, I (p x)) :=
    ofLp_injective 2 (Prod.ext (by simp [blockTerm]) (by simp [blockTerm, h1]))
  have h4 : blockTerm a 0 0 e (toLp 2 (0, p x)) = 0 :=
    ofLp_injective 2 (Prod.ext (by simp [blockTerm]) (by simp [blockTerm, h2]))
  refine ofLp_injective 2 (Prod.ext ?_ ?_)
  · change blockTerm w 0 0 k (toLp 2 (0, p x)) + (-adjoint (blockTerm a 0 0 e)) 0 =
      toLp 2 (0, I (p x))
    rw [h3, map_zero, add_zero]
  · change blockTerm a 0 0 e (toLp 2 (0, p x)) + blockTerm w' 0 0 k' 0 = 0
    rw [h4, map_zero, add_zero]

private theorem comp_copiesExchange (hk : p ∘L k = p ∘L I) (he : p ∘L adjoint e = 0) :
    p ∘L (sndL 2 ℝ H S ∘L fstL 2 ℝ _ (WithLp 2 (H' × S'))) ∘L copiesExchange w w' a k k' e =
      p ∘L I ∘L sndL 2 ℝ H S ∘L fstL 2 ℝ _ (WithLp 2 (H' × S')) := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 (y : S) : p (k y) = p (I y) := DFunLike.congr_fun hk y
  have h2 (y : S') : p (adjoint e y) = 0 := DFunLike.congr_fun he y
  have h3 : copiesExchange w w' a k k' e =
      blockTerm (blockTerm w 0 0 k) (-blockTerm (adjoint a) 0 0 (adjoint e)) (blockTerm a 0 0 e)
        (blockTerm w' 0 0 k') := by
    rw [copiesExchange, exchange, adjoint_blockTerm, map_zero, map_zero]
  rw [h3]
  change p ((0 : H →L[ℝ] S) x.fst.fst + k x.fst.snd +
    -((0 : H' →L[ℝ] S) x.snd.fst + adjoint e x.snd.snd)) = p (I x.fst.snd)
  simp [h1, h2]

/-- If `e` does not see an isometry, then the isometry keeps the values of the adjoint. -/
private theorem sub_comp_adjoint (U : S ≃ₗᵢ[ℝ] S) (hU : ∀ x, p x = U x)
    (he : e ∘L (p - .id ℝ S) = 0) : (p - .id ℝ S) ∘L adjoint e = 0 := by
  have h1 (x : S) : e (U x) = e x := by
    rw [← hU]
    exact sub_eq_zero.1 ((map_sub _ _ _).symm.trans (DFunLike.congr_fun he x))
  refine ContinuousLinearMap.ext fun x => sub_eq_zero.2 (ext_inner_right ℝ fun y => ?_)
  obtain ⟨y, rfl⟩ := U.surjective y
  change ⟪p (adjoint e x), U y⟫ = ⟪adjoint e x, U y⟫
  rw [hU, U.inner_map_map, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, h1]

/-- The exchange of two copies where the isometry `p` is not one. -/
private theorem actsAs_copiesExchange (U : S ≃ₗᵢ[ℝ] S) (hU : ∀ x, p x = U x)
    (hk : k ∘L (p - .id ℝ S) = I ∘L (p - .id ℝ S)) (hkp : k ∘L p = p ∘L k) (hIp : I ∘L p = p ∘L I)
    (he : e ∘L (p - .id ℝ S) = 0) :
    ActsAs (H₁ := H) (H' := WithLp 2 (H' × S')) (copiesExchange w w' a k k' e) I p where
  comp_inclusion := copiesExchange_comp hk he
  comp_projection := by
    refine comp_copiesExchange ?_ (sub_comp_adjoint U hU he)
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_sub, hkp, hIp] at hk
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.sub_comp]
    exact hk

end Abstract

variable {D D' : SliceDatum} {g : ℕ}

/-- Operators are determined by the smooth fields. -/
private theorem ext_sectionEquiv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S T : Completion (SmoothSection D.pairs) →L[ℝ] G}
    (h : ∀ v : FrameFields D.isLocalFrameOn SpinorPair, S (D.sectionEquiv v) =
      T (D.sectionEquiv v)) : S = T :=
  ContinuousLinearMap.ext fun x => Completion.induction_on x (isClosed_eq S.continuous T.continuous)
    fun s => by
      obtain ⟨v, rfl⟩ := D.sectionEquiv.surjective s
      exact h v

private theorem mul_imQ_spinorSMul (n : Fin 3 → ℝ) (z : ℂ) (ψ : ℍ[ℝ]) :
    spinorSMul n z (ψ * imQ n) = spinorSMul n z ψ * imQ n := by
  have h1 : Commute (imQ n) ((z.re : ℍ[ℝ]) - z.im • imQ n) :=
    (Quaternion.coe_commute z.re (imQ n)).symm.sub_right ((Commute.refl _).smul_right z.im)
  rw [spinorSMul, spinorSMul, mul_assoc, h1.eq, mul_assoc]

/-- The part of a smooth field which a gauge transformation changes. -/
private theorem exists_sub_eq (u : D.turns) (v : FrameFields D.isLocalFrameOn SpinorPair) :
    ∃ w : FrameFields D.isLocalFrameOn SpinorPair, (turnValues u - .id ℝ _) (D.sectionEquiv v) =
        (D.sectionEquiv w : Completion (SmoothSection D.pairs)) ∧
      (∀ y, (w y).fst = 0) ∧ ∀ y, u.1 y = 1 → w y = 0 := by
  obtain ⟨w, hw, h⟩ := exists_turnValues_eq u v
  refine ⟨w - v, ?_, fun y => ?_, fun y hy => ?_⟩
  · rw [sub_apply, hw, map_sub, Completion.coe_sub]
    rfl
  · rw [FrameFields.coe_sub, Pi.sub_apply, h]
    exact sub_self _
  · rw [FrameFields.coe_sub, Pi.sub_apply, h, hy]
    exact sub_eq_zero.2 (ofLp_injective 2 (Prod.ext rfl (by simp [gaugePair, spinorSMul])))

namespace ExchangeSide

section Turn

variable {E : ExchangeSide D.Slice g} (h : E.IsSmooth) {u : D.turns}

/-- On the spinors outside the cores the fields are turned by the official complex structure. -/
private theorem fieldTerm_turn_eq {w : FrameFields D.isLocalFrameOn SpinorPair}
    (hw : ∀ y, (w y).fst = 0) (hw₀ : ∀ y, E.sine y ≠ -1 → w y = 0) :
    D.fieldTerm h.turn (D.sectionEquiv w) = D.isComplexField.term (D.sectionEquiv w) := by
  let w' : FrameFields D.isLocalFrameOn SpinorPair :=
    .mk _ (fun y => h.turn y (w y)) ((contMDiff_turnField _ _ _).clm_apply w.contMDiff)
  have h1 : ⇑w' = extendedSection
      (extendedI D.isLocalFrameOn D.field (extendedSection.symm ⇑w)) := by
    funext y
    rw [extendedSection_extendedI, extendedSection.apply_symm_apply]
    change h.turn y (w y) = _
    by_cases hy : E.sine y = -1
    · rw [IsSmooth.turn, turnField_apply, hy, neg_one_smul]
      have h2 : w y = toLp 2 (0, (w y).snd) := ofLp_injective 2 (Prod.ext (hw y) rfl)
      rw [h2, quarterTurn_apply]
      exact ofLp_injective 2 (Prod.ext (by simp [turnPair]) rfl)
    · rw [hw₀ y hy, map_zero, map_zero]
  rw [D.isComplexField.term_coe, sections_sectionEquiv h1]
  exact fieldTerm_coe fun _ => rfl

/-- Gauge transformations commute with the turn of the fields. -/
private theorem fieldTerm_turn_comp_turnValues (u : D.turns) :
    D.fieldTerm h.turn ∘L turnValues u = turnValues u ∘L D.fieldTerm h.turn := by
  refine ext_sectionEquiv fun v => ?_
  let v' : FrameFields D.isLocalFrameOn SpinorPair :=
    .mk _ (fun y => h.turn y (v y)) ((contMDiff_turnField _ _ _).clm_apply v.contMDiff)
  have h1 : D.fieldTerm h.turn (D.sectionEquiv v) =
    (D.sectionEquiv v' : Completion (SmoothSection D.pairs)) := fieldTerm_coe fun _ => rfl
  obtain ⟨w, hw, h2⟩ := exists_turnValues_eq u v
  obtain ⟨w', hw', h3⟩ := exists_turnValues_eq u v'
  have h4 : D.fieldTerm h.turn (D.sectionEquiv w) =
      (D.sectionEquiv w' : Completion (SmoothSection D.pairs)) := by
    refine fieldTerm_coe fun y => ?_
    rw [h3, h2, IsSmooth.turn, turnField_apply]
    refine ofLp_injective 2 (Prod.ext rfl ((spinorSMul_smul _ _ _ _).trans ?_))
    exact congrArg (E.sine y • ·) (mul_imQ_spinorSMul _ _ _)
  exact (congrArg _ hw).trans (h4.trans (hw'.symm.trans (congrArg _ h1.symm)))

/-- Where a gauge transformation is not one, both structures agree. -/
private theorem fieldTerm_turn_comp_sub (hu : ∀ y, E.sine y ≠ -1 → u.1 y = 1) :
    D.fieldTerm h.turn ∘L (turnValues u - .id ℝ _) =
      D.isComplexField.term ∘L (turnValues u - .id ℝ _) := by
  refine ext_sectionEquiv fun v => ?_
  obtain ⟨w, hw, h1, h2⟩ := exists_sub_eq u v
  exact (congrArg _ hw).trans ((fieldTerm_turn_eq h h1 fun y hy => h2 y (hu y hy)).trans
    (congrArg _ hw.symm))

end Turn

namespace AreSides

variable {Z : StripSize g} {B : Bool → Matrix (Fin g) (Fin g) ℝ} {E : ExchangeSide D.Slice g}
  {E' : ExchangeSide D'.Slice g} (h : AreSides D D' Z B E E') {u : D.turns}
  (hu : ∀ y, E.sine y ≠ -1 → u.1 y = 1)
include hu

/-- The fields in the cores do not see a gauge transformation which is one there. -/
private theorem coreTerm_comp_sub : h.areCores.coreTerm ∘L (turnValues u - .id ℝ _) = 0 := by
  refine ext_sectionEquiv fun v => ?_
  obtain ⟨w, hw, -, h1⟩ := exists_sub_eq u v
  have h2 : h.areCores.coreTerm (D.sectionEquiv w) =
      (D'.sectionEquiv 0 : Completion (SmoothSection D'.pairs)) := by
    refine h.areCores.coreTerm_coe (fun k p hp => ?_) fun _ _ => rfl
    rw [Finset.smul_sum]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    by_cases hB : (Matrix.blockDiagonal fun s => (B s)ᵀ) k i = 0
    · rw [hB, zero_smul, smul_zero]
    have h3 := h.areCores.apply_eq hB (h.areCores.source_eq k i ▸ hp)
    by_cases h4 : E.cosine (E.handle i.1 i.2 p) = 0
    · rw [h3, h4, zero_smul]
    · have h5 : E.sine (E.handle i.1 i.2 p) ≠ -1 := fun h5 => h4 <| by
        have h6 := h.isSmooth.sq_add_sq (E.handle i.1 i.2 p)
        rw [h5] at h6
        nlinarith
      rw [h1 _ (hu _ h5), smul_zero, smul_zero]
  refine (congrArg _ hw).trans (h2.trans ?_)
  rw [map_zero]
  rfl

/-- **The exchange is the official complex structure** where a gauge transformation is not one. -/
theorem actsAs : ActsAs (H₁ := IntervalFunctions g Z.α Z.β)
    (H' := WithLp 2 (IntervalFunctions g Z.α Z.β × Completion (SmoothSection D'.pairs)))
      h.exchange D.isComplexField.term (turnValues u) :=
  actsAs_copiesExchange (completionCongr (D.turnSection u)) (fun _ => rfl)
    (fieldTerm_turn_comp_sub h.isSmooth hu) (fieldTerm_turn_comp_turnValues h.isSmooth u)
    (term_comp_turnValues u) (h.coreTerm_comp_sub hu)

end AreSides

end ExchangeSide

end SeibergWitten.VortexSurface
