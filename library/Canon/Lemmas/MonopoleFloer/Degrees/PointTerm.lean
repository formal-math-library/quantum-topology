/-
The terms of order zero of the points of the blow-up on the completion.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.EndGap
import Canon.Lemmas.MonopoleFloer.BlownUp.PointOperator
import Canon.Lemmas.MonopoleFloer.Degrees.NearbyTerms
import Canon.Lemmas.MonopoleFloer.Push.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.GapPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.ZeroTame

/-!
# Terms of points

On sections the operator that orients a point of the blow-up is a term of order zero minus the free
operator.  The term extends to a bounded operator on the completion.  It depends continuously on the
point.  If the point is critical and not degenerate there is no imaginary eigenvalue.

## Main definition

* `MonopoleFloer.IsPointTerm hn q c B`: the bounded operator `B` is the term of the point `c`.

## Main results

* `MonopoleFloer.exists_isPointTerm`: the terms exist.
* `MonopoleFloer.tendsto_of_isPointTerm`: they depend continuously on the point.
* `MonopoleFloer.IsPointTerm.hasGap`: there are no imaginary eigenvalues.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold Filter FurtherProofs.MonopoleKnot Module UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.InstantonKnot (HasGap)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- The bounded operator `B` is the *term of the point* `c` of the blow-up: with the free operator
`T`, the operator of `c` on sections is `B - T`, and the adjoint of `B` acts on sections as well. -/
def IsPointTerm (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (q : Field Y → Field Y)
    (c : BlownUp Y)
    (B : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)) :
    Prop :=
  ∃ Q Q' : End ℝ (FrameFields he SpinorPair), (∀ v : FrameFields he SpinorPair, B v = Q v) ∧
    (∀ v : FrameFields he SpinorPair, ContinuousLinearMap.adjoint B v = Q' v) ∧
    ∀ v : FrameFields he SpinorPair, extendedSection (extendedHessian he u q c
      (extendedSection.symm ⇑v)) = ⇑(Q v - freeOperator hn v)

/-- Points which tend to a point, as a family of points. -/
theorem exists_isTendingFamily [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
    (hT : SolvableOperator (freeOperator (he := e.isFrame) hn)) {c : BlownUp Y}
    (hc : IsConfiguration e.toFun c) {x : ℕ → BlownUp Y}
    (hx : ∀ᶠ n in atTop, IsConfiguration e.toFun (x n)) (h : TendsToPair e.toFun x c) :
    ∃ (δ : Option ℕ → BlownUp Y) (hδ : ∀ i, IsConfiguration e.toFun (δ i)), δ none = c ∧
      (∀ᶠ n in atTop, δ (some n) = x n) ∧
        (IsTendingFamily hT (map some atTop) none fun i => pairSection e.isFrame (hδ i).1) ∧
          Tendsto (fun i => (δ i).radius) (map some atTop) (𝓝 (δ none).radius) := by
  classical
  let δ : Option ℕ → BlownUp Y := fun i =>
    i.elim c fun n => if IsConfiguration e.toFun (x n) then x n else c
  have hδ : ∀ i, IsConfiguration e.toFun (δ i) := by
    rintro (_ | n)
    · exact hc
    · change IsConfiguration e.toFun (if _ then _ else _)
      split_ifs with h
      exacts [h, hc]
  have hδx : ∀ᶠ n in atTop, δ (some n) = x n := hx.mono fun n hn => if_pos hn
  refine ⟨δ, hδ, rfl, hδx, fun m => ?_, tendsto_map'_iff.2
    (h.tendsto_radius.congr' (hδx.mono fun n hn => (congrArg BlownUp.radius hn).symm))⟩
  obtain ⟨C, -, hC⟩ := exists_norm_embed_pairSection_le (isJetScale_freeOperator hu hu0 hn hT) m
  have h1 := (h.tendsto_fieldNorm m).const_mul C
  rw [mul_zero] at h1
  refine tendsto_map'_iff.2 (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero'
    (.of_forall fun _ => norm_nonneg _) (hδx.mono fun n hn' => ?_) h1))
  have hd : IsSmoothField ((δ (some n)).form - c.form, (δ (some n)).spinor - c.spinor) :=
    ⟨(hδ (some n)).1.1.sub hc.1.1, (hδ (some n)).1.2.sub hc.1.2⟩
  refine le_trans (le_of_eq ?_) ((hC _ hd).trans_eq (by rw [hn']))
  rw [Function.comp_apply, ← map_sub]
  exact congrArg (fun v => ‖hT.embed m v‖) (FrameFields.ext' ((map_sub extendedSection
    (0, (δ (some n)).form, (δ (some n)).spinor) (0, c.form, c.spinor)).symm.trans
      (congrArg extendedSection (Prod.ext (sub_zero _) rfl))))

section Families

variable [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {ι : Type*} {l : Filter ι} {z : ι}
  {δ : ι → BlownUp Y} (hδ : ∀ i, IsConfiguration e.toFun (δ i))
  (hp : IsTendingFamily hT l z fun i => pairSection e.isFrame (hδ i).1)
  (hρ : Tendsto (fun i => (δ i).radius) l (𝓝 (δ z).radius))

include hu hu0 hp

/-- The spinors of points whose pairs tend to a pair. -/
theorem isTendingFamily_spinorField :
    IsTendingFamily hT l z fun i => spinorField e (hδ i).1.2 := by
  obtain ⟨_, h1, -⟩ := fieldMul_mem_adjointableTerms (isJetScale_freeOperator hu hu0 hn hT)
    (contMDiff_const (c := sectionSpinor))
  convert hp.map fun n => ⟨n, (h1 n).1⟩ using 2 with i
  exact FrameFields.ext' (spinorPart_eq (w := (0, (δ i).form, (δ i).spinor)) rfl).symm

include hρ in
/-- The pairs below points which tend to a point. -/
theorem isTendingFamily_blowDown :
    IsTendingFamily hT l z fun i => pairSection e.isFrame (isSmoothField_blowDown (hδ i).1) := by
  convert hp.add ((isTendingFamily_spinorField hu hu0 hδ hp).smul
    (hρ.sub_const 1)) using 2 with i
  refine FrameFields.ext' ?_
  rw [FrameFields.coe_add, FrameFields.coe_smul]
  simp only [pairSection, spinorField, tripleField, FrameFields.coe_mk, ← map_smul, ← map_add]
  refine congrArg extendedSection (Prod.ext (by simp) (Prod.ext (by simp [BlownUp.blowDown]) ?_))
  simp only [BlownUp.blowDown, Prod.snd_add, Prod.smul_snd]
  module

omit hp in
/-- Stretchings along the spinors. -/
private theorem stretch_mem_tendingTerms {f : ι → FrameFields e.isFrame SpinorPair} {r : ι → ℝ}
    (hf : IsTendingFamily hT l z f) (hr : Tendsto r l (𝓝 (r z))) :
    (fun i => stretch e (f i) (r i)) ∈ tendingTerms hT l z := by
  have h1 := const_mem_tendingTerms (l := l) (z := z) (fieldMul_mem_adjointableTerms
    (isJetScale_freeOperator hu hu0 hn hT) (contMDiff_const (c := sectionSpinor)))
  exact add_mem (add_mem (one_mem _) (smul_mem_tendingTerms (hr.sub_const 1) h1))
    (smul_mem_tendingTerms (hr.const_sub 1) (smulRight_mem_tendingTerms hf hf))

variable [ConnectedSpace Y]

/-- The terms of rank one. -/
private theorem orbitTerm_mem_tendingTerms :
    (fun i => orbitTerm hn (hδ i)) ∈ tendingTerms hT l z := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨J, ⟨_, hJ, -⟩, -, -, hI⟩ := exists_extendedI_eq hu hu0 hn hT
  have hi (i : ι) := contMDiff_spinorSMul (he := e.isFrame) (u := u) hn
    (contMDiff_const (c := Complex.I)) (hδ i).1.2
  have h1 : IsTendingFamily hT l z fun i => spinorField e (hi i) := by
    convert (isTendingFamily_spinorField hu hu0 hδ hp).map fun n => ⟨n, (hJ n).1⟩ using 2 with i
    refine FrameFields.ext' ((congrArg extendedSection ?_).trans
      (hI (0, 0, (δ i).spinor) (spinorField e (hδ i).1.2) rfl))
    refine Prod.ext (by ext; simp [extendedI]) (Prod.ext ?_ rfl)
    ext y k
    fin_cases k <;> simp [extendedI]
  refine smulRight_mem_tendingTerms h1 ?_
  have hE : (fun _ => 1 - fieldMul e (contMDiff_const (c := pairValue))) ∈ tendingTerms hT l z :=
    const_mem_tendingTerms (sub_mem (one_mem _) (fieldMul_mem_adjointableTerms h contMDiff_const))
  have h3 := (h1.apply (comp_mem_tendingTerms (isSmoothTerm_pairTerm hu hu0 hn
    (isTame_zero_of_frame hu hu0) hT) hp)).add ((h1.map fun n => ⟨n + 1,
      hT.isScaleBounded_self n⟩).smul (s := fun _ => -1) tendsto_const_nhds)
  convert h3.apply hE using 2 with i
  have h2 : pairTerm hn isSmoothMap_zero (pairSection e.isFrame (hδ i).1) (spinorField e (hi i)) +
      (-1 : ℝ) • freeOperator hn (spinorField e (hi i)) =
        sliceOperator hn isSmoothMap_zero (hδ i).1 (spinorField e (hi i)) := by
    rw [← neg_inj, ← LinearMap.neg_apply, ← freeOperator_sub_pairTerm, LinearMap.sub_apply]
    module
  rw [h2]
  refine FrameFields.ext' ?_
  rw [LinearMap.sub_apply, FrameFields.coe_sub, fieldMul_pairValue (coe_sliceOperator _ _ _ _),
    Module.End.one_apply, coe_sliceOperator, ← map_sub]
  refine congrArg extendedSection (Prod.ext ?_ ?_)
  · funext y
    have h4 : extendedSection.symm ⇑(spinorField e (hi i)) = (0, 0, fun y =>
        spinorSMul (direction e.isFrame u y) Complex.I ((δ i).spinor y)) :=
      extendedSection.symm_apply_apply _
    rw [h4]
    simp [pairHessian, orbitAdjoint, frameDeriv, SeibergWitten.norm_spinorSMul
      (SeibergWitten.direction_sq_add_sq_add_sq e.isFrame u (hu0 y))]
    exact Finset.sum_eq_zero fun _ _ => add_zero (0 : ℝ)
  · simp

variable (hq : IsTame e.isFrame u q)
  {M : FrameFields e.isFrame SpinorPair → End ℝ (FrameFields e.isFrame SpinorPair)}
  {N N' : FrameFields e.isFrame SpinorPair → FrameFields e.isFrame SpinorPair →
    End ℝ (FrameFields e.isFrame SpinorPair)}
  (hM : IsMeanTerm hT (spinorPart e) (sectionMap hq.isSmoothMap) M N N')

include hρ hM

/-- The spinor parts of the gradients. -/
private theorem isTendingFamily_spinorOperator : IsTendingFamily hT l z fun i =>
    spinorOperator hn M (hδ i).1 (spinorField e (hδ i).1.2) := by
  have hf := isTendingFamily_spinorField hu hu0 hδ hp
  have hx := isTendingFamily_blowDown hu hu0 hδ hp hρ
  have hP : (fun _ => spinorPart e) ∈ tendingTerms hT l z := const_mem_tendingTerms
    (fieldMul_mem_adjointableTerms (isJetScale_freeOperator hu hu0 hn hT) contMDiff_const)
  have hTf := hf.map fun n => ⟨n + 1, hT.isScaleBounded_self n⟩
  have hK := add_mem (comp_mem_tendingTerms
    (isSmoothTerm_pairTerm hu hu0 hn (isTame_zero_of_frame hu hu0) hT) hx)
      (comp_mem_tendingTerms ⟨hM.isSymmetric, fun n hn => (hM.exists_lift n hn).imp fun _ h =>
        ⟨h.1, h.2.1⟩⟩ hx)
  convert IsTendingFamily.apply ((hf.apply hK).add (hTf.smul (s := fun _ => -1)
    tendsto_const_nhds)) hP using 2 with i
  have h2 : sliceOperator hn isSmoothMap_zero (isSmoothField_blowDown (hδ i).1) =
      pairTerm hn isSmoothMap_zero (pairSection e.isFrame (isSmoothField_blowDown (hδ i).1)) -
        freeOperator hn := by
    rw [← neg_inj, neg_sub, freeOperator_sub_pairTerm]
  rw [spinorOperator, h2, Module.End.mul_apply]
  congr 1
  simp only [Pi.add_apply, LinearMap.add_apply, LinearMap.sub_apply]
  module

/-- **The terms of order zero in the operators** of points which tend to a point. -/
theorem blownTerm_mem_tendingTerms :
    (fun i => blownTerm hn hq.isSmoothMap (hδ i) M N) ∈ tendingTerms hT l z := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  have hf := isTendingFamily_spinorField hu hu0 hδ hp
  have hx := isTendingFamily_blowDown hu hu0 hδ hp hρ
  have hg := isTendingFamily_spinorOperator hu hu0 hδ hp hρ hq hM
  have hP : (fun _ => spinorPart e) ∈ tendingTerms hT l z :=
    const_mem_tendingTerms (fieldMul_mem_adjointableTerms h contMDiff_const)
  have hE : (fun _ => fieldMul e (contMDiff_const (c := pairValue))) ∈ tendingTerms hT l z :=
    const_mem_tendingTerms (fieldMul_mem_adjointableTerms h contMDiff_const)
  have hPT := const_mem_tendingTerms (l := l) (z := z)
    (sectionSpinor_mul_sub_mem_adjointableTerms (e := e) hu hu0 hn hT)
  have hTf := hf.map fun n => ⟨n + 1, hT.isScaleBounded_self n⟩
  have hS := stretch_mem_tendingTerms hu hu0 hf hρ
  have hM' : IsSmoothTerm hT M := ⟨hM.isSymmetric, fun n hn => (hM.exists_lift n hn).imp fun _ h =>
    ⟨h.1, h.2.1⟩⟩
  have hD := add_mem (add_mem (comp_mem_tendingTerms
    (isSmoothTerm_pairTerm hu hu0 hn (isTame_zero_of_frame hu hu0) hT) hp)
      (mul_mem (hM.mem_tendingTerms hx hf) (mul_mem hE hS)))
        (mul_mem (comp_mem_tendingTerms hM' hx) hP)
  have hΛ := hf.inner hg
  have hQ := smulRight_mem_tendingTerms hf hf
  have hr := hρ.sub_const 1
  have h1 := sub_mem (tendingTerms hT l z).one_mem hP
  exact add_mem (add_mem (add_mem (add_mem (mul_mem h1 (add_mem (mul_mem
    (comp_mem_tendingTerms (isSmoothTerm_pairTerm hu hu0 hn hq hT) hx) hS)
      (orbitTerm_mem_tendingTerms hu hu0 hδ hp))) (smul_mem_tendingTerms hr (mul_mem h1
        (add_mem hPT (smulRight_mem_tendingTerms hf hTf))))) (mul_mem hP hD))
          (smul_mem_tendingTerms hΛ (sub_mem hQ hP))) (smul_mem_tendingTerms hr
            (sub_mem (sub_mem (add_mem (smulRight_mem_tendingTerms hg hf) (mul_mem hQ hD))
              (smulRight_mem_tendingTerms hTf hf)) (smul_mem_tendingTerms (hΛ.add hΛ) hQ)))

include hq hu hu0 hp hρ in
omit hM in
/-- The terms of points which tend to a point tend to a term. -/
private theorem exists_tendsto_isPointTerm :
    ∃ B : ι → Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair),
      Tendsto B l (𝓝 (B z)) ∧ ∀ i, IsPointTerm hn q (δ i) (B i) := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨M, N, N', hM⟩ := exists_isMeanTerm h (hasSmoothCore_freeOperator hu hu0 hn hT) hq
  obtain ⟨B, K', hB, hv⟩ := exists_tendsto_extension
    (blownTerm_mem_tendingTerms hu hu0 hδ hp hρ hq hM)
  refine ⟨B, hB, fun i => ⟨_, K' i, (hv i).1, (hv i).2, fun v => ?_⟩⟩
  rw [extendedSection_extendedHessian_eq hn (hδ i) hu hu0 h hq hM
    (extendedSection.apply_symm_apply _), blownOperator_eq _ _ _ _ hT.isSymmetric]
  rfl

end Families

section Points

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)} {q : Field Y → Field Y}
  {c : BlownUp Y}
  {B B' : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}

/-- The term of a point is unique. -/
theorem IsPointTerm.eq (h : IsPointTerm hn q c B) (h' : IsPointTerm hn q c B') : B = B' := by
  obtain ⟨Q, -, hQ, -, hv⟩ := h
  obtain ⟨Q', -, hQ', -, hv'⟩ := h'
  refine ContinuousLinearMap.ext fun v => ?_
  induction v using Completion.induction_on with
  | hp => exact isClosed_eq B.continuous B'.continuous
  | ih v =>
    rw [hQ, hQ', sub_left_injective (DFunLike.coe_injective ((hv v).symm.trans (hv' v)))]

variable [T2Space Y] [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

variable (hn) in
/-- **The terms of points** exist. -/
theorem exists_isPointTerm (hc : IsConfiguration e c) : ∃ B, IsPointTerm hn q c B := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  obtain ⟨B, -, hB⟩ := exists_tendsto_isPointTerm (ι := Unit) (l := ⊥) (z := ())
    (hT := solvableOperator_freeOperator hu hu0 hn) hu hu0 (fun _ => hc) (fun _ => tendsto_bot)
      tendsto_bot hq
  exact ⟨B (), hB ()⟩

/-- **The terms depend continuously on the point.** -/
theorem tendsto_of_isPointTerm (hc : IsConfiguration e c) {x : ℕ → BlownUp Y}
    (hx : ∀ᶠ n in atTop, IsConfiguration e (x n)) (h : TendsToPair e x c)
    {b : ℕ → Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
    (hb : ∀ᶠ n in atTop, IsPointTerm hn q (x n) (b n)) (hB : IsPointTerm hn q c B) :
    Tendsto b atTop (𝓝 B) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  obtain ⟨δ, hδ, rfl, hδx, hp, hρ⟩ :=
    exists_isTendingFamily hu hu0 (solvableOperator_freeOperator hu hu0 hn) hc hx h
  obtain ⟨b', hb', h'⟩ := exists_tendsto_isPointTerm hu hu0 hδ hp hρ hq
  rw [(h' none).eq hB] at hb'
  refine (tendsto_map'_iff.1 hb').congr' ?_
  filter_upwards [hδx, hb] with n h1 h2
  exact (h1 ▸ h' (some n)).eq h2

omit hq [ConnectedSpace Y] in
variable (hn) in
/-- The free operator is solvable, for any frame. -/
theorem solvable_freeOperator : SolvableOperator (freeOperator hn) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  exact solvableOperator_freeOperator hu hu0 hn

/-- **The term of a non-degenerate critical point** has no imaginary eigenvalue. -/
theorem IsPointTerm.hasGap (hB : IsPointTerm hn q c B) (hc : IsNondegenerate he u q c) :
    HasGap (freeOperator hn) 0 B := by
  obtain ⟨Q, Q', hQ, hQ', hv⟩ := hB
  refine ⟨Q, Q', hQ, hQ', fun m τ x y hm h => ?_⟩
  obtain rfl := abs_nonpos_iff.1 hm
  refine eq_zero_of_isWeakEigenvector (Q := Q) hu hu0 hq hc (fun v => ?_)
    (fun v w => ?_) h
  · rw [← hv]
    exact congrArg extendedSection (by simp [deformedHessian])
  · rw [← Completion.inner_coe, ← hQ, ← ContinuousLinearMap.adjoint_inner_right, hQ',
      Completion.inner_coe]

end Points

end MonopoleFloer
