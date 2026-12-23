/-
The derivatives of the flow on the blow-up in Coulomb gauge have formal adjoints.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombSymmetry
import Canon.Lemmas.MonopoleFloer.BlownUp.PairField

/-!
# The adjoint of the linearised flow on the blow-up, in every order

The terms of order zero of the flow on the blow-up are those of the gradient, with the spinor part
divided by the factor of the spinor, and multiples of the spinor.  So their derivatives have formal
adjoints in every order from the second on, which depend smoothly on the triple, also on the
boundary.

## Main results

* `MonopoleFloer.exists_dividedField`: the terms of order zero with the spinor part divided.
* `MonopoleFloer.IsCoulombFlow.exists_eqOn_radialField`: the flow in terms of them.
* `MonopoleFloer.IsCoulombFlow.exists_formalAdjoint`: **the formal adjoints** in every order.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (inclusion_pow_embed_self)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul)
open SemilinearFlow (IsFormalAdjoint radialField)
open FurtherProofs.MonopoleKnot

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The terms of degree two at the multiples of the spinor. -/
theorem quadraticTerm_smul (w : Extended Y) (t : ℝ) :
    quadraticTerm e.isFrame u (w.1, (w.2.1, t • w.2.2)) =
      (t ^ 2 • (quadraticTerm e.isFrame u w).1, t • (quadraticTerm e.isFrame u w).2) := by
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
  · simp [quadraticTerm, quadraticPart]
    ring
  · simp [quadraticTerm, quadraticPart, spinorSMul, Finset.smul_sum, smul_comm t]

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The triple with a multiple of the spinor. -/
theorem symm_sub_add_smul {v w : FrameFields e.isFrame SpinorPair}
    (hw : ⇑w = extendedSection (0, 0, (extendedSection.symm ⇑v).2.2)) (t : ℝ) :
    extendedSection.symm ⇑(v - w + t • w) = ((extendedSection.symm ⇑v).1,
      ((extendedSection.symm ⇑v).2.1, t • (extendedSection.symm ⇑v).2.2)) := by
  rw [FrameFields.coe_add, FrameFields.coe_sub, FrameFields.coe_smul, map_add, map_sub,
    map_smul, hw, LinearEquiv.symm_apply_apply]
  exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))

/-- A field which is divided by the factor `t`, at a point of the segment. -/
private theorem eq_of_smul_eq {V H : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H]
    [NormedSpace ℝ H] (f : V →ₗ[ℝ] H) {F a : ℝ → H} {K Z W : ℝ → V} {Q w : V} {t₀ : ℝ}
    (ha : Continuous a) (h1 : ∀ t, F t = f (K t - Z t) + a t ∧ t • a t = f (Z t))
    (h2 : ∀ t, Z t = t • Q + W t)
    (hk : ∀ k : ℝ → H, Continuous k → (∀ t, t • k t = f (W t)) → k t₀ = f w) :
    F t₀ = f (K t₀ - Z t₀ + (w + Q)) := by
  have h3 := hk (fun t => a t - f Q) (ha.sub continuous_const) fun t => by
    rw [smul_sub, (h1 t).2, h2, map_add, map_smul, add_sub_cancel_left]
  rw [(h1 t₀).1, map_add, map_add, ← h3, sub_add_cancel]

section Division

variable (hJ : ∀ v : FrameFields e.isFrame SpinorPair, ∃ w : FrameFields e.isFrame SpinorPair,
    ⇑w = extendedSection (0, orbitDirection e.isFrame u (extendedSection.symm ⇑v).2 1) ∧
      ∀ n, J (hT.embed n v) = hT.embed n w) (hJJ : ∀ x y, ⟪J x, y⟫ = -⟪x, J y⟫)
  (hJ3 : ∀ x, J (J (J x)) = -J x)
  {q : Field Y → Field Y} (hq : IsTame e.isFrame u q) {n : ℕ} (hn2 : 2 ≤ n)

include hu hu0 hJ hJJ hJ3 hq hn2

omit hu hu0 hJ3 hq hn2 [T2Space Y] [ConnectedSpace Y] in
/-- The projection to the spinors is symmetric in every order. -/
theorem isFormalAdjoint_phase (n : ℕ) :
    IsFormalAdjoint (hT.inclusion ^ n) (-(J ∘L J)) (-(J ∘L J)) := fun x y => by
  have h1 (x) : (hT.inclusion ^ n) ((-(J ∘L J)) x) = -J (J ((hT.inclusion ^ n) x)) := by
    simp only [neg_apply, map_neg, ContinuousLinearMap.comp_apply, phase_inclusion_pow hJ]
  rw [h1, h1, inner_neg_left, inner_neg_right, hJJ, hJJ, neg_neg]

omit hu hu0 hJ hJJ hq hn2 [T2Space Y] [ConnectedSpace Y] in
/-- The projection to the spinors is idempotent. -/
theorem phase_idem (x : Completion (FrameFields e.isFrame SpinorPair)) :
    (-(J ∘L J)) ((-(J ∘L J)) x) = (-(J ∘L J)) x := by simp [hJ3]

omit hu hu0 hJ hJJ hq hn2 [T2Space Y] [ConnectedSpace Y] in
/-- The spinors which are not zero. -/
theorem inclusion_pow_phase_ne_zero (n : ℕ) {x : Completion (FrameFields e.isFrame SpinorPair)}
    (hx : J x ≠ 0) : (hT.inclusion ^ n) ((-(J ∘L J)) x) ≠ 0 := by
  have h1 : (-(J ∘L J)) x ≠ 0 := fun h0 => hx (by
    have h2 : J (J x) = 0 := neg_eq_zero.1 h0
    rw [← neg_eq_zero, ← hJ3, h2, map_zero])
  exact (map_ne_zero_iff _ (hT.injective_inclusion_pow n)).2 h1

/-- **The terms of order zero with the spinor part divided** by the factor `t` of the spinor, in
every order from the second on.  At a smooth triple they are those of the gradient at the multiples
of the spinor up to the division. -/
theorem exists_dividedField :
    ∃ (F : Completion (FrameFields e.isFrame SpinorPair) × ℝ →
        Completion (FrameFields e.isFrame SpinorPair))
      (A : Completion (FrameFields e.isFrame SpinorPair) × ℝ →
        Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
          Completion (FrameFields e.isFrame SpinorPair)), ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ A ∧
      (∀ x t, IsFormalAdjoint (hT.inclusion ^ n)
        (fderiv ℝ F (x, t) ∘L ContinuousLinearMap.inl ℝ _ ℝ) (A (x, t))) ∧
      ∀ v : FrameFields e.isFrame SpinorPair, ∃ K Z : ℝ → FrameFields e.isFrame SpinorPair,
        (∀ t, ⇑(K t) = extendedSection (0, gradient e.isFrame u (fun _ => 0) 0 +
          (t ^ 2 • (quadraticTerm e.isFrame u (extendedSection.symm ⇑v)).1,
            t • (quadraticTerm e.isFrame u (extendedSection.symm ⇑v)).2) +
              q ((extendedSection.symm ⇑v).2.1, t • (extendedSection.symm ⇑v).2.2))) ∧
        (∀ t, ⇑(Z t) = extendedSection (0, 0,
          t • (quadraticTerm e.isFrame u (extendedSection.symm ⇑v)).2 +
            (q ((extendedSection.symm ⇑v).2.1, t • (extendedSection.symm ⇑v).2.2)).2)) ∧
        ∀ t, F (hT.embed n v, t) = hT.embed n (K t - Z t) + (-(J ∘L J)) (F (hT.embed n v, t)) ∧
          t • (-(J ∘L J)) (F (hT.embed n v, t)) = hT.embed n (Z t) := by
  have hE := exists_pairField hu hu0 hJ hJJ hq hn2
  obtain ⟨E, E', hE, hE', hEE, hEv⟩ := hE
  choose K hK hEK using hEv
  let Z (v : FrameFields e.isFrame SpinorPair) : FrameFields e.isFrame SpinorPair :=
    .mk e.isFrame _ (contMDiff_extendedSection (w := (0, 0, (extendedSection.symm ⇑v).2.2))
      ⟨contMDiff_const, contMDiff_const, (isSmoothExtended_symm v.contMDiff).2.2⟩)
  have hSv (v : FrameFields e.isFrame SpinorPair) :
      (-(J ∘L J)) (hT.embed n v) = hT.embed n (Z v) :=
    (congrArg (-·) (phase_phase hu0 hJ rfl n)).trans (neg_neg _)
  have hK2 (v : FrameFields e.isFrame SpinorPair) (t : ℝ) :
      ⇑(K (v - Z v + t • Z v)) = extendedSection (0, gradient e.isFrame u (fun _ => 0) 0 +
        (t ^ 2 • (quadraticTerm e.isFrame u (extendedSection.symm ⇑v)).1,
          t • (quadraticTerm e.isFrame u (extendedSection.symm ⇑v)).2) +
            q ((extendedSection.symm ⇑v).2.1, t • (extendedSection.symm ⇑v).2.2)) := by
    rw [hK, symm_sub_add_smul rfl, quadraticTerm_smul]
  have hg : (gradient e.isFrame u (fun _ => 0) 0).2 = 0 := funext fun y => by
    have h1 := diracOperator_smul (he := e.isFrame) (u := u) (0 : Y → Fin 3 → ℝ) 0
      (φ := 0) contMDiff_const y
    rw [zero_smul, zero_smul] at h1
    exact (add_zero _).trans h1
  have hZK (v : FrameFields e.isFrame SpinorPair) (t : ℝ) :
      ⇑(Z (K (v - Z v + t • Z v))) = extendedSection (0, 0,
        t • (quadraticTerm e.isFrame u (extendedSection.symm ⇑v)).2 +
          (q ((extendedSection.symm ⇑v).2.1, t • (extendedSection.symm ⇑v).2.2)).2) := by
    refine congrArg (fun f => extendedSection (0, 0, f)) ?_
    rw [hK2, LinearEquiv.symm_apply_apply]
    exact congrArg (· + _) ((congrArg (· + _) hg).trans (zero_add _))
  have hz (v : FrameFields e.isFrame SpinorPair) : Z (K (v - Z v)) = 0 := by
    have h1 : v - Z v = v - Z v + (0 : ℝ) • Z v := by rw [zero_smul, add_zero]
    have h2 : (q ((extendedSection.symm ⇑v).2.1,
        (0 : ℝ) • (extendedSection.symm ⇑v).2.2)).2 = 0 := by
      rw [zero_smul]
      exact apply_snd_eq_zero hq hu0 hn (isSmoothExtended_symm v.contMDiff).2.1
    rw [h1]
    refine FrameFields.ext' ((hZK v 0).trans ?_)
    rw [h2, zero_smul, add_zero]
    exact map_zero extendedSection
  have hF := SemilinearFlow.exists_divided_embed hT (isFormalAdjoint_phase hJ hJJ n)
    (phase_idem hJ3) hE hE' hEE hSv hEK hz
  obtain ⟨F, A, hF, hA, hFA, hFv⟩ := hF
  exact ⟨F, A, hF, hA, hFA, fun v => ⟨_, _, hK2 v, hZK v, hFv v⟩⟩

omit [ConnectedSpace Y] hJ hJJ hJ3 hn2 in
/-- The divided field at the factor of a point of the blow-up. -/
theorem exists_dividedField_eq {F : Completion (FrameFields e.isFrame SpinorPair) × ℝ →
      Completion (FrameFields e.isFrame SpinorPair)} (hF : Continuous F)
    {v : FrameFields e.isFrame SpinorPair} {K Z : ℝ → FrameFields e.isFrame SpinorPair}
    (hK : ∀ t, ⇑(K t) = extendedSection (0, gradient e.isFrame u (fun _ => 0) 0 +
      (t ^ 2 • (quadraticTerm e.isFrame u (extendedSection.symm ⇑v)).1,
        t • (quadraticTerm e.isFrame u (extendedSection.symm ⇑v)).2) +
          q ((extendedSection.symm ⇑v).2.1, t • (extendedSection.symm ⇑v).2.2)))
    (hZ : ∀ t, ⇑(Z t) = extendedSection (0, 0,
      t • (quadraticTerm e.isFrame u (extendedSection.symm ⇑v)).2 +
        (q ((extendedSection.symm ⇑v).2.1, t • (extendedSection.symm ⇑v).2.2)).2))
    (hKZ : ∀ t, F (hT.embed n v, t) =
        hT.embed n (K t - Z t) + (-(J ∘L J)) (F (hT.embed n v, t)) ∧
      t • (-(J ∘L J)) (F (hT.embed n v, t)) = hT.embed n (Z t))
    (hv : (extendedSection.symm ⇑v).2.2 ≠ 0) {c : BlownUp Y}
    (hc : c = pairPoint e.toFun (extendedSection.symm ⇑v).2) :
    ∃ w : FrameFields e.isFrame SpinorPair, ⇑w = extendedSection
      (0, gradient e.isFrame u (fun _ => 0) 0 + ((1 - (1 + c.radius)⁻¹) ^ 2 •
        (quadraticTerm e.isFrame u (extendedSection.symm ⇑v)).1,
          (quadraticTerm e.isFrame u (extendedSection.symm ⇑v)).2) +
            ((q c.blowDown).1, (1 + c.radius) • blownPerturbation q c)) ∧
      F (hT.embed n v, 1 - (1 + c.radius)⁻¹) = hT.embed n w := by
  have hx : IsSmoothField (extendedSection.symm ⇑v).2 := (isSmoothExtended_symm v.contMDiff).2
  have hb := exists_blownPerturbation_section (isJetScale_freeOperator hu hu0 hn hT) hq.smooth hx
    hv hc
  obtain ⟨w, hw, hb, hk⟩ := hb
  have hW (t : ℝ) : IsSmoothField (q ((extendedSection.symm ⇑v).2.1,
      t • (extendedSection.symm ⇑v).2.2)) :=
    isSmoothField_apply hq.smooth ⟨hx.1, (t • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hx.2⟩
  let W (t : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_extendedSection
    (w := (0, 0, (q ((extendedSection.symm ⇑v).2.1, t • (extendedSection.symm ⇑v).2.2)).2))
      ⟨contMDiff_const, contMDiff_const, (hW t).2⟩)
  let Q : FrameFields e.isFrame SpinorPair := Z 1 - W 1
  have hQ : ⇑Q = extendedSection
      (0, 0, (quadraticTerm e.isFrame u (extendedSection.symm ⇑v)).2) := by
    rw [FrameFields.coe_sub, hZ, FrameFields.coe_mk, ← map_sub]
    exact congrArg extendedSection (Prod.ext (sub_zero _) (Prod.ext (sub_zero _)
      ((add_sub_cancel_right _ _).trans (one_smul ℝ _))))
  have hZW (t : ℝ) : Z t = t • Q + W t := FrameFields.ext' (by
    rw [hZ, FrameFields.coe_add, FrameFields.coe_smul, hQ, FrameFields.coe_mk, ← map_smul,
      ← map_add]
    exact congrArg extendedSection (Prod.ext (by simp) (Prod.ext (by simp) rfl)))
  refine ⟨K (1 - (1 + c.radius)⁻¹) - Z (1 - (1 + c.radius)⁻¹) + (w + Q), ?_,
    eq_of_smul_eq (hT.embed n) ((-(J ∘L J)).continuous.comp
      (hF.comp (Continuous.prodMk_right _))) hKZ hZW fun k hk0 hk1 => hk n k hk0 fun t v' hv' => ?_⟩
  · rw [FrameFields.coe_add, FrameFields.coe_sub, FrameFields.coe_add, hK, hZ, hw, hQ, ← map_sub,
      ← map_add, ← map_add, hb]
    have h1 (a b c d f : Y → ℍ[ℝ]) : a + b + c - (b + c) + (d + f) = a + f + d := by abel
    exact congrArg extendedSection (Prod.ext (by simp) (Prod.ext (by simp) (h1 _ _ _ _ _)))
  · rw [hk1, show v' = W t from FrameFields.ext' hv']

end Division

section Value

variable {s : ℝ} {p : Field Y → Field Y} {v w w₁ z k : FrameFields e.isFrame SpinorPair}

omit [T2Space Y] [ConnectedSpace Y] in
/-- The rate at the point of a triple, as a scalar product of sections. -/
private theorem rate_eq_inner (hz : ⇑z = extendedSection (0, 0, (extendedSection.symm ⇑v).2.2))
    {c : BlownUp Y} (hc : c = pairPoint e.toFun (extendedSection.symm ⇑v).2)
    (hw : ⇑w = extendedSection
      (0, gradient e.isFrame u (fun _ => 0) 0 + ((1 - (1 + c.radius)⁻¹) ^ 2 •
        (quadraticTerm e.isFrame u (extendedSection.symm ⇑v)).1,
          (quadraticTerm e.isFrame u (extendedSection.symm ⇑v)).2) +
            ((p c.blowDown).1, (1 + c.radius) • blownPerturbation p c)))
    {ν : ℝ} (hν0 : ν ≠ 0) (hν : (blowUp e.toFun (extendedSection.symm ⇑v).2).radius = ν) :
    rate e.isFrame u p c = ν⁻¹ ^ 2 * (⟪z, w⟫ - ⟪z, freeOperator hn v⟫) := by
  have hx : IsSmoothField (extendedSection.symm ⇑v).2 := (isSmoothExtended_symm v.contMDiff).2
  have h1 : ⇑(freeOperator hn v) =
    -extendedSection (pairHessian e.isFrame u (fun _ => 0) 0 (extendedSection.symm ⇑v)) := rfl
  have h2 := fieldDerivative_gradient_zero (he := e.isFrame) (u := u) hx
  have h4 : 1 + c.radius = ν := by simp [hc, pairPoint, hν]
  have h5 : c.spinor = ν⁻¹ • (extendedSection.symm ⇑v).2.2 := by rw [hc, ← hν]; rfl
  have h6 : ∀ y, ⟪(extendedSection.symm ⇑v).2.2 y, spinorSMul (direction e.isFrame u y) Complex.I
      ((extendedSection.symm ⇑v).2.2 y)⟫ = 0 := fun y => by
    simp [spinorSMul, Quaternion.inner_def, SeibergWitten.imQ_re, SeibergWitten.imQ_imI,
      SeibergWitten.imQ_imJ, SeibergWitten.imQ_imK]
    ring
  rw [← inner_sub_right, FrameFields.inner_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h7 := diracOperator_smul (he := e.isFrame) (u := u) (extendedSection.symm ⇑v).2.1 ν⁻¹ hx.2 y
  have h8 := diracOperator_smul (he := e.isFrame) (u := u) (0 : Y → Fin 3 → ℝ) 0 hx.2 y
  rw [zero_smul, zero_smul] at h8
  rw [FrameFields.coe_sub, h1, hw, hz, sub_neg_eq_add, ← map_add]
  beta_reduce
  rw [inner_extendedSection]
  have h9 : c.form = (extendedSection.symm ⇑v).2.1 := by rw [hc]; rfl
  have h10 : spinorSMul (direction e.isFrame u y) Complex.I 0 = 0 := zero_mul _
  simp only [pairHessian, h2, spinorGradient, h4, h5, h7, h9, gradient, orbitDirection,
    quadraticTerm]
  simp [inner_add_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h6, h8, h10]
  field_simp
  ring

omit [T2Space Y] [ConnectedSpace Y] in
/-- What the vector field in Coulomb gauge adds to the free operator, in terms of the divided field
`w`, the spinor `z` and the unit function `k`. -/
theorem add_freeOperator_eq
    (hz : ⇑z = extendedSection (0, 0, (extendedSection.symm ⇑v).2.2))
    (hk : ⇑k = extendedSection (1, 0)) {c : BlownUp Y}
    (hc : c = pairPoint e.toFun (extendedSection.symm ⇑v).2)
    (hw : ⇑w = extendedSection
      (0, gradient e.isFrame u (fun _ => 0) 0 + ((1 - (1 + c.radius)⁻¹) ^ 2 •
        (quadraticTerm e.isFrame u (extendedSection.symm ⇑v)).1,
          (quadraticTerm e.isFrame u (extendedSection.symm ⇑v)).2) +
            ((p c.blowDown).1, (1 + c.radius) • blownPerturbation p c)))
    (hw₁ : ⇑w₁ = extendedSection (coulombField e.isFrame u s p (extendedSection.symm ⇑v)))
    {ν : ℝ} (hν0 : ν ≠ 0) (hν : (blowUp e.toFun (extendedSection.symm ⇑v).2).radius = ν) :
    w₁ + freeOperator hn v = ⟪k, v⟫ • k + w + ((s * (1 - ν⁻¹) - 1) * (ν⁻¹ ^ 2 *
      (⟪z, w⟫ - ⟪z, freeOperator hn v⟫)) + (1 - s) * (1 - ν⁻¹)) • z := by
  have hx : IsSmoothField (extendedSection.symm ⇑v).2 := (isSmoothExtended_symm v.contMDiff).2
  have hvx : ⇑v = extendedSection ((extendedSection.symm ⇑v).1, (extendedSection.symm ⇑v).2) :=
    (extendedSection.apply_symm_apply _).symm
  have hΛ := rate_eq_inner (hn := hn) hz hc hw hν0 hν
  rw [hc] at hΛ
  have h1 := extendedSection_coulombField hn hvx hx s p hν0 hν hΛ
  have h2 : ⟪k, v⟫ = ∫ z, (extendedSection.symm ⇑v).1 z ∂frameVolume e.toFun := by
    rw [FrameFields.inner_def]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    beta_reduce
    rw [hvx, hk, inner_extendedSection]
    simp
  refine FrameFields.ext' ?_
  rw [FrameFields.coe_add, hw₁]
  refine h1.trans ?_
  have h3 : (ν - 1) / ν = 1 - ν⁻¹ := by rw [sub_div, div_self hν0, one_div]
  have h4 : 1 + c.radius = ν := by simp [hc, pairPoint, hν]
  rw [FrameFields.coe_add, FrameFields.coe_add, FrameFields.coe_smul, FrameFields.coe_smul, hk, hw,
    hz, h2, h3, ← hc, h4]
  refine congrArg₂ (· + ·) ?_ (congrArg (· • _) (by ring))
  rw [← map_smul, ← map_add, ← map_add, ← map_add]
  refine congrArg extendedSection (Prod.ext (by ext; simp) (Prod.ext ?_ ?_))
  · simp [quadraticTerm]
  · simp [quadraticTerm]

end Value

variable {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s : ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N)
  (hq : ∀ ε, IsTame e.isFrame u (q ε)) (ε : P)

include hu hu0 h hq

/-- **The flow on the blow-up** in terms of a field with the spinor part divided. -/
theorem IsCoulombFlow.exists_eqOn_radialField (n : ℕ) :
    ∃ (C : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
        Completion (FrameFields e.isFrame SpinorPair))
      (F : Completion (FrameFields e.isFrame SpinorPair) × ℝ →
        Completion (FrameFields e.isFrame SpinorPair))
      (A : Completion (FrameFields e.isFrame SpinorPair) × ℝ →
        Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
          Completion (FrameFields e.isFrame SpinorPair)),
      IsFormalAdjoint (hT.inclusion ^ (n + 2)) C C ∧ ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ A ∧
      (∀ x t, IsFormalAdjoint (hT.inclusion ^ (n + 2))
        (fderiv ℝ F (x, t) ∘L ContinuousLinearMap.inl ℝ _ ℝ) (A (x, t))) ∧
      EqOn (N n ε) (radialField (hT.inclusion ^ (n + 2)) (-(J ∘L J))
        ((hT.inclusion ^ (n + 1)) ∘L hT.baseMap) C F s) {x | J x ≠ 0} := by
  have hJ := h.isCircleAction_phase hu0
  have hF := exists_dividedField hu hu0 h.exists_phase hJ.inner_left hJ.apply_apply_apply (hq ε)
    (Nat.le_add_left 2 n)
  obtain ⟨F, A, hF, hA, hFA, hFv⟩ := hF
  let k : FrameFields e.isFrame SpinorPair := .mk e.isFrame (extendedSection (1, 0))
    (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const, contMDiff_const⟩)
  refine ⟨_, F, A, .smulRight (hT.inclusion ^ (n + 2)) (hT.embed (n + 2) k) (hT.embed (n + 2) k),
    hF, hA, hFA, h.eqOn (m := n + 2) (h.continuousOn n ε)
      ((SemilinearFlow.continuousOn_radialField hF.continuous s).mono fun x hx =>
        inclusion_pow_phase_ne_zero hJ.apply_apply_apply (n + 2) hx) fun v hv => ?_⟩
  have hv1 := h.exists_value ε v hv
  have hv2 := hFv v
  obtain ⟨w₁, hw₁, hN⟩ := hv1
  obtain ⟨K, Z, hK, hZ, hKZ⟩ := hv2
  have hv3 := exists_dividedField_eq hu hu0 (hq ε) hF.continuous hK hZ hKZ hv rfl
  obtain ⟨w, hw, hFw⟩ := hv3
  let z : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_extendedSection
    (w := (0, 0, (extendedSection.symm ⇑v).2.2))
      ⟨contMDiff_const, contMDiff_const, (isSmoothExtended_symm v.contMDiff).2.2⟩)
  have hz : (-(J ∘L J)) (hT.embed (n + 2) v) = hT.embed (n + 2) z :=
    (congrArg (-·) (phase_phase hu0 h.exists_phase rfl (n + 2))).trans (neg_neg _)
  have hν : (blowUp e.toFun (extendedSection.symm ⇑v).2).radius = ‖z‖ := by
    rw [← Real.sqrt_sq (norm_nonneg z), ← real_inner_self_eq_norm_sq, FrameFields.inner_def]
    refine congrArg _ (integral_congr_ae (ae_of_all _ fun y => ?_))
    simp only [z, FrameFields.coe_mk, inner_extendedSection]
    simp
  have hν0 : ‖z‖ ≠ 0 := by
    rw [← hν]
    exact (Real.sqrt_pos.2 (integral_norm_sq_pos e.isFrame
      (isSmoothExtended_symm v.contMDiff).2.2.continuous hv)).ne'
  have hr : 1 + (pairPoint e.toFun (extendedSection.symm ⇑v).2).radius = ‖z‖ := by
    rw [← hν]
    exact add_sub_cancel _ _
  refine (hN n).trans ((congrArg (hT.embed (n + 2))
    (add_freeOperator_eq rfl rfl rfl hw hw₁ hν0 hν)).trans
      (SemilinearFlow.radialField_embed hT hz rfl (by rw [← hr]; exact hFw) s).symm)

/-- **The derivatives of the flow on the blow-up have formal adjoints** in every order, which depend
smoothly on the triple. -/
theorem IsCoulombFlow.exists_formalAdjoint (n : ℕ) :
    ∃ G : Completion (FrameFields e.isFrame SpinorPair) ×
        Completion (FrameFields e.isFrame SpinorPair) →
          Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
            Completion (FrameFields e.isFrame SpinorPair),
      ContDiffOn ℝ ∞ G ({x | J x ≠ 0} ×ˢ univ) ∧
      ∀ v : FrameFields e.isFrame SpinorPair, J (hT.embed (n + 2) v) ≠ 0 →
        IsFormalAdjoint (hT.inclusion ^ (n + 2)) (fderiv ℝ (N n ε) (hT.embed (n + 2) v))
          (G (hT.embed (n + 2) v, hT.embed (n + 2 + 1) v)) := by
  have hJ := h.isCircleAction_phase hu0
  have hN := h.exists_eqOn_radialField hu hu0 hq ε n
  obtain ⟨C, F, A, hC, hF, hA, hFA, hN⟩ := hN
  let Z (v : FrameFields e.isFrame SpinorPair) : FrameFields e.isFrame SpinorPair :=
    .mk e.isFrame _ (contMDiff_extendedSection (w := (0, 0, (extendedSection.symm ⇑v).2.2))
      ⟨contMDiff_const, contMDiff_const, (isSmoothExtended_symm v.contMDiff).2.2⟩)
  have hZ (m : ℕ) (v : FrameFields e.isFrame SpinorPair) :
      (-(J ∘L J)) (hT.embed m v) = hT.embed m (Z v) :=
    (congrArg (-·) (phase_phase hu0 h.exists_phase rfl m)).trans (neg_neg _)
  have hS := isFormalAdjoint_phase h.exists_phase hJ.inner_left (n + 2)
  have hSS := phase_idem hJ.apply_apply_apply
  have hG := SemilinearFlow.exists_formalAdjoint_embed hT hZ hS hSS hC hF hA hFA s
  obtain ⟨G, hG, hGA⟩ := hG
  refine ⟨G, hG.mono (prod_mono_left fun x hx =>
    inclusion_pow_phase_ne_zero hJ.apply_apply_apply (n + 2) hx), fun v hv => ?_⟩
  have hU : IsOpen {x | J x ≠ 0} := isOpen_ne_fun J.continuous continuous_const
  rw [(hN.eventuallyEq_of_mem (hU.mem_nhds hv)).fderiv_eq]
  exact hGA v (inclusion_pow_phase_ne_zero hJ.apply_apply_apply (n + 2) hv)

end MonopoleFloer
