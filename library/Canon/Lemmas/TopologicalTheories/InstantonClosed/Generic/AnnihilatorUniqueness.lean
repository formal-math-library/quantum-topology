/-
Annihilators along time dependent data vanish when their form vanishes at one time.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.AdjointUniqueness
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.HomotopyUniqueness

/-!
# Uniqueness for annihilators along time dependent data

Let `T` be the matrix of a moving frame and `v = det T • T⁻¹ c` the form of an annihilator, read
in the first frame.  In the pairing of the first frame the weak equation is `(R v)' = -K v` with
`R = Tᵀ T / det T` and `K` the linearised field of the first frame, which is symmetric.  So `v`
vanishes on every interval on which it vanishes at one time, by uniqueness with a moving metric,
and an annihilator of the range and of the coefficient directions of interpolating data vanishes
as soon as the connection is irreducible at one time of the interpolation.

* `FarTopology.InstantonClosed.path_eq_zero_of_orthogonal_forms_of_eq_zero`: a zero spreads.
* `FarTopology.InstantonClosed.homotopy_eq_zero_of_orthogonal_gradients`: the vanishing.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace Matrix
open Set MeasureTheory Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The covariant rotation is homogeneous. -/
theorem starCovCurl_smul_right (A : Form M) {b : Form M} (hb : IsConnection b) (r : ℝ) :
    starCovCurl e A (r • b) = r • starCovCurl e A b := by
  funext a x
  have hd : ∀ i j, e.deriv i (r • b j) x = r • e.deriv i (b j) x := fun i j =>
    e.deriv_const_smul i r (((hb j).1 x).mdifferentiableAt (by simp))
  simp only [starCovCurl, Pi.smul_apply, hd, Ring.lie_def, mul_smul_comm, smul_mul_assoc,
    smul_comm _ r, ← Finset.smul_sum, smul_add, smul_sub]

variable [T2Space M]

omit [T2Space M] in
/-- Square means of sums. -/
theorem l2Inner_add_self_le {y z : Form M} (hy : ∀ i, Continuous (y i))
    (hz : ∀ i, Continuous (z i)) :
    l2Inner e (y + z) (y + z) ≤ 2 * l2Inner e y y + 2 * l2Inner e z z := by
  have h := l2Inner_self_nonneg (e := e) ((1 : ℝ) • y + (-1 : ℝ) • z)
  have h' := l2Inner_add_smul_self e hy hz 1 1
  rw [l2Inner_add_smul_self e hy hz] at h
  rw [one_smul, one_smul] at h'
  linarith

section PathData

variable {F : ℝ → OrientedFrame o} (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  {G : ℝ → Form M → Form M}

include hF

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- The matrices back to the first frame vary smoothly. -/
theorem contMDiff_transition_path_inv (i j : Fin 3) :
    IsSmoothFamily fun s x => (F s).transition e x i j := by
  have hJp : ∀ s x, 0 < (e.transition (F s) x).det := fun s x => det_transition_pos e (F s) x
  have hadj : ∀ a b, IsSmoothFamily fun s x => (e.transition (F s) x).adjugate a b := fun a b => by
    simp only [Matrix.adjugate_fin_three]
    have h := hF
    fin_cases a <;> fin_cases b <;> simp <;>
      first
        | exact ((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))
        | exact (((h _ _).mul (h _ _)).neg).add ((h _ _).mul (h _ _))
  exact (((Cylinder.contMDiff_det_transition hF).inv₀ fun p => (hJp p.1 p.2).ne').mul
    (hadj i j)).congr fun p => by
      show (F p.1).transition e p.2 i j = _
      rw [← congrFun (inv_transition e (F p.1)) p.2]
      simp [Matrix.inv_def, Ring.inverse_eq_inv']

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- The weights `Tᵀ T / det T` of a path of frames vary smoothly. -/
theorem contMDiff_weight (i j : Fin 3) : IsSmoothFamily fun s x =>
    (((e.transition (F s) x).det)⁻¹ • ((e.transition (F s) x)ᵀ * e.transition (F s) x)) i j := by
  refine (((Cylinder.contMDiff_det_transition hF).inv₀ fun p =>
    (det_transition_pos e (F p.1) p.2).ne').mul (contMDiff_finsetSum (t := Finset.univ) fun k _ =>
      (hF k i).mul (hF k j))).congr fun p => ?_
  simp [Matrix.mul_apply]

omit [T2Space M] in
/-- **The weights of a bounded interval of times are uniformly positive.** -/
theorem exists_l2Inner_le_weight (a b : ℝ) : ∃ Λ > 0, ∀ s ∈ Icc a b, ∀ p : Form M,
    (∀ i, Continuous (p i)) → l2Inner e p p ≤ Λ * l2Inner e (matForm (fun x =>
      ((e.transition (F s) x).det)⁻¹ • ((e.transition (F s) x)ᵀ * e.transition (F s) x)) p) p := by
  obtain ⟨Λ, hΛ, h⟩ :=
    exists_l2Inner_le_pathMetric ⟨hF, contMDiff_transition_path_inv hF⟩ a b
  refine ⟨Λ, hΛ, fun s hs p hp => ?_⟩
  simpa only [cofactorField_symm_eq, smul_mul_assoc] using h s hs p hp

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The linearised operator on the lines `ψ · T b`. -/
theorem pathLinearization_line {A : ℝ → Form M}
    {D : ℝ → Form M → Form M} {s : ℝ} {b : Form M}
    (hD : ∀ a x, HasDerivAt (fun r : ℝ => G s (matForm ((F s).transition e) (A s) + r • b) a x)
      (D s b a x) 0)
    {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (hb : IsConnection b) (i : Fin 3) (x : M) :
    (pathLinearization e F G A (fun r => (0, matForm (e.transition (F r)) (ψ r • b))) s).2 i x =
      deriv ψ s • matForm (e.transition (F s)) b i x - ψ s • matForm (cofactorField e (F s))
        (starCovCurl e (matForm ((F s).transition e) (A s)) b + D s b) i x := by
  set B := matForm ((F s).transition e) (A s)
  have hAT : A s = matForm (e.transition (F s)) B := (matForm_transition_symm (F s) e (A s)).symm
  have hcurl : starCovCurl (F s) (A s) (matForm (e.transition (F s)) (ψ s • b)) =
      matForm (cofactorField e (F s)) (ψ s • starCovCurl e B b) := by
    rw [hAT, ← starCovCurl_smul_right B hb]
    exact starCovCurl_matForm_transition e (F s) B fun j => (hb.smul (ψ s) j).1
  have hgrad : deriv (fun r : ℝ =>
      pathGradient e F G s (A s + r • matForm (e.transition (F s)) (ψ s • b)) i x) 0 =
        ψ s • matForm (cofactorField e (F s)) (D s b) i x := by
    have h := ((HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun k _ =>
      (hD k x).const_smul (cofactorField e (F s) x i k))).scomp_of_eq
        (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const (ψ s)) (by simp)
    simp only [Function.comp_def, id_eq, one_mul] at h
    refine (h.congr_of_eventuallyEq (.of_forall fun r => ?_)).deriv
    have harg : matForm (fun x => (e.transition (F s) x)⁻¹)
        (A s + r • matForm (e.transition (F s)) (ψ s • b)) = B + (r * ψ s) • b := by
      have hadd : A s + r • matForm (e.transition (F s)) (ψ s • b) =
          matForm (e.transition (F s)) (B + (r * ψ s) • b) := by
        rw [hAT]
        funext j y
        simp only [matForm, Pi.add_apply, Pi.smul_apply, Finset.smul_sum, smul_add,
          Finset.sum_add_distrib, smul_smul]
        exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring_nf)
      rw [hadd, show (fun x => (e.transition (F s) x)⁻¹) = (F s).transition e from
        inv_transition e (F s)]
      exact matForm_transition_symm e (F s) _
    simp only [pathGradient, harg]
    rfl
  have hvel : deriv (fun r => matForm (e.transition (F r)) (ψ r • b) i x) s =
      ψ s • matForm (fun y => Matrix.of fun j k => deriv (fun r => e.transition (F r) y j k) s) b
        i x + deriv ψ s • matForm (e.transition (F s)) b i x := by
    refine (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun j _ =>
      ((contDiff_time (F := fun r y => e.transition (F r) y i j) (hF i j) x).differentiable
        (by simp) s).hasDerivAt.smul (((hψ s).hasDerivAt).smul_const (b j x))).deriv.trans ?_
    simp [matForm, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, mul_comm, add_comm]
  have hV : matForm (pathVelocity e F s) (matForm (e.transition (F s)) (ψ s • b)) =
      ψ s • matForm (fun y => Matrix.of fun j k => deriv (fun r => e.transition (F r) y j k) s)
        b := by
    rw [matForm_matForm]
    funext j y
    simp only [pathVelocity, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (det_transition_pos e (F s) y).ne'.isUnit, Matrix.mul_one,
      matForm, Pi.smul_apply, Finset.smul_sum, smul_comm (ψ s)]
  have hcd : covDeriv (F s) (A s) 0 i x = 0 := by
    simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
      Ring.lie_def]
    exact add_zero _
  show deriv (fun r => matForm (e.transition (F r)) (ψ r • b) i x) s -
    (covDeriv (F s) (A s) 0 i x +
      starCovCurl (F s) (A s) (matForm (e.transition (F s)) (ψ s • b)) i x +
      (deriv (fun r : ℝ =>
          pathGradient e F G s (A s + r • matForm (e.transition (F s)) (ψ s • b)) i x) 0 +
        matForm (pathVelocity e F s) (matForm (e.transition (F s)) (ψ s • b)) i x)) = _
  rw [hcd, hcurl, hgrad, hvel, hV]
  simp [matForm, Finset.smul_sum, Finset.sum_add_distrib, smul_comm (ψ s)]
  abel

variable {A : ℝ → Form M} (hAs : IsSmoothPath A) (hAc : ∀ t, IsConnection (A t))
  {c : PairPath M} (hc : c ∈ sections e) (hc0 : ∀ t x, (c t).1 x = 0)
  (horth : ∀ u ∈ sections e,
    ∫ t, ∫ x, pairInner (pathLinearization e F G A u t) (c t) x
      ∂Manifold.frameVolume e.toFun = 0)
  {D : ℝ → Form M → Form M}
  (hD : ∀ t b, IsConnection b → ∀ a x, HasDerivAt
    (fun r : ℝ => G t (matForm ((F t).transition e) (A t) + r • b) a x) (D t b a x) 0)
  (hDconn : ∀ t b, IsConnection b → IsConnection (D t b))
  (hDcont : ∀ b, IsConnection b → ∀ a, Continuous fun p : ℝ × M => D p.1 b a p.2)
  (hDsymm : ∀ t y z, IsConnection y → IsConnection z →
    l2Inner e (D t y) z = l2Inner e (D t z) y)

include hAs hAc hc hc0 horth hD hDconn hDcont hDsymm

/-- **The adjoint equation along time dependent data.**  The form of an annihilator, moved to the
first frame, solves `(Tᵀ c)' = -K (det T • T⁻¹ c)`. -/
theorem path_adjointEquation (t : ℝ) :
    formVelocity (fun s => matForm (fun x => (e.transition (F s) x)ᵀ) (c s).2) t =
      -(starCovCurl e (matForm ((F t).transition e) (A t))
          (matForm (fun x => (e.transition (F t) x).det • (F t).transition e x) (c t).2) +
        D t (matForm (fun x => (e.transition (F t) x).det • (F t).transition e x) (c t).2)) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hcc : ∀ {b : Form M}, IsConnection b → ∀ a, Continuous (b a) := fun hb a =>
    (hb a).1.continuous
  obtain ⟨-, hcb, hcre, -⟩ := hc
  set v : ℝ → Form M := fun s =>
    matForm (fun x => (e.transition (F s) x).det • (F s).transition e x) (c s).2
  have hv : IsSmoothPath v := fun i => contMDiff_finsetSum fun j _ =>
    ((Cylinder.contMDiff_det_transition hF).mul (contMDiff_transition_path_inv hF i j)).smul (hcb j)
  have hvc : ∀ s, IsConnection (v s) := fun s i => ⟨contMDiff_slice (hv i) s, fun x => by
    simp [v, matForm, Fin.sum_univ_three, (hcre s x).2]⟩
  set w : ℝ → Form M := fun s => matForm (fun x => (e.transition (F s) x)ᵀ) (c s).2
  have hw : IsSmoothPath w := fun i => contMDiff_finsetSum fun j _ => (hF j i).smul (hcb j)
  have hwc : ∀ s, IsConnection (w s) := fun s i => ⟨contMDiff_slice (hw i) s, fun x => by
    simp [w, matForm, Fin.sum_univ_three, (hcre s x).2]⟩
  set A₁ : ℝ → Form M := fun s => matForm ((F s).transition e) (A s)
  have hA₁ : IsSmoothPath A₁ := fun i => contMDiff_finsetSum fun j _ =>
    (contMDiff_transition_path_inv hF i j).smul (hAs j)
  have hA₁c : ∀ s, IsConnection (A₁ s) := fun s => isConnection_matForm _ _ (hAc s)
  set K : ℝ → Form M → Form M :=
    fun s b => starCovCurl e (A₁ s) b + D s b
  have hcurl : ∀ {b : Form M}, IsConnection b → ∀ s, IsConnection (starCovCurl e (A₁ s) b) :=
    fun {b} hb s => by
    have h2 := (isSmoothPair_extendedHessian (e := e) (hA₁c s)
      (u := ((0 : M → ℍ[ℝ]), b)) ⟨contMDiff_const, fun _ => by simp, hb⟩).2.2
    simpa [extendedHessian, covDeriv, deriv_zero_fun, Ring.lie_def] using h2
  have hK : ∀ {b}, IsConnection b → ∀ s, IsConnection (K s b) := fun hb s =>
    (hcurl hb s).add (hDconn s _ hb)
  refine formVelocity_eq_neg_of_forall_pairing (e := e) hw hwc hvc hK (fun {b} hb => ?_)
    (fun {b} hb s => ?_) isOpen_univ (fun ψ b hψ hψc _ hb => ?_) (mem_univ t)
  · have hbc : ∀ a, Continuous fun p : ℝ × M => b a p.2 := fun a =>
      (hb a).1.continuous.comp continuous_snd
    have hA0 : ∀ i, Continuous fun p : ℝ × M => A₁ p.1 i p.2 := fun i => (hA₁ i).continuous
    have hc1 : ∀ a, Continuous fun p : ℝ × M => starCovCurl e (A₁ p.1) b a p.2 := fun a => by
      have hd : ∀ i j, Continuous fun p : ℝ × M => e.deriv i (b j) p.2 := fun i j =>
        (e.contMDiff_deriv i (hb j).1).continuous.comp continuous_snd
      have hsc : ∀ i j k, Continuous fun p : ℝ × M =>
          Manifold.structureFunction e.isFrame i j k p.2 := fun i j k =>
        (Manifold.contMDiff_structureFunction e.isFrame i j k).continuous.comp continuous_snd
      simp only [starCovCurl, Ring.lie_def]
      exact ((((hd _ _).sub (hd _ _)).sub (continuous_finsetSum _ fun k _ =>
        (hsc _ _ k).smul (hbc k))).add (((hA0 _).mul (hbc _)).sub ((hbc _).mul (hA0 _)))).sub
          (((hA0 _).mul (hbc _)).sub ((hbc _).mul (hA0 _)))
    simpa [l2Inner] using continuous_parametric_integral_of_continuous
      (μ := Manifold.frameVolume e.toFun) (f := fun (s : ℝ) x => ∑ a, ⟪K s b a x, v s a x⟫)
      (continuous_finsetSum _ fun a _ => ((hc1 a).add
        (hDcont b hb a)).inner (hv a).continuous)
      (isCompact_univ (X := M))
  · have hG : ∀ {z}, IsConnection z → IsConnection (D s z) :=
      fun hz => hDconn s _ hz
    have h1 := l2Inner_add_smul_left e (hcc (hcurl hb s)) (hcc (hG hb)) (hcc (hvc s)) 1 1
    have h2 := l2Inner_add_smul_left e (hcc (hcurl (hvc s) s)) (hcc (hG (hvc s))) (hcc hb) 1 1
    rw [one_smul, one_smul] at h1 h2
    show l2Inner e (starCovCurl e (A₁ s) b + _) (v s) =
      l2Inner e b (starCovCurl e (A₁ s) (v s) + _)
    rw [l2Inner_comm e b, h1, h2, l2Inner_starCovCurl_comm e (hA₁c s) hb (hvc s),
      l2Inner_comm e b, hDsymm s b (v s) hb (hvc s)]
  obtain ⟨R₀, hR₀⟩ := hψc.isCompact.isBounded.exists_norm_le
  set u : PairPath M := fun s => (0, matForm (e.transition (F s)) (ψ s • b))
  have hu : u ∈ sections e := Cylinder.mem_sections_of_eq_zero (R := R₀)
    ⟨⟨contMDiff_const, fun i => contMDiff_finsetSum (t := Finset.univ) fun j _ =>
      (hF i j).smul
        (((hψ.contMDiff).comp contMDiff_fst).smul ((hb j).1.comp contMDiff_snd))⟩,
      fun s x => ⟨by simp [u], fun i => by
        simp [u, matForm, Fin.sum_univ_three, (hb 0).2 x, (hb 1).2 x, (hb 2).2 x]⟩⟩ fun s hs => by
      have h0 : ψ s = 0 := image_eq_zero_of_notMem_tsupport fun h => (hR₀ s h).not_gt hs
      exact Prod.ext rfl (funext fun i => funext fun x => by simp [u, matForm, h0])
  rw [← horth u hu]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  have hTb : ∀ i, Continuous (matForm (e.transition (F s)) b i) :=
    hcc (isConnection_matForm e (F s) hb)
  have hSb : ∀ i, Continuous (matForm (cofactorField e (F s)) (K s b) i) :=
    hcc (isConnection_matForm_cofactor e (F s) (hK hb s))
  have hcs : ∀ i, Continuous ((c s).2 i) := fun i =>
    (contMDiff_slice (F := fun r => (c r).2 i) (hcb i) s).continuous
  have hrhs : ∫ x, pairInner (pathLinearization e F G A u s) (c s) x
      ∂Manifold.frameVolume e.toFun =
      deriv ψ s * l2Inner e (matForm (e.transition (F s)) b) (c s).2 -
        ψ s * l2Inner e (matForm (cofactorField e (F s)) (K s b)) (c s).2 := by
    simp only [u, pairInner, hc0 s, inner_zero_right, zero_add,
      fun s i x => pathLinearization_line hF (hD s b hb) (hψ.differentiable (by simp)) hb i x,
      inner_sub_left,
      real_inner_smul_left, Finset.sum_sub_distrib, ← Finset.mul_sum, l2Inner]
    rw [integral_sub ((integrable_inner_forms e hTb hcs).const_mul _)
      ((integrable_inner_forms e hSb hcs).const_mul _), integral_const_mul, integral_const_mul]
  show deriv ψ s * l2Inner e b (w s) - ψ s * l2Inner e (K s b) (v s) = ∫ x, _ ∂_
  rw [hrhs]
  congr 2 <;> refine integral_congr_ae (ae_of_all _ fun x => ?_)
  · simp only [w, matForm, Matrix.transpose_apply, Fin.sum_univ_three, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right]
    ring
  · simp only [v, cofactorField, ← Matrix.transpose_nonsing_inv, matForm, Matrix.smul_apply,
      ← congrFun (inv_transition e (F s)) x, Matrix.transpose_apply,
      Fin.sum_univ_three,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
    ring

/-- **A zero of the form spreads** through a decaying section of forms orthogonal to the range
along a path of connections. -/
theorem path_eq_zero_of_orthogonal_forms_of_eq_zero
    (hDle : ∀ a b : ℝ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ y, IsConnection y →
      l2Inner e (D t y) (D t y) ≤ C * l2Inner e y y)
    {t₀ : ℝ} (h0 : (c t₀).2 = 0) : c = 0 := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hcc : ∀ {b : Form M}, IsConnection b → ∀ a, Continuous (b a) := fun hb a =>
    (hb a).1.continuous
  have heq := path_adjointEquation hF hAs hAc hc hc0 horth hD hDconn hDcont hDsymm
  obtain ⟨-, hcb, hcre, -⟩ := hc
  have hJp : ∀ s x, 0 < (e.transition (F s) x).det := fun s x => det_transition_pos e (F s) x
  have hTU : ∀ s x, e.transition (F s) x * (F s).transition e x = 1 := fun s x => by
    rw [← congrFun (inv_transition e (F s)) x]
    exact Matrix.mul_nonsing_inv _ (hJp s x).ne'.isUnit
  set v : ℝ → Form M := fun s =>
    matForm (fun x => (e.transition (F s) x).det • (F s).transition e x) (c s).2
  have hv : IsSmoothPath v := fun i => contMDiff_finsetSum fun j _ =>
    ((Cylinder.contMDiff_det_transition hF).mul (contMDiff_transition_path_inv hF i j)).smul (hcb j)
  have hvc : ∀ s, IsConnection (v s) := fun s i => ⟨contMDiff_slice (hv i) s, fun x => by
    simp [v, matForm, Fin.sum_univ_three, (hcre s x).2]⟩
  set A₁ : ℝ → Form M := fun s => matForm ((F s).transition e) (A s)
  have hA₁ : IsSmoothPath A₁ := fun i => contMDiff_finsetSum fun j _ =>
    (contMDiff_transition_path_inv hF i j).smul (hAs j)
  have hA₁c : ∀ s, IsConnection (A₁ s) := fun s => isConnection_matForm _ _ (hAc s)
  set R : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ := fun s x =>
    ((e.transition (F s) x).det)⁻¹ • ((e.transition (F s) x)ᵀ * e.transition (F s) x)
  have hR : ∀ i j, IsSmoothFamily fun s x => R s x i j := fun i j => contMDiff_weight hF i j
  have hRsymm : ∀ s x i j, R s x i j = R s x j i := fun s x i j => by
    simp [R, Matrix.mul_apply, mul_comm (e.transition (F s) x _ i)]
  have hwR : ∀ s, matForm (fun x => (e.transition (F s) x)ᵀ) (c s).2 =
      matForm (R s) (v s) := fun s => by
    simp only [v, matForm_matForm, R]
    congr 1
    funext x
    rw [smul_mul_smul_comm, inv_mul_cancel₀ (hJp s x).ne', one_smul, Matrix.mul_assoc, hTU,
      Matrix.mul_one]
  suffices hv0 : ∀ t, v t = 0 by
    funext t
    refine Prod.ext (funext (hc0 t)) ?_
    have h : matForm (fun x => ((e.transition (F t) x).det)⁻¹ • e.transition (F t) x) (v t) =
        (c t).2 := by
      simp only [v, matForm_matForm]
      rw [show (fun x => ((e.transition (F t) x).det)⁻¹ • e.transition (F t) x *
          ((e.transition (F t) x).det • (F t).transition e x)) = fun _ => 1 from funext fun x => by
        rw [smul_mul_smul_comm, inv_mul_cancel₀ (hJp t x).ne', one_smul, hTU], matForm_one]
    rw [← h, hv0 t]
    funext i x
    simp [matForm]
  intro t
  set a := min t₀ t
  set b := max t₀ t
  obtain ⟨Λ, hΛ, hpos⟩ := exists_l2Inner_le_weight hF a b
  obtain ⟨A₀, hA₀⟩ := exists_norm_le_of_isSmoothPath hA₁ a b
  set R' : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ :=
    fun s x => Matrix.of fun i j => deriv (fun r => R r x i j) s
  have hR' : ∀ i j, IsSmoothFamily fun s x => R' s x i j := fun i j =>
    contMDiff_timeDeriv (hR i j)
  choose D₁ hD₁ using fun i j => ((isCompact_Icc (a := a) (b := b)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn (hR' i j).continuous.continuousOn
  set N₁ := ∑ i, ∑ j, |D₁ i j|
  obtain ⟨C₂, hG⟩ := hDle a b
  refine eq_zero_of_moving_velocity_sub_le e (G := R) hR hRsymm hv hvc (-1) hΛ hpos
    (C := 4 * (256 * |A₀| ^ 2) + 4 * C₂ + 2 * (9 * N₁ ^ 2)) (fun s hs => ?_)
    (a := a) (b := b) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩ ?_
  swap
  · funext i x
    simp [v, matForm, h0]
  set br : Form M := fun i x =>
    ⁅A₁ s (i + 1) x, v s (i + 2) x⁆ - ⁅A₁ s (i + 2) x, v s (i + 1) x⁆
  have hDv := hDconn s _ (hvc s)
  have hwv : formVelocity (fun r => matForm (fun x => (e.transition (F r) x)ᵀ) (c r).2) s =
      matForm (R' s) (v s) + matForm (R s) (formVelocity v s) := by
    simp only [hwR]
    funext i x
    refine ((HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun j _ =>
      ((contDiff_time (hR i j) x).differentiable (by simp) s).hasDerivAt.smul
        (hasDerivAt_formVelocity hv s j x))).deriv.trans ?_
    simp only [matForm, R', Pi.add_apply, Matrix.of_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => add_comm _ _
  have hcc0 : starCovCurl e (A₁ s) (v s) = starCovCurl e 0 (v s) + br := by
    funext i x
    simp [starCovCurl, br, Ring.lie_def]
    abel
  have hf : matForm (R s) (formVelocity v s) - (-1 : ℝ) • starCovCurl e 0 (v s) =
      (-1 : ℝ) • (br + D s (v s) + matForm (R' s) (v s)) := by
    rw [eq_sub_of_add_eq' (hwv.symm.trans (heq s))]
    show -(starCovCurl e (A₁ s) (v s) + D s (v s)) - _ - _ = _
    rw [hcc0]
    module
  have hbrc : ∀ i, Continuous (br i) := fun i => by
    have hAc : ∀ j, Continuous (A₁ s j) := hcc (hA₁c s)
    have hvv : ∀ j, Continuous (v s j) := hcc (hvc s)
    simp only [br, Ring.lie_def]
    exact (((hAc _).mul (hvv _)).sub ((hvv _).mul (hAc _))).sub
      (((hAc _).mul (hvv _)).sub ((hvv _).mul (hAc _)))
  have hR'c : ∀ i, Continuous (matForm (R' s) (v s) i) := fun i =>
    continuous_finsetSum _ fun j _ =>
      ((contMDiff_slice (hR' i j) s).continuous).smul (hcc (hvc s) j)
  rw [hf, show ∀ y : Form M, l2Inner e ((-1 : ℝ) • y) ((-1 : ℝ) • y) = l2Inner e y y from
    fun y => by simp [l2Inner]]
  have hle : ∀ (C : ℝ) (z : Form M), (∀ i, Continuous (z i)) →
      (∀ i x, ‖z i x‖ ≤ C * ∑ j, ‖v s j x‖) →
        l2Inner e z z ≤ 9 * C ^ 2 * l2Inner e (v s) (v s) := fun C z hz h => by
    rw [l2Inner, l2Inner, ← integral_const_mul]
    refine integral_mono (integrable_inner_forms e hz hz)
      ((integrable_inner_forms e (hcc (hvc s)) (hcc (hvc s))).const_mul _) fun x => ?_
    simp only [real_inner_self_eq_norm_sq]
    have h1 : ∀ i, ‖z i x‖ ^ 2 ≤ C ^ 2 * (3 * ∑ j, ‖v s j x‖ ^ 2) := fun i => by
      refine (pow_le_pow_left₀ (norm_nonneg _) (h i x) 2).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3)))
        (f := fun j => ‖v s j x‖)
    refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
    simp [Finset.sum_const]
    ring
  have hble := hle (4 * |A₀|) br hbrc fun i x => by
    have hl : ∀ j k, ‖⁅A₁ s j x, v s k x⁆‖ ≤ 2 * |A₀| * ∑ j, ‖v s j x‖ := fun j k => by
      rw [Ring.lie_def]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      nlinarith [mul_le_mul ((hA₀ s hs j x).trans (le_abs_self A₀))
        (Finset.single_le_sum (f := fun j => ‖v s j x‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ k)) (norm_nonneg _) (abs_nonneg A₀)]
    refine (norm_sub_le _ _).trans ?_
    linarith [hl (i + 1) (i + 2), hl (i + 2) (i + 1)]
  have hGle := hG s hs (v s) (hvc s)
  have hRle := hle N₁ (matForm (R' s) (v s)) hR'c fun i x => by
    rw [Finset.mul_sum]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ((hD₁ i j (s, x) ⟨hs, trivial⟩).trans
      ((le_abs_self _).trans ?_)) (norm_nonneg _)
    exact (Finset.single_le_sum (f := fun j => |D₁ i j|) (fun k _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |D₁ i j|)
        (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))
  have hv0 := l2Inner_self_nonneg (e := e) (v s)
  have hA0 : 0 ≤ |A₀| ^ 2 * l2Inner e (v s) (v s) := mul_nonneg (sq_nonneg _) hv0
  have hadd₁ := l2Inner_add_self_le (e := e) hbrc (hcc hDv)
  have hadd₂ := l2Inner_add_self_le (e := e) (y := br + D s (v s))
    (fun i => (hbrc i).add (hcc hDv i)) hR'c
  linarith

omit hAs hAc hc0 in
/-- **A zero of an annihilator spreads.**  A decaying section orthogonal to the range along a
solution of time dependent data whose form vanishes at one time vanishes. -/
theorem path_eq_zero_of_orthogonal_of_eq_zero (hGd : Cylinder.HasChainRule e F G)
    (hGc : ∀ g ∈ gaugeGroup M, ∀ t B, IsConnection B →
      G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hleft : ∀ t ≤ -R₀, F t = F (-R₀)) (hright : ∀ t, R₀ ≤ t → F t = F R₀)
    {α β : Form M} (hA : IsPathSolution e F G α β A)
    (hDle : ∀ a b : ℝ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ y, IsConnection y →
      l2Inner e (D t y) (D t y) ≤ C * l2Inner e y y)
    {t₀ : ℝ} (h0 : (c t₀).2 = 0) : c = 0 :=
  path_eq_zero_of_orthogonal_forms_of_eq_zero hF hA.2.1 hA.1 hc
    (Cylinder.path_fst_eq_zero_of_orthogonal hF hGd hGc hR₀ hleft hright hA hc horth) horth hD
    hDconn hDcont hDsymm hDle h0

end PathData

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

/-- The extra coefficients of interpolating data at each time, as perturbations. -/
def coeffPath (t : ℝ) : P.Element :=
  ⟨H.coeff t, show Summable fun i => P.weight i * |H.coeff t i| by
    obtain ⟨K, hK⟩ := H.coeff_bound 0
    simpa using (hK t).1⟩

/-- The derivative at `B` of the gradient of interpolating data, in the first frame. -/
def baseGradientDeriv (t : ℝ) (B b : Form M) : Form M :=
  (1 - Real.smoothTransition t) • P.gradientDeriv π B b + Real.smoothTransition t •
    matForm (fun x => ((e.transition e' x).det)⁻¹ • (e.transition e' x)ᵀ)
      (P'.gradientDeriv π' (matForm (e.transition e') B) (matForm (e.transition e') b)) +
    P.gradientDeriv (coeffPath H t) B b

omit [T2Space M] [CompactSpace M] in
/-- The extra coefficients of interpolating data form a continuous path of perturbations. -/
theorem continuous_coeff_path : Continuous (coeffPath H) := by
  obtain ⟨K, hK⟩ := H.coeff_bound 1
  simp only [iteratedDeriv_one] at hK
  suffices h : ∀ s t, ‖coeffPath H s - coeffPath H t‖ ≤ (K.toNNReal : ℝ) * |s - t| from
    (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun s t => by
      simpa [dist_eq_norm, Real.dist_eq] using h s t).continuous
  intro s t
  show ∑' i, P.weight i * |(coeffPath H s - coeffPath H t).1 i| ≤ _
  simp only [show ∀ i, (coeffPath H s - coeffPath H t).1 i = H.coeff s i - H.coeff t i from fun i =>
    rfl]
  refine Real.tsum_le_of_sum_le (fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _))
    fun F => ?_
  set ε : ℕ → ℝ := fun i => Real.sign (H.coeff s i - H.coeff t i)
  set φ : ℝ → ℝ := fun r => ∑ i ∈ F, P.weight i * ε i * H.coeff r i
  have hφ : ∀ r, HasDerivAt φ (∑ i ∈ F, P.weight i * ε i * deriv (H.coeff · i) r) r := fun r =>
    HasDerivAt.fun_sum fun i _ =>
      (((H.smooth_coeff i).differentiable (by simp) r).hasDerivAt).const_mul _
  have hb : ∀ r, ‖∑ i ∈ F, P.weight i * ε i * deriv (H.coeff · i) r‖ ≤ (K.toNNReal : ℝ) :=
      fun r => by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
      ((((hK r).1.sum_le_tsum F fun i _ => mul_nonneg (P.weight_pos i).le (abs_nonneg _)).trans
        (hK r).2).trans (Real.le_coe_toNNReal K)))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (P.weight_pos i)]
    refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (P.weight_pos i).le ?_) (abs_nonneg _)
    rcases Real.sign_apply_eq (H.coeff s i - H.coeff t i) with h | h | h <;> simp [ε, h]
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hφ r).hasDerivWithinAt) (fun r _ => hb r) (mem_univ t) (mem_univ s)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h)
  simp only [φ, ε, ← Finset.sum_sub_distrib, ← mul_sub]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc]
  congr 1
  rcases lt_trichotomy (H.coeff s i - H.coeff t i) 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · rw [h]; simp
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

omit [T2Space M] in
/-- Moving a form to the first frame is adjoint to moving the other to the second. -/
theorem l2Inner_matForm_inv_det_transpose (e e' : OrientedFrame o) (y z : Form M) :
    l2Inner e (matForm (fun x => ((e.transition e' x).det)⁻¹ • (e.transition e' x)ᵀ) y) z =
      l2Inner e' y (matForm (e.transition e') z) := by
  simp only [l2Inner]
  rw [Manifold.integral_frameVolume_eq_integral_frameRatio_smul e.isFrame e'.isFrame]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Manifold.frameRatio, ← transition_eq_frameMatrix,
    abs_of_pos (det_transition_pos e e' x), matForm, Matrix.smul_apply, Matrix.transpose_apply,
    Fin.sum_univ_three, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, smul_eq_mul]
  ring

omit [T2Space M] in
/-- The derivative of the gradient of interpolating data in the first frame. -/
theorem hasDerivAt_baseGradient (t : ℝ) {B b : Form M} (hB : IsConnection B) (hb : IsConnection b)
    (a : Fin 3) (x : M) : HasDerivAt (fun r : ℝ => H.baseGradient t (B + r • b) a x)
      (baseGradientDeriv H t B b a x) 0 := by
  refine ((((hasDerivAt_gradient_zero P π hB hb a x).const_smul
    (1 - Real.smoothTransition t)).fun_add ((HasDerivAt.fun_sum
      (u := (Finset.univ : Finset (Fin 3))) fun l _ =>
        (hasDerivAt_gradient_zero P' π' (isConnection_matForm e e' hB)
          (isConnection_matForm e e' hb) l x).const_smul
            ((((e.transition e' x).det)⁻¹ • (e.transition e' x)ᵀ) a l)).const_smul
            (Real.smoothTransition t))).fun_add
              (hasDerivAt_gradient_zero P (coeffPath H t) hB hb a x)).congr_of_eventuallyEq
                (.of_forall fun r => ?_)
  have h3 : matForm (e.transition e') (B + r • b) =
      matForm (e.transition e') B + r • matForm (e.transition e') b := by
    funext i y
    simp [matForm, Finset.sum_add_distrib, Finset.smul_sum, smul_comm r]
  simp only [Homotopy.baseGradient, h3]
  rfl

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- The matrices `det T⁻¹ • Tᵀ` of two frames are smooth. -/
theorem contMDiff_inv_det_transpose (e e' : OrientedFrame o) (i j : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      fun x => (((e.transition e' x).det)⁻¹ • (e.transition e' x)ᵀ) i j :=
  ((Manifold.contMDiff_det_frameMatrix e.isFrame e'.isFrame).inv₀ fun x =>
    (det_transition_pos e e' x).ne').mul (contMDiff_transition e e' j i)

omit [T2Space M] in
/-- The second part of the derivative of the gradient is a connection form. -/
theorem isConnection_matForm_inv_det_gradientDeriv {B b : Form M} (hB : IsConnection B)
    (hb : IsConnection b) :
    IsConnection (matForm (fun x => ((e.transition e' x).det)⁻¹ • (e.transition e' x)ᵀ)
      (P'.gradientDeriv π' (matForm (e.transition e') B) (matForm (e.transition e') b))) :=
  fun i => by
  have h := isConnection_gradientDeriv P' π' (isConnection_matForm e e' hB)
    (isConnection_matForm e e' hb)
  exact ⟨contMDiff_finsetSum fun j _ => (contMDiff_inv_det_transpose e e' i j).smul (h j).1,
    fun x => by simp [matForm, Fin.sum_univ_three, (h 0).2 x, (h 1).2 x, (h 2).2 x]⟩

omit [T2Space M] in
/-- The derivative of the gradient of interpolating data is a connection form. -/
theorem isConnection_baseGradientDeriv {t : ℝ} {B b : Form M} (hB : IsConnection B)
    (hb : IsConnection b) : IsConnection (baseGradientDeriv H t B b) :=
  (((isConnection_gradientDeriv P π hB hb).smul _).add
    ((isConnection_matForm_inv_det_gradientDeriv (e := e) hB hb).smul _)).add
      (isConnection_gradientDeriv P (coeffPath H t) hB hb)

omit [T2Space M] in
/-- **The derivative of the gradient of interpolating data is symmetric.** -/
theorem l2Inner_baseGradientDeriv_comm {t : ℝ} {B y z : Form M} (hB : IsConnection B)
    (hy : IsConnection y) (hz : IsConnection z) :
    l2Inner e (baseGradientDeriv H t B y) z = l2Inner e (baseGradientDeriv H t B z) y := by
  have hcc : ∀ {b : Form M}, IsConnection b → ∀ a, Continuous (b a) := fun hb a =>
    (hb a).1.continuous
  have hsplit : ∀ {b z : Form M}, IsConnection b → IsConnection z →
      l2Inner e (baseGradientDeriv H t B b) z =
        (1 - Real.smoothTransition t) * l2Inner e (P.gradientDeriv π B b) z +
          Real.smoothTransition t * l2Inner e' (P'.gradientDeriv π'
            (matForm (e.transition e') B) (matForm (e.transition e') b))
            (matForm (e.transition e') z) +
          l2Inner e (P.gradientDeriv (coeffPath H t) B b) z := fun {b z} hb hz => by
    have h1 := isConnection_gradientDeriv P π hB hb
    have h2 := isConnection_matForm_inv_det_gradientDeriv (e := e) (P' := P') (π' := π') hB hb
    rw [← l2Inner_matForm_inv_det_transpose e e', ← l2Inner_add_smul_left e (hcc h1) (hcc h2)
      (hcc hz)]
    have h := l2Inner_add_smul_left e (hcc ((h1.smul (1 - Real.smoothTransition t)).add
      (h2.smul (Real.smoothTransition t))))
      (hcc (isConnection_gradientDeriv P (coeffPath H t) hB hb)) (hcc hz) 1 1
    simpa [baseGradientDeriv] using h
  rw [hsplit hy hz, hsplit hz hy, l2Inner_gradientDeriv_comm P π hB hy hz,
    l2Inner_gradientDeriv_comm P (coeffPath H t) hB hy hz,
    l2Inner_gradientDeriv_comm P' π' (isConnection_matForm e e' hB)
      (isConnection_matForm e e' hy) (isConnection_matForm e e' hz)]

omit [T2Space M] in
/-- Along a path the derivative of the gradient of interpolating data applied to a fixed form is
jointly continuous. -/
theorem continuous_baseGradientDeriv {B : ℝ → Form M} (hB : IsSmoothPath B)
    (hB' : ∀ t, IsConnection (B t)) {b : Form M} (hb : IsConnection b) (a : Fin 3) :
    Continuous fun p : ℝ × M => baseGradientDeriv H p.1 (B p.1) b a p.2 :=
  ((((continuous_const.sub Real.smoothTransition.continuous).comp continuous_fst).smul
    (continuous_gradientDeriv_path P (σ := fun _ => π) continuous_const hB hB' hb a)).add
    ((Real.smoothTransition.continuous.comp continuous_fst).smul
      (continuous_finsetSum _ fun j _ =>
        ((contMDiff_inv_det_transpose e e' a j).continuous.comp continuous_snd).smul
          (continuous_gradientDeriv_path P' (σ := fun _ => π') continuous_const
            (isSmoothPath_matForm
              (fun i k => (contMDiff_transition e e' i k).comp contMDiff_snd) hB)
            (fun t => isConnection_matForm e e' (hB' t))
            (isConnection_matForm e e' hb) j)))).add
    (continuous_gradientDeriv_path P (continuous_coeff_path H) hB hB' hb a)

omit [T2Space M] in
/-- **The derivative of the gradient of interpolating data is bounded in square mean.** -/
theorem exists_l2_baseGradientDeriv_le : ∃ C : ℝ, ∀ t B b, IsConnection B → IsConnection b →
    l2Inner e (baseGradientDeriv H t B b) (baseGradientDeriv H t B b) ≤ C * l2Inner e b b := by
  have hcc : ∀ {b : Form M}, IsConnection b → ∀ a, Continuous (b a) := fun hb a =>
    (hb a).1.continuous
  obtain ⟨N₀, hN₀⟩ := H.coeff_bound 0
  simp only [iteratedDeriv_zero] at hN₀
  obtain ⟨K, -, hK⟩ := exists_l2_gradientDeriv_le P
  obtain ⟨K', -, hK'⟩ := exists_l2_gradientDeriv_le P'
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have := Manifold.isLocallyFiniteMeasure_frameVolume e'.isFrame
  obtain ⟨D₂, hD₂, hNb⟩ := exists_sum_norm_sq_matForm_le
    fun i j => (contMDiff_inv_det_transpose e e' i j).continuous
  obtain ⟨D₃, hD₃, hTb⟩ := exists_sum_norm_sq_matForm_le
    fun i j => (contMDiff_transition e e' i j).continuous
  obtain ⟨C₂, hC₂, hvol₂⟩ := exists_integral_frameVolume_le e' e
  obtain ⟨C₃, hC₃, hvol₃⟩ := exists_integral_frameVolume_le e e'
  refine ⟨4 * (K * P.norm π) ^ 2 + 4 * (D₂ * C₂ * ((K' * P'.norm π') ^ 2 * (C₃ * D₃))) +
    2 * (K * N₀) ^ 2, fun t B b hB hb => ?_⟩
  have hsm : ∀ (r : ℝ) (y : Form M), 0 ≤ r → r ≤ 1 →
      l2Inner e (r • y) (r • y) ≤ l2Inner e y y := fun r y hr hr1 => by
    simp only [l2Inner, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right,
      ← Finset.mul_sum, integral_const_mul, ← mul_assoc]
    exact mul_le_of_le_one_left (l2Inner_self_nonneg (e := e) y) (mul_le_one₀ hr1 hr hr1)
  have h₁ := hK π B b hB hb
  have h₃ := hK (coeffPath H t) B b hB hb
  have hn0 : 0 ≤ P.norm (coeffPath H t) :=
    tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have h₃' := h₃.trans (mul_le_mul_of_nonneg_right (b := (K * P.norm (coeffPath H t)) ^ 2)
    (c := (K * N₀) ^ 2) (by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn0 (hN₀ t).2 2) (sq_nonneg _))
    (integral_nonneg fun x => Finset.sum_nonneg fun a _ => sq_nonneg _))
  have hTv := isConnection_matForm e e' hb
  have hTB := isConnection_matForm e e' hB
  have hg := isConnection_gradientDeriv P' π' hTB hTv
  have hgN := isConnection_matForm_inv_det_gradientDeriv (e := e) (P' := P') (π' := π') hB hb
  have hsq : ∀ (f : OrientedFrame o) (y : Form M),
      ∫ x, ∑ a, ‖y a x‖ ^ 2 ∂Manifold.frameVolume f.toFun = l2Inner f y y := fun f y => by
    simp [l2Inner]
  have hint : ∀ (f : OrientedFrame o) [IsFiniteMeasureOnCompacts (Manifold.frameVolume f.toFun)]
      {y : Form M}, IsConnection y →
      Continuous (fun x => ∑ a, ‖y a x‖ ^ 2) ∧
        Integrable (fun x => ∑ a, ‖y a x‖ ^ 2) (Manifold.frameVolume f.toFun) := fun f _ y hy =>
    ⟨continuous_finsetSum _ fun a _ => (hy a).1.continuous.norm.pow 2,
      (continuous_finsetSum _ fun a _ =>
        (hy a).1.continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)⟩
  have h₂ : l2Inner e (matForm (fun x => ((e.transition e' x).det)⁻¹ • (e.transition e' x)ᵀ)
      (P'.gradientDeriv π' (matForm (e.transition e') B) (matForm (e.transition e') b)))
      (matForm (fun x => ((e.transition e' x).det)⁻¹ • (e.transition e' x)ᵀ)
      (P'.gradientDeriv π' (matForm (e.transition e') B) (matForm (e.transition e') b))) ≤
      D₂ * C₂ * l2Inner e' (P'.gradientDeriv π' (matForm (e.transition e') B)
        (matForm (e.transition e') b)) (P'.gradientDeriv π' (matForm (e.transition e') B)
        (matForm (e.transition e') b)) := by
    rw [← hsq, ← hsq, mul_assoc]
    refine ((integral_mono (hint e hgN).2 ((hint e hg).2.const_mul D₂) (hNb _)).trans_eq
      (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left ?_ hD₂)
    exact hvol₂ _ (hint e hg).1 fun x => Finset.sum_nonneg fun a _ => sq_nonneg _
  have h₂' := hK' π' _ _ hTB hTv
  have h₂'' : l2Inner e' (matForm (e.transition e') b) (matForm (e.transition e') b) ≤
      C₃ * D₃ * l2Inner e b b := by
    rw [← hsq, ← hsq, mul_assoc]
    refine (hvol₃ _ (hint e hTv).1 fun x => Finset.sum_nonneg fun a _ => sq_nonneg _).trans
      (mul_le_mul_of_nonneg_left ?_ hC₃)
    exact (integral_mono (hint e hTv).2 ((hint e hb).2.const_mul D₃) (hTb _)).trans_eq
      (integral_const_mul _ _)
  have hc1 := hcc ((isConnection_gradientDeriv P π hB hb).smul (1 - Real.smoothTransition t))
  have hc2 := hcc (hgN.smul (Real.smoothTransition t))
  have hadd₁ := l2Inner_add_self_le (e := e) hc1 hc2
  have hadd₂ := l2Inner_add_self_le (e := e)
    (y := (1 - Real.smoothTransition t) • P.gradientDeriv π B b + Real.smoothTransition t •
    matForm (fun x => ((e.transition e' x).det)⁻¹ • (e.transition e' x)ᵀ)
      (P'.gradientDeriv π' (matForm (e.transition e') B) (matForm (e.transition e') b)))
    (fun a => (hc1 a).add (hc2 a))
    (hcc (isConnection_gradientDeriv P (coeffPath H t) hB hb))
  have hs₁ := hsm _ (P.gradientDeriv π B b)
    (sub_nonneg.2 (Real.smoothTransition.le_one t))
    (by linarith [Real.smoothTransition.nonneg t])
  have hs₂ := hsm _ (matForm (fun x => ((e.transition e' x).det)⁻¹ • (e.transition e' x)ᵀ)
      (P'.gradientDeriv π' (matForm (e.transition e') B) (matForm (e.transition e') b)))
    (Real.smoothTransition.nonneg t) (Real.smoothTransition.le_one t)
  have h4 := mul_le_mul_of_nonneg_left h₂'' (sq_nonneg (K' * P'.norm π'))
  simp only [hsq] at h₁ h₃' h₂'
  have h5 := h₂.trans (mul_le_mul_of_nonneg_left (h₂'.trans h4) (by positivity))
  show l2Inner e (_ + _ + _) (_ + _ + _) ≤ _
  linarith

/-- **A zero of an annihilator spreads**, along interpolating data. -/
theorem homotopy_eq_zero_of_orthogonal_of_eq_zero {α β : Form M} {A : ℝ → Form M}
    (hA : H.IsFlowLine α β A) {c : PairPath M} (hc : c ∈ sections e)
    (horth : ∀ u ∈ sections e,
      ∫ t, ∫ x, pairInner (H.linearizedOperator A u t) (c t) x
        ∂Manifold.frameVolume e.toFun = 0) {t₀ : ℝ} (h0 : (c t₀).2 = 0) : c = 0 :=
  have hA₁c : ∀ s, IsConnection (matForm ((H.frame s).transition e) (A s)) := fun s =>
    isConnection_matForm _ _ (hA.1 s)
  path_eq_zero_of_orthogonal_of_eq_zero H.smooth_frame hc horth
    (D := fun t b => baseGradientDeriv H t (matForm ((H.frame t).transition e) (A t)) b)
    (fun t _ hb => hasDerivAt_baseGradient H t (hA₁c t) hb)
    (fun t _ hb => isConnection_baseGradientDeriv H (hA₁c t) hb)
    (fun _ hb => continuous_baseGradientDeriv H (isSmoothPath_components H hA.2.1) hA₁c hb)
    (fun t _ _ hy hz => l2Inner_baseGradientDeriv_comm H (hA₁c t) hy hz)
    (Cylinder.hasChainRule_baseGradient H)
    (fun _ hg t _ hB => baseGradient_gaugeTransform H hg t hB) zero_le_one
    (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]) hA
    (fun _ _ => (exists_l2_baseGradientDeriv_le H).imp fun _ hC t _ y hy =>
      hC t _ y (hA₁c t) hy) h0

/-- **Annihilators along interpolating data vanish.**  A decaying section orthogonal to the range
and to the coefficient directions vanishes if the solution is irreducible at one time in
`(0, 1)`. -/
theorem homotopy_eq_zero_of_orthogonal_gradients [PreconnectedSpace M] {P : PerturbationSpace e}
    {π : P.Element} (H : Homotopy P.toPerturbationFamily π P' π') {α β : Form M}
    {A : ℝ → Form M} (hA : H.IsFlowLine α β A) {c : PairPath M} (hc : c ∈ sections e)
    (horth : ∀ u ∈ sections e,
      ∫ t, ∫ x, pairInner (H.linearizedOperator A u t) (c t) x
        ∂Manifold.frameVolume e.toFun = 0)
    (hcoeff : ∀ (i : ℕ) (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ Ioo 0 1 →
      ∫ t, χ t * l2Inner e (matForm (fun x => (H.matrix t x).det • (H.matrix t x).transpose⁻¹)
        (P.grad i (matForm (fun x => (H.matrix t x)⁻¹) (A t)))) (c t).2 = 0)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hirr : IsIrreducible (H.frame t) (A t)) : c = 0 :=
  homotopy_eq_zero_of_orthogonal_of_eq_zero H hA hc horth
    (homotopy_form_eq_zero_of_orthogonal_gradients H hA hc horth hcoeff ht hirr)

end FarTopology.InstantonClosed

end
