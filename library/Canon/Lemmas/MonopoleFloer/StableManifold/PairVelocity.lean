/-
Velocities of families of pairs in temporal gauge which come from triples in Coulomb gauge.
-/
import Canon.Lemmas.Analysis.ParametricInterval
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombSolutions
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombVelocity
import Canon.Lemmas.MonopoleFloer.BlownUp.SmoothFamilies

/-!
# Velocities of families of pairs

The pairs of a smooth family of paths of triples in Coulomb gauge are brought back to temporal
gauge.  If the velocity of the triples is a variation in Coulomb gauge, up to constant gauge
transformations, that of the pairs is the variation which belongs to it on the blow-up.

## Main result

* `MonopoleFloer.IsCoulombFlow.timeDeriv_family`
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold UniformSpace
open FarTopology.InstantonClosed (FrameFields contMDiff_slice)
open FarTopology.InstantonClosed.Cylinder (inclusion_pow_embed_self)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- The derivatives in the parameter of primitives in the time are primitives. -/
private theorem hasDerivAt_primitive {f ξ : ℝ × ℝ → ℝ} (hξ : ContDiff ℝ ∞ ξ)
    (hf : ∀ r t, HasDerivAt (fun t => f (r, t)) (ξ (r, t)) t) (h0 : ∀ r, f (r, 0) = f (0, 0))
    {F ξ' : ℝ → ℝ} (hF0 : F 0 = 0) (hF : ∀ t, HasDerivAt F (ξ' t) t)
    (hξ' : ∀ t, HasDerivAt (fun r => ξ (r, t)) (ξ' t) 0) (t : ℝ) :
    HasDerivAt (fun r => f (r, t)) (F t) 0 := by
  have h1 (r : ℝ) : f (r, t) = f (0, 0) + ∫ x in (0 : ℝ)..t, ξ (r, x) := by
    have h1 : Continuous fun x => ξ (r, x) := hξ.continuous.comp (by fun_prop)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf r x)
      (h1.intervalIntegrable 0 t), h0 r]
    ring
  have h2 (x : ℝ) : fderiv ℝ ξ (0, x) (1, 0) = ξ' x := by
    have h2 := (hξ.differentiable (by simp) (0, x)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))
    exact h2.unique (hξ' x)
  have h3 : Continuous fun x : ℝ => fderiv ℝ ξ (0, x) :=
    (hξ.continuous_fderiv (by simp)).comp (by fun_prop)
  have h4 : Continuous ξ' := (h3.clm_apply continuous_const).congr h2
  refine ((ParametricInterval.hasFDerivAt_integral (a := 0) (b := t) isOpen_univ
    (hξ.of_le (by simp)).contDiffOn (mem_univ (0 : ℝ))).hasDerivAt.const_add
      (f (0, 0))).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall h1)
  rw [ContinuousLinearMap.intervalIntegral_apply
    ((h3.clm_comp continuous_const).intervalIntegrable 0 t)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, h2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (h4.intervalIntegrable 0 t),
    hF0, sub_zero]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)} {ι P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))}
  {lam : ι → ℝ} {s : ℝ} {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N)
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include h hu hu0

/-- **The velocity of a family of paths** of triples, after gauge transformations which lead to
temporal gauge. -/
theorem IsCoulombFlow.timeDeriv_family {γ : ℝ → BlownUp Y} {θ : ℝ → Y → ℝ}
    {v : ℝ → FrameFields e.isFrame SpinorPair}
    {w : ℝ → Completion (FrameFields e.isFrame SpinorPair)} {V : ℝ → Tangent Y}
    (hw : IsCoulombVariation hT J γ θ v w V)
    {Z : ℝ → ℝ → FrameFields e.isFrame SpinorPair} (hZ0 : Z 0 = v)
    (hZ : ∀ n, ContDiff ℝ ∞ fun p : ℝ × ℝ => hT.embed n (Z p.1 p.2)) {τ : ℝ → ℝ} (hτ0 : τ 0 = 0)
    (hτ : ∀ t, HasDerivAt τ ⟪J (hT.embed 2 (v t)), w t⟫ t)
    (hZr : ∀ t, HasDerivAt (fun r => hT.embed 2 (Z r t)) (w t + τ t • J (hT.embed 2 (v t))) 0)
    {Θ : ℝ → ℝ → Y → ℝ} (hΘ : ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun p : (Fin 2 → ℝ) × Y => Θ (p.1 0) (p.1 1) p.2)) (hΘ0 : ∀ t, Θ 0 t = -θ t)
    (hΘ1 : ∀ r, Θ r 0 = -θ 0)
    (hΘt : ∀ r t y, HasDerivAt (fun t => Θ r t y) ((extendedSection.symm ⇑(Z r t)).1 y) t) (t : ℝ) :
    timeDeriv 1 (fun r => gaugeField e.isFrame u (fun y => Complex.exp (Θ r t y * Complex.I))
      (extendedSection.symm ⇑(Z r t)).2) 0 =
        pushTangent ⟨(γ t).form, 1 + (γ t).radius, (γ t).spinor⟩ (V t) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hcore := hasSmoothCore_freeOperator hu hu0 hn hT
  obtain ⟨g, F, hg, hFs, hF0, -, hFd, hgF⟩ := hw
  choose j hjv hJ using fun t => h.exists_phase (v t)
  have hZs := contMDiff_of_contDiff_embed hj hcore (z := fun x : Fin 2 → ℝ => Z (x 0) (x 1))
    fun n => (hZ n).comp ((contDiff_apply ℝ ℝ 0).prodMk (contDiff_apply ℝ ℝ 1))
  have hp : ContDiff ℝ ∞ fun p : ℝ × ℝ => ![p.1, p.2] := contDiff_pi.2 fun i => by
    fin_cases i <;> [exact contDiff_fst; exact contDiff_snd]
  -- the velocity of the triples
  have h1 (t : ℝ) : FarTopology.InstantonClosed.IsSmoothFamily fun r => ⇑(Z r t) :=
    hZs.comp (((hp.comp (contDiff_id.prodMk contDiff_const)).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd)
  have h2 (t : ℝ) (y : Y) : HasDerivAt (fun r => Z r t y) ((g t + τ t • j t) y) 0 := by
    refine hj.hasDerivAt_of_coe (h1 t) ?_ y
    have h2 := (hT.inclusion ^ 2).hasFDerivAt.comp_hasDerivAt 0 (hZr t)
    rw [← hg, hJ, ← map_smul, ← map_add] at h2
    simpa only [Function.comp_def, inclusion_pow_embed_self] using h2
  have h3 (t : ℝ) : extendedSection.symm ⇑(g t + τ t • j t) =
      extendedSection.symm ⇑(g t) + τ t • (0, orbitDirection e.isFrame u
        (extendedSection.symm ⇑(v t)).2 1) := by
    have h3 : ⇑(g t + τ t • j t) = ⇑(g t) + τ t • ⇑(j t) := rfl
    rw [h3, map_add, map_smul, hjv, LinearEquiv.symm_apply_apply]
  -- the derivatives of the phases
  have h4 (t : ℝ) (y : Y) : HasDerivAt (fun r => Θ r t y) (F t y - τ t) 0 := by
    refine hasDerivAt_primitive (f := fun p => Θ p.1 p.2 y)
      (ξ := fun p => (extendedSection.symm ⇑(Z p.1 p.2)).1 y) ?_ (fun r t => hΘt r t y)
      (fun r => by simp only [hΘ1]) (F := fun t => F t y - τ t)
      (ξ' := fun t => (extendedSection.symm ⇑(g t)).1 y) (by simp [hF0, hτ0])
      (fun t => ((hFd t y).sub (hτ t)).congr_deriv (add_sub_cancel_right _ _)) (fun t => ?_) t
    · exact contMDiff_iff_contDiff.1 ((contDiff_fst.contMDiff.comp
        (extendedValue.symm.contDiff.contMDiff.comp hZs)).comp (hp.contMDiff.prodMk
          (contMDiff_const (c := y))))
    · refine (hasDerivAt_components (h2 t y)).1.congr_deriv ?_
      rw [h3]
      simp
  have h5 : FarTopology.InstantonClosed.IsSmoothFamily fun r => Θ r t :=
    hΘ.comp (((hp.comp (contDiff_id.prodMk contDiff_const)).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd)
  have h6 : timeDeriv 1 (fun r => (extendedSection.symm ⇑(Z r t)).2) 0 =
      (extendedSection.symm ⇑(g t)).2 + τ t • orbitDirection e.isFrame u
        (extendedSection.symm ⇑(v t)).2 1 := by
    have h6 (y : Y) := (hasDerivAt_components (h2 t y)).2
    rw [h3] at h6
    rw [timeDeriv_one]
    exact Prod.ext (funext fun y => (h6 y).1.deriv) (funext fun y => (h6 y).2.deriv)
  have h7 : (fun y => -deriv (fun s => Θ s t y) 0) =
      (0 : Y → ℝ) + τ t • (1 : Y → ℝ) + (-1 : ℝ) • F t :=
    funext fun y => by simp [(h4 t y).deriv, sub_eq_add_neg]
  have h8 : (fun y => Complex.exp (Θ 0 t y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup (contMDiff_slice h5 0) 1
  have h9 := turnField_inv (he := e.isFrame) hu0 h8
    (pushTangent ⟨(γ t).form, 1 + (γ t).radius, (γ t).spinor⟩ (V t))
  have h10 : (fun y => (Complex.exp (Θ 0 t y * Complex.I))⁻¹) =
      fun y => Complex.exp (θ t y * Complex.I) := by
    simp [hΘ0, ← Complex.exp_neg]
  rw [h10] at h9
  rw [timeDeriv_gaugeField_exp e.isFrame hu0 h5 (isSmoothFamily_triple (h1 t)).2, h6, h7,
    orbitDirection_gaugeField hu0, hZ0, orbitDirection_add_smul (f := 0 + τ t • (1 : Y → ℝ))
      (contMDiff_const (c := 0 + τ t * 1)) (contMDiff_slice hFs t),
    orbitDirection_add_smul (f := 0) (g := 1) contMDiff_const contMDiff_const, orbitDirection_zero,
    zero_add, neg_one_smul, ← h9]
  change _ = turnField e.isFrame u _ (turnedVariation e.isFrame u (γ t) (θ t) (V t))
  rw [← hgF, sub_eq_iff_eq_add, ← turnField_add]
  congr 1
  abel

end MonopoleFloer
