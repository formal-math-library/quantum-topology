/-
Admissible perturbations which are a cosine on a circle of flat connections.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Admissible
import Canon.Lemmas.MonopoleFloer.Reducible.CosineForms

/-!
# Cosines as admissible perturbations

Let the harmonic one-forms have dimension one, for a torsion class.  The cosine of the coordinate on
the circle of flat connections has two reducible zeros, and perturbations which vanish at the
reducible pairs make all critical points non-degenerate.  Such perturbations make the trajectories
regular, too: along the trajectories on the boundary they detect the spinors of the obstructions,
and the one-forms of an obstruction are orthogonal to the velocity.

## Main results

* `MonopoleFloer.IsCosineAt.detectsWithin`: the obstructions along trajectories on the boundary.
* `MonopoleFloer.exists_isCosineAt`: the perturbations.
-/

open scoped Manifold ContDiff Real
open Set Manifold Manifold.FrameHodge MeasureTheory FurtherProofs.MonopoleKnot
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {A b h κ : Y → Fin 3 → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- Up to multiples of `h` the linearised equation for one-forms is the same at all connections. -/
private theorem fieldInner_fieldDerivative_form (hq : IsTame he u q) (hh : IsCosineAt he q h)
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ A) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ κ) (h0 : fieldInner e (h, 0) (κ, 0) = 0) :
    fieldInner e (κ, 0) (fieldDerivative (gradient he u q) ![((b, 0) : Field Y)] (A, 0)) =
      fieldInner e (κ, 0) (fun y k => frameCurl he (fun i z => b z i) k y, 0) := by
  have hn := contMDiff_direction he u hu hu0
  have hf {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) :
      IsSmoothField ((a, 0) : Field Y) := ⟨ha, contMDiff_const⟩
  have hK : IsSmoothField ((starCurvature he u A, 0) : Field Y) :=
    gradient_form (he := he) (u := u) A ▸ isSmoothField_gradient he hn (hf hA)
  have hB := hf (contMDiff_frameCurl_pi he hb)
  have hhs := hf (contMDiff_and_signature_eq_zero hh.mem_harmonicForms).1
  rw [fieldInner_comm, fieldInner_comm (κ, 0)]
  refine (hasDerivAt_fieldInner he (isSmoothMap_gradient hn hq.smooth) (hf hA) (hf hb)
    (hf hκ)).unique ?_
  have h1 (s : ℝ) : fieldInner e (gradient he u q ((A, 0) + s • (b, 0))) (κ, 0) =
      fieldInner e (starCurvature he u A, 0) (κ, 0) +
        s * fieldInner e (fun y k => frameCurl he (fun i z => b z i) k y, 0) (κ, 0) := by
    have h2 : (A, 0) + s • (b, 0) = ((A + s • b, 0) : Field Y) := by simp
    rw [h2, hh.gradient_eq (h2 ▸ isSmoothField_add_smul (hf hA) (hf hb) s).1]
    set c := 4 * π * Real.sin (2 * π * torusCoordinates e ![h] (A + s • b) 0)
    have h3 : ((starCurvature he u (A + s • b) + c • h, 0) : Field Y) =
        (starCurvature he u A, 0) + s • (fun y k => frameCurl he (fun i z => b z i) k y, 0) +
          c • (h, 0) :=
      Prod.ext (funext fun y => funext fun k => by simp [starCurvature_add_smul hA hb]) (by simp)
    rw [h3, fieldInner_add_left he (isSmoothField_add_smul hK hB s) (isSmoothField_smul hhs c)
      (hf hκ), fieldInner_add_left he hK (isSmoothField_smul hB s) (hf hκ), fieldInner_smul_left,
      fieldInner_smul_left, h0, mul_zero, add_zero]
  simp only [h1]
  exact ((hasDerivAt_mul_const _).const_add _)

variable [ConnectedSpace Y]

/-- **Obstructions along trajectories on the boundary** with moving one-forms are detected by their
spinors. -/
theorem IsCosineAt.detectsWithin (hq : IsTame he u q) (hh : IsCosineAt he q h)
    (hf : HasFlatConnection he u) {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q a b γ) (hr : ∀ t, (γ t).radius = 0)
    (hne : ∃ t, (γ t).form ≠ (γ 0).form) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : TameFamily he u E} (hQ : Q.SeparatesReducible {x | IsSmoothField x ∧ gradient he u q x = 0}
      (AreSpinorsTurned he u)) : Q.DetectsWithin boundaryVariations q γ := by
  intro κ hκ hQκ
  have hs := hκ.spinor_eq_zero hu hu0 hq hγ
    (hκ.of_separatesReducible hu hu0 hq hγ hr hne hQ hQκ)
  have hκs (t : ℝ) := (hκ.isTangentAlong.2 t).1.1
  obtain ⟨A, m, τ, ς, -, -, hς, hA⟩ := hγ.exists_form_eq hu hu0 hq hr hf hh hne
  -- the velocity is a multiple of `h`
  have h0 (t : ℝ) : fieldInner e (h, 0) ((κ t).1, 0) = 0 := by
    have h1 := hκ.tangentInner_velocity hu hu0 hq hγ
      (fun χ _ t => by simp [tangentTimeDeriv, coordinates, hr]) t
    have h2 : (tangentTimeDeriv (coordinates γ) t).1 =
        (ς * deriv (halfTurn e h) (t + τ) * (-2 / formLengthSq e h)) • h := by
      refine funext fun y => funext fun k => Eq.trans (congrArg (deriv · t) (funext fun s =>
        congrFun (congrFun (hA s) y) k)) ((((((hasDerivAt_halfTurn (e := e) (h := h)
          (t + τ)).differentiableAt.hasDerivAt.comp_add_const t τ).const_mul ς).mul_const
            (coordinateForm e h y k)).const_add (A y k)).deriv.trans ?_)
      simp [coordinateForm, mul_assoc]
    have h3 : tangentInner e (κ t) (tangentTimeDeriv (coordinates γ) t) =
        ς * deriv (halfTurn e h) (t + τ) * (-2 / formLengthSq e h) *
          fieldInner e (h, 0) ((κ t).1, 0) := by
      rw [← fieldInner_smul_left, fieldInner_comm]
      simp [tangentInner, fieldInner, hs, h2, show (κ t).2.1 = 0 from hκ.mem t]
    have h4 := hh.formLengthSq_pos
    refine (mul_eq_zero.1 (h3.symm.trans h1)).resolve_left (mul_ne_zero (mul_ne_zero ?_
      (deriv_halfTurn_pos h4 _).ne') (div_ne_zero (by norm_num) h4.ne'))
    rintro rfl
    simp at hς
  exact hκ.eq_zero_of_spinor_eq_zero hu hu0 hq hγ hr hs (A := 0) contMDiff_const fun t b hb =>
    (fieldInner_fieldDerivative_form hu hu0 hq hh (hγ.2.1 t).1.1 hb (hκs t) (h0 t)).trans
      (fieldInner_fieldDerivative_form hu hu0 hq hh contMDiff_const hb (hκs t) (h0 t)).symm

/-- **Admissible perturbations which are a cosine** on the circle of flat connections. -/
theorem exists_isCosineAt (hf : HasFlatConnection he u)
    (hb : Module.finrank ℝ (harmonicForms he) = 1) :
    ∃ q h, IsTame he u q ∧ IsAdmissiblePerturbation he u q ∧ IsCosineAt he q h := by
  obtain ⟨n, h, hm, hli, hspan, hper, hsur⟩ := exists_periods he
  obtain rfl : n = 1 := by
    rw [← hb, ← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  have hs (i) := (contMDiff_and_signature_eq_zero (hm i)).1
  have hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (0 : Y → Fin 3 → ℝ) := contMDiff_const
  -- critical points
  obtain ⟨hM, R, hR, hRg⟩ := exists_finset_isReducibleZero_coordinatePerturbation hli hspan hξ
    (fun _ _ => rfl) hu hu0 hper hsur (isTame_exactPerturbation hξ) hf one_ne_zero rfl
  have hp := isTame_add hu hu0 (isTame_exactPerturbation (he := he) (u := u) hξ)
    ((isTame_coordinatePerturbation he hu hu0 hs hper).smul 1)
  obtain ⟨Q₁, hQ₁, hc⟩ := exists_tameFamily_forall_isNondegenerate (he := he) hu hu0
  obtain ⟨ε₁, -, hc⟩ := hc _ hp hM R hR hRg 1 one_pos
  have hq := isTame_add hu hu0 hp (Q₁.isTame ε₁)
  set q := exactPerturbation he 0 + (1 : ℝ) • coordinatePerturbation e h
    (fun x => ∑ i, Real.cos (2 * π * x i)) + Q₁.map ε₁
  -- trajectories
  obtain ⟨ι, _, x, hx, hx'⟩ := exists_finite_gradient_eq_zero hu hu0 hq hc
  obtain ⟨Q, hQ⟩ := exists_tameFamily_separates hu hu0 (r := fun _ i => x i)
    (C := fun _ => {x | IsSmoothField x ∧ gradient he u q x = 0})
    (fun _ x hx => ⟨hx.1, fun g hg => ⟨isSmoothField_gaugeField (contMDiff_direction he u hu hu0) hg
      hx.1, (gradient_gaugeField_eq_zero_iff hu hu0 hq hg hx.1).2 hx.2⟩⟩) (fun _ i => hx i)
    fun _ y hy => hx' y hy.1 hy.2
  obtain ⟨F, hF, h1, -, -, h2, h3⟩ := hQ 0
  have hcos (ε : ↥(F ⊓ Q.reducibleKernel)) : IsCosineAt he (q + Q.map ε) (h 0) :=
    { ne_zero := hli.ne_zero 0
      span_eq := by rw [← hspan, range_unique]; rfl
      exists_eq_period := fun hg => (hper _ hg).imp' (· 0) fun m hm => hm 0
      exists_gauge := fun m => (hsur fun _ => m).imp fun g hg => ⟨hg.1, hg.2 0⟩
      eq_coordinatePerturbation := fun {a} ha => by
        have h4 : ![h 0] = h := funext fun i => by rw [Subsingleton.elim i 0]; rfl
        have h5 : exactPerturbation he 0 (a, 0) = 0 := Prod.ext (funext fun y => funext fun k =>
          SeibergWitten.Cylinder.frameCurl_zero_form k y) rfl
        simp [q, h4, h5, hQ₁ ε₁ a ha, mem_reducibleKernel.1 ε.2.2 a ha] }
  have := (hF.inter (isClosed_reducibleKernel Q)).completeSpace_coe
  have := InstantonFloer.Closed.separableSpace_lp_one
  have := UniformSpace.secondCountable_of_separable (lp (fun _ : ℕ => ℝ) 1)
  obtain ⟨ε, -, hε, -⟩ := exists_isAdmissiblePerturbation_of_separates hu hu0 hq hc
    (fun h => (h hf).elim) (Q := Q.restrict (F ⊓ Q.reducibleKernel))
    (fun x hx ε => h1 x hx ⟨ε, ε.2.1⟩) h2 (fun ε hC a b γ hγ hr hne => (hcos ε).detectsWithin hu hu0
      (isTame_add hu hu0 hq (Q.isTame ε)) hf hγ hr hne (hC ▸ h3)) one_pos
  exact ⟨_, h 0, isTame_add hu hu0 hq (Q.isTame ε), hε, hcos ε⟩

end MonopoleFloer
