/-
Tubes around the regular fibres of maps to the circle.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.CircleLattice.Angle
import Canon.Lemmas.Manifold.RegularLevelTube.NormalTube

/-!
# Tubes around a fibre

## Main result

* `Manifold.exists_fibreTube`: a tube around a regular fibre of a map to the circle, on which the
  map is the turn by the normal coordinate.
-/

open CircleLattice Module Set Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [BoundarylessManifold I M] {k : ℕ}
  {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin k)) F]
  [IsManifold (𝓡 k) ∞ F] [CompactSpace F] {ι : F → M} {θ : M → ℂ}

/-- **A tube around a regular fibre** of a map `θ` to the circle on which `θ` is the turn by the
normal coordinate. -/
theorem exists_fibreTube (hE : k + 1 = finrank ℝ E) (hι : ContMDiff (𝓡 k) I ∞ ι)
    (hd : ∀ p, Injective (mfderiv (𝓡 k) I ι p)) (hi : Injective ι)
    (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (h1 : ∀ x, ‖θ x‖ = 1) (hθι : ∀ p, θ (ι p) = 1)
    (hr : ∀ p, angularForm I θ (ι p) ≠ 0) :
    ∃ τ : F × ℝ → M, ContMDiff ((𝓡 k).prod 𝓘(ℝ)) I ∞ τ ∧ (∀ p, τ (p, 0) = ι p) ∧
      ∃ ε > 0, InjOn τ {q | |q.2| < ε} ∧ ∀ q : F × ℝ, |q.2| < ε →
        IsLocalDiffeomorphAt ((𝓡 k).prod 𝓘(ℝ)) I ∞ τ q ∧ θ (τ q) = turn q.2 := by
  let a : M → ℝ := fun x => (2 * Real.pi)⁻¹ * (Complex.log (θ x)).im
  have ha : ∀ x, θ x = turn (a x) := fun x => by
    have h := Complex.norm_mul_exp_arg_mul_I (θ x)
    rw [h1, Complex.ofReal_one, one_mul] at h
    rw [turn]
    conv_lhs => rw [← h]
    congr 2
    simp only [a, Complex.log_im]
    push_cast
    field_simp
  have has : ∀ x, θ x ∈ Complex.slitPlane → ContMDiffAt I 𝓘(ℝ) ∞ a x := fun x hx =>
    (contDiff_const.mul Complex.imCLM.contDiff).comp_contMDiffAt
      (((Complex.contDiffAt_log hx).restrict_scalars ℝ).comp_contMDiffAt (f := θ) (x := x) (hθ x))
  let e : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
      (PiLp.continuousLinearEquiv 2 ℝ fun _ => ℝ).symm
  have he : ∀ t : ℝ, e t 0 = t := fun t => rfl
  have hen : ∀ t : ℝ, ‖e t‖ = |t| := fun t => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, he, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have h1s : ∀ p, θ (ι p) ∈ Complex.slitPlane := fun p => hθι p ▸ Complex.one_mem_slitPlane
  have hu0 : ∀ p, e (a (ι p)) = 0 := fun p => by simp [a, hθι]
  have hus : ∀ p ∈ (univ : Set F), ∀ᶠ x in 𝓝 (ι p), ContMDiffAt I (𝓡 1) ∞ (fun x => e (a x)) x :=
    fun p _ => by
      filter_upwards [hθ.continuous.continuousAt.preimage_mem_nhds
        (Complex.isOpen_slitPlane.mem_nhds (h1s p))] with x hx
      exact e.contDiff.comp_contMDiffAt (has x hx)
  have hur : ∀ p ∈ (univ : Set F), Surjective (mfderiv I (𝓡 1) (fun x => e (a x)) (ι p)) :=
    fun p _ (w : EuclideanSpace ℝ (Fin 1)) => by
      have ha' : MDifferentiableAt I 𝓘(ℝ) a (ι p) := (has _ (h1s p)).mdifferentiableAt (by simp)
      let D : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) a (ι p)
      have hD : ∀ v, angularForm I θ (ι p) ![v] = D v := fun v => by
        rw [show θ = fun x => turn (a x) from funext ha]
        exact angularForm_exp_apply I ha' _
      obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := by
        by_contra! h
        exact hr p (ContinuousAlternatingMap.ext_fin_one fun v => (hD v).trans (h v))
      have hw : e (D ((w 0 / D v) • v)) = w := by
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
        ext i
        rw [Subsingleton.elim i 0, he]
      exact ⟨(w 0 / D v) • v, (congrArg (fun L : E →L[ℝ] _ => L ((w 0 / D v) • v))
        (e.hasFDerivAt.hasMFDerivAt.comp (ι p) ha'.hasMFDerivAt).mfderiv).trans hw⟩
  obtain ⟨τ, hτ, h0, ε, hε, hinj, hq⟩ := exists_normalTube (I := I) (u := fun x => e (a x))
    (fun x => BoundarylessManifold.isInteriorPoint) hE hι hd hi hu0 isCompact_univ hus hur
    (W := univ) isOpen_univ (fun _ _ => mem_univ _)
  have hm : ∀ q : F × ℝ, |q.2| < ε → (q.1, e q.2) ∈ univ ×ˢ ball (0 : EuclideanSpace ℝ (Fin 1)) ε :=
    fun q hq' => ⟨mem_univ _, mem_ball_zero_iff.2 (by rwa [hen])⟩
  refine ⟨fun q => τ (q.1, e q.2), hτ.comp (contMDiff_fst.prodMk
    (e.contDiff.contMDiff.comp contMDiff_snd)), fun p => by simp only [map_zero, h0], ε, hε,
    fun q hq₁ q' hq₂ hqq => ?_, fun q hqε => ⟨?_, ?_⟩⟩
  · have h := hinj (hm q hq₁) (hm q' hq₂) hqq
    exact Prod.ext (Prod.ext_iff.1 h).1 (e.injective (Prod.ext_iff.1 h).2)
  · have h := ((Diffeomorph.refl (𝓡 k) F ∞).isLocalDiffeomorph q.1).prodMap
      (e.toDiffeomorph.isLocalDiffeomorph q.2)
    exact IsLocalDiffeomorphAt.comp I M h (g := τ) (hq _ (hm q hqε)).1
  · rw [ha, ← he (a (τ (q.1, e q.2))), (hq _ (hm q hqε)).2.2, he]

end Manifold
