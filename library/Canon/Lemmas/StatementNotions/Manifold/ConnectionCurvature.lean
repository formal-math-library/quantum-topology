/-
The curvature of a connection on a circle bundle.
-/
import Canon.Lemmas.Manifold.DifferentialForm.FunctionForm
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.DifferentialForm.PullbackComp
import Canon.Lemmas.Manifold.SubmersionDescent
import Canon.Lemmas.Manifold.SubmersionSection
import Canon.Lemmas.StatementNotions.Manifold.CircleAngle
import Canon.Lemmas.StatementNotions.Manifold.CovectorForm

/-!
# The curvature of a connection on a circle bundle

Let `π : P → M` be a principal circle bundle with a connection form `θ`.  The rotations
`ρ : ℝ × P → P` have `ρ^* θ = dt + θ`.  So `ρ^* dθ = dθ`, and `dθ` is the pull-back of a two-form on
`M`, the curvature of the connection.

## Main results

* `StatementNotions.exists_hasCurvatureForm`: the curvature.
-/

open Set Filter Function QuantumRep.SUn
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions

variable {F K P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] [TopologicalSpace P]
  [ChartedSpace K P] [IsManifold J ∞ P] [T2Space P] [MulAction Circle P]
  {θ : Π p : P, TangentSpace J p →L[ℝ] ℝ}
  (hθ : ∀ X : Π p : P, TangentSpace J p,
    ContMDiff J J.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle J P)) →
      ContMDiff J 𝓘(ℝ) ∞ fun p => θ p (X p))
include hθ

omit [MulAction Circle P] in
/-- A one-form has a curvature form if its exterior derivative is the multiple `-2π` of it. -/
theorem hasCurvatureForm_of_extDeriv {C : Π p : P, TangentSpace J p → TangentSpace J p → ℝ}
    (h : ∀ p u v, Manifold.extDeriv J (covectorForm θ) p ![u, v] = -(2 * Real.pi) * C p u v) :
    HasCurvatureForm J θ C := fun X Y hX hY p => Eq.trans
  (Manifold.extDeriv_apply_vectorFields (isSmoothForm_covectorForm hθ)
    (X := fun i : Fin 2 => ![X, Y] i) (fun i => by fin_cases i; exacts [hX, hY]) 0 1 p).symm
  (h p (X p) (Y p))

variable (hrot : ContMDiff (𝓘(ℝ).prod J) J ∞ fun q : ℝ × P => Circle.exp q.1 • q.2)
  (hvert : ∀ p, θ p (mfderiv 𝓘(ℝ) J (fun t : ℝ => Circle.exp t • p) 0 (1 : ℝ) : F) = 1)
  (hinv : ∀ (c : Circle) (p : P) (v : TangentSpace J p),
    θ (c • p) (mfderiv J J (fun q => c • q) p v) = θ p v)
include hrot hvert hinv

/-- The exterior derivative of a connection form is preserved by the rotations of the circle bundle,
also if the angle of the rotation depends on the point. -/
theorem pullback_extDeriv_covectorForm {s : P → ℝ} {p : P} (hs : MDifferentiableAt J 𝓘(ℝ) s p) :
    Manifold.pullback J J (fun q => Circle.exp (s q) • q)
      (Manifold.extDeriv J (covectorForm θ)) p = Manifold.extDeriv J (covectorForm θ) p := by
  have hα := isSmoothForm_covectorForm hθ
  have h1 : Manifold.pullback (𝓘(ℝ).prod J) J (fun q : ℝ × P => Circle.exp q.1 • q.2)
      (covectorForm θ) = Manifold.differential (𝓘(ℝ).prod J) Prod.fst +
        Manifold.pullback (𝓘(ℝ).prod J) J Prod.snd (covectorForm θ) := by
    funext z
    ext v
    have h2 := form_mfderiv_of_angle (I := 𝓘(ℝ).prod J) (x₀ := z) (s := Prod.fst) (σ := Prod.snd)
      (τ := fun q : ℝ × P => Circle.exp q.1 • q.2) hrot hvert hinv mdifferentiableAt_fst
      mdifferentiableAt_snd (Eventually.of_forall fun _ => rfl) (v 0)
    have h3 : v = ![v 0] := funext fun i => by fin_cases i; rfl
    have h4 := Manifold.differential_apply (I := 𝓘(ℝ).prod J) (x := z) (f := Prod.fst)
      mdifferentiableAt_fst (v 0)
    rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, h3, h4]
    exact h2
  have h2 : Manifold.pullback (𝓘(ℝ).prod J) J (fun q : ℝ × P => Circle.exp q.1 • q.2)
      (Manifold.extDeriv J (covectorForm θ)) =
        Manifold.pullback (𝓘(ℝ).prod J) J Prod.snd (Manifold.extDeriv J (covectorForm θ)) := by
    rw [← Manifold.extDeriv_pullback hα hrot, h1, Manifold.extDeriv_add
      (Manifold.isSmoothForm_differential contMDiff_fst) (hα.pullback contMDiff_snd),
      Manifold.extDeriv_pullback hα contMDiff_snd, Manifold.differential,
      Manifold.extDeriv_extDeriv (Manifold.isSmoothForm_functionForm contMDiff_fst), zero_add]
  have h3 : MDifferentiableAt J (𝓘(ℝ).prod J) (fun q => (s q, q)) p :=
    hs.prodMk mdifferentiableAt_id
  have h4 := Manifold.pullback_pullback_apply h3
    (hrot.mdifferentiableAt (x := (s p, p)) (by simp)) (Manifold.extDeriv J (covectorForm θ))
  have h5 := Manifold.pullback_pullback_apply h3 (g := Prod.snd) mdifferentiableAt_snd
    (Manifold.extDeriv J (covectorForm θ))
  rw [h2, h5] at h4
  refine h4.symm.trans ?_
  ext v
  rw [Manifold.pullback_apply]
  have h6 : mfderiv J J (Prod.snd ∘ fun q => (s q, q)) p = ContinuousLinearMap.id ℝ F := mfderiv_id
  rw [h6]
  rfl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (hfree : ∀ (c : Circle) (p : P), c • p = p → c = 1) {π : P → M}
  (hπs : Surjective π) (hfib : ∀ p q, π p = π q ↔ ∃ c : Circle, c • p = q)
  (hπ : ContMDiff J I ∞ π) (hπd : ∀ p, Surjective (mfderiv J I π p))
include hfree hπs hfib hπ hπd

/-- **The curvature of a connection** on a circle bundle is `-√-1 Ω` for a two-form `Ω` on the
base. -/
theorem exists_hasCurvatureForm :
    ∃ Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
      HasCurvatureForm J θ fun p v v' =>
        Ω (π p) (mfderiv J I π p v) (mfderiv J I π p v') / (2 * Real.pi) := by
  have key {s : P → ℝ} {p : P} (hs : MDifferentiableAt J 𝓘(ℝ) s p) :=
    pullback_extDeriv_covectorForm hθ hrot hvert hinv hs
  obtain ⟨η, hη⟩ := Manifold.exists_pullback_eq_of_basic (hπ.mdifferentiable (by simp)) hπs hπd
    (α := Manifold.extDeriv J (covectorForm θ)) (fun p v ⟨i, hi⟩ => by
      -- the form is its pull-back along a local section
      obtain ⟨σ, -, hσ, hσπ⟩ :=
        Manifold.exists_contMDiffAt_section_of_finiteDimensional hπ (hπd p)
      obtain ⟨s, hs, hsσ⟩ := exists_contMDiffAt_angle (σ := fun q => q) (τ := σ ∘ π) hrot hfree
        (fun q h0 => one_ne_zero ((hvert q).symm.trans
          ((congrArg (θ q : F →L[ℝ] ℝ) h0).trans (map_zero _)))) contMDiffAt_id
        (hσ.self_of_nhds.comp p hπ.contMDiffAt)
        ((hπ.continuous.continuousAt.eventually hσπ).mono fun q hq => (hfib _ _).1 hq.symm)
      rw [← key (hs.mdifferentiableAt (by simp)), Manifold.pullback_congr hsσ,
        Manifold.pullback_apply]
      refine ContinuousAlternatingMap.map_coord_zero _ i ?_
      have h2 := mfderiv_comp_apply p (hσ.self_of_nhds.mdifferentiableAt (by simp))
        (hπ.mdifferentiableAt (x := p) (by simp)) (v i)
      rw [hi] at h2
      exact h2.trans (map_zero _))
    fun a b hab => by
      obtain ⟨c, rfl⟩ := (hfib a b).1 hab
      obtain ⟨t, rfl⟩ := Circle.exp_surjective c
      exact ⟨fun q => Circle.exp t • q,
        (hrot.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp), rfl,
        Eventually.of_forall fun q => ((hfib _ _).2 ⟨_, rfl⟩).symm, key mdifferentiableAt_const⟩
  let L : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨fun x => -(L ∘L ContinuousAlternatingMap.curryLeft (E := E) (η x)),
    hasCurvatureForm_of_extDeriv hθ fun p u v => ?_⟩
  rw [← hη, Manifold.pullback_apply]
  have h2 (r : ℝ) : r = -(2 * Real.pi) * (-r / (2 * Real.pi)) := by
    have := Real.pi_ne_zero
    field_simp
  exact (congrArg (η (π p)) (funext fun i => by fin_cases i <;> rfl)).trans (h2 _)

end StatementNotions

end
