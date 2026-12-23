/-
The curvature of connections in the Verlinde bundle under a change of section or of scalar form.
-/
import Canon.QuantumRep.SUn.HitchinFlatness
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Curvature, scalar one-forms and functions on Teichmüller space

The curvature of a connection `∇̂ᵗ - u` in the Verlinde bundle is linear over the smooth functions
on Teichmüller space.  Adding a scalar one-form `a` to `u` takes the two-form `-da` from it, so
operators that differ by a scalar one-form have scalar curvature together.

## Main results

* `QuantisationTheory.curvatureOnFamily_smul_section`: linearity over functions.
* `QuantisationTheory.curvatureOnFamily_add_scalar`: the change by a scalar one-form.
* `QuantisationTheory.hasScalarCurvatureOn_add_scalar`: scalar curvature is kept by this change.
* `QuantisationTheory.curvatureOnFamily_xdy`: the curvature of the one-form `x dy` is `-1`.
-/

open FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace QuantisationTheory

/-- A scalar one-form added to the operators takes its multiple of the family from the covariant
derivative. -/
theorem covDerivAlong_add_smul_id {A V X : Type*} (velocity : (ℝ → A) → ℝ → V)
    (u : A → V → (X → ℂ) →ₗ[ℂ] (X → ℂ)) (a : A → V → ℂ) (c : ℝ → A) (s : ℝ → X → ℂ) (t : ℝ) :
    covDerivAlong velocity (fun h v => u h v + a h v • LinearMap.id) c s t =
      covDerivAlong velocity u c s t - a (c t) (velocity c t) • s t := by
  funext p
  simp [covDerivAlong, sub_sub]

/-- The curvature after adding the scalar one-form `a` to the operators: the two-form `-da` times
the section is added. -/
theorem curvatureOnFamily_add_smul_id {A V X : Type*} (velocity : (ℝ → A) → ℝ → V)
    (u : A → V → (X → ℂ) →ₗ[ℂ] (X → ℂ)) (a : A → V → ℂ) (Γ : ℝ → ℝ → A) (S : A → X → ℂ)
    (σ τ : ℝ) (p : X)
    (haσ : DifferentiableAt ℝ (fun s => a (Γ s τ) (velocity (Γ s) τ)) σ)
    (haτ : DifferentiableAt ℝ (fun t => a (Γ σ t) (velocity (fun s => Γ s t) σ)) τ)
    (hSσ : DifferentiableAt ℝ (fun s => S (Γ s τ) p) σ)
    (hSτ : DifferentiableAt ℝ (fun t => S (Γ σ t) p) τ)
    (hDσ : DifferentiableAt ℝ
      (fun s => covDerivAlong velocity u (Γ s) (fun t => S (Γ s t)) τ p) σ)
    (hDτ : DifferentiableAt ℝ
      (fun t => covDerivAlong velocity u (fun s => Γ s t) (fun s => S (Γ s t)) σ p) τ) :
    curvatureOnFamily velocity (fun h v => u h v + a h v • LinearMap.id) Γ S σ τ p =
      curvatureOnFamily velocity u Γ S σ τ p +
        (deriv (fun t => a (Γ σ t) (velocity (fun s => Γ s t) σ)) τ -
          deriv (fun s => a (Γ s τ) (velocity (Γ s) τ)) σ) * S (Γ σ τ) p := by
  obtain ⟨D, hD⟩ : ∃ D, (fun s => covDerivAlong velocity u (Γ s) (fun t => S (Γ s t)) τ) = D :=
    ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E,
      (fun t => covDerivAlong velocity u (fun s => Γ s t) (fun s => S (Γ s t)) σ) = E :=
    ⟨_, rfl⟩
  replace hDσ : DifferentiableAt ℝ (fun s => D s p) σ := by subst hD; exact hDσ
  replace hDτ : DifferentiableAt ℝ (fun t => E t p) τ := by subst hE; exact hDτ
  have hD' : D σ p = deriv (fun t => S (Γ σ t) p) τ -
      u (Γ σ τ) (velocity (Γ σ) τ) (S (Γ σ τ)) p := by subst hD; rfl
  have hE' : E τ p = deriv (fun s => S (Γ s τ) p) σ -
      u (Γ σ τ) (velocity (fun s => Γ s τ) σ) (S (Γ σ τ)) p := by subst hE; rfl
  simp only [curvatureOnFamily, covDerivAlong_add_smul_id, congrFun hD, congrFun hE]
  simp only [covDerivAlong, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_smul]
  rw [deriv_fun_sub hDσ (haσ.fun_mul hSσ), deriv_fun_sub hDτ (haτ.fun_mul hSτ),
    deriv_fun_mul haσ hSσ, deriv_fun_mul haτ hSτ, hD', hE']
  ring

/-- On the plane the connection `d - x dy` has curvature `-dx ∧ dy`: the operators commute, and
the value comes from their derivative. -/
theorem curvatureOnFamily_xdy (σ τ : ℝ) :
    curvatureOnFamily (fun (c : ℝ → ℝ × ℝ) t => deriv c t)
      (fun a v => ((a.1 * v.2 : ℝ) : ℂ) • (LinearMap.id : (Unit → ℂ) →ₗ[ℂ] (Unit → ℂ)))
      (fun σ τ => (σ, τ)) (fun _ _ => 1) σ τ () = -1 := by
  have hσ : ∀ s t : ℝ, deriv (fun σ' : ℝ => (σ', t)) s = (1, 0) := fun s t =>
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)).deriv
  have hτ : ∀ s t : ℝ, deriv (fun τ' : ℝ => (s, τ')) t = (0, 1) := fun s t =>
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t)).deriv
  have hd : ∀ s : ℝ, deriv (fun σ' : ℝ => (σ' : ℂ)) s = 1 := fun s =>
    ((Complex.ofRealCLM.hasDerivAt (x := s)).congr_deriv (by simp)).deriv
  simp [curvatureOnFamily, covDerivAlong, hσ, hτ, hd]

/-- The covariant derivative of a family times a function of time obeys the Leibniz rule. -/
theorem covDerivAlong_smul {A V X : Type*} (velocity : (ℝ → A) → ℝ → V)
    (u : A → V → (X → ℂ) →ₗ[ℂ] (X → ℂ)) (c : ℝ → A) {f : ℝ → ℂ} {s : ℝ → X → ℂ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hs : ∀ p, DifferentiableAt ℝ (fun τ => s τ p) t) :
    covDerivAlong velocity u c (fun τ => f τ • s τ) t =
      f t • covDerivAlong velocity u c s t + deriv f t • s t := by
  funext p
  simp only [covDerivAlong, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_smul]
  rw [deriv_fun_mul hf (hs p)]
  ring

/-- The curvature is linear over the functions `f` whose mixed derivatives agree. -/
theorem curvatureOnFamily_smul {A V X : Type*} (velocity : (ℝ → A) → ℝ → V)
    (u : A → V → (X → ℂ) →ₗ[ℂ] (X → ℂ)) (Γ : ℝ → ℝ → A) (S : A → X → ℂ) (f : A → ℂ) (σ τ : ℝ)
    (p : X) (hfτ : ∀ s, DifferentiableAt ℝ (fun t => f (Γ s t)) τ)
    (hfσ : ∀ t, DifferentiableAt ℝ (fun s => f (Γ s t)) σ)
    (hfστ : DifferentiableAt ℝ (fun s => deriv (fun t => f (Γ s t)) τ) σ)
    (hfτσ : DifferentiableAt ℝ (fun t => deriv (fun s => f (Γ s t)) σ) τ)
    (sym : deriv (fun s => deriv (fun t => f (Γ s t)) τ) σ =
      deriv (fun t => deriv (fun s => f (Γ s t)) σ) τ)
    (hS : ∀ s t q, DifferentiableAt ℝ (fun x => S (Γ x t) q) s ∧
      DifferentiableAt ℝ (fun y => S (Γ s y) q) t)
    (hDσ : DifferentiableAt ℝ
      (fun s => covDerivAlong velocity u (Γ s) (fun t => S (Γ s t)) τ p) σ)
    (hDτ : DifferentiableAt ℝ
      (fun t => covDerivAlong velocity u (fun s => Γ s t) (fun s => S (Γ s t)) σ p) τ) :
    curvatureOnFamily velocity u Γ (fun h => f h • S h) σ τ p =
      f (Γ σ τ) * curvatureOnFamily velocity u Γ S σ τ p := by
  obtain ⟨D, hD⟩ : ∃ D, (fun s => covDerivAlong velocity u (Γ s) (fun t => S (Γ s t)) τ) = D :=
    ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E,
      (fun t => covDerivAlong velocity u (fun s => Γ s t) (fun s => S (Γ s t)) σ) = E :=
    ⟨_, rfl⟩
  replace hDσ : DifferentiableAt ℝ (fun s => D s p) σ := by subst hD; exact hDσ
  replace hDτ : DifferentiableAt ℝ (fun t => E t p) τ := by subst hE; exact hDτ
  have hD' : D σ p = deriv (fun t => S (Γ σ t) p) τ -
      u (Γ σ τ) (velocity (Γ σ) τ) (S (Γ σ τ)) p := by subst hD; rfl
  have hE' : E τ p = deriv (fun s => S (Γ s τ) p) σ -
      u (Γ σ τ) (velocity (fun s => Γ s τ) σ) (S (Γ σ τ)) p := by subst hE; rfl
  have i₁ : ∀ s, covDerivAlong velocity u (Γ s) (fun t => f (Γ s t) • S (Γ s t)) τ =
      f (Γ s τ) • D s + deriv (fun t => f (Γ s t)) τ • S (Γ s τ) := fun s => by
    rw [covDerivAlong_smul _ _ _ (hfτ s) fun q => (hS s τ q).2, congrFun hD]
  have i₂ : ∀ t, covDerivAlong velocity u (fun s => Γ s t) (fun s => f (Γ s t) • S (Γ s t)) σ =
      f (Γ σ t) • E t + deriv (fun s => f (Γ s t)) σ • S (Γ σ t) := fun t => by
    rw [covDerivAlong_smul _ _ _ (hfσ t) fun q => (hS σ t q).1, congrFun hE]
  simp only [curvatureOnFamily, i₁, i₂, congrFun hD, congrFun hE]
  simp only [covDerivAlong, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add,
    map_smul]
  rw [deriv_fun_add ((hfσ τ).fun_mul hDσ) (hfστ.fun_mul (hS σ τ p).1),
    deriv_fun_add ((hfτ σ).fun_mul hDτ) (hfτσ.fun_mul (hS σ τ p).2),
    deriv_fun_mul (hfσ τ) hDσ, deriv_fun_mul (hfτ σ) hDτ,
    deriv_fun_mul hfστ (hS σ τ p).1, deriv_fun_mul hfτσ (hS σ τ p).2, sym, hD', hE']
  ring

/-- The partial derivatives of a smooth function of two real parameters are differentiable along
the slices, and the mixed ones are equal. -/
theorem differentiableAt_deriv_slice {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ ∞ G) (σ τ : ℝ) :
    DifferentiableAt ℝ (fun s => deriv (fun y => G (s, y)) τ) σ ∧
      DifferentiableAt ℝ (fun t => deriv (fun x => G (x, t)) σ) τ ∧
      deriv (fun s => deriv (fun y => G (s, y)) τ) σ =
        deriv (fun t => deriv (fun x => G (x, t)) σ) τ := by
  have hd : ∀ z, HasFDerivAt G (fderiv ℝ G z) z := fun z =>
    (hG.differentiable (by simp) z).hasFDerivAt
  have lx : ∀ a b : ℝ, HasDerivAt (fun x : ℝ => (x, b)) ((1 : ℝ), (0 : ℝ)) a := fun a b =>
    (hasDerivAt_id a).prodMk (hasDerivAt_const a b)
  have ly : ∀ a b : ℝ, HasDerivAt (fun y : ℝ => (a, y)) ((0 : ℝ), (1 : ℝ)) b := fun a b =>
    (hasDerivAt_const b a).prodMk (hasDerivAt_id b)
  have e₁ : ∀ a b, deriv (fun x => G (x, b)) a = fderiv ℝ G (a, b) (1, 0) := fun a b =>
    HasDerivAt.deriv (HasFDerivAt.comp_hasDerivAt a (hd (a, b)) (lx a b))
  have e₂ : ∀ a b, deriv (fun y => G (a, y)) b = fderiv ℝ G (a, b) (0, 1) := fun a b =>
    HasDerivAt.deriv (HasFDerivAt.comp_hasDerivAt b (hd (a, b)) (ly a b))
  have h2 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (σ, τ)) (σ, τ) :=
    (((hG.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) (σ, τ)).hasFDerivAt
  have hv : ∀ v : ℝ × ℝ, HasFDerivAt (fun z => fderiv ℝ G z v)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ G) (σ, τ))) (σ, τ) := fun v =>
    (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp (σ, τ) h2
  have hσ : HasDerivAt (fun s => fderiv ℝ G (s, τ) (0, 1))
      (fderiv ℝ (fderiv ℝ G) (σ, τ) (1, 0) (0, 1)) σ := by
    have := HasFDerivAt.comp_hasDerivAt σ (hv (0, 1)) (lx σ τ)
    exact this
  have hτ : HasDerivAt (fun t => fderiv ℝ G (σ, t) (1, 0))
      (fderiv ℝ (fderiv ℝ G) (σ, τ) (0, 1) (1, 0)) τ := by
    have := HasFDerivAt.comp_hasDerivAt τ (hv (1, 0)) (ly σ τ)
    exact this
  simp only [e₁, e₂]
  refine ⟨hσ.differentiableAt, hτ.differentiableAt, ?_⟩
  rw [hσ.deriv, hτ.deriv]
  exact (hG.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top)).eq _ _

/-- The slices of a differentiable function of two real parameters are differentiable. -/
theorem differentiableAt_slice {G : ℝ × ℝ → ℂ} (hG : Differentiable ℝ G) (σ τ : ℝ) :
    DifferentiableAt ℝ (fun s => G (s, τ)) σ ∧ DifferentiableAt ℝ (fun t => G (σ, t)) τ :=
  ⟨(hG.comp (differentiable_id.prodMk (differentiable_const τ))) σ,
    (hG.comp ((differentiable_const σ).prodMk differentiable_id)) τ⟩

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}

/-- A smooth family with the two parameters exchanged is one. -/
theorem isSmoothMarkingFamily_swap {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hΓ : IsSmoothMarkingFamily Γ) : IsSmoothMarkingFamily fun σ τ => Γ τ σ :=
  ⟨hΓ.2.1, hΓ.1, fun x i j => (hΓ.2.2 x i j).comp (contDiff_snd.prodMk contDiff_fst)⟩

/-- The value at a point of a smooth section is smooth in the parameters of a family. -/
theorem contDiff_section {S : (SurfaceGroupExtension g →* SL(2, ℝ)) →
      {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
    (hS : Q.IsSmoothVerlindeSection k S) {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hΓ : IsSmoothMarkingFamily Γ) (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => S (Γ z.1 z.2) p :=
  contMDiff_iff_contDiff.1 ((hS.2.2 Γ hΓ).comp (contMDiff_id.prodMk contMDiff_const))

/-- For a one-form of operators the covariant derivative along one parameter of a family is
differentiable in the other. -/
theorem differentiable_covDerivAlong
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
      ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)}
    (hu : Q.IsOperatorForm k u)
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) →
      {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
    (hS : Q.IsSmoothVerlindeSection k S) {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hΓ : IsSmoothMarkingFamily Γ) (τ : ℝ)
    (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) :
    Differentiable ℝ fun s => covDerivAlong markingVelocity u (Γ s) (fun t => S (Γ s t)) τ p := by
  have hF := contDiff_section hS hΓ p
  have hd : Differentiable ℝ fun s => deriv (fun t => S (Γ s t) p) τ := fun s =>
    (differentiableAt_deriv_slice hF s τ).1
  have hu' := hu.smooth_velocity (fun s t => Γ s (τ + t))
    (fun s => ⟨fun t => (hΓ.1 s).1 _, fun x i j =>
      ((hΓ.1 s).2 x i j).comp (contDiff_const.add contDiff_id)⟩)
    (fun x i j => (hΓ.2.2 x i j).comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd)))
    (fun s => S (Γ s τ)) (fun s => (hS.1 _ ((hΓ.1 s).1 τ)).1)
    ((hS.2.2 Γ hΓ).comp (((contDiff_id.prodMk contDiff_const).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd))
  have hv : ∀ s, markingVelocity (fun t => Γ s (τ + t)) 0 = markingVelocity (Γ s) τ := fun s => by
    funext x
    ext i j
    simp only [markingVelocity, Matrix.of_apply]
    rw [deriv_comp_const_add (f := fun t => (markedGenerator (Γ s t) x).1 i j), add_zero]
  simp only [add_zero, hv] at hu'
  exact hd.sub ((contMDiff_iff_contDiff.1
    (hu'.comp (contMDiff_id.prodMk (contMDiff_const (c := p))))).differentiable (by simp))

/-- The curvature of a one-form of operators plus a scalar one-form. -/
theorem curvatureOnFamily_add_scalar
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
      ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)}
    (hu : Q.IsOperatorForm k u)
    {a : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → ℂ}
    (ha : ∀ Γ, IsSmoothMarkingFamily Γ → ∀ τ,
      Differentiable ℝ fun s => a (Γ s τ) (markingVelocity (Γ s) τ))
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) →
      {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
    (hS : Q.IsSmoothVerlindeSection k S) {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hΓ : IsSmoothMarkingFamily Γ) (σ τ : ℝ)
    (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) :
    curvatureOnFamily markingVelocity (fun h v => u h v + a h v • LinearMap.id) Γ S σ τ p =
      curvatureOnFamily markingVelocity u Γ S σ τ p +
        (deriv (fun t => a (Γ σ t) (markingVelocity (fun s => Γ s t) σ)) τ -
          deriv (fun s => a (Γ s τ) (markingVelocity (Γ s) τ)) σ) * S (Γ σ τ) p := by
  have hF := (contDiff_section hS hΓ p).differentiable (by simp)
  exact curvatureOnFamily_add_smul_id markingVelocity u a Γ S σ τ p (ha Γ hΓ τ σ)
    (ha _ (isSmoothMarkingFamily_swap hΓ) σ τ)
    (differentiableAt_slice hF σ τ).1 (differentiableAt_slice hF σ τ).2
    (differentiable_covDerivAlong hu hS hΓ τ p σ)
    (differentiable_covDerivAlong hu hS (isSmoothMarkingFamily_swap hΓ) σ p τ)

/-- A one-form of operators with scalar curvature keeps it when a scalar one-form `a` is added: the
two-form gains `β = -da`. -/
theorem hasScalarCurvatureOn_add_scalar
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
      ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)}
    (hu : Q.IsOperatorForm k u)
    (hc : HasScalarCurvatureOn IsSmoothMarkingFamily markingVelocity u
      (Q.IsSmoothVerlindeSection k))
    {a : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → ℂ}
    (ha : ∀ Γ, IsSmoothMarkingFamily Γ → ∀ τ,
      Differentiable ℝ fun s => a (Γ s τ) (markingVelocity (Γ s) τ))
    (β : (SurfaceGroupExtension g →* SL(2, ℝ)) →
      (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →ₗ[ℝ]
        (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →ₗ[ℝ] ℂ)
    (hβ : ∀ h v, β h v v = 0)
    (hβs : ∀ Γ, IsSmoothMarkingFamily Γ → ContDiff ℝ ∞ fun z : ℝ × ℝ => β (Γ z.1 z.2)
      (markingVelocity (fun σ => Γ σ z.2) z.1) (markingVelocity (Γ z.1) z.2))
    (hda : ∀ Γ, IsSmoothMarkingFamily Γ → ∀ σ τ,
      deriv (fun t => a (Γ σ t) (markingVelocity (fun s => Γ s t) σ)) τ -
          deriv (fun s => a (Γ s τ) (markingVelocity (Γ s) τ)) σ =
        β (Γ σ τ) (markingVelocity (fun s => Γ s τ) σ) (markingVelocity (Γ σ) τ)) :
    HasScalarCurvatureOn IsSmoothMarkingFamily markingVelocity
      (fun h v => u h v + a h v • LinearMap.id) (Q.IsSmoothVerlindeSection k) := by
  obtain ⟨α, hα, hαs, h⟩ := hc
  refine ⟨fun h => α h + β h, fun h v => by simp [hα, hβ], fun Γ hΓ => ?_,
    fun Γ hΓ S hS σ τ p => ?_⟩
  · exact ((hαs Γ hΓ).add (hβs Γ hΓ) :)
  · rw [curvatureOnFamily_add_scalar hu ha hS hΓ, h Γ hΓ S hS, hda Γ hΓ]
    simp [add_mul]

/-- The curvature of a one-form of operators is linear over the functions on Teichmüller space,
those that are smooth along smooth families. -/
theorem curvatureOnFamily_smul_section
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
      ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)}
    (hu : Q.IsOperatorForm k u)
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) →
      {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
    (hS : Q.IsSmoothVerlindeSection k S) {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hΓ : IsSmoothMarkingFamily Γ) {f : (SurfaceGroupExtension g →* SL(2, ℝ)) → ℂ}
    (hf : ContDiff ℝ ∞ fun z : ℝ × ℝ => f (Γ z.1 z.2)) (σ τ : ℝ)
    (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) :
    curvatureOnFamily markingVelocity u Γ (fun h => f h • S h) σ τ p =
      f (Γ σ τ) * curvatureOnFamily markingVelocity u Γ S σ τ p := by
  obtain ⟨hdσ, hdτ, sym⟩ := differentiableAt_deriv_slice hf σ τ
  have hF := fun q => (contDiff_section hS hΓ q).differentiable (by simp)
  have hg := hf.differentiable (by simp)
  exact curvatureOnFamily_smul markingVelocity u Γ S f σ τ p
    (fun s => (differentiableAt_slice hg s τ).2) (fun t => (differentiableAt_slice hg σ t).1)
    hdσ hdτ sym
    (fun s t q => ⟨(differentiableAt_slice (hF q) s t).1, (differentiableAt_slice (hF q) s t).2⟩)
    (differentiable_covDerivAlong hu hS hΓ τ p σ)
    (differentiable_covDerivAlong hu hS (isSmoothMarkingFamily_swap hΓ) σ p τ)

end QuantisationTheory

end
