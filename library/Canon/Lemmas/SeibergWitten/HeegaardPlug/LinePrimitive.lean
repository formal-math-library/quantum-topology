/-
Primitives of the one-form of a field of the plug along the lines of a curve.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageSaddle
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortLines

/-!
# Primitives along lines

The differential of the one-form of a field vanishes on the field, so the one-form has a primitive
along every surface that is tangent to the field. We use this for the lines of a curve of the
diagram, and for a disc about the zero at which they begin or end.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsPrimitiveAt`: primitives of a one-form along a map.
* `SeibergWitten.HeegaardPlug.PlugField.lineDensity`: the one-form on a line.
* `SeibergWitten.HeegaardPlug.PlugField.linePart`: the integral over a part of a line.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsFlatZero.exists_isPrimitiveAt`: the disc about a zero.
* `SeibergWitten.HeegaardPlug.PlugField.exists_isPrimitiveAt`: the lines of a curve.
-/

open Complex Filter HeegaardFloer Manifold MeasureTheory Metric Set Topology
open scoped ContDiff Manifold Matrix Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Primitive

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The function `A` is a primitive of the one-form `η` along the map `G` at the point `x`. -/
def IsPrimitiveAt (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (G : E → M)
    (A : E → ℝ) (x : E) : Prop :=
  MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) G x ∧ DifferentiableAt ℝ A x ∧
    ∀ v, fderiv ℝ A x v = η (G x) fun _ => mfderiv 𝓘(ℝ, E) (𝓡 3) G x v

/-- Primitives along a map give primitives along its composites. -/
theorem IsPrimitiveAt.comp {G : E → M} {A : E → ℝ} {φ : E' → E} {y : E'}
    (h : IsPrimitiveAt η G A (φ y)) (hφ : DifferentiableAt ℝ φ y) :
    IsPrimitiveAt η (G ∘ φ) (A ∘ φ) y := by
  refine ⟨h.1.comp y hφ.mdifferentiableAt, h.2.1.comp y hφ, fun v => ?_⟩
  rw [fderiv_comp y h.2.1 hφ]
  refine (h.2.2 _).trans (congrArg (η (G (φ y))) (funext fun _ => ?_))
  rw [← mfderiv_eq_fderiv]
  exact (mfderiv_comp_apply y h.1 hφ.mdifferentiableAt v).symm

/-- Primitives along a map are primitives along every map that agrees with it near the point. -/
theorem IsPrimitiveAt.congr {G G' : E → M} {A : E → ℝ} {x : E} (h : IsPrimitiveAt η G A x)
    (hG : G =ᶠ[𝓝 x] G') : IsPrimitiveAt η G' A x := by
  refine ⟨h.1.congr_of_eventuallyEq hG.symm, h.2.1, fun v => (h.2.2 v).trans ?_⟩
  have h1 : (mfderiv 𝓘(ℝ, E) (𝓡 3) G x : E →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
    mfderiv 𝓘(ℝ, E) (𝓡 3) G' x := hG.mfderiv_eq
  exact congrArg₂ (fun (y : M) (L : E →L[ℝ] EuclideanSpace ℝ (Fin 3)) =>
    (show EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ from η y) fun _ => L v) hG.self_of_nhds h1

/-- Primitives along the same map have the same derivative. -/
theorem IsPrimitiveAt.fderiv_eq {G G' : E → M} {A A' : E → ℝ} {x : E} (h : IsPrimitiveAt η G A x)
    (h' : IsPrimitiveAt η G' A' x) (hG : G =ᶠ[𝓝 x] G') : fderiv ℝ A x = fderiv ℝ A' x :=
  ContinuousLinearMap.ext fun v => ((h.congr hG).2.2 v).trans (h'.2.2 v).symm

/-- A one-form has a primitive along a map that pulls its differential back to zero. -/
theorem exists_isPrimitiveAt [IsManifold (𝓡 3) ∞ M] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {D : Set E} (hD : IsOpen D) {p : E}
    (hp : StarConvex ℝ p D) {G : E → M} (hG : ∀ x ∈ D, ContMDiffAt 𝓘(ℝ, E) (𝓡 3) ∞ G x)
    (hη : IsSmoothForm (𝓡 3) η)
    (h : ∀ x ∈ D, pullback 𝓘(ℝ, E) (𝓡 3) G (extDeriv (𝓡 3) η) x = 0) :
    ∃ A : E → ℝ, ContDiffOn ℝ ∞ A D ∧ ∀ x ∈ D, IsPrimitiveAt η G A x := by
  set β : E → E [⋀^Fin 1]→L[ℝ] ℝ := pullback 𝓘(ℝ, E) (𝓡 3) G η
  have hGs (x : E) (hx : x ∈ D) : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, E) (𝓡 3) ∞ G y := by
    filter_upwards [hD.mem_nhds hx] with y hy using hG y hy
  have hβ : ContDiffOn ℝ ∞ β D := fun x hx => by
    have h1 := contDiffWithinAt_formInChart_pullback (I := 𝓘(ℝ, E)) (hGs x hx)
      (hη.contDiffWithinAt _)
    rw [formInChart_modelSpace] at h1
    simp only [mfld_simps] at h1
    exact h1.mono (subset_univ _)
  have hβ' (x : E) (hx : x ∈ D) : _root_.extDeriv β x = 0 := by
    rw [← extDeriv_self β]
    exact (extDeriv_pullback_apply (hGs x hx)
      ((hη.contDiffWithinAt _).differentiableWithinAt (by simp))).trans (h x hx)
  obtain ⟨θ, hθ, hθ'⟩ := StarConvexPrimitive.exists_extDeriv_eq_of_starConvex hD hp hβ hβ'
  have h0 : ContDiffOn ℝ ∞ (fun x => θ x 0) D :=
    (ContinuousAlternatingMap.apply ℝ E ℝ (0 : Fin 0 → E)).contDiff.comp_contDiffOn hθ
  refine ⟨fun x => θ x 0, h0, fun x hx => ⟨(hG x hx).mdifferentiableAt (by simp),
    (h0.contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp), fun v => ?_⟩⟩
  have h1 : θ = fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (θ x 0) :=
    funext fun x => ContinuousAlternatingMap.ext fun v => congrArg (θ x) (Subsingleton.elim v 0)
  have h2 := hθ' x hx
  rw [h1, extDeriv_constOfIsEmpty] at h2
  exact congrArg (fun A : E [⋀^Fin 1]→L[ℝ] ℝ => A fun _ => v) h2

end Primitive

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- The one-form has a primitive on the disc about a zero in the plane of the lines that begin or
end there. -/
theorem ExactField.IsFlatZero.exists_isPrimitiveAt {F : ExactField o} {σ ρ : ℝ}
    {f : OpenPartialHomeomorph (ℂ × ℝ) M} (hf : F.IsFlatZero σ ρ f) : ∃ B : ℂ → ℝ,
      ContDiffOn ℝ ∞ B (ball 0 1) ∧
        ∀ w ∈ ball 0 1, IsPrimitiveAt F.form (fun w : ℂ => f (w, 0)) B w := by
  have hs {w : ℂ} (hw : w ∈ ball 0 1) : (w, (0 : ℝ)) ∈ f.source := by
    rw [hf.source_eq]
    have h1 := mem_ball_zero_iff.1 hw
    simp only [mem_ofPred]
    nlinarith [norm_nonneg w]
  have h1 (w : ℂ) (hw : w ∈ ball 0 1) : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ f (w, (0 : ℝ)) :=
    (hf.isSmoothChart.eventually_contMDiffAt (hs hw)).self_of_nhds
  have h2 (w : ℂ) : HasFDerivAt (fun w : ℂ => (w, (0 : ℝ))) (.inl ℝ ℂ ℝ) w :=
    (hasFDerivAt_id w).prodMk (hasFDerivAt_const 0 w)
  refine HeegaardPlug.exists_isPrimitiveAt isOpen_ball
    ((convex_ball 0 1).starConvex (mem_ball_self one_pos)) (fun w hw => (h1 w hw).comp w
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt) F.isSmoothForm fun w hw => ?_
  ext v
  have h3 (u : ℂ) : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w : ℂ => f (w, 0)) w u =
      F.vector ![ρ * u.re, ρ * u.im, 0] (f (w, 0)) := by
    have h3 := ((h1 w hw).mdifferentiableAt (by simp)).hasMFDerivAt.comp w (h2 w).hasMFDerivAt
    have h4 := hf.mfderiv_apply (w, 0) (hs hw) (u, 0)
    rw [mul_zero] at h4
    exact (congrArg (fun A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A u) h3.mfderiv).trans h4
  have h4 : (fun i => mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w : ℂ => f (w, 0)) w (v i)) =
      ![F.vector ![ρ * (v 0).re, ρ * (v 0).im, 0] (f (w, 0)),
        F.vector ![ρ * (v 1).re, ρ * (v 1).im, 0] (f (w, 0))] := by
    funext i
    fin_cases i
    exacts [h3 (v 0), h3 (v 1)]
  rw [pullback_apply, h4]
  refine (F.extDeriv_apply _ _ _).trans ?_
  rw [hf.field_apply _ (hs hw), cross_apply, Matrix.vec3_dotProduct]
  simp

namespace PlugField

variable (F : PlugField o ι a b c thin T L)

/-- The value of the one-form on the line of the point `p` at the time `t`. -/
def lineDensity (p : S) (t : ℝ) : ℝ :=
  F.form (F.page (p, t)) fun _ =>
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (p, t) ((0 : ℂ), (1 : ℝ))

/-- The integral of the one-form over the line of the point `p` from the time `s` to the time
`t`. -/
def linePart (s t : ℝ) (p : S) : ℝ := ∫ t in s..t, F.lineDensity p t

/-- The one-form has a primitive on the lines of a curve. -/
theorem exists_isPrimitiveAt {γ : ℝ → S} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ)
    (h0 : ∀ θ, γ θ ≠ c.symm 0) {σ t₀ : ℝ}
    (ht : ∀ s ∈ Ioo (0 : ℝ) 1, t₀ + σ * s ∈ Ioo (1 : ℝ) 2) : ∃ A : ℝ × ℝ → ℝ,
      ContDiffOn ℝ ∞ A (univ ×ˢ Ioo 0 1) ∧ ∀ q ∈ univ ×ˢ Ioo (0 : ℝ) 1,
        IsPrimitiveAt F.form (fun q : ℝ × ℝ => F.page (γ q.1, t₀ + σ * q.2)) A q := by
  have hs {q : ℝ × ℝ} (hq : q ∈ univ ×ˢ Ioo (0 : ℝ) 1) : (γ q.1, t₀ + σ * q.2) ∈ F.page.source :=
    mem_page_source_of_mem_Ioo (h0 _) (ht _ hq.2)
  have h1 {q : ℝ × ℝ} (hq : q ∈ univ ×ˢ Ioo (0 : ℝ) 1) :
      ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ F.page (γ q.1, t₀ + σ * q.2) :=
    (F.isSmoothChart_page.eventually_contMDiffAt (hs hq)).self_of_nhds
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℝ => (γ q.1, t₀ + σ * q.2) :=
    (hγ.comp contDiff_fst.contMDiff).prodMk
      (contDiff_const.add (contDiff_const.mul contDiff_snd)).contMDiff
  refine HeegaardPlug.exists_isPrimitiveAt (isOpen_univ.prod isOpen_Ioo)
    ((convex_univ.prod (convex_Ioo 0 1)).starConvex (x := (0, 1 / 2))
      ⟨mem_univ _, by norm_num, by norm_num⟩) (fun q hq => (h1 hq).comp q h2.contMDiffAt)
      F.isSmoothForm fun q hq => ?_
  ext v
  set A : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (γ q.1, t₀ + σ * q.2)
  set V : ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ q.1
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun q : ℝ × ℝ => γ q.1) q (V ∘L .fst ℝ ℝ ℝ) :=
    ((hγ.mdifferentiable (by simp) q.1).hasMFDerivAt).comp q hasFDerivAt_fst.hasMFDerivAt
  have h4 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ => t₀ + σ * q.2) q
      (σ • .snd ℝ ℝ ℝ) := ((hasFDerivAt_snd.const_mul σ).const_add t₀).hasMFDerivAt
  have h5 (u : ℝ × ℝ) :
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun q : ℝ × ℝ => F.page (γ q.1, t₀ + σ * q.2)) q u =
        u.1 • A (V 1, 0) + (σ * u.2) • A (0, 1) := by
    have h5 := ((h1 hq).mdifferentiableAt (by simp)).hasMFDerivAt.comp q (h3.prodMk h4)
    refine (congrArg (fun A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A u) h5.mfderiv).trans ?_
    rw [← map_smul, ← map_smul, ← map_add]
    refine congrArg A (Prod.ext ?_ ?_)
    · have h6 : V u.1 = u.1 • V 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      change V u.1 = u.1 • V 1 + (σ * u.2) • 0
      rw [h6, smul_zero, add_zero]
    · change σ * u.2 = u.1 * 0 + σ * u.2 * 1
      ring
  rw [pullback_apply]
  refine (congrArg (extDeriv (𝓡 3) F.form (F.page (γ q.1, t₀ + σ * q.2))) (funext fun i => ?_ :
    _ = ![(v 0).1 • A (V 1, 0) + (σ * (v 0).2) • A (0, 1),
      (v 1).1 • A (V 1, 0) + (σ * (v 1).2) • A (0, 1)])).trans ?_
  · fin_cases i
    exacts [h5 (v 0), h5 (v 1)]
  set Ω : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ :=
    extDeriv (𝓡 3) F.form (F.page (γ q.1, t₀ + σ * q.2))
  refine (apply_add_smul_of_kernel (fun u => F.extDeriv_page (hs hq) u) _ _ _ _).trans ?_
  have h6 := Ω.map_smul_univ ![(v 0).1, (v 1).1] fun _ => A (V 1, 0)
  rw [show Ω (fun _ => A (V 1, 0)) = 0 from
    Ω.map_eq_zero_of_eq (i := 0) (j := 1) _ rfl Fin.zero_ne_one, smul_zero] at h6
  refine Eq.trans (congrArg Ω (funext fun i => ?_)) h6
  fin_cases i <;> rfl

variable {F}

/-- The one-form on a curve that runs along the line of the point `p`. -/
theorem form_mfderiv_page {p : S} {s : ℝ → ℝ} {r : ℝ} (hs : DifferentiableAt ℝ s r)
    (hp : (p, s r) ∈ F.page.source) :
    F.form (F.page (p, s r)) (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => F.page (p, s r)) r (1 : ℝ)) =
      deriv s r * F.lineDensity p (s r) := by
  have h1 := ((F.isSmoothChart_page.eventually_contMDiffAt hp).self_of_nhds.mdifferentiableAt
    (by simp)).hasMFDerivAt.comp r ((hasMFDerivAt_const p r).prodMk
      hs.hasDerivAt.hasFDerivAt.hasMFDerivAt)
  set X : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page
    (p, s r) ((0 : ℂ), (1 : ℝ))
  have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => F.page (p, s r)) r (1 : ℝ) = deriv s r • X := by
    refine (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A 1) h1.mfderiv).trans ?_
    refine Eq.trans ?_ (map_smul (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (p, s r)) _ _)
    refine congrArg (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (p, s r)) ?_
    exact Prod.ext (smul_zero (A := ℂ) (deriv s r)).symm (mul_comm 1 (deriv s r))
  set η : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ := F.form (F.page (p, s r))
  have h3 := η.map_smul_univ (fun _ => deriv s r) fun _ => X
  rw [Fin.prod_univ_one] at h3
  exact (congrArg η (funext fun _ => h2)).trans h3

end PlugField

/-- The derivative of a primitive along a line. -/
theorem IsPrimitiveAt.deriv_eq {F : PlugField o ι a b c thin T L} {p : S} {s A : ℝ → ℝ} {r : ℝ}
    (hA : IsPrimitiveAt F.form (fun r => F.page (p, s r)) A r) (hs : DifferentiableAt ℝ s r)
    (hp : (p, s r) ∈ F.page.source) : deriv A r = deriv s r * F.lineDensity p (s r) :=
  (hA.2.2 1).trans (PlugField.form_mfderiv_page hs hp)

end SeibergWitten.HeegaardPlug
