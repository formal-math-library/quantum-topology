/-
The kinds of reducible critical points through the spectral spaces of the derivative.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.HessianSpectrum
import Canon.Lemmas.MonopoleFloer.BlownUp.NormalEigenvalue

/-!
# The stable and the unstable space at a reducible critical point

The tangent space of the space of gauge orbits at a non-degenerate critical point is the sum of the
closed subspaces `K⁺` and `K⁻` spanned by the generalised eigenvectors of the derivative with
positive and with negative eigenvalues.  A reducible critical point is boundary stable when the
vector normal to the boundary lies in `K⁺`, and boundary unstable when it lies in `K⁻`.

## Main results

* `MonopoleFloer.mem_stableClasses_iff_mem_closure`: boundary stable means normal vector in `K⁺`.
* `MonopoleFloer.mem_unstableClasses_iff_mem_closure`: boundary unstable, normal vector in `K⁻`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y)

/-- The tangent vector `v` is a generalised eigenvector of the derivative at `c`, with eigenvalue
`μ`, in the quotient by the directions of gauge transformations. -/
def IsRootVector (c : BlownUp Y) (μ : ℝ) (v : Tangent Y) : Prop :=
  IsTangent e c v ∧
    ∃ n : ℕ, IsOrbitTangent he u c ((fun w => hessian he u q c w - μ • w)^[n] v)

variable {he u q} (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- On the boundary the derivative multiplies the component normal to it by `Λ`. -/
theorem radius_hessian {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor))
    (hr : c.radius = 0) {v : Tangent Y} (hv : IsSmoothField (v.1, v.2.2)) :
    (hessian he u q c v).2.1 = rate he u q c * v.2.1 := by
  have hΛ := contDiff_rate hu hu0 hq (γ := fun s => c.move s v)
    ⟨isSmoothFamily_add_smul hc hv, by fun_prop⟩
  have h₁ := (hΛ.differentiable (by simp) 0).hasDerivAt.mul
    (((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add c.radius)
  have h₂ : c.move 0 v = c := BlownUp.ext (by simp [BlownUp.move]) (by simp [BlownUp.move])
    (by simp [BlownUp.move])
  refine h₁.deriv.trans ?_
  simp [hr, h₂]

/-- The component normal to the boundary of a generalised eigenvector with an eigenvalue other than
`Λ` is zero. -/
theorem IsRootVector.radius_eq_zero {c : BlownUp Y} (hc : IsCriticalPoint he u q c)
    (hr : c.radius = 0) {μ : ℝ} {v : Tangent Y} (h : IsRootVector he u q c μ v)
    (hμ : μ ≠ rate he u q c) : v.2.1 = 0 := by
  obtain ⟨hv, n, f, -, hf⟩ := h
  have key : ∀ n : ℕ, ((fun w => hessian he u q c w - μ • w)^[n] v).2.1 =
      (rate he u q c - μ) ^ n * v.2.1 ∧
        IsTangent e c ((fun w => hessian he u q c w - μ • w)^[n] v) := by
    intro n
    induction n with
    | zero => exact ⟨by simp, hv⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨?_, ?_⟩
      · have h₁ := radius_hessian hu hu0 hq hc.1.1 hr ih.2.1
        simp only [Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, h₁, ih.1]
        ring
      · have h₂ := isTangent_add_smul he hc.1
          (hc.isTangent_hessian hu hu0 hq ih.2) ih.2 (-μ)
        rwa [neg_smul, ← sub_eq_add_neg] at h₂
  have h₁ := (key n).1
  rw [hf] at h₁
  have h₂ : (rate he u q c - μ) ^ n * v.2.1 = 0 := h₁.symm
  exact (mul_eq_zero.1 h₂).resolve_left (pow_ne_zero _ (sub_ne_zero.2 hμ.symm))

/-- The vector normal to the boundary is an eigenvector with the eigenvalue `Λ`. -/
theorem isRootVector_normal {c : BlownUp Y} (hc : IsConfiguration e c) (hr : c.radius = 0) :
    IsRootVector he u q c (rate he u q c) (0, 1, 0) := by
  refine ⟨⟨⟨contMDiff_const, contMDiff_const⟩, by simp⟩, 1, fun _ => 0, contMDiff_const, ?_⟩
  have h₁ : hessian he u q c (0, 1, 0) = (0, rate he u q c, 0) := by
    obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
    exact hessian_normal hu hu0 hq hc.1 hr
  have h₂ : gaugeDirection (e := e) he u c (fun _ => 0) = 0 := by
    refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext rfl (funext fun y =>
      zero_smul ℝ _))
    simp only [gaugeDirection, frameDeriv, mfderiv_const]
    exact mul_zero _
  simp [h₁, h₂]

/-- If `Λ` is not in `S`, the closure of the sum of the generalised eigenvectors with eigenvalues in
`S` consists of vectors tangent to the boundary. -/
theorem radius_eq_zero_of_mem_closure [TopologicalSpace (Tangent Y)] {c : BlownUp Y}
    (hc : IsCriticalPoint he u q c) (hr : c.radius = 0)
    (hcont : Continuous fun v : Tangent Y => v.2.1) {S : Set ℝ} (hS : ∀ μ ∈ S, μ ≠ rate he u q c)
    {v : Tangent Y} (hv : v ∈ closure (Submodule.span ℝ {v | ∃ μ ∈ S, IsRootVector he u q c μ v} :
      Set (Tangent Y))) : v.2.1 = 0 := by
  refine closure_minimal (t := {v : Tangent Y | v.2.1 = 0}) (fun w hw => ?_)
    (isClosed_eq hcont continuous_const) hv
  have h : Submodule.span ℝ {v | ∃ μ ∈ S, IsRootVector he u q c μ v} ≤
      LinearMap.ker (LinearMap.fst ℝ ℝ (Y → ℍ[ℝ]) ∘ₗ LinearMap.snd ℝ (Y → Fin 3 → ℝ) _) :=
    Submodule.span_le.2 fun w ⟨μ, hμ, hw⟩ => hw.radius_eq_zero hu hu0 hq hc hr (hS μ hμ)
  exact h hw

/-- **Boundary stable classes:** a class of critical points is boundary stable exactly when it has a
reducible member at which the vector normal to the boundary lies in `K⁺`, the closure of the sum of
the generalised eigenvectors of the derivative with positive eigenvalues. The closure may be taken
in any topology for which the component normal to the boundary is continuous. -/
theorem mem_stableClasses_iff_mem_closure [TopologicalSpace (Tangent Y)] (a : CriticalClass he u q)
    (hcont : Continuous fun v : Tangent Y => v.2.1) :
    a ∈ stableClasses he u q ↔ ∃ c : BlownUp Y, a.IsRepresentedBy he u q c ∧ c.radius = 0 ∧
      (0, 1, 0) ∈ closure (Submodule.span ℝ {v | ∃ μ > 0, IsRootVector he u q c μ v} :
        Set (Tangent Y)) :=
  exists_congr fun c => and_congr_right fun hc => and_congr_right fun hr => by
    refine ⟨fun h => subset_closure (Submodule.subset_span ⟨_, h, isRootVector_normal hu hu0 hq
      hc.1.1 hr⟩), fun h => ?_⟩
    by_contra hΛ
    exact one_ne_zero (radius_eq_zero_of_mem_closure hu hu0 hq hc.1 hr hcont
      (fun μ hμ => ((not_lt.1 hΛ).trans_lt hμ).ne') h)

/-- **Boundary unstable classes:** a class of critical points is boundary unstable exactly when it
has a reducible member at which the vector normal to the boundary lies in `K⁻`, the closure of the
sum of the generalised eigenvectors of the derivative with negative eigenvalues. The closure may be
taken in any topology for which the component normal to the boundary is continuous. -/
theorem mem_unstableClasses_iff_mem_closure [TopologicalSpace (Tangent Y)]
    (a : CriticalClass he u q) (hcont : Continuous fun v : Tangent Y => v.2.1) :
    a ∈ unstableClasses he u q ↔ ∃ c : BlownUp Y, a.IsRepresentedBy he u q c ∧ c.radius = 0 ∧
      (0, 1, 0) ∈ closure (Submodule.span ℝ {v | ∃ μ < 0, IsRootVector he u q c μ v} :
        Set (Tangent Y)) :=
  exists_congr fun c => and_congr_right fun hc => and_congr_right fun hr => by
    refine ⟨fun h => subset_closure (Submodule.subset_span ⟨_, h, isRootVector_normal hu hu0 hq
      hc.1.1 hr⟩), fun h => ?_⟩
    by_contra hΛ
    exact one_ne_zero (radius_eq_zero_of_mem_closure hu hu0 hq hc.1 hr hcont
      (fun μ hμ => (lt_of_lt_of_le hμ (not_lt.1 hΛ)).ne) h)

end MonopoleFloer
