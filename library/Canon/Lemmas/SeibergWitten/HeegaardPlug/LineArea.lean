/-
Closed two-forms with the tangents of lines in their kernels.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ChartForms

/-!
# Areas across lines

A closed two-form whose kernel contains the tangents of the lines through a surface is the same form
of the surface at all times.

## Main result

* `SeibergWitten.HeegaardPlug.IsSmoothChart.apply_eq`
-/

open Filter Manifold Set Topology
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A closed two-form with a constant field in its kernel does not change along the field. -/
theorem fderiv_apply_of_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : E → E [⋀^Fin 2]→L[ℝ] ℝ} {x t : E} (h : DifferentiableAt ℝ θ x)
    (h0 : _root_.extDeriv θ x = 0) (ht : ∀ᶠ y in 𝓝 x, ∀ u, θ y ![t, u] = 0) (u v : E) :
    fderiv ℝ (fun y => θ y ![u, v]) x t = 0 := by
  have h1 := extDeriv_apply h ![t, u, v]
  rw [h0, Fin.sum_univ_three] at h1
  have h2 (w : E) : fderiv ℝ (fun y => θ y ![t, w]) x = 0 := by
    have h3 : (fun y => θ y ![t, w]) =ᶠ[𝓝 x] fun _ => 0 := ht.mono fun y hy => hy w
    rw [h3.fderiv_eq]
    simp
  have h3 : (0 : Fin 3).removeNth ![t, u, v] = ![u, v] := by
    ext i; fin_cases i <;> rfl
  have h4 : (1 : Fin 3).removeNth ![t, u, v] = ![t, v] := by
    ext i; fin_cases i <;> rfl
  have h5 : (2 : Fin 3).removeNth ![t, u, v] = ![t, u] := by
    ext i; fin_cases i <;> rfl
  rw [h3, h4, h5, h2, h2] at h1
  simpa using h1.symm

/-- Multiples of a vector in the kernel of a two-form do not change its values. -/
theorem apply_add_smul_of_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : E [⋀^Fin 2]→L[ℝ] ℝ} {x : E} (h : ∀ u, θ ![x, u] = 0) (u v : E) (a b : ℝ) :
    θ ![u + a • x, v + b • x] = θ ![u, v] := by
  have h1 (u v : E) (a : ℝ) : θ ![u + a • x, v] = θ ![u, v] := by
    change θ.curryLeft (u + a • x) ![v] = _
    rw [map_add, map_smul]
    exact (congrArg (fun t : ℝ => θ ![u, v] + a * t) (h v)).trans (by rw [mul_zero, add_zero])
  have h2 (u v : E) : θ ![u, v] = -θ ![v, u] := by
    refine Eq.trans (congrArg θ (funext fun i => ?_))
      (θ.toAlternatingMap.map_swap ![v, u] (zero_ne_one (α := Fin 2)))
    fin_cases i <;> rfl
  rw [h1, h2, h1, ← h2]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {e : OpenPartialHomeomorph (S × ℝ) M} {θ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}

/-- A closed two-form with a line field in its kernel does not change along the lines. -/
theorem IsSmoothChart.apply_eq (he : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) e)
    (hθ : IsSmoothForm (𝓡 3) θ) (hθ0 : extDeriv (𝓡 3) θ = 0)
    (hk : ∀ q ∈ e.source, ∀ u : EuclideanSpace ℝ (Fin 3), θ (e q)
      ![mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) e q ((0 : ℂ), (1 : ℝ)), u] = 0)
    {p : S} (hp : IsPreconnected {t | (p, t) ∈ e.source}) {t t' : ℝ} (ht : (p, t) ∈ e.source)
    (ht' : (p, t') ∈ e.source) (u v : ℂ) :
    θ (e (p, t)) ![mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (p, t) (u, (0 : ℝ)),
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (p, t) (v, (0 : ℝ))] =
    θ (e (p, t')) ![mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (p, t') (u, (0 : ℝ)),
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (p, t') (v, (0 : ℝ))] := by
  have hJ : IsOpen {t | (p, t) ∈ e.source} := e.open_source.preimage (by fun_prop)
  have key (t : ℝ) (ht : (p, t) ∈ e.source) : HasDerivAt (fun t => θ (e (p, t))
      ![mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (p, t) (u, (0 : ℝ)),
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (p, t) (v, (0 : ℝ))]) 0 t := by
    set φ := chartAt ℂ p
    have hφp : p ∈ φ.source := mem_chart_source ℂ p
    set K : ℂ × ℝ → S × ℝ := fun q => (φ.symm q.1, q.2)
    set q₀ : ℂ × ℝ := (φ p, t)
    have hK0 : K q₀ = (p, t) := Prod.ext (φ.left_inv hφp) rfl
    have hφ (w : ℂ) (hw : w ∈ φ.target) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm w :=
      contMDiffOn_chart_symm.contMDiffAt (φ.open_target.mem_nhds hw)
    have hKd (q : ℂ × ℝ) (hq : q.1 ∈ φ.target) : ContMDiffAt 𝓘(ℝ, ℂ × ℝ)
        (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞ K q :=
      ((hφ _ hq).comp q contDiff_fst.contMDiff.contMDiffAt).prodMk
        contDiff_snd.contMDiff.contMDiffAt
    have hKv (q : ℂ × ℝ) (hq : q.1 ∈ φ.target) (v : ℂ × ℝ) :
        mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) K q v =
          ((show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm q.1 v.1), v.2) := by
      have h1 := (((hφ _ hq).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
        (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).hasMFDerivAt).prodMk
          (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).hasMFDerivAt
      exact congrArg (fun L : ℂ × ℝ →L[ℝ] ℂ × ℝ => L v) h1.mfderiv
    have hev : ∀ᶠ q in 𝓝 q₀, q.1 ∈ φ.target ∧ K q ∈ e.source :=
      (continuousAt_fst.eventually (φ.open_target.mem_nhds (φ.map_source hφp))).and
        ((hKd q₀ (φ.map_source hφp)).continuousAt.eventually
          (e.open_source.mem_nhds (hK0 ▸ ht)))
    set ζ : ℂ × ℝ → (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
      pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (fun q => e (K q)) θ
    have hζ (q : ℂ × ℝ) (hq : q.1 ∈ φ.target ∧ K q ∈ e.source) (v w : ℂ × ℝ) : ζ q ![v, w] =
        θ (e (K q)) ![mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (K q)
          ((show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm q.1 v.1), v.2),
          mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (K q)
            ((show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm q.1 w.1), w.2)] := by
      have h1 (v : ℂ × ℝ) : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (fun q => e (K q)) q v =
          mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (K q)
            ((show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm q.1 v.1), v.2) := by
        rw [← hKv q hq.1 v]
        exact mfderiv_comp_apply (I := 𝓘(ℝ, ℂ × ℝ)) (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (I'' := 𝓡 3)
          (g := e) (f := K) q ((he.eventually_contMDiffAt hq.2).self_of_nhds.mdifferentiableAt
            (by simp)) ((hKd q hq.1).mdifferentiableAt (by simp)) v
      refine congrArg (θ (e (K q))) (funext fun i => ?_)
      fin_cases i
      exacts [h1 v, h1 w]
    have hG : ∀ᶠ q in 𝓝 q₀, ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (fun q => e (K q)) q := by
      filter_upwards [hev] with q hq
      exact (he.eventually_contMDiffAt hq.2).self_of_nhds.comp q (hKd q hq.1)
    have hζd : DifferentiableAt ℝ ζ q₀ := by
      have h := contDiffWithinAt_formInChart_pullback hG (hθ.contDiffWithinAt _)
      rw [formInChart_modelSpace, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ,
        extChartAt_model_space_eq_id] at h
      exact h.differentiableAt (by simp)
    have hζ0 : _root_.extDeriv ζ q₀ = 0 := by
      rw [← extDeriv_self]
      refine (extDeriv_pullback_apply hG (hθ.differentiableWithinAt _)).trans ?_
      rw [hθ0]
      rfl
    have hφs := (mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) p).symm.mfderiv_surjective
      (φ.map_source hφp)
    obtain ⟨u₀, hu⟩ := hφs u
    obtain ⟨v₀, hv⟩ := hφs v
    have h1 := fderiv_apply_of_kernel (t := ((0, 1) : ℂ × ℝ)) hζd hζ0 (by
      filter_upwards [hev] with q hq w
      rw [hζ q hq]
      refine Eq.trans (congrArg (θ (e (K q))) ?_) (hk (K q) hq.2 (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
        (𝓡 3) e (K q) ((show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm q.1 w.1), w.2)))
      exact congrArg (fun a : ℂ => ![mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (K q) (a, (1 : ℝ)),
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (K q)
          ((show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm q.1 w.1), w.2)])
            (map_zero _)) (u₀, 0) (v₀, 0)
    have h2 : DifferentiableAt ℝ (fun q => ζ q ![((u₀, 0) : ℂ × ℝ), (v₀, 0)]) q₀ := by
      fun_prop
    have h3 : HasDerivAt (fun t : ℝ => (φ p, t)) ((0, 1) : ℂ × ℝ) t :=
      (hasDerivAt_const t _).prodMk (hasDerivAt_id t)
    have h4 := h2.hasFDerivAt.comp_hasDerivAt t h3
    rw [h1] at h4
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [h3.continuousAt.eventually hev] with t' ht'
    have h5 (q : S × ℝ) (hq : q = K (φ p, t')) : θ (e q)
        ![mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) e q (u, (0 : ℝ)),
          mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) e q (v, (0 : ℝ))] =
        ζ (φ p, t') ![((u₀, 0) : ℂ × ℝ), (v₀, 0)] := by
      rw [hζ _ ht', hq, ← hu, ← hv]
    exact h5 (p, t') (Prod.ext (φ.left_inv hφp).symm rfl)
  exact hJ.is_const_of_deriv_eq_zero hp
    (fun t ht => (key t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (key t ht).deriv) ht ht'

end SeibergWitten.HeegaardPlug
