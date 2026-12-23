/-
A four-space in ℂ³ which crosses the real three-space.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.FlatClosedPart
import Canon.Lemmas.SkeinCount.FlatModel
import Canon.Manifold.Intersection

/-!
# A four-space that crosses `ℝ³`

The four-space `{x₁ = y₂, x₂ = y₁}` of `ℂ³` is transverse to `ℝ³`, which it meets in the third axis.

## Main definition

* `SkeinsOnBranes.Flat.crossing`: the four-space.
-/

open Set
open SkeinCount.Flat (Part contMDiff_part_val)
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.Flat

/-- The coordinates of the four-space, in terms of `exp x₁`, `y₁`, `x₃` and `y₃`. -/
def crossingFun (v : EuclideanSpace ℝ (Fin 4)) : Fin 3 → ℂ :=
  ![⟨Real.log (v 0), v 1⟩, ⟨v 1, Real.log (v 0)⟩, ⟨v 2, v 3⟩]

/-- The four-space `{x₁ = y₂, x₂ = y₁}` of `ℂ³`, with the open half-space for domain. -/
def crossing (v : Part) : Fin 3 → ℂ :=
  crossingFun v.1.val

theorem hasFDerivAt_crossingFun {v : EuclideanSpace ℝ (Fin 4)} (hv : 0 < v 0)
    (u : EuclideanSpace ℝ (Fin 4)) : ∃ D : EuclideanSpace ℝ (Fin 4) →L[ℝ] Fin 3 → ℂ,
      HasFDerivAt crossingFun D v ∧
        D u = ![⟨(v 0)⁻¹ * u 0, u 1⟩, ⟨u 1, (v 0)⁻¹ * u 0⟩, ⟨u 2, u 3⟩] := by
  let p (k : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj k
  let D (a b : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp (a.prod b)
  have hp (k : Fin 4) : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 4) => w k) (p k) v :=
    (p k).hasFDerivAt
  have hl := (hp 0).log hv.ne'
  have hc {f g : EuclideanSpace ℝ (Fin 4) → ℝ} {f' g' : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ}
      (hf : HasFDerivAt f f' v) (hg : HasFDerivAt g g' v) :
      HasFDerivAt (fun w => (⟨f w, g w⟩ : ℂ)) (D f' g') v :=
    Complex.equivRealProdCLM.symm.hasFDerivAt.comp v (hf.prodMk hg)
  refine ⟨ContinuousLinearMap.pi ![D ((v 0)⁻¹ • p 0) (p 1), D (p 1) ((v 0)⁻¹ • p 0), D (p 2) (p 3)],
    hasFDerivAt_pi.2 fun k => ?_, ?_⟩
  · fin_cases k
    exacts [hc hl (hp 1), hc (hp 1) hl, hc (hp 2) (hp 3)]
  · funext k
    fin_cases k <;> apply Complex.ext <;> simp [D, p]

theorem contMDiff_crossing : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) ∞ crossing := by
  intro v
  have hp (k : Fin 4) : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 4) => w k) v.1.val :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt
  have hl := (hp 0).log (show 0 < v.1.val 0 from v.2).ne'
  have hc {f g : EuclideanSpace ℝ (Fin 4) → ℝ} (hf : ContDiffAt ℝ ∞ f v.1.val)
      (hg : ContDiffAt ℝ ∞ g v.1.val) : ContDiffAt ℝ ∞ (fun w => (⟨f w, g w⟩ : ℂ)) v.1.val :=
    Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp _ (hf.prodMk hg)
  have h : ContDiffAt ℝ ∞ crossingFun v.1.val := contDiffAt_pi.2 fun k => by
    fin_cases k
    · exact hc hl (hp 1)
    · exact hc (hp 1) hl
    · exact hc (hp 2) (hp 3)
  exact h.contMDiffAt.comp v (contMDiff_part_val v)

/-- The four-space is closed: its coordinates are continuous on all of `ℂ³`. -/
theorem isProperMap_crossing : IsProperMap crossing := by
  let r (z : Fin 3 → ℂ) : Part :=
    ⟨⟨WithLp.toLp 2 ![Real.exp (z 0).re, (z 0).im, (z 2).re, (z 2).im], (Real.exp_pos _).le⟩,
      Real.exp_pos _⟩
  have hr : Continuous r := by
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)).subtype_mk _
      |>.subtype_mk _
    fin_cases k <;> simp <;> fun_prop
  refine (Function.LeftInverse.isClosedEmbedding (f := r) (fun v => ?_) hr
    contMDiff_crossing.continuous).isProperMap
  refine Subtype.ext (Subtype.ext (PiLp.ext fun k => ?_))
  fin_cases k <;> simp [r, crossing, crossingFun, Real.exp_log (show 0 < v.1.val 0 from v.2)]

theorem mfderiv_crossing_apply (v : Part) (u : EuclideanSpace ℝ (Fin 4)) :
    (show Fin 3 → ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) crossing v u) =
      ![⟨(v.1.val 0)⁻¹ * u 0, u 1⟩, ⟨u 1, (v.1.val 0)⁻¹ * u 0⟩, ⟨u 2, u 3⟩] := by
  obtain ⟨D, hD, hu⟩ := hasFDerivAt_crossingFun v.2 u
  have h2 := ((𝓡∂ 4).hasMFDerivAt (x := v.1)).comp v
    ((contMDiff_subtype_val (I := 𝓡∂ 4) (n := ∞) (U := Part)).mdifferentiable (by simp)
      v).hasMFDerivAt
  rw [Manifold.mfderiv_opens_subtype_val] at h2
  exact (DFunLike.congr_fun ((HasFDerivAt.hasMFDerivAt hD).comp v h2).mfderiv u).trans hu

/-- The four-space is transverse to `ℝ³`. -/
theorem surjective_sumDeriv_crossing (v : Part) (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Surjective (Manifold.sumDeriv (𝓡∂ 4) (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) crossing real v x) := by
  intro z
  have hv : 0 < v.1.val 0 := v.2
  let u : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![v.1.val 0 * (z 1).im, (z 0).im, 0, (z 2).im]
  refine ⟨(u, WithLp.toLp 2 ![(z 0).re - (z 1).im, (z 1).re - (z 0).im, (z 2).re]), ?_⟩
  have h3 : mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real x = real := by
    rw [mfderiv_eq_fderiv]
    exact real.fderiv
  refine (congrArg₂ (fun (a : Fin 3 → ℂ) (b : EuclideanSpace ℝ (Fin 3) →L[ℝ] Fin 3 → ℂ) => a + b _)
    (mfderiv_crossing_apply v u) h3).trans ?_
  funext k
  rw [Pi.add_apply, real_apply]
  fin_cases k <;> apply Complex.ext <;> simp [u, hv.ne']

/-- The two half-spaces over `ℝ³`, with the four-space added, are transverse to `ℝ³` away from their
boundary. -/
theorem surjective_sumDeriv_crossed (w : Chain ⊕ Part) (hw : w ∉ range (Sum.inl ∘ boundaryParam))
    (m : EuclideanSpace ℝ (Fin 3)) (h : Sum.elim chainMap crossing w = real m) :
    Function.Surjective (Manifold.sumDeriv (𝓡∂ 4) (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (Sum.elim chainMap crossing)
      real w m) := by
  rcases w with w | w
  · exact absurd ⟨m, h.symm⟩ (chainMap_notMem w fun ⟨m, hm⟩ => hw ⟨m, congrArg Sum.inl hm⟩)
  · refine (congrArg Function.Surjective ?_).mpr (surjective_sumDeriv_crossing w m)
    exact congrArg (fun a : EuclideanSpace ℝ (Fin 4) →L[ℝ] (Fin 3 → ℂ) => ⇑(LinearMap.coprod
      a.toLinearMap (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real m).toLinearMap))
        (Manifold.mfderiv_comp_inr (Sum.elim chainMap crossing) w).symm

end SkeinsOnBranes.Flat
