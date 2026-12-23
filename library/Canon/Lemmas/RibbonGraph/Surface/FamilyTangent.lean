/-
Images of a tangent vector along a smooth family of maps of a surface.
-/
import Canon.RibbonGraph.Surface.Diagram
import Canon.Lemmas.RibbonGraph.Surface.Motion

/-!
# Tangent vectors along a family of maps of a surface

## Main statements

* `RibbonGraphB.SkeinCat.contMDiff_tangent_of_family`: the images of one tangent vector under the
  maps of a smooth family, taken at a smooth time, form a smooth curve of the tangent bundle.
* `RibbonGraphB.SkeinCat.linearIndependent_of_snd_ne_zero`: such a vector, if non-zero, is
  independent of every vector with a component along the line.
-/

open Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

namespace SkeinCat

/-- Along a smooth family of maps of a surface, in a smooth time, the images of a tangent vector
form a smooth curve of the tangent bundle. -/
theorem contMDiff_tangent_of_family [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] {σ : ℝ → M → M}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × M => σ z.1 z.2))
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun s => (⟨σ (τ s) ξ.proj, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ (τ s)) ξ.proj ξ.snd⟩ :
        TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).tangent.prod 𝓘(ℝ, ℝ × ℝ).tangent) ∞
      (fun s : ℝ => (((⟨τ s, (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)), ξ)) := by
    refine ContMDiff.prodMk ?_ contMDiff_const
    exact (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)).comp
      hτ.contMDiff
  have h2 := (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ)
    (I' := 𝓘(ℝ, ℝ × ℝ)) (M' := M) (n := ∞)).comp h1
  have h3 := (hσ.contMDiff_tangentMap (m := ∞) le_rfl).comp h2
  convert h3 using 1
  funext s
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ)
      (fun z : ℝ × M => σ z.1 z.2) (τ s, ξ.proj) := hσ.mdifferentiableAt (by simp)
  have key := mfderiv_prod_eq_add_apply (v := (((0 : ℝ), (ξ.snd : ℝ × ℝ)) : ℝ × ℝ × ℝ)) hd
  have h0 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun z : ℝ => σ z ξ.proj) (τ s)) (0 : ℝ) = 0 :=
    map_zero _
  have h4 : (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ)
      (fun z : ℝ × M => σ z.1 z.2) (τ s, ξ.proj)) ((0 : ℝ), ξ.snd) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ (τ s)) ξ.proj) ξ.snd :=
    key.trans ((congrArg (· + _) h0).trans (zero_add _))
  exact congrArg (fun w => (⟨σ (τ s) ξ.proj, w⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) h4.symm

/-- A vector with a component along the line and a non-zero vector along the surface are
linearly independent. -/
theorem linearIndependent_of_snd_ne_zero {τ : ℝ × ℝ × ℝ} (hτ : τ.2.2 ≠ 0) {v : ℝ × ℝ}
    (hv : v ≠ 0) : LinearIndependent ℝ ![τ, (v.1, v.2, (0 : ℝ))] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h3 : a * τ.2.2 = 0 := by
    have := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hab
    simpa using this
  have ha : a = 0 := (mul_eq_zero.1 h3).resolve_right hτ
  subst ha
  refine ⟨rfl, ?_⟩
  by_contra hb
  apply hv
  have h1 := congrArg (fun z : ℝ × ℝ × ℝ => z.1) hab
  have h2 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hab
  simp only [zero_smul, zero_add, Prod.smul_mk, smul_eq_mul] at h1 h2
  exact Prod.ext ((mul_eq_zero.1 h1).resolve_left hb) ((mul_eq_zero.1 h2).resolve_left hb)

end SkeinCat

end RibbonGraphB
