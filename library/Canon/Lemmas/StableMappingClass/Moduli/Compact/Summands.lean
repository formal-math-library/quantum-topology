/-
Coordinates and maps on disjoint unions.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.DisjointUnion

/-!
# Maps on disjoint unions of Riemann surfaces

A coordinate of a summand is one of the disjoint union, and a map that is almost conformal on a
summand is so on the union.

## Main results

* `StableMappingClass.Moduli.lift_sigmaMk_mem_maximalAtlas`
* `StableMappingClass.Moduli.contMDiffAt_and_hasDilatationLE_sigmaMk`
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

attribute [local instance] sigmaChartedSpace riemannSurface_sigma

variable {ι : Type*} {X : ι → Type*} [∀ v, TopologicalSpace (X v)] [∀ v, ChartedSpace ℂ (X v)]
  [∀ v, RiemannSurface (X v)]

/-- A coordinate of a summand, carried to the disjoint union, is a coordinate there. -/
theorem lift_sigmaMk_mem_maximalAtlas {v : ι} {e : OpenPartialHomeomorph (X v) ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (X v)) :
    e.lift_openEmbedding (IsOpenEmbedding.sigmaMk (i := v)) ∈
      IsManifold.maximalAtlas 𝓘(ℂ) ω (Σ w, X w) := by
  rw [IsManifold.mem_maximalAtlas_iff]
  intro e' he'
  obtain ⟨w, f, hf, rfl⟩ := mem_iUnion.1 he'
  by_cases h : v = w
  · subst h
    rw [OpenPartialHomeomorph.lift_openEmbedding_trans,
      OpenPartialHomeomorph.lift_openEmbedding_trans]
    exact ⟨IsManifold.compatible_of_mem_maximalAtlas he (IsManifold.subset_maximalAtlas hf),
      IsManifold.compatible_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hf) he⟩
  · constructor <;> refine ContDiffGroupoid.mem_of_source_eq_empty _ (eq_empty_of_forall_notMem ?_)
    · rintro x ⟨-, hx⟩
      obtain ⟨y, -, hy⟩ := hx
      exact h (congrArg Sigma.fst hy).symm
    · rintro x ⟨-, hx⟩
      obtain ⟨y, -, hy⟩ := hx
      exact h (congrArg Sigma.fst hy)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- A map that is `C¹` of dilatation at most `ε` on a summand is so on the disjoint union. -/
theorem contMDiffAt_and_hasDilatationLE_sigmaMk {f : (Σ w, X w) → Y} {v : ι} {x : X v} {ε : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun y => f ⟨v, y⟩) x)
    (hd : HasDilatationLE (fun y => f ⟨v, y⟩) {x} ε) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f ⟨v, x⟩ ∧ HasDilatationLE f {(⟨v, x⟩ : Σ w, X w)} ε := by
  have : Nonempty (X v) := ⟨x⟩
  have he : IsOpenEmbedding (Sigma.mk v : X v → Σ w, X w) := IsOpenEmbedding.sigmaMk
  have hn : range (Sigma.mk v : X v → Σ w, X w) ∈ 𝓝 (⟨v, x⟩ : Σ w, X w) :=
    he.isOpen_range.mem_nhds (mem_range_self x)
  set π := invFun (Sigma.mk v : X v → Σ w, X w)
  have hinv : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) π (range (Sigma.mk v : X v → Σ w, X w)) :=
    mdifferentiableOn_invFun (mdifferentiable_sigmaMk v) he
  have hπx : π ⟨v, x⟩ = x := leftInverse_invFun he.injective x
  have heq : f =ᶠ[𝓝 (⟨v, x⟩ : Σ w, X w)] (fun y => f ⟨v, y⟩) ∘ π := by
    filter_upwards [hn] with p hp
    exact congrArg f (invFun_eq (f := Sigma.mk v) hp).symm
  have c1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 π ⟨v, x⟩ :=
    ((contMDiffOn_real_of_mdifferentiableOn he.isOpen_range hinv).of_le
      (by exact_mod_cast le_top)).contMDiffAt hn
  have d1 : HasDilatationLE π {(⟨v, x⟩ : Σ w, X w)} 0 :=
    hasDilatationLE_of_leftInverse (g := Sigma.mk v) le_rfl
      (by rintro _ rfl; exact hinv.mdifferentiableAt hn)
      (by rintro _ rfl; exact mdifferentiable_sigmaMk v _)
      (by rintro _ rfl; filter_upwards [hn] with p hp using invFun_eq (f := Sigma.mk v) hp)
  have c2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun y => f ⟨v, y⟩) (π ⟨v, x⟩) := hπx.symm ▸ hf
  refine ⟨(c2.comp _ c1).congr_of_eventuallyEq heq, fun y hy L hL => ?_⟩
  obtain rfl : y = ⟨v, x⟩ := hy
  have h2 := HasDilatationLE.comp (k := fun y => f ⟨v, y⟩) (δ := ε)
    (by rw [image_singleton, hπx]; exact hd) d1
    (fun z hz => by rw [hz]; exact c1.mdifferentiableAt one_ne_zero)
    (fun z hz => by rw [hz]; exact c2.mdifferentiableAt one_ne_zero) (by simp)
  rw [heq.mfderiv_eq] at hL
  simpa using h2 _ rfl L hL

end StableMappingClass.Moduli
