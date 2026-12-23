import Canon.Other.Proofs.Lemmas.Analysis.InvolutionFixedPoint
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# A disc round an isolated fixed point of an involution of a surface

The difference of a chart and its composite with the involution is a chart in which the
involution is the half turn.

## Main results

* `Canon.exists_halfTurn_chart`
-/

noncomputable section

open Filter Set Metric
open scoped Manifold ContDiff Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]

/-- An isolated fixed point of a smooth involution of a surface has arbitrarily small discs on
which the involution is the half turn. -/
theorem exists_halfTurn_chart {σ : M → M} (hσ : ContMDiff (𝓡 2) (𝓡 2) ∞ σ)
    (hinv : Function.Involutive σ) {x : M} (hx : σ x = x)
    (hiso : ∀ᶠ y in 𝓝 x, σ y = y → y = x) {O : Set M} (hO : O ∈ 𝓝 x) :
    ∃ (c : OpenPartialHomeomorph M ℂ) (r : ℝ), x ∈ c.source ∧ c.source ⊆ O ∧ c x = 0 ∧
      c.target = ball 0 r ∧ ∀ y ∈ c.source, σ y ∈ c.source ∧ c (σ y) = -c y := by
  set ψ := chartAt (EuclideanSpace ℝ (Fin 2)) x with hψdef
  have hxψ : x ∈ ψ.source := mem_chart_source _ x
  -- the involution in the chart
  set s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := ψ ∘ σ ∘ ψ.symm with hsdef
  set a := ψ x with hadef
  have hψa : ψ.symm a = x := ψ.left_inv hxψ
  have hsa : s a = a := by simp [hsdef, ← hadef, hψa, hx]
  have hev : ∀ᶠ u in 𝓝 a, u ∈ ψ.target ∧ σ (ψ.symm u) ∈ ψ.source := by
    refine Eventually.and (ψ.open_target.mem_nhds (ψ.map_source hxψ)) ?_
    exact ((hσ.continuous.tendsto' x x hx).comp (hψa ▸ ψ.continuousAt_symm (ψ.map_source hxψ)))
      |>.eventually (ψ.open_source.mem_nhds hxψ)
  have hs : ContDiffAt ℝ 1 s a := by
    have h := ((contMDiffAt_iff_of_mem_source (x := x) (y := x) (x' := x)
      (mem_chart_source _ x) (by rw [hx]; exact mem_chart_source _ x)).1 (hσ x)).2
    simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ]
      at h
    exact h.of_le (by simp)
  have hss : ∀ᶠ u in 𝓝 a, s (s u) = u := hev.mono fun u hu => by
    simp only [hsdef, Function.comp_apply, ψ.left_inv hu.2, hinv _, ψ.right_inv hu.1]
  have hsiso : ∀ᶠ u in 𝓝 a, s u = u → u = a := by
    have := (hψa ▸ ψ.continuousAt_symm (ψ.map_source hxψ) :
      Tendsto ψ.symm (𝓝 a) (𝓝 x)).eventually hiso
    filter_upwards [hev, this] with u hu hu' he
    have e : σ (ψ.symm u) = ψ.symm u := by
      rw [← ψ.left_inv hu.2]
      exact congrArg ψ.symm he
    rw [← ψ.right_inv hu.1, hu' e]
  have hd := fderiv_eq_neg_id_of_involutive hs hss hsa hsiso
  -- the difference linearises
  set g : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun u => Complex.orthonormalBasisOneI.repr.symm ((1 / 2 : ℝ) • (u - s u)) with hgdef
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  have hg : HasStrictFDerivAt g (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) a := by
    have h1 := ((hasStrictFDerivAt_id a).sub (hs.hasStrictFDerivAt one_ne_zero)).const_smul
      (1 / 2 : ℝ)
    have h2 := (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).hasStrictFDerivAt.comp a h1
    refine h2.congr_fderiv ?_
    ext v
    simp [hd, ← two_smul ℝ, smul_smul]
  let e := hg.toOpenPartialHomeomorph g
  have hge : ∀ u, e u = g u := congrFun hg.toOpenPartialHomeomorph_coe
  have hae : a ∈ e.source := hg.mem_toOpenPartialHomeomorph_source
  -- restrict to an invariant neighbourhood
  set c₀ := ψ.trans e with hc₀
  obtain ⟨O', hO'O, hO', hxO'⟩ := mem_nhds_iff.1 hO
  set W : Set M := (c₀.source ∩ O') ∩ σ ⁻¹' (c₀.source ∩ O') with hW
  have hWo : IsOpen W := (c₀.open_source.inter hO').inter
    ((c₀.open_source.inter hO').preimage hσ.continuous)
  have hxc : x ∈ c₀.source := ⟨hxψ, hae⟩
  have hxW : x ∈ W := ⟨⟨hxc, hxO'⟩, by simp [hx, hxc, hxO']⟩
  set c₁ := c₀.restrOpen W hWo with hc₁
  have hodd : ∀ y ∈ W, σ y ∈ W ∧ c₁ (σ y) = -c₁ y := fun y hy => by
    refine ⟨⟨hy.2, by simpa [hinv y] using hy.1⟩, ?_⟩
    show e (ψ (σ y)) = -e (ψ y)
    have h1 : s (ψ y) = ψ (σ y) := by simp [hsdef, ψ.left_inv hy.1.1.1]
    have h2 : s (ψ (σ y)) = ψ y := by simp [hsdef, ψ.left_inv hy.2.1.1, hinv y]
    rw [hge, hge, hgdef]
    simp only [h1, h2]
    rw [← map_neg, ← smul_neg, neg_sub]
  have hx0 : c₁ x = 0 := by
    show e (ψ x) = 0
    simp [hge, hgdef, ← hadef, hsa]
  have hxs : x ∈ c₁.source := ⟨hxc, hxW⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (c₁.open_target.mem_nhds (c₁.map_source hxs))
  rw [hx0] at hball
  refine ⟨(c₁.trans (OpenPartialHomeomorph.ofSet (ball (0 : ℂ) r) isOpen_ball)), r,
    ⟨hxs, by simp [hx0, hr]⟩, fun y hy => hO'O hy.1.2.1.2, ?_, ?_, ?_⟩
  · simpa using hx0
  · ext z
    simp only [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.ofSet_target,
      OpenPartialHomeomorph.ofSet_symm, OpenPartialHomeomorph.ofSet_apply, mem_inter_iff,
      mem_preimage, id_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, hball h⟩⟩
  · rintro y ⟨hy, hyr⟩
    obtain ⟨hσy, he⟩ := hodd y hy.2
    refine ⟨⟨⟨hy.2.2.1, hσy⟩, ?_⟩, by simpa using he⟩
    simpa [he] using hyr

end Canon

end
