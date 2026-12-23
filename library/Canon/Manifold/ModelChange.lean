import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Changing the model space of a manifold

A charted space `M` over a model space `H` is turned into a charted space over another model
space `H'` by following every chart with a partial homeomorphism `ψ : H → H'`. The result is the
type synonym `Manifold.ModelChange ψ M h`; it carries the topology of `M`.

When `ψ` is `C^n` in both directions with respect to models with corners `I` on `H` and `I'` on
`H'`, the new charts make a `C^n` manifold over `I'` out of a `C^n` manifold over `I`
(`Manifold.ModelChange.isManifold`), and the identity map is a diffeomorphism between the two
(`Manifold.ModelChange.diffeomorph`), which carries the boundary to the boundary
(`Manifold.ModelChange.boundary_eq`).

`Manifold.contMDiffOn_of_model_eq` is a criterion for the smoothness hypotheses on `ψ`.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']

/-- The type `M`, to be charted over the model space `H'` instead of `H`: every chart of `M` is
followed by the partial homeomorphism `ψ` between the two model spaces. The hypothesis says that
the preferred chart at each point sends that point into the source of `ψ`. -/
def ModelChange (ψ : OpenPartialHomeomorph H H') (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (_h : ∀ x : M, chartAt H x x ∈ ψ.source) : Type _ :=
  M

namespace ModelChange

variable (ψ : OpenPartialHomeomorph H H') (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  (h : ∀ x : M, chartAt H x x ∈ ψ.source)

/-- The identity of `M`, as a bijection onto `ModelChange ψ M h`. -/
def equiv : M ≃ ModelChange ψ M h where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl

instance instTopologicalSpace : TopologicalSpace (ModelChange ψ M h) :=
  inferInstanceAs (TopologicalSpace M)

/-- The charts of `ModelChange ψ M h`: those of `M` followed by `ψ`. -/
instance instChartedSpace : ChartedSpace H' (ModelChange ψ M h) where
  atlas := (fun e : OpenPartialHomeomorph M H => e ≫ₕ ψ) '' atlas H M
  chartAt x := chartAt H (M := M) x ≫ₕ ψ
  mem_chart_source x := ⟨mem_chart_source H (M := M) x, h x⟩
  chart_mem_atlas x := ⟨_, chart_mem_atlas H (M := M) x, rfl⟩

/-- The identity of `M`, as a homeomorphism onto `ModelChange ψ M h`. -/
def homeomorph : M ≃ₜ ModelChange ψ M h where
  toEquiv := equiv ψ M h
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

instance [T2Space M] : T2Space (ModelChange ψ M h) :=
  inferInstanceAs (T2Space M)

instance [CompactSpace M] : CompactSpace (ModelChange ψ M h) :=
  inferInstanceAs (CompactSpace M)

instance [SecondCountableTopology M] : SecondCountableTopology (ModelChange ψ M h) :=
  inferInstanceAs (SecondCountableTopology M)

instance [ConnectedSpace M] : ConnectedSpace (ModelChange ψ M h) :=
  inferInstanceAs (ConnectedSpace M)

instance [PathConnectedSpace M] : PathConnectedSpace (ModelChange ψ M h) :=
  inferInstanceAs (PathConnectedSpace M)

instance [SimplyConnectedSpace M] : SimplyConnectedSpace (ModelChange ψ M h) :=
  inferInstanceAs (SimplyConnectedSpace M)

instance [LocallyCompactSpace M] : LocallyCompactSpace (ModelChange ψ M h) :=
  inferInstanceAs (LocallyCompactSpace M)

instance [IsEmpty M] : IsEmpty (ModelChange ψ M h) :=
  inferInstanceAs (IsEmpty M)

instance [Nonempty M] : Nonempty (ModelChange ψ M h) :=
  inferInstanceAs (Nonempty M)

variable {ψ M h}

/-- The preferred chart of `ModelChange ψ M h` at a point is the one of `M`, followed by `ψ`. -/
theorem chartAt_eq (x : ModelChange ψ M h) :
    chartAt H' x = chartAt H (M := M) x ≫ₕ ψ :=
  rfl

/-- The atlas of `ModelChange ψ M h` consists of the charts of `M`, each followed by `ψ`. -/
theorem mem_atlas_iff {e : OpenPartialHomeomorph (ModelChange ψ M h) H'} :
    e ∈ atlas H' (ModelChange ψ M h) ↔ ∃ e₀ ∈ atlas H M, e₀ ≫ₕ ψ = e :=
  Iff.rfl

/-- The source of the preferred chart of `ModelChange ψ M h` at a point. -/
theorem chartAt_source (x : ModelChange ψ M h) :
    (chartAt H' x).source = (chartAt H (M := M) x).source ∩ chartAt H (M := M) x ⁻¹' ψ.source :=
  rfl

/-- The target of the preferred chart of `ModelChange ψ M h` at a point. -/
theorem chartAt_target (x : ModelChange ψ M h) :
    (chartAt H' x).target = ψ.target ∩ ψ.symm ⁻¹' (chartAt H (M := M) x).target :=
  rfl

end ModelChange

section Smooth

variable {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'} {n : WithTop ℕ∞}

/-- A map `f : H → H'` between model spaces is `C^n` on `s` as soon as, read through the models
with corners, it is given on `s` by a map `Φ : E → E'` that is `C^n` on a set containing the
image of `s`. -/
theorem contMDiffOn_of_model_eq {f : H → H'} {s : Set H} {Φ : E → E'} {U : Set E}
    (hc : ContinuousOn f s) (hΦ : ContDiffOn 𝕜 n Φ U) (hU : I '' s ⊆ U)
    (hf : ∀ x ∈ s, I' (f x) = Φ (I x)) : ContMDiffOn I I' n f s := by
  intro x hx
  rw [contMDiffWithinAt_iff]
  refine ⟨hc x hx, ?_⟩
  have hsub : (extChartAt I x).symm ⁻¹' s ∩ range I ⊆ U := by
    rintro y ⟨hy, z, rfl⟩
    refine hU ⟨z, ?_, rfl⟩
    simpa [chartAt_self_eq] using hy
  refine ((hΦ (I x) (hU ⟨x, hx, rfl⟩)).mono hsub).congr ?_ ?_
  · rintro y ⟨hy, z, rfl⟩
    have hz : z ∈ s := by simpa [chartAt_self_eq] using hy
    simpa [chartAt_self_eq] using hf z hz
  · simpa [chartAt_self_eq] using hf x hx

/-- A map `f : H → H'` between model spaces is `C^n` on `s` as soon as it is continuous on `s`
and its expression through the models with corners is `C^n` on the corresponding set. -/
theorem contMDiffOn_of_contDiffOn_model {f : H → H'} {s : Set H} (hc : ContinuousOn f s)
    (hf : ContDiffOn 𝕜 n (I' ∘ f ∘ I.symm) (I.symm ⁻¹' s ∩ range I)) : ContMDiffOn I I' n f s :=
  contMDiffOn_of_model_eq hc hf
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨by simpa using hx, mem_range_self x⟩)
    fun x _ => by simp

namespace ModelChange

/-- Conjugating a `C^n` transition map of the model space `H` by a partial homeomorphism
`ψ : H → H'` that is `C^n` in both directions gives a `C^n` transition map of `H'`. -/
theorem conj_mem_contDiffGroupoid {ψ : OpenPartialHomeomorph H H'}
    (hψ : ContMDiffOn I I' n ψ ψ.source) (hψ' : ContMDiffOn I' I n ψ.symm ψ.target)
    {T : OpenPartialHomeomorph H H} (hT : T ∈ contDiffGroupoid n I) :
    ψ.symm ≫ₕ T ≫ₕ ψ ∈ contDiffGroupoid n I' := by
  have key : ∀ S : OpenPartialHomeomorph H H, S ∈ contDiffGroupoid n I →
      ContMDiffOn I' I' n (ψ.symm ≫ₕ S ≫ₕ ψ) (ψ.symm ≫ₕ S ≫ₕ ψ).source := by
    intro S hS
    have h1 : ContMDiffOn I I' n (ψ ∘ S) (S.source ∩ S ⁻¹' ψ.source) :=
      hψ.comp ((contMDiffOn_of_mem_contDiffGroupoid hS).mono inter_subset_left) fun x hx => hx.2
    have h2 : ContMDiffOn I' I n ψ.symm (ψ.symm ≫ₕ S ≫ₕ ψ).source :=
      hψ'.mono fun x hx => hx.1
    exact h1.comp h2 fun x hx => hx.2
  have hF := key T hT
  have hF' := key T.symm ((contDiffGroupoid n I).symm hT)
  have hmax : ψ.symm ≫ₕ T ≫ₕ ψ ∈ IsManifold.maximalAtlas I' n H' := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ hF ?_
    have hsymm : (ψ.symm ≫ₕ T ≫ₕ ψ).symm = ψ.symm ≫ₕ T.symm ≫ₕ ψ := by
      simp [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    have hts : (ψ.symm ≫ₕ T ≫ₕ ψ).target = (ψ.symm ≫ₕ T.symm ≫ₕ ψ).source := by
      rw [← hsymm]; rfl
    rw [hsymm, hts]
    exact hF'
  have := (contDiffGroupoid n I').compatible_of_mem_maximalAtlas
    (contDiffGroupoid n I').id_mem_maximalAtlas hmax
  simpa using this

/-- The transition map between two charts that are both followed by `ψ` is the transition map
between the charts, conjugated by `ψ`. -/
theorem trans_symm_trans_trans {M : Type*} [TopologicalSpace M]
    (e₁ e₂ : OpenPartialHomeomorph M H) (ψ : OpenPartialHomeomorph H H') :
    (e₁ ≫ₕ ψ).symm ≫ₕ (e₂ ≫ₕ ψ) = ψ.symm ≫ₕ (e₁.symm ≫ₕ e₂) ≫ₕ ψ := by
  simp [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]

variable (I I') in
/-- If `ψ` is `C^n` in both directions and `M` is a `C^n` manifold over `I`, then
`ModelChange ψ M h` is a `C^n` manifold over `I'`. -/
theorem isManifold {ψ : OpenPartialHomeomorph H H'}
    (hψ : ContMDiffOn I I' n ψ ψ.source) (hψ' : ContMDiffOn I' I n ψ.symm ψ.target)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
    (h : ∀ x : M, chartAt H x x ∈ ψ.source) : IsManifold I' n (ModelChange ψ M h) := by
  have : HasGroupoid (ModelChange ψ M h) (contDiffGroupoid n I') := by
    refine ⟨?_⟩
    rintro _ _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩
    have hT : e₁.symm ≫ₕ e₂ ∈ contDiffGroupoid n I :=
      (contDiffGroupoid n I).compatible he₁ he₂
    have := conj_mem_contDiffGroupoid hψ hψ' hT
    rw [← trans_symm_trans_trans] at this
    exact this
  exact IsManifold.mk' I' n _

variable (I I') in
/-- The identity of `M` is `C^n` from `M` (over `I`) to `ModelChange ψ M h` (over `I'`) and
back, when `ψ` is `C^n` in both directions. -/
theorem contMDiff_equiv {ψ : OpenPartialHomeomorph H H'}
    (hψ : ContMDiffOn I I' n ψ ψ.source) (hψ' : ContMDiffOn I' I n ψ.symm ψ.target)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
    (h : ∀ x : M, chartAt H x x ∈ ψ.source) :
    ContMDiff I I' n (equiv ψ M h) ∧ ContMDiff I' I n (equiv ψ M h).symm := by
  have := isManifold I I' hψ hψ' M h
  constructor
  · intro x
    let x' : ModelChange ψ M h := equiv ψ M h x
    have h1 : ContMDiffOn I I n (chartAt H x) (chartAt H x).source := contMDiffOn_chart
    have h2 : ContMDiffOn I' I' n (chartAt H' x').symm (chartAt H' x').target :=
      contMDiffOn_chart_symm
    have h3 : ContMDiffOn I I' n ((chartAt H' x').symm ∘ ψ ∘ chartAt H x) (chartAt H' x').source :=
      h2.comp (hψ.comp (h1.mono fun y hy => hy.1) fun y hy => hy.2)
        fun y hy => (chartAt H' x').map_source hy
    have h4 : ContMDiffOn I I' n (equiv ψ M h) (chartAt H' x').source :=
      h3.congr fun y hy => ((chartAt H' x').left_inv hy).symm
    exact h4.contMDiffAt ((chartAt H' x').open_source.mem_nhds (mem_chart_source H' x'))
  · intro x'
    let x : M := (equiv ψ M h).symm x'
    have h1 : ContMDiffOn I I n (chartAt H x).symm (chartAt H x).target := contMDiffOn_chart_symm
    have h2 : ContMDiffOn I' I' n (chartAt H' x') (chartAt H' x').source := contMDiffOn_chart
    have hmaps : ∀ y ∈ (chartAt H' x').source,
        chartAt H' x' y ∈ ψ.target ∩ ψ.symm ⁻¹' (chartAt H x).target :=
      fun y hy => (chartAt H' x').map_source hy
    have h3 : ContMDiffOn I' I n ((chartAt H x).symm ∘ ψ.symm ∘ chartAt H' x')
        (chartAt H' x').source :=
      h1.comp (hψ'.comp h2 fun y hy => (hmaps y hy).1) fun y hy => (hmaps y hy).2
    have h4 : ContMDiffOn I' I n (equiv ψ M h).symm (chartAt H' x').source :=
      h3.congr fun y hy => by
        have hy' : y ∈ (chartAt H x).source ∩ chartAt H x ⁻¹' ψ.source := hy
        change (equiv ψ M h).symm y = (chartAt H x).symm (ψ.symm (ψ (chartAt H x y)))
        rw [ψ.left_inv hy'.2, (chartAt H x).left_inv hy'.1]
        rfl
    exact h4.contMDiffAt ((chartAt H' x').open_source.mem_nhds (mem_chart_source H' x'))

variable (I I') in
/-- The identity of `M`, as a `C^n` diffeomorphism from `M` (over `I`) onto `ModelChange ψ M h`
(over `I'`), when `ψ` is `C^n` in both directions. -/
def diffeomorph {ψ : OpenPartialHomeomorph H H'}
    (hψ : ContMDiffOn I I' n ψ ψ.source) (hψ' : ContMDiffOn I' I n ψ.symm ψ.target)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
    (h : ∀ x : M, chartAt H x x ∈ ψ.source) : M ≃ₘ^n⟮I, I'⟯ ModelChange ψ M h where
  toEquiv := equiv ψ M h
  contMDiff_toFun := (contMDiff_equiv I I' hψ hψ' M h).1
  contMDiff_invFun := (contMDiff_equiv I I' hψ hψ' M h).2

/-- The diffeomorphism `M ≃ₘ ModelChange ψ M h` is the identity map. -/
theorem diffeomorph_apply {ψ : OpenPartialHomeomorph H H'}
    (hψ : ContMDiffOn I I' n ψ ψ.source) (hψ' : ContMDiffOn I' I n ψ.symm ψ.target)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
    (h : ∀ x : M, chartAt H x x ∈ ψ.source) (x : M) :
    diffeomorph I I' hψ hψ' M h x = equiv ψ M h x :=
  rfl

/-- Changing the model along a partial homeomorphism that is `C^n` in both directions, `n ≠ 0`,
keeps the boundary of the manifold. -/
theorem boundary_eq {ψ : OpenPartialHomeomorph H H'}
    (hψ : ContMDiffOn I I' n ψ ψ.source) (hψ' : ContMDiffOn I' I n ψ.symm ψ.target)
    (hn : n ≠ 0) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
    (h : ∀ x : M, chartAt H x x ∈ ψ.source) :
    I'.boundary (ModelChange ψ M h) = equiv ψ M h '' I.boundary M :=
  ((diffeomorph I I' hψ hψ' M h).image_boundary hn).symm

/-- Changing the model along a partial homeomorphism that is `C^n` in both directions, `n ≠ 0`,
keeps the interior of the manifold. -/
theorem interior_eq {ψ : OpenPartialHomeomorph H H'}
    (hψ : ContMDiffOn I I' n ψ ψ.source) (hψ' : ContMDiffOn I' I n ψ.symm ψ.target)
    (hn : n ≠ 0) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
    (h : ∀ x : M, chartAt H x x ∈ ψ.source) :
    I'.interior (ModelChange ψ M h) = equiv ψ M h '' I.interior M :=
  ((diffeomorph I I' hψ hψ' M h).image_interior hn).symm

end ModelChange

end Smooth

end Manifold
