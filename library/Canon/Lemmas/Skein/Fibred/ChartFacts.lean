/-
Fibre charts are open embeddings with a smooth inverse; velocities of shadows read in a fibre
chart.
-/
import Canon.Lemmas.Skein.Fibred.Crossings
import Canon.Lemmas.Skein.WideStrip
import Canon.Lemmas.Skein.Projections
import Canon.Lemmas.Reidemeister.RegularStability

/-!
# Facts on fibre charts

Let `ψ : ℝ³ → M` be a fibre chart of a map `p : M → F` over a chart `e` of `F`
(`Skein.Fibred.IsFibreChart`).  This file collects what every argument in a fibre chart uses.

## Main definitions and results

* `Skein.Fibred.IsFibreChart.isOpen_range`: the image of a fibre chart is open.
* `Skein.Fibred.IsFibreChart.mem_range_iff`: an interior point of `M` lies in the image of the
  fibre chart exactly if its shadow lies in the domain of `e`.
* `Skein.Fibred.fibreInv`: the inverse of a fibre chart, a map `M → ℝ³`;
  `Skein.Fibred.IsFibreChart.contMDiffAt_fibreInv`: it is smooth at the points of the image.
* `Skein.Fibred.IsFibreChart.chart_proj`: in the chart, `e ∘ p` is the vertical projection
  `Reidemeister.shadowL`.
* `Skein.Fibred.IsFibred.continuousOn`: a fibred map is continuous on the interior points.
* `Skein.Fibred.IsFibreChart.deriv_chart_shadow`: the velocity of the shadow of a curve, read in
  the chart `e`, is the vertical projection of the velocity of the curve read in the fibre chart.
* `Skein.Fibred.IsFibreChart.injective_mfderiv_comp_iff`: a curve `ψ ∘ Γ` has injective
  differential exactly where the velocity of `Γ` does not vanish.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- The inverse of an injective map `ψ : ℝ³ → M`, as a map defined on all of `M`: on the image of
`ψ` it is the inverse, elsewhere its values are not specified. -/
def fibreInv (ψ : EuclideanSpace ℝ (Fin 3) → M) : M → EuclideanSpace ℝ (Fin 3) :=
  Function.invFunOn ψ univ

namespace IsFibreChart

/-- A manifold with a fibre chart has a finite-dimensional model space. -/
theorem finiteDimensional (h : IsFibreChart o p e ψ) : FiniteDimensional ℝ E := by
  obtain ⟨B, -, -⟩ := h.preserves 0
  have B' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] E := B
  exact B'.finiteDimensional

/-- The image of a fibre chart is open. -/
theorem isOpen_range (h : IsFibreChart o p e ψ) : IsOpen (range ψ) :=
  h.isLocalDiffeomorph.isOpenMap.isOpen_range

/-- The inverse of a fibre chart is a left inverse. -/
theorem fibreInv_apply (h : IsFibreChart o p e ψ) (q : EuclideanSpace ℝ (Fin 3)) :
    fibreInv ψ (ψ q) = q :=
  h.injective.injOn.leftInvOn_invFunOn (mem_univ q)

/-- The inverse of a fibre chart is a right inverse on the image. -/
theorem apply_fibreInv (h : IsFibreChart o p e ψ) {x : M} (hx : x ∈ range ψ) :
    ψ (fibreInv ψ x) = x := by
  obtain ⟨q, rfl⟩ := hx
  rw [h.fibreInv_apply]

/-- The inverse of a fibre chart is smooth at the points of the image. -/
theorem contMDiffAt_fibreInv (h : IsFibreChart o p e ψ) {x : M} (hx : x ∈ range ψ) :
    ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fibreInv ψ) x := by
  obtain ⟨q, rfl⟩ := hx
  have hf := h.isLocalDiffeomorph q
  refine hf.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hf.localInverse.open_source.mem_nhds hf.localInverse_mem_source] with y hy
  have h2 : ψ (hf.localInverse y) = y := hf.localInverse_right_inv hy
  calc fibreInv ψ y = fibreInv ψ (ψ (hf.localInverse y)) := by rw [h2]
    _ = hf.localInverse y := h.fibreInv_apply _

/-- An interior point of `M` lies in the image of a fibre chart exactly if its shadow lies in the
domain of the chart of the base. -/
theorem mem_range_iff (h : IsFibreChart o p e ψ) {x : M} (hx : I.IsInteriorPoint x) :
    x ∈ range ψ ↔ p x ∈ e.source := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [h.proj q]
    exact e.map_target (by rw [h.target_eq]; exact mem_univ _)
  · exact h.mem_range x hx

/-- The shadow of a point of the image of a fibre chart lies in the domain of the chart of the
base. -/
theorem proj_mem_source (h : IsFibreChart o p e ψ) (q : EuclideanSpace ℝ (Fin 3)) :
    p (ψ q) ∈ e.source := by
  rw [h.proj q]
  exact e.map_target (by rw [h.target_eq]; exact mem_univ _)

/-- In a fibre chart the map `e ∘ p` is the vertical projection. -/
theorem chart_proj (h : IsFibreChart o p e ψ) (q : EuclideanSpace ℝ (Fin 3)) :
    e (p (ψ q)) = Reidemeister.shadowL q := by
  rw [h.proj q, e.right_inv (by rw [h.target_eq]; exact mem_univ _)]
  ext i
  fin_cases i <;> simp

/-- On the image of a fibre chart the map `e ∘ p` is the vertical projection of the inverse of
the chart. -/
theorem chart_proj_fibreInv (h : IsFibreChart o p e ψ) {x : M} (hx : x ∈ range ψ) :
    e (p x) = Reidemeister.shadowL (fibreInv ψ x) := by
  obtain ⟨q, rfl⟩ := hx
  rw [h.fibreInv_apply, h.chart_proj]

/-- The inverse of the chart of the base is continuous on the whole plane. -/
theorem continuous_symm (h : IsFibreChart o p e ψ) : Continuous e.symm :=
  continuousOn_univ.1 (h.target_eq ▸ e.continuousOn_symm)

/-- The inverse of the chart of the base maps compact sets of the plane to compact sets. -/
theorem isCompact_symm_image (h : IsFibreChart o p e ψ) {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsCompact K) : IsCompact (e.symm '' K) :=
  hK.image h.continuous_symm

/-- A point of the base is the image under the inverse chart of a point of a set of the plane
exactly if it lies in the domain of the chart and the chart maps it into the set. -/
theorem mem_symm_image_iff (h : IsFibreChart o p e ψ) {K : Set (EuclideanSpace ℝ (Fin 2))}
    {y : F} : y ∈ e.symm '' K ↔ y ∈ e.source ∧ e y ∈ K := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxt : x ∈ e.target := by rw [h.target_eq]; exact mem_univ _
    exact ⟨e.map_target hxt, by rwa [e.right_inv hxt]⟩
  · rintro ⟨hy, hyK⟩
    exact ⟨e y, hyK, e.left_inv hy⟩

/-- The velocity of the shadow of a curve in `M`, read in the chart of the base, is the vertical
projection of the velocity of the curve read in the fibre chart; and the curve read in the fibre
chart is smooth where the curve is. -/
theorem deriv_chart_shadow (h : IsFibreChart o p e ψ) {σ : ℝ → M} {s : ℝ}
    (hσ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ σ s) (hs : σ s ∈ range ψ) :
    ContDiffAt ℝ ∞ (fun t => fibreInv ψ (σ t)) s ∧
      deriv (fun t => e (p (σ t))) s =
        Reidemeister.shadowL (deriv (fun t => fibreInv ψ (σ t)) s) := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun t => fibreInv ψ (σ t)) s :=
    (h.contMDiffAt_fibreInv hs).comp s hσ
  have h2 : ContDiffAt ℝ ∞ (fun t => fibreInv ψ (σ t)) s := contMDiffAt_iff_contDiffAt.1 h1
  refine ⟨h2, ?_⟩
  have h3 : (fun t => e (p (σ t))) =ᶠ[𝓝 s]
      fun t => Reidemeister.shadowL (fibreInv ψ (σ t)) := by
    filter_upwards [hσ.continuousAt.preimage_mem_nhds (h.isOpen_range.mem_nhds hs)] with t ht
    exact h.chart_proj_fibreInv ht
  rw [h3.deriv_eq]
  have h4 : HasDerivAt (fun t => fibreInv ψ (σ t)) (deriv (fun t => fibreInv ψ (σ t)) s) s :=
    (h2.differentiableAt (by simp)).hasDerivAt
  exact (Reidemeister.shadowL.hasFDerivAt.comp_hasDerivAt s h4).deriv

/-- A curve `ψ ∘ Γ` in the image of a fibre chart has injective differential at a parameter
exactly if the velocity of `Γ` does not vanish there. -/
theorem injective_mfderiv_comp_iff (h : IsFibreChart o p e ψ)
    {Γ : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ} (hΓ : DifferentiableAt ℝ Γ s) :
    Injective (mfderiv 𝓘(ℝ, ℝ) I (fun t => ψ (Γ t)) s) ↔ deriv Γ s ≠ 0 := by
  have hψ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (Γ s) :=
    h.contMDiff.mdifferentiable (by simp) (Γ s)
  have hΓ' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Γ s :=
    hΓ.mdifferentiableAt
  have hcomp : mfderiv 𝓘(ℝ, ℝ) I (ψ ∘ Γ) s =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (Γ s)).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Γ s) := mfderiv_comp s hψ hΓ'
  have hinj := injective_mfderiv_of_preservesAt (h.preserves (Γ s))
  have hval : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t => ψ (Γ t)) s t =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (Γ s) (t • deriv Γ s) := by
    intro t
    have h1 : (fun t => ψ (Γ t)) = ψ ∘ Γ := rfl
    rw [h1, hcomp, mfderiv_eq_fderiv, ← fderiv_eq_smul_deriv]
    rfl
  constructor
  · intro hi h0
    have h1 := hval 1
    have h2 := hval 0
    rw [h0, smul_zero] at h1 h2
    have h3 : (1 : ℝ) = 0 := hi (h1.trans h2.symm)
    exact one_ne_zero h3
  · intro hne
    suffices hsuff : ∀ t t' : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t => ψ (Γ t)) s t =
        mfderiv 𝓘(ℝ, ℝ) I (fun t => ψ (Γ t)) s t' → t = t' from fun t t' htt => hsuff t t' htt
    intro t t' htt
    rw [hval, hval] at htt
    have h3 : t • deriv Γ s = t' • deriv Γ s := hinj htt
    have h4 : (t - t') • deriv Γ s = 0 := by rw [sub_smul, h3, sub_self]
    rcases smul_eq_zero.1 h4 with h5 | h5
    · exact sub_eq_zero.1 h5
    · exact absurd h5 hne

end IsFibreChart

/-- A fibred map is continuous on the interior points of the manifold. -/
theorem IsFibred.continuousOn (hp : IsFibred o p) :
    ContinuousOn p {x | I.IsInteriorPoint x} := by
  intro x hx
  obtain ⟨e, ψ, h, hxe⟩ := hp x hx
  have hxr : x ∈ range ψ := h.mem_range x hx hxe
  have hcont : ContinuousAt (fun y => e.symm (Reidemeister.shadowL (fibreInv ψ y))) x :=
    h.continuous_symm.continuousAt.comp
      (Reidemeister.shadowL.continuous.continuousAt.comp (h.contMDiffAt_fibreInv hxr).continuousAt)
  refine ContinuousAt.continuousWithinAt (hcont.congr ?_)
  filter_upwards [h.isOpen_range.mem_nhds hxr] with y hy
  have hy' : p y ∈ e.source := by
    obtain ⟨q, rfl⟩ := hy
    exact h.proj_mem_source q
  rw [← h.chart_proj_fibreInv hy, e.left_inv hy']

/-- The shadow of a continuous curve of interior points is a continuous curve. -/
theorem IsFibred.continuous_comp (hp : IsFibred o p) {X : Type*} [TopologicalSpace X]
    {σ : X → M} (hσ : Continuous σ) (hint : ∀ x, I.IsInteriorPoint (σ x)) :
    Continuous fun x => p (σ x) :=
  hp.continuousOn.comp_continuous hσ hint

end Skein.Fibred
