/-
The entropy of functions supported in an open set shared with another manifold.
-/
import Canon.Lemmas.Riemannian.Entropy.SquareEntropy
import Canon.Lemmas.Riemannian.Global.LocalIsometry

/-!
# Entropy and isometries between open sets

A function supported in an open set that is isometric to an open set of another closed manifold
has the same mass and entropy there, so it obeys the entropy bound of that manifold. After a
surgery this bounds the functions supported away from the caps by the bound before it.

* `Riemannian.Surgery.exists_pushforward`: a function supported in an open set, carried to the
  other manifold and extended by zero.
* `Riemannian.Surgery.integral_pushforward_eq`, `entropySq_pushforward_eq`: integrals and entropy
  of functions so carried.
* `Riemannian.Surgery.exists_transfer`: under an isometry it has the same mass and entropy.
* `Riemannian.Surgery.le_entropySq_of_localIsometry`: the bound.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Set Filter

namespace Riemannian.Surgery

/-- A function that vanishes near a point has no gradient there. -/
theorem gradInner_eq_zero_of_eventuallyEq {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) {f : M → ℝ} {x : M}
    (hf : f =ᶠ[𝓝 x] fun _ => 0) : Global.gradInner g f f x = 0 := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hy : Global.chartPt x ∈ c.target := c.map_source (mem_chart_source _ x)
  have hl : c.symm (Global.chartPt x) = x := c.left_inv (mem_chart_source _ x)
  have hc : f ∘ c.symm =ᶠ[𝓝 (Global.chartPt x)] fun _ => 0 := by
    have hf' : ∀ᶠ z in 𝓝 (c.symm (Global.chartPt x)), f z = 0 := by
      rw [hl]
      exact hf
    exact (c.symm.continuousAt hy).eventually hf'
  show Coord.gradInner (Global.chartG g x) (f ∘ c.symm) (f ∘ c.symm) (Global.chartPt x) = 0
  simp [Coord.gradInner, Coord.pd, hc.fderiv_eq]

/-- A function supported where `Φ` is defined, carried by `Φ` and extended by zero, is smooth. -/
theorem exists_pushforward {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [CompactSpace M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [T2Space N]
    {Φ : OpenPartialHomeomorph M N} (hΦ' : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ.symm Φ.target)
    {v : M → ℝ} (hv : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v) (hsupp : tsupport v ⊆ Φ.source) :
    ∃ v' : N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v' ∧
      (∀ y ∈ Φ.target, v' =ᶠ[𝓝 y] v ∘ Φ.symm) ∧ ∀ y ∉ Φ.target, v' =ᶠ[𝓝 y] fun _ => 0 := by
  have hK : IsCompact (Φ '' tsupport v) :=
    (isClosed_tsupport v).isCompact.image_of_continuousOn (Φ.continuousOn.mono hsupp)
  set v' := Φ.target.indicator (v ∘ Φ.symm) with hv'
  have hev : ∀ y ∈ Φ.target, v' =ᶠ[𝓝 y] v ∘ Φ.symm := fun y hy =>
    mem_of_superset (Φ.open_target.mem_nhds hy) fun z hz => indicator_of_mem hz _
  have hev0 : ∀ y ∉ Φ.target, v' =ᶠ[𝓝 y] fun _ => 0 := fun y hy => by
    have hy' : y ∉ Φ '' tsupport v := by
      rintro ⟨x, hx, rfl⟩
      exact hy (Φ.map_source (hsupp hx))
    exact mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hy') fun z hz =>
      indicator_apply_eq_zero.2 fun hzt => show v (Φ.symm z) = 0 from
        image_eq_zero_of_notMem_tsupport fun hs => hz ⟨Φ.symm z, hs, Φ.right_inv hzt⟩
  refine ⟨v', fun y => ?_, hev, hev0⟩
  rcases em (y ∈ Φ.target) with hy | hy
  · exact (((hv _).comp y (hΦ'.contMDiffAt (Φ.open_target.mem_nhds hy)))).congr_of_eventuallyEq
      (hev y hy)
  · exact contMDiffAt_const.congr_of_eventuallyEq (hev0 y hy)

variable {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : N => TangentSpace (𝓡 n) x)}
  {Φ : OpenPartialHomeomorph M N}

omit [T2Space M] [T2Space N] in
/-- The integral of a function carried by an isometry between open sets and extended by zero. -/
theorem integral_pushforward_eq (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hiso : ∀ x ∈ Φ.source, ∀ v w, h.inner (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v)
      (mfderiv (𝓡 n) (𝓡 n) Φ x w) = g.inner x v w)
    {F : M → ℝ} {F' : N → ℝ} (hF : Continuous F) (h0 : ∀ x ∉ Φ.source, F x = 0)
    (h1 : ∀ y ∈ Φ.target, F' y = F (Φ.symm y)) (h1' : ∀ y ∉ Φ.target, F' y = 0) :
    ∫ y, F' y ∂(Riemannian.volumeMeasure h) = ∫ x, F x ∂(Riemannian.volumeMeasure g) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Φ.target) h1',
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Φ.source) h0,
    ← Global.setIntegral_target_eq hΦ hiso hF]
  exact setIntegral_congr_fun Φ.open_target.measurableSet h1

omit [T2Space M] [T2Space N] in
/-- A function carried by an isometry between open sets and extended by zero keeps its entropy. -/
theorem entropySq_pushforward_eq (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hiso : ∀ x ∈ Φ.source, ∀ v w, h.inner (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v)
      (mfderiv (𝓡 n) (𝓡 n) Φ x w) = g.inner x v w)
    {v : M → ℝ} {v' : N → ℝ} (hv : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v) (hsupp : tsupport v ⊆ Φ.source)
    (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v') (hev : ∀ y ∈ Φ.target, v' =ᶠ[𝓝 y] v ∘ Φ.symm)
    (hev0 : ∀ y ∉ Φ.target, v' =ᶠ[𝓝 y] fun _ => 0) (τ : ℝ) :
    Global.entropySq h τ v' = Global.entropySq g τ v := by
  unfold Global.entropySq
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Φ.target) fun y hy => by
    simp [Global.entropySqDensity, (hev0 y hy).self_of_nhds,
      gradInner_eq_zero_of_eventuallyEq h (hev0 y hy)],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Φ.source)
      (μ := Riemannian.volumeMeasure g) (f := Global.entropySqDensity g τ v) fun x hx => by
      have h0 : v =ᶠ[𝓝 x] fun _ => 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hsupp h)
      simp [Global.entropySqDensity, h0.self_of_nhds, gradInner_eq_zero_of_eventuallyEq g h0],
    ← Global.setIntegral_target_eq hΦ hiso (Global.continuous_entropySqDensity g τ hv)]
  refine setIntegral_congr_fun Φ.open_target.measurableSet fun y hy => ?_
  have hx := Φ.map_target hy
  have hr := Φ.right_inv hy
  have hval : v' y = v (Φ.symm y) := (hev y hy).self_of_nhds
  have hcomp : v =ᶠ[𝓝 (Φ.symm y)] v' ∘ Φ := by
    filter_upwards [Φ.open_source.mem_nhds hx] with z hz
    rw [Function.comp_apply, (hev _ (Φ.map_source hz)).self_of_nhds, Function.comp_apply,
      Φ.left_inv hz]
  simp only [Global.entropySqDensity, hval, Global.scal_comp_eq hΦ hiso hx,
    Global.gradInner_comp_eq hΦ hiso hx ((hs _).of_le (WithTop.coe_le_coe.2 le_top)) hcomp, hr]

omit [T2Space M] in
/-- A function supported where `Φ` is defined is carried to a function with the same mass and
entropy. -/
theorem exists_transfer (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hΦ' : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ.symm Φ.target)
    (hiso : ∀ x ∈ Φ.source, ∀ v w, h.inner (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v)
      (mfderiv (𝓡 n) (𝓡 n) Φ x w) = g.inner x v w)
    {v : M → ℝ} (hv : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v) (hsupp : tsupport v ⊆ Φ.source) (τ : ℝ) :
    ∃ v' : N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v' ∧
      ∫ y, v' y ^ 2 ∂(Riemannian.volumeMeasure h) = ∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g) ∧
      Global.entropySq h τ v' = Global.entropySq g τ v := by
  obtain ⟨v', hs, hev, hev0⟩ := exists_pushforward hΦ' hv hsupp
  exact ⟨v', hs, integral_pushforward_eq hΦ hiso (hv.continuous.pow 2)
    (fun x hx => by simp [image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h)])
    (fun y hy => by simp [(hev y hy).self_of_nhds]) fun y hy => by simp [(hev0 y hy).self_of_nhds],
    entropySq_pushforward_eq hΦ hiso hv hsupp hs hev hev0 τ⟩

omit [T2Space M] in
/-- Functions supported in a set isometric to an open set of `(N, h)` obey its entropy bound. -/
theorem le_entropySq_of_localIsometry (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hΦ' : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ.symm Φ.target)
    (hiso : ∀ x ∈ Φ.source, ∀ v w, h.inner (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v)
      (mfderiv (𝓡 n) (𝓡 n) Φ x w) = g.inner x v w)
    {τ μ : ℝ} (hτ : 0 ≤ τ)
    (hμ : ∀ u : N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u → (∀ x, 0 < u x) →
      ∫ x, u x ∂(Riemannian.volumeMeasure h) = 1 → μ ≤ Global.entropy h τ u)
    {v : M → ℝ} (hv : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v) (hsupp : tsupport v ⊆ Φ.source) :
    μ * (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g)) +
      Real.negMulLog (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g)) ≤ Global.entropySq g τ v := by
  obtain ⟨v', hv', hmass, hE⟩ := exists_transfer hΦ hΦ' hiso hv hsupp τ
  rw [← hmass, ← hE]
  exact Global.le_entropySq_of_le_entropy h hτ hμ hv'

end Riemannian.Surgery
