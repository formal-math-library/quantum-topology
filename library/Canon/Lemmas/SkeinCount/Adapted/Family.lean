/-
Families of adapted charts: the coordinates of the Lagrangian and their inverses.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.SkeinCount.Adapted.Chain
import Canon.Lemmas.SkeinCount.Adapted.Persistence
import Canon.Lemmas.SkeinCount.BraneFamily
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Families of adapted charts

Adapted charts `Φ t` varying continuously in `t` with their first derivatives give coordinates
`y t = Re ∘ Φ t ∘ map (τ t)` on the Lagrangian, with inverses continuous in `t`.

## Main statements

* `SkeinsOnBranes.ChartFamily.eventually_exists_eq`: the charts take nearby values nearby.
* `SkeinsOnBranes.BraneFamily.IsAdaptedChart.bijOn_lagrangianCoord`,
  `SkeinsOnBranes.BraneFamily.IsAdaptedChart.contMDiff_lagrangianCoordInv`: the coordinates of the
  Lagrangian and their inverse.
* `SkeinsOnBranes.ChartFamily.tendsto_lagrangianCoordInv`: the inverses are continuous in `t`.
-/

open Set Module Filter Topology Metric Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

/-- The real parts `(x₁, x₂, x₃)`. -/
def realCoord : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i)

/-- The inclusion of `ℝ³` in `ℂ³`. -/
def realIncl : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

theorem realCoord_realIncl (v : Fin 3 → ℝ) : realCoord (realIncl v) = v := by
  funext i
  simp [realCoord, realIncl]

theorem realIncl_realCoord {z : Fin 3 → ℂ} (hz : ∀ i, (z i).im = 0) :
    realIncl (realCoord z) = z := by
  funext i
  exact Complex.ext (by simp [realCoord, realIncl]) (by simp [realIncl, hz i])

theorem realIncl_im (v : Fin 3 → ℝ) (i : Fin 3) : (realIncl v i).im = 0 := by
  simp [realIncl]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

namespace BraneFamily

/-- The coordinates `Re ∘ Φ` on the Lagrangian at one time. -/
def lagrangianCoord (B : BraneFamily σ IM M) (s : ℝ) (Φ : X → Fin 3 → ℂ) (m : M) : Fin 3 → ℝ :=
  realCoord (Φ (B.map s m))

/-- The inverse of the coordinates on the part of the Lagrangian in the chart. -/
def lagrangianCoordInv [Nonempty M] (B : BraneFamily σ IM M) (s : ℝ) (U : Set X)
    (Φ : X → Fin 3 → ℂ) : (Fin 3 → ℝ) → M :=
  Function.invFunOn (B.lagrangianCoord s Φ) (B.map s ⁻¹' U)

namespace IsAdaptedChart

variable {B : BraneFamily σ IM M} {s : ℝ} {U : Set X} {Φ : X → Fin 3 → ℂ}
variable (h : B.IsAdaptedChart s U Φ)
include h

/-- On the Lagrangian the chart is given by its real coordinates. -/
theorem chart_map_eq {m : M} (hm : B.map s m ∈ U) :
    Φ (B.map s m) = realIncl (B.lagrangianCoord s Φ m) :=
  (realIncl_realCoord ((h.2.2.2.2.1 _ hm).1 ⟨m, rfl⟩)).symm

/-- The coordinates carry the part of the Lagrangian in the chart bijectively on `ℝ³`. -/
theorem bijOn_lagrangianCoord : BijOn (B.lagrangianCoord s Φ) (B.map s ⁻¹' U) univ := by
  refine ⟨mapsTo_univ _ _, fun m hm m' hm' he => B.injective_map s (h.2.1.injOn hm hm' ?_),
    fun v _ => ?_⟩
  · rw [h.chart_map_eq hm, h.chart_map_eq hm', he]
  · obtain ⟨x, hx, hxv⟩ := h.2.1.surjOn (mem_univ (realIncl v))
    obtain ⟨m, rfl⟩ := (h.2.2.2.2.1 x hx).2 fun i => hxv ▸ realIncl_im v i
    exact ⟨m, hx, by rw [lagrangianCoord, hxv, realCoord_realIncl]⟩

/-- The coordinates are smooth. -/
theorem contMDiffAt_lagrangianCoord {m : M} (hm : B.map s m ∈ U) :
    ContMDiffAt IM 𝓘(ℝ, Fin 3 → ℝ) ∞ (B.lagrangianCoord s Φ) m :=
  realCoord.contMDiff.contMDiffAt.comp m
    ((h.isPointChart.contMDiffAt hm).comp m (B.contMDiff_map_time s).contMDiffAt)

/-- The coordinates have bijective differential. -/
theorem bijective_mfderiv_lagrangianCoord {m : M} (hm : B.map s m ∈ U) :
    Function.Bijective (mfderiv IM 𝓘(ℝ, Fin 3 → ℝ) (B.lagrangianCoord s Φ) m) :=
  h.isPointChart.bijective_mfderiv_re hm

variable [Nonempty M]

/-- The inverse takes its values in the chart and inverts the coordinates. -/
theorem lagrangianCoordInv_spec (v : Fin 3 → ℝ) :
    B.map s (B.lagrangianCoordInv s U Φ v) ∈ U ∧
      B.lagrangianCoord s Φ (B.lagrangianCoordInv s U Φ v) = v :=
  ⟨Function.invFunOn_mem (h.bijOn_lagrangianCoord.surjOn (mem_univ v)),
    Function.invFunOn_eq (h.bijOn_lagrangianCoord.surjOn (mem_univ v))⟩

/-- The inverse of the coordinates at a point of the Lagrangian in the chart. -/
theorem lagrangianCoordInv_apply {m : M} (hm : B.map s m ∈ U) :
    B.lagrangianCoordInv s U Φ (B.lagrangianCoord s Φ m) = m :=
  h.bijOn_lagrangianCoord.invOn_invFunOn.1 hm

/-- The inverse of the coordinates is smooth. -/
theorem contMDiff_lagrangianCoordInv [BoundarylessManifold IM M] :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) IM ∞ (B.lagrangianCoordInv s U Φ) := by
  intro v
  set m := B.lagrangianCoordInv s U Φ v
  obtain ⟨hm, hmv⟩ := h.lagrangianCoordInv_spec v
  have hopen : IsOpen (B.map s ⁻¹' U) := h.1.preimage (B.contMDiff_map_time s).continuous
  obtain ⟨φ, hmφ, hφ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (I := IM)
    (J := 𝓘(ℝ, Fin 3 → ℝ)) (f := B.lagrangianCoord s Φ) (x := m) (by simp)
    BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hopen.mem_nhds hm) fun m' hm' => h.contMDiffAt_lagrangianCoord hm')
    (h.bijective_mfderiv_lagrangianCoord hm)
  have hval : φ m = v := (hφ hmφ).symm.trans hmv
  have hmem : v ∈ φ.target := hval ▸ φ.map_source hmφ
  have hinv := φ.contMDiffOn_invFun.contMDiffAt (φ.open_target.mem_nhds hmem)
  have hφv : φ.symm v = m := hval ▸ φ.left_inv hmφ
  refine hinv.congr_of_eventuallyEq ?_
  filter_upwards [φ.open_target.mem_nhds hmem,
    hinv.continuousAt.preimage_mem_nhds (show B.map s ⁻¹' U ∈ 𝓝 (φ.symm v) from
      hφv.symm ▸ hopen.mem_nhds hm)] with w hw hwU
  have hw' : B.lagrangianCoord s Φ (φ.symm w) = w :=
    (hφ (φ.map_target hw)).trans (φ.right_inv hw)
  show B.lagrangianCoordInv s U Φ w = φ.symm w
  conv_lhs => rw [← hw']
  exact h.lagrangianCoordInv_apply hwU

end IsAdaptedChart

end BraneFamily

namespace ChartFamily

variable {B : BraneFamily σ IM M} {τ : ℝ → ℝ} {T : Set ℝ} {t₀ : ℝ} {U : ℝ → Set X}
  {Φ : ℝ → X → Fin 3 → ℂ} {W : Set (ℝ × X)}
variable (hW : IsOpen W) (hUW : ∀ t ∈ T, ∀ x, x ∈ U t ↔ (t, x) ∈ W)
  (hΦ : ContinuousOn (fun q : ℝ × TangentBundle 𝓘(ℝ, E) X => (Φ q.1 q.2.proj,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (Φ q.1) q.2.proj q.2.2 : Fin 3 → ℂ)))
      {q | q.1 ∈ T ∧ (q.1, q.2.proj) ∈ W})
  (hch : ∀ t ∈ T, B.IsAdaptedChart (τ t) (U t) (Φ t))
  (hτ : ContinuousWithinAt τ T t₀) (ht₀ : t₀ ∈ T)

include hW hUW ht₀

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A point of the chart at `t₀` is in the nearby charts, with all points near it. -/
theorem eventually_mem {x₀ : X} (hx₀ : x₀ ∈ U t₀) :
    ∃ R ∈ 𝓝 x₀, ∀ᶠ t in 𝓝[T] t₀, t ∈ T ∧ ∀ x ∈ R, x ∈ U t := by
  obtain ⟨A, hA, R, hR, hAR⟩ :=
    mem_nhds_prod_iff.1 (hW.mem_nhds ((hUW t₀ ht₀ x₀).1 hx₀))
  refine ⟨R, hR, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hA] with t ht htA
  exact ⟨ht, fun x hx => (hUW t ht x).2 (hAR ⟨htA, hx⟩)⟩

include hΦ hch

/-- The charts converge with their tangent maps. -/
theorem tendstoC1At_chart {x₀ : X} (hx₀ : x₀ ∈ U t₀) :
    TendstoC1At 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (𝓝[T] t₀) Φ (Φ t₀) x₀ := by
  obtain ⟨R, hR, hev⟩ := eventually_mem hW hUW ht₀ hx₀
  refine ⟨⟨R, hR, hev.mono fun t ht x hx =>
    (hch t ht.1).isPointChart.mdifferentiableAt (ht.2 x hx)⟩, fun v hv => ?_⟩
  have hmem : (t₀, v) ∈ {q : ℝ × TangentBundle 𝓘(ℝ, E) X | q.1 ∈ T ∧ (q.1, q.2.proj) ∈ W} :=
    ⟨ht₀, (hUW t₀ ht₀ v.proj).1 (hv ▸ hx₀)⟩
  have hle : 𝓝[T] t₀ ×ˢ 𝓝 v ≤
      𝓝[{q : ℝ × TangentBundle 𝓘(ℝ, E) X | q.1 ∈ T ∧ (q.1, q.2.proj) ∈ W}] (t₀, v) := by
    refine le_inf (nhds_prod_eq (x := t₀) (y := v) ▸
      prod_mono nhdsWithin_le_nhds le_rfl) (le_principal_iff.2 ?_)
    filter_upwards [hev.prod_mk (((FiberBundle.continuous_proj E
      (TangentSpace 𝓘(ℝ, E))).tendsto v).eventually (hv.symm ▸ hR))] with q hq
    exact ⟨hq.1.1, (hUW q.1 hq.1.1 _).1 (hq.1.2 _ hq.2)⟩
  exact ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin 3 → ℂ)).symm.continuous.tendsto _).comp
    ((hΦ _ hmem).tendsto.mono_left hle)

/-- **The charts take nearby values nearby.** -/
theorem eventually_exists_eq {x₀ : X} (hx₀ : x₀ ∈ U t₀) {O : Set X} (hO : O ∈ 𝓝 x₀) :
    ∀ᶠ q : ℝ × (Fin 3 → ℂ) in 𝓝[T] t₀ ×ˢ 𝓝 (Φ t₀ x₀),
      ∃ x ∈ O, x ∈ U q.1 ∧ Φ q.1 x = q.2 := by
  obtain ⟨R, hR, hev⟩ := eventually_mem hW hUW ht₀ hx₀
  filter_upwards [(tendstoC1At_chart hW hUW hΦ hch ht₀ hx₀).eventually_exists_eq
    ((hch t₀ ht₀).isPointChart.bijective_mfderiv hx₀) (inter_mem hO hR),
    hev.prod_inl (𝓝 (Φ t₀ x₀))] with q ⟨x, hx, hxq⟩ hq
  exact ⟨x, hx.1, hq.2 x hx.2, hxq⟩

include hτ

/-- The coordinates of the Lagrangians converge with their tangent maps. -/
theorem tendstoC1At_lagrangianCoord {m₀ : M} (hm₀ : B.map (τ t₀) m₀ ∈ U t₀) :
    TendstoC1At IM 𝓘(ℝ, Fin 3 → ℝ) (𝓝[T] t₀) (fun t => B.lagrangianCoord (τ t) (Φ t))
      (B.lagrangianCoord (τ t₀) (Φ t₀)) m₀ := by
  obtain ⟨R, hR, hev⟩ := eventually_mem hW hUW ht₀ hm₀
  have hmap : ∀ v : TangentBundle IM M,
      Tendsto (fun p : ℝ × TangentBundle IM M =>
        (p.1, tangentMap IM 𝓘(ℝ, E) (B.map (τ p.1)) p.2)) (𝓝[T] t₀ ×ˢ 𝓝 v)
        (𝓝[T] t₀ ×ˢ 𝓝 (tangentMap IM 𝓘(ℝ, E) (B.map (τ t₀)) v)) := fun v =>
    tendsto_fst.prodMk ((tendsto_tangentMap_slice B.contMDiff_map (by simp) (τ t₀) v).comp
      (hτ.tendsto.prodMap tendsto_id))
  have hcont : Continuous fun p : ℝ × M => B.map p.1 p.2 := B.contMDiff_map.continuous
  have hin : ∀ᶠ p : ℝ × M in 𝓝[T] t₀ ×ˢ 𝓝 m₀, p.1 ∈ T ∧ B.map (τ p.1) p.2 ∈ U p.1 := by
    filter_upwards [hev.prod_inl (𝓝 m₀), ((hcont.tendsto (τ t₀, m₀)).comp
      ((hτ.tendsto.prodMap tendsto_id).trans nhds_prod_eq.ge)).eventually hR] with p hp hp'
    exact ⟨hp.1, hp.2 _ hp'⟩
  obtain ⟨pt, hpt, pm, hpm, hp⟩ := eventually_prod_iff.1 hin
  refine ⟨⟨{m | pm m}, hpm, hpt.mono fun t ht m hm => ?_⟩, fun v hv => ?_⟩
  · obtain ⟨htT, htU⟩ := hp ht hm
    exact ((hch t htT).contMDiffAt_lagrangianCoord htU).mdifferentiableAt (by simp)
  · have h1 := ((tendstoC1At_chart hW hUW hΦ hch ht₀ hm₀).2
      (tangentMap IM 𝓘(ℝ, E) (B.map (τ t₀)) v) (congrArg (B.map (τ t₀)) hv)).comp (hmap v)
    have hre : Continuous (tangentMap 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℝ) realCoord) :=
      realCoord.contMDiff.continuous_tangentMap (le_refl 1)
    have key : ∀ (t : ℝ) (w : TangentBundle IM M), t ∈ T → B.map (τ t) w.proj ∈ U t →
        tangentMap IM 𝓘(ℝ, Fin 3 → ℝ) (B.lagrangianCoord (τ t) (Φ t)) w =
          tangentMap 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℝ) realCoord
            (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (Φ t)
              (tangentMap IM 𝓘(ℝ, E) (B.map (τ t)) w)) := fun t w htT htU => by
      have hd := ((B.contMDiff_map_time (τ t)).contMDiffAt (x := w.proj)).mdifferentiableAt
        (by simp)
      have hd' := ((hch t htT).isPointChart.mdifferentiableAt htU).comp w.proj hd
      rw [← tangentMap_comp_at w ((hch t htT).isPointChart.mdifferentiableAt htU) hd,
        ← tangentMap_comp_at w realCoord.mdifferentiableAt hd']
      rfl
    rw [key t₀ v ht₀ (hv ▸ hm₀)]
    refine ((hre.tendsto _).comp h1).congr' ?_
    filter_upwards [hpt.prod_mk (((FiberBundle.continuous_proj F (TangentSpace IM)).tendsto v
      ).eventually (hv.symm ▸ hpm))] with p hp'
    obtain ⟨htT, htU⟩ := hp hp'.1 hp'.2
    exact (key p.1 p.2 htT htU).symm

/-- The coordinates take nearby values nearby. -/
theorem eventually_exists_lagrangianCoord {m₀ : M} (hm₀ : B.map (τ t₀) m₀ ∈ U t₀) {O : Set M}
    (hO : O ∈ 𝓝 m₀) :
    ∀ᶠ q : ℝ × (Fin 3 → ℝ) in 𝓝[T] t₀ ×ˢ 𝓝 (B.lagrangianCoord (τ t₀) (Φ t₀) m₀),
      q.1 ∈ T ∧ ∃ m ∈ O, B.map (τ q.1) m ∈ U q.1 ∧
        B.lagrangianCoord (τ q.1) (Φ q.1) m = q.2 := by
  have hind := B.isClosedEmbedding_map.isInducing.nhds_eq_comap (τ t₀, m₀)
  have hmem : univ ×ˢ O ∈ 𝓝 (τ t₀, m₀) := prod_mem_nhds univ_mem hO
  rw [hind, Filter.mem_comap] at hmem
  obtain ⟨V, hV, hVO⟩ := hmem
  obtain ⟨A, hA, O', hO', hAO⟩ := mem_nhds_prod_iff.1 hV
  have hz : Tendsto (fun q : ℝ × (Fin 3 → ℝ) => (q.1, realIncl q.2))
      (𝓝[T] t₀ ×ˢ 𝓝 (B.lagrangianCoord (τ t₀) (Φ t₀) m₀))
      (𝓝[T] t₀ ×ˢ 𝓝 (Φ t₀ (B.map (τ t₀) m₀))) := by
    rw [(hch t₀ ht₀).chart_map_eq hm₀]
    exact tendsto_id.prodMap (realIncl.continuous.tendsto _)
  filter_upwards [hz.eventually (eventually_exists_eq hW hUW hΦ hch ht₀ hm₀ hO'),
    ((hτ.tendsto.eventually hA).and self_mem_nhdsWithin).prod_inl
      (𝓝 (B.lagrangianCoord (τ t₀) (Φ t₀) m₀))] with q ⟨x, hxO, hxU, hxq⟩ hq
  obtain ⟨m, rfl⟩ := ((hch q.1 hq.2).2.2.2.2.1 x hxU).2 fun i => by
    rw [hxq]
    exact realIncl_im q.2 i
  refine ⟨hq.2, m, ?_, hxU, ?_⟩
  · have hmem' : (τ q.1, m) ∈ univ ×ˢ O := hVO (hAO ⟨hq.1, hxO⟩)
    exact hmem'.2
  · rw [BraneFamily.lagrangianCoord, hxq]
    exact realCoord_realIncl q.2

variable [Nonempty M]

/-- **The inverses of the coordinates are continuous in the time and the value.** -/
theorem tendsto_lagrangianCoordInv (v₀ : Fin 3 → ℝ) :
    Tendsto (fun q : ℝ × (Fin 3 → ℝ) => B.lagrangianCoordInv (τ q.1) (U q.1) (Φ q.1) q.2)
      (𝓝[T] t₀ ×ˢ 𝓝 v₀) (𝓝 (B.lagrangianCoordInv (τ t₀) (U t₀) (Φ t₀) v₀)) := by
  obtain ⟨hm₀, hv₀⟩ := (hch t₀ ht₀).lagrangianCoordInv_spec v₀
  intro O hO
  rw [Filter.mem_map]
  have h := eventually_exists_lagrangianCoord hW hUW hΦ hch hτ ht₀ hm₀ hO
  rw [hv₀] at h
  filter_upwards [h] with q ⟨hqT, m, hmO, hmU, hmq⟩
  show B.lagrangianCoordInv (τ q.1) (U q.1) (Φ q.1) q.2 ∈ O
  rw [← hmq, (hch q.1 hqT).lagrangianCoordInv_apply hmU]
  exact hmO

end ChartFamily

end SkeinsOnBranes
