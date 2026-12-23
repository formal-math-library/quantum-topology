/-
Unique continuation of maps that respect almost complex structures.
-/
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.InteriorSurface

/-!
# Unique continuation

Two maps of a connected surface with boundary that respect almost complex structures and agree near
a point agree, if one of them sends interior points to interior points.

## Main results

* `StatementNotions.OpenModuli.eq_of_eventuallyEq`: unique continuation.
* `StatementNotions.OpenModuli.eq_of_eventually_eq`: the case of the identity.
-/

open Set Function Topology Filter Bundle Manifold Module Metric
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

/-- Unique continuation in the interior. -/
theorem eqOn_of_eventuallyEq_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    {J : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {T : Type*} [TopologicalSpace T]
    [T2Space T] [ChartedSpace H' T] [IsManifold I' ∞ T]
    {J' : ∀ x : T, TangentSpace I' x →L[ℝ] TangentSpace I' x}
    (hE : finrank ℝ E = 2) (hJ2 : ∀ x v, J x (J x v) = -v)
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun x =>
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : S => TangentSpace I x →L[ℝ] TangentSpace I x)
        x (J x))
    (hE' : finrank ℝ E' = 2) (hJ2' : ∀ x v, J' x (J' x v) = -v)
    (hJ' : ContMDiff I' (I'.prod 𝓘(ℝ, E' →L[ℝ] E')) ∞ fun x =>
      TotalSpace.mk' (E' →L[ℝ] E') (E := fun x : T => TangentSpace I' x →L[ℝ] TangentSpace I' x)
        x (J' x))
    {F G : S → T} (hF : MDifferentiable I I' F) (hG : MDifferentiable I I' G)
    (hJF : ∀ x v, mfderiv I I' F x (J x v) = J' (F x) (mfderiv I I' F x v))
    (hJG : ∀ x v, mfderiv I I' G x (J x v) = J' (G x) (mfderiv I I' G x v)) {U : Set S}
    (hU : IsPreconnected U) (hUi : U ⊆ I.interior S) (hGi : MapsTo G U (I'.interior T)) {x₀ : S}
    (hx₀ : x₀ ∈ U) (h₀ : F =ᶠ[𝓝 x₀] G) : EqOn F G U := by
  set u : Set S := {x | F =ᶠ[𝓝 x] G} with hu
  suffices h : U ⊆ u from fun x hx => (h hx).self_of_nhds
  refine hU.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨x₀, hx₀, h₀⟩ ?_
  rintro x ⟨hxu, hxU⟩
  have hFx : F x = G x := closure_minimal (fun y (hy : F =ᶠ[𝓝 y] G) => hy.self_of_nhds)
    (isClosed_eq hF.continuous hG.continuous) hxu
  obtain ⟨e, hxe, he⟩ := exists_isComplexChart hE hJ2 hJ (hUi hxU)
  obtain ⟨e', hxe', he'⟩ := exists_isComplexChart hE' hJ2' hJ' (hGi hxU)
  -- the maps in the coordinates, near the point
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ball (e x) ε ⊆
      e.target ∩ e.symm ⁻¹' (F ⁻¹' e'.source ∩ G ⁻¹' e'.source) :=
    Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm ((e'.open_source.preimage hF.continuous).inter
      (e'.open_source.preimage hG.continuous))) _ ⟨e.map_source hxe, by
        rw [mem_preimage, e.left_inv hxe]
        exact ⟨show F x ∈ e'.source from hFx ▸ hxe', hxe'⟩⟩
  have hd {K : S → T} (hK : MDifferentiable I I' K)
      (hJK : ∀ x v, mfderiv I I' K x (J x v) = J' (K x) (mfderiv I I' K x v))
      (hb : ∀ z ∈ ball (e x) ε, K (e.symm z) ∈ e'.source) :
      AnalyticOnNhd ℂ (e' ∘ K ∘ e.symm) (ball (e x) ε) :=
    DifferentiableOn.analyticOnNhd (fun z hz => by
      have h1 := he.differentiableAt_comp he' (x := e.symm z) (e.map_target (hball hz).1)
        (hb z hz) (hK _) (hJK _)
      rw [e.right_inv (hball hz).1] at h1
      exact h1.differentiableWithinAt) isOpen_ball
  obtain ⟨y, hy, hye, hyu⟩ : ∃ y ∈ u, y ∈ e.source ∧ e y ∈ ball (e x) ε := by
    obtain ⟨y, hy, hyu⟩ := mem_closure_iff_nhds.1 hxu _ (inter_mem (e.open_source.mem_nhds hxe)
      ((e.continuousAt hxe).preimage_mem_nhds (ball_mem_nhds _ hε)))
    exact ⟨y, hyu, hy⟩
  have hid := (hd hF hJF fun z hz => (hball hz).2.1).eqOn_of_preconnected_of_eventuallyEq
    (hd hG hJG fun z hz => (hball hz).2.2) (convex_ball _ _).isPreconnected hyu (by
      have h1 : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
        simpa only [e.left_inv hye] using (e.continuousAt_symm (e.map_source hye)).tendsto
      filter_upwards [h1.eventually hy] with z hz using congrArg e' hz)
  filter_upwards [e.open_source.mem_nhds hxe,
    (e.continuousAt hxe).preimage_mem_nhds (ball_mem_nhds _ hε)] with z hz hzb
  have h1 : e' (F (e.symm (e z))) = e' (G (e.symm (e z))) := hid hzb
  have h2 := (hball hzb).2
  rw [mem_preimage, e.left_inv hz] at h2
  rw [e.left_inv hz] at h1
  exact e'.injOn h2.1 h2.2 h1

variable {S : Type*} [TopologicalSpace S] [PreconnectedSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {J : ∀ x : S, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}

/-- **Unique continuation** on a connected surface with boundary. -/
theorem eq_of_eventuallyEq {T : Type*} [TopologicalSpace T] [T2Space T]
    [ChartedSpace (EuclideanHalfSpace 2) T] [IsManifold (𝓡∂ 2) ∞ T]
    {J' : ∀ x : T, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    (hJ2 : ∀ x v, J x (J x v) = -v)
    (hJ : ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2))) ∞ fun x => TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2)) (E := fun x : S => TangentSpace (𝓡∂ 2) x →L[ℝ]
          TangentSpace (𝓡∂ 2) x) x (J x))
    (hJ2' : ∀ x v, J' x (J' x v) = -v)
    (hJ' : ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2))) ∞ fun x => TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2)) (E := fun x : T => TangentSpace (𝓡∂ 2) x →L[ℝ]
          TangentSpace (𝓡∂ 2) x) x (J' x))
    {F G : S → T} (hF : MDifferentiable (𝓡∂ 2) (𝓡∂ 2) F) (hG : MDifferentiable (𝓡∂ 2) (𝓡∂ 2) G)
    (hJF : ∀ x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) F x (J x v) = J' (F x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) F x v))
    (hJG : ∀ x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) G x (J x v) = J' (G x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) G x v))
    (hGi : MapsTo G ((𝓡∂ 2).interior S) ((𝓡∂ 2).interior T)) {x₀ : S} (h₀ : F =ᶠ[𝓝 x₀] G) :
    F = G := by
  have hFc : IsClosed {y | F y = G y} := isClosed_eq hF.continuous hG.continuous
  set u : Set S := {x | F =ᶠ[𝓝 x] G} with hu
  have huo : IsOpen u := isOpen_setOfPred_eventually_nhds
  suffices h : IsClosed u from funext fun x =>
    (IsClopen.eq_univ ⟨h, huo⟩ ⟨x₀, h₀⟩ ▸ mem_univ x : x ∈ u).self_of_nhds
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨B, hB, hxB, -, hBi⟩ :=
    HalfSpace.exists_isOpen_isPreconnected_inter_interior (n := 2) x (univ_mem (f := 𝓝 x))
  obtain ⟨y, ⟨hyB, hyu⟩, hy⟩ := ((𝓡∂ 2).dense_interior (M := S)).inter_open_nonempty _
    (hB.inter huo) (mem_closure_iff.1 hx B hB hxB)
  filter_upwards [hB.mem_nhds hxB] with z hz
  exact closure_minimal (eqOn_of_eventuallyEq_interior finrank_euclideanSpace_fin hJ2 hJ
    finrank_euclideanSpace_fin hJ2' hJ' hF hG hJF hJG hBi inter_subset_right
    (hGi.mono_left inter_subset_right) ⟨hyB, hy⟩ hyu) hFc
    ((𝓡∂ 2).dense_interior.open_subset_closure_inter hB hz)

/-- A map that respects an almost complex structure and is the identity near a point is the
identity. -/
theorem eq_of_eventually_eq [T2Space S] (hJ2 : ∀ x v, J x (J x v) = -v)
    (hJ : ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2))) ∞ fun x => TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2)) (E := fun x : S => TangentSpace (𝓡∂ 2) x →L[ℝ]
          TangentSpace (𝓡∂ 2) x) x (J x)) {F : S → S} (hF : MDifferentiable (𝓡∂ 2) (𝓡∂ 2) F)
    (hJF : ∀ x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) F x (J x v) = J (F x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) F x v))
    {x₀ : S} (h₀ : ∀ᶠ y in 𝓝 x₀, F y = y) (x : S) : F x = x :=
  congrFun (eq_of_eventuallyEq hJ2 hJ hJ2 hJ hF mdifferentiable_id hJF (fun x v => by simp)
    (mapsTo_id _) h₀) x

end StatementNotions.OpenModuli

end
