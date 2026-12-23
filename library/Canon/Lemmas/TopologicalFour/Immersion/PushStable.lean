/-
Properties of maps which small pushes in charts keep, and tubes carried along pushes.
-/
import Canon.Lemmas.TopologicalFour.Immersion.ChartPush
import Canon.Lemmas.TopologicalFour.Immersion.StableImmersion
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Properties kept by small pushes

The general position of a map is reached by finitely many small pushes in charts of the target
around interior points.  A property of maps which every small enough such push keeps is therefore
kept along general position.  Immersion on a compact set, general position of a compact set of
pairs, equality off the support, and an immersed tube over a compact part of the source are such
properties.

## Main results

* `TopologicalFour.IsPushStable IA IM S I`: small pushes supported in `S` keep `I`.
* `TopologicalFour.exists_bump_chart_of_isCompact`: cut-off functions in a chart.
* `TopologicalFour.isPushStable_tube`: tubes are carried along.
* `TopologicalFour.isPushStable_isBoundaryPoint_iff`: boundary points stay the same.
-/

open Set Filter Function Metric Module
open scoped Manifold ContDiff Topology

namespace TopologicalFour

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type*}
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} {A : Type*} [TopologicalSpace A]
  [ChartedSpace HA A]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type*}
  [TopologicalSpace M] [ChartedSpace HM M]
  {S : Set A}

variable (IA IM) in
/-- Small pushes supported in `S`, in charts of `M` onto a Euclidean space around interior points,
keep the property `I` of maps. -/
def IsPushStable (S : Set A) (I : (A → M) → Prop) : Prop :=
  ∀ (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (finrank ℝ EM)))), e.target = univ →
    ContMDiffOn IM 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EM))) ∞ e e.source →
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EM))) IM ∞ e.symm →
    (∀ y ∈ e.source, IM.IsInteriorPoint y) →
    ∀ (C : Set A), IsCompact C → C ⊆ S → ∀ f : A → M, ContMDiff IA IM ∞ f → MapsTo f C e.source →
    ∀ (L : Type) [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
      (D : L × A → EuclideanSpace ℝ (Fin (finrank ℝ EM))),
    ContMDiff (𝓘(ℝ, L).prod IA) 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EM))) ∞ D →
    (∀ x, D (0, x) = 0) → (∀ l, ∀ x ∉ C, D (l, x) = 0) → I f →
    ∀ᶠ l in 𝓝 (0 : L), I (chartPush e f fun x => D (l, x))

/-- The trivial property. -/
theorem isPushStable_true : IsPushStable IA IM S fun _ : A → M => True :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Eventually.of_forall fun _ => trivial

/-- Conjunctions of properties kept by pushes. -/
theorem IsPushStable.and {I I' : (A → M) → Prop} (h : IsPushStable IA IM S I)
    (h' : IsPushStable IA IM S I') : IsPushStable IA IM S fun f => I f ∧ I' f :=
  fun e he heo hei hint C hC hCS f hf hfe L _ _ _ D hD hD0 hDC hI =>
    (h e he heo hei hint C hC hCS f hf hfe L D hD hD0 hDC hI.1).and
      (h' e he heo hei hint C hC hCS f hf hfe L D hD hD0 hDC hI.2)

/-- Values outside the support are kept. -/
theorem isPushStable_eqOn (f₀ : A → M) : IsPushStable IA IM S fun f : A → M => EqOn f f₀ Sᶜ :=
  fun e _ _ _ _ _ _ hCS _ _ _ _ _ _ _ D _ _ hDC hI => Eventually.of_forall fun l x hx =>
    (chartPush_of_eq_zero e _ (h := fun x => D (l, x)) (hDC l x fun h => hx (hCS h))).trans (hI hx)

/-- Pushes in charts around interior points do not change which points go to the boundary. -/
theorem isPushStable_isBoundaryPoint_iff (p : A → Prop) :
    IsPushStable IA IM S fun f : A → M => ∀ x, IM.IsBoundaryPoint (f x) ↔ p x := by
  intro e he _ _ hint C _ _ f _ _ L _ _ _ D _ _ _ hI
  refine Eventually.of_forall fun l x => ?_
  by_cases hx : f x ∈ e.source
  · refine iff_of_false
      (IM.isInteriorPoint_iff_not_isBoundaryPoint _ |>.1 (hint _ ?_)) fun hp => ?_
    · exact (chart_chartPush he _ hx).1
    · exact (IM.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint _ hx) ((hI x).2 hp)
  · rw [show chartPush e f (fun x => D (l, x)) x = f x from if_neg hx]
    exact hI x

/-- In a chart onto an inner product space a cut-off function is `1` on a given compact subset of
the domain and vanishes outside a larger one. -/
theorem exists_bump_chart_of_isCompact [T2Space M] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {e : OpenPartialHomeomorph M V}
    (he : e.target = univ) (heo : ContMDiffOn IM 𝓘(ℝ, V) ∞ e e.source) {K : Set M}
    (hK : IsCompact K) (hKe : K ⊆ e.source) :
    ∃ (χ : M → ℝ) (C : Set M), ContMDiff IM 𝓘(ℝ, ℝ) ∞ χ ∧ IsCompact C ∧ C ⊆ e.source ∧
      (∀ y ∈ K, χ y = 1) ∧ ∀ y ∉ C, χ y = 0 := by
  classical
  obtain ⟨R, hR, hKR⟩ := ((hK.image_of_continuousOn
    (e.continuousOn.mono hKe)).isBounded.subset_closedBall_lt 0 (0 : V))
  let b : ContDiffBump (0 : V) := ⟨R, R + 1, hR, lt_add_one R⟩
  set C := e.symm '' closedBall (0 : V) (R + 1)
  have hC : IsCompact C :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono (he ▸ subset_univ _))
  have hCs : C ⊆ e.source := by
    rintro _ ⟨v, -, rfl⟩
    exact e.map_target (he ▸ mem_univ v)
  have hz : ∀ y ∈ e.source, y ∉ C → b (e y) = 0 := fun y hy hyC =>
    b.zero_of_le_dist (le_of_lt (lt_of_not_ge fun h =>
      hyC ⟨e y, mem_closedBall.2 h, e.left_inv hy⟩))
  refine ⟨fun y => if y ∈ e.source then b (e y) else 0, C, fun y => ?_, hC, hCs,
    fun y hy => ?_, fun y hy => ?_⟩
  · by_cases hy : y ∈ e.source
    · refine (b.contDiff.contMDiff.contMDiffAt.comp y
        (heo.contMDiffAt (e.open_source.mem_nhds hy))).congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hy] with z hz'
      simp [hz']
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hy (hCs h)] with z hz'
      by_cases hzs : z ∈ e.source
      · simp [hzs, hz z hzs hz']
      · simp [hzs]
  · simp only [hKe hy, if_true]
    exact b.one_of_mem_closedBall (hKR (mem_image_of_mem _ hy))
  · by_cases hys : y ∈ e.source
    · simp [hys, hz y hys hy]
    · simp [hys]

/-- An injective map between spaces of equal finite dimension is onto. -/
theorem surjective_of_injective_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (h : finrank ℝ E = finrank ℝ F) {L : E →L[ℝ] F} (hL : Injective L) : Surjective L :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) h).1 hL

variable [FiniteDimensional ℝ EA] [IsManifold IA ∞ A] [IsManifold IM ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Tubes are carried along.**  Small pushes keep the existence of a tube, equal to a given one
over the points outside `S`, with bijective differential on a compact set. -/
theorem isPushStable_tube {K : Set (A × F)} (hK : IsCompact K) (T₀ : A × F → M) :
    IsPushStable IA IM S fun f => ∃ T : A × F → M, ContMDiff (IA.prod 𝓘(ℝ, F)) IM ∞ T ∧
      (∀ x, T (x, 0) = f x) ∧ (∀ p, p.1 ∉ S → T p = T₀ p) ∧
      (∀ p, IM.IsBoundaryPoint (T p) ↔ IM.IsBoundaryPoint (T₀ p)) ∧
      ∀ p ∈ K, Bijective (mfderiv (IA.prod 𝓘(ℝ, F)) IM T p) := by
  intro e he heo hei hint C hC hCS f hf hfe L _ _ _ D hD hD0 hDC hI
  obtain ⟨T, hT, hT0, hTS, hTb, hTd⟩ := hI
  obtain ⟨χ, C', hχ, hC', hC'e, hχ1, hχ0⟩ := exists_bump_chart_of_isCompact he heo
    (hC.image hf.continuous) hfe.image_subset
  set h : L × (A × F) → EuclideanSpace ℝ (Fin (finrank ℝ EM)) :=
    fun q => χ (T q.2) • D (q.1, q.2.1)
  have hh : ContMDiff (𝓘(ℝ, L).prod (IA.prod 𝓘(ℝ, F))) 𝓘(ℝ, _) ∞ h :=
    ContMDiff.smul (hχ.comp (hT.comp contMDiff_snd))
      (hD.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)))
  set G : L × (A × F) → M := chartPush e (fun q => T q.2) h
  have hG : ContMDiff (𝓘(ℝ, L).prod (IA.prod 𝓘(ℝ, F))) IM ∞ G :=
    contMDiff_chartPush heo hei (hT.comp contMDiff_snd) hh
      (K := (fun q : L × (A × F) => T q.2) ⁻¹' C')
      (hC'.isClosed.preimage (hT.continuous.comp continuous_snd)) (fun q hq => hC'e hq)
      fun q hq => by simp [h, hχ0 _ hq]
  have hG0 : (fun p => G (0, p)) = T :=
    funext fun p => chartPush_of_eq_zero e _ (by simp [h, hD0])
  have : IsManifold IA 1 A := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold IM 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hstab := eventually_forall_injective_mfderiv (hG.of_le (by simp)) hK (l := (0 : L))
    fun p hp => by rw [hG0]; exact (hTd p hp).injective
  filter_upwards [hstab] with l hl
  refine ⟨fun p => G (l, p), hG.comp (contMDiff_const.prodMk contMDiff_id), fun x => ?_,
    fun p hp => ?_, fun p => ?_, fun p hp => ⟨hl p hp, ?_⟩⟩
  · by_cases hx : x ∈ C
    · have hx1 : χ (f x) = 1 := hχ1 _ (mem_image_of_mem f hx)
      show chartPush e (fun q => T q.2) h (l, (x, (0 : F))) = _
      rw [chartPush_of_mem e (f := fun q : L × (A × F) => T q.2) h (x := (l, (x, (0 : F))))
          (by simpa [hT0] using hfe hx), chartPush_of_mem e _ (hfe hx)]
      simp [h, hT0, hx1]
    · show chartPush e (fun q => T q.2) h (l, (x, (0 : F))) = _
      rw [chartPush_of_eq_zero e _ (by simp [h, hDC l x hx]),
        chartPush_of_eq_zero e _ (h := fun x => D (l, x)) (hDC l x hx)]
      exact hT0 x
  · show chartPush e (fun q => T q.2) h (l, p) = _
    rw [chartPush_of_eq_zero e _ (by simp [h, hDC l p.1 fun hC => hp (hCS hC)])]
    exact hTS p hp
  · rw [← hTb p]
    by_cases hx : T p ∈ e.source
    · refine iff_of_false ((IM.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint _ ?_))
        ((IM.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint _ hx))
      exact (chart_chartPush he (f := fun q : L × (A × F) => T q.2) h (x := (l, p)) hx).1
    · show IM.IsBoundaryPoint (G (l, p)) ↔ _
      rw [show G (l, p) = T p from if_neg hx]
  · -- the dimensions agree, as they did before
    let T₁ : (EA × F) →L[ℝ] EM := mfderiv (IA.prod 𝓘(ℝ, F)) IM T p
    have hb : Bijective T₁ := hTd p hp
    have hfd : FiniteDimensional ℝ EM := (LinearEquiv.ofBijective T₁.toLinearMap hb).finiteDimensional
    exact surjective_of_injective_clm (E := EA × F) (F := EM)
      (LinearEquiv.ofBijective T₁.toLinearMap hb).finrank_eq (hl p hp)

end TopologicalFour
