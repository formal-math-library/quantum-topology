/-
Degrees at the two ends of a family of surfaces.
-/
import Canon.Lemmas.EmbeddedContact.Index.ChernExists
import Canon.Lemmas.EmbeddedContact.IndexLimits.Basic
import Canon.Lemmas.SeibergWitten.SpinorFlow.Crossings
import Canon.Lemmas.SeibergWitten.SpinorFlow.TubeDegree

/-!
# Degrees at the ends of a level

Let `a` be sections of the first line of spinors that follow surfaces with multiplicities. At the
ends of the line they are constant, and with a section of the second line over the tubes each end
has a degree. The degrees at the two ends differ by the relative Chern numbers of the surfaces, by
their intersections, and by the turns of the sections along the orbits.

## Main results

* `SeibergWitten.SpinorFlow.Follows.eventually_sub_eq_sum`: the difference of these degrees.
* `SeibergWitten.SpinorFlow.Follows.eventually_sub_eq_sum_turns`: one constant section and two
  sections of the second line.
-/

open Complex EmbeddedContact Filter Manifold Manifold3 Set Topology
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten.VortexLine
open SeibergWitten.VortexSurface (IsReebFrame orbitSpinor)
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {ι : Type*} [Fintype ι]
  {T : ι → LinearTube e.toFun} {v n : Y → Fin 3 → ℝ} {β β' : Y → ℍ[ℝ]}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
  {ψ : (y : Y) → TangentSpace (𝓡 3) y} {K : Type} [Fintype K] {u : K → Parametrisation Y}
  {N : Type*} {l : Filter N} {a : N → ℝ × Y → ℍ[ℝ]}

variable (hα : IsReebFrame o e.isFrame α v) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
  (hn1 : ∀ y, n y ⬝ᵥ n y = 1) (hT : ∀ i, ∀ y ∈ (T i).image (T i).radius, v y = ![1, 0, 0])
  (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
  (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, ψ y⟩ : TangentBundle (𝓡 3) Y))
  (hψα : ∀ y, α y (fun _ => ψ y) = 0) (hψT : ∀ i, ∀ y ∈ (T i).orbit, ψ y = e.toFun 1 y)
  (hu : ∀ k, IsFramedSurface α ψ (u k)) (hu' : {q | ¬ (fibre u q).Subsingleton}.Finite)
  (hend : ∀ k, ∀ z ∈ (u k).punctures, ∃ σ i m, (u k).IsEnd α z σ (T i).orbit m)
include hα hn hn1 hT hd hψ hψα hψT hu hu' hend

/-- **The degrees at the ends** of sections that follow surfaces. -/
theorem Follows.eventually_sub_eq_sum (hJ : IsCompatibleStructure α J) {d : K → ℕ}
    {p m : Set Y →₀ ℕ} (hpm : HasFamilyEnds α u d p m) {c : K → ℤ}
    (hc : ∀ k, HasRelativeChernNumber α ψ (u k) (c k)) {q : K → K → ℤ}
    (hq : ∀ k l, HasRelativeIntersection α ψ (u k) (u l) (q k l))
    (hβ : IsTubeSection e T v n β) (hβ' : IsTubeSection e T v n β') (ha : Follows α v n d u l a) :
    ∀ᶠ j in l, ∀ (A A' : Y → ℍ[ℝ]) (χ χ' : ι → ℤ) (k k' : ℝ),
      (∀ᶠ s in atBot, ∀ y, a j (s, y) = A y) → (∀ᶠ s in atTop, ∀ y, a j (s, y) = A' y) →
      HasTubeDegree e T v n β A χ k → HasTubeDegree e T v n β' A' χ' k' →
        k' - k = -(∑ i, d i * c i + ∑ i, ∑ j, d i * d j * q i j : ℤ) +
          ∑ i, ((p (T i).orbit : ℤ) * χ' i - m (T i).orbit * χ i : ℤ) := by
  obtain ⟨B, hB, hBv, hBT, hB0, hBs, hBu⟩ := exists_section_regular e (T := T) hα.contMDiff hn
    hα.dotProduct_self hn1 hu hu' hβ.1 hβ'.1 hβ.2 hβ'.2
  have hr2 (k : ι) {q : ℝ × ℂ} (hq : ‖q.2‖ ≤ (T k).radius / 2) :
      T k q ∈ (T k).image (T k).radius :=
    ⟨q, lt_of_le_of_lt hq (half_lt_self (T k).radius_pos), rfl⟩
  have hBT' : ∀ k q, ‖q.2‖ ≤ (T k).radius / 2 → ∀ s : ℝ, 1 ≤ |s| → B (s, T k q) ≠ 0 := by
    intro k q hq s hs
    rcases le_abs.1 hs with hs | hs
    · rw [(hBT k q hq s).2 hs]
      exact (hβ'.2 k _ (hr2 k hq)).1
    · rw [(hBT k q hq s).1 (by linarith)]
      exact (hβ.2 k _ (hr2 k hq)).1
  obtain ⟨P, N', hPN, hrP, hrN⟩ := hpm
  filter_upwards [eventually_hasZeroNumber_add e hα.isContactForm hα.contMDiff.continuous
      hn.continuous hα.dotProduct_self hn1 hu hend hB hBv hBT' hBs hBu ha,
    eventually_all.2 fun k₀ => ha.eventually_crossingCount_eq hα hJ hn.continuous hn1 hψ hψα hψT hT
      hd hu hu' hend (hend k₀) hB hBv hBT' (hBu k₀) (hc k₀) (fun k => hq k k₀) (hPN k₀)]
    with j hNj hcrj A A' χ χ' k k' hA hA' hk hk'
  obtain ⟨s₀, hs₀⟩ := eventually_atBot.1 hA
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 hA'
  have h0 {s : ℝ} (hs : s ≤ min (-1) s₀) : (fun y => a j (s, y)) = A ∧
      (∀ y, imQ (v y) * B (s, y) = -(B (s, y) * imQ (n y))) ∧
      ∀ i p, ‖p.2‖ ≤ (T i).radius / 2 → B (s, T i p) = β (T i p) :=
    ⟨funext (hs₀ s (hs.trans (min_le_right _ _))), fun y => hBv (s, y), fun i p hp =>
      (hBT i p hp s).1 (hs.trans (min_le_left _ _))⟩
  have h1 {s : ℝ} (hs : max 1 s₁ ≤ s) : (fun y => a j (s, y)) = A' ∧
      (∀ y, imQ (v y) * B (s, y) = -(B (s, y) * imQ (n y))) ∧
      ∀ i p, ‖p.2‖ ≤ (T i).radius / 2 → B (s, T i p) = β' (T i p) :=
    ⟨funext (hs₁ s ((le_max_right _ _).trans hs)), fun y => hBv (s, y), fun i p hp =>
      (hBT i p hp s).2 ((le_max_left _ _).trans hs)⟩
  have hBc (s : ℝ) : Continuous fun y => B (s, y) := hB.continuous.comp (by fun_prop)
  -- the zeros
  have h2 : ((-∑ k, d k * crossingCount n B (u k) : ℤ) : ℝ) = k' - k := by
    refine HasDegree.eq_sub (e := e) (s := min (-1) s₀) (s' := max 1 s₁) (c := fun q => a j q + B q)
      ?_ ?_ ((ha.continuous j).add hB.continuous) hNj ?_ fun q hq0 => ⟨?_, ?_⟩
    · obtain ⟨h2, h3, h4⟩ := h0 le_rfl
      simpa only [← h2] using hk.hasDegree_add hβ hn1 (hBc _) h3 h4
    · obtain ⟨h2, h3, h4⟩ := h1 le_rfl
      simpa only [← h2] using hk'.hasDegree_add hβ' hn1 (hBc _) h3 h4
    · exact lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
    · by_contra hs
      obtain ⟨h2, h3, h4⟩ := h0 (not_lt.1 hs)
      refine hβ.add_ne_zero hn1 hk.imQ_mul hk.ne_zero h3 h4 q.2 ?_
      rwa [← h2]
    · by_contra hs
      obtain ⟨h2, h3, h4⟩ := h1 (not_lt.1 hs)
      refine hβ'.add_ne_zero hn1 hk'.imQ_mul hk'.ne_zero h3 h4 q.2 ?_
      rwa [← h2]
  -- the crossings
  have hr3 (i : ι) (t : ℝ) : ‖((t, ((T i).radius / 3 : ℝ)) : ℝ × ℂ).2‖ ≤ (T i).radius / 2 := by
    have hi := (T i).radius_pos
    rw [norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have h3 (k₀ : K) := hcrj k₀ χ χ' (fun i => by
      filter_upwards [eventually_le_atBot (min (-1) s₀)] with s hs
      obtain ⟨h2, -, h4⟩ := h0 hs
      simp only [fun y => congrFun h2 y, fun t => h4 i _ (hr3 i t)]
      exact hk.hasWinding i) (fun i => by
      filter_upwards [eventually_ge_atTop (max 1 s₁)] with s hs
      obtain ⟨h2, -, h4⟩ := h1 hs
      simp only [fun y => congrFun h2 y, fun t => h4 i _ (hr3 i t)]
      exact hk'.hasWinding i)
  rw [← h2, ← Int.cast_neg, ← Int.cast_add, Int.cast_inj]
  have h4 (i : ι) : (p (T i).orbit : ℤ) = ∑ k, (d k : ℤ) * P k (T i).orbit := by
    rw [hrP, Finsupp.finsetSum_apply]
    push_cast
    exact Finset.sum_congr rfl fun k _ => by simp
  have h5 (i : ι) : (m (T i).orbit : ℤ) = ∑ k, (d k : ℤ) * N' k (T i).orbit := by
    rw [hrN, Finsupp.finsetSum_apply]
    push_cast
    exact Finset.sum_congr rfl fun k _ => by simp
  have h6 : ∑ i, ((p (T i).orbit : ℤ) * χ' i - m (T i).orbit * χ i) =
      -∑ k, (d k : ℤ) * ∑ i, ((N' k (T i).orbit : ℤ) * χ i - P k (T i).orbit * χ' i) := by
    simp only [h4, h5, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h7 : ∑ i, ∑ j, (d i : ℤ) * d j * q i j = ∑ k, (d k : ℤ) * ∑ i, (d i : ℤ) * q i k := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h6, h7]
  simp only [h3, mul_add, Finset.sum_add_distrib]
  ring

/-- **Degrees for different sections over the tubes**: they differ by the turns along the zeros. -/
theorem Follows.eventually_sub_eq_sum_turns {d : K → ℕ} {p : Set Y →₀ ℕ}
    (hp : HasFamilyEnds α u d p p) {A : N → Y → ℍ[ℝ]} (hβ : IsTubeSection e T v n β)
    (hβ' : IsTubeSection e T v n β') (hA : Follows α v n d u l fun j q => A j q.2) :
    ∀ᶠ j in l, ∀ (χ χ' : ι → ℤ) (k k' : ℝ), HasTubeDegree e T v n β (A j) χ k →
      HasTubeDegree e T v n β' (A j) χ' k' →
        k' - k = (∑ i, p (T i).orbit * (χ' i - χ i) : ℤ) := by
  obtain ⟨J, hJ⟩ := GaugeAnalysis.exists_isCompatibleStructure hα.isContactForm
  choose c hc using fun k => exists_hasRelativeChernNumber hα.isContactForm hψ hψα (hu k)
  choose q hq using fun k l =>
    exists_hasRelativeIntersection hα.isContactForm e.isFrame hψ (hu k) (hu l)
  have h {β'} (hβ' : IsTubeSection e T v n β') :=
    hA.eventually_sub_eq_sum hα hn hn1 hT hd hψ hψα hψT hu hu' hend hJ hp hc hq hβ hβ'
  filter_upwards [h hβ, h hβ'] with j h1 h2 χ χ' k k' hk hk'
  have h3 := h1 _ _ χ χ k k (.of_forall fun _ _ => rfl) (.of_forall fun _ _ => rfl) hk hk
  have h4 := h2 _ _ χ χ' k k' (.of_forall fun _ _ => rfl) (.of_forall fun _ _ => rfl) hk hk'
  rw [sub_self] at h3
  simp only [sub_self, Finset.sum_const_zero, Int.cast_zero, add_zero] at h3
  rw [h4, ← h3, zero_add]
  simp only [mul_sub]

end SeibergWitten.SpinorFlow
