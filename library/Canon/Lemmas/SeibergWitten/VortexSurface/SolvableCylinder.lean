/-
The linearised equation of a curve along a cylinder over a simple orbit.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.NormalTube
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableGraph
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The linearised equation along cylinders

Let the zeros of a normal section contain the product of the line with a nondegenerate closed orbit,
with multiplicity one, up to the ends where the zeros are not simple. The linearised equation of the
curve can be solved there up to a small error, in a region that is longer by a fixed length.

## Main result

* `SeibergWitten.VortexSurface.exists_isSolvable_core`: the equation for normal tubes of a current.
-/

open Complex Filter Manifold Set SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- Points in the tube of a simple orbit are in the simple region between the ends. -/
theorem mem_simpleRegion_of_mem_tube {ι : Type*} {T : ι → LinearTube e} {k m m' : ι → ℕ} {i : ι}
    (hTd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hi : k i = 1) {S r : ℝ} (hr : ∀ j, r < (T j).radius) {p : ℝ × Y}
    (hp : p.2 ∈ (T i).image (T i).radius) (h : 1 < m i → -S ≤ p.1) (h' : 1 < m' i → p.1 ≤ S) :
    p ∈ simpleRegion T k m m' S r (1 / 2) := by
  intro j
  rcases eq_or_ne i j with rfl | hij
  · exact ⟨fun h1 => absurd hi h1.ne', fun h1 h2 => absurd (h h1) h2.not_ge,
      fun h1 h2 => absurd (h' h1) h2.not_ge⟩
  · have h1 {a : ℝ} (ha : a ≤ (T j).radius) : p.2 ∉ (T j).image a := by
      rintro ⟨q, hq, h2⟩
      exact (hTd hij).le_bot ⟨hp, q, lt_of_lt_of_le hq ha, h2⟩
    have h2 := (T j).radius_pos
    exact ⟨fun _ => h1 (hr j).le, fun _ _ => h1 (mul_le_of_le_one_left h2.le (by norm_num)), fun _ _
        => h1
        (mul_le_of_le_one_left h2.le (by norm_num))⟩

/-- **The linearised equation along a cylinder** over a nondegenerate orbit of multiplicity one. -/
theorem exists_isSolvable_core [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {b₀ : Y → Fin 3 → ℝ}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {ι : Type*}
    {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
    {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} (hT : ∀ i, (T i).IsAdapted he u v b₀)
    (hTd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {i : ι} (hi : k i = 1) (hn : (T i).IsNondegenerate) :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → ∃ l₀ : ℝ, ∀ {S l r d : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}
      {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, 0 ≤ S → l₀ ≤ l →
      VortexEnd.IsNormalTube he u v T k m m' ν a a' S l r d σ P B foot R →
      let Z : Set (ℝ × Y) := {p | ∃ t, p.2 = T i (t, 0)}
      (∀ p ∈ simpleRegion T k m m' (S + 2 * l) r (1 / 2), p ∈ Z → σ p.1 p.2 = 0) →
        IsSolvable he u (fun _ => v) σ P B d foot
          (curveRegion σ d foot (Z ∩ simpleRegion T k m m' (S + l) r (1 / 2)))
          (curveRegion σ d foot (Z ∩ simpleRegion T k m m' (S + 2 * l - 1) r (1 / 2))) K δ := by
  obtain ⟨K, hK⟩ := exists_isSolvable_of_graph (Y := Y) hn
  refine ⟨K, fun δ hδ => ?_⟩
  obtain ⟨L, hL, h⟩ := hK δ hδ
  refine ⟨L + 2, fun {S l r d σ P B foot R} hS hl hN => ?_⟩
  intro Z hZ
  have hr (j : ι) : r < (T j).radius := (le_mul_of_one_le_left hN.pos.le (by norm_num)).trans_lt
      (hN.lt_radius j)
  have hr0 : ‖(0 : ℂ)‖ < (T i).radius := by simpa using (T i).radius_pos
  have h0 (y : ℝ) : T i (y, 0) ∈ (T i).image (T i).radius := ⟨(y, 0), hr0, rfl⟩
  -- the times at which the zeros are simple
  let J (x : ℝ) : Set ℝ := {s | (1 < m i → -x < s) ∧ (1 < m' i → s < x)}
  have hJ (x : ℝ) : IsOpen (J x) := by
    by_cases h1 : 1 < m i <;> by_cases h2 : 1 < m' i <;> simp only [J, h1, h2, true_imp_iff,
      false_imp_iff, and_true, true_and, ofPred_true]
    exacts [isOpen_Ioo, isOpen_Ioi, isOpen_Iio, isOpen_univ]
  have hJr {s x : ℝ} (hs : s ∈ J x) (y : ℝ) :
      (s, T i (y, 0)) ∈ interior (simpleRegion T k m m' x r (1 / 2)) := by
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [continuousAt_fst.eventually_mem ((hJ x).mem_nhds hs),
      continuousAt_snd.eventually_mem (((T i).isOpen_image he le_rfl).mem_nhds (h0 y))] with q h1 h2
      using mem_simpleRegion_of_mem_tube hTd hi hr h2 (fun h => (h1.1 h).le) fun h => (h1.2 h).le
  refine h (T := T i) (J := J (S + 2 * l)) (J' := J (S + 2 * l - 1)) (a := fun _ => 0)
    ⟨hu, hu0, hv.comp contMDiff_snd, fun _ => hv1, exists_norm_pathDerivs_const_le he hv,
      hN.isNormalSection, hN.isRetraction, hN.exists_norm_le⟩ rfl rfl rfl rfl (hJ _) ?_
    (fun s hs => ⟨fun h1 => ?_, fun h1 => ?_⟩) contDiffOn_const (fun _ => rfl) (fun z hz => ?_)
    (fun p hp _ => ?_) fun z hz => ?_
  · exact ⟨fun s hs t ht x hx => ⟨fun h1 => (hs.1 h1).trans_le hx.1,
      fun h1 => hx.2.trans_lt (ht.2 h1)⟩⟩
  · exact (neg_le_neg (sub_le_self _ zero_le_one)).trans_lt (hs.1 h1)
  · exact (hs.2 h1).trans_le (sub_le_self _ zero_le_one)
  · refine ⟨hr0, by simp, hJr hz _, hZ _ (interior_subset (hJr hz _)) ⟨_, rfl⟩, ?_⟩
    filter_upwards [continuousAt_snd.eventually_mem
      (((T i).isOpen_image he le_rfl).mem_nhds (h0 z.im))] with p hp
    obtain ⟨q, hq, hqp⟩ := hp
    exact hqp ▸ (hT i).field_eq q hq
  · obtain ⟨⟨t, ht⟩, hp⟩ := hp
    have h1 : p.2 ∈ (T i).image (1 / 2 * (T i).radius) :=
      ⟨(t, 0), by simpa using (T i).radius_pos, ht.symm⟩
    refine ⟨fun s hs => ⟨fun h2 => ?_, fun h2 => ?_⟩, t, ht⟩
    · have h3 := not_lt.1 fun h3 => (hp i).2.1 h2 h3 h1
      linarith [hs.1]
    · have h3 := not_lt.1 fun h3 => (hp i).2.2 h2 h3 h1
      linarith [hs.2]
  · exact ⟨⟨z.im, rfl⟩, interior_subset (hJr hz _)⟩

end SeibergWitten.VortexSurface
