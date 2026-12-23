/-
Conormal spinors along a holomorphic curve as functions on a strip.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ConormalSpan
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveChart
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCongr

/-!
# Conormal spinors as functions on a strip

Functions on a strip with values in `ℂ^g` are conormal spinors along the curve over it. Conversely,
conormal spinors with support over a compact set are such functions, if on one part of the strip the
curve has `g` points over each place, which depend smoothly on the place, and on the other parts
each component of the functions belongs to a sheet of the curve.

## Main result

* `SeibergWitten.VortexSurface.IsStripLift.exists_function`
-/

open Module SeibergWitten.DiscSurface SeibergWitten.LargeField Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Functions on the plane from local ones. -/
private theorem exists_isPlaneTest_of_local {g : ℕ} {S W : Fin g → Set ℂ}
    (hS : ∀ i, IsCompact (S i)) (hSW : ∀ i, S i ⊆ W i) {T : ℂ → Set (EuclideanSpace ℂ (Fin g))}
    (hT : ∀ z, Convex ℝ (T z)) (h : ∀ z₀, ∃ b : ℂ → EuclideanSpace ℂ (Fin g), ∀ᶠ z in 𝓝 z₀,
      ContDiffAt ℝ ∞ b z ∧ b z ∈ T z ∧ ∀ i, z ∉ S i → b z i = 0) :
    ∃ a : ℂ → EuclideanSpace ℂ (Fin g), (∀ i, IsPlaneTest (W i) fun z => a z i) ∧
      ∀ z, a z ∈ T z := by
  obtain ⟨a, ha⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, ℂ) (n := ⊤)
    (t := fun z => T z ∩ {b | ∀ i, z ∉ S i → b i = 0})
    (fun z => (hT z).inter fun b hb b' hb' r r' _ _ _ i hi => by
      simp [show b i = 0 from hb i hi, show b' i = 0 from hb' i hi]) fun z₀ => by
    obtain ⟨b, hb⟩ := h z₀
    exact ⟨_, hb, b, fun z hz => (contMDiffAt_iff_contDiffAt.2 hz.1).contMDiffWithinAt,
      fun z hz => ⟨hz.2.1, hz.2.2⟩⟩
  refine ⟨a, fun i => ?_, fun z => (ha z).1⟩
  have h1 : tsupport (fun z => a z i) ⊆ S i :=
    closure_minimal (fun z hz => by_contra fun h => hz ((ha z).2 i h)) (hS i).isClosed
  exact ⟨(contDiff_piLp 2).1 (contMDiff_iff_contDiff.1 a.contMDiff) i,
    (hS i).of_isClosed_subset isClosed_closure h1, h1.trans (hSW i)⟩

/-- A function with a given value near a place. -/
private theorem exists_isPlaneTest_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set ℂ} {z₀ : ℂ} (hU : U ∈ 𝓝 z₀) (b : E) :
    ∃ f : ℂ → E, IsPlaneTest U f ∧ ∀ᶠ z in 𝓝 z₀, f z = b := by
  obtain ⟨r, hr, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  let f : ContDiffBump z₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun z => f z • b, ⟨f.contDiff.smul contDiff_const, f.hasCompactSupport.smul_right,
    (tsupport_smul_subset_left _ _).trans (f.tsupport_eq.subset.trans h1)⟩, ?_⟩
  filter_upwards [f.eventuallyEq_one] with z hz
  rw [hz, Pi.one_apply, one_smul]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {K : ℝ}
  {W : Fin g → Set ℂ} {π : ℝ × Y → ℂ} {L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
  {A A' C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}

/-- **Conormal spinors along a curve are functions on the strip.** Over the part `O₀` of the strip
the curve has `g` points over each place. Over the parts `O n` the components of the functions are
those in coordinates on sheets. -/
theorem IsStripLift.exists_function (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C)
    (hS : IsCurveSetting he u v Ω σ P B d foot R) (hW : ∀ i, IsOpen (W i)) {ι : Type*}
    {O₀ : Set ℂ} {O : ι → Set ℂ} (hO₀ : IsOpen O₀) (hO : ∀ n, IsOpen (O n))
    (hOO : O₀ ∪ ⋃ n, O n = univ)
    (hpage : ∀ z₀ ∈ O₀, (∃ i, z₀ ∈ W i) → (∀ i, z₀ ∈ W i) ∧ ∃ q : Fin g → ℂ → ℝ × Y,
      (∀ᶠ z in 𝓝 z₀, (∀ j, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (q j) z ∧ q j z ∈ Ω ∧
        σ (q j z).1 (q j z).2 = 0 ∧ π (q j z) = z) ∧ ∀ p, π p = z → ∃ j, q j z = p) ∧
      ∀ b, (∀ j, L' (q j z₀) b = 0) → b = 0)
    {V : ι → Fin g → Set ℂ} (hV : ∀ n i, IsOpen (V n i)) (hWV : ∀ n i, W i ∩ O n ⊆ V n i)
    {K₁ : ℝ} {F : ι → Fin g → ℂ → ℝ × Y} {k k' : ι → Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    {A₁ A₁' C₁ : ι → Fin g → ℂ → ℂ →L[ℝ] ℂ}
    (hF : ∀ n i, IsCurveChart he u v σ P B d foot K₁ (V n i) (F n i) (k n i) (k' n i) (A₁ n i)
      (A₁' n i) (C₁ n i))
    (hFV : ∀ n i, ∀ z ∈ V n i, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (F n i) z ∧
      F n i z ∈ Ω ∧ σ (F n i z).1 (F n i z).2 = 0 ∧ π (F n i z) = z ∧
        Function.Injective (k' n i z) ∧ ∀ b, L' (F n i z) b = k' n i z (b i))
    (hFσ : ∀ n i p, π p ∈ V n i → ∃ j, π p ∈ V n j ∧ F n j (π p) = p)
    {w : ℝ → Y → ℍ[ℝ]} (hw : IsTestField univ w) (hwc : IsConormal he u v σ w) {Q : Fin g → Set ℂ}
    (hQ : ∀ i, IsCompact (Q i)) (hQW : ∀ i, Q i ⊆ W i)
    (hwQ : ∀ t y, σ t y = 0 → w t y ≠ 0 →
      ∃ i, π (t, y) ∈ Q i ∧ ∃ b, L' (t, y) (EuclideanSpace.single i b) ≠ 0) :
    ∃ a : ℂ → EuclideanSpace ℂ (Fin g), (∀ i, IsPlaneTest (W i) fun z => a z i) ∧
      ∀ t y, σ t y = 0 → w t y = L' (t, y) (a (π (t, y))) := by
  -- the part without sheets
  obtain ⟨Q₀, hQ₀, h1, h2⟩ := exists_compact_between
    ((isCompact_iUnion hQ).diff (isOpen_iUnion hO)) (hO₀.inter (isOpen_iInter_of_finite hW))
    fun z hz => by
      have h1 : z ∈ O₀ := ((hOO ▸ mem_univ z : z ∈ O₀ ∪ ⋃ n, O n)).resolve_right hz.2
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz.1
      exact ⟨h1, mem_iInter.2 (hpage z h1 ⟨i, hQW i hi⟩).1⟩
  have hQ' (z : ℂ) (hz : ∀ i, z ∉ Q i) (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : π (t, y) = z) :
      w t y = 0 := by
    by_contra h3
    obtain ⟨i, hi, -⟩ := hwQ t y h0 h3
    exact hz i (hy ▸ hi)
  suffices h3 : ∀ z₀, ∃ b : ℂ → EuclideanSpace ℂ (Fin g), ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ b z ∧
      (∀ t y, σ t y = 0 → π (t, y) = z → w t y = L' (t, y) (b z)) ∧
        ∀ i, z ∉ Q i ∪ Q₀ → b z i = 0 by
    obtain ⟨a, h4, h5⟩ := exists_isPlaneTest_of_local (W := W)
      (T := fun z => {b | ∀ t y, σ t y = 0 → π (t, y) = z → w t y = L' (t, y) b})
      (fun i => (hQ i).union hQ₀)
      (fun i => union_subset (hQW i) fun z hz => mem_iInter.1 (h2 hz).2 i)
      (fun z b hb b' hb' r r' _ _ hr t y h0 hy => by
        rw [map_add, map_smul, map_smul, ← hb t y h0 hy, ← hb' t y h0 hy, ← add_smul, hr,
          one_smul]) h3
    exact ⟨a, h4, fun t y h0 => h5 _ t y h0 rfl⟩
  intro z₀
  by_cases hz₀ : z₀ ∈ ⋃ i, Q i
  swap
  · refine ⟨0, ?_⟩
    filter_upwards [(isCompact_iUnion hQ).isClosed.isOpen_compl.mem_nhds hz₀] with z hz
    refine ⟨contDiffAt_const, fun t y h0 hy => ?_, fun _ _ => rfl⟩
    rw [hQ' z (fun i hi => hz (mem_iUnion.2 ⟨i, hi⟩)) t y h0 hy]
    exact (map_zero _).symm
  by_cases hz₀' : z₀ ∈ ⋃ n, O n
  · -- sheets
    obtain ⟨n, hn⟩ := mem_iUnion.1 hz₀'
    have h3 (i : Fin g) : ∃ f : ℂ → ℂ, (z₀ ∉ V n i → f = 0) ∧ (z₀ ∈ V n i → ∀ᶠ z in 𝓝 z₀,
        ContDiffAt ℝ ∞ f z ∧ w (F n i z).1 (F n i z).2 = k' n i z (f z) ∧
          (w (F n i z).1 (F n i z).2 = 0 → f z = 0)) := by
      by_cases hz : z₀ ∈ V n i
      swap
      · exact ⟨0, fun _ => rfl, fun h => (hz h).elim⟩
      have hVz := (hV n i).mem_nhds hz
      have h4 := hS.exists_function_near (E := ℂ) (J := Unit) (by simp)
        (q := fun _ => F n i) (z₀ := z₀) (Λ := fun _ => k' n i)
        (fun _ => Filter.eventually_of_mem hVz fun z hz => ⟨(hFV n i z hz).1, (hFV n i z hz).2.1,
          (hFV n i z hz).2.2.1⟩) (fun b => ?_) (fun b hb => (hFV n i z₀ hz).2.2.2.2.1
            ((hb ()).trans (map_zero _).symm)) hw hwc
      · obtain ⟨f, hf⟩ := h4
        exact ⟨f, fun h => (h hz).elim, fun _ => hf.mono fun z hz => ⟨hz.1, hz.2.1 (),
          fun h => hz.2.2 fun _ => h⟩⟩
      · obtain ⟨f, h8, h9⟩ := exists_isPlaneTest_eq hVz b
        obtain ⟨s, h10, h11, h12, -⟩ := (hF n i).exists_conormal f h8
        refine ⟨s, h10, h11, fun _ => ?_⟩
        filter_upwards [h9, hVz] with z hz hz'
        rw [h12 z hz', hz]
    choose f hf0 hf using h3
    have h4 (i : Fin g) : ∀ᶠ z in 𝓝 z₀, (z₀ ∈ V n i → z ∈ V n i ∧ ContDiffAt ℝ ∞ (f i) z ∧
        w (F n i z).1 (F n i z).2 = k' n i z (f i z) ∧
          (w (F n i z).1 (F n i z).2 = 0 → f i z = 0)) ∧ (z₀ ∉ V n i → z ∉ Q i) := by
      by_cases hz : z₀ ∈ V n i
      · filter_upwards [hf i hz, (hV n i).mem_nhds hz] with z h4 h5
        exact ⟨fun _ => ⟨h5, h4⟩, fun h => (h hz).elim⟩
      · filter_upwards [(hQ i).isClosed.isOpen_compl.mem_nhds fun h => hz (hWV n i ⟨hQW i h, hn⟩)]
          with z h4
        exact ⟨fun h => (hz h).elim, fun _ => h4⟩
    refine ⟨fun z => .toLp 2 fun i => f i z, ?_⟩
    filter_upwards [Filter.eventually_all.2 h4] with z hz
    have hi (i j : Fin g) (hi : z ∈ V n i) (hj : z ∈ V n j) (hij : F n i z = F n j z) : i = j := by
      by_contra h5
      have h6 := (hFV n i z hi).2.2.2.2.2 (EuclideanSpace.single i 1)
      rw [hij, (hFV n j z hj).2.2.2.2.2] at h6
      have h7 : k' n i z 1 = 0 := by simpa [Ne.symm h5] using h6.symm
      exact one_ne_zero ((hFV n i z hi).2.2.2.2.1 (h7.trans (map_zero _).symm))
    -- the points where the spinor does not vanish
    have h5 (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : π (t, y) = z) (hwy : w t y ≠ 0) :
        ∃ i, z₀ ∈ V n i ∧ z ∈ Q i ∧ F n i z = (t, y) := by
      obtain ⟨i, hi, b, hb⟩ := hwQ t y h0 hwy
      rw [hy] at hi
      have h6 : z₀ ∈ V n i := by_contra fun h6 => (hz i).2 h6 hi
      obtain ⟨j, h7, h8⟩ := hFσ n i (t, y) (hy ▸ ((hz i).1 h6).1)
      rw [hy] at h7 h8
      rw [← h8, (hFV n j z h7).2.2.2.2.2] at hb
      obtain rfl : j = i := by_contra fun h9 => hb (by simp [h9])
      exact ⟨j, h6, hi, h8⟩
    refine ⟨(contDiffAt_piLp 2).2 fun i => ?_, fun t y h0 hy => ?_, fun i hi' => ?_⟩
    · by_cases h6 : z₀ ∈ V n i
      · exact ((hz i).1 h6).2.1
      · simpa [hf0 i h6] using contDiffAt_const
    · by_cases h6 : ∃ i, z ∈ V n i
      · obtain ⟨i, h6⟩ := h6
        obtain ⟨j, h7, h8⟩ := hFσ n i (t, y) (hy ▸ h6)
        rw [hy] at h7 h8
        have h9 : L' (t, y) (.toLp 2 fun i => f i z) = k' n j z (f j z) := by
          rw [← h8, (hFV n j z h7).2.2.2.2.2]
        rw [h9]
        by_cases h10 : z₀ ∈ V n j
        · rw [← ((hz j).1 h10).2.2.1, h8]
        · rw [hf0 j h10, Pi.zero_apply, map_zero]
          by_contra h11
          obtain ⟨i', h12, -, h13⟩ := h5 t y h0 hy fun h => h11 h
          exact h10 (hi i' j ((hz i').1 h12).1 h7 (h13.trans h8.symm) ▸ h12)
      · push Not at h6
        have h7 (i : Fin g) : z₀ ∉ V n i := fun h7 => h6 i ((hz i).1 h7).1
        have h8 : w t y = 0 := by_contra fun h8 => (h5 t y h0 hy h8).elim fun i hi => h7 i hi.1
        have h9 : (.toLp 2 fun i => f i z : EuclideanSpace ℂ (Fin g)) = 0 :=
          PiLp.ext fun i => congrFun (hf0 i (h7 i)) z
        rw [h8, h9, map_zero]
    · by_cases h6 : z₀ ∈ V n i
      · refine ((hz i).1 h6).2.2.2 (by_contra fun h7 => ?_)
        obtain ⟨-, -, h8, h9, -⟩ := hFV n i z ((hz i).1 h6).1
        obtain ⟨j, h10, h11, h12⟩ := h5 _ _ h8 h9 h7
        exact hi' (.inl (hi j i ((hz j).1 h10).1 ((hz i).1 h6).1 h12 ▸ h11))
      · change f i z = 0
        rw [hf0 i h6, Pi.zero_apply]
  · -- the other part
    have h3 := h1 ⟨hz₀, hz₀'⟩
    obtain ⟨h4, h5⟩ := h2 (interior_subset h3)
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz₀
    obtain ⟨-, q, h6, h7⟩ := hpage z₀ h4 ⟨i, hQW i hi⟩
    have h8 := hS.exists_function_near (E := EuclideanSpace ℂ (Fin g)) (J := Fin g)
      (by rw [finrank_real_of_complex, finrank_euclideanSpace, Fintype.card_fin, mul_comm])
      (q := q) (z₀ := z₀) (Λ := fun j z => L' (q j z))
      (fun j => h6.mono fun z hz => ⟨(hz.1 j).1, (hz.1 j).2.1, (hz.1 j).2.2.1⟩)
      (fun b => ?_) h7 hw hwc
    · refine h8.imp fun b hb => ?_
      filter_upwards [hb, h6, isOpen_interior.mem_nhds h3] with z hz hz' hzQ
      refine ⟨hz.1, fun t y h0 hy => ?_, fun i hi => (hi (.inr (interior_subset hzQ))).elim⟩
      obtain ⟨j, hj⟩ := hz'.2 (t, y) hy
      have h8 := hz.2.1 j
      rwa [hj] at h8
    · obtain ⟨f, h8, h9⟩ := exists_isPlaneTest_eq ((isOpen_iInter_of_finite hW).mem_nhds h5) b
      obtain ⟨s, h10, h11, h12, -⟩ := h.exists_conormal f fun i =>
        have h11 := h8.component i
        ⟨h11.contDiff, h11.hasCompactSupport, h11.tsupport_subset.trans (iInter_subset _ i)⟩
      refine ⟨s, h10, h11, fun j => ?_⟩
      filter_upwards [h9, h6] with z hz hz'
      rw [h12 _ _ (hz'.1 j).2.2.1]
      exact congrArg _ ((congrArg f (hz'.1 j).2.2.2).trans hz)

end SeibergWitten.VortexSurface
