/-
Functions on a strip as fields along the sheets of a holomorphic curve over it.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveLinear
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSum
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableCover
import Canon.Lemmas.SeibergWitten.VortexSurface.StripLift

/-!
# Sheets over a strip

If a part of a holomorphic curve consists of sheets over a part of a strip, a function on the strip
with one complex component for each sheet is a normal field of the curve.

## Main result

* `SeibergWitten.VortexSurface.IsCurveSetting.isStripLift`
-/

open MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface SeibergWitten.LargeField
open Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

section Sheets

variable {g : ℕ} {W : Fin g → Set ℂ} {a : ℂ → EuclideanSpace ℂ (Fin g)}

/-- The values of an operator that acts on each component. -/
private theorem planeOperator_apply (ha : ContDiff ℝ ∞ a)
    {A A' C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    {α α' γ : ℂ → ℂ →L[ℝ] ℂ} {z : ℂ} {i : Fin g}
    (h : ∀ b, A z b i = α z (b i) ∧ A' z b i = α' z (b i) ∧ C z b i = γ z (b i)) :
    planeOperator α α' γ (fun z => a z i) z = planeOperator A A' C a z i := by
  have h1 : fderiv ℝ (fun z => a z i) z = _ :=
    (((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).hasFDerivAt.comp z
      (ha.differentiable (by simp) z).hasFDerivAt).fderiv
  simp only [planeOperator, PiLp.add_apply, (h _).1, (h _).2.1, (h _).2.2, h1]
  rfl

/-- Values on the sheets: at each point at most one of them counts. -/
private theorem sum_sheets {Y : Type*} {σ : ℝ → Y → ℍ[ℝ]} {F : Fin g → ℂ → ℝ × Y} {π : ℝ × Y → ℂ}
    (hπ : ∀ i, ∀ z ∈ W i, π (F i z) = z) (hi : ∀ i j, ∀ z ∈ W i ∩ W j, F i z = F j z → i = j)
    (hσ : ∀ i t y, σ t y = 0 → π (t, y) ∈ W i → ∃ j, π (t, y) ∈ W j ∧ F j (π (t, y)) = (t, y))
    {κ : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {Λ : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
    (hΛ : ∀ i, ∀ z ∈ W i, ∀ b, Λ (F i z) b = κ i z (b i)) (ha : ∀ z, (∀ i, z ∉ W i) → a z = 0)
    {x : Fin g → ℝ → Y → ℍ[ℝ]} (hx : ∀ i, ∀ z ∈ W i, x i (F i z).1 (F i z).2 = κ i z (a z i))
    (hx0 : ∀ i t y, σ t y = 0 → (t, y) ∉ F i '' W i → x i t y = 0) {t : ℝ} {y : Y}
    (h0 : σ t y = 0) : Λ (t, y) (a (π (t, y))) = ∑ i, x i t y ∧
      ‖Λ (t, y) (a (π (t, y)))‖ ^ 2 = ∑ i, ‖x i t y‖ ^ 2 := by
  have h1 (i : Fin g) (h : (t, y) ∈ F i '' W i) : π (t, y) ∈ W i ∧ F i (π (t, y)) = (t, y) := by
    obtain ⟨z, hz, h⟩ := h
    rw [← h, hπ i z hz]
    exact ⟨hz, rfl⟩
  by_cases hW : ∃ i, π (t, y) ∈ W i
  · obtain ⟨j, hj⟩ := hW
    obtain ⟨i, hW, h2⟩ := hσ j t y h0 hj
    have h3 := hx i _ hW
    rw [← hΛ i _ hW, h2] at h3
    have h4 (j : Fin g) (hj : j ≠ i) : x j t y = 0 := hx0 j t y h0 fun h =>
      hj (hi j i _ ⟨(h1 j h).1, hW⟩ ((h1 j h).2.trans h2.symm))
    rw [← h3, Finset.sum_eq_single i (fun j _ hj => h4 j hj) (by simp),
      Finset.sum_eq_single i (fun j _ hj => by simp [h4 j hj]) (by simp)]
    exact ⟨rfl, rfl⟩
  · rw [not_exists] at hW
    have h2 (i : Fin g) : x i t y = 0 := hx0 i t y h0 fun h => hW i (h1 i h).1
    simp [h2, ha _ hW]

end Sheets

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- **Sheets over a strip**: functions on the strip with one component for each sheet are normal
fields along the sheets. The norms of the functions are bounded by those of the fields, too. -/
theorem IsCurveSetting.isStripLift (hS : IsCurveSetting he u v Ω σ P B d foot R) {K : ℝ}
    {W U : Fin g → Set ℂ} {F : Fin g → ℂ → ℝ × Y} {k k' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    {α α' γ : Fin g → ℂ → ℂ →L[ℝ] ℂ} (hF : ∀ i, IsCurveChart he u v σ P B d foot K (U i) (F i) (k i)
      (k' i) (α i) (α' i) (γ i)) (hWU : ∀ i, W i ⊆ U i) (hFc : ∀ i, ContinuousOn (F i) (W i))
    {π : ℝ × Y → ℂ}
    (hπ : ∀ i, ∀ z ∈ W i, F i z ∈ interior Ω ∧ σ (F i z).1 (F i z).2 = 0 ∧ π (F i z) = z)
    (hi : ∀ i j, ∀ z ∈ W i ∩ W j, F i z = F j z → i = j)
    (hσ : ∀ i t y, σ t y = 0 → π (t, y) ∈ W i → ∃ j, π (t, y) ∈ W j ∧ F j (π (t, y)) = (t, y))
    {L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
    (hL : ∀ i, ∀ z ∈ W i, ∀ b, L (F i z) b = k i z (b i) ∧ L' (F i z) b = k' i z (b i))
    {A A' C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (hA : ∀ i, ∀ z ∈ W i, ∀ b,
      A z b i = α i z (b i) ∧ A' z b i = α' i z (b i) ∧ C z b i = γ i z (b i)) :
    IsStripLift he u v Ω σ P B d foot K W π L L' A A' C ∧
      ∀ a : ℂ → EuclideanSpace ℂ (Fin g), (∀ i, IsPlaneTest (W i) fun z => a z i) →
        ∫ z, ‖a z‖ ^ 2 ≤ K * curveIntegral e σ foot fun t y => ‖L (t, y) (a (π (t, y)))‖ ^ 2 := by
  have hL' (i : Fin g) (z : ℂ) (hz : z ∈ W i) (b : EuclideanSpace ℂ (Fin g)) := (hL i z hz b).2
  replace hL (i : Fin g) (z : ℂ) (hz : z ∈ W i) (b : EuclideanSpace ℂ (Fin g)) := (hL i z hz b).1
  have hπ' (i : Fin g) (z : ℂ) (hz : z ∈ W i) := (hπ i z hz).2.2
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have hσ' := hS.isNormalSection
  obtain ⟨C₀, hC0, hC⟩ := exists_norm_le_discMap hS.exists_norm_le
  have hc {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ∀ i, IsPlaneTest (W i) fun z => a z i) :
      ContDiff ℝ ∞ a := (contDiff_piLp 2).2 fun i => (ha i).contDiff
  have h0 {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ∀ i, IsPlaneTest (W i) fun z => a z i) (z : ℂ)
      (hz : ∀ i, z ∉ W i) : a =ᶠ[𝓝 z] 0 := by
    filter_upwards [Filter.eventually_all.2 fun i => notMem_tsupport_iff_eventuallyEq.1
      fun h => hz i ((ha i).tsupport_subset h)] with x hx
    exact PiLp.ext hx
  have h00 {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ∀ i, IsPlaneTest (W i) fun z => a z i) (z : ℂ)
      (hz : ∀ i, z ∉ W i) : a z = 0 := (h0 ha z hz).eq_of_nhds
  have h0' {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ∀ i, IsPlaneTest (W i) fun z => a z i)
      (i : Fin g) (t : ℝ) (y : Y) (h : (t, y) ∉ F i '' W i) :
      (t, y) ∉ F i '' tsupport fun z => a z i := fun h' => h (image_mono (ha i).tsupport_subset h')
  have ht (a : ℂ → EuclideanSpace ℂ (Fin g)) (i : Fin g) : tsupport (fun z => a z i) ⊆ tsupport a :=
    closure_mono fun z (hz : a z i ≠ 0) (h : a z = 0) => hz (by simp [h])
  -- the parts of the curve where a function counts
  have hZ {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ∀ i, IsPlaneTest (W i) fun z => a z i)
      (i : Fin g) : IsClosed (F i '' tsupport fun z => a z i) ∧
        F i '' (tsupport fun z => a z i) ⊆ interior Ω := by
    refine ⟨((ha i).hasCompactSupport.isCompact.image_of_continuousOn
      ((hFc i).mono (ha i).tsupport_subset)).isClosed, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hπ i z ((ha i).tsupport_subset hz)).1
  -- the norms in mean square
  have hU {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ∀ i, IsPlaneTest (W i) fun z => a z i)
      (i : Fin g) : IsPlaneTest (U i) fun z => a z i :=
    ⟨(ha i).contDiff, (ha i).hasCompactSupport, (ha i).tsupport_subset.trans (hWU i)⟩
  have hint {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ∀ i, IsPlaneTest (W i) fun z => a z i)
      {κ : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {Λ : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
      (hΛ : ∀ i, ∀ z ∈ W i, ∀ b, Λ (F i z) b = κ i z (b i)) {x : Fin g → ℝ → Y → ℍ[ℝ]}
      (hxt : ∀ i, IsTestField univ (x i))
      (hx : ∀ i, ∀ z ∈ U i, x i (F i z).1 (F i z).2 = κ i z (a z i))
      (hx0 : ∀ i t y, σ t y = 0 → (t, y) ∉ F i '' (tsupport fun z => a z i) → x i t y = 0)
      (hκ : κ = k ∨ κ = k') {φ : ℝ → Y → ℍ[ℝ]}
      (hφ : ∀ t y, σ t y = 0 → φ t y = Λ (t, y) (a (π (t, y)))) :
      curveIntegral e σ foot (fun t y => ‖φ t y‖ ^ 2) ≤ K * ∫ z, ‖a z‖ ^ 2 ∧
        ∫ z, ‖a z‖ ^ 2 ≤ K * curveIntegral e σ foot fun t y => ‖φ t y‖ ^ 2 := by
    have h2 (i : Fin g) (t : ℝ) (y : Y) (h : σ t y = 0) (h' : x i t y ≠ 0) :
        (t, y) ∈ F i '' (tsupport fun z => a z i) := by_contra fun h3 => h' (hx0 i t y h h3)
    have h3 (i : Fin g) := (hF i).curveIntegral_le (x i) (hxt i).1.continuous _
      (ha i).hasCompactSupport (hU ha i).tsupport_subset (h2 i) _
        (hκ.imp (fun h => h ▸ hx i) fun h => h ▸ hx i)
    have h5 (i : Fin g) : ∫ z in U i, ‖a z i‖ ^ 2 = ∫ z, ‖a z i‖ ^ 2 :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hz ((hU ha i).tsupport_subset h), norm_zero,
          zero_pow two_ne_zero]
    have h4 (i : Fin g) : Integrable fun z => ‖a z i‖ ^ 2 :=
      ((ha i).contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport
        ((ha i).hasCompactSupport.mono fun z hz hz' => hz (by simp [hz']))
    rw [curveIntegral_eq_sum hn hn1 hS.contMDiff hS.dotProduct_self hS.isNormalSection
      hS.isRetraction hS.exists_norm_le hS.exists_norm_pathDerivs_le
      (f := fun i t y => ‖x i t y‖ ^ 2) (fun i => (hxt i).1.continuous.norm.pow 2)
      (fun i => (hxt i).2.1.mono fun p hp hp' => hp (by simp [hp'])) (fun i t y => sq_nonneg _)
      (fun i => (closure_minimal (fun p hp => h2 i p.1 p.2 hp.1 fun h => hp.2 (by simp [h]))
        (hZ ha i).1).trans ((hZ ha i).2.trans interior_subset)) fun t y h => by
          rw [hφ t y h]
          exact (sum_sheets hπ' hi hσ hΛ (h00 ha) (fun i z hz => hx i z (hWU i hz))
            (fun i t y h h' => hx0 i t y h (h0' ha i t y h')) h).2]
    simp only [h5] at h3
    simp only [EuclideanSpace.norm_sq_eq]
    rw [integral_finsetSum _ fun i _ => h4 i, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun i _ => (h3 i).1, Finset.sum_le_sum fun i _ => (h3 i).2⟩
  have hsp (f : Fin g → ℝ → Y → ℍ[ℝ]) : spread σ d foot (fun t y => ∑ i, f i t y) =
      fun t y => ∑ i, spread σ d foot (f i) t y := by
    funext t y
    simp only [spread, Finset.smul_sum]
  refine ⟨⟨fun i t y h1 h => ?_, fun a ha => ?_, fun a ha => ?_, fun φ _ a ha h => ?_⟩,
    fun a ha => ?_⟩
  · obtain ⟨j, hj, h2⟩ := hσ i t y h1 h
    exact h2 ▸ (hπ j _ hj).1
  · choose η w h1 h2 h3 h4 h5 h6 h7 using fun i => (hF i).exists_field _ (hU ha i)
    have h8 (Ω' : Set (ℝ × Y))
        (h : ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → π (foot p) ∈ tsupport a → p ∈ Ω') (i : Fin g) :
        IsTestField Ω' (spread σ d foot (η i)) := h7 i Ω' fun p hp ⟨z, hz, hpz⟩ => by
      refine h p hp ?_
      rw [← hpz, hπ' i z ((ha i).tsupport_subset hz)]
      exact ht a i hz
    refine ⟨fun t y => ∑ i, η i t y, fun t y => ∑ i, w i t y, .sum h1, .sum h2, fun t y => ?_,
      fun t y h => ⟨?_, ?_, ?_⟩, fun Ω' h => hsp η ▸ .sum (h8 Ω' h)⟩
    · simp only [Finset.mul_sum, Finset.sum_mul, h3]
    · exact (sum_sheets hπ' hi hσ hL (h00 ha) (fun i z hz => (h5 i z (hWU i hz)).1)
        (fun i t y h h' => (h6 i t y h (h0' ha i t y h')).1) h).1.symm
    · refine (sum_sheets hπ' hi hσ hL' (a := planeOperator A A' C a) (fun z hz => ?_)
        (fun i z hz => ?_) (fun i t y h h' => (h6 i t y h (h0' ha i t y h')).2) h).1.symm
      · simp [planeOperator, (h0 ha z hz).fderiv_eq, (h0 ha z hz).eq_of_nhds]
      · rw [(h5 i z (hWU i hz)).2, planeOperator_apply (hc ha) (hA i z hz)]
    · refine (Finset.sum_congr rfl fun i _ => h4 i t y h).trans ?_
      rw [← curveOperator_sum fun i => (isTestField_normalField hn hS.contMDiff
        (h8 univ (fun _ _ _ => mem_univ _) i)).1]
      exact congrArg (fun N => curveOperator he u P B σ N t y)
        (funext₂ fun _ _ => normalField_sum.symm)
  · choose w h1 h2 h3 h4 using fun i => (hF i).exists_conormal _ (hU ha i)
    refine ⟨fun t y => ∑ i, w i t y, .sum h1, fun t y h b b' hb hb' => ?_, fun t y h => ?_,
      fun Ω' h => hsp w ▸ .sum fun i => ?_⟩
    · rw [sum_inner]
      exact Finset.sum_eq_zero fun i _ => h2 i t y h b b' hb hb'
    · exact (sum_sheets hπ' hi hσ hL' (h00 ha) (fun i z hz => h3 i z (hWU i hz))
        (fun i t y h h' => h4 i t y h (h0' ha i t y h')) h).1.symm
    · refine isTestField_spread hσ'.contMDiff hσ'.imQ_mul hn hn1 hS.contMDiff hS.dotProduct_self
        hS.isRetraction hC0 hC (h1 i).1 ((ha i).hasCompactSupport.isCompact.image_of_continuousOn
          ((hFc i).mono (ha i).tsupport_subset)) ?_
          (fun t y h h' => by_contra fun h5 => h' (h4 i t y h h5)) fun p hp ⟨z, hz, hpz⟩ => ?_
      · rintro _ ⟨z, hz, rfl⟩
        exact hσ'.mem_regularSet hn1 hS.dotProduct_self
          (interior_subset (hπ i z ((ha i).tsupport_subset hz)).1)
          (hπ i z ((ha i).tsupport_subset hz)).2.1
      · refine h p hp ?_
        rw [← hpz, hπ' i z ((ha i).tsupport_subset hz)]
        exact ht a i hz
  · rcases h with h | h
    · choose η w h1 _ _ _ h5 h6 _ using fun i => (hF i).exists_field _ (hU ha i)
      exact (hint ha hL h1 (fun i z hz => (h5 i z hz).1) (fun i t y h h' => (h6 i t y h h').1)
        (.inl rfl) h).1
    · choose w h1 _ h3 h4 using fun i => (hF i).exists_conormal _ (hU ha i)
      exact (hint ha hL' h1 h3 h4 (.inr rfl) h).1
  · choose η w h1 _ _ _ h5 h6 _ using fun i => (hF i).exists_field _ (hU ha i)
    exact (hint ha hL h1 (fun i z hz => (h5 i z hz).1) (fun i t y h h' => (h6 i t y h h').1)
      (.inl rfl) fun _ _ _ => rfl).2

end SeibergWitten.VortexSurface
