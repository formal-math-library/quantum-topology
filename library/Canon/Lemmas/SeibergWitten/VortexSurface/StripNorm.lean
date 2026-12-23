/-
The norms of the fields along a holomorphic curve that belong to functions on a strip.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveChart
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCongr
import Canon.Lemmas.SeibergWitten.VortexSurface.StripUnion

/-!
# Norms of functions on a strip

Functions on a strip are normal fields along the curve over it. Their norms in mean square are
bounded by those of the fields, if this is so for functions on each part of a finite open cover. If
each component of the functions belongs to a sheet of the curve, this follows from the coordinates
on the sheets. The norms of the fields are bounded by those of the functions in the same way.

## Main results

* `SeibergWitten.VortexSurface.IsStripLift.integral_le`: functions are bounded by their fields.
* `SeibergWitten.VortexSurface.IsStripLift.curveIntegral_le_of_sheets`: the fields are bounded.
-/

open MeasureTheory SeibergWitten.DiscSurface SeibergWitten.LargeField Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {K : ℝ}
  {W : Fin g → Set ℂ} {π : ℝ × Y → ℂ} {L L' Λ : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
  {A A' C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}

omit [T2Space Y] [CompactSpace Y] in
/-- The fields of functions on a strip can be integrated over the curve. -/
private theorem IsStripLift.isCurveFunction
    (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C)
    (hS : IsCurveSetting he u v Ω σ P B d foot R) (hΛ : Λ = L ∨ Λ = L')
    {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ∀ i, IsPlaneTest (W i) fun z => a z i)
    {φ : ℝ → Y → ℍ[ℝ]} (hφ : IsTestField univ φ)
    (hφa : ∀ t y, σ t y = 0 → φ t y = Λ (t, y) (a (π (t, y)))) :
    IsCurveFunction σ Ω fun t y => ‖φ t y‖ ^ 2 := by
  obtain ⟨ψ, -, h1, h2⟩ := h.exists_isTestField hΛ ha
  have h3 := h2 {p | ‖σ p.1 p.2‖ < d → π (foot p) ∈ tsupport a} fun p _ hp _ => hp
  refine ⟨hφ.1.continuous.norm.pow 2, hφ.2.1.mono fun p hp hp' => hp (by simp [hp']),
    (closure_minimal (t := {p | σ p.1 p.2 = 0} ∩
      tsupport fun p : ℝ × Y => spread σ d foot ψ p.1 p.2) (fun p hp => ⟨hp.1, ?_⟩)
      ((isClosed_eq hS.isNormalSection.contMDiff.continuous continuous_const).inter
        (isClosed_tsupport _))).trans fun p hp => ?_⟩
  · refine subset_tsupport _ fun h4 => hp.2 ?_
    have h5 := (spread_of_eq_zero hS.isRetraction hp.1).symm.trans h4
    rw [h1 _ _ hp.1, ← hφa _ _ hp.1] at h5
    simp [h5]
  · have h4 := h3.2.2 hp.2 (by
      rw [show σ p.1 p.2 = 0 from hp.1, norm_zero]
      exact hS.isRetraction.pos)
    rw [hS.isRetraction.eq_self p hp.1] at h4
    obtain ⟨i, hi⟩ := mem_iUnion.1 ((isPlaneTest_of_components ha).tsupport_subset h4)
    exact interior_subset (h.mem_interior i p.1 p.2 hp.1 hi)

/-- The norm of the field of a function on a strip is not negative. -/
theorem IsStripLift.curveIntegral_nonneg
    (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C)
    (hS : IsCurveSetting he u v Ω σ P B d foot R) (hΛ : Λ = L ∨ Λ = L')
    {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ∀ i, IsPlaneTest (W i) fun z => a z i)
    {φ : ℝ → Y → ℍ[ℝ]} (hφ : IsTestField univ φ)
    (hφa : ∀ t y, σ t y = 0 → φ t y = Λ (t, y) (a (π (t, y)))) :
    0 ≤ curveIntegral e σ foot fun t y => ‖φ t y‖ ^ 2 :=
  ge_of_tendsto' ((h.isCurveFunction hS hΛ ha hφ hφa).tendsto_curveIntegral
    (contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero)
    (fun y => dotProduct_direction_self he u (hS.field_ne_zero y)) hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le).2 fun r => mul_nonneg (by positivity) (integral_nonneg fun p => sq_nonneg _)

/-- The norm of the field of a function on a strip is monotone. -/
private theorem IsStripLift.curveIntegral_mono
    (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C)
    (hS : IsCurveSetting he u v Ω σ P B d foot R) (hΛ : Λ = L ∨ Λ = L')
    {a b : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ∀ i, IsPlaneTest (W i) fun z => a z i)
    (hb : ∀ i, IsPlaneTest (W i) fun z => b z i) {φ ψ : ℝ → Y → ℍ[ℝ]} (hφ : IsTestField univ φ)
    (hψ : IsTestField univ ψ) (hφa : ∀ t y, σ t y = 0 → φ t y = Λ (t, y) (a (π (t, y))))
    (hψb : ∀ t y, σ t y = 0 → ψ t y = Λ (t, y) (b (π (t, y))))
    (hab : ∀ t y, σ t y = 0 → ‖φ t y‖ ≤ ‖ψ t y‖) :
    curveIntegral e σ foot (fun t y => ‖φ t y‖ ^ 2) ≤
      curveIntegral e σ foot fun t y => ‖ψ t y‖ ^ 2 :=
  VortexSurface.curveIntegral_le (contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero)
    (fun y => dotProduct_direction_self he u (hS.field_ne_zero y)) hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le (h.isCurveFunction hS hΛ ha hφ hφa) (h.isCurveFunction hS hΛ hb hψ hψb)
    fun t y h0 => pow_le_pow_left₀ (norm_nonneg _) (hab t y h0) 2

/-- A lower bound for the fields of functions on a strip follows from lower bounds on the parts of a
cover. -/
private theorem IsStripLift.integral_le_of_cover
    (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C)
    (hS : IsCurveSetting he u v Ω σ P B d foot R) (hΛ : Λ = L ∨ Λ = L') {ι : Type*} [Fintype ι]
    {O : ι → Set ℂ} (hO : ∀ n, IsOpen (O n)) (hO' : ⋃ n, O n = univ) {N : ℝ} (hN0 : 0 ≤ N)
    (hN : ∀ (n : ι) (φ : ℝ → Y → ℍ[ℝ]) (a : ℂ → EuclideanSpace ℂ (Fin g)), IsTestField univ φ →
      (∀ i, IsPlaneTest (W i ∩ O n) fun z => a z i) →
      (∀ t y, σ t y = 0 → φ t y = Λ (t, y) (a (π (t, y)))) →
        ∫ z, ‖a z‖ ^ 2 ≤ N * curveIntegral e σ foot fun t y => ‖φ t y‖ ^ 2)
    {φ : ℝ → Y → ℍ[ℝ]} (hφ : IsTestField univ φ) {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : ∀ i, IsPlaneTest (W i) fun z => a z i)
    (hφa : ∀ t y, σ t y = 0 → φ t y = Λ (t, y) (a (π (t, y)))) :
    ∫ z, ‖a z‖ ^ 2 ≤
      Fintype.card ι ^ 2 * N * curveIntegral e σ foot fun t y => ‖φ t y‖ ^ 2 := by
  have ha' := isPlaneTest_of_components ha
  obtain ⟨b, h1, h2, h3, -⟩ := IsPlaneTest.exists_sum_eq hO (a := a)
    ⟨ha'.contDiff, ha'.hasCompactSupport, hO' ▸ subset_univ _⟩
  have h4 (n : ι) (i : Fin g) : IsPlaneTest (W i ∩ O n) fun z => b n z i := by
    have h4 : tsupport (fun z => b n z i) ⊆ tsupport fun z => a z i :=
      closure_mono fun z hz hz' => hz (by
        obtain ⟨r, -, h5⟩ := h2 n z
        change b n z i = 0
        rw [h5, PiLp.smul_apply, show a z i = 0 from hz', smul_zero])
    have h5 := (h1 n).component i
    exact ⟨h5.contDiff, h5.hasCompactSupport,
      subset_inter (h4.trans (ha i).tsupport_subset) h5.tsupport_subset⟩
  have h5 (n : ι) (i : Fin g) : IsPlaneTest (W i) fun z => b n z i :=
    ⟨(h4 n i).contDiff, (h4 n i).hasCompactSupport, (h4 n i).tsupport_subset.trans
      inter_subset_left⟩
  choose ψ h6 h7 _ using fun n => h.exists_isTestField hΛ (h5 n)
  have h8 (n : ι) := (hN n _ _ (h6 n) (h4 n) (h7 n)).trans (mul_le_mul_of_nonneg_left
    (h.curveIntegral_mono hS hΛ (h5 n) ha (h6 n) hφ (h7 n) hφa fun t y h0 => by
      obtain ⟨r, hr, h8⟩ := h2 n (π (t, y))
      rw [h7 n t y h0, hφa t y h0, h8, map_smul, norm_smul, Real.norm_of_nonneg hr.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hr.2) hN0)
  have hi (n : ι) : Integrable fun z => ‖b n z‖ ^ 2 :=
    ((h1 n).contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport
      ((h1 n).hasCompactSupport.mono fun z hz hz' => hz (by simp [hz']))
  calc ∫ z, ‖a z‖ ^ 2 ≤ ∫ z, Fintype.card ι * ∑ n, ‖b n z‖ ^ 2 := by
        refine integral_mono ((ha'.contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport
          (ha'.hasCompactSupport.mono fun z hz hz' => hz (by simp [hz'])))
          ((integrable_finsetSum _ fun n _ => hi n).const_mul _) fun z => ?_
        rw [← h3 z, ← Finset.card_univ]
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
          sq_sum_le_card_mul_sum_sq
    _ = Fintype.card ι * ∑ n, ∫ z, ‖b n z‖ ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun n _ => hi n]
    _ ≤ Fintype.card ι * ∑ _n : ι, N * curveIntegral e σ foot fun t y => ‖φ t y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => h8 n) (Nat.cast_nonneg _)
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        ring

/-- A lower bound for the fields of functions on a strip over which the curve has one sheet for each
component. -/
private theorem IsStripLift.integral_le_of_sheets
    (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C)
    (hS : IsCurveSetting he u v Ω σ P B d foot R) (hΛ : Λ = L ∨ Λ = L') {K₁ : ℝ} (hK₁ : 0 ≤ K₁)
    {V : Fin g → Set ℂ} (hWV : ∀ i, W i ⊆ V i) {F : Fin g → ℂ → ℝ × Y}
    {k k' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {A₁ A₁' C₁ : Fin g → ℂ → ℂ →L[ℝ] ℂ}
    (hF : ∀ i, IsCurveChart he u v σ P B d foot K₁ (V i) (F i) (k i) (k' i) (A₁ i) (A₁' i) (C₁ i))
    (hFσ : ∀ i, ∀ z ∈ V i, σ (F i z).1 (F i z).2 = 0 ∧ π (F i z) = z ∧
      ∀ b, L (F i z) b = k i z (b i) ∧ L' (F i z) b = k' i z (b i))
    (hσ : ∀ i t y, σ t y = 0 → π (t, y) ∈ W i → ∃ j, π (t, y) ∈ V j ∧ F j (π (t, y)) = (t, y))
    {φ : ℝ → Y → ℍ[ℝ]} (hφ : IsTestField univ φ) {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : ∀ i, IsPlaneTest (W i) fun z => a z i)
    (hφa : ∀ t y, σ t y = 0 → φ t y = Λ (t, y) (a (π (t, y)))) :
    ∫ z, ‖a z‖ ^ 2 ≤ g * K₁ * curveIntegral e σ foot fun t y => ‖φ t y‖ ^ 2 := by
  obtain ⟨q, hq, hqΛ⟩ : ∃ q : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ], (q = k ∨ q = k') ∧
      ∀ i, ∀ z ∈ V i, ∀ b, Λ (F i z) b = q i z (b i) := by
    obtain rfl | rfl := hΛ
    · exact ⟨k, .inl rfl, fun i z hz b => ((hFσ i z hz).2.2 b).1⟩
    · exact ⟨k', .inr rfl, fun i z hz b => ((hFσ i z hz).2.2 b).2⟩
  have haV (i : Fin g) : tsupport (fun z => a z i) ⊆ V i := (ha i).tsupport_subset.trans (hWV i)
  let b (i : Fin g) (z : ℂ) : EuclideanSpace ℂ (Fin g) := EuclideanSpace.single i (a z i)
  have hb (i j : Fin g) : IsPlaneTest (W j) fun z => b i z j := by
    by_cases hij : j = i
    · subst hij
      simpa [b] using ha j
    · simpa [b, hij] using (⟨contDiff_const, .of_support_subset_isCompact isCompact_empty (by simp),
        by simp [tsupport]⟩ : IsPlaneTest (W j) fun _ : ℂ => (0 : ℂ))
  choose ψ h1 h2 _ using fun i => h.exists_isTestField hΛ (hb i)
  -- the fields of the components
  have h3 (i : Fin g) (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : ψ i t y ≠ 0) :
      π (t, y) ∈ tsupport (fun z => a z i) ∧ F i (π (t, y)) = (t, y) := by
    rw [h2 i t y h0] at hy
    have h4 : a (π (t, y)) i ≠ 0 := fun h4 => hy (by
      rw [show b i (π (t, y)) = 0 by ext; simp [b, h4], map_zero])
    have h5 := subset_tsupport (fun z => a z i) h4
    obtain ⟨j, h6, h7⟩ := hσ i t y h0 ((ha i).tsupport_subset h5)
    rw [← h7, hqΛ j _ h6, h7] at hy
    by_cases hij : j = i
    · exact ⟨h5, hij ▸ h7⟩
    · exact absurd (by simp [b, hij]) hy
  have h4 (i : Fin g) : ∫ z, ‖a z i‖ ^ 2 ≤
      K₁ * curveIntegral e σ foot fun t y => ‖φ t y‖ ^ 2 := by
    have h5 := ((hF i).curveIntegral_le (ψ i) (h1 i).1.continuous (tsupport fun z => a z i)
      (ha i).hasCompactSupport (haV i) (fun t y h0 hy => ⟨_, h3 i t y h0 hy⟩) (fun z => a z i)
      (hq.imp (fun h z hz => ?_) fun h z hz => ?_)).2
    · rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_] at h5
      · refine h5.trans (mul_le_mul_of_nonneg_left (h.curveIntegral_mono hS hΛ (hb i) ha (h1 i) hφ
          (h2 i) hφa fun t y h0 => ?_) hK₁)
        by_cases hy : ψ i t y = 0
        · rw [hy, norm_zero]
          exact norm_nonneg _
        · obtain ⟨h6, h7⟩ := h3 i t y h0 hy
          refine (congrArg norm ?_).le
          rw [h2 i t y h0, hφa t y h0, ← h7, hqΛ i _ (haV i h6), hqΛ i _ (haV i h6)]
          simp [b]
      · rw [image_eq_zero_of_notMem_tsupport fun h => hz (haV i h), norm_zero, zero_pow two_ne_zero]
    all_goals
      obtain ⟨h6, h7, -⟩ := hFσ i z hz
      rw [h2 i _ _ h6, hqΛ i z hz, h7, h]
      simp [b]
  have h5 (i : Fin g) : Integrable fun z => ‖a z i‖ ^ 2 :=
    ((ha i).contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport
      ((ha i).hasCompactSupport.mono fun z hz hz' => hz (by simp [show a z i = 0 from hz']))
  simp only [EuclideanSpace.norm_sq_eq]
  rw [integral_finsetSum _ fun i _ => h5 i]
  refine (Finset.sum_le_sum fun i _ => h4 i).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_assoc]

/-- **The norm of a function on a strip** is bounded by the norm of its field, if this is so over
the part `O₀` of the strip. Over the parts `O n` the components of the functions are those in
coordinates on sheets. -/
theorem IsStripLift.integral_le (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C)
    (hS : IsCurveSetting he u v Ω σ P B d foot R) (hΛ : Λ = L ∨ Λ = L') {ι : Type*} [Fintype ι]
    {O₀ : Set ℂ} {O : ι → Set ℂ} (hO₀ : IsOpen O₀) (hO : ∀ n, IsOpen (O n))
    (hOO : O₀ ∪ ⋃ n, O n = univ) {V : ι → Fin g → Set ℂ} (hWV : ∀ n i, W i ∩ O n ⊆ V n i)
    {K₁ : ℝ} (hK₁ : 0 ≤ K₁) {F : ι → Fin g → ℂ → ℝ × Y} {k k' : ι → Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    {A₁ A₁' C₁ : ι → Fin g → ℂ → ℂ →L[ℝ] ℂ}
    (hF : ∀ n i, IsCurveChart he u v σ P B d foot K₁ (V n i) (F n i) (k n i) (k' n i) (A₁ n i)
      (A₁' n i) (C₁ n i))
    (hFV : ∀ n i, ∀ z ∈ V n i, σ (F n i z).1 (F n i z).2 = 0 ∧ π (F n i z) = z ∧
      ∀ b, L (F n i z) b = k n i z (b i) ∧ L' (F n i z) b = k' n i z (b i))
    (hFσ : ∀ n i p, π p ∈ V n i → ∃ j, π p ∈ V n j ∧ F n j (π p) = p) {N : ℝ}
    (hN : ∀ (φ : ℝ → Y → ℍ[ℝ]) (a : ℂ → EuclideanSpace ℂ (Fin g)), IsTestField univ φ →
      (∀ i, IsPlaneTest (W i ∩ O₀) fun z => a z i) →
      (∀ t y, σ t y = 0 → φ t y = Λ (t, y) (a (π (t, y)))) →
        ∫ z, ‖a z‖ ^ 2 ≤ N * curveIntegral e σ foot fun t y => ‖φ t y‖ ^ 2)
    {φ : ℝ → Y → ℍ[ℝ]} (hφ : IsTestField univ φ) {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : ∀ i, IsPlaneTest (W i) fun z => a z i)
    (hφa : ∀ t y, σ t y = 0 → φ t y = Λ (t, y) (a (π (t, y)))) :
    ∫ z, ‖a z‖ ^ 2 ≤ (Fintype.card ι + 1) ^ 2 * max (g * K₁) N *
      curveIntegral e σ foot fun t y => ‖φ t y‖ ^ 2 := by
  have h0 {W₁ : Fin g → Set ℂ} (hW : ∀ i, W₁ i ⊆ W i) :
      IsStripLift he u v Ω σ P B d foot K W₁ π L L' A A' C := h.congr hS.isRetraction hW
    (fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩) fun _ _ _ => ⟨rfl, rfl, rfl⟩
  have h1 := h.integral_le_of_cover hS hΛ (ι := Option ι) (O := fun n => n.elim O₀ O)
    (N := max (g * K₁) N) (Option.forall.2 ⟨hO₀, hO⟩) (by rw [iUnion_option]; exact hOO)
    (le_max_of_le_left (by positivity)) (Option.forall.2 ⟨fun φ a hφ ha hφa => ?_,
      fun n φ a hφ ha hφa => ?_⟩) hφ ha hφa
  · rwa [Fintype.card_option, Nat.cast_add, Nat.cast_one] at h1
  · exact (hN φ a hφ ha hφa).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      ((h0 fun _ => inter_subset_left).curveIntegral_nonneg hS hΛ ha hφ hφa))
  · have h1 := h0 fun i => inter_subset_left (t := O n)
    exact (h1.integral_le_of_sheets hS hΛ hK₁ (hWV n) (hF n) (hFV n)
      (fun i t y _ hy => hFσ n i (t, y) (hWV n i hy)) hφ ha hφa).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (h1.curveIntegral_nonneg hS hΛ ha hφ hφa))

/-- **The norm of the field of a function on a strip** is bounded by the norm of the function, if
this is so over the part `O₀` of the strip. Over the parts `O n` the components of the functions are
those in coordinates on sheets. -/
theorem IsStripLift.curveIntegral_le_of_sheets
    (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C)
    (hS : IsCurveSetting he u v Ω σ P B d foot R) (hΛ : Λ = L ∨ Λ = L') (hW : ∀ i, IsOpen (W i))
    {ι : Type*} [Fintype ι] {O₀ : Set ℂ} {O : ι → Set ℂ} (hO₀ : IsOpen O₀) (hO : ∀ n, IsOpen (O n))
    (hOO : O₀ ∪ ⋃ n, O n = univ) {V : ι → Fin g → Set ℂ} (hWV : ∀ n i, W i ∩ O n ⊆ V n i)
    {K₁ : ℝ} (hK₁ : 0 ≤ K₁) {F : ι → Fin g → ℂ → ℝ × Y} {k k' : ι → Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    {A₁ A₁' C₁ : ι → Fin g → ℂ → ℂ →L[ℝ] ℂ}
    (hF : ∀ n i, IsCurveChart he u v σ P B d foot K₁ (V n i) (F n i) (k n i) (k' n i) (A₁ n i)
      (A₁' n i) (C₁ n i))
    (hFV : ∀ n i, ∀ z ∈ V n i, σ (F n i z).1 (F n i z).2 = 0 ∧ π (F n i z) = z ∧
      ∀ b, L (F n i z) b = k n i z (b i) ∧ L' (F n i z) b = k' n i z (b i))
    (hFσ : ∀ n i p, π p ∈ V n i → ∃ j, π p ∈ V n j ∧ F n j (π p) = p) {N : ℝ}
    (hN : ∀ (φ : ℝ → Y → ℍ[ℝ]) (a : ℂ → EuclideanSpace ℂ (Fin g)), IsTestField univ φ →
      (∀ i, IsPlaneTest (W i ∩ O₀) fun z => a z i) →
      (∀ t y, σ t y = 0 → φ t y = Λ (t, y) (a (π (t, y)))) →
        curveIntegral e σ foot (fun t y => ‖φ t y‖ ^ 2) ≤ N * ∫ z, ‖a z‖ ^ 2)
    {φ : ℝ → Y → ℍ[ℝ]} {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : ∀ i, IsPlaneTest (W i) fun z => a z i)
    (hφa : ∀ t y, σ t y = 0 → φ t y = Λ (t, y) (a (π (t, y)))) :
    curveIntegral e σ foot (fun t y => ‖φ t y‖ ^ 2) ≤
      (Fintype.card ι * g + 1) * max K₁ N * ∫ z, ‖a z‖ ^ 2 := by
  let W' (n : Option (ι × Fin g)) (i : Fin g) : Set ℂ :=
    n.elim (W i ∩ O₀) fun n => {z | z ∈ W i ∩ O n.1 ∧ i = n.2}
  have hW' (n : Option (ι × Fin g)) (i : Fin g) : IsOpen (W' n i) ∧ W' n i ⊆ W i := by
    cases n
    · exact ⟨(hW i).inter hO₀, inter_subset_left⟩
    · exact ⟨((hW i).inter (hO _)).inter isOpen_const, fun z hz => hz.1.1⟩
  have hWu (i : Fin g) : ⋃ n, W' n i = W i := by
    refine (iUnion_subset fun n => (hW' n i).2).antisymm fun z hz => ?_
    obtain h1 | h1 := (hOO ▸ mem_univ z : z ∈ O₀ ∪ ⋃ n, O n)
    · exact mem_iUnion.2 ⟨none, hz, h1⟩
    · obtain ⟨n, h1⟩ := mem_iUnion.1 h1
      exact mem_iUnion.2 ⟨some (n, i), ⟨hz, h1⟩, rfl⟩
  have h1 := hS.curveIntegral_le_iUnion (K := max K₁ N) (le_max_of_le_left hK₁)
    (fun n i => (hW' n i).1) (fun n => h.congr hS.isRetraction (fun i => (hW' n i).2)
      (fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩) fun _ _ _ => ⟨rfl, rfl, rfl⟩) hΛ
    (fun n f b hf hb hfb => ?_) (fun i => (hWu i).symm ▸ ha i) hφa
  · rwa [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul,
      Nat.cast_one] at h1
  have hmax {r q : ℝ} (hr : r ≤ q * ∫ z, ‖b z‖ ^ 2) (hq : q ≤ max K₁ N) :
      r ≤ max K₁ N * ∫ z, ‖b z‖ ^ 2 :=
    hr.trans (mul_le_mul_of_nonneg_right hq (integral_nonneg fun z => sq_nonneg _))
  rcases n with _ | ⟨n, j⟩
  · exact hmax (hN f b hf hb hfb) (le_max_right _ _)
  -- the components on the sheets
  obtain ⟨q, hq, hqΛ⟩ : ∃ q : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ], (q = k n ∨ q = k' n) ∧
      ∀ i, ∀ z ∈ V n i, ∀ b, Λ (F n i z) b = q i z (b i) := by
    obtain rfl | rfl := hΛ
    · exact ⟨k n, .inl rfl, fun i z hz b => ((hFV n i z hz).2.2 b).1⟩
    · exact ⟨k' n, .inr rfl, fun i z hz b => ((hFV n i z hz).2.2 b).2⟩
  have hbV (z : ℂ) (hz : z ∈ tsupport fun z => b z j) : z ∈ V n j :=
    hWV n j ((hb j).tsupport_subset hz).1
  have hb0 (i : Fin g) (hij : i ≠ j) (z : ℂ) : b z i = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun z => b z i) fun h =>
      hij ((hb i).tsupport_subset h).2
  have hint {a : ℂ → ℂ} {W : Set ℂ} (ha : IsPlaneTest W a) : Integrable fun z => ‖a z‖ ^ 2 :=
    (ha.contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (ha.hasCompactSupport.mono fun z hz hz' => hz (by simp [hz']))
  have h2 := ((hF n j).curveIntegral_le f hf.1.continuous (tsupport fun z => b z j)
    (hb j).hasCompactSupport hbV (fun t y h0 hy => ?_) (fun z => b z j)
    (hq.imp (fun h z hz => ?_) fun h z hz => ?_)).1
  · have h3 (z : ℂ) : ‖b z‖ ^ 2 = ‖b z j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single j (fun i _ hij => by simp [hb0 i hij])
        (by simp)]
    refine hmax (h2.trans (mul_le_mul_of_nonneg_left ?_ hK₁)) (le_max_left _ _)
    simp only [h3]
    exact setIntegral_le_integral (hint (hb j)) (.of_forall fun z => sq_nonneg _)
  · rw [hfb t y h0] at hy
    have h3 : b (π (t, y)) j ≠ 0 := fun h3 => hy (by
      rw [show b (π (t, y)) = 0 from PiLp.ext fun i => ?_, map_zero]
      by_cases hij : i = j
      · exact hij ▸ h3
      · exact hb0 i hij _)
    have h4 := subset_tsupport (fun z => b z j) h3
    obtain ⟨i, h5, h6⟩ := hFσ n j (t, y) (hbV _ h4)
    rw [← h6, hqΛ i _ h5, h6] at hy
    obtain rfl : i = j := by_contra fun hij => hy (by rw [hb0 i hij, map_zero])
    exact ⟨_, h4, h6⟩
  all_goals
    obtain ⟨h3, h4, -⟩ := hFV n j z hz
    rw [hfb _ _ h3, hqΛ j z hz, h4, h]

end SeibergWitten.VortexSurface
