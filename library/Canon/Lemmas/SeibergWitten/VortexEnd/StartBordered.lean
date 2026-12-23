/-
The adjoint of the deformed linearised equations at approximate solutions near currents.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Patches
import Canon.Lemmas.SeibergWitten.VortexEnd.StartCut
import Canon.Lemmas.SeibergWitten.VortexEnd.StartSpinor
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderedEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedRules
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeNorm

/-!
# The deformed adjoint equation at the start

If the linearised equation of a current, made complex linear at some times, can be solved with
further unknowns and equations, then the formal adjoint of the Seiberg-Witten equations, linearised
at an approximate solution and deformed in the same way, is injective with a uniform bound.

## Main result

* `SeibergWitten.VortexEnd.exists_pathMean_le_of_isBorderedSolvable`
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The real inequalities. -/
private theorem add_le_of_estimates {u u₁ u₂ x F F' G w w' D J a b s l η ε A τ : ℝ}
    (hu : 0 ≤ u) (hx : 0 ≤ x) (hF : 0 ≤ F) (hG : 0 ≤ G) (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 < l)
    (hη : 0 ≤ η) (hε1 : ε ≤ 1) (hA : 0 ≤ A) (hτ : 0 ≤ τ) (h1 : u ≤ u₁ + u₂)
    (h2 : u₂ ≤ u) (h3 : u₁ ≤ a * (J + u / l) + η * (u + w)) (h4 : J ≤ F + (ε + s) * u)
    (h5 : w ≤ F + A * (u + x)) (h6 : u₂ + x ≤ b * (F' + G) + τ * (u₂ + w' + x))
    (h7 : F' ≤ F + D + 3 * ε * u) (h8 : D ≤ a * u / l + η * (u + w)) (h9 : w' ≤ w + D + 2 * ε * u)
    (k1 : a * s ≤ 1 / 8) (k2 : 8 * (a * (1 + b)) ≤ l) (k3 : η * ((1 + b) * (1 + A)) ≤ 1 / 32)
    (k4 : ε * (a + 3 * b) ≤ 1 / 32) (k5 : τ * (5 + A) ≤ 1 / 32) :
    u + x ≤ 2 * (a + b + 1) * (F + G) := by
  obtain ⟨E, hE⟩ : ∃ E, E = u + x + F := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by linarith
  obtain ⟨N, hN⟩ : ∃ N, N = η * ((1 + A) * E) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = a * u / l := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have e1 : η * (u + w) ≤ N := by
    rw [hN]
    refine mul_le_mul_of_nonneg_left ?_ hη
    rw [hE]
    linarith [mul_nonneg hA hF]
  have e2 : (1 + b) * N ≤ 1 / 32 * E := by
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right k3 hE0)
    rw [hN]
    ring
  have e3 : (1 + b) * Q ≤ 1 / 8 * u := by
    rw [hQ, mul_div_assoc', div_le_iff₀ hl]
    linarith [mul_le_mul_of_nonneg_right k2 hu]
  have e4 := mul_le_mul_of_nonneg_right k4 hu
  have e5 := mul_le_mul_of_nonneg_right k1 hu
  have hbN := mul_nonneg hb hN0
  have hbQ := mul_nonneg hb hQ0
  rw [← hQ] at h8
  have e6 : τ * (u₂ + w' + x) ≤ 1 / 32 * E := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hτ) (le_of_eq_of_le (mul_assoc _ _ _).symm
      (mul_le_mul_of_nonneg_right k5 hE0))
    have := mul_le_mul_of_nonneg_right hε1 hu
    rw [hE] at e2 ⊢
    linarith [mul_nonneg hA hF]
  have e7 := mul_le_mul_of_nonneg_left (h7.trans (add_le_add_left (add_le_add_right h8 F) _)) hb
  have e8 := mul_le_mul_of_nonneg_left h4 ha
  have e9 := mul_le_mul_of_nonneg_left e1 hb
  have e10 : a * (u / l) = Q := hQ ▸ mul_div_assoc' a u l
  linarith [mul_nonneg ha hF, mul_nonneg hb hF, mul_nonneg ha hG, mul_nonneg hb hG]

section Means

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}

/-- Functions that are bounded by the sum of three others. -/
private theorem pathMean_le_three
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    {f g h k : ℝ → Y → SpinorPair} (hf : IsCompactPath f) (hg : IsCompactPath g)
    (hk : IsCompactPath k) {c : ℝ} (hc : 0 ≤ c)
    (hh : ∀ t y, ‖h t y‖ ≤ ‖f t y‖ + ‖g t y‖ + c * ‖k t y‖) :
    pathMean e h ≤ pathMean e f + pathMean e g + c * pathMean e k := by
  have h1 {f : ℝ → Y → SpinorPair} (hf : IsCompactPath f) : IsCompactPath fun t y => ‖f t y‖ :=
    hf.of_eq_zero hf.1.norm fun t y h => by rw [h, norm_zero]
  have h2 := (h1 hf).add (h1 hg)
  have h3 := (h2.norm_le_add he hk zero_le_one hc (h := h) fun t y => by
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
    exact hh t y).1
  have h4 := (hf.norm_le_add he hg zero_le_one zero_le_one (h := fun t y => ‖f t y‖ + ‖g t y‖)
    fun t y => by rw [one_mul, one_mul, Real.norm_of_nonneg (by positivity)]).1
  linarith

variable {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)

include hu hu0 hv hv1

/-- The deformed equations for a part of a variation. -/
private theorem pathMean_le_of_cut {A φ A₀ φ₀ : ℝ → Y → ℍ[ℝ]} {β : ℝ → Y → ℝ} {θ : ℝ → ℝ}
    {δ ε b s : ℝ} {U G : ℝ → Y → SpinorPair}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hβ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => β p.1 p.2)
    (hβ01 : ∀ t y, β t y ∈ Set.Icc 0 1) (hθ : Continuous θ) (hθ01 : ∀ t, θ t ∈ Set.Icc 0 1)
    (hU : IsTestField Set.univ U) (hG : IsCompactPath G) (hG0 : ∀ t y, β t y ≠ 1 → G t y = 0)
    (hε : 0 ≤ ε) (hs : 0 ≤ s) (hb : 0 ≤ b) (hβ0 : ∀ t y, β t y ≠ 0 →
      ‖A₀ t y - A t y‖ ≤ ε ∧ ‖φ₀ t y - φ t y‖ ≤ ε)
    (h1 : ∀ t y, ‖pathHessian he u (-1) A φ U t y -
      deformedHessian he u (fun _ => v) (-1) A φ θ δ U t y‖ ≤ b * ‖U t y‖)
    (h2 : ∀ t y, β t y ≠ 1 → ‖pathHessian he u (-1) A φ U t y -
      deformedHessian he u (fun _ => v) (-1) A φ θ δ U t y‖ ≤ s * ‖U t y‖) :
    let V := pathHessian he u (-1) A φ U
    let W (t : ℝ) (y : Y) := deformedHessian he u (fun _ => v) (-1) A φ θ δ U t y + G t y
    let U' (t : ℝ) (y : Y) := β t y • U t y
    let D := pathMean e fun t y => pathHessian he u (-1) A φ U' t y - β t y • V t y
    pathMean e U ≤ pathMean e (fun t y => U t y - β t y • U t y) + pathMean e U' ∧
      pathMean e U' ≤ pathMean e U ∧
      pathMean e (fun t y => {t | β t y ≠ 1}.indicator (V · y) t) ≤
        pathMean e W + s * pathMean e U ∧
      pathMean e V ≤ pathMean e W + pathMean e G + b * pathMean e U ∧
      pathMean e (fun t y => deformedHessian he u (fun _ => v) (-1) A₀ φ₀ θ δ U' t y + G t y) ≤
        pathMean e W + D + 3 * ε * pathMean e U ∧
      pathMean e (pathHessian he u (-1) A₀ φ₀ U') ≤ pathMean e V + D + 2 * ε * pathMean e U := by
  intro V W U' D
  have hU' : IsTestField Set.univ U' := hU.smul_of_tsupport hβ (Set.subset_univ _)
  have hUc := hU.isCompactPath
  have hU'c := hU'.isCompactPath
  have hV : IsCompactPath V := (hU.pathHessian (he := he) hu hu0 hA hφ (-1)).isCompactPath
  have hW : IsCompactPath W := (isCompactPath_deformedHessian hu hu0 hv hv1 hA hφ hθ hU).add hG
  have hD : IsCompactPath fun t y => pathHessian he u (-1) A φ U' t y - β t y • V t y :=
    (hU'.pathHessian (he := he) hu hu0 hA hφ (-1)).isCompactPath.sub
      (hV.of_eq_zero (hβ.continuous.smul hV.1) fun t y h => by rw [h, smul_zero])
  have hle (t : ℝ) (y : Y) (x : SpinorPair) : ‖β t y • x‖ ≤ ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hβ01 t y).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hβ01 t y).2
  have hx (t : ℝ) (y : Y) : ‖φ₀ t y - φ t y‖ * ‖U' t y‖ ≤ ε * ‖U t y‖ ∧
      ‖A₀ t y - A t y‖ * ‖U' t y‖ ≤ ε * ‖U t y‖ := by
    by_cases h3 : β t y = 0
    · simp only [U', h3, zero_smul, norm_zero, mul_zero, and_self]
      positivity
    · exact ⟨mul_le_mul (hβ0 t y h3).2 (hle t y _) (norm_nonneg _) hε,
        mul_le_mul (hβ0 t y h3).1 (hle t y _) (norm_nonneg _) hε⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h3 := (hUc.sub hU'c).pathMean_add_le he hU'c
    simpa only [sub_add_cancel] using h3
  · exact (hUc.pathMean_le_mul he zero_le_one fun t y => by
      rw [one_mul]; exact hle t y _).trans_eq (one_mul _)
  · refine (hW.norm_le_add he hUc zero_le_one hs fun t y => ?_).1.trans_eq (by rw [one_mul])
    by_cases h3 : β t y = 1
    · rw [Set.indicator_of_notMem (by simpa using h3), norm_zero]
      positivity
    · rw [Set.indicator_of_mem (by simpa using h3), one_mul]
      have h4 := norm_sub_norm_le (V t y) (W t y)
      simp only [W, hG0 t y h3, add_zero] at h4 ⊢
      linarith [h2 t y h3]
  · refine pathMean_le_three he hW hG hUc hb fun t y => ?_
    have h3 := norm_add₃_le (a := W t y) (b := -G t y)
      (c := V t y - deformedHessian he u (fun _ => v) (-1) A φ θ δ U t y)
    rw [norm_neg] at h3
    refine (le_of_eq (congrArg norm ?_)).trans (h3.trans (add_le_add_right (h1 t y) _))
    simp only [W]
    abel
  · refine pathMean_le_three he hW hD hUc (by positivity) fun t y => ?_
    have h3 := deformedHessian_smul_sub (he := he) (A := A) (φ := φ) (θ := θ) (δ := δ) (s := -1)
      hu hu0 hv hv1 (hβ.mdifferentiableAt (x := (t, y)) (by simp))
      (hU.1.mdifferentiableAt (x := (t, y)) (by simp))
    have h4 := norm_deformedHessian_sub_le (he := he) (A := A) (φ := φ) (A' := A₀) (φ' := φ₀)
      (θ := θ) (δ := δ) (s := -1) hu hu0 hv hv1 (.inr rfl) (hθ01 t)
      (hU'.1.mdifferentiableAt (x := (t, y)) (by simp))
    have h5 : β t y • G t y = G t y := by
      by_cases h5 : β t y = 1
      · rw [h5, one_smul]
      · rw [hG0 t y h5, smul_zero]
    have h6 := norm_add₃_le (a := β t y • W t y)
      (b := pathHessian he u (-1) A φ U' t y - β t y • V t y)
      (c := deformedHessian he u (fun _ => v) (-1) A₀ φ₀ θ δ U' t y -
        deformedHessian he u (fun _ => v) (-1) A φ θ δ U' t y)
    refine (le_of_eq (congrArg norm ?_)).trans (h6.trans
      (add_le_add (add_le_add_left (hle t y _) _) (h4.trans ?_)))
    · rw [← h3, smul_add, h5]
      abel
    · linarith [(hx t y).1, (hx t y).2]
  · refine pathMean_le_three he hV hD hUc (by positivity) fun t y => ?_
    have h3 := pathHessian_eq_add (he := he) (u := u) (V := U') (s := -1) (t := t) (y := y)
      A φ A₀ φ₀
    have h4 := norm_fieldTerm_le (s := -1) (.inr rfl) (dotProduct_direction_self he u (hu0 y))
      (A₀ t y - A t y) (φ₀ t y - φ t y) (U' t y)
    have h6 := norm_add₃_le (a := β t y • V t y)
      (b := pathHessian he u (-1) A φ U' t y - β t y • V t y)
      (c := fieldTerm (-1) (direction he u y) (A₀ t y - A t y) (φ₀ t y - φ t y) (U' t y))
    refine (le_of_eq (congrArg norm ?_)).trans (h6.trans
      (add_le_add (add_le_add_left (hle t y _) _) (h4.trans ?_)))
    · rw [h3]
      abel
    · linarith [(hx t y).1, (hx t y).2]

end Means

/-- The equation of the curve can be solved in other regions, with a larger constant. -/
private theorem isBorderedSolvable_mono {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ}
    {foot : ℝ × Y → ℝ × Y} {Ω₁ Ω₂ Ω₁' Ω₂' : Set (ℝ × Y)} {θ : ℝ → ℝ} {δ : ℝ} {p q : ℕ}
    {g : Fin p → ℝ → Y → ℍ[ℝ]} {h : Fin q → ℝ → Y → ℍ[ℝ]} {M : Matrix (Fin q) (Fin p) ℝ} {K K' : ℝ}
    (hK : |K| ≤ K') (h1 : Ω₁' ⊆ Ω₁) (h2 : ∀ η : ℝ → Y → ℍ[ℝ],
      IsTestField Ω₂ (spread σ d foot η) → IsTestField Ω₂' (spread σ d foot η))
    (h0 : ∀ x : ℝ → Y → ℍ[ℝ], IsTestField Set.univ x → IsTestField Ω₁' (spread σ d foot x) →
      0 ≤ curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2)
    (hs : IsBorderedSolvable he u v σ P B d foot Ω₁ Ω₂ θ δ g h M K) :
    IsBorderedSolvable he u v σ P B d foot Ω₁' Ω₂' θ δ g h M K' := fun x y hx hx' hxc => by
  obtain ⟨η, w, w', s, k1, k2, k3, k4, k5, k6, k7, k8⟩ :=
    hs x y hx ⟨hx'.1, hx'.2.1, hx'.2.2.trans h1⟩ hxc
  refine ⟨η, w, w', s, k1, h2 η k2, k3, k4, k5, k6, k7.trans ?_, k8⟩
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (neg_le_of_abs_le hK) (le_of_abs_le hK))
    (add_nonneg (h0 x hx hx') (Finset.sum_nonneg fun j _ => sq_nonneg _))

/-- The variations given by one-forms with compact support. -/
private theorem isCompactPath_borderField {Y : Type*} [TopologicalSpace Y] {φ w : ℝ → Y → ℍ[ℝ]}
    (hφ : Continuous fun p : ℝ × Y => φ p.1 p.2) (hw : IsCompactPath w) (r : ℝ) :
    IsCompactPath (borderField r φ w) :=
  hw.of_eq_zero ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.continuous.comp
    ((((hφ.norm.pow 2).sub continuous_const).div_const _).smul hw.1 |>.prodMk continuous_const))
    fun t y h => by simp [borderField, h]

section Regions

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {ι : Type*} {T : ι → LinearTube e}
  {k m m' : ι → ℕ} {ν : ι → ℝ} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {S S' l r d : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}
  {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (h : IsNormalTube he u v T k m m' ν a a' S l r d σ P B foot R) (hS : S ≤ S')
  (hS' : S' ≤ S + 2 * l - 1)

include h hS hS'

/-- The discs near the curve are in the part where it is simple. -/
private theorem IsNormalTube.mem_of_foot_mem {p : ℝ × Y} (hp : ‖σ p.1 p.2‖ < d)
    (hf : foot p ∈ simpleRegion T k m m' S' r (1 / 2)) :
    p ∈ simpleRegion T k m m' (S + 2 * l) r (1 / 2) := by
  have h1 := (h.mem_simpleRegion p (S' - S) hp ⟨by linarith, by linarith⟩).2 (by simpa using hf)
  exact simpleRegion_subset (by linarith) le_rfl le_rfl h1

/-- The part of the product near the curve consists of whole discs. -/
private theorem IsNormalTube.mem_of_foot_eq {p q : ℝ × Y} (hp : ‖σ p.1 p.2‖ < d)
    (hq : ‖σ q.1 q.2‖ < d) (hpq : foot p = foot q)
    (h1 : p ∈ curveRegion σ d foot (simpleRegion T k m m' S' r (1 / 2)) ∩
      simpleRegion T k m m' (S + 2 * l) r (1 / 2)) :
    q ∈ curveRegion σ d foot (simpleRegion T k m m' S' r (1 / 2)) ∩
      simpleRegion T k m m' (S + 2 * l) r (1 / 2) := by
  have h2 : foot q ∈ simpleRegion T k m m' S' r (1 / 2) := hpq ▸ h1.1 hp
  exact ⟨fun _ => h2, h.mem_of_foot_mem hS hS' hq h2⟩

/-- Functions on the curve live where it is simple. -/
private theorem IsNormalTube.isTestField_inter {w : ℝ → Y → ℍ[ℝ]}
    (hw : IsTestField (curveRegion σ d foot (simpleRegion T k m m' S' r (1 / 2)))
      (spread σ d foot w)) :
    IsTestField (curveRegion σ d foot (simpleRegion T k m m' S' r (1 / 2)) ∩
      simpleRegion T k m m' (S + 2 * l) r (1 / 2)) (spread σ d foot w) := by
  refine ⟨hw.1, hw.2.1, Set.subset_inter hw.2.2 (closure_minimal (fun p hp => ?_)
    (isClosed_simpleRegion he k m m' _ (fun i => by linarith [h.lt_radius i, h.pos])
      (by norm_num)))⟩
  obtain ⟨h1, h2, -⟩ := hw.foot_mem h.isRetraction hp
  exact h.mem_of_foot_mem hS hS' h2 (h1 h2)

end Regions

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {ι : Type*} [Finite ι]
  {T : ι → LinearTube e} {κ : ℝ} {f : ℂ → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hκ : 0 < κ) (hf : IsProfile κ f) (hT : ∀ i, (T i).IsAdapted he u v b₀)
  (hTd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))

include hu hu0 hv hv1 hκ hf hT hTd

/-- **The deformed adjoint estimate at the start.** The bound does not depend on the current nor on
the approximate solution, if the field is large. The borders and the small part of the spinor are
bounded. -/
theorem exists_pathMean_le_of_isBorderedSolvable : ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧
    ∀ {k m m' : ι → ℕ} {ν : ι → ℝ} {S₀ : ℝ} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
      {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}, (∀ i, 1 < k i → 1 < m i ∧ 1 < m' i) →
      (∀ i, 1 < m i ∨ 1 < m' i → Irrational (ν i * (T i).period / (2 * Real.pi)) ∧
        ∀ t, (T i).rotation t = ν i ∧ (T i).shear t = 0) →
      (∀ i, 1 < m i → IsSheets (T i).period (-ν i * (T i).period) S₀ (a i)) →
      (∀ i, 1 < m' i → IsSheets (T i).period (ν i * (T i).period) S₀ (a' i)) →
    ∃ δ₀ > 0, ∀ (p q : ℕ) (K K₁ : ℝ), ∃ K' l₀ S₁ ε : ℝ, 0 < ε ∧
    ∀ {S l r d : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]},
      S₁ ≤ S → l₀ ≤ l → IsNormalTube he u v T k m m' ν a a' S l r d σ P B foot R →
      ∀ M : ℝ, ∃ C ε' ρ₀ : ℝ, 0 < ε' ∧ ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
        IsStart he u v T k m m' ν κ ρ S (2 * l) r ε' ε M f σ P B a a' A φ →
          (∀ t y, ‖betaPart (v y) (direction he u y) (φ t y)‖ ≤ C) ∧
          ∀ (θ : ℝ → ℝ) (δ : ℝ) (g : Fin p → ℝ → Y → ℍ[ℝ]) (h : Fin q → ℝ → Y → ℍ[ℝ])
            (X : Matrix (Fin q) (Fin p) ℝ), ContDiff ℝ ∞ θ → (∀ t, θ t ∈ Set.Icc 0 1) →
            (∀ t, |deriv θ t| ≤ K₁) → 0 ≤ δ → δ ≤ δ₀ → (∀ j i, |X j i| ≤ K) →
            (∀ w ∈ Set.range g ∪ Set.range h,
              IsTestField (simpleRegion T k m m' S (2 * r) (2 / 3)) w ∧
              (∀ t y i, ‖w t y‖ ≤ K ∧ ‖pathDeriv e w t y (unit i)‖ ≤ K) ∧
              ∃ a, ∀ t y, w t y ≠ 0 → t ∈ Set.Icc a (a + K)) →
            IsBorderedSolvable he u (fun _ => v) σ P B d foot
              (curveRegion σ d foot (simpleRegion T k m m' (S + l) r (1 / 2)))
              (curveRegion σ d foot (simpleRegion T k m m' (S + 2 * l - 1) r (1 / 2))) θ δ g h X K →
            (∀ w ∈ Set.range g ∪ Set.range h,
              pathMean e (borderField (2 * κ * ρ ^ 2) φ w) ≤ C) ∧
            ∀ (U : ℝ → Y → SpinorPair) (x : Fin q → ℝ), IsTestField Set.univ U →
              pathMean e U + ‖x‖ ≤ K' * (pathMean e (fun t y =>
                deformedHessian he u (fun _ => v) (-1) A φ θ (c * δ) U t y +
                  ∑ j, x j • borderField (2 * κ * ρ ^ 2) φ (h j) t y) +
                ‖fun i => ∫ p : ℝ × Y, ⟪U p.1 p.2, borderField (2 * κ * ρ ^ 2) φ (g i) p.1 p.2⟫
                  ∂(volume.prod (frameVolume e)) + c' * X.vecMul x i‖) := by
  obtain ⟨c, c', hc, hc', h5⟩ := exists_pathMean_le_of_curve (he := he) hu hu0 hv hv1 hf hκ
  refine ⟨c, c', hc, hc', fun {k m m' ν S₀ a a'} hk hν ha ha' => ?_⟩
  obtain ⟨K₄, S₁, ε, hε, h4⟩ := exists_cut_of_isStart (he := he) (f := f) hu hu0 hv hv1 hκ hf hT hTd
    hk hν ha ha'
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  refine ⟨1 / (8 * (|K₄| + 1) * c), by positivity, fun p q K K₁ => ?_⟩
  set δ₀ := 1 / (8 * (|K₄| + 1) * c) with hδ₀
  have hδ₀0 : 0 < δ₀ := by positivity
  obtain ⟨L, hL⟩ : ∃ L, L = |K| + |K₁| + δ₀ := ⟨_, rfl⟩
  obtain ⟨K₅, h5⟩ := h5 p q L
  refine ⟨2 * (|K₄| + |K₅| + 1), 4 + 8 * (|K₄| * (1 + |K₅|)), S₁, ε, hε,
    fun {S l r d σ P B foot R} hS hl h M => ?_⟩
  have hl0 : 0 ≤ |K₄| * (1 + |K₅|) := by positivity
  have hl4 : 4 ≤ l := by linarith
  obtain ⟨β, hβ, hβ01, hβ1, hβc, hβs, h4⟩ := h4 hS hl4 h
  -- the regions
  have e1 : S ≤ S + 2 * l - 1 := by linarith
  have e2 : S + l ≤ S + 2 * l - 1 := by linarith
  have hσ : IsNormalSection he u (fun _ => v)
      (curveRegion σ d foot (simpleRegion T k m m' (S + 2 * l - 1) r (1 / 2)) ∩
        simpleRegion T k m m' (S + 2 * l) r (1 / 2)) σ P B := { h.isNormalSection with
    exists_pathDirac_le := h.isNormalSection.exists_pathDirac_le.imp fun C hC t y hy => hC t y hy.2
    exists_normalVector_le := h.isNormalSection.exists_normalVector_le.imp
      fun C hC t y hy => hC t y hy.2 }
  have hΩ (p q : ℝ × Y) (hp : ‖σ p.1 p.2‖ < d) (hq : ‖σ q.1 q.2‖ < d) (hpq : foot p = foot q) :=
    h.mem_of_foot_eq e1 le_rfl hp hq hpq
  have hΩ' (p q : ℝ × Y) (hp : ‖σ p.1 p.2‖ < d) (hq : ‖σ q.1 q.2‖ < d) (hpq : foot p = foot q) :=
    h.mem_of_foot_eq (S' := S + l) (by linarith) e2 hp hq hpq
  have hsub : curveRegion σ d foot (simpleRegion T k m m' (S + l) r (1 / 2)) ⊆
      curveRegion σ d foot (simpleRegion T k m m' (S + 2 * l - 1) r (1 / 2)) :=
    fun p hp hpd => simpleRegion_subset e2 le_rfl le_rfl (hp hpd)
  obtain ⟨C₅, ρ₅, h5⟩ := h5 hσ h.isRetraction h.exists_norm_le hΩ
    (Set.inter_subset_inter_left _ hsub) hΩ'
  obtain ⟨C₃, ρ₃, h3⟩ := exists_abs_integral_borderField_sub_le hu hu0 hv hv1 hσ
    h.isRetraction h.exists_norm_le hΩ hf hκ L
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_betaPart_le (he := he) hu0 hv1 hκ hf h.isNormalSection
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_pathHessian_sub_le (he := he) hu hu0 hv hv1
  obtain ⟨C₆, -, h6⟩ := exists_abs_integral_spread_sub_le (v := fun _ => v) hn hn1
    (hv.comp contMDiff_snd) (exists_norm_pathDerivs_const_le he hv) (fun _ => hv1)
    h.isNormalSection h.isRetraction h.exists_norm_le
  -- the constants
  obtain ⟨b, hb⟩ : ∃ b, b = C₂ + (C₁ + 1) + c * δ₀ := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := hb ▸ by positivity
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = b + q * |C₃| := ⟨_, rfl⟩
  have hA₁0 : 0 ≤ A₁ := hA₁ ▸ by positivity
  obtain ⟨η, hη⟩ : ∃ η, η = 1 / (32 * ((1 + |K₅|) * (1 + A₁))) := ⟨_, rfl⟩
  have hη0 : 0 < η := hη ▸ by positivity
  obtain ⟨δ₄, ρ₄, hδ₄, h4⟩ := h4 M η hη0
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = min δ₄ (1 / (32 * (|K₄| + 3 * |K₅| + 1))) := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := hε' ▸ by positivity
  refine ⟨max (C₁ + 1) |C₃|, ε', max (max ρ₃ ρ₄) (max ρ₅ (max 1 (32 * |C₅| * (5 + A₁)))), hε'0,
    fun ρ A φ hρ hst => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ3, hρ4⟩, hρ5, hρ1, hρ6⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hKL : |K| ≤ L := by linarith [abs_nonneg K₁]
  have hKb : K ≤ L := (le_abs_self K).trans hKL
  have hε'4 : ε' ≤ δ₄ := hε' ▸ min_le_left _ _
  have hε'5 : ε' ≤ 1 / (32 * (|K₄| + 3 * |K₅| + 1)) := hε' ▸ min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at hε'5
  have hε'6 : 0 ≤ ε' * (|K₄| + 3 * |K₅|) := by positivity
  have hε'1 : ε' ≤ 1 := by linarith
  have hA := hst.contMDiff_form
  have hφ := hst.contMDiff_spinor
  have hsimple : simpleRegion T k m m' S (2 * r) (2 / 3) ⊆
      simpleRegion T k m m' (S + 2 * l) r (1 / 2) :=
    simpleRegion_subset (by linarith) (by linarith [h.pos]) (by norm_num)
  -- the small part of the spinor
  have hβφ (t : ℝ) (y : Y) : ‖betaPart (v y) (direction he u y) (φ t y)‖ ≤ C₁ + 1 := by
    by_cases hp : (t, y) ∈ simpleRegion T k m m' (S + 2 * l) r (1 / 2)
    · exact (h1 ρ hρ0.le t y _ ((hst.norm_sub_le _ hp).2.trans hε'1)).trans (by linarith)
    · obtain ⟨i, -, -, h7⟩ := hst.norm_betaPart_le (fun i _ => hT i) hk (by linarith) h.lt_radius
        fun h8 => hp (hsimple h8)
      exact h7.trans (by linarith)
  refine ⟨fun t y => (hβφ t y).trans (le_max_left _ _),
    fun θ δ g h' X hθ hθ01 hθK hδ0 hδ hX hw hs => ?_⟩
  -- the borders
  have hwΩ (w : ℝ → Y → ℍ[ℝ]) (hw' : w ∈ Set.range g ∪ Set.range h') : IsTestField
      (curveRegion σ d foot (simpleRegion T k m m' (S + 2 * l - 1) r (1 / 2)) ∩
        simpleRegion T k m m' (S + 2 * l) r (1 / 2)) w ∧
      (∀ t y i, ‖w t y‖ ≤ L ∧ ‖pathDeriv e w t y (unit i)‖ ≤ L) ∧
      ∃ a, ∀ t y, w t y ≠ 0 → t ∈ Set.Icc a (a + L) := by
    obtain ⟨h7, h8, a, h9⟩ := hw w hw'
    refine ⟨⟨h7.1, h7.2.1, h7.2.2.trans fun p hp => ⟨fun hpd => ?_, hsimple hp⟩⟩,
      fun t y i => ⟨(h8 t y i).1.trans hKb, (h8 t y i).2.trans hKb⟩,
      a, fun t y h0 => ⟨(h9 t y h0).1, (h9 t y h0).2.trans (by linarith)⟩⟩
    exact simpleRegion_subset (by linarith) le_rfl le_rfl ((h.mem_simpleRegion p 0 hpd
      ⟨le_rfl, by linarith⟩).1 (simpleRegion_subset (by linarith) (by linarith [h.pos])
        (by norm_num) hp))
  have hnear (p : ℝ × Y) (hp : p ∈ curveRegion σ d foot
      (simpleRegion T k m m' (S + 2 * l - 1) r (1 / 2)) ∩
        simpleRegion T k m m' (S + 2 * l) r (1 / 2)) :
      ‖φ p.1 p.2 - vortexSpinor κ f ρ σ B p.1 p.2‖ ≤ 1 := (hst.norm_sub_le p hp.2).2.trans hε'1
  have hwC (w : ℝ → Y → ℍ[ℝ]) (hw' : w ∈ Set.range g ∪ Set.range h') :
      pathMean e (borderField (2 * κ * ρ ^ 2) φ w) ≤ |C₃| := by
    obtain ⟨h8, h9, h10⟩ := hwΩ w hw'
    have h11 (Ω : Set (ℝ × Y)) : IsTestField Ω fun _ _ => (0 : ℍ[ℝ]) :=
      ⟨contMDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
    have h12 : spread σ d foot (fun _ _ => (0 : ℍ[ℝ])) = fun _ _ => 0 :=
      funext fun t => funext fun y => smul_zero _
    exact (h3 ρ φ w (fun _ _ => 0) hρ3 hφ.continuous hnear h8 h9 h10 (h11 _)
      (by rw [h12]; exact h11 _)).1.trans (le_abs_self _)
  refine ⟨fun w hw' => (hwC w hw').trans (le_max_right _ _), fun U x hU => ?_⟩
  have hcδ : |c * δ| = c * δ := abs_of_nonneg (by positivity)
  have hcδ₀ : c * δ ≤ c * δ₀ := mul_le_mul_of_nonneg_left hδ hc.le
  obtain ⟨k1, k2⟩ := h4 ρ A φ hρ4 (hst.mono hε'4 le_rfl) U hU
  have hd1 (t : ℝ) (y : Y) : ‖pathHessian he u (-1) A φ U t y -
      deformedHessian he u (fun _ => v) (-1) A φ θ (c * δ) U t y‖ ≤ b * ‖U t y‖ := by
    refine (h2 (-1) A φ θ (c * δ) U t y (hθ01 t) (hU.1.mdifferentiableAt (by simp))).1.trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hb, hcδ]
    linarith [hβφ t y]
  have hd2 (t : ℝ) (y : Y) (hp : β t y ≠ 1) : ‖pathHessian he u (-1) A φ U t y -
      deformedHessian he u (fun _ => v) (-1) A φ θ (c * δ) U t y‖ ≤ (ε' + c * δ) * ‖U t y‖ := by
    obtain ⟨i, hi, h7, h8⟩ := hst.norm_betaPart_le (fun i _ => hT i) hk (by linarith) h.lt_radius
      (p := (t, y)) fun h8 => hp (hβ1 _ h8)
    refine ((h2 (-1) A φ θ (c * δ) U t y (hθ01 t) (hU.1.mdifferentiableAt (by simp))).2 (T i) b₀
      (hT i) (fun t => ((hν i hi).2 t).2) h7).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hcδ]
    exact add_le_add_left h8 _
  have hbw (w : ℝ → Y → ℍ[ℝ]) (hw' : w ∈ Set.range g ∪ Set.range h') (t : ℝ) (y : Y)
      (ht : β t y ≠ 1) : borderField (2 * κ * ρ ^ 2) φ w t y = 0 := by
    have h7 : w t y = 0 := by_contra fun h0 =>
      ht (hβ1 (t, y) ((hw w hw').1.2.2 (subset_tsupport (fun p : ℝ × Y => w p.1 p.2) h0)))
    simp [borderField, h7]
  have hj (j : Fin q) : h' j ∈ Set.range g ∪ Set.range h' := .inr ⟨j, rfl⟩
  set G : ℝ → Y → SpinorPair := fun t y => ∑ j, x j • borderField (2 * κ * ρ ^ 2) φ (h' j) t y
  have hG1 (j : Fin q) := isCompactPath_borderField hφ.continuous (hw _ (hj j)).1.isCompactPath
    (2 * κ * ρ ^ 2)
  have hG2 (j : Fin q) : IsCompactPath fun t y =>
      x j • borderField (2 * κ * ρ ^ 2) φ (h' j) t y :=
    (hG1 j).of_eq_zero ((hG1 j).1.const_smul (x j)) fun t y h0 => by rw [h0, smul_zero]
  have hG : IsCompactPath G := .sum Finset.univ fun j _ => hG2 j
  have hG0 (t : ℝ) (y : Y) (ht : β t y ≠ 1) : G t y = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hbw _ (hj j) t y ht, smul_zero]
  have hGx : pathMean e G ≤ q * |C₃| * ‖x‖ := by
    have h7 (j : Fin q) : pathMean e (fun t y => x j • borderField (2 * κ * ρ ^ 2) φ (h' j) t y) ≤
        |C₃| * ‖x‖ := by
      refine ((hG1 j).pathMean_le_mul he (abs_nonneg (x j)) fun t y => (norm_smul _ _).le).trans ?_
      rw [mul_comm |C₃|]
      exact mul_le_mul (norm_le_pi_norm x j) (hwC _ (hj j)) (pathMean_nonneg _) (norm_nonneg _)
    refine (IsCompactPath.pathMean_sum_le he Finset.univ fun j _ => hG2 j).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun j _ => h7 j).trans_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  -- the estimate along the curve
  have hU' : IsTestField (curveRegion σ d foot (simpleRegion T k m m' (S + l) r (1 / 2)) ∩
      simpleRegion T k m m' (S + 2 * l) r (1 / 2)) fun t y => β t y • U t y :=
    hU.smul_of_tsupport hβ (Set.subset_inter hβc (hβs.trans
      (simpleRegion_subset (by linarith) le_rfl le_rfl)))
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := pathMean_le_of_cut (he := he)
    (A₀ := vortexForm he u (fun _ => v) f ρ P σ) (φ₀ := vortexSpinor κ f ρ σ B) hu hu0 hv hv1 hA hφ
    hβ hβ01 hθ.continuous hθ01 hU hG hG0 hε'0.le (by positivity) hb0 (fun t y h0 => by
      have h7 := hst.norm_sub_le (t, y) (simpleRegion_subset (by linarith) le_rfl le_rfl
        (hβs (subset_tsupport (fun p : ℝ × Y => β p.1 p.2) h0)))
      rwa [norm_sub_rev, norm_sub_rev (vortexSpinor κ f ρ σ B t y)]) hd1 hd2
  have h7 := h5 ρ φ θ δ g h' X hρ5 hφ hnear hθ hθ01
    (fun t => (hθK t).trans (by linarith [abs_nonneg K, le_abs_self K₁]))
    (by rw [abs_of_nonneg hδ0]; linarith [abs_nonneg K, abs_nonneg K₁])
    (fun j i => (hX j i).trans hKb) hwΩ
    (isBorderedSolvable_mono hKL Set.inter_subset_left
      (fun η hη => h.isTestField_inter e1 le_rfl hη)
      (fun x hx hx' => (h6 x hx ⟨hx'.1, hx'.2.1, hx'.2.2.trans Set.inter_subset_right⟩).1) hs)
    (fun t y => β t y • U t y) x hU'
  have h8 (i : Fin p) (t : ℝ) (y : Y) : ⟪β t y • U t y, borderField (2 * κ * ρ ^ 2) φ (g i) t y⟫ =
      ⟪U t y, borderField (2 * κ * ρ ^ 2) φ (g i) t y⟫ := by
    by_cases ht : β t y = 1
    · rw [ht, one_smul]
    · rw [hbw _ (.inl ⟨i, rfl⟩) t y ht, inner_zero_right, inner_zero_right]
  simp only [h8] at h7
  have hU0 := pathMean_nonneg (e := e) U
  have hx0 := norm_nonneg x
  refine add_le_of_estimates (a := |K₄|) (b := |K₅|) (s := c * δ) (l := l) (η := η) (ε := ε')
    (A := A₁) (τ := |C₅| / ρ) hU0 hx0 (pathMean_nonneg _) (norm_nonneg _) (abs_nonneg _)
    (abs_nonneg _) (by linarith) hη0.le hε'1 hA₁0 (by positivity) m1 m2 (k1.trans ?_) m3
    (m4.trans ?_) (h7.trans ?_) m5 (k2.trans ?_) m6 ?_ (by linarith) ?_ (by linarith) ?_
  · exact add_le_add_left (mul_le_mul_of_nonneg_right (le_abs_self K₄)
      (add_nonneg (pathMean_nonneg _) (by positivity))) _
  · have h9 : 0 ≤ q * |C₃| * pathMean e U := by positivity
    rw [hA₁]
    linarith [mul_nonneg hb0 hx0]
  · exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self K₅)
      (add_nonneg (pathMean_nonneg _) (norm_nonneg _))) (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_abs_self C₅) hρ0.le)
          (add_nonneg (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)) hx0))
  · exact add_le_add_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self K₄) hU0) (by linarith)) _
  · have h9 : |K₄| * (c * δ₀) + c * δ₀ = 1 / 8 := by
      rw [hδ₀]
      field_simp
    have h10 := mul_le_mul_of_nonneg_left hcδ₀ (abs_nonneg K₄)
    have h11 : 0 ≤ c * δ₀ := by positivity
    linarith
  · rw [hη]
    exact le_of_eq (by field_simp)
  · rw [div_mul_eq_mul_div, div_le_iff₀ hρ0]
    linarith

end SeibergWitten.VortexEnd
