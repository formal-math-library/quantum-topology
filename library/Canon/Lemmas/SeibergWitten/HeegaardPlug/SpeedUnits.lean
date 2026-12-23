/-
Unit fields for all places and speeds of a line that slides.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClockSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OutsideSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SpeedBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SpeedZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteadyField

/-!
# Unit fields for lines that slide

There is one exact field for each place of a line that slides, and for each speed. Off a set where
nothing moves the static field at one place is a positive multiple of a unit field on the whole
manifold. Then all these fields are, at small speeds.

## Main results

* `SeibergWitten.VortexSurface.IsSteady.sqrt_dotProduct_self`: lengths and directions of steady
  paths.
* `SeibergWitten.HeegaardPlug.IsSpeedFamily.exists_isFilled`: **the unit fields.**
-/

open Filter Manifold Metric Set SeibergWitten.VortexEnd SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold Matrix

noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

namespace SeibergWitten.VortexSurface

/-- **The length and the direction** of a steady path of fields are steady, if it has no small
values. -/
theorem IsSteady.sqrt_dotProduct_self [T2Space M] [CompactSpace M]
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y} {u : ℝ → M → Fin 3 → ℝ} (hu : IsSteady e u)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {c : ℝ} (hc : 0 < c)
    (h : ∀ t y, c ≤ √(u t y ⬝ᵥ u t y)) : IsSteady e (fun t y => √(u t y ⬝ᵥ u t y)) ∧
      IsSteady e fun t y => (√(u t y ⬝ᵥ u t y))⁻¹ • u t y := by
  have hd : ContDiff ℝ ∞ fun v : Fin 3 → ℝ => v ⬝ᵥ v := by
    simp only [dotProduct]
    fun_prop
  obtain ⟨C, hC⟩ := hu.exists_norm_le []
  have hO : IsOpen {v : Fin 3 → ℝ | 0 < v ⬝ᵥ v} := isOpen_lt continuous_const hd.continuous
  have hK : IsCompact (closedBall (0 : Fin 3 → ℝ) C ∩ {v | c ≤ √(v ⬝ᵥ v)}) :=
    (isCompact_closedBall 0 C).inter_right (isClosed_le continuous_const hd.continuous.sqrt)
  have hKO : closedBall (0 : Fin 3 → ℝ) C ∩ {v | c ≤ √(v ⬝ᵥ v)} ⊆ {v | 0 < v ⬝ᵥ v} := fun v hv =>
    Real.sqrt_pos.1 (hc.trans_le hv.2)
  have huK (t : ℝ) (x : M) : u t x ∈ closedBall (0 : Fin 3 → ℝ) C ∩ {v | c ≤ √(v ⬝ᵥ v)} :=
    ⟨mem_closedBall_zero_iff.2 (hC t x), h t x⟩
  have hl : ContDiffOn ℝ ∞ (fun v : Fin 3 → ℝ => √(v ⬝ᵥ v)) {v | 0 < v ⬝ᵥ v} :=
    hd.contDiffOn.sqrt fun v hv => (show 0 < v ⬝ᵥ v from hv).ne'
  exact ⟨hu.comp he hO hl hK hKO huK, hu.comp he hO
    ((hl.inv fun v hv => (Real.sqrt_pos.2 hv).ne').smul contDiffOn_id) hK hKO huK⟩

end SeibergWitten.VortexSurface

namespace SeibergWitten.HeegaardPlug

variable {o : Manifold.Orientation (𝓡 3) M} {K : ℝ → ExactField o} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
  {Z : ℝ → M → Fin 3 → ℝ} {n : ℂ × ℝ → M} {a b η : ℝ} {Γ : ℝ → ℝ → ExactField o}
  (hΓ : IsSpeedFamily K Θ Z n a b η Γ) (hZ : IsSlidingLine K Θ Z n a b η) {D : Set M}
  (hD : IsClosed D) (hΘD : ∀ s, ∀ y ∉ D, Θ s y = y)
  (hnD : n '' (closedBall 0 (η / 2) ×ˢ Icc (a - η / 2) (b + η / 2)) ⊆ D)

include hΓ hZ hD hΘD hnD

/-- Where the isotopy does not move, all fields are equal. -/
theorem IsSpeedFamily.field_eq_of_notMem (s r s₁ : ℝ) {y : M} (hy : y ∉ D) :
    (Γ s r).field y = (K s₁).field y := by
  refine ExactField.field_eq_of_eventually ?_ fun k => by rw [hΓ.frame_eq, hZ.frame_eq s₁]
  filter_upwards [hD.isOpen_compl.mem_nhds hy] with z hz
  have h1 := hΓ.form_eq s r z fun h => hz (hnD h)
  rw [hΘD s z hz] at h1
  exact h1.trans ((hZ.form_eq hD hΘD s hz).trans (hZ.form_eq hD hΘD s₁ hz).symm)

/-- **Unit fields for all places and speeds** of a line that slides, from one at the place `s₁`. -/
theorem IsSpeedFamily.exists_isFilled [T2Space M] [CompactSpace M] (hη : 0 < η) {s₁ : ℝ} {V : Set M}
    {v : M → Fin 3 → ℝ} {l : M → ℝ} (hv : (K s₁).IsFilled V v l) (hVD : Disjoint V D) :
    ∃ κ > 0, ∃ (v' : ℝ → ℝ → M → Fin 3 → ℝ) (l' : ℝ → ℝ → M → ℝ), v' s₁ 0 = v ∧ l' s₁ 0 = l ∧
      (∀ s r, ∀ y ∉ D, v' s r y = v y ∧ l' s r y = l y) ∧
      (∃ c > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, |r| ≤ κ → ∀ y, c ≤ l' s r y) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ r, |r| ≤ κ → (Γ s r).IsFilled V (v' s r) (l' s r)) ∧
      ∀ c, IsSlowClock κ c → IsSteady (K 0).frame (fun t => v' (c t) (deriv c t)) ∧
        IsSteady (K 0).frame fun t => l' (c t) (deriv c t) := by
  let W (s r : ℝ) (y : M) : Fin 3 → ℝ := (Γ s r).field y + (l y • v y - (K s₁).field y)
  have hW1 (s r : ℝ) {y : M} (hy : y ∉ D) : W s r y = l y • v y := by
    simp [W, hΓ.field_eq_of_notMem hZ hD hΘD hnD s r s₁ hy]
  have hW2 (s r : ℝ) {y : M} (hy : y ∉ V) : W s r y = (Γ s r).field y := by
    simp [W, hv.field_eq y hy]
  have hW3 (y : M) : W s₁ 0 y = l y • v y := by simp [W, hΓ.eq_static]
  have hv0 (y : M) : l y • v y ≠ 0 := fun h => by
    have h1 := hv.dotProduct_self y
    rw [(smul_eq_zero.1 h).resolve_left (hv.pos y).ne', zero_dotProduct] at h1
    exact zero_ne_one h1
  have hvl (y : M) : √((l y • v y) ⬝ᵥ (l y • v y)) = l y := by
    rw [smul_dotProduct, dotProduct_smul, hv.dotProduct_self, smul_eq_mul, smul_eq_mul, mul_one,
      Real.sqrt_mul_self (hv.pos y).le]
  -- the fields have no zeros where the isotopy moves
  have h0 {s : ℝ} {y : M} (hy : (K s).field y = 0) : y ∉ D := by
    obtain ⟨z, rfl⟩ : ∃ z, Θ s z = y := ⟨(Θ s).symm y, (Θ s).apply_symm_apply y⟩
    rw [ExactField.field_apply_eq_zero_iff hZ.isIsotopy (hZ.pullback_form s),
      ← ExactField.field_apply_eq_zero_iff hZ.isIsotopy (hZ.pullback_form s₁)] at hy
    have h1 : Θ s₁ z ∉ D := disjoint_left.1 hVD (by_contra fun h1 => hv0 _
      ((hv.field_eq _ h1).symm.trans hy))
    have h2 : Θ s₁ z = z := (Θ s₁).injective (hΘD s₁ _ h1)
    rw [h2] at h1
    rwa [hΘD s z h1]
  obtain ⟨κ, hκ, hκ0⟩ := hΓ.exists_field_eq_zero hZ hη fun s _ p hp h => by
    have h1 : Θ s (n p) = n p := (Θ s).injective (hΘD s _ (h0 h))
    exact h0 h (h1.symm ▸ hnD (mem_image_of_mem n hp))
  have hW0 {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : |r| ≤ κ) (y : M) : W s r y ≠ 0 := fun h => by
    by_cases hy : y ∈ D
    · exact h0 (hκ0 s hs r hr y ((hW2 s r (disjoint_right.1 hVD hy)).symm.trans h)) hy
    · exact hv0 y ((hW1 s r hy).symm.trans h)
  have hWs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun q : (ℝ × ℝ) × M => W q.1.1 q.1.2 q.2 := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
        fun q : (ℝ × ℝ) × M => (Γ q.1.1 q.1.2).field q.2 :=
      isSmoothFamily_field (F := fun q : ℝ × ℝ => Γ q.1 q.2) (fun q => hΓ.frame_eq q.1 q.2)
        hΓ.contMDiff_form
    exact h1.add (((hv.contMDiff_length.smul hv.contMDiff_unit).sub (K s₁).contMDiff).comp
      contMDiff_snd)
  have hd : ContDiff ℝ ∞ fun v : Fin 3 → ℝ => v ⬝ᵥ v := by
    simp only [dotProduct]
    fun_prop
  obtain ⟨c, hc, hcW⟩ := ((isCompact_Icc.prod isCompact_Icc).prod isCompact_univ).exists_forall_le'
    (s := (Icc (0 : ℝ) 1 ×ˢ Icc (-κ) κ) ×ˢ (univ : Set M))
    (f := fun q : (ℝ × ℝ) × M => √(W q.1.1 q.1.2 q.2 ⬝ᵥ W q.1.1 q.1.2 q.2))
    (hd.continuous.sqrt.comp hWs.continuous).continuousOn (a := 0)
    fun q hq => Real.sqrt_pos.2 ((Finset.sum_nonneg fun i _ => mul_self_nonneg _).lt_of_ne'
      (mt dotProduct_self_eq_zero.1 (hW0 hq.1.1 (abs_le.2 hq.1.2) q.2)))
  replace hcW {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : |r| ≤ κ) (y : M) :
      c ≤ √(W s r y ⬝ᵥ W s r y) := hcW ((s, r), y) ⟨⟨hs, abs_le.1 hr⟩, trivial⟩
  refine ⟨κ, hκ, fun s r y => (√(W s r y ⬝ᵥ W s r y))⁻¹ • W s r y,
    fun s r y => √(W s r y ⬝ᵥ W s r y), ?_, ?_, fun s r y hy => ?_,
    ⟨c, hc, fun s hs r hr => hcW hs hr⟩, fun s hs r hr => ?_, fun c' hc' => ?_⟩
  · funext y
    simp only [hW3, hvl, inv_smul_smul₀ (hv.pos y).ne']
  · funext y
    simp only [hW3, hvl]
  · simp only [hW1 s r hy, hvl, inv_smul_smul₀ (hv.pos y).ne', and_self]
  · have h1 : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) ∞ fun x : M => ((s, r), x) :=
      contMDiff_const.prodMk contMDiff_id
    have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (W s r) := hWs.comp h1
    have h3 (y : M) := hc.trans_le (hcW hs hr y)
    have h4 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => √(W s r y ⬝ᵥ W s r y) := fun y =>
      ((hd.contDiffAt.sqrt (Real.sqrt_pos.1 (h3 y)).ne').contMDiffAt).comp y (h2 y)
    refine ⟨hv.isClosed, (h4.inv₀ fun y => (h3 y).ne').smul h2, h4, fun y => ?_, h3, fun y hy => ?_⟩
    · have h5 := Real.sqrt_pos.1 (h3 y)
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt h5.le, inv_mul_cancel₀ h5.ne']
    · rw [smul_inv_smul₀ (h3 y).ne', hW2 s r hy]
  · obtain ⟨b', hb, hb'⟩ := hc'.exists_eq
    have h1 := (hΓ.isMovingField hZ hD hΘD hnD hc'.contDiff ((eventually_le_atBot (-b')).mono hb)
      ((eventually_ge_atTop b').mono hb')).isSteady.1
    rw [hZ.frame_eq] at h1
    exact ((h1.add (K 0).isFrame (.const (K 0).isFrame ((hv.contMDiff_length.smul
      hv.contMDiff_unit).sub (K s₁).contMDiff))).sqrt_dotProduct_self (K 0).isFrame hc
        fun t => hcW (hc'.mem_Icc t) (hc'.abs_deriv_le t)).symm

end SeibergWitten.HeegaardPlug
