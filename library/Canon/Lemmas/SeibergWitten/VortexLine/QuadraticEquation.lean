/-
Small solutions of quadratic equations of Dirac type on a closed three-manifold.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.FixedPoint
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.JetProduct
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.DiracOperator
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Limit
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameFields

/-!
# Small solutions of quadratic equations

On a closed three-manifold with a frame let `L` be a system of Dirac type that has an inverse. If
`f` is small, the equation `L s + β(s, s) + f = 0` has a small solution: the inverse of `L` gains
one order in the jet norms, so `s ↦ -L⁻¹(f + β(s, s))` contracts a ball. How small `f` has to be
depends on the bound of the inverse and on the coefficients of `L` only by a power.

## Main results

* `SeibergWitten.VortexLine.exists_jetNorm_bilin_le_add_two`: products.
* `SeibergWitten.VortexLine.exists_jetNorm_le_systemApply`: the elliptic estimate.
* `FarTopology.InstantonClosed.exists_add_eq_zero`: the solution.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold Module MeasureTheory FarTopology.InstantonClosed

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

section Product

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [ConnectedSpace Y]

include he in
/-- **A product in every order**, by two more orders of the first factor. -/
theorem exists_jetNorm_bilin_le_add_two (β : V →L[ℝ] V' →L[ℝ] W) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Y → V, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f →
      ∀ g : Y → V', ContMDiff (𝓡 3) 𝓘(ℝ, V') ∞ g →
        jetNorm e j (fun y => β (f y) (g y)) ≤ C * (jetNorm e (j + 2) f * jetNorm e j g) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  rcases j with _ | _ | j
  · obtain ⟨C, hC, h⟩ := exists_norm_le_jetNorm (V := V) he hE
    refine ⟨‖β‖ * C, by positivity, fun f hf g hg => (meanNorm_bilin_le_sup he β hg.continuous
      (h f hf) (mul_nonneg hC (jetNorm_nonneg _ _))).trans_eq ?_⟩
    change _ = _ * (_ * meanNorm e g)
    ring
  · obtain ⟨C, hC, h⟩ := exists_jetNorm_bilin_le_succ he hE β.flip le_rfl
    refine ⟨C, hC, fun f hf g hg => (h g hg f hf).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (jetNorm_mono (by norm_num) f) (jetNorm_nonneg _ _)
  · obtain ⟨C, hC, h⟩ := exists_jetNorm_bilin_le he hE β (j + 2) (by omega)
    exact ⟨C, hC, fun f hf g hg => (h f hf g hg).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (jetNorm_mono (by omega) f) (jetNorm_nonneg _ _)) hC)⟩

variable [FiniteDimensional ℝ W]

include he in
/-- A product with smooth coefficients, from the second order on. -/
theorem exists_jetNorm_smoothBilin_le {β : Y → V →L[ℝ] V' →L[ℝ] W}
    (hβ : ContMDiff (𝓡 3) 𝓘(ℝ, V →L[ℝ] V' →L[ℝ] W) ∞ β) {j : ℕ} (hj : 2 ≤ j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Y → V, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f →
      ∀ g : Y → V', ContMDiff (𝓡 3) 𝓘(ℝ, V') ∞ g →
        jetNorm e j (fun y => β y (f y) (g y)) ≤ C * (jetNorm e j f * jetNorm e j g) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨C, hC, h⟩ := exists_jetNorm_bilin_le he hE
    (ContinuousLinearMap.id ℝ (V' →L[ℝ] W)) j hj
  obtain ⟨D, hD, h'⟩ := exists_jetNorm_clm_le he j
    (Z := fun y => (β y : V →L[ℝ] V' →L[ℝ] W)) hβ
  refine ⟨C * D, by positivity, fun f hf g hg => (h _ (hβ.clm_apply hf) g hg).trans ?_⟩
  rw [mul_assoc, ← mul_assoc D]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h' f hf) (jetNorm_nonneg _ _)) hC

end Product

section System

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  {σ : Fin 3 → P →L[ℝ] P}

include he in
/-- **The elliptic estimate** with a constant that depends on the jet norm of the term of order
zero as a power. -/
theorem exists_jetNorm_le_systemApply [ConnectedSpace Y] (hσ : IsCliffordSystem σ) (n : ℕ) :
    ∀ j ≤ n + 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℝ) (Z : Y → P →L[ℝ] P), 1 ≤ K →
      ContMDiff (𝓡 3) 𝓘(ℝ, P →L[ℝ] P) ∞ Z → jetNorm e (n + 2) Z ≤ K →
        ∀ v : Y → P, ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ v →
          jetNorm e j v ≤ C * K ^ j * (jetNorm e n (systemApply σ Z e v) + meanNorm e v)
  | 0, _ => ⟨1, zero_le_one, fun K Z _ _ _ v _ => by
      rw [pow_zero, mul_one, one_mul]
      exact le_add_of_nonneg_left (jetNorm_nonneg _ _)⟩
  | j + 1, hj => by
    obtain ⟨C, hC, h⟩ := exists_jetNorm_le_systemApply hσ n j (by omega)
    obtain ⟨D, hD, h₁⟩ := jetNorm_succ_le_of_diracType he hσ.skew hσ.clifford
      (Y := fun _ => (0 : P →L[ℝ] P)) contMDiff_const j
    obtain ⟨B, hB, h₂⟩ := exists_jetNorm_bilin_le_add_two he
      (ContinuousLinearMap.id ℝ (P →L[ℝ] P)) j
    refine ⟨D * (1 + (B + 1) * C), by positivity, fun K Z hK hZ hZK v hv => ?_⟩
    have hS := contMDiff_systemApply he (σ := σ) hZ hv
    set S := jetNorm e n (systemApply σ Z e v) + meanNorm e v
    have hS0 : 0 ≤ S := add_nonneg (jetNorm_nonneg _ _) ENNReal.toReal_nonneg
    have h₃ : systemApply σ (fun _ => 0) e v = systemApply σ Z e v - fun y => Z y (v y) := by
      funext y
      simp [systemApply]
    have h₄ : jetNorm e j (fun y => Z y (v y)) ≤ B * K * (C * K ^ j * S) := by
      refine (h₂ Z hZ v hv).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul ((jetNorm_mono (by omega) Z).trans hZK)
        (h K Z hK hZ hZK v hv) (jetNorm_nonneg _ _) (by positivity)) hB
    have h₅ := h₁ v hv
    rw [h₃] at h₅
    have h₆ := jetNorm_sub_le he j hS (hZ.clm_apply hv)
    have h₇ : jetNorm e j (systemApply σ Z e v) ≤ K ^ (j + 1) * S :=
      ((jetNorm_mono (by omega) _).trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)).trans
        (le_mul_of_one_le_left hS0 (one_le_pow₀ hK))
    have h₈ : C * K ^ j * S ≤ C * K ^ (j + 1) * S := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK j.le_succ) hC) hS0
    refine h₅.trans ((mul_le_mul_of_nonneg_left (add_le_add (h₆.trans (add_le_add h₇ h₄))
      ((h K Z hK hZ hZK v hv).trans h₈)) hD).trans_eq ?_)
    ring

variable {he}

/-- **Small solutions of quadratic equations** of Dirac type whose linear part has an inverse. -/
theorem _root_.FarTopology.InstantonClosed.exists_add_eq_zero [PreconnectedSpace Y]
    (hσ : IsCliffordSystem σ) {β : Y → P →L[ℝ] P →L[ℝ] P}
    (hβ : ContMDiff (𝓡 3) 𝓘(ℝ, P →L[ℝ] P →L[ℝ] P) ∞ β) : ∃ (C : ℝ) (m : ℕ), 0 < C ∧
      ∀ (K : ℝ) (Z : Y → P →L[ℝ] P) (L : Module.End ℝ (FrameFields he P)) (f : FrameFields he P),
        1 ≤ K → ContMDiff (𝓡 3) 𝓘(ℝ, P →L[ℝ] P) ∞ Z → jetNorm e 6 Z ≤ K →
        (∀ s, ⇑(L s) = systemApply σ Z e ⇑s) → Function.Surjective L → (∀ s, ‖s‖ ≤ K * ‖L s‖) →
        C * K ^ m * jetNorm e 3 ⇑f ≤ 1 → ∃ s : FrameFields he P,
          jetNorm e 3 ⇑s ≤ C * K ^ m * jetNorm e 3 ⇑f ∧ ∀ y, L s y + β y (s y) (s y) + f y = 0 := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · refine ⟨1, 0, one_pos, fun K _ _ f _ _ _ _ _ _ _ => ⟨0, ?_, fun y => isEmptyElim y⟩⟩
    have h := jetNorm_const_smul (0 : ℝ) 3 f.contMDiff he
    rw [abs_zero, zero_mul, zero_smul] at h
    rw [FrameFields.coe_zero, h]
    exact mul_nonneg (by positivity) (jetNorm_nonneg _ _)
  have : ConnectedSpace Y := ⟨hY⟩
  obtain ⟨C₁, hC₁, h₁⟩ := exists_jetNorm_le_systemApply he hσ 3 4 le_rfl
  obtain ⟨C₂, hC₂, h₂⟩ := exists_jetNorm_smoothBilin_le he hβ (j := 3) (by norm_num)
  refine ⟨32 * C₁ ^ 2 * C₂ + 4 * C₁ + 1, 10, by positivity,
    fun K Z L f hK hZ hZK hL hs hLK hf => ?_⟩
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun s h => by
    simpa [h] using hLK s
  let G := (LinearEquiv.ofBijective L ⟨hinj, hs⟩).symm
  have hLG (v : FrameFields he P) : L (G v) = v :=
    (LinearEquiv.ofBijective L ⟨hinj, hs⟩).apply_symm_apply v
  -- the inverse gains one order
  have hG₀ (v : FrameFields he P) : meanNorm e ⇑(G v) ≤ K * meanNorm e ⇑v := by
    have := hLK (G v)
    rwa [hLG, FrameFields.norm_eq, FrameFields.norm_eq] at this
  have hG (j : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ v, jetNorm e (j + 1) ⇑(G v) ≤ D * jetNorm e j ⇑v := by
    obtain ⟨C, hC, h⟩ := exists_jetNorm_le_systemApply he hσ j (j + 1) le_rfl
    refine ⟨C * (max 1 (jetNorm e (j + 2) Z)) ^ (j + 1) * (1 + K), by positivity, fun v => ?_⟩
    refine (h _ Z (le_max_left _ _) hZ (le_max_right _ _) _ (G v).contMDiff).trans ?_
    rw [← hL, hLG, mul_assoc _ (1 + K)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [add_mul, one_mul]
    exact add_le_add le_rfl ((hG₀ v).trans
      (mul_le_mul_of_nonneg_left (meanNorm_le_jetNorm j _) (by positivity)))
  set A := 2 * C₁ * K ^ 5 with hA
  have hA0 : 0 ≤ A := by positivity
  have hGA (v : FrameFields he P) : jetNorm e 3 ⇑(G v) ≤ A * jetNorm e 3 ⇑v := by
    refine (jetNorm_mono (by norm_num : 3 ≤ 4) _).trans
      ((h₁ K Z hK hZ ((jetNorm_mono (by norm_num) Z).trans hZK) _ (G v).contMDiff).trans ?_)
    rw [← hL, hLG]
    have h := (hG₀ v).trans (mul_le_mul_of_nonneg_left (meanNorm_le_jetNorm 3 _) (by positivity))
    have h' : jetNorm e 3 ⇑v ≤ K * jetNorm e 3 ⇑v := le_mul_of_one_le_left (jetNorm_nonneg _ _) hK
    refine (mul_le_mul_of_nonneg_left (add_le_add h' h) (by positivity)).trans_eq ?_
    rw [hA]
    ring
  -- the solution is a fixed point
  classical
  have hq {s t : Y → P} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ s) (ht : ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ t) :
      ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ fun y => β y (s y) (t y) := (hβ.clm_apply hs).clm_apply ht
  let Φ (s : Y → P) : Y → P :=
    if hs : ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ s then ⇑(-G (f + .mk he _ (hq hs hs))) else 0
  have hΦ {s : Y → P} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ s) :
      Φ s = ⇑(-G (f + .mk he _ (hq hs hs))) := dif_pos hs
  have hneg (j : ℕ) (v : FrameFields he P) : jetNorm e j ⇑(-v) = jetNorm e j ⇑v := by
    have := jetNorm_const_smul (-1) j v.contMDiff he
    rwa [abs_neg, abs_one, one_mul, ← FrameFields.coe_smul, neg_one_smul] at this
  have hneg' (s t : FrameFields he P) : -G s - -G t = G (t - s) := by
    rw [map_sub]
    abel
  set r := 2 * A * jetNorm e 3 ⇑f with hr
  have hr0 : 0 ≤ r := mul_nonneg (by positivity) (jetNorm_nonneg _ _)
  have h0 : jetNorm e 3 (Φ 0) ≤ r / 2 := by
    have h : f + .mk he _ (hq (s := 0) (t := 0) contMDiff_const contMDiff_const) = f :=
      FrameFields.ext' (by funext y; simp)
    rw [hΦ (s := 0) contMDiff_const, h, hneg]
    exact (hGA f).trans_eq (by rw [hr]; ring)
  have hlip (s t : Y → P) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ s) (ht : ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ t)
      (hsr : jetNorm e 3 s ≤ r) (htr : jetNorm e 3 t ≤ r) :
      jetNorm e 3 (Φ s - Φ t) ≤ 1 / 2 * jetNorm e 3 (s - t) := by
    have hd := hs.sub ht
    have h : f + .mk he _ (hq ht ht) - (f + .mk he _ (hq hs hs)) =
        (-1 : ℝ) • (.mk he _ (hq hd hs) + .mk he _ (hq ht hd)) := FrameFields.ext' (by
      funext y
      simp only [FrameFields.coe_sub, FrameFields.coe_add, FrameFields.coe_mk, Pi.sub_apply,
        Pi.add_apply, FrameFields.coe_smul, Pi.smul_apply, map_sub, _root_.sub_apply]
      module)
    have h₃ : jetNorm e 3 (fun y => β y ((s - t) y) (s y)) ≤ C₂ * (jetNorm e 3 (s - t) * r) :=
      (h₂ _ hd s hs).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsr (jetNorm_nonneg _ _)) hC₂)
    have h₄ : jetNorm e 3 (fun y => β y (t y) ((s - t) y)) ≤ C₂ * (r * jetNorm e 3 (s - t)) :=
      (h₂ t ht _ hd).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right htr (jetNorm_nonneg _ _)) hC₂)
    have h₅ : A * (C₂ * (2 * r)) ≤ 1 / 2 := by
      have : A * (C₂ * (2 * r)) = 16 * C₁ ^ 2 * C₂ * K ^ 10 * jetNorm e 3 ⇑f := by
        rw [hr, hA]
        ring
      have h' : 0 ≤ (4 * C₁ + 1) * K ^ 10 * jetNorm e 3 ⇑f :=
        mul_nonneg (by positivity) (jetNorm_nonneg _ _)
      linarith
    rw [hΦ hs, hΦ ht, ← FrameFields.coe_sub, hneg', h, neg_one_smul]
    refine (hGA _).trans ?_
    rw [hneg]
    refine (mul_le_mul_of_nonneg_left ((jetNorm_add_le he 3 (hq hd hs) (hq ht hd)).trans
      (add_le_add h₃ h₄)) hA0).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₅ (jetNorm_nonneg 3 (s - t)))
    ring
  have hgrow (j : ℕ) (hj : 3 ≤ j) (B : ℝ) (hB : 0 ≤ B) : ∃ C : ℝ, ∀ s,
      ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ s → jetNorm e 3 s ≤ r → jetNorm e j s ≤ B →
        jetNorm e (j + 1) (Φ s) ≤ 1 / 2 * jetNorm e (j + 1) s + C := by
    obtain ⟨D, hD, h⟩ := hG j
    obtain ⟨C, hC, h'⟩ := exists_jetNorm_smoothBilin_le he hβ (j := j) (by omega)
    refine ⟨D * (jetNorm e j ⇑f + C * (B * B)), fun s hs _ hsB => ?_⟩
    rw [hΦ hs, hneg]
    refine (h _).trans ((mul_le_mul_of_nonneg_left ((jetNorm_add_le he j f.contMDiff
      (hq hs hs)).trans (add_le_add le_rfl ((h' s hs s hs).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul hsB hsB (jetNorm_nonneg _ _) hB) hC)))) hD).trans
          (le_add_of_nonneg_left (mul_nonneg (by norm_num) (jetNorm_nonneg _ _))))
  obtain ⟨s, hs, hs₁, hs₂⟩ := exists_fixedPoint_jetNorm he (Φ := Φ) (N := 3) (r := r)
    (fun s hs => by rw [hΦ hs]; exact FrameFields.contMDiff _) hr0 h0 hlip hgrow
  refine ⟨.mk he s hs, hs₁.trans (mul_le_mul_of_nonneg_right ?_ (jetNorm_nonneg _ _)),
    fun y => ?_⟩
  · have : K ^ 5 ≤ K ^ 10 := pow_le_pow_right₀ hK (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left this hC₁,
      (by positivity : 0 ≤ (32 * C₁ ^ 2 * C₂ + 1) * K ^ 10)]
  · have h : .mk he s hs = -G (f + .mk he _ (hq hs hs)) :=
      FrameFields.ext' (hs₂.symm.trans (hΦ hs))
    have h' : L (.mk he s hs) = -(f + .mk he _ (hq hs hs)) := by rw [h, map_neg, hLG]
    rw [h', add_assoc, add_comm _ (f y)]
    exact neg_add_cancel _

end System

end SeibergWitten.VortexLine
