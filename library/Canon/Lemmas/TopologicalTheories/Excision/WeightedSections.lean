/-
Linear operations on the weighted Sobolev spaces of sections over a cobordism.
-/
import Canon.TopologicalTheories.Excision.Cobordism
import Canon.Lemmas.GaugeAnalysis.WebCompactForm
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Multipliers of weighted Sobolev spaces

A smooth field of linear maps that is bounded with all derivatives on the ends acts on the weighted
Sobolev spaces of sections over a cobordism.

## Main results

* `FarTopology.Excision.exists_normSq_apply_le`: a bound of the norm of a product.
* `FarTopology.Excision.TendsToIn.add`, `FarTopology.Excision.TendsToIn.apply`: sums and products
  of limits.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory InstantonWeb

noncomputable section

namespace FarTopology.Excision

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The norm of zero. -/
theorem normSq_of_zero (ε : ℝ) (k : ℕ) (C : Set (Coord 4)) :
    normSq ε k C (0 : Coord 4 → F) = 0 := by
  have e : (fun y : Coord 4 => Real.exp (ε * y 0) • (0 : Coord 4 → F) y) = fun _ => 0 :=
    funext fun y => smul_zero _
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [e]
  simp [iteratedFDeriv_fun_zero]

section Norm

variable {Ω C : Set (Coord 4)} (hΩ : IsOpen Ω) (h : C ⊆ Ω) (hC : MeasurableSet C) (ε : ℝ) (k : ℕ)

/-- The weight times a smooth function is smooth. -/
theorem contDiffOn_weight {v : Coord 4 → F} (hv : ContDiffOn ℝ ∞ v Ω) :
    ContDiffOn ℝ ∞ (fun y => Real.exp (ε * y 0) • v y) Ω := by
  have he : ContDiff ℝ ∞ fun y : Coord 4 => Real.exp (ε * y 0) :=
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).exp
  exact he.contDiffOn.smul hv

include hΩ h hC

/-- The squares of the derivatives are measurable. -/
theorem aemeasurable_iteratedFDeriv {v : Coord 4 → F} (hv : ContDiffOn ℝ ∞ v Ω) (j : ℕ) :
    AEMeasurable (fun z => ‖iteratedFDeriv ℝ j (fun y => Real.exp (ε * y 0) • v y) z‖ₑ ^ 2)
      (volume.restrict C) := by
  have hd : ContinuousOn (fun z => ‖iteratedFDeriv ℝ j (fun y => Real.exp (ε * y 0) • v y) z‖) Ω :=
    (((contDiffOn_weight ε hv).continuousOn_iteratedFDerivWithin (mod_cast le_top)
      hΩ.uniqueDiffOn).congr fun z hz => (iteratedFDerivWithin_of_isOpen j hΩ hz).symm).norm
  have hm := (hd.mono h).aemeasurable hC (μ := volume)
  simpa only [enorm_norm] using hm.enorm.pow_const 2

/-- The norm is the integral of the sum of the squares of the derivatives. -/
theorem normSq_eq_lintegral {v : Coord 4 → F} (hv : ContDiffOn ℝ ∞ v Ω) :
    normSq ε k C v = ∫⁻ z in C, ∑ j ∈ Finset.range (k + 1),
      ‖iteratedFDeriv ℝ j (fun y => Real.exp (ε * y 0) • v y) z‖ₑ ^ 2 :=
  (lintegral_finsetSum' _ fun j _ => aemeasurable_iteratedFDeriv hΩ h hC ε hv j).symm

/-- The norm of a sum. -/
theorem normSq_add_le {v w : Coord 4 → F} (hv : ContDiffOn ℝ ∞ v Ω) (hw : ContDiffOn ℝ ∞ w Ω) :
    normSq ε k C (v + w) ≤ 4 * (normSq ε k C v + normSq ε k C w) := by
  rw [normSq, normSq, normSq, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← lintegral_add_left' (aemeasurable_iteratedFDeriv hΩ h hC ε hv j),
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine setLIntegral_mono' hC fun z hz => ?_
  have hn := hΩ.mem_nhds (h hz)
  have e : (fun y : Coord 4 => Real.exp (ε * y 0) • (v + w) y) =
      (fun y => Real.exp (ε * y 0) • v y) + fun y => Real.exp (ε * y 0) • w y :=
    funext fun y => smul_add _ _ _
  rw [e, iteratedFDeriv_add_apply (((contDiffOn_weight ε hv).contDiffAt hn).of_le (mod_cast le_top))
    (((contDiffOn_weight ε hw).contDiffAt hn).of_le (mod_cast le_top))]
  refine (pow_le_pow_left₀ zero_le (enorm_add_le _ _) 2).trans ?_
  rcases le_total ‖iteratedFDeriv ℝ j (fun y : Coord 4 => Real.exp (ε * y 0) • v y) z‖ₑ
    ‖iteratedFDeriv ℝ j (fun y : Coord 4 => Real.exp (ε * y 0) • w y) z‖ₑ with hle | hle
  · refine (pow_le_pow_left₀ zero_le (add_le_add_left hle _) 2).trans ?_
    rw [← two_mul, mul_pow, mul_add]
    norm_num
  · refine (pow_le_pow_left₀ zero_le (add_le_add_right hle _) 2).trans ?_
    rw [← two_mul, mul_pow, mul_add]
    norm_num

/-- The norm of a product with a field of linear maps whose derivatives are bounded. -/
theorem exists_normSq_apply_le {a : Coord 4 → F →L[ℝ] G} (ha : ContDiffOn ℝ ∞ a Ω)
    (hb : ∀ j ≤ k, ∃ c : ℝ, ∀ z ∈ C, ‖iteratedFDeriv ℝ j a z‖ ≤ c) :
    ∃ c : NNReal, ∀ v : Coord 4 → F, ContDiffOn ℝ ∞ v Ω →
      normSq ε k C (fun z => a z (v z)) ≤ c * normSq ε k C v := by
  choose! b hb using hb
  set B : ℝ := ∑ i ∈ Finset.range (k + 1), |b i| with hB
  have hbB : ∀ i ≤ k, ∀ z ∈ C, ‖iteratedFDeriv ℝ i a z‖ ≤ B := fun i hi z hz =>
    (hb i hi z hz).trans ((le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (b j))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))))
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ => abs_nonneg _
  set K : NNReal := ⟨2 ^ k * B, by positivity⟩ with hK
  refine ⟨(k + 1) * K ^ 2, fun v hv => ?_⟩
  set w : Coord 4 → F := fun y => Real.exp (ε * y 0) • v y with hw
  have hws : ContDiffOn ℝ ∞ w Ω := contDiffOn_weight ε hv
  have haw : (fun y : Coord 4 => Real.exp (ε * y 0) • a y (v y)) = fun y => a y (w y) :=
    funext fun y => by simp [hw]
  rw [normSq_eq_lintegral hΩ h hC ε k (ha.clm_apply hv), normSq_eq_lintegral hΩ h hC ε k hv, haw,
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine setLIntegral_mono' hC fun z hz => ?_
  set s : ENNReal := ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j w z‖ₑ ^ 2 with hs
  have key : ∀ j ∈ Finset.range (k + 1),
      ‖iteratedFDeriv ℝ j (fun y => a y (w y)) z‖ₑ ^ 2 ≤ (K : ENNReal) ^ 2 * s := fun j hj => by
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hzΩ := h hz
    set S : ℝ := ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j w z‖ ^ 2 with hS
    have hm : ∀ i ≤ k, ‖iteratedFDeriv ℝ i w z‖ ≤ √S := fun i hi =>
      Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j w z‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
    have hn := norm_iteratedFDerivWithin_clm_apply ha hws hΩ.uniqueDiffOn hzΩ
      (n := j) (mod_cast le_top)
    simp only [iteratedFDerivWithin_of_isOpen _ hΩ hzΩ] at hn
    have hr : ‖iteratedFDeriv ℝ j (fun y => a y (w y)) z‖ ≤ K * √S := by
      refine hn.trans ((Finset.sum_le_sum fun i hi => ?_).trans (b := ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * (B * √S)) ?_)
      · have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [mul_assoc]
        gcongr
        · exact hbB i (hij.trans hjk) z hz
        · exact hm _ ((Nat.sub_le _ _).trans hjk)
      · rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, ← mul_assoc]
        push_cast
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ one_le_two hjk) hB0) (Real.sqrt_nonneg _)
    have hs' : s = ENNReal.ofReal S := by
      rw [hS, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
      exact Finset.sum_congr rfl fun i _ => by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [hs', ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow K.coe_nonneg,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) hr 2).trans_eq ?_)
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
  calc ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j (fun y => a y (w y)) z‖ₑ ^ 2
      ≤ ∑ j ∈ Finset.range (k + 1), (K : ENNReal) ^ 2 * s := Finset.sum_le_sum key
    _ = _ := by simp [mul_assoc]

end Norm

/-- The derivatives of a smooth function are bounded over a compact set. -/
theorem exists_bound_of_isCompact {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Ω C : Set X}
    (hΩ : IsOpen Ω) (h : C ⊆ Ω) (hC : IsCompact C) {a : X → F} (ha : ContDiffOn ℝ ∞ a Ω) (j : ℕ) :
    ∃ c : ℝ, ∀ z ∈ C, ‖iteratedFDeriv ℝ j a z‖ ≤ c :=
  hC.exists_bound_of_continuousOn (((ha.continuousOn_iteratedFDerivWithin (mod_cast le_top)
    hΩ.uniqueDiffOn).congr fun z hz => (iteratedFDerivWithin_of_isOpen j hΩ hz).symm).mono h)

/-- The derivatives of a smooth function that does not depend on the time are bounded over the
half cylinder on a compact set. -/
theorem exists_bound_of_time {T T' : Set ℝ} (hT : IsOpen T) (hT' : T' ⊆ T) {D C : Set (Coord 3)}
    (hD : IsOpen D) (h : C ⊆ D) (hC : IsCompact C) {a : Coord 4 → F}
    (ha : ContDiffOn ℝ ∞ a {z | z 0 ∈ T ∧ spacePart z ∈ D})
    (ht : ∀ t ∈ T, ∀ t' ∈ T, ∀ x ∈ D, a (timeCons t x) = a (timeCons t' x)) (j : ℕ) :
    ∃ c : ℝ, ∀ z ∈ {z : Coord 4 | z 0 ∈ T' ∧ spacePart z ∈ C}, ‖iteratedFDeriv ℝ j a z‖ ≤ c := by
  obtain rfl | ⟨t₀, h₀⟩ := T.eq_empty_or_nonempty
  · exact ⟨0, fun z hz => (hT' hz.1).elim⟩
  have hs : Continuous (spacePart : Coord 4 → Coord 3) := by unfold spacePart; fun_prop
  have hp : Continuous fun z : Coord 4 => z 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
  have hΩ : IsOpen {z : Coord 4 | z 0 ∈ T ∧ spacePart z ∈ D} :=
    (hT.preimage hp).inter (hD.preimage hs)
  have hr : ∀ z : Coord 4, timeCons (z 0) (spacePart z) = z := fun z =>
    PiLp.ext fun k => by cases k using Fin.cases <;> simp [timeCons, spacePart]
  have hcons : Continuous (timeCons t₀) := by
    unfold timeCons
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
      cases k using Fin.cases <;> simp <;> fun_prop)
  obtain ⟨c, hc⟩ := exists_bound_of_isCompact hΩ (C := timeCons t₀ '' C)
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨h₀, h hx⟩) (hC.image hcons) ha j
  refine ⟨c, fun z hz => ?_⟩
  set v : Coord 4 := timeCons (t₀ - z 0) 0 with hv
  have hzv : z + v = timeCons t₀ (spacePart z) := PiLp.ext fun k => by
    cases k using Fin.cases <;> simp [timeCons, spacePart, hv]
  have he : a =ᶠ[𝓝 z] fun y => a (y + v) := by
    have h1 : ∀ᶠ y in 𝓝 z, y 0 ∈ T ∧ spacePart y ∈ D := hΩ.mem_nhds ⟨hT' hz.1, h hz.2⟩
    have h2 : ∀ᶠ y in 𝓝 z, (y + v) 0 ∈ T ∧ spacePart (y + v) ∈ D :=
      (continuous_add_const v).continuousAt.eventually (hΩ.mem_nhds (by
        show z + v ∈ _
        rw [hzv]
        exact ⟨h₀, h hz.2⟩))
    filter_upwards [h1, h2] with y hy hy'
    have hsp : spacePart (y + v) = spacePart y := PiLp.ext fun k => by
      simp [spacePart, hv, timeCons]
    have e := ht _ hy.1 _ hy'.1 _ hy.2
    rwa [hr, ← hsp, hr] at e
  rw [(he.iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_comp_add_right, hzv]
  exact hc _ ⟨_, hz.2, rfl⟩

variable {M M' W : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S₄}
  {g : BifoldMetric A} {S : Set M} {S' : Set M'} {A₃ : BifoldAtlas 3 (𝓡 3) M S}
  {A₃' : BifoldAtlas 3 (𝓡 3) M' S'} {g₃ : BifoldMetric A₃} {g₃' : BifoldMetric A₃'}
  {collar : ℝ × M → W} {collar' : ℝ × M' → W}

/-- The half cylinder over a compact part of a chart of an end. -/
theorem measurableSet_halfCylinder {T : Set ℝ} (hT : IsClosed T) {C : Set (Coord 3)}
    (hC : IsCompact C) : MeasurableSet {z : Coord 4 | z 0 ∈ T ∧ spacePart z ∈ C} :=
  ((hT.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
    (hC.isClosed.preimage (by unfold spacePart; fun_prop))).measurableSet

/-- It lies in the chart of the cobordism. -/
theorem halfCylinder_subset {T T' : Set ℝ} (e : CylindricalEnd g g₃ collar T') (hT : T ⊆ T')
    {i : A₃.Index} {C : Set (Coord 3)} (h : C ⊆ A₃.domain i) :
    {z : Coord 4 | z 0 ∈ T ∧ spacePart z ∈ C} ⊆ A.domain (e.index i) := fun _ hz => by
  rw [e.domain_index]
  exact ⟨hT hz.1, h hz.2⟩

variable {e : CylindricalEnd g g₃ collar (Iio (-1))} {e' : CylindricalEnd g g₃' collar' (Ioi 1)}
  {ε : ℝ} {k : ℕ} {φ ψ : ℕ → A.Index → Coord 4 → F} {u v : A.Index → Coord 4 → F}
  (hφ : ∀ n i, ContDiffOn ℝ ∞ (φ n i) (A.domain i))
include hφ

/-- Sums of limits. -/
theorem TendsToIn.add (hψ : ∀ n i, ContDiffOn ℝ ∞ (ψ n i) (A.domain i))
    (h : TendsToIn e e' ε k φ u) (h' : TendsToIn e e' ε k ψ v) :
    TendsToIn e e' ε k (φ + ψ) (u + v) := by
  have key : ∀ {i : A.Index} {C : Set (Coord 4)} {δ : ℝ}, C ⊆ A.domain i → MeasurableSet C →
      Tendsto (fun n : ℕ × ℕ => normSq δ k C (φ n.1 i - φ n.2 i)) atTop (𝓝 0) →
      Tendsto (fun n : ℕ × ℕ => normSq δ k C (ψ n.1 i - ψ n.2 i)) atTop (𝓝 0) →
      Tendsto (fun n : ℕ × ℕ => normSq δ k C ((φ + ψ) n.1 i - (φ + ψ) n.2 i)) atTop (𝓝 0) :=
    fun {i C δ} hC hm h1 h2 => by
      have h4 : Tendsto (fun n : ℕ × ℕ => 4 * (normSq δ k C (φ n.1 i - φ n.2 i) +
          normSq δ k C (ψ n.1 i - ψ n.2 i))) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul (h1.add h2) (.inr (by finiteness : (4 : ENNReal) ≠ ⊤))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le)
        fun n => ?_
      have e1 : (φ + ψ) n.1 i - (φ + ψ) n.2 i = (φ n.1 i - φ n.2 i) + (ψ n.1 i - ψ n.2 i) :=
        add_sub_add_comm _ _ _ _
      dsimp only
      rw [e1]
      exact normSq_add_le (A.isOpen_domain i) hC hm δ k ((hφ _ i).sub (hφ _ i))
        ((hψ _ i).sub (hψ _ i))
  exact ⟨fun i z => (h.1 i z).add (h'.1 i z),
    fun i C hC hc => key hC hc.measurableSet (h.2.1 i C hC hc) (h'.2.1 i C hC hc),
    fun i C hC hc => key (halfCylinder_subset e (Iic_subset_Iio.2 (by norm_num)) hC)
      (measurableSet_halfCylinder isClosed_Iic hc) (h.2.2.1 i C hC hc) (h'.2.2.1 i C hC hc),
    fun i C hC hc => key (halfCylinder_subset e' (Ici_subset_Ioi.2 (by norm_num)) hC)
      (measurableSet_halfCylinder isClosed_Ici hc) (h.2.2.2 i C hC hc) (h'.2.2.2 i C hC hc)⟩

/-- Products of limits with a field of linear maps that is bounded, with its derivatives, on the
half cylinders on compact parts of the charts of the ends. -/
theorem TendsToIn.apply {a : A.Index → Coord 4 → F →L[ℝ] G}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) (A.domain i))
    (hl : ∀ i, ∀ C ⊆ A₃.domain i, IsCompact C → ∀ j ≤ k,
      ∃ c : ℝ, ∀ z ∈ {z : Coord 4 | z 0 ≤ -2 ∧ spacePart z ∈ C},
        ‖iteratedFDeriv ℝ j (a (e.index i)) z‖ ≤ c)
    (hr : ∀ i, ∀ C ⊆ A₃'.domain i, IsCompact C → ∀ j ≤ k,
      ∃ c : ℝ, ∀ z ∈ {z : Coord 4 | 2 ≤ z 0 ∧ spacePart z ∈ C},
        ‖iteratedFDeriv ℝ j (a (e'.index i)) z‖ ≤ c)
    (h : TendsToIn e e' ε k φ u) :
    TendsToIn e e' ε k (fun n i z => a i z (φ n i z)) fun i z => a i z (u i z) := by
  have key : ∀ {i : A.Index} {C : Set (Coord 4)} {δ : ℝ}, C ⊆ A.domain i → MeasurableSet C →
      (∀ j ≤ k, ∃ c : ℝ, ∀ z ∈ C, ‖iteratedFDeriv ℝ j (a i) z‖ ≤ c) →
      Tendsto (fun n : ℕ × ℕ => normSq δ k C (φ n.1 i - φ n.2 i)) atTop (𝓝 0) →
      Tendsto (fun n : ℕ × ℕ => normSq δ k C
        ((fun z => a i z (φ n.1 i z)) - fun z => a i z (φ n.2 i z))) atTop (𝓝 0) :=
    fun {i C δ} hC hm hb h1 => by
      obtain ⟨c, hc⟩ := exists_normSq_apply_le (A.isOpen_domain i) hC hm δ k (ha i) hb
      have h4 : Tendsto (fun n : ℕ × ℕ => c * normSq δ k C (φ n.1 i - φ n.2 i)) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul h1 (.inr (by finiteness : (c : ENNReal) ≠ ⊤))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le)
        fun n => ?_
      have e1 : ((fun z => a i z (φ n.1 i z)) - fun z => a i z (φ n.2 i z)) =
          fun z => a i z ((φ n.1 i - φ n.2 i) z) := funext fun z => (map_sub (a i z) _ _).symm
      dsimp only
      rw [e1]
      exact hc _ ((hφ _ i).sub (hφ _ i))
  exact ⟨fun i z => ((a i z).continuous.tendsto _).comp (h.1 i z),
    fun i C hC hc => key hC hc.measurableSet
      (fun j _ => exists_bound_of_isCompact (A.isOpen_domain i) hC hc (ha i) j) (h.2.1 i C hC hc),
    fun i C hC hc => key (halfCylinder_subset e (Iic_subset_Iio.2 (by norm_num)) hC)
      (measurableSet_halfCylinder isClosed_Iic hc) (hl i C hC hc) (h.2.2.1 i C hC hc),
    fun i C hC hc => key (halfCylinder_subset e' (Ici_subset_Ioi.2 (by norm_num)) hC)
      (measurableSet_halfCylinder isClosed_Ici hc) (hr i C hC hc) (h.2.2.2 i C hC hc)⟩

/-- Multiples of limits. -/
theorem TendsToIn.smul (h : TendsToIn e e' ε k φ u) (r : ℝ) :
    TendsToIn e e' ε k (r • φ) (r • u) := by
  have hb : ∀ (C : Set (Coord 4)), ∀ j ≤ k, ∃ c : ℝ, ∀ z ∈ C,
      ‖iteratedFDeriv ℝ j (fun _ : Coord 4 => r • ContinuousLinearMap.id ℝ F) z‖ ≤ c :=
    fun C j _ => by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact ⟨_, fun z _ => (norm_iteratedFDeriv_zero ..).le⟩
      · exact ⟨0, fun z _ => by simp [iteratedFDeriv_const_of_ne hj.ne']⟩
  exact h.apply hφ (a := fun _ _ => r • ContinuousLinearMap.id ℝ F) (fun _ => contDiffOn_const)
    (fun _ _ _ _ => hb _) fun _ _ _ _ => hb _

omit hφ in
/-- A section is the limit of the constant sequence. -/
theorem tendsToIn_const : TendsToIn e e' ε k (fun _ => u) u := by
  refine ⟨fun _ _ => tendsto_const_nhds, fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ => ?_⟩
  all_goals simp only [sub_self, normSq_of_zero, tendsto_const_nhds]

omit hφ

/-- Sections with compact support add. -/
theorem IsCompactlySupported.add (hu : IsCompactlySupported u) (hv : IsCompactlySupported v) :
    IsCompactlySupported (u + v) := by
  obtain ⟨C, hC, hu⟩ := hu
  obtain ⟨C', hC', hv⟩ := hv
  exact ⟨C ∪ C', hC.union hC', fun i z hz h => by
    rw [Pi.add_apply, Pi.add_apply, hu i z hz fun h' => h (.inl h'),
      hv i z hz fun h' => h (.inr h'), add_zero]⟩

/-- A section that vanishes where one with compact support does has compact support. -/
theorem IsCompactlySupported.mono {w : A.Index → Coord 4 → G} (hu : IsCompactlySupported u)
    (h : ∀ i, ∀ z ∈ A.domain i, u i z = 0 → w i z = 0) : IsCompactlySupported w := by
  obtain ⟨C, hC, hu⟩ := hu
  exact ⟨C, hC, fun i z hz hz' => h i z hz (hu i z hz hz')⟩

variable {P : BifoldBundle A}

/-- Smooth 1-forms are smooth functions on the charts. -/
theorem contDiffOn_of_isOneForm {b : FrameOneForm A} (hb : P.IsOneForm b) (i : A.Index) :
    ContDiffOn ℝ ∞ (b i) (A.domain i) :=
  contDiffOn_pi.2 fun μ => hb.1 i μ

/-- Smooth pairs are smooth functions on the charts. -/
theorem contDiffOn_valueAt {b : FrameZeroForm A × FrameTwoForm A} (hb : P.IsZeroForm b.1)
    (hb' : P.IsTwoForm b.2) (i : A.Index) : ContDiffOn ℝ ∞ (valueAt b i) (A.domain i) :=
  (hb.1 i).prodMk (contDiffOn_pi.2 fun μ => contDiffOn_pi.2 fun ν => hb'.1 i μ ν)

/-- Smooth 1-forms with compact support lie in the weighted Sobolev spaces. -/
theorem mem_weightedForms {b : FrameOneForm A} (hb : P.IsOneForm b) (hc : IsCompactlySupported b) :
    b ∈ weightedForms e e' P ε :=
  ⟨fun _ => b, fun _ => ⟨hb, hc⟩, tendsToIn_const⟩

variable (e e' P ε) in
/-- The weighted Sobolev space of 1-forms is a subspace. -/
theorem exists_submodule_weightedForms :
    ∃ E : Submodule ℝ (FrameOneForm A), (E : Set (FrameOneForm A)) = weightedForms e e' P ε := by
  refine ⟨{ carrier := weightedForms e e' P ε, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ },
    rfl⟩
  · rintro u v ⟨φ, hφ, h⟩ ⟨ψ, hψ, h'⟩
    have hs : ∀ n, P.IsOneForm (φ n + ψ n) := fun n =>
      GaugeAnalysis.isOneForm_add (hφ n).1 (hψ n).1
    exact ⟨φ + ψ, fun n => ⟨hs n, (hφ n).2.add (hψ n).2⟩,
      h.add (fun n => contDiffOn_of_isOneForm (hφ n).1)
        (fun n => contDiffOn_of_isOneForm (hψ n).1) h'⟩
  · exact mem_weightedForms GaugeAnalysis.isOneForm_zero ⟨∅, isCompact_empty, fun _ _ _ _ => rfl⟩
  · rintro r u ⟨φ, hφ, h⟩
    have hs : ∀ n, P.IsOneForm (r • φ n) := fun n =>
      GaugeAnalysis.isOneForm_smul r (hφ n).1
    exact ⟨r • φ, fun n => ⟨hs n, (hφ n).2.mono fun i z _ hz => by simp [hz]⟩,
      h.smul (fun n => contDiffOn_of_isOneForm (hφ n).1) r⟩

set_option maxSynthPendingDepth 3 in
/-- Sections of the adjoint bundle combine linearly. -/
theorem isZeroForm_add_smul {a b : FrameZeroForm A} (ha : P.IsZeroForm a) (hb : P.IsZeroForm b)
    (r : ℝ) : P.IsZeroForm (a + r • b) :=
  ⟨fun i => (ha.1 i).add ((hb.1 i).const_smul r),
    fun i x hx => by simp [ha.2.1 i x hx, hb.2.1 i x hx],
    fun i x => by
      simp only [Pi.add_apply, Pi.smul_apply]
      rw [star_add, star_smul, ha.2.2.1 i x, hb.2.2.1 i x, star_trivial, smul_neg, neg_add],
    fun i j V ψ h x hr hf => by
      simp only [Pi.add_apply, Pi.smul_apply, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        ha.2.2.2 i j V ψ h _ hr hf, hb.2.2.2 i j V ψ h _ hr hf]⟩

set_option maxSynthPendingDepth 3 in
/-- So do 2-forms. -/
theorem isTwoForm_add_smul {a b : FrameTwoForm A} (ha : P.IsTwoForm a) (hb : P.IsTwoForm b)
    (r : ℝ) : P.IsTwoForm (a + r • b) :=
  ⟨fun i μ ν => (ha.1 i μ ν).add ((hb.1 i μ ν).const_smul r),
    fun i x hx => by simp [ha.2.1 i x hx, hb.2.1 i x hx],
    fun i x μ ν => by
      simp only [Pi.add_apply, Pi.smul_apply]
      rw [star_add, star_smul, ha.2.2.1 i x, hb.2.2.1 i x, star_trivial, smul_neg, neg_add],
    fun i x μ ν => by
      simp only [Pi.add_apply, Pi.smul_apply]
      rw [ha.2.2.2.1 i x, hb.2.2.2.1 i x, smul_neg, neg_add],
    fun i j V ψ h x hr hf μ ν => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_comm _ r, Finset.sum_add_distrib,
        ← Finset.smul_sum, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        ha.2.2.2.2 i j V ψ h x hr hf, hb.2.2.2.2 i j V ψ h x hr hf]⟩

set_option maxSynthPendingDepth 3 in
/-- The self-dual part is linear. -/
theorem selfDual_add_smul (a b : FrameTwoForm A) (r : ℝ) (i : A.Index) (z : Coord 4)
    (μ ν : Fin 4) :
    selfDual g (a + r • b) i z μ ν = selfDual g a i z μ ν + r • selfDual g b i z μ ν := by
  simp only [selfDual, Pi.add_apply, Pi.smul_apply, smul_add, smul_comm _ r, Finset.sum_add_distrib,
    ← Finset.smul_sum]
  abel

variable (e e' P) in
/-- Smooth self-dual pairs with compact support lie in the weighted Sobolev spaces. -/
theorem mem_weightedValues {b : FrameZeroForm A × FrameTwoForm A} (hb : P.IsZeroForm b.1)
    (hb' : P.IsTwoForm b.2)
    (hs : ∀ i, ∀ z ∈ A.domain i, ∀ μ ν, selfDual g b.2 i z μ ν = b.2 i z μ ν)
    (hc : IsCompactlySupported (valueAt b)) : b ∈ weightedValues e e' P ε :=
  ⟨fun _ => b, fun _ => ⟨hb, hb', hs, hc⟩, tendsToIn_const⟩

set_option maxSynthPendingDepth 3 in
variable (e e' P) in
/-- The pair zero lies in them. -/
theorem zero_mem_weightedValues : 0 ∈ weightedValues e e' P ε :=
  mem_weightedValues e e' P
    ⟨fun _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ => by simp,
      fun _ _ _ _ _ _ _ _ => by simp⟩
    ⟨fun _ _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ _ => by simp,
      fun _ _ _ _ => by simp, fun _ _ _ _ _ _ _ _ _ _ => by simp⟩
    (fun _ _ _ _ _ => by simp [selfDual]) ⟨∅, isCompact_empty, fun _ _ _ _ => rfl⟩

/-- Pairs in the weighted Sobolev spaces are supported in the charts, antisymmetric and
self-dual. -/
theorem spec_of_mem_weightedValues {v : FrameZeroForm A × FrameTwoForm A}
    (hv : v ∈ weightedValues e e' P ε) :
    (∀ i, ∀ z ∉ A.domain i, v.1 i z = 0 ∧ v.2 i z = 0) ∧
      (∀ i z μ ν, v.2 i z ν μ = -v.2 i z μ ν) ∧
        ∀ i, ∀ z ∈ A.domain i, ∀ μ ν, selfDual g v.2 i z μ ν = v.2 i z μ ν := by
  obtain ⟨φ, hφ, h, -⟩ := hv
  have h1 : ∀ i z, Tendsto (fun n => (φ n).1 i z) atTop (𝓝 (v.1 i z)) := fun i z =>
    (continuous_fst.tendsto _).comp (h i z)
  have h2 : ∀ i z μ ν, Tendsto (fun n => (φ n).2 i z μ ν) atTop (𝓝 (v.2 i z μ ν)) := fun i z μ ν =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp (h i z)) μ) ν
  refine ⟨fun i z hz => ⟨tendsto_nhds_unique (h1 i z) ?_, funext fun μ => funext fun ν =>
    tendsto_nhds_unique (h2 i z μ ν) ?_⟩, fun i z μ ν => tendsto_nhds_unique (h2 i z ν μ) ?_,
    fun i z hz μ ν => tendsto_nhds_unique ?_ (h2 i z μ ν)⟩
  · simp only [(hφ _).1.2.1 i z hz, tendsto_const_nhds]
  · simp only [(hφ _).2.1.2.1 i z hz, Pi.zero_apply, tendsto_const_nhds]
  · simp only [(hφ _).2.1.2.2.2.1 i z μ ν]
    exact (h2 i z μ ν).neg
  · refine Tendsto.congr (fun n => (hφ n).2.2.1 i z hz μ ν) ?_
    exact ((h2 i z μ ν).add ((tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
      tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun d _ =>
        (h2 i z c d).const_smul _).const_smul _)).const_smul _

set_option synthInstance.maxHeartbeats 100000 in
variable (e e' P ε) in
/-- The weighted Sobolev space of pairs is a subspace. -/
theorem exists_submodule_weightedValues :
    ∃ F : Submodule ℝ (FrameZeroForm A × FrameTwoForm A),
      (F : Set (FrameZeroForm A × FrameTwoForm A)) = weightedValues e e' P ε := by
  have hv : ∀ (a b : FrameZeroForm A × FrameTwoForm A) (r : ℝ),
      valueAt (a + r • b) = valueAt a + r • valueAt b := fun _ _ _ => rfl
  have key : ∀ u ∈ weightedValues e e' P ε, ∀ v ∈ weightedValues e e' P ε, ∀ r : ℝ,
      u + r • v ∈ weightedValues e e' P ε := by
    rintro u ⟨φ, hφ, h⟩ v ⟨ψ, hψ, h'⟩ r
    have hs := fun n => contDiffOn_valueAt (hφ n).1 (hφ n).2.1
    have hs' := fun n => contDiffOn_valueAt (hψ n).1 (hψ n).2.1
    refine ⟨fun n => φ n + r • ψ n, fun n => ⟨isZeroForm_add_smul (hφ n).1 (hψ n).1 r,
      isTwoForm_add_smul (hφ n).2.1 (hψ n).2.1 r, fun i z hz μ ν => ?_, ?_⟩, ?_⟩
    · rw [Prod.snd_add, Prod.smul_snd, selfDual_add_smul, (hφ n).2.2.1 i z hz μ ν,
        (hψ n).2.2.1 i z hz μ ν]
      rfl
    · rw [hv]
      exact (hφ n).2.2.2.add ((hψ n).2.2.2.mono fun i z _ hz => by simp [hz])
    · simp only [hv]
      exact h.add hs (fun n i => (hs' n i).const_smul r) (h'.smul hs' r)
  have h0 := zero_mem_weightedValues e e' P (ε := ε)
  refine ⟨{ carrier := weightedValues e e' P ε, add_mem' := fun {u v} hu hv => ?_, zero_mem' := h0,
            smul_mem' := fun r v hv => ?_ }, rfl⟩
  · simpa using key u hu v hv 1
  · simpa using key 0 h0 v hv r

end FarTopology.Excision

end
