/-
Turned rectangles turned again.
-/
import Canon.Lemmas.Supplements.TurnedArcs.EndAngles

/-!
# Turned rectangles turned again

The rectangles of a relative framed link are turned and made narrower, so that they parametrise a
relative framed link again, and these rectangles are turned once more.  Then the result is the given
rectangles turned by the sums of the angles.

## Main results

* `Supplements.TurnedArcs.IsTurn.exists_comp`: turned rectangles turned again.
* `Supplements.TurnedArcs.IsTurned.of_turn`: the number of half turns in all.
* `Supplements.TurnedArcs.IsTurned.of_turn_update`: the same for one rectangle turned.
-/

open scoped Manifold ContDiff Topology
open Set Skein KRel

noncomputable section

namespace Supplements.TurnedArcs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {o : Manifold.Orientation I W} {N : Set W} {k n m : ℕ}
  {ξ ξ' ζ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W} {a a' : Fin m → ℝ × ℝ → W}
  {D D' : Fin m → ℝ × ℝ × W → W} {θ θ' : Fin m → ℝ → ℝ} {η η' c : ℝ} {w : Fin m → ℝ → ℝ}
  {R : Type*} [CommRing R] {A : Rˣ} {x : Directed.RelSkeinModule o N ξ R A}

/-- A smooth step from `0` to `1`. -/
theorem exists_smoothStep {p q : ℝ} (h : p < q) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ s ≤ p, χ s = 0) ∧ (∀ s, q ≤ s → χ s = 1) ∧
      ∀ s, χ s ∈ Icc (0 : ℝ) 1 :=
  ⟨fun s => Real.smoothTransition ((s - p) / (q - p)),
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _),
    fun s hs => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    fun s hs => Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)),
    fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩

/-- **Turned rectangles turned again.**  Let the rectangles `a` of a relative framed link, turned by
the angles `θ` and made narrower, be the rectangles `a'` of a relative framed link, and let `x` be
the class of the rectangles `a'` turned by the angles `θ'`.  Then `x` is the class of the rectangles
`a` turned by angles which are `θ + θ'` at the ends. -/
theorem IsTurn.exists_comp (hE : Module.finrank ℝ E = 3) (h : IsRelLinkParam I N ζ b a)
    (ht : IsTurn o ξ' a D θ η) (hw : IsWidth c w)
    (ha' : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      a' j p = turnRect (D j) (θ j) (a j) (p.1, w j p.1 * p.2))
    (h' : IsRelLinkParam I N ξ' (thinBand c b) a') (ht' : IsTurn o ξ a' D' θ' η')
    (hx : IsGermClass o N ξ R A (thinBand c b) (fun j => turnRect (D' j) (θ' j) (a' j)) x) :
    ∃ (D'' : Fin m → ℝ × ℝ × W → W) (θ'' : Fin m → ℝ → ℝ) (η'' : ℝ), IsTurn o ξ a D'' θ'' η'' ∧
      (∀ j, θ'' j 0 = θ j 0 + θ' j 0 ∧ θ'' j 1 = θ j 1 + θ' j 1) ∧
      IsGermClass o N ξ R A b (fun j => turnRect (D'' j) (θ'' j) (a j)) x := by
  obtain ⟨δ, hδ, hδη, hδη'⟩ : ∃ δ, 0 < δ ∧ δ ≤ η ∧ δ ≤ η' :=
    ⟨min η η', lt_min ht.pos ht'.pos, min_le_left _ _, min_le_right _ _⟩
  have hδ2 : δ < 1 / 2 := hδη.trans_lt ht.lt
  obtain ⟨P, hP⟩ := exists_isPush_forall o hE h (show 0 < δ / 4 by positivity)
  obtain ⟨χ, hχ, hχ0, hχ1, -⟩ := exists_smoothStep (p := δ / 4) (q := δ / 2) (by linarith)
  obtain ⟨ψ, hψ, hψ0, hψ1, hψm⟩ := exists_smoothStep (p := δ / 2) (q := δ) (by linarith)
  have hsin : ∀ j, ∀ s ≤ δ, Real.sin (θ j s) = 0 := fun j s hs => by
    rw [ht.left j s (hs.trans hδη), ht.sin_left]
  have hcos : ∀ j, ∀ s ≤ δ, Real.cos (θ j s) = Real.cos (θ j 0) := fun j s hs => by
    rw [ht.left j s (hs.trans hδη)]
  have he : ∀ j, Real.cos (θ j 0) * Real.cos (θ j 0) = 1 := fun j => by
    have h1 := Real.sin_sq_add_cos_sq (θ j 0)
    rw [ht.sin_left] at h1
    linarith
  -- the angles of the second turn change close to the first ends only
  obtain ⟨ϑ, hϑs, hϑ0, hϑ1⟩ : ∃ ϑ : Fin m → ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (ϑ j)) ∧
      (∀ j, ∀ s ≤ δ / 4, ϑ j s = θ' j 0) ∧ ∀ j, ∀ s, δ / 2 ≤ s → ϑ j s = θ' j 1 :=
    ⟨fun j s => θ' j 0 + χ s * (θ' j 1 - θ' j 0),
      fun j => contDiff_const.add (hχ.mul contDiff_const), fun j s hs => by simp [hχ0 s hs],
      fun j s hs => by simp [hχ1 s hs]⟩
  let D₂ : Fin m → ℝ × ℝ × W → W := fun j p =>
    P j (p.1, p.2.1 * (Real.cos (θ j 0) * w j p.1), p.2.2)
  have hew : ∀ j, ContDiff ℝ ∞ fun s => Real.cos (θ j 0) * w j s := fun j =>
    contDiff_const.mul (hw.contDiff j)
  -- close to the first ends the rectangles `a'` are the rectangles `a`, made narrower
  have ha'0 : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, p.1 ≤ δ →
      a' j p = a j (p.1, Real.cos (θ j 0) * w j p.1 * p.2) := fun j p hp hpδ => by
    rw [ha' j p hp, turnRect_of_sin (p := (p.1, w j p.1 * p.2)) (ht.push j) (hsin j _ hpδ),
      hcos j _ hpδ]
    congr 2
    ring
  -- close to the second ends as well
  have ha'1 : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, a' j (1, t) = a j (1, Real.cos (θ j 1) * t) :=
    fun j t htt => by
    rw [ha' j (1, t) ⟨⟨zero_le_one, le_rfl⟩, htt⟩,
      turnRect_of_sin (p := (1, w j 1 * t)) (ht.push j) (ht.sin_right j), (hw.width_ends j).2]
    congr 2
    ring
  have ht₂ : IsTurn o ξ a' D₂ ϑ (δ / 4) := by
    refine ⟨by positivity, by linarith, fun j => (hP j).1.scale (hew j), hϑs, fun j s hs => ?_,
      fun j s hs => ?_, fun j => ?_, fun j => ?_, fun j s hs hs' => ?_, fun j => ?_, ht'.surjective⟩
    · rw [hϑ0 j s hs, hϑ0 j 0 (by positivity)]
    · rw [hϑ1 j s (by linarith), hϑ1 j 1 (by linarith)]
    · rw [hϑ0 j 0 (by positivity), ht'.sin_left]
    · rw [hϑ1 j 1 (by linarith), ht'.sin_right]
    · have hs1 : δ / 4 < s := by
        by_contra hc
        exact hs' (by rw [hϑ0 j s (not_lt.1 hc), ht'.sin_left])
      have hs2 : s < δ / 2 := by
        by_contra hc
        exact hs' (by rw [hϑ1 j s (not_lt.1 hc), ht'.sin_right])
      have hn : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
        prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
          (Icc_mem_nhds (by norm_num) (by norm_num))
      have hpos : 0 < 1 * (Real.cos (θ j 0) * w j s) * (Real.cos (θ j 0) * w j s) := by
        have h1 := hw.width_pos j s hs
        have h2 : 1 * (Real.cos (θ j 0) * w j s) * (Real.cos (θ j 0) * w j s) = w j s * w j s := by
          linear_combination w j s * w j s * he j
        rw [h2]
        positivity
      refine IsPositiveAt.of_comp (ρ := fun s => s) (hP j).1 ((h.2.2.1 j).contMDiffAt hn)
        ((hP j).2 s ⟨hs1.le, by linarith⟩) (hasDerivAt_id' s)
        ((hew j).differentiable (by simp) s) ((hew j).differentiable (by simp) s) hpos ?_
      have hc : ∀ i : Fin 3, Continuous fun q : EuclideanSpace ℝ (Fin 3) => q i := fun i =>
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
      filter_upwards [(hc 0).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds
        (show (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3)) 0 ∈ Ioo 0 δ by
          simp
          constructor <;> linarith)),
        (hc 1).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds
          (show (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3)) 1 ∈ Ioo (-1) 1 by simp))] with q h0 h1
      have h2 := ha'0 j (q 0, q 1) ⟨⟨h0.1.le, by linarith [h0.2]⟩, ⟨h1.1.le, h1.2.le⟩⟩ h0.2.le
      simp only [thicken, D₂, h2]
      simp [mul_comm]
    · rw [hϑ0 j 0 (by positivity), hϑ1 j 1 (by linarith)]
      exact ht'.ends j
  have hx₂ := IsGermClass.turn_congr hE h' ht' ht₂ (fun j => hϑ0 j 0 (by positivity))
    (fun j => hϑ1 j 1 (by linarith)) hx
  -- both turns at once
  let D₃ : Fin m → ℝ × ℝ × W → W := fun j => mixPush ψ (P j) (D j)
  let θ₃ : Fin m → ℝ → ℝ := fun j s => θ j s + ϑ j s
  have ht₃ : IsTurn o ξ a D₃ θ₃ (δ / 4) := by
    have e0 : ∀ j, ∀ s ≤ δ / 4, θ₃ j s = θ j 0 + θ' j 0 := fun j s hs => by
      simp only [θ₃, hϑ0 j s hs, ht.left j s (by linarith)]
    have e1 : ∀ j, ∀ s, 1 - δ / 4 ≤ s → θ₃ j s = θ j 1 + θ' j 1 := fun j s hs => by
      simp only [θ₃, hϑ1 j s (by linarith), ht.right j s (by linarith)]
    have z0 : (0 : ℝ) ≤ δ / 4 := by positivity
    have z1 : 1 - δ / 4 ≤ 1 := by linarith
    have h00 : ((0, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by simp
    have h10 : ((1, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by simp
    refine ⟨by positivity, by linarith, fun j => (hP j).1.mixPush (ht.push j) hψ,
      fun j => (ht.contDiff j).add (hϑs j), fun j s hs => by rw [e0 j s hs, e0 j 0 z0],
      fun j s hs => by rw [e1 j s hs, e1 j 1 z1],
      fun j => by rw [e0 j 0 z0, Real.sin_add, ht.sin_left, ht'.sin_left]; ring,
      fun j => by rw [e1 j 1 z1, Real.sin_add, ht.sin_right, ht'.sin_right]; ring,
      fun j s hs hs' => ?_, fun j => ?_, fun i => ?_⟩
    · have hs1 : δ / 4 < s := by
        by_contra hc
        exact hs' (by rw [e0 j s (not_lt.1 hc), Real.sin_add, ht.sin_left, ht'.sin_left]; ring)
      have hs2 : s < 1 - δ / 4 := by
        by_contra hc
        exact hs' (by rw [e1 j s (not_lt.1 hc), Real.sin_add, ht.sin_right, ht'.sin_right]; ring)
      have hn : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
        prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
          (Icc_mem_nhds (by norm_num) (by norm_num))
      refine isPositiveAt_mixPush (hP j).1 (ht.push j) hψ ((h.2.2.1 j).contMDiffAt hn) (hψm s)
        (fun _ => (hP j).2 s ⟨hs1.le, hs2.le⟩) fun hψs => ht.positive j s hs fun hθ => hs' ?_
      have hs3 : δ / 2 ≤ s := by
        by_contra hc
        exact hψs (hψ0 s (not_le.1 hc).le)
      simp only [θ₃, hϑ1 j s hs3, Real.sin_add, hθ, ht'.sin_right]
      ring
    · obtain ⟨i, i', hi⟩ := ht'.ends j
      refine ⟨i, i', fun t htt => ?_⟩
      rw [← (hi t htt).1, ← (hi t htt).2, ha'1 j _ (mul_cos_mem htt _),
        ha'0 j (0, _) ⟨⟨le_rfl, zero_le_one⟩, mul_cos_mem htt _⟩ hδ.le, (hw.width_ends j).1,
        e0 j 0 z0, e1 j 1 z1, Real.cos_add, Real.cos_add, ht.sin_left, ht.sin_right]
      constructor <;> congr 2 <;> ring
    · obtain ⟨j, hj⟩ := ht'.surjective i
      refine ⟨j, ?_⟩
      rw [ha'0 j (0, 0) h00 hδ.le, ha'1 j 0 (by simp)] at hj
      simpa using hj
  have hrect : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      turnRect (D₂ j) (ϑ j) (a' j) p =
        narrowArc w (fun j => turnRect (D₃ j) (θ₃ j) (a j)) j p := by
    rintro j ⟨s, t⟩ hp
    have hcosp : ∀ r, (s, t * Real.cos r) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun r =>
      ⟨hp.1, mul_cos_mem hp.2 r⟩
    rcases le_total s (δ / 2) with hs | hs
    · simp only [turnRect, narrowArc_apply, D₂, D₃, θ₃, mixPush, hψ0 s hs]
      rw [ha'0 j _ (hcosp _) (by linarith), Real.sin_add, Real.cos_add, hsin j s (by linarith),
        hcos j s (by linarith)]
      simp only [zero_mul, zero_add, sub_zero, one_mul, (ht.push j).zero]
      congr 1
      simp only [Prod.mk.injEq, true_and]
      exact ⟨by ring, by congr 2; ring⟩
    · have h2 := ht₂.push j
      rw [turnRect_of_sin h2 (by rw [hϑ1 j s hs, ht'.sin_right]), hϑ1 j s hs, ha' j _ (hcosp _)]
      simp only [turnRect, narrowArc_apply, D₃, θ₃, mixPush, hϑ1 j s hs, Real.sin_add, Real.cos_add,
        ht'.sin_right, mul_zero, add_zero, sub_zero]
      have e1 : w j s * (t * Real.cos (θ' j 1)) * Real.cos (θ j s) =
          w j s * t * (Real.cos (θ j s) * Real.cos (θ' j 1)) := by ring
      rcases le_total δ s with hs' | hs'
      · rw [hψ1 s hs', sub_self, zero_mul, (hP j).1.zero, one_mul, e1]
        congr 2
        simp only [Prod.mk.injEq, and_true]
        ring
      · rw [hsin j s hs', e1]
        simp only [zero_mul, mul_zero, (hP j).1.zero, (ht.push j).zero]
  refine ⟨D₃, θ₃, δ / 4, ht₃, fun j => ⟨?_, ?_⟩, (isGermClass_narrow_iff hw).1
    (hx₂.congr fun j p hp => (hrect j p hp).symm)⟩
  · simp only [θ₃, hϑ0 j 0 (by positivity)]
  · simp only [θ₃, hϑ1 j 1 (by linarith)]

/-- **The number of half turns in all.**  Let the rectangles `a` of a relative framed link, turned
by `z'` half turns in all and made narrower, be the rectangles `a'` of a relative framed link.  Then
the class of the rectangles `a'` turned by `z` half turns is the class of the rectangles `a` turned
by `z + z'` half turns. -/
theorem IsTurned.of_turn (hE : Module.finrank ℝ E = 3) (h : IsRelLinkParam I N ζ b a)
    (ht : IsTurn o ξ' a D θ η) {z' : ℤ} (hz : ∑ j, (θ j 1 - θ j 0) = z' * Real.pi)
    (hw : IsWidth c w)
    (ha' : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      a' j p = turnRect (D j) (θ j) (a j) (p.1, w j p.1 * p.2))
    (h' : IsRelLinkParam I N ξ' (thinBand c b) a') {z : ℤ}
    (hx : IsTurned o N ξ R A (thinBand c b) a' z x) : IsTurned o N ξ R A b a (z + z') x := by
  obtain ⟨D', θ', η', ht', hz', hx⟩ := hx
  obtain ⟨D'', θ'', η'', ht'', hθ, hx⟩ := ht.exists_comp hE h hw ha' h' ht' hx
  refine ⟨D'', θ'', η'', ht'', ?_, hx⟩
  rw [Int.cast_add, add_mul, ← hz, ← hz', ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [(hθ j).1, (hθ j).2]; ring

/-- **One rectangle turned.**  Let `B` be the rectangle `a j` of a relative framed link, turned by
`z'` half turns and made narrower, and let the rectangles `a` with `B` in the place of `a j` be
those of a relative framed link again.  Then the class of these rectangles turned by `z` half turns
is the class of the rectangles `a` turned by `z + z'` half turns. -/
theorem IsTurned.of_turn_update (hE : Module.finrank ℝ E = 3) (h : IsRelLinkParam I N ζ b a)
    (j : Fin m) {D : ℝ × ℝ × W → W} {θ w : ℝ → ℝ} (hη : 0 < η) (hη' : η < 1 / 2) (hD : IsPush I D)
    (hθ : ContDiff ℝ ∞ θ) (hl : ∀ s ≤ η, θ s = θ 0) (hr : ∀ s, 1 - η ≤ s → θ s = θ 1)
    (h0 : Real.sin (θ 0) = 0) (h1 : Real.sin (θ 1) = 0)
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, Real.sin (θ s) ≠ 0 → IsPositiveAt o D (a j) s) {z' : ℤ}
    (hz : θ 1 - θ 0 = z' * Real.pi) (hw : ContDiff ℝ ∞ w)
    (hw01 : ∀ s ∈ Icc (0 : ℝ) 1, 0 < w s ∧ w s ≤ 1) (hwe : w 0 = 1 ∧ w 1 = 1) {B : ℝ × ℝ → W}
    (hB : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, B p = turnRect D θ (a j) (p.1, w p.1 * p.2))
    (h' : IsRelLinkParam I N ξ' b (Function.update a j B)) {z : ℤ}
    (hx : IsTurned o N ξ R A b (Function.update a j B) z x) :
    IsTurned o N ξ R A b a (z + z') x := by
  obtain ⟨D', hD'j, hD'⟩ : ∃ D' : Fin m → ℝ × ℝ × W → W, D' j = D ∧
      ∀ i, i ≠ j → D' i = fun p => p.2.2 :=
    ⟨Function.update (fun _ p => p.2.2) j D, Function.update_self .., fun i hi =>
      Function.update_of_ne hi ..⟩
  obtain ⟨θ', hθ'j, hθ'⟩ : ∃ θ' : Fin m → ℝ → ℝ, θ' j = θ ∧ ∀ i, i ≠ j → θ' i = fun _ => 0 :=
    ⟨Function.update (fun _ _ => 0) j θ, Function.update_self .., fun i hi =>
      Function.update_of_ne hi ..⟩
  obtain ⟨w', hw'j, hw'⟩ : ∃ w' : Fin m → ℝ → ℝ, w' j = w ∧ ∀ i, i ≠ j → w' i = fun _ => 1 :=
    ⟨Function.update (fun _ _ => 1) j w, Function.update_self .., fun i hi =>
      Function.update_of_ne hi ..⟩
  have hcases : ∀ {P : Fin m → Prop}, P j → (∀ i, i ≠ j → P i) → ∀ i, P i := fun {P} h1 h2 i => by
    by_cases hi : i = j
    · exact hi ▸ h1
    · exact h2 i hi
  have hWidth : IsWidth 1 w' := by
    refine ⟨one_pos, le_rfl, hcases ?_ fun i hi => ?_, hcases ?_ fun i hi => ?_,
      hcases ?_ fun i hi => ?_, hcases ?_ fun i hi => ?_⟩
    · rwa [hw'j]
    · rw [hw' i hi]
      exact contDiff_const
    · rw [hw'j]
      exact fun s hs => (hw01 s hs).1
    · simp [hw' i hi]
    · rw [hw'j]
      exact fun s hs => (hw01 s hs).2
    · simp [hw' i hi]
    · rwa [hw'j]
    · simp [hw' i hi]
  have hPush : ∀ i, IsPush I (D' i) := hcases (by rwa [hD'j]) fun i hi => by
    rw [hD' i hi]
    exact ⟨contMDiff_snd.comp contMDiff_snd, fun _ _ => rfl⟩
  have hsin : ∀ i, Real.sin (θ' i 0) = 0 ∧ Real.sin (θ' i 1) = 0 :=
    hcases (by rw [hθ'j]; exact ⟨h0, h1⟩) fun i hi => by simp [hθ' i hi]
  have hrect : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      Function.update a j B i p = turnRect (D' i) (θ' i) (a i) (p.1, w' i p.1 * p.2) :=
    hcases (by rw [Function.update_self, hD'j, hθ'j, hw'j]; exact hB) fun i hi p _ => by
      simp [Function.update_of_ne hi, hD' i hi, hθ' i hi, hw' i hi, turnRect]
  have hends : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      Function.update a j B i (0, t) = a i (0, t * Real.cos (θ' i 0)) ∧
        Function.update a j B i (1, t) = a i (1, t * Real.cos (θ' i 1)) := by
    intro i t ht
    constructor
    · rw [hrect i (0, t) ⟨⟨le_rfl, zero_le_one⟩, ht⟩,
        turnRect_of_sin (p := (0, w' i 0 * t)) (hPush i) (hsin i).1, (hWidth.width_ends i).1,
        one_mul]
    · rw [hrect i (1, t) ⟨⟨zero_le_one, le_rfl⟩, ht⟩,
        turnRect_of_sin (p := (1, w' i 1 * t)) (hPush i) (hsin i).2, (hWidth.width_ends i).2,
        one_mul]
  have ht : IsTurn o ξ' a D' θ' η := by
    refine ⟨hη, hη', hPush, hcases (by rwa [hθ'j]) fun i hi => ?_,
      hcases (by rwa [hθ'j]) fun i hi => ?_, hcases (by rwa [hθ'j]) fun i hi => ?_,
      fun i => (hsin i).1, fun i => (hsin i).2,
      hcases (by rwa [hθ'j, hD'j]) fun i hi => ?_, fun i => ?_, fun i' => ?_⟩
    · rw [hθ' i hi]
      exact contDiff_const
    · simp [hθ' i hi]
    · simp [hθ' i hi]
    · simp [hθ' i hi]
    · obtain ⟨i₁, i₂, hi⟩ := h'.2.2.2.2.2.2.2.1 i
      exact ⟨i₁, i₂, fun t ht => by rw [← (hends i t ht).1, ← (hends i t ht).2]; exact hi t ht⟩
    · obtain ⟨i, hi⟩ := h'.2.2.2.2.2.2.2.2 i'
      refine ⟨i, ?_⟩
      rwa [(hends i 0 (by simp)).1, (hends i 0 (by simp)).2, zero_mul, zero_mul] at hi
  have hsum : ∑ i, (θ' i 1 - θ' i 0) = z' * Real.pi := by
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hθ' i hi])
      fun hj => absurd (Finset.mem_univ _) hj, hθ'j, hz]
  exact IsTurned.of_turn (c := 1) hE h ht hsum hWidth hrect (by rwa [thinBand_one])
    (by rwa [thinBand_one])

end Supplements.TurnedArcs
