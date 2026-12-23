/-
The class of the turned rectangles is determined by the number of half turns.
-/
import Canon.Lemmas.Supplements.TurnedArcs.Compose
import Canon.Lemmas.Supplements.TurnedArcs.FullTurn

/-!
# The class and the number of half turns

The rectangles of a relative framed link can be turned in many ways to rectangles which run through
given framed points as they should.  The numbers of half turns have one parity, and a full turn more
multiplies the class by `-A³`.

## Main results

* `Supplements.TurnedArcs.IsTurned.unique`: the class and the number of half turns.
* `Supplements.TurnedArcs.isTurned_mk`: a relative framed link turned by no half turn.
-/

open scoped Manifold ContDiff Topology
open Set Skein KRel

noncomputable section

namespace Supplements.TurnedArcs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {o : Manifold.Orientation I W} {N : Set W} {k n m : ℕ}
  {ξ ζ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
  {R : Type*} [CommRing R] {A : Rˣ} {x x' : Directed.RelSkeinModule o N ξ R A}

/-- A relative framed link is turned by no half turn to itself. -/
theorem isTurned_mk (h : IsRelLinkParam I N ξ b a) :
    IsTurned o N ξ R A b a 0 (Directed.RelSkeinModule.mk o N ξ R A (bandSet b ∪ arcSet a)) := by
  have hrect : ∀ j, turnRect (fun p => p.2.2) (fun _ => 0) (a j) = a j := fun j => by
    funext p
    simp [turnRect]
  refine ⟨fun _ p => p.2.2, fun _ _ => 0, 1 / 4, ⟨by norm_num, by norm_num,
    fun _ => ⟨contMDiff_snd.comp contMDiff_snd, fun _ _ => rfl⟩, fun _ => contDiff_const,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => Real.sin_zero, fun _ => Real.sin_zero,
    fun _ _ _ hs => absurd Real.sin_zero hs, fun j => ?_, h.2.2.2.2.2.2.2.2⟩, by simp, ?_⟩
  · simpa using h.2.2.2.2.2.2.2.1 j
  · simp only [hrect]
    exact isGermClass_mk h

/-- Two angles with sine `0` and the same cosine differ by a multiple of `2π`. -/
theorem exists_eq_add_two_pi {r r' : ℝ} (h : Real.sin r = 0) (h' : Real.sin r' = 0)
    (hc : Real.cos r' = Real.cos r) : ∃ p : ℤ, r' = r + p * (2 * Real.pi) := by
  obtain ⟨p, hp⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj hc (h'.trans h.symm))
  exact ⟨p, by linarith⟩

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- Full turns do not change the turned rectangles. -/
theorem turnRect_add_two_pi (D : ℝ × ℝ × W → W) (θ : ℝ → ℝ) (a : ℝ × ℝ → W) (p : ℤ) :
    turnRect D (fun s => θ s + p * (2 * Real.pi)) a = turnRect D θ a := by
  funext q
  simp only [turnRect, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

omit [T2Space W] in
/-- Angles which differ by full turns turn the rectangles as well. -/
theorem IsTurn.add_two_pi {D : Fin m → ℝ × ℝ × W → W} {θ : Fin m → ℝ → ℝ} {η : ℝ}
    (ht : IsTurn o ξ a D θ η) (p : Fin m → ℤ) :
    IsTurn o ξ a D (fun j s => θ j s + p j * (2 * Real.pi)) η := by
  refine ⟨ht.pos, ht.lt, ht.push, fun j => (ht.contDiff j).add contDiff_const,
    fun j s hs => by rw [ht.left j s hs], fun j s hs => by rw [ht.right j s hs], fun j => ?_,
    fun j => ?_, fun j s hs hs' => ?_, fun j => ?_, ht.surjective⟩
  · rw [Real.sin_add_int_mul_two_pi, ht.sin_left]
  · rw [Real.sin_add_int_mul_two_pi, ht.sin_right]
  · rw [Real.sin_add_int_mul_two_pi] at hs'
    exact ht.positive j s hs hs'
  · simp only [Real.cos_add_int_mul_two_pi]
    exact ht.ends j

/-- **Full turns of all rectangles.**  When the rectangles are turned by full turns more, the class
is multiplied by a power of `-A³`. -/
theorem IsTurn.exists_fullTurns (hE : Module.finrank ℝ E = 3) (h : IsRelLinkParam I N ζ b a)
    {D : Fin m → ℝ × ℝ × W → W} {θ : Fin m → ℝ → ℝ} {η : ℝ} (ht : IsTurn o ξ a D θ η)
    (hx : IsGermClass o N ξ R A b (fun j => turnRect (D j) (θ j) (a j)) x) (r : Fin m → ℤ)
    (S : Finset (Fin m)) :
    ∃ (D' : Fin m → ℝ × ℝ × W → W) (θ' : Fin m → ℝ → ℝ) (η' : ℝ), IsTurn o ξ a D' θ' η' ∧
      (∀ j, θ' j 0 = θ j 0) ∧ (∀ j ∈ S, θ' j 1 = θ j 1 + r j * (2 * Real.pi)) ∧
      (∀ j, j ∉ S → θ' j 1 = θ j 1) ∧
      IsGermClass o N ξ R A b (fun j => turnRect (D' j) (θ' j) (a j))
        ((((-(A ^ 3)) ^ (∑ j ∈ S, r j) : Rˣ) : R) • x) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨D, θ, η, ht, fun _ => rfl, by simp, fun _ _ => rfl, by simpa using hx⟩
  | insert j₀ S hj₀ ih =>
    obtain ⟨D₁, θ₁, η₁, ht₁, h0, hS, hS', c, w, hw, hp, hx₁⟩ := ih
    obtain ⟨D₂, θ₂, η₂, ht₂, h0₂, h1₂, h1₂', hx₂⟩ := exists_isTurn_full o hE R A hp j₀ (r j₀)
    rw [← hx₁, smul_smul, ← Units.val_mul, ← zpow_add, ← Finset.sum_insert hj₀] at hx₂
    obtain ⟨D₃, θ₃, η₃, ht₃, hθ₃, hx₃⟩ := ht₁.exists_comp hE h hw (fun j p _ => rfl) hp ht₂ hx₂
    refine ⟨D₃, θ₃, η₃, ht₃, fun j => by rw [(hθ₃ j).1, h0, h0₂, add_zero], fun j hj => ?_,
      fun j hj => ?_, hx₃⟩
    · rw [(hθ₃ j).2]
      rcases eq_or_ne j j₀ with rfl | hne
      · rw [h1₂, hS' _ hj₀, mul_comm]
      · rw [h1₂' j hne, add_zero, hS j (Finset.mem_of_mem_insert_of_ne hj hne)]
    · rw [Finset.mem_insert, not_or] at hj
      rw [(hθ₃ j).2, h1₂' j hj.1, add_zero, hS' j hj.2]

/-- **The class and the number of half turns.**  If the rectangles of a relative framed link, turned
by `z` and by `z'` half turns in all, have the classes `x` and `x'`, then `z' - z` is even, and each
full turn more multiplies the class by `-A³`. -/
theorem IsTurned.unique (hE : Module.finrank ℝ E = 3) (hξ : IsFramedPoints I N ξ)
    (h : IsRelLinkParam I N ζ b a) {z z' : ℤ} (hx : IsTurned o N ξ R A b a z x)
    (hx' : IsTurned o N ξ R A b a z' x') :
    ∃ r : ℤ, z' = z + 2 * r ∧ x' = (((-(A ^ 3)) ^ r : Rˣ) : R) • x := by
  obtain ⟨D, θ, η, ht, hz, hx⟩ := hx
  obtain ⟨D', θ', η', ht', hz', hx'⟩ := hx'
  have ho : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hm : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  -- the angles at the ends agree up to full turns
  have hsign : ∀ {f : ℝ → W} {r r' e : ℝ} {i i' : Fin k}, Real.sin r = 0 → Real.sin r' = 0 →
      |e| = 1 → (∀ t ∈ Icc (-1 : ℝ) 1, f (t * Real.cos r) = ξ i (e * t)) →
      (∀ t ∈ Icc (-1 : ℝ) 1, f (t * Real.cos r') = ξ i' (e * t)) → Real.cos r' = Real.cos r := by
    intro f r r' e i i' hr hr' he h1 h2
    have he' : ∀ t : ℝ, |t| = 1 → e * t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
      abs_le.1 (by rw [abs_mul, he, ht, one_mul])
    by_contra hne
    have hc : Real.cos r' = -Real.cos r := by
      rcases Real.sin_eq_zero_iff_cos_eq.1 hr with h3 | h3 <;>
        rcases Real.sin_eq_zero_iff_cos_eq.1 hr' with h4 | h4 <;> simp_all
    have h3 := h1 1 ho
    have h4 := h2 (-1) hm
    rw [hc, neg_one_mul, neg_neg, ← one_mul (Real.cos r), h3] at h4
    have h5 := (hξ.2.2.1 _ _ _ (he' 1 abs_one) _ (he' (-1) (by simp)) h4).2
    have h6 : e = 0 := by linarith
    simp [h6] at he
  have hcos : ∀ j, Real.cos (θ' j 0) = Real.cos (θ j 0) ∧ Real.cos (θ' j 1) = Real.cos (θ j 1) := by
    intro j
    obtain ⟨i, i', hi⟩ := ht.ends j
    obtain ⟨l, l', hl⟩ := ht'.ends j
    exact ⟨hsign (f := fun t => a j (0, t)) (e := -1) (ht.sin_left j) (ht'.sin_left j) (by simp)
      (fun t htt => (hi t htt).1.trans (by rw [neg_one_mul]))
      fun t htt => (hl t htt).1.trans (by rw [neg_one_mul]),
      hsign (f := fun t => a j (1, t)) (e := 1) (ht.sin_right j) (ht'.sin_right j) (by simp)
      (fun t htt => (hi t htt).2.trans (by rw [one_mul]))
      fun t htt => (hl t htt).2.trans (by rw [one_mul])⟩
  choose p hp using fun j => exists_eq_add_two_pi (ht.sin_left j) (ht'.sin_left j) (hcos j).1
  choose q hq using fun j => exists_eq_add_two_pi (ht.sin_right j) (ht'.sin_right j) (hcos j).2
  obtain ⟨D₁, θ₁, η₁, ht₁, h0, h1, -, hx₁⟩ :=
    ht.exists_fullTurns hE h hx (fun j => q j - p j) Finset.univ
  refine ⟨∑ j, (q j - p j), ?_, ?_⟩
  · have h2 : (z' : ℝ) * Real.pi = (z + 2 * ∑ j, (q j - p j) : ℤ) * Real.pi := by
      push_cast
      rw [← hz', add_mul, ← hz, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hp, hq]; ring
    exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero h2
  · refine IsGermClass.eq hx' ?_
    have h2 := hx₁.turn_congr hE h ht₁ (ht'.add_two_pi fun j => -p j) (fun j => ?_) fun j => ?_
    · simpa only [turnRect_add_two_pi] using h2
    · rw [h0, hp]
      push_cast
      ring
    · rw [h1 j (Finset.mem_univ j), hq]
      push_cast
      ring

end Supplements.TurnedArcs
