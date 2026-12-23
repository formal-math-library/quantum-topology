import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.DirectedPushOff
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.TwistLift
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.NormalAngle
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Moving transported angles to the angles of a germ

A motion carries two angle functions of a strip to a frame along the curve where it ends. If the
linking number with the shifted curve is that of the wanted angle, the carried angle differs from
the wanted one by no turn, so linear interpolation moves one to the other; the twists are moved
without their times.

## Main results

* `Canon.Flyping.IsTwistLift.comp`
* `Canon.Flyping.exists_angle_family`
-/

noncomputable section

open Set Filter Function Real
open scoped Topology RealInnerProductSpace

namespace Canon.Flyping

private abbrev Space := EuclideanSpace ℝ (Fin 3)

namespace IsTwistLift

variable {n : ℕ} {z z' : ℕ → ℝ} {f : ℝ → ℝ}

/-- Between the last time of the period before and the first, a lift is inside one turn. -/
theorem mem_Ioo_before (hf : IsTwistLift n z f)
    (hmono : ∀ i < n, z i < z (i + 1)) {x : ℝ} (hx : x ∈ Ioo (z n - 1) (z 0)) :
    f x ∈ Ioo (-(2 * π)) 0 := by
  have hle : ∀ a b, a ≤ b → b ≤ n → z a ≤ z b := fun a b hab hb => by
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b _ ih => exact (ih (by omega)).trans (hmono b (by omega)).le
  have hper := add_intCast_of_add_one hf.add_one
  have hne : ∀ y ∈ Ioo (z n - 1) (z 0), ∀ m : ℤ, f y ≠ 2 * π * m := fun y hy m e => by
    have h1 : f (Int.fract y) = 2 * π * ((m - (n + 1) * ⌊y⌋ : ℤ) : ℝ) := by
      have := hper (Int.fract y) ⌊y⌋
      rw [Int.fract_add_floor, e] at this
      push_cast
      linarith
    obtain ⟨i, hi, ei⟩ := hf.whole _ ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩ _ h1
    have hy' : y = z i + ⌊y⌋ := by rw [← ei, Int.fract_add_floor]
    have h2 : (⌊y⌋ : ℝ) < 0 := by linarith [hy.2, hle 0 i i.zero_le hi]
    have h3 : (-1 : ℝ) < ⌊y⌋ := by linarith [hy.1, hle i n hi le_rfl]
    have h2' : ⌊y⌋ < 0 := by exact_mod_cast h2
    have h3' : -1 < ⌊y⌋ := by exact_mod_cast h3
    omega
  have hlo : f (z n - 1) = -(2 * π) := by
    have := hper (z n) (-1)
    push_cast at this
    rw [sub_eq_add_neg, this, hf.value n le_rfl]
    ring
  have hhi : f (z 0) = 0 := by simpa using hf.value 0 n.zero_le
  constructor
  · by_contra hle'
    have hlt : f x < -(2 * π) := (not_lt.1 hle').lt_of_ne fun e => hne x hx (-1) (by
      rw [e]; push_cast; ring)
    obtain ⟨y, hy, e⟩ := intermediate_value_Ioo hx.2.le hf.continuous.continuousOn
      ⟨hlt, show -(2 * π) < f (z 0) by rw [hhi]; linarith [pi_pos]⟩
    exact hne y ⟨hx.1.trans hy.1, hy.2⟩ (-1) (by rw [e]; push_cast; ring)
  · by_contra hle'
    have hlt : 0 < f x := (not_lt.1 hle').lt_of_ne fun e => hne x hx 0 (by rw [← e]; simp)
    obtain ⟨y, hy, e⟩ := intermediate_value_Ioo hx.1.le hf.continuous.continuousOn
      ⟨show f (z n - 1) < 0 by rw [hlo]; linarith [pi_pos], hlt⟩
    exact hne y ⟨hy.1, hy.2.trans hx.2⟩ 0 (by rw [e]; simp)

/-- A lift read through a change of parameter is a lift for the times that it sends to the old
ones. -/
theorem comp (hf : IsTwistLift n z f)
    (hmono : ∀ i < n, z i < z (i + 1)) (hz' : ∀ i ≤ n, z' i ∈ Ioo (0 : ℝ) 1) {χ : ℝ → ℝ}
    (hχ : Continuous χ) (hχm : StrictMono χ) (hχp : ∀ x, χ (x + 1) = χ x + 1)
    (hval : ∀ i ≤ n, χ (z' i) = z i) : IsTwistLift n z' (f ∘ χ) where
  continuous := hf.continuous.comp hχ
  add_one x := by simp [hχp x, hf.add_one]
  start := by
    refine hf.mem_Ioo_before hmono ⟨?_, ?_⟩
    · have := hχm (show z' n - 1 < 0 by linarith [(hz' n le_rfl).2])
      have h1 := hχp (z' n - 1)
      rw [sub_add_cancel, hval n le_rfl] at h1
      linarith
    · rw [← hval 0 n.zero_le]
      exact hχm (hz' 0 n.zero_le).1
  value i hi := by simp [hval i hi, hf.value i hi]
  whole x hx k hk := by
    have hf' := add_intCast_of_add_one hf.add_one
    have hχ' : ∀ (y : ℝ) (N : ℤ), χ (y + N) = χ y + N := fun y N => by
      simpa using add_intCast_of_add_one hχp y N
    have h1 : f (Int.fract (χ x)) = 2 * π * ((k - (n + 1) * ⌊χ x⌋ : ℤ) : ℝ) := by
      have := hf' (Int.fract (χ x)) ⌊χ x⌋
      rw [Int.fract_add_floor, show f (χ x) = 2 * π * k from hk] at this
      push_cast
      linarith
    obtain ⟨i, hi, ei⟩ := hf.whole _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ _ h1
    have hxz : x = z' i + ⌊χ x⌋ :=
      hχm.injective (by rw [hχ', hval i hi, ← ei, Int.fract_add_floor])
    refine ⟨i, hi, ?_⟩
    have h2 : (⌊χ x⌋ : ℝ) < 1 := by linarith [hx.2, (hz' i hi).1]
    have h3 : (-1 : ℝ) < ⌊χ x⌋ := by linarith [hx.1, (hz' i hi).2]
    have h2' : ⌊χ x⌋ < 1 := by exact_mod_cast h2
    have h3' : -1 < ⌊χ x⌋ := by exact_mod_cast h3
    rw [hxz, show ⌊χ x⌋ = 0 by omega]
    simp

end IsTwistLift

variable {Q v : ℝ → Space} {c r : ℝ}

/-- All short shifts at right angles to the direction of a fixed curve miss it, at every angle. -/
theorem exists_forall_ne_angle (hQ : Continuous Q) (hQp : Periodic Q 1)
    (hinj : ∀ s t, Q s = Q t → ∃ k : ℤ, t = s + k) (hc : 0 < c) (hr : 0 < r)
    (hdir : ∀ s t, |t - s| < r → c * |t - s| ≤ |⟪v s, Q t - Q s⟫|) (hv : Continuous v)
    (hvp : Periodic v 1) (hv1 : ∀ t, ‖v t‖ = 1) (hsh : ∀ t, 0 < v t 0 ^ 2 + v t 1 ^ 2) :
    ∃ s₁ > (0 : ℝ), ∀ s ∈ Ioc 0 s₁, ∀ a b φ,
      Q a ≠ Q b + s • angleField (levelNormal (v b)) (v b) φ := by
  obtain ⟨s₁, hs₁, h⟩ := exists_forall_ne_of_directed (H := fun _ => Q) (v := fun _ => v)
    (w := fun u t => angleField (levelNormal (v t)) (v t) (2 * π * u))
    (hQ.comp continuous_snd) (fun _ => hQp) (fun _ _ => hinj) hc hr (fun _ _ => hdir)
    (continuous_angleField ((continuous_levelNormal hv hsh).comp continuous_snd)
      (hv.comp continuous_snd) (continuous_const.mul continuous_fst))
    (fun u t => by simp [hvp t])
    (fun u _ t => inner_angleField (inner_levelNormal _) _)
    (fun u _ t e => by
      have := norm_angleField (hv1 t) (norm_levelNormal (hsh t)) (inner_levelNormal _) (2 * π * u)
      simp [e] at this)
  refine ⟨s₁, hs₁, fun s hs a b φ e => ?_⟩
  refine h s hs (Int.fract (φ / (2 * π))) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ a b ?_
  rw [show 2 * π * Int.fract (φ / (2 * π)) = φ - ⌊φ / (2 * π)⌋ * (2 * π) by
    simp only [Int.fract]; field_simp]
  simpa [angleField, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi] using e

/-- **The angles of a germ from carried ones.** Along a curve `Q` read through `χ`, with a frame
`n`, an angle `β` and a twist `ρ`, suppose that a short shift along `β` links the curve as often
as one along a wanted angle `F`, `K` being the linking number at the level normal. Then `β` and
`ρ` move linearly, the times of the twist fixed, to angles that point along `F` and along `F`
less the wanted twist `T`. -/
theorem exists_angle_family (hQ : Continuous Q) (hQp : Periodic Q 1)
    (hinj : ∀ s t, Q s = Q t → ∃ k : ℤ, t = s + k) (hc : 0 < c) (hr : 0 < r)
    (hdir : ∀ s t, |t - s| < r → c * |t - s| ≤ |⟪v s, Q t - Q s⟫|) (hv : Continuous v)
    (hvp : Periodic v 1) (hv1 : ∀ t, ‖v t‖ = 1) (hsh : ∀ t, 0 < v t 0 ^ 2 + v t 1 ^ 2) {K : ℤ}
    (hlink : ∀ (θ : ℝ → ℝ) (k : ℤ), Continuous θ → (∀ t, θ (t + 1) = θ t + 2 * π * k) →
      ∀ᶠ s in 𝓝[>] (0 : ℝ),
        loopLinking Q (fun t => Q t + s • angleField (levelNormal (v t)) (v t) (θ t)) = K + k)
    {m : ℕ} {z : ℕ → ℝ} {T : ℝ → ℝ} (hT : IsTwistLift m z T) (hz : ∀ i < m, z i < z (i + 1))
    {F : ℝ → ℝ} (hF : Continuous F) {kF : ℤ} (hFp : ∀ x, F (x + 1) = F x + 2 * π * kF)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχm : StrictMono χ)
    (hχp : ∀ x, χ (x + 1) = χ x + 1) {z' : ℕ → ℝ}
    (hz' : ∀ i ≤ m, z' i ∈ Ioo (0 : ℝ) 1)
    (hz'm : ∀ i < m, z' i < z' (i + 1))
    (hval : ∀ i ≤ m, χ (z' i) = z i)
    {n : ℝ → Space} (hn : Continuous n) (hnp : Periodic n 1) (hn1 : ∀ t, ‖n t‖ = 1)
    (hnv : ∀ t, ⟪v (χ t), n t⟫ = 0) {β ρ : ℝ → ℝ} (hβ : Continuous β) {k : ℤ}
    (hβp : ∀ t, β (t + 1) = β t + 2 * π * k) (hρ : IsTwistLift m z' ρ)
    (hlk : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      loopLinking (Q ∘ χ) (fun t => Q (χ t) + s • angleField (n t) (v (χ t)) (β t)) =
        K + kF) :
    ∃ B R : ℝ → ℝ → ℝ, Continuous (uncurry B) ∧ Continuous (uncurry R) ∧
      (∀ u t, B u (t + 1) = B u t + 2 * π * k) ∧ (∀ u, IsTwistLift m z' (R u)) ∧
      B 0 = β ∧ R 0 = ρ ∧
      ∀ t, angleField (n t) (v (χ t)) (B 1 t) =
          angleField (levelNormal (v (χ t))) (v (χ t)) (F (χ t)) ∧
        angleField (n t) (v (χ t)) (B 1 t - R 1 t) =
          angleField (levelNormal (v (χ t))) (v (χ t)) (F (χ t) - T (χ t)) := by
  set vχ : ℝ → Space := fun t => v (χ t)
  have hlev : Continuous fun t => levelNormal (vχ t) :=
    (continuous_levelNormal hv hsh).comp hχ
  obtain ⟨φ, j, hφ, hφp, hφe⟩ := exists_angleField_lift (v := vχ) (n := n)
    (m := fun t => levelNormal (vχ t)) (hv.comp hχ) hn hlev
    (fun t => by simp [vχ, hχp t, hvp (χ t)]) hnp
    (fun t => by simp [vχ, hχp t, hvp (χ t)]) (fun t => hv1 _) hn1
    (fun t => norm_levelNormal (hsh _)) hnv fun t => inner_levelNormal _
  have hcomb : ∀ t a, angleField (n t) (vχ t) a =
      angleField (levelNormal (vχ t)) (vχ t) (φ t + a) := fun t a => by
    rw [hφe t, angleField_angleField (hv1 _) (inner_levelNormal _)]
  obtain ⟨s₁, hs₁, hmiss⟩ := exists_forall_ne_angle hQ hQp hinj hc hr hdir hv hvp hv1 hsh
  -- the turns of the carried angle
  let θ : ℝ → ℝ := fun t => φ t + β t
  have hθp : ∀ t, θ (t + 1) = θ t + 2 * π * ((j + k : ℤ) : ℝ) := fun t => by
    simp only [θ, hφp, hβp]; push_cast; ring
  have hjk : j + k = kF := by
    obtain ⟨s, ⟨hs, hlks⟩, hsI⟩ := (((hlink θ _ (hφ.add hβ) hθp).and hlk).and
      (Ioc_mem_nhdsGT hs₁)).exists
    let σ : ℝ → ℝ → ℝ := fun u t => (1 - u) * χ t + u * t
    let Δ : ℝ → ℝ → Space := fun u t =>
      Q (σ u t) + s • angleField (levelNormal (v (σ u t))) (v (σ u t)) (θ t)
    have hσc : Continuous (uncurry σ) :=
      ((continuous_const.sub continuous_fst).mul (hχ.comp continuous_snd)).add
        (continuous_fst.mul continuous_snd)
    have hσp : ∀ u t, σ u (t + 1) = σ u t + 1 := fun u t => by simp only [σ, hχp]; ring
    have e := loopLinking_eq_of_homotopy (Γ := fun u t => Q (σ u t)) (Δ := Δ) (hQ.comp hσc)
      ((hQ.comp hσc).add ((continuous_angleField ((continuous_levelNormal hv hsh).comp hσc)
        (hv.comp hσc) ((hφ.add hβ).comp continuous_snd)).const_smul s))
      (fun u t => by simp only [hσp, hQp (σ u t)])
      (fun u t => by
        simp only [Δ, hσp, hQp (σ u t), hvp (σ u t), hθp, angleField]
        simp only [mul_comm (2 * π), cos_add_int_mul_two_pi, sin_add_int_mul_two_pi])
      (fun u _ a b => hmiss s hsI _ _ _)
    simp only [Δ, σ, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at e
    have hl : (fun t => Q (χ t) + s • angleField (n t) (v (χ t)) (β t)) =
        fun t => Q (χ t) + s • angleField (levelNormal (v (χ t))) (v (χ t)) (θ t) :=
      funext fun t => by rw [show angleField (n t) (v (χ t)) (β t) = _ from hcomb t (β t)]
    rw [hl, show (Q ∘ χ) = fun t => Q (χ t) from rfl, e, hs] at hlks
    linarith
  -- the end of the motion
  let β₁ : ℝ → ℝ := fun t => F (χ t) - φ t
  have hβ₁ : ∀ t, β₁ (t + 1) = β₁ t + 2 * π * k := fun t => by
    have : (j : ℝ) + k = kF := by exact_mod_cast hjk
    simp only [β₁, hχp, hFp, hφp]
    linear_combination (-2 * π) * this
  have hρ₁ := hT.comp (z' := z') hz hz' hχ hχm hχp hval
  let a : ℝ → ℝ := fun u => min 1 (max 0 u)
  have hac : Continuous a := continuous_const.min (continuous_const.max continuous_id)
  refine ⟨fun u t => (1 - a u) * β t + a u * β₁ t,
    fun u t => (1 - a u) * ρ t + a u * T (χ t),
    (((continuous_const (y := (1 : ℝ))).sub (hac.comp continuous_fst)).mul
      (hβ.comp continuous_snd)).add
      ((hac.comp continuous_fst).mul (((hF.comp hχ).sub hφ).comp continuous_snd)),
    (((continuous_const (y := (1 : ℝ))).sub (hac.comp continuous_fst)).mul
      (hρ.continuous.comp continuous_snd)).add
      ((hac.comp continuous_fst).mul (hρ₁.continuous.comp continuous_snd)),
    fun u t => ?_, fun u => ?_, ?_, ?_, fun t => ⟨?_, ?_⟩⟩
  · simp only [hβp, hβ₁]; ring
  · exact hρ.combination hρ₁ hz' hz'm ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  · funext t; simp [a]
  · funext t; simp [a]
  · have ha : a 1 = 1 := by simp [a]
    simp only [ha, sub_self, zero_mul, one_mul, zero_add]
    rw [show angleField (n t) (v (χ t)) (β₁ t) = _ from hcomb t (β₁ t)]
    simp only [β₁, add_sub_cancel, vχ]
  · have ha : a 1 = 1 := by simp [a]
    simp only [ha, sub_self, zero_mul, one_mul, zero_add]
    rw [show angleField (n t) (v (χ t)) (β₁ t - T (χ t)) = _ from hcomb t _]
    simp only [β₁, vχ]
    congr 1
    ring

end Canon.Flyping
