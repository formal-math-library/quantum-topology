/-
The solutions near spliced broken ones lie on the half-line of glued solutions.
-/
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Topology.Order.IntermediateValue

/-!
# The image of a half-line of solutions

Let a half-line of solutions, or of points that are read as paths, be near the spliced paths and the phase grow with the length along
them.  Then a solution near a long spliced path has, by the intermediate value theorem, the phase
of a point of the half-line with a nearby length; if near points with the same phase it is only
these points, it lies on the half-line.  If also the corrections move the phase slowly, the
half-line is injective at short distances.

* `FarTopology.InstantonClosed.eventually_mem_image_of_phase`: surjectivity near the broken
  solution.
* `FarTopology.InstantonClosed.exists_ne_of_phase`: injectivity at short distances.
-/

open Set Filter Topology

noncomputable section

namespace FarTopology.InstantonClosed

variable {Z V : Type*} [TopologicalSpace Z] [NormedAddCommGroup V] {X : Set C(Z, V)}
  {E : ℝ → X} {P : ℝ → C(Z, V)} {ℓ : ℝ → C(Z, V) → ℝ} {T₀ ε₀ η₀ k L : ℝ}

/-- **The half-line contains the solutions near long spliced paths.**  The phases are `ℓ` and
the points are read as paths by `v`. -/
theorem eventually_mem_image_of_phase {Y : Type*} (v : Y → C(Z, V)) {E : ℝ → Y} (hε₀ : 0 < ε₀) (hη₀ : 0 < η₀) (hk : 0 < k) (hL : 0 ≤ L)
    (hℓ : ∀ T F G (ε : ℝ), (∀ z, ‖F z - G z‖ ≤ ε) → |ℓ T F - ℓ T G| ≤ L * ε)
    (hℓc : ∀ F, ContinuousOn (fun T => ℓ T (v F)) (Ici T₀))
    (hℓE : ContinuousOn (fun T => ℓ T (v (E T))) (Ici T₀))
    (hEP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ z, ‖v (E T) z - P T z‖ ≤ ε)
    (hP : ∀ᶠ T in atTop, ∀ Δ ∈ Icc (-η₀) η₀, ∀ z, ‖P (T + Δ) z - P T z‖ ≤ L * |Δ|)
    (hmove : ∀ᶠ T in atTop, ∀ Δ ∈ Icc (-η₀) η₀, k * Δ ^ 2 ≤ Δ * (ℓ T (P (T + Δ)) - ℓ T (P T)))
    (F : ℕ → Y) (S : ℕ → ℝ) (hS : Tendsto S atTop atTop)
    (hF : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, ‖v (F n) z - P (S n) z‖ ≤ ε)
    (huniq : ∀ᶠ n in atTop, ∀ R, T₀ ≤ R → |R - S n| ≤ η₀ →
      (∀ z, ‖v (F n) z - v (E R) z‖ ≤ ε₀) → ℓ R (v (F n)) = ℓ R (v (E R)) → F n = E R) (T : ℝ) :
    ∀ᶠ n in atTop, F n ∈ E '' Ioi T := by
  set η := min η₀ (ε₀ / (3 * (L + 1))) with hηdef
  have hη : 0 < η := lt_min hη₀ (by positivity)
  have hηη : η ≤ η₀ := min_le_left _ _
  have hLη : L * η ≤ ε₀ / 3 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hL).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set ε := min (ε₀ / 3) (k * η / (4 * (L + 1))) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hLε : 2 * (L * ε) ≤ k * η := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (ε₀ / 3) (k * η / (4 * (L + 1)))) hL
    rw [mul_div_assoc', le_div_iff₀ (by positivity)] at h
    nlinarith [mul_pos hk hη, hεdef]
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 ((hEP ε hε).and (hP.and hmove))
  filter_upwards [hF ε hε, hS.eventually (eventually_ge_atTop (max (max T₀ T₁) T + η + 1)), huniq]
    with n hn hSn hu
  have hbig : ∀ R ∈ Icc (S n - η) (S n + η), T₀ ≤ R ∧ T₁ ≤ R ∧ T < R := fun R hR => by
    have := le_max_left (max T₀ T₁) T
    have := le_max_right (max T₀ T₁) T
    have := le_max_left T₀ T₁
    have := le_max_right T₀ T₁
    refine ⟨?_, ?_, ?_⟩ <;> linarith [hR.1]
  -- the phase of the solution less that of the half-line changes sign
  have hval : ∀ R ∈ Icc (S n - η) (S n + η),
      |ℓ R (v (F n)) - ℓ R (v (E R)) - (ℓ R (P (S n)) - ℓ R (P R))| ≤ k * η := fun R hR => by
    have h1 := hℓ R _ _ ε hn
    have h2 := hℓ R _ _ ε ((hT₁ R (hbig R hR).2.1).1)
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  have hlo : S n - η ∈ Icc (S n - η) (S n + η) := ⟨le_rfl, by linarith⟩
  have hhi : S n + η ∈ Icc (S n - η) (S n + η) := ⟨by linarith, le_rfl⟩
  have h1 : 0 ≤ ℓ (S n - η) (v (F n)) - ℓ (S n - η) (v (E (S n - η))) := by
    have hm := (hT₁ _ (hbig _ hlo).2.1).2.2 η ⟨by linarith, hηη⟩
    rw [sub_add_cancel] at hm
    have hm' : k * η ≤ ℓ (S n - η) (P (S n)) - ℓ (S n - η) (P (S n - η)) :=
      le_of_mul_le_mul_left (by linarith) hη
    linarith [(abs_le.1 (hval _ hlo)).1]
  have h2 : ℓ (S n + η) (v (F n)) - ℓ (S n + η) (v (E (S n + η))) ≤ 0 := by
    have hm := (hT₁ _ (hbig _ hhi).2.1).2.2 (-η) ⟨by linarith, by linarith⟩
    rw [add_neg_cancel_right] at hm
    have hm' : k * η ≤ -(ℓ (S n + η) (P (S n)) - ℓ (S n + η) (P (S n + η))) :=
      le_of_mul_le_mul_left (by linarith) hη
    linarith [(abs_le.1 (hval _ hhi)).2]
  obtain ⟨R, hR, hR0⟩ := intermediate_value_Icc' (by linarith)
    (((hℓc (F n)).sub hℓE).mono fun R hR => (hbig R hR).1) ⟨h2, h1⟩
  refine ⟨R, (hbig R hR).2.2, (hu R (hbig R hR).1 (abs_le.2 ⟨by linarith [hR.1],
    by linarith [hR.2]⟩) (fun z => ?_) (sub_eq_zero.1 hR0)).symm⟩
  have e1 := (hT₁ R (hbig R hR).2.1).1 z
  have e2 : ‖P (S n) z - P R z‖ ≤ L * η := by
    have hΔ : |S n - R| ≤ η := by
      rw [abs_le]
      constructor <;> linarith [hR.1, hR.2]
    have h := (hT₁ R (hbig R hR).2.1).2.1 (S n - R)
      ⟨by linarith [(abs_le.1 hΔ).1], by linarith [(abs_le.1 hΔ).2]⟩ z
    rw [add_sub_cancel] at h
    exact h.trans (mul_le_mul_of_nonneg_left hΔ hL)
  have e3 := hn z
  have hε3 : ε ≤ ε₀ / 3 := min_le_left _ _
  have hsum := norm_add₃_le (a := v (F n) z - P (S n) z) (b := P (S n) z - P R z)
    (c := P R z - v (E R) z)
  rw [sub_add_sub_cancel, sub_add_sub_cancel, norm_sub_rev (P R z)] at hsum
  linarith

/-- **Short distances.**  If far out the phase grows along the spliced paths and the differences
of the half-line from them move it slowly, nearby lengths give different points. -/
theorem exists_ne_of_phase (hk : 0 < k) (hη₀ : 0 < η₀)
    (hmove : ∀ᶠ T in atTop, ∀ Δ ∈ Icc (-η₀) η₀, k * Δ ^ 2 ≤ Δ * (ℓ T (P (T + Δ)) - ℓ T (P T)))
    (hcorr : ∀ᶠ T in atTop, ∀ Δ ∈ Icc 0 η₀,
      |ℓ T (E (T + Δ)).1 - ℓ T (P (T + Δ)) - (ℓ T (E T).1 - ℓ T (P T))| ≤ k / 2 * Δ) :
    ∃ T₁, ∀ T, T₁ ≤ T → ∀ T', T < T' → T' ≤ T + η₀ → E T ≠ E T' := by
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hmove.and hcorr)
  refine ⟨T₁, fun T hT T' hlt hle heq => ?_⟩
  obtain ⟨hm, hc⟩ := hT₁ T hT
  have hΔ : T' - T ∈ Icc 0 η₀ := ⟨by linarith, by linarith⟩
  have hc' := hc _ hΔ
  have hm' := hm (T' - T) ⟨by linarith [hΔ.1], hΔ.2⟩
  rw [add_sub_cancel] at hc' hm'
  rw [← heq] at hc'
  have h : k * (T' - T) ≤ ℓ T (P T') - ℓ T (P T) :=
    le_of_mul_le_mul_left (by linarith) (sub_pos.2 hlt)
  nlinarith [(abs_le.1 hc').2, (abs_le.1 hc').1, mul_pos hk (sub_pos.2 hlt)]

end FarTopology.InstantonClosed

end
