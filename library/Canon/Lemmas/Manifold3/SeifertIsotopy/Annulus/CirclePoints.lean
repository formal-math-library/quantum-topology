/-
Homeomorphisms of the circle with two given values.
-/
import Canon.Lemmas.Port.Topology.CircleInjective
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.UnitInterval

/-!
# Two points of the circle

Any two distinct points of the circle are carried to `1` and `exp π` by a homeomorphism of the
circle: turn the first to `1`, then change the speed on each of the two arcs.

## Main results

* `Manifold3.SeifertIsotopy.exists_homeomorph_circle_apply`
-/

noncomputable section

open Set Function Topology Real
open scoped unitInterval

namespace Manifold3.SeifertIsotopy

open Port

/-- A homeomorphism of the circle with given values at two distinct points, `1` and `-1`. -/
theorem exists_homeomorph_circle_apply {u v : Circle} (huv : u ≠ v) :
    ∃ ρ : Circle ≃ₜ Circle, ρ u = 1 ∧ ρ v = Circle.exp π := by
  classical
  have hπ := Real.pi_pos
  suffices key : ∀ b : ℝ, 0 < b → b < 1 →
      ∃ ρ : Circle ≃ₜ Circle, ρ 1 = 1 ∧ ρ (Circle.exp (2 * π * b)) = Circle.exp π by
    obtain ⟨β, hβ, hβv⟩ : ∃ β : ℝ, 0 ≤ β ∧ β < 2 * π ∧ Circle.exp β = v / u := by
      obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos
        (Complex.arg ((v / u : Circle) : ℂ)) 0
      rw [zero_add, zsmul_eq_mul] at hk
      refine ⟨_, hk.1, hk.2, ?_⟩
      rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
      exact Circle.exp_arg _
    obtain ⟨hβ2, hβv⟩ := hβv
    have hβ0 : 0 < β := hβ.lt_of_ne fun h0 => huv (by
      rw [← h0, Circle.exp_zero, eq_comm, div_eq_one] at hβv
      exact hβv.symm)
    obtain ⟨ρ, h1, h2⟩ := key (β / (2 * π)) (by positivity)
      ((div_lt_one (by positivity)).2 hβ2)
    refine ⟨(Homeomorph.mulRight u⁻¹).trans ρ, by simp [h1], ?_⟩
    rw [mul_div_cancel₀ _ (by positivity), hβv, div_eq_mul_inv] at h2
    exact h2
  intro b hb0 hb1
  have hb1' : 0 < 1 - b := sub_pos.2 hb1
  let F : ℝ → ℝ := fun x => min (x / (2 * b)) (1 / 2) + max (x - b) 0 / (2 * (1 - b))
  have hlo : ∀ x ≤ b, F x = x / (2 * b) := fun x hx => by
    simp only [F]
    rw [max_eq_right (by linarith), zero_div, add_zero,
      min_eq_left (by rw [div_le_iff₀ (by positivity)]; linarith)]
  have hhi : ∀ x, b ≤ x → F x = 1 / 2 + (x - b) / (2 * (1 - b)) := fun x hx => by
    simp only [F]
    rw [max_eq_left (by linarith),
      min_eq_right (by rw [le_div_iff₀ (by positivity)]; linarith)]
  have hm : StrictMono F := by
    refine StrictMonoOn.Iic_union_Ici (a := b) (fun x hx y hy hxy => ?_) fun x hx y hy hxy => ?_
    · rw [hlo x hx, hlo y hy]
      exact div_lt_div_of_pos_right hxy (by positivity)
    · rw [hhi x hx, hhi y hy]
      linarith [div_lt_div_of_pos_right (show x - b < y - b by linarith)
        (show 0 < 2 * (1 - b) by positivity)]
  have hF0 : F 0 = 0 := by rw [hlo 0 hb0.le, zero_div]
  have hF1 : F 1 = 1 := by
    rw [hhi 1 hb1.le]
    field_simp
    ring
  let q : I → Circle := fun x => Circle.exp (2 * π * x)
  have hqc : Continuous q := by fun_prop
  have hqs : Surjective q := fun z => by
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos (Complex.arg (z : ℂ)) 0
    rw [zero_add, zsmul_eq_mul] at hk
    refine ⟨⟨(Complex.arg (z : ℂ) + k * (2 * π)) / (2 * π), div_nonneg hk.1 (by positivity),
      (div_le_one (by positivity)).2 hk.2.le⟩, ?_⟩
    show Circle.exp _ = z
    rw [mul_div_cancel₀ _ (by positivity), Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    exact Circle.exp_arg z
  have hqi : ∀ x y : I, q x = q y ↔ x = y ∨ x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 := fun x y => by
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
      have hm' : (x : ℝ) = y + m := by
        refine mul_left_cancel₀ (show 2 * π ≠ 0 by positivity) ?_
        rw [hm]
        ring
      have h1 : -1 ≤ m ∧ m ≤ 1 := by
        have h1 : (-1 : ℝ) ≤ m ∧ (m : ℝ) ≤ 1 :=
          ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩
        exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
      rcases (show m = -1 ∨ m = 0 ∨ m = 1 by omega) with rfl | rfl | rfl <;> push_cast at hm'
      · exact Or.inr (Or.inl ⟨Subtype.ext (by show (x : ℝ) = 0; linarith [x.2.1, y.2.2]),
          Subtype.ext (by show (y : ℝ) = 1; linarith [x.2.1, y.2.2])⟩)
      · exact Or.inl (Subtype.ext (by linarith))
      · exact Or.inr (Or.inr ⟨Subtype.ext (by show (x : ℝ) = 1; linarith [x.2.2, y.2.1]),
          Subtype.ext (by show (y : ℝ) = 0; linarith [x.2.2, y.2.1])⟩)
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [q]
  let FI : I → I := fun x =>
    ⟨F x, hF0 ▸ hm.monotone x.2.1, hF1 ▸ hm.monotone x.2.2⟩
  have hFI : Continuous FI := by fun_prop
  let ρ₀ : Circle → Circle := fun z => q (FI (hqs z).choose)
  have hρ : ∀ x, ρ₀ (q x) = q (FI x) := fun x => by
    refine (hqi _ _).2 ?_
    rcases (hqi _ _).1 (hqs (q x)).choose_spec with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl (congrArg FI h)
    · exact Or.inr (Or.inl ⟨by rw [h]; exact Subtype.ext hF0, by rw [h']; exact Subtype.ext hF1⟩)
    · exact Or.inr (Or.inr ⟨by rw [h]; exact Subtype.ext hF1, by rw [h']; exact Subtype.ext hF0⟩)
  have hρc : Continuous ρ₀ := (hqc.isClosedMap.isQuotientMap hqc hqs).continuous_iff.2
    ((hqc.comp hFI).congr fun x => (hρ x).symm)
  have hρi : Injective ρ₀ := fun z z' h => by
    obtain ⟨x, rfl⟩ := hqs z
    obtain ⟨y, rfl⟩ := hqs z'
    rw [hρ, hρ, hqi] at h
    refine (hqi x y).2 ?_
    have hFe : ∀ x e : I, FI e = e → FI x = e → x = e := fun x e he hx =>
      Subtype.ext (hm.injective (congrArg Subtype.val (hx.trans he.symm)))
    have h0 : FI 0 = 0 := Subtype.ext hF0
    have h1 : FI 1 = 1 := Subtype.ext hF1
    rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl (Subtype.ext (hm.injective (congrArg Subtype.val h)))
    · exact Or.inr (Or.inl ⟨hFe _ _ h0 h, hFe _ _ h1 h'⟩)
    · exact Or.inr (Or.inr ⟨hFe _ _ h1 h, hFe _ _ h0 h'⟩)
  refine ⟨hρc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ρ₀
    ⟨hρi, surjective_of_injective_circle hρc hρi⟩), ?_, ?_⟩
  · show ρ₀ 1 = 1
    rw [show (1 : Circle) = q 0 by simp [q], hρ]
    exact congrArg q (Subtype.ext hF0)
  · show ρ₀ _ = _
    rw [show Circle.exp (2 * π * b) = q ⟨b, hb0.le, hb1.le⟩ from rfl, hρ]
    show Circle.exp (2 * π * F b) = _
    rw [hlo b le_rfl]
    congr 1
    field_simp

end Manifold3.SeifertIsotopy

end
