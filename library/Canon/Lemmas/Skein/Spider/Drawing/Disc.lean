/-
The closed half plane as the closed disc less a point of the rim.
-/
import Canon.Lemmas.Jacobi.AttachingPoints
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# The half plane and the disc

The closed lower half plane is carried onto the closed disc less a point of the rim.  The ends of a
drawn web, the points `0, …, n - 1` of the real line, go to the `n`-th roots of unity, in the
counter-clockwise order.

## Main results

* `Skein.WebDrawing.exists_discMap`
-/

open Set Metric Complex

namespace Skein.WebDrawing

/-- The Cayley transform: the closed upper half plane goes to the closed disc less the point `1`. -/
noncomputable def cayley : OpenPartialHomeomorph ℂ ℂ where
  toFun w := (w - I) / (w + I)
  invFun u := I * (1 + u) / (1 - u)
  source := {w | w + I ≠ 0}
  target := {u | 1 - u ≠ 0}
  map_source' w hw := by
    rw [mem_ofPred_eq] at hw ⊢
    rw [one_sub_div hw]
    exact div_ne_zero (by simp) hw
  map_target' u hu := by
    rw [mem_ofPred_eq] at hu ⊢
    rw [div_add' _ _ _ hu]
    exact div_ne_zero (by ring_nf; simp) hu
  left_inv' w hw := by
    rw [mem_ofPred_eq] at hw
    rw [one_sub_div hw, one_add_div hw, mul_div_assoc', div_div_div_cancel_right₀ hw,
      div_eq_iff (by simp)]
    ring
  right_inv' u hu := by
    rw [mem_ofPred_eq] at hu
    rw [div_sub' hu, div_add' _ _ _ hu, div_div_div_cancel_right₀ hu,
      div_eq_iff (by ring_nf; simp)]
    ring
  open_source := isOpen_ne_fun (by fun_prop) (by fun_prop)
  open_target := isOpen_ne_fun (by fun_prop) (by fun_prop)
  continuousOn_toFun := ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => hw
  continuousOn_invFun := ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => hw

/-- The Cayley transform and the real line. -/
theorem norm_cayley_le_iff {w : ℂ} (hw : w + I ≠ 0) :
    (‖cayley w‖ ≤ 1 ↔ 0 ≤ w.im) ∧ (‖cayley w‖ = 1 ↔ w.im = 0) := by
  have h : ‖w - I‖ ^ 2 = ‖w + I‖ ^ 2 - 4 * w.im := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp
    ring
  have h' : ‖cayley w‖ = ‖w - I‖ / ‖w + I‖ := norm_div _ _
  have hn : 0 < ‖w + I‖ := norm_pos_iff.2 hw
  rw [h', div_le_one hn, div_eq_one_iff_eq hn.ne', ← sq_le_sq₀ (norm_nonneg _) hn.le,
    ← sq_eq_sq₀ (norm_nonneg _) hn.le, h]
  constructor <;> constructor <;> intro h <;> linarith

/-- The Cayley transform of a point of the real line, by its angle. -/
theorem cayley_tan {α : ℝ} (h : Real.cos α ≠ 0) : cayley (Real.tan α : ℝ) = -exp (2 * α * I) := by
  have h₁ : (Real.tan α : ℂ) + I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have h₂ : (Real.cos α : ℂ) ≠ 0 := ofReal_ne_zero.2 h
  change ((Real.tan α : ℂ) - I) / (Real.tan α + I) = _
  rw [div_eq_iff h₁, show 2 * (α : ℂ) * I = α * I + α * I by ring, exp_add, exp_mul_I,
    Real.tan_eq_sin_div_cos]
  push_cast at h₂ ⊢
  have e : exp (α * I) * exp (-α * I) = 1 := by
    rw [← exp_add]
    simp
  rw [exp_mul_I, exp_mul_I, cos_neg, sin_neg] at e
  field_simp
  linear_combination I * (cos α + sin α * I) * e +
    (sin α + (cos α + sin α * I) ^ 2 * sin α) * I_sq

/-- The lower half plane is the closed disc less a point of the rim, so that the first `n` places
are the `n`-th roots of unity. -/
theorem exists_discMap (n : ℕ) : ∃ (φ : OpenPartialHomeomorph ℂ ℂ) (p : ℂ),
    {z | z.im ≤ 0} ⊆ φ.source ∧ ‖p‖ = 1 ∧ φ '' {z | z.im ≤ 0} = closedBall 0 1 \ {p} ∧
      (∀ z, z.im ≤ 0 → (‖φ z‖ = 1 ↔ z.im = 0)) ∧
        ∀ k < n, φ k = exp (2 * Real.pi * I * k / n) := by
  let α : ℕ → ℝ := fun k => Real.pi * (k + 1 / 2) / n - Real.pi / 2
  have hα : ∀ k < n, α k ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun k hk => by
    have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hk
    have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have h₁ : 0 < Real.pi * (k + 1 / 2) / n := by positivity
    have h₂ : Real.pi * (k + 1 / 2) / n < Real.pi := by
      rw [div_lt_iff₀ hn]
      exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos
    constructor <;> dsimp only [α] <;> linarith
  obtain ⟨g, hg⟩ : ∃ g : ℝ ≃o ℝ, ∀ k < n, Real.tan (α k) = g k := by
    have h := (Jacobi.TangleDiagram.pairwise_position_iff (l := List.range n)
      (p := fun k => (k : ℝ)) (q := fun k => Real.tan (α k))
      (List.pairwise_lt_range.imp fun h => by exact_mod_cast h)).1 ?_
    · simpa using h
    · refine List.pairwise_lt_range.imp_of_mem fun {k l} hk hl hkl => ?_
      rw [List.mem_range] at hk hl
      refine Real.tan_lt_tan_of_lt_of_lt_pi_div_two (hα k hk).1 (hα l hl).2 ?_
      have : (k : ℝ) < l := by exact_mod_cast hkl
      have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hk
      dsimp only [α]
      gcongr
  let e : ℂ ≃ₜ ℂ := (equivRealProdCLM.toHomeomorph.trans
    (g.toHomeomorph.prodCongr (Homeomorph.neg ℝ))).trans equivRealProdCLM.symm.toHomeomorph
  let a : ℂ := exp (-(Real.pi * I / n))
  have ha : ‖a‖ = 1 := by
    rw [show a = exp ((-(Real.pi / n) : ℝ) * I) by simp only [a]; push_cast; ring_nf]
    exact norm_exp_ofReal_mul_I _
  let φ := (e.transOpenPartialHomeomorph cayley).transHomeomorph
    (Homeomorph.mulLeft₀ a (exp_ne_zero _))
  have hφ : ∀ z, φ z = a * cayley (e z) := fun _ => rfl
  have he : ∀ z, (e z).im = -z.im := fun _ => rfl
  have hs : ∀ z, z.im ≤ 0 → e z + I ≠ 0 := fun z hz h => by
    have := congrArg Complex.im h
    rw [add_im, he, I_im, zero_im] at this
    linarith
  have hn : ∀ z, ‖φ z‖ = ‖cayley (e z)‖ := fun z => by rw [hφ, norm_mul, ha, one_mul]
  refine ⟨φ, a, fun z hz => hs z hz, ha, Subset.antisymm ?_ fun u hu => ?_, fun z hz => ?_,
    fun k hk => ?_⟩
  · rintro - ⟨z, hz, rfl⟩
    refine ⟨?_, fun h => ?_⟩
    · rw [mem_closedBall_zero_iff, hn, (norm_cayley_le_iff (hs z hz)).1, he]
      exact neg_nonneg.2 hz
    · have h₁ := cayley.map_source (x := e z) (hs z hz)
      rw [mem_singleton_iff, hφ, mul_eq_left₀ (exp_ne_zero _)] at h
      exact h₁ (by rw [h, sub_self])
  · have hu' : u ∈ φ.target := fun h => hu.2 (by
      have h : 1 - a⁻¹ * u = 0 := h
      rw [sub_eq_zero, eq_comm, inv_mul_eq_one₀ (exp_ne_zero _)] at h
      exact h.symm)
    have h₁ := φ.right_inv hu'
    refine ⟨φ.symm u, ?_, h₁⟩
    have h₂ := hn (φ.symm u)
    rw [h₁] at h₂
    have h₃ : 0 ≤ (e (φ.symm u)).im :=
      (norm_cayley_le_iff (φ.map_target hu')).1.1 (h₂ ▸ mem_closedBall_zero_iff.1 hu.1)
    rw [he] at h₃
    exact neg_nonneg.1 h₃
  · rw [hn, (norm_cayley_le_iff (hs z hz)).2, he, neg_eq_zero]
  · have h₁ : e k = (Real.tan (α k) : ℝ) := Complex.ext (hg k hk).symm neg_zero
    rw [hφ, h₁, cayley_tan (Real.cos_pos_of_mem_Ioo (hα k hk)).ne', ← neg_one_mul, ← exp_pi_mul_I,
      ← exp_add, ← exp_add]
    refine exp_eq_exp_iff_exists_int.2 ⟨0, ?_⟩
    simp only [α]
    push_cast
    ring

end Skein.WebDrawing
