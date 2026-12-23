/-
The coordinates of Seifert blocks with the fibre coordinate on the circle.
-/
import Canon.Lemmas.Manifold3.SeifertBlocks.Coordinates
import Canon.Lemmas.Manifold3.SeifertIsotopy.BlocksFibration

/-!
# Coordinates with the fibre coordinate on the circle

The coordinates over the plane without `0` and `1` depend on the fibre coordinate through its
point of the circle. Inside a cusp they are read in the open solid torus by the inverse of the
linear rule of the data, with integral powers of the two points of the circle.

## Main results

* `Manifold3.SeifertBlocks.circleChart_eq_iff`: when two points coincide.
* `Manifold3.SeifertBlocks.circleChart_cusp`: the coordinates inside a cusp.
-/

open Set Function Topology
open scoped Manifold ContDiff
open Jordan (dir)

noncomputable section

namespace Manifold3.SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b)

/-- The coordinates with the fibre coordinate on the circle. -/
def circleChart (e : Circle) (z : ℂ) : M :=
  B.chart (Complex.arg (e : ℂ), z)

variable (hβ : ∀ i, 0 < β i)

include hβ in
theorem circleChart_exp (φ : ℝ) {z : ℂ} (hz : z ∈ ({0, 1}ᶜ : Set ℂ)) :
    B.circleChart (Circle.exp φ) z = B.chart (φ, z) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp φ))
  exact (B.chart_eq_iff hβ _ _ hz hz).2 ⟨rfl, k, by linarith⟩

include hβ in
/-- Two points of the coordinates coincide when both coordinates do. -/
theorem circleChart_eq_iff {e e' : Circle} {z z' : ℂ} (hz : z ∈ ({0, 1}ᶜ : Set ℂ))
    (hz' : z' ∈ ({0, 1}ᶜ : Set ℂ)) :
    B.circleChart e z = B.circleChart e' z' ↔ e = e' ∧ z = z' := by
  rw [circleChart, circleChart, B.chart_eq_iff hβ _ _ hz hz', and_comm]
  refine and_congr_left fun _ => ⟨fun ⟨k, hk⟩ => ?_, fun h => ⟨0, by simp [h]⟩⟩
  rw [← Circle.exp_arg e, ← Circle.exp_arg e', Circle.exp_eq_exp]
  exact ⟨k, by linarith⟩

include hβ in
/-- The coordinates are continuous. -/
theorem continuousAt_circleChart {p : Circle × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) :
    ContinuousAt (fun q : Circle × ℂ => B.circleChart q.1 q.2) p := by
  have hopen : IsOpenQuotientMap (Prod.map Circle.exp (id : ℂ → ℂ)) :=
    IsOpenQuotientMap.prodMap
      ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
      IsOpenQuotientMap.id
  obtain ⟨⟨φ, z⟩, rfl⟩ := hopen.surjective p
  refine hopen.continuousAt_comp_iff.1 ((B.contMDiffAt_chart hβ (p := (φ, z)) hp).continuousAt.congr ?_)
  filter_upwards [((toFinite _).isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hp]
    with q hq
  exact (B.circleChart_exp hβ q.1 hq).symm

include hβ in
/-- A point of a core is outside the coordinates. -/
theorem openTorus_zero_ne_circleChart (i : Fin 3) (u e : Circle) {z : ℂ}
    (hz : z ∈ ({0, 1}ᶜ : Set ℂ)) : B.openTorus i (0, u) ≠ B.circleChart e z :=
  B.torus_zero_ne_chart hβ i _ _ hz

include hβ in
/-- The coordinates and the cores cover the manifold. -/
theorem exists_eq_circleChart_or_core (x : M) :
    (∃ e, ∃ z ∈ ({0, 1}ᶜ : Set ℂ), B.circleChart e z = x) ∨
      ∃ i u, B.openTorus i (0, u) = x := by
  rcases B.exists_eq_chart_or_core hβ x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
  · exact Or.inl ⟨_, z, hz, B.circleChart_exp hβ φ hz⟩
  · exact Or.inr ⟨i, _, B.openTorus_exp i 0 t⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- A small nonzero cusp coordinate is neither at `0` nor at `1`. -/
theorem cusp_mem {i : Fin 3} {ξ : ℂ} (h0 : ξ ≠ 0) (h1 : ‖ξ‖ ≤ 1) :
    cusp i ξ ∈ ({0, 1}ᶜ : Set ℂ) := by
  have h4 : ∀ y : ℂ, ‖y‖ = 4 → ξ ≠ y := fun y hy h => by rw [h, hy] at h1; norm_num at h1
  have h4' : ξ ≠ 4 := h4 4 (by simp)
  have h4'' : ξ ≠ -4 := h4 (-4) (by simp)
  fin_cases i <;> simp only [cusp, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
    mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  · exact ⟨div_ne_zero (by norm_num) h0, fun h => h4' ((div_eq_one_iff_eq h0).1 h).symm⟩
  · exact ⟨div_ne_zero h0 (by norm_num), fun h => h4' ((div_eq_one_iff_eq (by norm_num)).1 h)⟩
  · exact ⟨fun h => h4'' (by linear_combination 4 * h),
      fun h => h0 (by linear_combination 4 * h)⟩

include hβ in
/-- **The coordinates inside a cusp**, read in the open solid torus. -/
theorem circleChart_cusp (i : Fin 3) (e : Circle) {ξ : ℂ} (h0 : ξ ≠ 0) (h1 : ‖ξ‖ ≤ 1) :
    B.circleChart e (cusp i ξ) = B.openTorus i
      (((‖ξ‖ ^ (β i : ℝ)⁻¹ : ℝ) : ℂ) * ((e ^ b i * dir ξ ^ a i : Circle) : ℂ),
        e ^ (-β i) * dir ξ ^ (-α i)) := by
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective e
  obtain ⟨η, hη⟩ := Circle.exp_surjective (dir ξ)
  have hd : (α i : ℝ) * b i - β i * a i = 1 := by exact_mod_cast B.det i
  have hk : (0 : ℝ) < β i := by exact_mod_cast hβ i
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 h0
  have hu : Real.log ‖ξ‖ / (β i : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hn.le h1) hk.le
  have h := B.torus_eq_chart hβ i (-(β i : ℝ) * φ - α i * η) hu ((b i : ℝ) * φ + a i * η)
  have hφ : (α i : ℝ) * ((b i : ℝ) * φ + a i * η) + a i * (-(β i : ℝ) * φ - α i * η) = φ := by
    linear_combination φ * hd
  have hχ : (β i : ℝ) * ((b i : ℝ) * φ + a i * η) + b i * (-(β i : ℝ) * φ - α i * η) = -η := by
    linear_combination (-η) * hd
  have hξ : Complex.exp (((β i * (Real.log ‖ξ‖ / (β i : ℝ)) : ℝ) : ℂ) - ((-η : ℝ) : ℂ) * Complex.I)
      = ξ := by
    rw [mul_div_cancel₀ _ hk.ne', sub_eq_add_neg, ← neg_mul, ← Complex.ofReal_neg, neg_neg,
      Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hn, ← Circle.coe_exp, hη,
      Jordan.norm_mul_dir h0]
  rw [hφ, hχ, hξ] at h
  have hpow : ∀ k l : ℤ, Circle.exp ((k : ℝ) * φ + l * η) = Circle.exp φ ^ k * dir ξ ^ l := by
    intro k l
    rw [Circle.exp_add, ← hη, Circle.exp_intCast_mul, Circle.exp_intCast_mul]
  rw [B.circleChart_exp hβ φ (cusp_mem h0 h1), ← h, ← B.openTorus_exp, Complex.exp_add,
    ← Complex.ofReal_exp, ← Circle.coe_exp, hpow, Real.rpow_def_of_pos hn, ← div_eq_mul_inv,
    show -(β i : ℝ) * φ - α i * η = ((-β i : ℤ) : ℝ) * φ + ((-α i : ℤ) : ℝ) * η by
      push_cast; ring, hpow]

end Manifold3.SeifertBlocks

end
