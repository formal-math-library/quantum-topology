/-
The two solid tori of the unit sphere of the complex plane squared.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Clifford torus splits the three-sphere into two solid tori

In the unit sphere `{(u, v) | ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1}` of `ℂ × ℂ`, the parts `‖u‖ ≤ ‖v‖` and
`‖v‖ ≤ ‖u‖` are both homeomorphic to the solid torus `closedBall (0 : ℂ) 1 × Circle`, and they
meet in the Clifford torus `‖u‖ = ‖v‖`, which goes to the boundary torus of either. The unit
sphere of `EuclideanSpace ℝ (Fin 4)` is identified with this sphere by
`x ↦ (x 0 + x 1 * I, x 2 + x 3 * I)`.
-/

open Set Metric

/-- In the unit sphere `{(u, v) | ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1}` of `ℂ × ℂ`, the part `‖u‖ ≤ ‖v‖` is a
solid torus: it is homeomorphic to `closedBall (0 : ℂ) 1 × Circle` by
`(u, v) ↦ (√2 u, v / ‖v‖)`. The Clifford torus `‖u‖ = ‖v‖` goes to the boundary torus, and the
circle `u = 0` goes to the core circle, where the disc coordinate vanishes. -/
theorem exists_homeomorph_cliffordSolidTorus_core :
    ∃ e : {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ≃ₜ
        closedBall (0 : ℂ) 1 × Circle,
      (∀ p : {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖},
        ‖((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).1‖ =
          ‖((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).2‖ ↔
          ‖((e p).1 : ℂ)‖ = 1) ∧
      ∀ p : {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖},
        ((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).1 = 0 ↔ ((e p).1 : ℂ) = 0 := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have h2' : √2 * √2 = 2 := Real.mul_self_sqrt two_pos.le
  -- facts about a point of the piece
  have key : ∀ p : {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
      ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖},
      ‖(p.1 : ℂ × ℂ).1‖ ^ 2 ≤ 1 / 2 ∧ 0 < ‖(p.1 : ℂ × ℂ).2‖ ∧
        ‖(p.1 : ℂ × ℂ).2‖ ^ 2 = 1 - ‖(p.1 : ℂ × ℂ).1‖ ^ 2 := fun p => by
    have h1 : ‖(p.1 : ℂ × ℂ).1‖ ^ 2 + ‖(p.1 : ℂ × ℂ).2‖ ^ 2 = 1 := p.1.2
    have h3 : ‖(p.1 : ℂ × ℂ).1‖ ≤ ‖(p.1 : ℂ × ℂ).2‖ := p.2
    have h4 : ‖(p.1 : ℂ × ℂ).1‖ ^ 2 ≤ ‖(p.1 : ℂ × ℂ).2‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h3 2
    refine ⟨by linarith, ?_, by linarith⟩
    by_contra hc
    have h5 : ‖(p.1 : ℂ × ℂ).2‖ = 0 := le_antisymm (not_lt.1 hc) (norm_nonneg _)
    rw [h5] at h1 h4
    nlinarith [sq_nonneg ‖(p.1 : ℂ × ℂ).1‖]
  let f : {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} →
      closedBall (0 : ℂ) 1 × Circle := fun p =>
    (⟨((√2 : ℝ) : ℂ) * (p.1 : ℂ × ℂ).1, by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2.le,
          ← sq_le_one_iff₀ (by positivity), mul_pow, Real.sq_sqrt two_pos.le]
        linarith [(key p).1]⟩,
      ⟨(p.1 : ℂ × ℂ).2 / ((‖(p.1 : ℂ × ℂ).2‖ : ℝ) : ℂ), by
        rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
          norm_div, Complex.norm_real, norm_norm, div_self (key p).2.1.ne']⟩)
  have hz : ∀ q : closedBall (0 : ℂ) 1 × Circle, ‖(q.1 : ℂ)‖ ^ 2 ≤ 1 := fun q =>
    pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 q.1.2)
  let g : closedBall (0 : ℂ) 1 × Circle →
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} := fun q =>
    ⟨⟨((q.1 : ℂ) / ((√2 : ℝ) : ℂ), ((√(1 - ‖(q.1 : ℂ)‖ ^ 2 / 2) : ℝ) : ℂ) * (q.2 : ℂ)), by
        change ‖(q.1 : ℂ) / ((√2 : ℝ) : ℂ)‖ ^ 2 +
          ‖((√(1 - ‖(q.1 : ℂ)‖ ^ 2 / 2) : ℝ) : ℂ) * (q.2 : ℂ)‖ ^ 2 = 1
        rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Circle.norm_coe, mul_one,
          Real.norm_of_nonneg h2.le, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
          Real.sq_sqrt two_pos.le, Real.sq_sqrt (by linarith [hz q])]
        ring⟩, by
        change ‖(q.1 : ℂ) / ((√2 : ℝ) : ℂ)‖ ≤
          ‖((√(1 - ‖(q.1 : ℂ)‖ ^ 2 / 2) : ℝ) : ℂ) * (q.2 : ℂ)‖
        rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Circle.norm_coe, mul_one,
          Real.norm_of_nonneg h2.le, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        apply Real.le_sqrt_of_sq_le
        rw [div_pow, Real.sq_sqrt two_pos.le]
        linarith [hz q]⟩
  have hfg : ∀ q, f (g q) = q := fun q => by
    have hc : 0 < √(1 - ‖(q.1 : ℂ)‖ ^ 2 / 2) := Real.sqrt_pos.2 (by linarith [hz q])
    refine Prod.ext (Subtype.ext ?_) (Circle.ext ?_)
    · change ((√2 : ℝ) : ℂ) * ((q.1 : ℂ) / ((√2 : ℝ) : ℂ)) = (q.1 : ℂ)
      rw [mul_div_cancel₀]
      exact_mod_cast h2.ne'
    · change ((√(1 - ‖(q.1 : ℂ)‖ ^ 2 / 2) : ℝ) : ℂ) * (q.2 : ℂ) /
        ((‖((√(1 - ‖(q.1 : ℂ)‖ ^ 2 / 2) : ℝ) : ℂ) * (q.2 : ℂ)‖ : ℝ) : ℂ) = (q.2 : ℂ)
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hc.le,
        mul_div_assoc, mul_comm, div_mul_cancel₀]
      exact_mod_cast hc.ne'
  have hgf : ∀ p, g (f p) = p := fun p => by
    obtain ⟨k1, k2, k3⟩ := key p
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · change ((√2 : ℝ) : ℂ) * (p.1 : ℂ × ℂ).1 / ((√2 : ℝ) : ℂ) = (p.1 : ℂ × ℂ).1
      rw [mul_div_assoc, mul_div_cancel₀]
      exact_mod_cast h2.ne'
    · change ((√(1 - ‖((√2 : ℝ) : ℂ) * (p.1 : ℂ × ℂ).1‖ ^ 2 / 2) : ℝ) : ℂ) *
        ((p.1 : ℂ × ℂ).2 / ((‖(p.1 : ℂ × ℂ).2‖ : ℝ) : ℂ)) = (p.1 : ℂ × ℂ).2
      have hs : √(1 - ‖((√2 : ℝ) : ℂ) * (p.1 : ℂ × ℂ).1‖ ^ 2 / 2) = ‖(p.1 : ℂ × ℂ).2‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h2.le, mul_pow,
          Real.sq_sqrt two_pos.le, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), ← k3]
        exact Real.sqrt_sq (norm_nonneg _)
      rw [hs, mul_div_cancel₀]
      exact_mod_cast k2.ne'
  have hf : Continuous f := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · fun_prop
    · exact (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).div
        (Complex.continuous_ofReal.comp (continuous_norm.comp
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))))
        (fun p => by exact_mod_cast (key p).2.1.ne')
  have hg : Continuous g := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
    · exact (continuous_subtype_val.comp continuous_fst).div_const _
    · refine (Complex.continuous_ofReal.comp ?_).mul (continuous_subtype_val.comp continuous_snd)
      fun_prop
  refine ⟨⟨⟨f, g, hgf, hfg⟩, hf, hg⟩, fun p => ?_, fun p => ?_⟩
  · obtain ⟨k1, k2, k3⟩ := key p
    change _ ↔ ‖((√2 : ℝ) : ℂ) * (p.1 : ℂ × ℂ).1‖ = 1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h2.le,
      ← sq_eq_sq₀ (by positivity) zero_le_one, mul_pow, Real.sq_sqrt two_pos.le,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), k3]
    constructor <;> intro h <;> linarith
  · change (p.1 : ℂ × ℂ).1 = 0 ↔ ((√2 : ℝ) : ℂ) * (p.1 : ℂ × ℂ).1 = 0
    rw [mul_eq_zero, Complex.ofReal_eq_zero]
    exact ⟨fun h => Or.inr h, fun h => h.resolve_left h2.ne'⟩

/-- In the unit sphere of `ℂ × ℂ`, the part `‖u‖ ≤ ‖v‖` is homeomorphic to the solid torus
`closedBall (0 : ℂ) 1 × Circle`, and the Clifford torus `‖u‖ = ‖v‖` goes to the boundary torus. -/
theorem exists_homeomorph_cliffordSolidTorus :
    ∃ e : {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ≃ₜ
        closedBall (0 : ℂ) 1 × Circle,
      ∀ p : {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖},
        ‖((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).1‖ =
          ‖((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).2‖ ↔
          ‖((e p).1 : ℂ)‖ = 1 := by
  obtain ⟨e, he, -⟩ := exists_homeomorph_cliffordSolidTorus_core
  exact ⟨e, he⟩

/-- The complementary piece `‖v‖ ≤ ‖u‖` of the unit sphere of `ℂ × ℂ` is a solid torus as well,
by `(u, v) ↦ (√2 v, u / ‖u‖)`; the Clifford torus again goes to the boundary torus, and the circle
`v = 0` goes to the core circle. -/
theorem exists_homeomorph_cliffordSolidTorus'_core :
    ∃ e : {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} ≃ₜ
        closedBall (0 : ℂ) 1 × Circle,
      (∀ p : {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖},
        ‖((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).1‖ =
          ‖((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).2‖ ↔
          ‖((e p).1 : ℂ)‖ = 1) ∧
      ∀ p : {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖},
        ((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).2 = 0 ↔ ((e p).1 : ℂ) = 0 := by
  obtain ⟨e, he, hc⟩ := exists_homeomorph_cliffordSolidTorus_core
  let s : {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} ≃ₜ
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} :=
    { toFun := fun p => ⟨⟨(p.1 : ℂ × ℂ).swap, by
        have h := p.1.2
        change ‖(p.1 : ℂ × ℂ).2‖ ^ 2 + ‖(p.1 : ℂ × ℂ).1‖ ^ 2 = 1
        rw [add_comm]
        exact h⟩, p.2⟩
      invFun := fun p => ⟨⟨(p.1 : ℂ × ℂ).swap, by
        have h := p.1.2
        change ‖(p.1 : ℂ × ℂ).2‖ ^ 2 + ‖(p.1 : ℂ × ℂ).1‖ ^ 2 = 1
        rw [add_comm]
        exact h⟩, p.2⟩
      left_inv := fun p => rfl
      right_inv := fun p => rfl
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact continuous_swap.comp (continuous_subtype_val.comp continuous_subtype_val)
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact continuous_swap.comp (continuous_subtype_val.comp continuous_subtype_val) }
  refine ⟨s.trans e, fun p => ?_, fun p => ?_⟩
  · rw [Homeomorph.trans_apply, ← he (s p)]
    exact eq_comm
  · rw [Homeomorph.trans_apply, ← hc (s p)]
    rfl

/-- The complementary piece `‖v‖ ≤ ‖u‖` of the unit sphere of `ℂ × ℂ` is homeomorphic to the
solid torus `closedBall (0 : ℂ) 1 × Circle`, and the Clifford torus goes to the boundary torus. -/
theorem exists_homeomorph_cliffordSolidTorus' :
    ∃ e : {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} ≃ₜ
        closedBall (0 : ℂ) 1 × Circle,
      ∀ p : {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖},
        ‖((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).1‖ =
          ‖((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).2‖ ↔
          ‖((e p).1 : ℂ)‖ = 1 := by
  obtain ⟨e, he, -⟩ := exists_homeomorph_cliffordSolidTorus'_core
  exact ⟨e, he⟩

/-- The unit sphere of `EuclideanSpace ℝ (Fin 4)` is the unit sphere of `ℂ × ℂ` in the complex
coordinates `u = x 0 + x 1 * I`, `v = x 2 + x 3 * I`. -/
theorem exists_homeomorph_sphere_complexSphere :
    ∃ e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1},
      ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (e x : ℂ × ℂ) = ((⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩ : ℂ),
          (⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ)) := by
  have hn : ∀ a b : ℝ, ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    rw [Complex.sq_norm, Complex.normSq_mk]
    ring
  have hs : ∀ x : EuclideanSpace ℝ (Fin 4), ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 :=
    fun x => by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  refine ⟨
    { toFun := fun x => ⟨((⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩ : ℂ),
          (⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ)), by
        have hx : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
        change ‖(⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩ : ℂ)‖ ^ 2 +
          ‖(⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ)‖ ^ 2 = 1
        rw [hn, hn, ← add_assoc, ← hs, hx, one_pow]⟩
      invFun := fun p => ⟨!₂[(p : ℂ × ℂ).1.re, (p : ℂ × ℂ).1.im, (p : ℂ × ℂ).2.re,
          (p : ℂ × ℂ).2.im], by
        have hp : ‖(p : ℂ × ℂ).1‖ ^ 2 + ‖(p : ℂ × ℂ).2‖ ^ 2 = 1 := p.2
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at hp
        rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, hs, one_pow]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linarith⟩
      left_inv := fun x => by
        apply Subtype.ext
        ext i
        fin_cases i <;> rfl
      right_inv := fun p => rfl
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have h : ∀ i : Fin 4, Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
            (x : EuclideanSpace ℝ (Fin 4)) i := fun i => by fun_prop
        exact ((Complex.equivRealProdCLM.symm.continuous.comp ((h 0).prodMk (h 1)))).prodMk
          (Complex.equivRealProdCLM.symm.continuous.comp ((h 2).prodMk (h 3)))
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i <;> simp <;> fun_prop }, fun x => rfl⟩
