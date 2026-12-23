/-
In dimension three the Ricci tensor determines the curvature tensor.
-/
import Canon.Lemmas.Riemannian.Coordinate.SecondBianchi
import Canon.Lemmas.Riemannian.CurvatureNaturality
import Canon.Lemmas.Riemannian.Geometrisation.EinsteinThree
import Canon.Lemmas.Riemannian.ThreeDim.Diagonalization

/-!
# The curvature tensor of a metric in dimension three

* `Riemannian.IsMetricOn.ricci_comm`: the Ricci tensor is symmetric.
* `Riemannian.IsMetricOn.exists_orthogonal_basis`: an orthogonal basis at a point.
* `Riemannian.ThreeDim.curvature_eq_ricci`: in dimension three
  `g(R(u,v)w,z) = g(v,w) Ric(u,z) + g(u,z) Ric(v,w) - g(u,w) Ric(v,z) - g(v,z) Ric(u,w)
    - (R/2) (g(v,w) g(u,z) - g(u,w) g(v,z))`,
  with `R` the trace of `Ric` in an orthogonal basis.
-/

open Module
open scoped ContDiff

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {n : ℕ} {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {U : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}

/-- A metric has an orthogonal basis at each point of its domain. -/
theorem IsMetricOn.exists_orthogonal_basis (h : IsMetricOn g U) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)), ∀ i j, i ≠ j → g y (b i) (b j) = 0 := by
  let B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n)) := bilinLM (g y)
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B)
    (⟨fun u v => by simpa [B] using h.symm y u v⟩)
  exact ⟨b.reindex (finCongr (by simp)), fun i j hij => by
    simpa [B] using hb (fun e => hij ((finCongr (by simp)).symm.injective e))⟩

/-- The Ricci tensor is symmetric. -/
theorem IsMetricOn.ricci_comm (h : IsMetricOn g U) (hy : y ∈ U)
    (v w : EuclideanSpace ℝ (Fin n)) : ricci g y v w = ricci g y w v := by
  obtain ⟨b, hb⟩ := h.exists_orthogonal_basis y
  rw [h.ricci_eq_sum hy b hb, h.ricci_eq_sum hy b hb]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.apply_curvature_pair hy (b i) v w (b i), h.apply_curvature_swap hy w (b i) (b i) v,
    curvature_swap g y w (b i) v]
  simp

namespace ThreeDim

variable {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
  {U : Set (EuclideanSpace ℝ (Fin 3))} {y : EuclideanSpace ℝ (Fin 3)}

/-- The trace of the Ricci tensor does not depend on the orthogonal basis. -/
theorem sum_ricci_div_eq (h : IsMetricOn g U) (hy : y ∈ U)
    (b b' : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (hb : ∀ i j, i ≠ j → g y (b i) (b j) = 0) (hb' : ∀ i j, i ≠ j → g y (b' i) (b' j) = 0) :
    ∑ i, ricci g y (b i) (b i) / g y (b i) (b i) =
      ∑ i, ricci g y (b' i) (b' i) / g y (b' i) (b' i) := by
  have expand : ∀ c c' : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      (∀ i j, i ≠ j → g y (c' i) (c' j) = 0) →
      ∑ i, ricci g y (c i) (c i) / g y (c i) (c i) = ∑ i, ∑ j,
        g y (curvature g y (c' j) (c i) (c i)) (c' j) / g y (c' j) (c' j) / g y (c i) (c i) := by
    intro c c' hc'
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.ricci_eq_sum hy c' hc', Finset.sum_div]
  rw [expand b b' hb', expand b' b hb, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h.apply_curvature_pair hy (b' i) (b j) (b j) (b' i),
    h.apply_curvature_swap hy (b j) (b' i) (b' i) (b j), curvature_swap g y (b j) (b' i) (b j)]
  simp
  ring

/-- **The curvature tensor in dimension three is determined by the Ricci tensor.** -/
theorem curvature_eq_ricci (h : IsMetricOn g U) (hy : y ∈ U)
    (b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (hb : ∀ i j, i ≠ j → g y (b i) (b j) = 0)
    (u v w z : EuclideanSpace ℝ (Fin 3)) :
    g y (curvature g y u v w) z =
      g y v w * ricci g y u z + g y u z * ricci g y v w
        - g y u w * ricci g y v z - g y v z * ricci g y u w
        - (∑ i, ricci g y (b i) (b i) / g y (b i) (b i)) / 2 *
            (g y v w * g y u z - g y u w * g y v z) := by
  set R := ∑ i, ricci g y (b i) (b i) / g y (b i) (b i) with hR
  have hs := h.symm y
  have hadd : ∀ p q x, ricci g y (p + q) x = ricci g y p x + ricci g y q x := fun p q x => by
    simp only [ricci, h.curvature_eq hy, map_add, add_apply, PiLp.add_apply, PiLp.sub_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsmul : ∀ (s : ℝ) p x, ricci g y (s • p) x = s * ricci g y p x := fun s p x => by
    simp only [ricci, h.curvature_eq hy, map_smul, smul_apply, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  let T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → ℝ := fun p q r s =>
    g y (curvature g y p q r) s -
      (g y q r * ricci g y p s + g y p s * ricci g y q r
        - g y p r * ricci g y q s - g y q s * ricci g y p r
        - R / 2 * (g y q r * g y p s - g y p r * g y q s))
  suffices hT : T u v w z = 0 by simpa [T, sub_eq_zero] using hT
  refine eq_zero_of_curvatureLike T ?_ ?_ ?_ ?_ ?_ u v w z
  · intro p p' q r s
    simp only [T, hadd, h.curvature_eq hy, map_add, map_sub, add_apply, sub_apply]
    ring
  · intro p q r s
    simp only [T, curvature_swap g y p q r, map_neg, neg_apply]
    ring
  · intro p q r s
    simp only [T, h.apply_curvature_swap hy p q r s]
    ring
  · intro p q r s
    have := congrArg (fun x => g y x s) (h.curvature_first_bianchi y p q r)
    simp only [map_add, add_apply, map_zero, zero_apply] at this
    simp only [T, h.ricci_comm hy r q, h.ricci_comm hy p r, h.ricci_comm hy q p, hs r q, hs p r,
      hs q p]
    linarith
  · intro p q
    by_cases hp : p = 0
    · subst hp
      have e : ∀ x, ricci g y 0 x = 0 := fun x => by simpa using hsmul 0 0 x
      simp [T, e, h.ricci_comm hy _ (0 : EuclideanSpace ℝ (Fin 3)), h.curvature_eq hy,
        -christoffelCLM_apply]
    -- replace `q` by its component orthogonal to `p`
    set q' := q - (g y p q / g y p p) • p with hq'
    have hqq : q = q' + (g y p q / g y p p) • p := by simp [hq']
    have hpp : 0 < g y p p := h.pos y hy p hp
    have hTq : T p q p q = T p q' p q' := by
      have e1 : ∀ c x, ricci g y x (c • p + q') = c * ricci g y x p + ricci g y x q' :=
        fun c x => by rw [h.ricci_comm hy, hadd, hsmul, h.ricci_comm hy p, h.ricci_comm hy q']
      have e2 : ∀ c x, ricci g y (c • p + q') x = c * ricci g y p x + ricci g y q' x :=
        fun c x => by rw [hadd, hsmul]
      have e3 : ∀ c : ℝ, g y (curvature g y p (c • p + q') p) (c • p + q') =
          g y (curvature g y p q' p) q' := fun c => by
        have e4 : curvature g y p (c • p + q') p = curvature g y p q' p := by
          simp only [h.curvature_eq hy, map_add, map_smul, add_apply, smul_apply]
          module
        have e5 : g y (curvature g y p q' p) p = 0 := by
          linarith [h.apply_curvature_swap hy p q' p p]
        rw [e4, map_add, map_smul, e5, smul_zero, zero_add]
      rw [hqq, add_comm q']
      simp only [T, e1, e2, e3, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hs q' p,
        h.ricci_comm hy q' p]
      ring
    rw [hTq]
    have horth : g y p q' = 0 := by
      simp only [hq', map_sub, map_smul, smul_eq_mul]
      field_simp
      ring
    by_cases hq0 : q' = 0
    · have e : ∀ x, ricci g y 0 x = 0 := fun x => by simpa using hsmul 0 0 x
      simp [T, hq0, e, h.ricci_comm hy _ (0 : EuclideanSpace ℝ (Fin 3)), h.curvature_eq hy,
        -christoffelCLM_apply]
    -- a third vector completes an orthogonal basis
    obtain ⟨x, hx, hx0⟩ : ∃ x, (g y p x = 0 ∧ g y q' x = 0) ∧ x ≠ 0 := by
      set Φ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℝ :=
        (g y p).toLinearMap.prod (g y q').toLinearMap with hΦ
      have : Φ.ker ≠ ⊥ := fun hk => by
        have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hk)
        simp at this
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
      exact ⟨x, by simpa [hΦ, Prod.ext_iff] using hx, hx0⟩
    have hqv : 0 < g y q' q' := h.pos y hy q' hq0
    have hqw : 0 < g y x x := h.pos y hy x hx0
    have hli : LinearIndependent ℝ ![p, q', x] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      simp only [Fin.sum_univ_three, Matrix.cons_val] at hc
      have a0 := congrArg (g y p) hc
      have a1 := congrArg (g y q') hc
      have a2 := congrArg (g y x) hc
      simp [horth, hx.1, hx.2, hs q' p, hs x p, hs x q', hpp.ne', hqv.ne', hqw.ne'] at a0 a1 a2
      intro i
      fin_cases i <;> assumption
    set b' := basisOfLinearIndependentOfCardEqFinrank hli (by simp) with hb'
    have hbo : ∀ i j, i ≠ j → g y (b' i) (b' j) = 0 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
          | exact absurd rfl hij
          | simp [hb', horth, hx.1, hx.2, hs q' p, hs x p, hs x q']
    have hRb : R = ∑ i, ricci g y (b' i) (b' i) / g y (b' i) (b' i) :=
      sum_ricci_div_eq h hy b b' hb hbo
    have hself : ∀ a c, g y (curvature g y a a c) a = 0 := fun a c => by
      have : curvature g y a a c = 0 := by simp only [h.curvature_eq hy]; abel
      simp [this]
    have hsame : ∀ a c, g y (curvature g y c a a) c = g y (curvature g y a c c) a := fun a c => by
      rw [curvature_swap g y c a a, map_neg, neg_apply, h.apply_curvature_swap hy a c a c]
      simp
    simp only [Fin.sum_univ_three, h.ricci_eq_sum hy b' hbo, hb',
      coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val, hself, zero_div] at hRb
    simp only [T]
    rw [hRb, h.ricci_comm hy q' p]
    simp only [h.ricci_eq_sum hy b' hbo, Fin.sum_univ_three, hb',
      coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val, hself, zero_div, horth,
      hs q' p]
    rw [h.apply_curvature_swap hy p q' p q', hsame p q', hsame p x, hsame q' x]
    field_simp
    ring

end ThreeDim

end Riemannian
