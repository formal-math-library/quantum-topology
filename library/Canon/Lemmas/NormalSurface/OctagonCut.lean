/-
An octagon cuts the tetrahedron like a plane through the middle of a ball.
-/
import Canon.Lemmas.NormalSurface.PieceCuts
import Canon.Lemmas.Topology.HomogeneousGauge

/-!
# Octagons as cuts

In the coordinates `v = x₀ - x₁`, `w = x₂ - x₃` and `s = x₀ + x₁ - 1/2` the saddle of the octagon
is homogeneous for the dilations `(v, w, s) ↦ (t v, t w, t² s)`, and every orbit of these leaves
the tetrahedron once.  So there are coordinates in which the tetrahedron is a ball and the octagon
is the section by a plane through its centre; in particular an octagon is a squeezable cut.

## Main results

* `NormalSurface.exists_octagon_coordinates`: the coordinates.
* `NormalSurface.IsOctagon.isGoodCut`: an octagon is a squeezable cut.
-/

open Set Metric Topology

namespace NormalSurface

/-- The time at which an orbit leaves a pair of faces, compared with one. -/
theorem orbitTime_le_lt (v s : ℝ) :
    (|v| + Real.sqrt (max 0 (v ^ 2 - 2 * s)) ≤ 1 ↔ |v| ≤ 1 ∧ |v| ≤ 1 / 2 + s) ∧
      (|v| + Real.sqrt (max 0 (v ^ 2 - 2 * s)) < 1 ↔ |v| < 1 ∧ |v| < 1 / 2 + s) := by
  have hv : |v| ^ 2 = v ^ 2 := sq_abs v
  constructor
  · rw [show |v| + Real.sqrt (max 0 (v ^ 2 - 2 * s)) ≤ 1 ↔
      Real.sqrt (max 0 (v ^ 2 - 2 * s)) ≤ 1 - |v| by constructor <;> intro <;> linarith,
      Real.sqrt_le_iff, max_le_iff]
    constructor
    · rintro ⟨h, -, h'⟩
      exact ⟨by linarith, by nlinarith⟩
    · rintro ⟨h, h'⟩
      exact ⟨by linarith, sq_nonneg _, by nlinarith⟩
  · constructor
    · intro h
      have h1 : |v| < 1 := by linarith [Real.sqrt_nonneg (max 0 (v ^ 2 - 2 * s))]
      have h2 := (Real.sqrt_lt' (sub_pos.2 h1)).1 (lt_sub_iff_add_lt'.2 h)
      exact ⟨h1, by nlinarith [le_max_right 0 (v ^ 2 - 2 * s)]⟩
    · rintro ⟨h, h'⟩
      refine lt_sub_iff_add_lt'.1 ((Real.sqrt_lt' (sub_pos.2 h)).2 (max_lt ?_ ?_))
      · nlinarith
      · nlinarith

/-- Coordinates in which the tetrahedron is a ball and the octagon a plane section. -/
theorem exists_octagon_coordinates (π : Equiv.Perm (Fin 4)) :
    ∃ e : closedBall (0 : Fin 3 → ℝ) 1 ≃ₜ stdSimplex ℝ (Fin 4),
      (∀ u : closedBall (0 : Fin 3 → ℝ) 1, ‖(u : Fin 3 → ℝ)‖ = 1 ↔ e u ∈ simplexBoundary) ∧
        ∀ u : closedBall (0 : Fin 3 → ℝ) 1, octagonValue π (e u) = 0 ↔
          (u : Fin 3 → ℝ) 2 = 0 := by
  -- the height, its gauge, and the point with given coordinates
  let s : (Fin 3 → ℝ) → ℝ := fun y => y 2 * |y 2| + 5 / 2 * (y 0 ^ 2 - y 1 ^ 2)
  let N : (Fin 3 → ℝ) → ℝ := fun y =>
    max (|y 0| + Real.sqrt (max 0 (y 0 ^ 2 - 2 * s y)))
      (|y 1| + Real.sqrt (max 0 (y 1 ^ 2 - 2 * -s y)))
  let q : (Fin 3 → ℝ) → Fin 4 → ℝ := fun y =>
    ![(1 / 2 + s y + y 0) / 2, (1 / 2 + s y - y 0) / 2, (1 / 2 - s y + y 1) / 2,
      (1 / 2 - s y - y 1) / 2]
  have hN1 : ∀ y, (N y ≤ 1 ↔ ∀ k, 0 ≤ q y k) ∧ (N y < 1 ↔ ∀ k, 0 < q y k) := fun y => by
    simp only [N, max_le_iff, max_lt_iff, (orbitTime_le_lt _ _).1, (orbitTime_le_lt _ _).2,
      abs_le, abs_lt, Fin.forall_fin_succ, Fin.forall_fin_zero, q]
    simp
    constructor <;> constructor <;> intro h <;> constructorm* _ ∧ _ <;> linarith
  have hNc : Continuous N := by fun_prop
  have hNs : ∀ t : ℝ, 0 ≤ t → ∀ y, N (t • y) = t * N y := fun t ht y => by
    have hsy : s (t • y) = t ^ 2 * s y := by
      simp only [s, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht]
      ring
    have hroot : ∀ a b : ℝ, Real.sqrt (max 0 ((t * a) ^ 2 - 2 * (t ^ 2 * b))) =
        t * Real.sqrt (max 0 (a ^ 2 - 2 * b)) := fun a b => by
      rw [show (t * a) ^ 2 - 2 * (t ^ 2 * b) = t ^ 2 * (a ^ 2 - 2 * b) by ring,
        show max (0 : ℝ) (t ^ 2 * (a ^ 2 - 2 * b)) = t ^ 2 * max 0 (a ^ 2 - 2 * b) by
          rw [mul_max_of_nonneg _ _ (sq_nonneg t), mul_zero],
        Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
    simp only [N, hsy, Pi.smul_apply, smul_eq_mul, ← mul_neg, hroot, abs_mul, abs_of_nonneg ht]
    rw [← mul_add, ← mul_add, ← mul_max_of_nonneg _ _ ht]
  have hNp : ∀ y, y ≠ 0 → 0 < N y := fun y hy => by
    by_contra hle
    have h := not_lt.1 hle
    simp only [N, max_le_iff] at h
    have h0 := Real.sqrt_nonneg (max 0 (y 0 ^ 2 - 2 * s y))
    have h1 := Real.sqrt_nonneg (max 0 (y 1 ^ 2 - 2 * -s y))
    have e0 : y 0 = 0 := abs_eq_zero.1 (le_antisymm (by linarith [h.1]) (abs_nonneg _))
    have e1 : y 1 = 0 := abs_eq_zero.1 (le_antisymm (by linarith [h.2]) (abs_nonneg _))
    have r0 : max 0 (y 0 ^ 2 - 2 * s y) ≤ 0 :=
      Real.sqrt_eq_zero'.1 (le_antisymm (by linarith [h.1, abs_nonneg (y 0)]) h0)
    have r1 : max 0 (y 1 ^ 2 - 2 * -s y) ≤ 0 :=
      Real.sqrt_eq_zero'.1 (le_antisymm (by linarith [h.2, abs_nonneg (y 1)]) h1)
    rw [max_le_iff] at r0 r1
    have e : y 2 * |y 2| = 0 := by
      simp only [s, e0, e1] at r0 r1
      linarith [r0.2, r1.2]
    refine hy (funext fun i => ?_)
    fin_cases i
    exacts [e0, e1, by simpa using e]
  obtain ⟨h, hh, hray⟩ := BallCut.exists_homeomorph_norm_eq hNc hNs hNp
  have hball : ∀ u : closedBall (0 : Fin 3 → ℝ) 1, N (h.symm u) = ‖(u : Fin 3 → ℝ)‖ := fun u => by
    rw [← hh, h.apply_symm_apply]
  have hsum : ∀ y, ∑ i, q y (π.symm i) = 1 := fun y => by
    rw [← Equiv.sum_comp π]
    simp [q, Fin.sum_univ_four]
    ring
  let p : closedBall (0 : Fin 3 → ℝ) 1 → stdSimplex ℝ (Fin 4) := fun u =>
    ⟨fun i => q (h.symm u) (π.symm i),
      fun i => (hN1 _).1.1 ((hball u).trans_le (mem_closedBall_zero_iff.1 u.2)) _, hsum _⟩
  have hp : ∀ u k, (p u : Fin 4 → ℝ) (π k) = q (h.symm u) k := fun u k =>
    congrArg (q _) (π.symm_apply_apply k)
  have hbd : ∀ u : closedBall (0 : Fin 3 → ℝ) 1,
      ‖(u : Fin 3 → ℝ)‖ = 1 ↔ p u ∈ simplexBoundary := fun u => by
    have hle : ‖(u : Fin 3 → ℝ)‖ ≤ 1 := mem_closedBall_zero_iff.1 u.2
    rw [simplexBoundary, mem_ofPred_eq, π.surjective.exists]
    simp only [hp]
    rw [← hball] at hle ⊢
    have hnn := (hN1 _).1.1 hle
    constructor
    · intro h1
      by_contra hne
      push Not at hne
      exact ((hN1 _).2.2 fun k => (hnn k).lt_of_ne (hne k).symm).ne h1
    · rintro ⟨k, hk⟩
      exact hle.antisymm (not_lt.1 fun h1 => ((hN1 _).2.1 h1 k).ne' hk)
  have hoct : ∀ u : closedBall (0 : Fin 3 → ℝ) 1,
      octagonValue π (p u) = 0 ↔ (u : Fin 3 → ℝ) 2 = 0 := fun u => by
    obtain ⟨c, hc, hcu⟩ := hray (h.symm u)
    rw [h.apply_symm_apply] at hcu
    have : octagonValue π (p u) = -(h.symm u 2 * |h.symm u 2|) / 2 := by
      simp only [octagonValue, hp]
      simp [q, s]
      ring
    rw [this]
    conv_rhs => rw [hcu]
    simp [hc.ne']
  have hpc : Continuous p := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have hq : ∀ k : Fin 4, Continuous fun y => q y k := fun k => by
      fin_cases k <;> simp [q, s] <;> fun_prop
    exact (hq _).comp (h.symm.continuous.comp continuous_subtype_val)
  have hinj : Function.Injective p := fun u u' huu => by
    have hk : ∀ k, q (h.symm u) k = q (h.symm u') k := fun k => by rw [← hp, ← hp, huu]
    refine Subtype.ext (h.symm.injective ?_)
    set y := h.symm u
    set y' := h.symm u'
    have k0 := hk 0
    have k1 := hk 1
    have k2 := hk 2
    have k3 := hk 3
    simp [q] at k0 k1 k2 k3
    have e0 : y 0 = y' 0 := by linarith
    have e1 : y 1 = y' 1 := by linarith
    have e2 : y 2 * |y 2| = y' 2 * |y' 2| := by
      have : s y = s y' := by linarith
      simp only [s, e0, e1] at this
      linarith
    have e2' : y 2 = y' 2 := by
      rcases le_total 0 (y 2) with ha | ha <;> rcases le_total 0 (y' 2) with hb | hb <;>
        simp only [abs_of_nonneg, abs_of_nonpos, ha, hb] at e2 <;>
          nlinarith [sq_nonneg (y 2 - y' 2), sq_nonneg (y 2 + y' 2)]
    funext i
    fin_cases i
    exacts [e0, e1, e2']
  have hsurj : Function.Surjective p := fun x => by
    set a : Fin 4 → ℝ := fun k => (x : Fin 4 → ℝ) (π k) with ha
    have hsa : a 0 + a 1 + a 2 + a 3 = 1 := by
      have := Equiv.sum_comp π x.1
      rw [x.2.2, Fin.sum_univ_four] at this
      exact this
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z * |z| =
        (a 0 + a 1 - 1 / 2) - 5 / 2 * ((a 0 - a 1) ^ 2 - (a 2 - a 3) ^ 2) := by
      set F := (a 0 + a 1 - 1 / 2) - 5 / 2 * ((a 0 - a 1) ^ 2 - (a 2 - a 3) ^ 2)
      rcases le_total 0 F with hF | hF
      · exact ⟨Real.sqrt F, by rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_self_sqrt hF]⟩
      · exact ⟨-Real.sqrt (-F), by
          rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), neg_mul,
            Real.mul_self_sqrt (neg_nonneg.2 hF), neg_neg]⟩
    set y : Fin 3 → ℝ := ![a 0 - a 1, a 2 - a 3, z] with hy
    have hq : ∀ k, q y k = a k := fun k => by
      fin_cases k <;> simp [q, s, hy, hz] <;> linarith
    refine ⟨⟨h y, mem_closedBall_zero_iff.2 ?_⟩, stdSimplex.ext (funext fun i => ?_)⟩
    · rw [hh]
      exact (hN1 y).1.2 fun k => hq k ▸ x.2.1 _
    · obtain ⟨k, rfl⟩ := π.surjective i
      rw [hp, h.symm_apply_apply, hq]
  exact ⟨hpc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective p ⟨hinj, hsurj⟩), hbd, hoct⟩

/-- An octagon is a squeezable cut. -/
theorem IsOctagon.isGoodCut {D : Set (stdSimplex ℝ (Fin 4))} (h : IsOctagon D) :
    BallCut.IsGoodCut (EuclideanSpace ℝ (Fin 3)) ℂ simplexBoundary D := by
  obtain ⟨π, φ, hφ, rfl⟩ := h
  obtain ⟨e, he, he'⟩ := exists_octagon_coordinates π
  let f : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := (LinearMap.proj (2 : Fin 3)).toAffineMap
  have hgood := BallCut.isGoodCut_hyperplane (E := EuclideanSpace ℝ (Fin 3)) (F := ℂ) (f := f)
    (K := closedBall (0 : Fin 3 → ℝ) 1) (by simp) (by simp [Complex.finrank_real_complex])
    (convex_closedBall _ _) (isCompact_closedBall _ _)
    ⟨0, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds _ one_pos)⟩
    ⟨-1, by simp, by simp [f]⟩ ⟨1, by simp, by simp [f]⟩
  have h1 := hgood.image e (S' := simplexBoundary) (by
    rw [show (Subtype.val ⁻¹' frontier (closedBall (0 : Fin 3 → ℝ) 1) : Set _) =
      e ⁻¹' simplexBoundary from Set.ext fun u => by
        rw [frontier_closedBall _ one_ne_zero, mem_preimage, mem_sphere_zero_iff_norm]
        exact he u, image_preimage_eq _ e.surjective])
  rw [show {x : closedBall (0 : Fin 3 → ℝ) 1 | f x = 0} = e ⁻¹' {y | octagonValue π y = 0} from
    Set.ext fun u => (he' u).symm, image_preimage_eq _ e.surjective] at h1
  exact h1.image φ hφ.image_simplexBoundary

end NormalSurface
