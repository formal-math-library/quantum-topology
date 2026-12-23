/-
Rigidity of hyperbolic triangle groups by the trace of a product of two rotations.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.TriangleRigidity.Embedding
import Canon.Lemmas.Montesinos.Polygon.NormalCyclic

/-!
# Hyperbolic triangles

For `1/p + 1/q + 1/r < 1` the triangle lies in the hyperbolic plane.  A rotation of angle `2π/p`
about the vertex `P` and one of angle `2π/q` about a point `Q'` are given by matrices of trace
zero, and the trace of their product determines the pairing of `P` and `Q'`.  So a conjugate of
the second cone whose product with the first is conjugate to the product of the two cones is the
second cone conjugated by a power of the first.

## Main results

* `Manifold3.SeifertIsotopy.exists_hyperbolic_triangle`
* `Manifold3.SeifertIsotopy.exists_cone_powers_of_isConj`
-/

namespace Manifold3.SeifertIsotopy

open NormalSurfaces.SeifertClass MirrorChamber Real
open PolygonPlane (cycleCoxeter form form_apply cross toMat matProd)

variable {α : Fin 3 → ℕ}

/-- The angles of a triangle with `1/p + 1/q + 1/r < 1` sum to less than a straight one. -/
theorem angle_sum_lt (hα : ∀ i, 2 ≤ α i)
    (hsum : α 1 * α 2 + α 0 * α 2 + α 0 * α 1 < α 0 * α 1 * α 2) :
    π / α 0 + π / α 1 + π / α 2 < π := by
  have h : ∀ i, (0 : ℝ) < α i := fun i => by exact_mod_cast (by have := hα i; omega : 0 < α i)
  have hR : (α 1 : ℝ) * α 2 + α 0 * α 2 + α 0 * α 1 < α 0 * α 1 * α 2 := by exact_mod_cast hsum
  have := h 0
  have := h 1
  have := h 2
  rw [show π / α 0 + π / α 1 + π / α 2 =
    π * ((α 1 * α 2 + α 0 * α 2 + α 0 * α 1) / (α 0 * α 1 * α 2)) by field_simp]
  exact mul_lt_of_lt_one_right pi_pos ((div_lt_one (by positivity)).2 hR)

/-- An angle of a triangle lies strictly between zero and a straight one and has non-negative
cosine. -/
theorem angle_mem (hα : ∀ i, 2 ≤ α i) (i : Fin 3) :
    0 < π / α i ∧ π / α i ≤ π / 2 ∧ 0 < sin (π / α i) ∧ 0 ≤ cos (π / α i) := by
  have h2 : (2 : ℝ) ≤ α i := by exact_mod_cast hα i
  have h0 : 0 < π / α i := div_pos pi_pos (by linarith)
  have hle : π / α i ≤ π / 2 := div_le_div_of_nonneg_left pi_pos.le two_pos h2
  exact ⟨h0, hle, sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos]),
    cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hle⟩⟩

/-- The product of two matrices of trace zero. -/
theorem toMat_mul_toMat (u v : Fin 3 → ℝ) :
    toMat u * toMat v = form u v • 1 + toMat (cross v u) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMat, cross, form_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **A hyperbolic triangle**: a mirror system with the prescribed angles whose first two and
last two mirrors meet at the cross products of their normals. -/
theorem exists_hyperbolic_triangle (hα : ∀ i, 2 ≤ α i)
    (hsum : α 1 * α 2 + α 0 * α 2 + α 0 * α 1 < α 0 * α 1 * α 2) :
    ∃ n : ZMod 3 → Fin 3 → ℝ, IsMirrorSystem form (triangleCoxeter hα) n ∧
      0 < form (n 2) (cross (n 1) (n 0)) ∧ 0 < form (n 0) (cross (n 2) (n 1)) ∧
      form (n 0) (n 1) = -cos (π / α 0) ∧ form (n 1) (n 2) = -cos (π / α 1) ∧
      form (n 0) (n 2) = -cos (π / α 2) := by
  have hlt := angle_sum_lt hα hsum
  obtain ⟨ha0, -, hsa, hca⟩ := angle_mem hα 0
  obtain ⟨hb0, -, hsb, hcb⟩ := angle_mem hα 1
  obtain ⟨hc0, -, -, hcc⟩ := angle_mem hα 2
  set a := π / α 0
  set b := π / α 1
  set c := π / α 2
  have hK : sin a * sin b < cos c + cos a * cos b := by
    have h := cos_lt_cos_of_nonneg_of_le_pi hc0.le (by linarith : π - (a + b) ≤ π) (by linarith)
    rw [cos_pi_sub, cos_add] at h
    linarith
  have hK2 : (sin a * sin b) ^ 2 < (cos c + cos a * cos b) ^ 2 :=
    pow_lt_pow_left₀ hK (mul_pos hsa hsb).le two_ne_zero
  set x := -cos c
  set y := -(cos b + cos a * cos c) / sin a with hy
  have hys : y * sin a = -(cos b + cos a * cos c) := by rw [hy, div_mul_cancel₀ _ hsa.ne']
  have hpos : 0 < x ^ 2 + y ^ 2 - 1 := by
    refine pos_of_mul_pos_left (b := sin a ^ 2) ?_ (sq_nonneg _)
    have e : (x ^ 2 + y ^ 2 - 1) * sin a ^ 2 =
        (cos c + cos a * cos b) ^ 2 - (sin a * sin b) ^ 2 := by
      linear_combination (y * sin a - (cos b + cos a * cos c)) * hys +
        (cos c ^ 2 - cos b ^ 2) * sin_sq_add_cos_sq a + sin a ^ 2 * sin_sq_add_cos_sq b
    linarith
  set w := Real.sqrt (x ^ 2 + y ^ 2 - 1)
  have hw : w * w = x ^ 2 + y ^ 2 - 1 := Real.mul_self_sqrt hpos.le
  have hw0 : 0 < w := Real.sqrt_pos.2 hpos
  let n : ZMod 3 → Fin 3 → ℝ := fun i =>
    if i = 0 then ![1, 0, 0] else if i = 1 then ![-cos a, sin a, 0] else ![x, y, -w]
  have e0 : n 0 = ![1, 0, 0] := rfl
  have e1 : n 1 = ![-cos a, sin a, 0] := rfl
  have e2 : n 2 = ![x, y, -w] := rfl
  have h01 : form (n 0) (n 1) = -cos a := by simp [e0, e1, form_apply]
  have h12 : form (n 1) (n 2) = -cos b := by
    simp [e1, e2, form_apply, x]
    linear_combination hys
  have h02 : form (n 0) (n 2) = x := by simp [e0, e2, form_apply]
  have hunit : ∀ i, form (n i) (n i) = 1 := by
    intro i
    rcases zmod_three_cases i with rfl | rfl | rfl
    · simp [e0, form_apply]
    · simp [e1, form_apply]
      linear_combination sin_sq_add_cos_sq a
    · simp [e2, form_apply]
      linear_combination -hw
  refine ⟨n, isMirrorSystem_triangle hα n PolygonPlane.form_comm hunit h01 h12
    ((PolygonPlane.form_comm _ _).trans h02), ?_, ?_, h01, h12, h02⟩
  · simp [e0, e1, e2, form_apply, cross]
    positivity
  · simp [e0, e1, e2, form_apply, cross]
    positivity

/-- Half the trace of a product of two rotations is the product of their scalar parts plus the
pairing of their vectors. -/
theorem trace_rotation_mul (s t : ℝ) (u v : Fin 3 → ℝ) :
    ((s • 1 + toMat u) * (t • 1 + toMat v)).trace = 2 * (s * t + form u v) := by
  simp [toMat, form_apply, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Every element of the orbifold group is an even word. -/
theorem exists_even_word (hα : ∀ i, 2 ≤ α i)
    {j : OrbifoldGroup true 0 α →* (triangleCoxeter hα).Group}
    (hj0 : j (triangleCone α 0) = (triangleCoxeter hα).simple 0 * (triangleCoxeter hα).simple 1)
    (hj1 : j (triangleCone α 1) = (triangleCoxeter hα).simple 1 * (triangleCoxeter hα).simple 2)
        (g : OrbifoldGroup true 0 α) :
    ∃ l : List (ZMod 3), Even l.length ∧ (triangleCoxeter hα).toCoxeterSystem.wordProd l = j g := by
  have hg : g ∈ Subgroup.closure {(triangleCone α 0), (triangleCone α 1)} := by
    rw [triangle_closure_eq_top]
    exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨[0, 1], ⟨1, rfl⟩, by simp [CoxeterSystem.wordProd, hj0]⟩
    · exact ⟨[1, 2], ⟨1, rfl⟩, by simp [CoxeterSystem.wordProd, hj1]⟩
  | one => exact ⟨[], ⟨0, rfl⟩, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, hl, el⟩ := hx
    obtain ⟨m, hm, em⟩ := hy
    exact ⟨l ++ m, by simpa using hl.add hm,
      by rw [CoxeterSystem.wordProd_append, el, em, map_mul]⟩
  | inv x _ hx =>
    obtain ⟨l, hl, el⟩ := hx
    exact ⟨l.reverse, by simpa using hl, by rw [CoxeterSystem.wordProd_reverse, el, map_inv]⟩

/-- **Rigidity of hyperbolic triangles.**  A conjugate of the second cone whose product with
the first is conjugate to the product of the two is obtained by a power of the first cone. -/
theorem exists_cone_powers_of_isConj (hα : ∀ i, 2 ≤ α i)
    (hsum : α 1 * α 2 + α 0 * α 2 + α 0 * α 1 < α 0 * α 1 * α 2) {h : OrbifoldGroup true 0 α}
    (hc : IsConj ((triangleCone α 0) * (triangleCone α 1))
        ((triangleCone α 0) * (h * (triangleCone α 1) * h⁻¹))) :
    ∃ i k : ℤ, h = (triangleCone α 0) ^ i * (triangleCone α 1) ^ k := by
  obtain ⟨n, hn, hP2, hQ0, e01, e12, e02⟩ := exists_hyperbolic_triangle hα hsum
  have hP0 := PolygonPlane.form_cross_right (n 1) (n 0)
  have hP1 := PolygonPlane.form_cross_left (n 1) (n 0)
  have hQ1 := PolygonPlane.form_cross_right (n 2) (n 1)
  have hQ2 := PolygonPlane.form_cross_left (n 2) (n 1)
  have hne := nonempty_chamber_of_vertices hn hP0 hP1 hP2 hQ0 hQ1 hQ2
  obtain ⟨j, hj, hj0, hj1⟩ := exists_triangle_embedding hα
  obtain ⟨hle, heq⟩ :=
    exists_cone_powers_of_pairing_eq hn hP0 hP1 hP2 hQ0 hQ1 hQ2 hj hj0 hj1 h
  obtain ⟨g, hg⟩ := isConj_iff.1 hc
  obtain ⟨l, hl, el⟩ := exists_even_word hα hj0 hj1 h
  obtain ⟨m, hm, em⟩ := exists_even_word hα hj0 hj1 g
  set P := cross (n 1) (n 0) with hPdef
  set Q := cross (n 2) (n 1) with hQdef
  set X := form P (hn.rep (j h) Q) with hX
  have hmove : matProd n l * toMat Q * matProd n l.reverse = toMat (hn.rep (j h) Q) := by
    rw [← el, PolygonPlane.toMat_rep_wordProd hn l Q, hl.neg_one_pow, one_smul]
  have hLL := PolygonPlane.matProd_mul_reverse hn l
  have hMM := mul_eq_one_comm.1 (PolygonPlane.matProd_mul_reverse hn m)
  -- the two words of the product of the rotations
  set l₁ := [0, 1] ++ l ++ [1, 2] ++ l.reverse with hl₁
  set l₂ := m ++ [0, 2] ++ m.reverse with hl₂
  have m₁ : matProd n l₁ = (form (n 0) (n 1) • 1 + toMat P) *
      (form (n 1) (n 2) • 1 + toMat (hn.rep (j h) Q)) := by
    rw [← hmove, hPdef, hQdef, ← toMat_mul_toMat,
      show form (n 1) (n 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          matProd n l * toMat (cross (n 2) (n 1)) * matProd n l.reverse =
        matProd n l * (toMat (n 1) * toMat (n 2)) * matProd n l.reverse by
          rw [toMat_mul_toMat, mul_add, add_mul, Matrix.mul_smul, mul_one, Matrix.smul_mul, hLL]]
    simp [hl₁, matProd, List.map_append, List.prod_append, mul_assoc]
  have m₂ : (matProd n l₂).trace = 2 * form (n 0) (n 2) := by
    rw [hl₂, PolygonPlane.matProd_append, PolygonPlane.matProd_append, Matrix.trace_mul_comm,
      ← mul_assoc, hMM, one_mul, ← PolygonPlane.trace_toMat_mul]
    simp [matProd]
  have hs1 : (triangleCoxeter hα).simple 1 * (triangleCoxeter hα).simple 1 = 1 := by
    rw [← CoxeterMatrix.toCoxeterSystem_simple]
    exact (triangleCoxeter hα).toCoxeterSystem.simple_mul_simple_self 1
  have hword : (triangleCoxeter hα).toCoxeterSystem.wordProd l₁ =
      (triangleCoxeter hα).toCoxeterSystem.wordProd l₂ := by
    have e02' : (triangleCoxeter hα).toCoxeterSystem.wordProd [0, 2] = j
        ((triangleCone α 0) * (triangleCone α 1)) := by
      rw [map_mul, hj0, hj1]
      simp only [CoxeterSystem.wordProd, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, CoxeterMatrix.toCoxeterSystem_simple]
      rw [mul_assoc, ← mul_assoc ((triangleCoxeter hα).simple 1), hs1, one_mul]
    calc (triangleCoxeter hα).toCoxeterSystem.wordProd l₁
        = j ((triangleCone α 0) * (h * (triangleCone α 1) * h⁻¹)) := by
          simp [hl₁, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_reverse,
            CoxeterSystem.wordProd_cons, el, hj0, hj1, mul_assoc]
      _ = j (g * ((triangleCone α 0) * (triangleCone α 1)) * g⁻¹) := by rw [hg]
      _ = _ := by
          rw [hl₂, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_append,
            CoxeterSystem.wordProd_reverse, em, e02', map_mul, map_mul, map_inv, map_mul]
  obtain ⟨k, hk⟩ := PolygonPlane.exists_matProd_eq_smul hn hne hword
  have hk2 : k ^ 2 = 1 := by
    have d := congrArg Matrix.det hk
    rw [Matrix.det_smul, Fintype.card_fin, PolygonPlane.det_matProd hn,
      PolygonPlane.det_matProd hn] at d
    have p1 : Even l₁.length := by simp [hl₁, Nat.even_add, hl]
    have p2 : Even l₂.length := by simp [hl₂, Nat.even_add, hm]
    rw [p1.neg_one_pow, p2.neg_one_pow, mul_one] at d
    exact d.symm
  have htr := congrArg Matrix.trace hk
  rw [m₁, trace_rotation_mul, Matrix.trace_smul, smul_eq_mul, m₂, ← hX] at htr
  -- the same trace at the vertices themselves
  have hPQ : form (n 0) (n 1) * form (n 1) (n 2) + form P Q = form (n 0) (n 2) := by
    have e := trace_rotation_mul (form (n 0) (n 1)) (form (n 1) (n 2)) P Q
    rw [hPdef, hQdef, ← toMat_mul_toMat, ← toMat_mul_toMat, mul_assoc, ← mul_assoc (toMat (n 1)),
      PolygonPlane.toMat_mul_self, hn.unit, one_smul, one_mul, PolygonPlane.trace_toMat_mul] at e
    linarith
  refine heq (le_antisymm hle ?_)
  have hcc := (angle_mem hα 2).2.2.2
  rcases sq_eq_one_iff.1 hk2 with rfl | rfl <;> linarith

end Manifold3.SeifertIsotopy
