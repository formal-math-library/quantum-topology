/-
Commutators of conjugates of cone powers in hyperbolic triangle groups.
-/
import Canon.Lemmas.GroupTheory.TriangleTorsion
import Canon.Lemmas.Manifold3.SeifertIsotopy.CommutatorTrace
import Canon.Lemmas.Manifold3.SeifertIsotopy.TriangleRigidity.Hyperbolic

/-!
# Commutators of rotations about different vertices

Rotations of the hyperbolic plane about points `P` and `R` have a commutator of trace
`2 + 4 z² w² (⟨P, R⟩² - ⟨P, P⟩ ⟨R, R⟩)`.  When `R` is in the orbit of the second vertex of a
triangle and `P` is the first vertex, the pairing is no nearer to zero than that of the vertices
themselves, so the last factor is positive: non-trivial powers of conjugates of different cones
have a commutator of infinite order, whatever the conjugators are.

## Main results

* `Manifold3.SeifertIsotopy.trace_commutator_rotation`
* `Manifold3.SeifertIsotopy.not_isOfFinOrder_commutator_conj_cone`
-/

open Matrix Real MirrorChamber
open PolygonPlane (form form_apply cross toMat matProd)
open scoped commutatorElement

namespace Manifold3.SeifertIsotopy

open NormalSurfaces.SeifertClass

/-- The determinant of a rotation. -/
theorem det_smul_one_add_toMat (s z : ℝ) (u : Fin 3 → ℝ) :
    (s • 1 + z • toMat u).det = s ^ 2 - z ^ 2 * form u u := by
  simp [toMat, form_apply, det_fin_two]
  ring

/-- The trace of the commutator of two rotations. -/
theorem trace_commutator_rotation {x z y w : ℝ} {u v : Fin 3 → ℝ}
    (hx : x ^ 2 - z ^ 2 * form u u = 1) (hy : y ^ 2 - w ^ 2 * form v v = 1) :
    ((x • 1 + z • toMat u) * (y • 1 + w • toMat v) * (x • 1 - z • toMat u) *
        (y • 1 - w • toMat v)).trace =
      2 + 4 * (z * w) ^ 2 * (form u v ^ 2 - form u u * form v v) := by
  simp [toMat, form_apply, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at hx hy ⊢
  linear_combination 2 * (y ^ 2 - w ^ 2 * (v 0 * v 0 + v 1 * v 1 - v 2 * v 2)) * hx + 2 * hy

/-- The powers of a rotation. -/
theorem cos_smul_one_add_pow {J : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ} (ht : sin t ≠ 0)
    (hJ : J * J = (-sin t ^ 2) • 1) (k : ℕ) :
    (cos t • 1 + J) ^ k = cos (k * t) • 1 + (sin (k * t) / sin t) • J := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_one_mul, cos_add, sin_add]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hJ]
    match_scalars <;> field_simp ; ring

/-- A repeated word. -/
theorem wordProd_flatten_replicate {B : Type*} {M : CoxeterMatrix B} (n : B → Fin 3 → ℝ)
    (l : List B) (k : ℕ) :
    M.toCoxeterSystem.wordProd (List.replicate k l).flatten =
        M.toCoxeterSystem.wordProd l ^ k ∧
      matProd n (List.replicate k l).flatten = matProd n l ^ k := by
  induction k with
  | zero => simp [matProd]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, CoxeterSystem.wordProd_append,
      PolygonPlane.matProd_append, ih.1, ih.2, pow_succ', pow_succ']
    exact ⟨rfl, rfl⟩

variable {α : Fin 3 → ℕ}

/-- The rotations of a cone power: a scalar plus a non-zero multiple of the vertex. -/
theorem exists_rotation_pow {p : ℕ} (hp : 2 ≤ p) {u : Fin 3 → ℝ}
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A = (-cos (π / p)) • 1 + toMat u) (hdet : A.det = 1)
    {k : ℕ} (hk : 0 < k) (hkp : k < p) :
    form u u = -sin (π / p) ^ 2 ∧
      ∃ x z : ℝ, z ≠ 0 ∧ x ^ 2 - z ^ 2 * form u u = 1 ∧ A ^ k = x • 1 + z • toMat u := by
  set a := π / p
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have ha : 0 < a ∧ a < π := ⟨div_pos pi_pos hp', div_lt_self pi_pos (by exact_mod_cast hp)⟩
  have hu : form u u = -sin a ^ 2 := by
    have := det_smul_one_add_toMat (-cos a) 1 u
    rw [one_smul, ← hA, hdet] at this
    linarith [sin_sq_add_cos_sq a]
  set t := π - a
  have hsin : sin t = sin a := sin_pi_sub a
  have hsin0 : sin t ≠ 0 := hsin ▸ (sin_pos_of_pos_of_lt_pi ha.1 ha.2).ne'
  have hJ : toMat u * toMat u = (-sin t ^ 2) • 1 := by
    rw [PolygonPlane.toMat_mul_self, hu, hsin]
  refine ⟨hu, cos (k * t), sin (k * t) / sin t, div_ne_zero (fun h => ?_) hsin0, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := sin_eq_zero_iff.1 h
    have hkey : ((k * (p - 1) : ℤ) : ℝ) = ((m * p : ℤ) : ℝ) := by
      push_cast
      refine mul_right_cancel₀ pi_ne_zero ?_
      have hpa : (p : ℝ) * a = π := mul_div_cancel₀ _ hp'.ne'
      calc (k : ℝ) * ((p : ℝ) - 1) * π = (k * t) * p := by
            linear_combination (k : ℝ) * hpa
        _ = _ := by rw [← hm]; ring
    have h1 : (p : ℤ) ∣ k := ⟨k - m, by linarith [Int.cast_inj.1 hkey, mul_sub (p : ℤ) k m]⟩
    exact absurd (Nat.le_of_dvd hk (Int.natCast_dvd_natCast.1 h1)) (by omega)
  · rw [hu, ← hsin, div_pow, mul_neg, div_mul_cancel₀ _ (pow_ne_zero _ hsin0)]
    linarith [sin_sq_add_cos_sq (k * t)]
  · rw [hA, ← cos_pi_sub a]
    exact cos_smul_one_add_pow hsin0 hJ k

/-- The commutator of powers of the first cone and of a conjugate of the second. -/
theorem not_isOfFinOrder_commutator_conj_zero_one (hα : ∀ i, 2 ≤ α i)
    (hsum : α 1 * α 2 + α 0 * α 2 + α 0 * α 1 < α 0 * α 1 * α 2) (h : OrbifoldGroup true 0 α)
    {m n : ℕ} (hm : 0 < m) (hm' : m < α 0) (hn : 0 < n) (hn' : n < α 1) :
    ¬ IsOfFinOrder ⁅triangleCone α 0 ^ m, h * triangleCone α 1 ^ n * h⁻¹⁆ := by
  intro hfin
  obtain ⟨nr, hsys, hP2, hQ0, e01, e12, e02⟩ := exists_hyperbolic_triangle hα hsum
  have hP0 := PolygonPlane.form_cross_right (nr 1) (nr 0)
  have hP1 := PolygonPlane.form_cross_left (nr 1) (nr 0)
  have hQ1 := PolygonPlane.form_cross_right (nr 2) (nr 1)
  have hQ2 := PolygonPlane.form_cross_left (nr 2) (nr 1)
  have hne := nonempty_chamber_of_vertices hsys hP0 hP1 hP2 hQ0 hQ1 hQ2
  obtain ⟨j, hj, hj0, hj1⟩ := exists_triangle_embedding hα
  obtain ⟨hle, -⟩ := exists_cone_powers_of_pairing_eq hsys hP0 hP1 hP2 hQ0 hQ1 hQ2 hj hj0 hj1 h
  obtain ⟨l, hl, el⟩ := exists_even_word hα hj0 hj1 h
  set P := cross (nr 1) (nr 0) with hPdef
  set Q := cross (nr 2) (nr 1) with hQdef
  set R := hsys.rep (j h) Q with hR
  have hll := PolygonPlane.matProd_mul_reverse hsys l
  have hmove : matProd nr l * toMat Q * matProd nr l.reverse = toMat R := by
    rw [hR, ← el, PolygonPlane.toMat_rep_wordProd hsys l Q, hl.neg_one_pow, one_smul]
  -- the two rotations
  have hA : matProd nr [0, 1] = (-cos (π / α 0)) • 1 + toMat P := by
    rw [hPdef, ← e01, ← toMat_mul_toMat]; simp [matProd]
  have hB : matProd nr [1, 2] = (-cos (π / α 1)) • 1 + toMat Q := by
    rw [hQdef, ← e12, ← toMat_mul_toMat]; simp [matProd]
  have hd : ∀ i k, (matProd nr [i, k]).det = 1 := fun i k => by
    rw [PolygonPlane.det_matProd hsys]; norm_num
  obtain ⟨hPP, x, z, hz, hxz, hAm⟩ := exists_rotation_pow (hα 0) hA (hd 0 1) hm hm'
  obtain ⟨hQQ, y, w, hw, hyw, hBn⟩ := exists_rotation_pow (hα 1) hB (hd 1 2) hn hn'
  have hRR : form R R = form Q Q := by
    have e := congrArg Matrix.det hmove
    rw [det_mul, det_mul, PolygonPlane.det_matProd hsys, PolygonPlane.det_matProd hsys,
      List.length_reverse, hl.neg_one_pow, one_mul, mul_one, PolygonPlane.det_toMat,
      PolygonPlane.det_toMat] at e
    linarith
  -- the pairing is no nearer to zero than that of the vertices
  have hPQ : form (nr 0) (nr 1) * form (nr 1) (nr 2) + form P Q = form (nr 0) (nr 2) := by
    have e := trace_rotation_mul (form (nr 0) (nr 1)) (form (nr 1) (nr 2)) P Q
    rw [hPdef, hQdef, ← toMat_mul_toMat, ← toMat_mul_toMat, mul_assoc,
      ← mul_assoc (toMat (nr 1)), PolygonPlane.toMat_mul_self, hsys.unit, one_smul, one_mul,
      PolygonPlane.trace_toMat_mul] at e
    linarith
  have hgap : form P P * form R R < form P R ^ 2 := by
    have hlt := angle_sum_lt hα hsum
    obtain ⟨ha0, -, hsa, -⟩ := angle_mem hα 0
    obtain ⟨hb0, -, hsb, -⟩ := angle_mem hα 1
    obtain ⟨hc0, -, -, -⟩ := angle_mem hα 2
    have hc := cos_lt_cos_of_nonneg_of_le_pi hc0.le
      (by linarith : π - (π / α 0 + π / α 1) ≤ π) (by linarith)
    rw [cos_pi_sub, cos_add] at hc
    rw [e01, e12, e02] at hPQ
    have hlow : sin (π / α 0) * sin (π / α 1) < -form P R := by linarith
    calc form P P * form R R = (sin (π / α 0) * sin (π / α 1)) ^ 2 := by
          rw [hRR, hPP, hQQ]; ring
      _ < (-form P R) ^ 2 := pow_lt_pow_left₀ hlow (mul_pos hsa hsb).le two_ne_zero
      _ = _ := neg_sq _
  -- the word of the commutator
  set uA := (List.replicate m [(0 : ZMod 3), 1]).flatten with huA
  set uB := l ++ (List.replicate n [(1 : ZMod 3), 2]).flatten ++ l.reverse with huB
  set cs := (triangleCoxeter hα).toCoxeterSystem
  have hwA : cs.wordProd uA = j (triangleCone α 0 ^ m) := by
    rw [huA, (wordProd_flatten_replicate nr _ _).1, map_pow, hj0]
    simp [CoxeterSystem.wordProd]
  have hwB : cs.wordProd uB = j (h * triangleCone α 1 ^ n * h⁻¹) := by
    rw [huB, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_append,
      CoxeterSystem.wordProd_reverse, el, (wordProd_flatten_replicate nr _ _).1, map_mul, map_mul,
      map_inv, map_pow, hj1]
    simp [CoxeterSystem.wordProd]
  have hMA : matProd nr uA = x • 1 + z • toMat P := by
    rw [huA, (wordProd_flatten_replicate (M := triangleCoxeter hα) nr _ _).2, hAm]
  have hMB : matProd nr uB = y • 1 + w • toMat R := by
    rw [huB, PolygonPlane.matProd_append, PolygonPlane.matProd_append,
      (wordProd_flatten_replicate (M := triangleCoxeter hα) nr _ _).2, hBn, mul_add, add_mul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, mul_one, hll, hmove]
  have hinv : ∀ (s r : ℝ) (v : Fin 3 → ℝ), s ^ 2 - r ^ 2 * form v v = 1 →
      (s • 1 + r • toMat v) * (s • 1 - r • toMat v) = 1 := fun s r v hv => by
    simp only [mul_sub, add_mul, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      PolygonPlane.toMat_mul_self]
    match_scalars <;> linarith
  have hyw' : y ^ 2 - w ^ 2 * form R R = 1 := hRR ▸ hyw
  have hMA' : matProd nr uA.reverse = x • 1 - z • toMat P :=
    left_inv_eq_right_inv (mul_eq_one_comm.1 (PolygonPlane.matProd_mul_reverse hsys uA))
      (hMA ▸ hinv x z P hxz)
  have hMB' : matProd nr uB.reverse = y • 1 - w • toMat R :=
    left_inv_eq_right_inv (mul_eq_one_comm.1 (PolygonPlane.matProd_mul_reverse hsys uB))
      (hMB ▸ hinv y w R hyw')
  set L := uA ++ uB ++ uA.reverse ++ uB.reverse with hL
  have hT : (matProd nr L).trace = 2 + 4 * (z * w) ^ 2 * (form P R ^ 2 - form P P * form R R) := by
    rw [hL, PolygonPlane.matProd_append, PolygonPlane.matProd_append, PolygonPlane.matProd_append,
      hMA, hMB, hMA', hMB', trace_commutator_rotation hxz hyw']
  have hT2 : 2 < (matProd nr L).trace := by
    have := mul_pos (show 0 < 4 * (z * w) ^ 2 by positivity) (sub_pos.2 hgap)
    linarith
  have hdL : (matProd nr L).det = 1 := by
    rw [PolygonPlane.det_matProd hsys]
    exact Even.neg_one_pow ⟨uA.length + uB.length, by simp [hL]; ring⟩
  obtain ⟨N, hN, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  have hword : cs.wordProd (List.replicate N L).flatten = cs.wordProd [] := by
    rw [(wordProd_flatten_replicate nr _ _).1, CoxeterSystem.wordProd_nil,
      show cs.wordProd L = j ⁅triangleCone α 0 ^ m, h * triangleCone α 1 ^ n * h⁻¹⁆ by
        rw [hL, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_append,
          CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_reverse,
          CoxeterSystem.wordProd_reverse, hwA, hwB, map_commutatorElement, commutatorElement_def],
      ← map_pow, hpow, map_one]
  obtain ⟨c, hc⟩ := PolygonPlane.exists_matProd_eq_smul hsys hne hword
  rw [(wordProd_flatten_replicate (M := triangleCoxeter hα) nr _ _).2] at hc
  rw [show matProd nr ([] : List (ZMod 3)) = 1 from rfl] at hc
  let f := (Complex.ofRealHom : ℝ →+* ℂ)
  obtain ⟨T, hT', hT''⟩ := TriangleTorsion.two_lt_trace_pow
    (M := f.mapMatrix (matProd nr L)) (by rw [← RingHom.map_det, hdL, map_one])
    (AddMonoidHom.map_trace f.toAddMonoidHom _).symm hT2 hN
  rw [← map_pow, show f.mapMatrix (matProd nr L ^ N) = f.mapMatrix (c • 1) from congrArg _ hc]
    at hT'
  have hc2 : c ^ 2 = 1 := by
    have d := congrArg Matrix.det hc
    rw [det_pow, hdL, one_pow, det_smul, det_one, Fintype.card_fin, mul_one] at d
    exact d.symm
  have hT3 : 2 * c = T := by
    have := congrArg Complex.re hT'
    simpa [f, trace_fin_two, two_mul] using this
  rcases sq_eq_one_iff.1 hc2 with rfl | rfl <;> linarith

/-- The commutator of powers of conjugates of one cone and the next. -/
theorem not_isOfFinOrder_commutator_conj_succ (hα : ∀ i, 2 ≤ α i)
    (hsum : α 1 * α 2 + α 0 * α 2 + α 0 * α 1 < α 0 * α 1 * α 2) (i : Fin 3) {m n : ℤ}
    (hm : ¬ (α i : ℤ) ∣ m) (hn : ¬ (α (i + 1) : ℤ) ∣ n) (u v : OrbifoldGroup true 0 α) :
    ¬ IsOfFinOrder
      ⁅u * triangleCone α i ^ m * u⁻¹, v * triangleCone α (i + 1) ^ n * v⁻¹⁆ := by
  set α' := fun t => α (i + t) with hα'
  have hcyc : ∀ s, (triangleCone α' s) * triangleCone α' (s + 1) * triangleCone α' (s + 2) = 1 := by
    have h0 : triangleCone α' 0 * triangleCone α' 1 * triangleCone α' 2 = 1 :=
      cone_mul_cone_mul_cone
    intro s
    fin_cases s
    · simpa using h0
    · show triangleCone α' 1 * triangleCone α' 2 * triangleCone α' 0 = 1
      exact mul_eq_one_comm.1 (by rwa [mul_assoc] at h0)
    · show triangleCone α' 2 * triangleCone α' 0 * triangleCone α' 1 = 1
      rw [mul_assoc]
      exact mul_eq_one_comm.1 h0
  obtain ⟨φ, hφ⟩ := exists_orbifold_hom (ε := true) (g := 0) (α := α)
    (G := OrbifoldGroup true 0 α')
    (Sum.elim (fun t => triangleCone α' (t - i)) fun p : Fin 0 × Bool => p.1.elim0)
    (fun t => by
      show triangleCone α' (t - i) ^ α t = 1
      have := cone_pow (α := α') (t - i)
      simpa [hα'] using this)
    (by
      have h := hcyc (-i)
      rw [show (-i : Fin 3) + 1 = 1 - i from neg_add_eq_sub i 1,
        show (-i : Fin 3) + 2 = 2 - i from neg_add_eq_sub i 2, ← zero_sub i] at h
      simpa [cone, surfaceWord, List.ofFn_succ, mul_assoc] using h)
  have hc : ∀ t, φ (triangleCone α t) = triangleCone α' (t - i) := fun t => by
    rw [hφ]; simp [cone]
  obtain ⟨k, hk, hk', hka⟩ := exists_lt_pow_eq_zpow (a := triangleCone α' 0)
    (by have := hα i; simp [hα']; omega) (cone_pow 0) (by simpa [hα'] using hm)
  obtain ⟨l, hl, hl', hlb⟩ := exists_lt_pow_eq_zpow (a := triangleCone α' 1)
    (by have := hα (i + 1); simp [hα']; omega) (cone_pow 1) (by simpa [hα'] using hn)
  intro hfin
  refine not_isOfFinOrder_commutator_conj_zero_one (α := α') (fun t => hα _)
    (by simp only [hα']; fin_cases i <;> simp <;> linarith) ((φ u)⁻¹ * φ v) hk hk' hl hl' ?_
  have := ((MulAut.conj (φ u)⁻¹).toMonoidHom.comp φ).isOfFinOrder hfin
  simpa [map_commutatorElement, hc, ← hka, ← hlb, mul_assoc] using this

/-- **Non-trivial powers of conjugates of two different cones of a hyperbolic triangle group
have a commutator of infinite order.** -/
theorem not_isOfFinOrder_commutator_conj_cone (hα : ∀ i, 2 ≤ α i)
    (hsum : α 1 * α 2 + α 0 * α 2 + α 0 * α 1 < α 0 * α 1 * α 2) {i j : Fin 3} (hij : i ≠ j)
    {m n : ℤ} (hm : ¬ (α i : ℤ) ∣ m) (hn : ¬ (α j : ℤ) ∣ n) (u v : OrbifoldGroup true 0 α) :
    ¬ IsOfFinOrder ⁅u * triangleCone α i ^ m * u⁻¹, v * triangleCone α j ^ n * v⁻¹⁆ := by
  have hcases : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ a = b + 1 := by decide
  rcases hcases i j hij with rfl | rfl
  · exact not_isOfFinOrder_commutator_conj_succ hα hsum i hm hn u v
  · rw [← commutatorElement_inv, isOfFinOrder_inv_iff]
    exact not_isOfFinOrder_commutator_conj_succ hα hsum j hn hm v u

end Manifold3.SeifertIsotopy
