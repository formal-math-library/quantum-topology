import Canon.Lemmas.Montesinos.Orientation.Lift
import Canon.Lemmas.Montesinos.Polygon.TraceZero

/-!
# The action of a polygon group on the ideal boundary

The matrix of trace zero of a unit normal acts on the projective line as an involution that
reverses the orientation and fixes the two ends of the line.  So a mirror system gives a faithful
action of its Coxeter group on the projective line by projective transformations, orientation
reversing exactly on words of odd length.  For the normal `tangentNormal t ((φ + π / 2) / 2)` the
ends are the directions at the angles `(φ ± δ) / 2`, `δ = arcsin (1 / t)`.

## Main results

* `PolygonPlane.boundaryAction`
* `PolygonPlane.exists_boundaryAction_eq_smul`
* `PolygonPlane.orderOf_simple_mul_simple`
* `PolygonPlane.boundaryAction_simple_fixed`
-/

noncomputable section

open MirrorChamber Real
open CrossRatioCocycle (area)
open FibredBoundary (Line areaFactor)
open scoped LinearAlgebra.Projectivization

namespace PolygonPlane

/-- A matrix as an endomorphism of the plane. -/
def planeMap (X : Matrix (Fin 2) (Fin 2) ℝ) : Module.End ℝ (ℝ × ℝ) where
  toFun v := (X 0 0 * v.1 + X 0 1 * v.2, X 1 0 * v.1 + X 1 1 * v.2)
  map_add' v w := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring

theorem planeMap_apply (X : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    planeMap X v = (X 0 0 * v.1 + X 0 1 * v.2, X 1 0 * v.1 + X 1 1 * v.2) :=
  rfl

theorem planeMap_mul (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    planeMap (X * Y) = planeMap X * planeMap Y := by
  refine LinearMap.ext fun v => ?_
  simp only [Module.End.mul_apply, planeMap_apply, Matrix.mul_apply, Fin.sum_univ_two]
  exact Prod.ext (by ring) (by ring)

theorem planeMap_one : planeMap 1 = 1 := by
  refine LinearMap.ext fun v => ?_
  simp [planeMap_apply]

/-- The involution of the plane of a unit normal. -/
def mirror {u : Fin 3 → ℝ} (hu : form u u = 1) : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ :=
  have h : planeMap (toMat u) * planeMap (toMat u) = 1 := by
    rw [← planeMap_mul, toMat_mul_self, hu, one_smul, planeMap_one]
  LinearEquiv.ofLinearMap (planeMap (toMat u)) (planeMap (toMat u)) h h

theorem mirror_apply {u : Fin 3 → ℝ} (hu : form u u = 1) (v : ℝ × ℝ) :
    mirror hu v = planeMap (toMat u) v :=
  rfl

theorem areaFactor_mirror {u : Fin 3 → ℝ} (hu : form u u = 1) : areaFactor (mirror hu) = -1 := by
  have h := hu
  rw [form_apply] at h
  simp only [areaFactor, area, mirror_apply, planeMap_apply, toMat, Matrix.of_apply,
    Matrix.cons_val']
  simp
  linear_combination -h

variable {B : Type*} {M : CoxeterMatrix B} {n : B → Fin 3 → ℝ}

/-- The projective transformation of a word. -/
def wordMap (hn : IsMirrorSystem form M n) (l : List B) : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ :=
  (l.map fun i => mirror (hn.unit i)).prod

theorem wordMap_apply (hn : IsMirrorSystem form M n) (l : List B) (v : ℝ × ℝ) :
    wordMap hn l v = planeMap (matProd n l) v := by
  induction l with
  | nil => simp [wordMap, matProd, planeMap_one]
  | cons i l ih =>
    simp only [wordMap, matProd, List.map_cons, List.prod_cons, planeMap_mul] at ih ⊢
    rw [LinearEquiv.mul_apply, Module.End.mul_apply, mirror_apply, ih]

theorem areaFactor_wordMap (hn : IsMirrorSystem form M n) (l : List B) :
    areaFactor (wordMap hn l) = (-1) ^ l.length := by
  induction l with
  | nil => simp [wordMap, FibredBoundary.areaFactor_one]
  | cons i l ih =>
    simp only [wordMap, List.map_cons, List.prod_cons] at ih ⊢
    rw [FibredBoundary.areaFactor_mul, areaFactor_mirror, ih, List.length_cons, pow_succ']

/-- The transformation of a word fixes every point exactly when the matrix is a scalar. -/
theorem wordMap_smul_eq_iff (hn : IsMirrorSystem form M n) (l : List B) :
    (∀ x : Line, wordMap hn l • x = x) ↔ ∃ c : ℝ, matProd n l = c • 1 := by
  set X := matProd n l with hX
  constructor
  · intro h
    have key : ∀ v : ℝ × ℝ, v ≠ 0 → ∃ a : ℝ, a • v = planeMap X v := fun v hv => by
      have e := h (Projectivization.mk ℝ v hv)
      rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff'] at e
      obtain ⟨a, ha⟩ := e
      exact ⟨a, ha.trans (wordMap_apply hn l v)⟩
    obtain ⟨a, ha⟩ := key (1, 0) (by simp)
    obtain ⟨b, hb⟩ := key (0, 1) (by simp)
    obtain ⟨c, hc⟩ := key (1, 1) (by simp)
    simp [planeMap_apply] at ha hb hc
    refine ⟨X 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]
  · rintro ⟨c, hc⟩ x
    induction x using Projectivization.ind with
    | h v hv =>
      rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
      refine ⟨c, ?_⟩
      show c • v = wordMap hn l v
      rw [wordMap_apply, ← hX, hc]
      ext <;> simp [planeMap_apply]

/-- The mirrors satisfy the relations on the projective line. -/
theorem isLiftable_mirror (hn : IsMirrorSystem form M n) (hne : (chamber form n).Nonempty) :
    M.IsLiftable fun i =>
      MulAction.toPermHom ((ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) Line (mirror (hn.unit i)) := by
  intro i j
  set l := (List.replicate (M i j) [i, j]).flatten with hl
  have h1 : M.toCoxeterSystem.wordProd l = 1 := by
    rw [← M.toCoxeterSystem.simple_mul_simple_pow i j, CoxeterSystem.wordProd, hl]
    simp [List.map_flatten, List.prod_flatten]
  have h2 : wordMap hn l = (mirror (hn.unit i) * mirror (hn.unit j)) ^ M i j := by
    simp [wordMap, hl, List.map_flatten, List.prod_flatten]
  rw [← map_mul, ← map_pow, ← h2]
  exact Equiv.ext ((wordMap_smul_eq_iff hn l).2 ((wordProd_eq_one_iff hn hne l).1 h1))

/-- The action of the Coxeter group of a mirror system on the projective line. -/
def boundaryAction (hn : IsMirrorSystem form M n) (hne : (chamber form n).Nonempty) :
    M.Group →* Equiv.Perm Line :=
  M.toCoxeterSystem.lift ⟨_, isLiftable_mirror hn hne⟩

variable (hn : IsMirrorSystem form M n) (hne : (chamber form n).Nonempty)

theorem boundaryAction_simple (i : B) (x : Line) :
    boundaryAction hn hne (M.simple i) x = mirror (hn.unit i) • x := by
  rw [boundaryAction, ← M.toCoxeterSystem_simple, M.toCoxeterSystem.lift_apply_simple]
  rfl

theorem boundaryAction_wordProd (l : List B) (x : Line) :
    boundaryAction hn hne (M.toCoxeterSystem.wordProd l) x = wordMap hn l • x := by
  induction l with
  | nil => simp [wordMap]
  | cons i l ih =>
    rw [CoxeterSystem.wordProd_cons, map_mul, Equiv.Perm.mul_apply, ih, M.toCoxeterSystem_simple,
      boundaryAction_simple, ← mul_smul]
    rfl

/-- Every element acts by a linear map whose determinant is the parity of its length. -/
theorem exists_boundaryAction_eq_smul (w : M.Group) :
    ∃ L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ, (∀ x, boundaryAction hn hne w x = L • x) ∧
      areaFactor L = (-1) ^ M.toCoxeterSystem.length w := by
  obtain ⟨l, hl, hw⟩ := M.toCoxeterSystem.exists_isReduced w
  refine ⟨wordMap hn l, fun x => ?_, ?_⟩
  · rw [hw, boundaryAction_wordProd]
  · rw [areaFactor_wordMap, hw, hl]

/-- **The order of the product of two generators** of a finite bond. -/
theorem orderOf_simple_mul_simple (hn : IsMirrorSystem form M n)
    (hne : (chamber form n).Nonempty) {i j : B} (h0 : M i j ≠ 0) :
    orderOf (M.simple i * M.simple j) = M i j := by
  have hpow : (M.simple i * M.simple j) ^ M i j = 1 := by
    simpa only [M.toCoxeterSystem_simple] using M.toCoxeterSystem.simple_mul_simple_pow i j
  refine (orderOf_eq_iff (Nat.pos_of_ne_zero h0)).2 ⟨hpow, fun k hk hk0 he => ?_⟩
  have hij : i ≠ j := fun e => by subst e; rw [M.diagonal] at hk; omega
  have h2 : 2 ≤ M i j := by have := M.off_diagonal i j hij; omega
  obtain ⟨x, hx⟩ := hne
  have h1 : n i ≠ n j := fun e => by
    have hc := hn.finite i j h0
    rw [e, hn.unit] at hc
    have := cos_nonneg_of_neg_pi_div_two_le_of_le
      (show -(π / 2) ≤ π / M i j by have : 0 ≤ π / (M i j : ℝ) := by positivity
                                    linarith [pi_pos])
      (div_le_div_of_nonneg_left pi_pos.le two_pos (by exact_mod_cast h2))
    linarith
  have h1' : n i ≠ -n j := fun e => by
    have := hx i
    rw [e, map_neg, LinearMap.neg_apply] at this
    linarith [hx j]
  have hp : (reflect form (n i) * reflect form (n j)) ^ k = 1 := by
    rw [← hn.rep_simple, ← hn.rep_simple, ← map_mul, ← map_pow, he, map_one]
  obtain ⟨a, ha0, hak, hc⟩ := exists_eq_neg_cos (hn.unit i) (hn.unit j) h1 h1' hk0.ne' hp
  rw [hn.finite i j h0, neg_inj] at hc
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hm : (1 : ℝ) ≤ M i j := by exact_mod_cast (by omega : 1 ≤ M i j)
  have e := injOn_cos (Set.mem_Icc.2 ⟨by positivity, div_le_self pi_pos.le hm⟩)
    (Set.mem_Icc.2 ⟨by positivity, by
      rw [div_le_iff₀ hkR, mul_comm π]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hak.le) pi_pos.le⟩) hc
  rw [div_eq_div_iff (by positivity) (by positivity)] at e
  have e' : (k : ℝ) = a * M i j := mul_left_cancel₀ pi_pos.ne' (by linear_combination e)
  have e'' : k = a * M i j := by exact_mod_cast e'
  have : M i j ≤ a * M i j := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- The point of the projective line in the direction `θ`. -/
def direction (θ : ℝ) : Line :=
  Projectivization.mk ℝ (cos θ, sin θ) fun h => by
    simp only [Prod.mk_eq_zero] at h
    nlinarith [sin_sq_add_cos_sq θ]

/-- **The ends of a mirror**: exactly two directions are fixed. -/
theorem boundaryAction_simple_fixed {t φ : ℝ} (ht : 1 < t) {i : B}
    (hi : n i = tangentNormal t ((φ + π / 2) / 2)) (x : Line) :
    boundaryAction hn hne (M.simple i) x = x ↔
      x = direction ((φ + arcsin (1 / t)) / 2) ∨ x = direction ((φ - arcsin (1 / t)) / 2) := by
  have ht0 : 0 < t := by linarith
  set δ := arcsin (1 / t) with hδ
  set q := √(t ^ 2 - 1) with hq
  have ha : 0 < 1 / t ∧ 1 / t < 1 := ⟨one_div_pos.2 ht0, (div_lt_one ht0).2 ht⟩
  have hs : t * sin δ = 1 := by
    rw [hδ, sin_arcsin (by linarith [ha.1]) ha.2.le]
    field_simp
  have hcd : t * cos δ = q := by
    have hcos : 0 ≤ t * cos δ := mul_nonneg ht0.le (cos_arcsin_nonneg _)
    rw [hq, ← sqrt_sq hcos]
    congr 1
    linear_combination t ^ 2 * sin_sq_add_cos_sq δ - (t * sin δ + 1) * hs
  have hU : ∀ v, mirror (hn.unit i) v =
      (t * sin φ * v.1 + (-(t * cos φ) - q) * v.2, (-(t * cos φ) + q) * v.1 - t * sin φ * v.2) := by
    intro v
    rw [mirror_apply, planeMap_apply, hi]
    have e1 : cos (2 * ((φ + π / 2) / 2)) = -sin φ := by
      rw [← cos_add_pi_div_two]; ring_nf
    have e2 : sin (2 * ((φ + π / 2) / 2)) = cos φ := by
      rw [← sin_add_pi_div_two]; ring_nf
    simp only [toMat, tangentNormal, e1, e2, ← hq, Matrix.of_apply, Matrix.cons_val]
    exact Prod.ext (by ring) (by ring)
  rw [boundaryAction_simple]
  have hfix : ∀ θ ε : ℝ, φ = 2 * θ - ε * δ → ε * ε = 1 →
      mirror (hn.unit i) • direction θ = direction θ ∧
        mirror (hn.unit i) (cos θ, sin θ) = (-ε) • (cos θ, sin θ) := by
    intro θ ε hφ hε
    have h : mirror (hn.unit i) (cos θ, sin θ) = (-ε) • (cos θ, sin θ) := by
      have h1 : cos (φ - θ) = cos θ * cos δ + ε * (sin θ * sin δ) := by
        rw [show φ - θ = θ - ε * δ by linarith]
        rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> simp [cos_add, sub_eq_add_neg]
      have h2 : sin (φ - θ) = sin θ * cos δ - ε * (cos θ * sin δ) := by
        rw [show φ - θ = θ - ε * δ by linarith]
        rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> simp [sin_add, sub_eq_add_neg]
      rw [cos_sub] at h1
      rw [sin_sub] at h2
      rw [hU, Prod.smul_mk]
      refine Prod.ext ?_ ?_ <;> simp only [smul_eq_mul]
      · linear_combination t * h2 + sin θ * hcd - ε * cos θ * hs
      · linear_combination -t * h1 - cos θ * hcd - ε * sin θ * hs
    refine ⟨?_, h⟩
    rw [direction, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨-ε, h.symm⟩
  obtain ⟨p, p'⟩ := hfix ((φ + δ) / 2) 1 (by ring) (one_mul 1)
  obtain ⟨m, m'⟩ := hfix ((φ - δ) / 2) (-1) (by ring) (by norm_num)
  have hne' : direction ((φ + δ) / 2) ≠ direction ((φ - δ) / 2) := by
    intro e
    rw [direction, direction, Projectivization.mk_eq_mk_iff'] at e
    obtain ⟨a, ha⟩ := e
    rw [← ha, map_smul, m'] at p'
    have := congrArg (fun v : ℝ × ℝ => v.1 * cos ((φ - δ) / 2) + v.2 * sin ((φ - δ) / 2)) p'
    have h0 := congrArg (fun v : ℝ × ℝ => v.1 ^ 2 + v.2 ^ 2) ha
    simp [mul_pow] at this h0
    nlinarith [sin_sq_add_cos_sq ((φ + δ) / 2), sin_sq_add_cos_sq ((φ - δ) / 2)]
  obtain ⟨a, b, -, hab⟩ := FibredBoundary.exists_fixed_line_pair (mirror (hn.unit i))
    (by rw [areaFactor_mirror]; norm_num)
  rw [hab]
  rcases (hab _).1 p with rfl | rfl <;> rcases (hab _).1 m with e | e
  exacts [absurd e.symm hne', by rw [e], by rw [e]; exact or_comm, absurd e.symm hne']

end PolygonPlane

end
