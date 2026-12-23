/-
Sixteen tetrahedra glued to the boundary of the four-dimensional cross polytope.
-/
import Canon.Topology.ThreeManifold.IdealTriangulation
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The sixteen-cell as a gluing of tetrahedra

The boundary of the cross polytope in `ℝ⁴`, the points with `∑ |vᵢ| = 1`, is the union of sixteen
tetrahedra, one for each choice of four signs.  Sending the vertex `e₀` to infinity makes the
complement of the vertices an open subset of `ℝ³`, and each tetrahedron with a negative first
sign is then a linear image of the standard one.

The labels of the vertices of each tetrahedron are permuted by a family `π`; for the identity
family all face pairings keep the labels, so the gluing is ordered.

## Main definitions

* `SixteenCell.gluing π`: the gluing.
* `SixteenCell.chart π`: the map of the complement of the vertices into `ℝ³`, an embedding
  (`SixteenCell.isEmbedding_chart`).
-/

noncomputable section

open Set Topology

namespace SixteenCell

/-- The tetrahedra: four signs, `true` for `+`. -/
abbrev Cell : Type := Fin 4 → Bool

/-- The tetrahedron across the face on which the coordinate `i` vanishes. -/
def flip (i : Fin 4) (t : Cell) : Cell := Function.update t i !t i

lemma flip_flip : ∀ i t, flip i (flip i t) = t := by decide

lemma flip_ne : ∀ i t, flip i t ≠ t := by decide

variable (π : Cell → Equiv.Perm (Fin 4))

/-- Sixteen tetrahedra, `t` with its vertex `k` at the coordinate `π t k`. -/
def gluing : TetrahedralGluing Cell where
  partner f := (flip (π f.1 f.2) f.1, (π (flip (π f.1 f.2) f.1)).symm (π f.1 f.2))
  vertexMap f := (π (flip (π f.1 f.2) f.1))⁻¹ * π f.1
  partner_partner f := by
    rcases f with ⟨t, a⟩
    simp [flip_flip]
  partner_ne f h := flip_ne _ _ (congrArg Prod.fst h)
  vertexMap_self _ := rfl
  vertexMap_partner f := by
    rcases f with ⟨t, a⟩
    simp [flip_flip, mul_inv_rev]

/-- With unchanged labels the gluing is ordered. -/
lemma gluing_one_isOrdered : (gluing fun _ => 1).IsOrdered := fun f b c _ _ h => by
  simpa [gluing] using h

/-- The value of a sign. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma abs_sgn_mul (b : Bool) {r : ℝ} (hr : 0 ≤ r) : |sgn b * r| = r := by
  cases b <;> simp [sgn, abs_of_nonneg hr]

/-- The point of `ℝ⁴` of a point of a tetrahedron. -/
def point (x : Σ _ : Cell, stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ :=
  fun i => sgn (x.1 i) * (x.2 : Fin 4 → ℝ) ((π x.1).symm i)

lemma point_eq_of_glued (x y : Σ _ : Cell, stdSimplex ℝ (Fin 4))
    (h : (gluing π).Glued x y) : point π x = point π y := by
  obtain ⟨a, ha, ht, hc⟩ := h
  funext i
  have hk := hc ((π x.1).symm i)
  change flip (π x.1 a) x.1 = y.1 at ht
  simp only [gluing, Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Equiv.Perm.inv_def, ht] at hk
  rw [point, point, hk]
  rcases eq_or_ne i (π x.1 a) with rfl | hi
  · simp [ha]
  · rw [← ht, flip, Function.update_of_ne hi]

/-- The map of the glued space to `ℝ⁴`. -/
def toFour : (gluing π).space → Fin 4 → ℝ := Quot.lift (point π) (point_eq_of_glued π)

lemma continuous_toFour : Continuous (toFour π) :=
  continuous_quot_lift _ (continuous_sigma fun t => continuous_pi fun i => by
    exact ((continuous_apply (A := fun _ : Fin 4 => ℝ) ((π t).symm i)).comp
      continuous_subtype_val).const_mul (sgn (t i)))

/-- The sum of the absolute values of the coordinates is `1`. -/
lemma sum_abs_toFour (q : (gluing π).space) : ∑ i, |toFour π q i| = 1 := by
  induction q using Quot.ind with | _ x => ?_
  show ∑ i, |sgn (x.1 i) * (x.2 : Fin 4 → ℝ) ((π x.1).symm i)| = 1
  exact ((Finset.sum_congr rfl fun i _ => abs_sgn_mul _ (x.2.2.1 _)).trans
    (Equiv.sum_comp (π x.1).symm _)).trans x.2.2.2

/-- The point of the tetrahedron `t` with the absolute coordinates `a`. -/
def cellPoint (t : Cell) (a : stdSimplex ℝ (Fin 4)) : Σ _ : Cell, stdSimplex ℝ (Fin 4) :=
  ⟨t, ⟨fun k => (a : Fin 4 → ℝ) (π t k), fun _ => a.2.1 _,
    (Equiv.sum_comp (π t) _).trans a.2.2⟩⟩

@[local simp]
lemma cellPoint_apply (t : Cell) (a : stdSimplex ℝ (Fin 4)) (k : Fin 4) :
    ((cellPoint π t a).2 : Fin 4 → ℝ) k = (a : Fin 4 → ℝ) (π t k) :=
  rfl

lemma mk_cellPoint_flip (t : Cell) (a : stdSimplex ℝ (Fin 4)) {i : Fin 4}
    (hi : (a : Fin 4 → ℝ) i = 0) :
    Quot.mk (gluing π).Glued (cellPoint π t a) =
      Quot.mk (gluing π).Glued (cellPoint π (flip i t) a) :=
  Quot.sound ⟨(π t).symm i, by simpa using hi, by simp [gluing, cellPoint],
    fun c => by
      rw [cellPoint_apply, cellPoint_apply]
      simp [gluing, cellPoint]⟩

lemma mk_cellPoint_eq (a : stdSimplex ℝ (Fin 4)) (D : Finset (Fin 4)) :
    ∀ t t' : Cell, (∀ i ∈ D, (a : Fin 4 → ℝ) i = 0) → (∀ i, i ∉ D → t i = t' i) →
      Quot.mk (gluing π).Glued (cellPoint π t a) =
        Quot.mk (gluing π).Glued (cellPoint π t' a) := by
  induction D using Finset.induction_on with
  | empty => intro t t' _ h; rw [funext fun i => h i (by simp)]
  | insert i D _ ih =>
    intro t t' h0 h
    have hD : ∀ j ∈ D, (a : Fin 4 → ℝ) j = 0 := fun j hj => h0 j (Finset.mem_insert_of_mem hj)
    by_cases hi : t i = t' i
    · exact ih t t' hD fun j hj => by
        rcases eq_or_ne j i with rfl | hne
        · exact hi
        · exact h j (by simp [hne, hj])
    · rw [mk_cellPoint_flip π t a (h0 i (Finset.mem_insert_self i D))]
      refine ih _ t' hD fun j hj => ?_
      rcases eq_or_ne j i with rfl | hne
      · rw [flip, Function.update_self]
        revert hi
        cases t j <;> cases t' j <;> simp
      · rw [flip, Function.update_of_ne hne]
        exact h j (by simp [hne, hj])

lemma toFour_injective : Function.Injective (toFour π) := by
  intro q q' h
  induction q using Quot.ind with | _ x => ?_
  induction q' using Quot.ind with | _ y => ?_
  have hi : ∀ i, sgn (x.1 i) * (x.2 : Fin 4 → ℝ) ((π x.1).symm i) =
      sgn (y.1 i) * (y.2 : Fin 4 → ℝ) ((π y.1).symm i) := congrFun h
  let a : stdSimplex ℝ (Fin 4) := ⟨fun i => (x.2 : Fin 4 → ℝ) ((π x.1).symm i),
    fun _ => x.2.2.1 _, (Equiv.sum_comp (π x.1).symm _).trans x.2.2.2⟩
  have ha : ∀ i, (a : Fin 4 → ℝ) i = (y.2 : Fin 4 → ℝ) ((π y.1).symm i) := fun i =>
    (abs_sgn_mul (x.1 i) (x.2.2.1 ((π x.1).symm i))).symm.trans
      ((congrArg abs (hi i)).trans (abs_sgn_mul (y.1 i) (y.2.2.1 ((π y.1).symm i))))
  have hx : cellPoint π x.1 a = x :=
    Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun k =>
      (cellPoint_apply π x.1 a k).trans (congrArg _ ((π x.1).symm_apply_apply k)))))
  have hy : cellPoint π y.1 a = y :=
    Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun k =>
      ((cellPoint_apply π y.1 a k).trans (ha _)).trans
        (congrArg _ ((π y.1).symm_apply_apply k)))))
  rw [← hx, ← hy]
  refine mk_cellPoint_eq π a (Finset.univ.filter fun i => (a : Fin 4 → ℝ) i = 0) _ _
    (fun i hi => (Finset.mem_filter.1 hi).2) fun i hn => ?_
  have hne : (a : Fin 4 → ℝ) i ≠ 0 := fun e => hn (by simp [e])
  have hs := hi i
  rw [← ha i] at hs
  have := mul_right_cancel₀ hne hs
  revert this
  cases x.1 i <;> cases y.1 i <;> simp [sgn] <;> norm_num

/-- The stereographic map of the cross polytope from `e₀`. -/
def fromPole (v : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => v i.succ / (1 - max (v 0) 0) ^ 2

/-- Its inverse. -/
def toPole (w : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ :=
  Fin.cons ((min (∑ i, |w i|) 1 - 1) + (1 - (max (∑ i, |w i|) 1)⁻¹))
    fun i => w i / (max (∑ i, |w i|) 1) ^ 2

lemma continuous_toPole : Continuous toPole := by
  have h : ∀ w : EuclideanSpace ℝ (Fin 3), max (∑ i, |w i|) 1 ≠ 0 := fun w =>
    (lt_max_of_lt_right one_pos).ne'
  have hm : Continuous fun w : EuclideanSpace ℝ (Fin 3) => max (∑ i, |w i|) 1 := by fun_prop
  refine continuous_pi fun i => ?_
  induction i using Fin.cases with
  | zero =>
    simp only [toPole, Fin.cons_zero]
    exact ((by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin 3) =>
      min (∑ i, |w i|) 1 - 1)).add (continuous_const.sub (hm.inv₀ h))
  | succ i =>
    simp only [toPole, Fin.cons_succ]
    exact (by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin 3) => w i).div (hm.pow 2)
      fun w => pow_ne_zero _ (h w)

lemma toPole_fromPole {v : Fin 4 → ℝ} (hs : ∑ i, |v i| = 1) (h : v 0 < 1) :
    toPole (fromPole v) = v := by
  rw [Fin.sum_univ_succ] at hs
  have hr : ∑ i, |fromPole v i| = (1 - |v 0|) / (1 - max (v 0) 0) ^ 2 := by
    simp only [fromPole, abs_div, abs_of_nonneg (sq_nonneg (1 - max (v 0) 0)), ← Finset.sum_div]
    congr 1
    linarith
  funext i
  rcases le_or_gt (v 0) 0 with h0 | h0
  · have hr' : ∑ i, |fromPole v i| = 1 + v 0 := by
      rw [hr, max_eq_right h0, abs_of_nonpos h0]; ring
    induction i using Fin.cases with
    | zero => simp [toPole, hr', h0]
    | succ i =>
      simp only [toPole, Fin.cons_succ, hr', max_eq_right (show 1 + v 0 ≤ 1 by linarith)]
      simp [fromPole, max_eq_right h0]
  · have hne : 1 - v 0 ≠ 0 := by linarith
    have hr' : ∑ i, |fromPole v i| = (1 - v 0)⁻¹ := by
      rw [hr, max_eq_left h0.le, abs_of_pos h0]; field_simp
    have h1 : 1 ≤ (1 - v 0)⁻¹ := (one_le_inv₀ (by linarith)).2 (by linarith)
    induction i using Fin.cases with
    | zero => simp [toPole, hr', h1]
    | succ i =>
      simp only [toPole, Fin.cons_succ, hr', max_eq_left h1]
      simp only [fromPole, max_eq_left h0.le]
      field_simp

lemma toFour_zero_lt_one (z : ↥((gluing π).idealVerticesᶜ)) : toFour π z.1 0 < 1 := by
  have hs := sum_abs_toFour π z.1
  have h1 := Finset.single_le_sum (f := fun i => |toFour π z.1 i|) (fun i _ => abs_nonneg _)
    (Finset.mem_univ (0 : Fin 4))
  refine lt_of_le_of_ne ((le_abs_self _).trans (h1.trans hs.le)) fun h => z.2 ?_
  have hv : toFour π z.1 = Pi.single 0 1 := by
    funext i
    rcases eq_or_ne i 0 with rfl | hi
    · simpa using h
    · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0), h, abs_one] at hs
      have := (Finset.sum_eq_zero_iff_of_nonneg (f := fun k => |toFour π z.1 k|)
        fun k _ => abs_nonneg _).1 (by linarith : ∑ k ∈ Finset.univ.erase 0, |toFour π z.1 k| = 0) i
        (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
      simpa [hi] using this
  refine ⟨(fun _ => true, (π fun _ => true).symm 0), toFour_injective π ?_⟩
  rw [hv]
  funext i
  show point π _ i = _
  simp [point, sgn, Pi.single_apply]

/-- The complement of the vertices in `ℝ³`, the vertex `e₀` at infinity. -/
def chart : C(↥((gluing π).idealVerticesᶜ), EuclideanSpace ℝ (Fin 3)) where
  toFun z := fromPole (toFour π z.1)
  continuous_toFun := by
    have hc : Continuous fun z : ↥((gluing π).idealVerticesᶜ) => toFour π z.1 :=
      (continuous_toFour π).comp continuous_subtype_val
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    refine ((continuous_apply i.succ).comp hc).div
      ((continuous_const.sub (((continuous_apply 0).comp hc).max continuous_const)).pow 2)
      fun z => pow_ne_zero _ (sub_ne_zero.2 (max_lt (toFour_zero_lt_one π z) one_pos).ne')

/-- The chart is an embedding. -/
lemma isEmbedding_chart : IsEmbedding (chart π) := by
  have h : IsEmbedding fun z : ↥((gluing π).idealVerticesᶜ) => toFour π z.1 :=
    ((continuous_toFour π).isClosedEmbedding (toFour_injective π)).isEmbedding.comp
      IsEmbedding.subtypeVal
  refine IsEmbedding.of_comp (chart π).continuous continuous_toPole ?_
  convert h using 1
  exact funext fun z => toPole_fromPole (sum_abs_toFour π z.1) (toFour_zero_lt_one π z)

/-- On a tetrahedron with negative first sign and unchanged labels the chart is linear. -/
lemma chart_mk {t : Cell} (h0 : t 0 = false) (hπ : π t = 1) (x : stdSimplex ℝ (Fin 4))
    (hx : Quot.mk _ ⟨t, x⟩ ∈ (gluing π).idealVerticesᶜ) :
    chart π ⟨_, hx⟩ = WithLp.toLp 2 fun i : Fin 3 => sgn (t i.succ) * (x : Fin 4 → ℝ) i.succ := by
  show fromPole (point π ⟨t, x⟩) = _
  simp [fromPole, point, hπ, h0, sgn, Equiv.Perm.one_def]

end SixteenCell

end
