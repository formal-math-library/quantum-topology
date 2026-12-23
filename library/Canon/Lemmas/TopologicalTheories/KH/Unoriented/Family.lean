/-
The family of a weighted grid with blocks for the unoriented skein cone, in characteristic two.
-/
import Canon.Lemmas.Dowlin.BlockGridWeights
import Canon.Lemmas.Dowlin.Family.Crossing
import Mathlib.Algebra.CharP.Two

/-!
# The family of a grid with blocks in characteristic two

At a block of a weighted grid with blocks, a scalar `g` and a variable `e` give the two choices
`(g, g + e, 1, 1)` and `(1, 1, g, g + e)` of the weights of the cells.  The potential is affine
in the variables, the slopes being the totals of the lower row with the left, respectively the
right, column, and at the value zero the gauge `g` on the states through the block intertwines
the choices.  So they form a family of matrix factorisations
(`FarTopology.KH.skewFamily`); interpolated with coefficient one it gives the unoriented skein
cone.

## Main declarations

* `FarTopology.KH.cornersWeight`, `FarTopology.KH.potential_cornersWeight`.
* `FarTopology.KH.skewValues`, `FarTopology.KH.skewSlope`, `FarTopology.KH.skewFamily`.
-/

open Finset Function Grid

noncomputable section

namespace FarTopology.KH

open Dowlin

variable {A B : Type*} [CommRing A] [CommRing B] {n k : ℕ} (G : BlockGrid A n k)

/-- The weights of a grid with the four values `v t` at the block `t`. -/
def cornersWeight (φ : A →+* B) (v : Fin k → B × B × B × B) : Fin n × Fin n → B :=
  (φ ∘ G.weight) * ∏ t, cornerWeight (G.point t) (v t)

/-- Changing the ring changes the values. -/
theorem map_cornersWeight {B' : Type*} [CommRing B'] (ψ : B →+* B') (φ : A →+* B)
    (v : Fin k → B × B × B × B) :
    ψ ∘ cornersWeight G φ v = cornersWeight G (ψ.comp φ)
      fun t => (ψ (v t).1, ψ (v t).2.1, ψ (v t).2.2.1, ψ (v t).2.2.2) := by
  funext x
  simp only [cornersWeight, comp_apply, Pi.mul_apply, Finset.prod_apply, map_mul, map_prod,
    map_cornerWeight, RingHom.comp_apply]

/-- The weight of a 2-chain, with the block `j` apart. -/
theorem cellWeight_cornersWeight (φ : A →+* B) (v : Fin k → B × B × B × B) (j : Fin k)
    (C : Fin n × Fin n → ℤ) :
    cellWeight (cornersWeight G φ v) C = cellWeight (cornerWeight (G.point j) (v j)) C *
      cellWeight ((φ ∘ G.weight) * ∏ t ∈ univ.erase j, cornerWeight (G.point t) (v t)) C := by
  rw [← cellWeight_mul, cornersWeight, ← mul_prod_erase univ _ (mem_univ j), mul_left_comm]

/-- In the lines of a block the weights are those of the block. -/
theorem cornersWeight_of_mem (φ : A →+* B) (v : Fin k → B × B × B × B) (j : Fin k)
    {x : Fin n × Fin n} (hx : x.1 ∈ pointCols (G.point j) ∨ x.2 ∈ pointRows (G.point j)) :
    cornersWeight G φ v x = φ (G.weight x) * cornerWeight (G.point j) (v j) x := by
  rw [cornersWeight, Pi.mul_apply, Finset.prod_apply, comp_apply,
    Fintype.prod_eq_single j fun t ht => G.cornerWeight_other j ht _ hx]

/-- In the lines of a block and outside it the weights are the given ones. -/
theorem offBlock_cornersWeight_of_mem (φ : A →+* B) (v : Fin k → B × B × B × B) (j : Fin k)
    {x : Fin n × Fin n} (hx : x.1 ∈ pointCols (G.point j) ∨ x.2 ∈ pointRows (G.point j)) :
    offBlock (cornersWeight G φ v) (G.point j) x = φ (G.weight x) := by
  by_cases hb : x.1 ∈ pointCols (G.point j) ∧ x.2 ∈ pointRows (G.point j)
  · rw [offBlock, if_pos (BlockGrid.mem_block_iff.2 hb), G.weight_eq_one j hb.1 hb.2, map_one]
  · rw [offBlock, if_neg (mt BlockGrid.mem_block_iff.1 hb), cornersWeight_of_mem G φ v j hx,
      cornerWeight_eq_one _ (not_and_or.1 hb), mul_one]

/-- Outside a block the weights do not depend on its values. -/
theorem offBlock_cornersWeight_congr (φ : A →+* B) {v v' : Fin k → B × B × B × B} (j : Fin k)
    (h : ∀ t, t ≠ j → v t = v' t) :
    offBlock (cornersWeight G φ v) (G.point j) = offBlock (cornersWeight G φ v') (G.point j) := by
  funext x
  simp only [offBlock]
  split_ifs with hb
  · rfl
  · simp only [cornersWeight, Pi.mul_apply, Finset.prod_apply, comp_apply]
    refine congrArg _ (prod_congr rfl fun t _ => ?_)
    rcases eq_or_ne t j with rfl | ht
    · rw [cornerWeight_eq_one _ (not_and_or.1 (mt BlockGrid.mem_block_iff.2 hb)),
        cornerWeight_eq_one _ (not_and_or.1 (mt BlockGrid.mem_block_iff.2 hb))]
    · rw [h t ht]

/-- The rows of a block outside it. -/
theorem rowProd_cornersWeight (φ : A →+* B) (v : Fin k → B × B × B × B) (j : Fin k) {i : Fin n}
    (hi : i ∈ pointRows (G.point j)) :
    rowProd (G.point j) (cornersWeight G φ v) i = φ (∏ x, G.weight (x, i)) := by
  rw [rowProd, map_prod]
  exact prod_congr rfl fun x _ => offBlock_cornersWeight_of_mem G φ v j (Or.inr hi)

/-- The columns of a block outside it. -/
theorem colProd_cornersWeight (φ : A →+* B) (v : Fin k → B × B × B × B) (j : Fin k) {i : Fin n}
    (hi : i ∈ pointCols (G.point j)) :
    colProd (G.point j) (cornersWeight G φ v) i = φ (∏ y, G.weight (i, y)) := by
  rw [colProd, map_prod]
  exact prod_congr rfl fun y _ => offBlock_cornersWeight_of_mem G φ v j (Or.inl hi)

/-- The four values at a block. -/
theorem cornersWeight_point (φ : A →+* B) (v : Fin k → B × B × B × B) (j : Fin k) :
    let z := G.point j
    let w := cornersWeight G φ v
    (w z, w (predCircle z.1, predCircle z.2), w (predCircle z.1, z.2), w (z.1, predCircle z.2)) =
      v j := by
  have h₁ := predCircle_ne G.two_le (G.point j).1
  have h₂ := predCircle_ne G.two_le (G.point j).2
  intro z w
  have hw : ∀ x : Fin n × Fin n, x.1 ∈ pointCols z → x.2 ∈ pointRows z →
      w x = cornerWeight z (v j) x := fun x h h' => by
    simp only [w, cornersWeight_of_mem G φ v j (Or.inl h), G.weight_eq_one j h h', map_one,
      one_mul, z]
  rw [hw _ (by simp [pointCols]) (by simp [pointRows]),
    hw _ (by simp [pointCols]) (by simp [pointRows]),
    hw _ (by simp [pointCols]) (by simp [pointRows]),
    hw _ (by simp [pointCols]) (by simp [pointRows])]
  simp [cornerWeight, z, h₁, h₂, h₁.symm, h₂.symm, Prod.ext_iff]

/-- **The potential** of the weights with given values at the blocks. -/
theorem potential_cornersWeight (φ : A →+* B) (v : Fin k → B × B × B × B) :
    potential (cornersWeight G φ v) = φ (potential G.weight) +
      ∑ t, ((φ (G.upperRow t) * ((v t).1 * (v t).2.2.1 - 1) +
          φ (G.lowerRow t) * ((v t).2.1 * (v t).2.2.2 - 1)) -
        (φ (G.rightCol t) * ((v t).1 * (v t).2.2.2 - 1) +
          φ (G.leftCol t) * ((v t).2.1 * (v t).2.2.1 - 1))) := by
  have hn := G.two_le
  have hrow : ∀ i, ∏ x, cornersWeight G φ v (x, i) = φ (∏ x, G.weight (x, i)) +
      ∑ t, φ (∏ x, G.weight (x, i)) * ((if i = (G.point t).2 then (v t).1 * (v t).2.2.1
        else if i = predCircle (G.point t).2 then (v t).2.1 * (v t).2.2.2 else 1) - 1) := by
    intro i
    simp only [cornersWeight, Pi.mul_apply, Finset.prod_apply, comp_apply, prod_mul_distrib,
      ← map_prod]
    rw [prod_comm]
    simp only [BlockGrid.prod_row_cornerWeight hn]
    have key := BlockGrid.prod_eq_one_add_sum (fun t => if i = (G.point t).2
        then (v t).1 * (v t).2.2.1
        else if i = predCircle (G.point t).2 then (v t).2.1 * (v t).2.2.2 else 1)
      fun t t' ht ht' => by_contra fun hne => ?_
    · rw [key, mul_add, mul_one, mul_sum]
    have hm : ∀ s, (if i = (G.point s).2 then (v s).1 * (v s).2.2.1
        else if i = predCircle (G.point s).2 then (v s).2.1 * (v s).2.2.2 else 1) ≠ 1 →
        i ∈ pointRows (G.point s) := fun s hs => by
      simp only [pointRows, mem_insert, mem_singleton]
      by_contra hno
      push Not at hno
      exact hs (by rw [if_neg hno.1, if_neg hno.2])
    exact disjoint_left.1 (G.rows_disjoint t t' hne) (hm t ht) (hm t' ht')
  have hcol : ∀ i, ∏ y, cornersWeight G φ v (i, y) = φ (∏ y, G.weight (i, y)) +
      ∑ t, φ (∏ y, G.weight (i, y)) * ((if i = (G.point t).1 then (v t).1 * (v t).2.2.2
        else if i = predCircle (G.point t).1 then (v t).2.1 * (v t).2.2.1 else 1) - 1) := by
    intro i
    simp only [cornersWeight, Pi.mul_apply, Finset.prod_apply, comp_apply, prod_mul_distrib,
      ← map_prod]
    rw [prod_comm]
    simp only [BlockGrid.prod_col_cornerWeight hn]
    have key := BlockGrid.prod_eq_one_add_sum (fun t => if i = (G.point t).1
        then (v t).1 * (v t).2.2.2
        else if i = predCircle (G.point t).1 then (v t).2.1 * (v t).2.2.1 else 1)
      fun t t' ht ht' => by_contra fun hne => ?_
    · rw [key, mul_add, mul_one, mul_sum]
    have hm : ∀ s, (if i = (G.point s).1 then (v s).1 * (v s).2.2.2
        else if i = predCircle (G.point s).1 then (v s).2.1 * (v s).2.2.1 else 1) ≠ 1 →
        i ∈ pointCols (G.point s) := fun s hs => by
      simp only [pointCols, mem_insert, mem_singleton]
      by_contra hno
      push Not at hno
      exact hs (by rw [if_neg hno.1, if_neg hno.2])
    exact disjoint_left.1 (G.cols_disjoint t t' hne) (hm t ht) (hm t' ht')
  have hr := fun t => BlockGrid.sum_mul_ite_two (predCircle_ne hn (G.point t).2)
    (fun i => φ (∏ x, G.weight (x, i))) ((v t).1 * (v t).2.2.1) ((v t).2.1 * (v t).2.2.2)
  have hc := fun t => BlockGrid.sum_mul_ite_two (predCircle_ne hn (G.point t).1)
    (fun i => φ (∏ y, G.weight (i, y))) ((v t).1 * (v t).2.2.2) ((v t).2.1 * (v t).2.2.1)
  simp only [potential, hrow, hcol, map_sum, map_sub]
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib,
    sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin k))),
    sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin k)))]
  simp only [hr, hc, BlockGrid.upperRow, BlockGrid.lowerRow, BlockGrid.leftCol,
    BlockGrid.rightCol, sum_sub_distrib, sum_add_distrib]
  ring

/-- The four values of a choice at a block, from the scalar `g` and the value `e`. -/
def skewValues (b : Bool) (g e : B) : B × B × B × B :=
  bif b then (1, 1, g, g + e) else (g, g + e, 1, 1)

/-- A change of rings acts on the values through its scalars. -/
theorem map_skewValues {B' : Type*} [CommRing B'] (ψ : B →+* B') (b : Bool) (g e : B) :
    (ψ (skewValues b g e).1, ψ (skewValues b g e).2.1, ψ (skewValues b g e).2.2.1,
      ψ (skewValues b g e).2.2.2) = skewValues b (ψ g) (ψ e) := by
  cases b <;> simp [skewValues]

/-- The derivative of the potential in the variable of a block, for the two choices. -/
def skewSlope (t : Fin k) : Bool → A
  | false => G.lowerRow t + G.leftCol t
  | true => G.lowerRow t + G.rightCol t

/-- The potential at the value zero of all variables, the same for all choices. -/
def skewPotential (g : Fin k → A) : A :=
  potential G.weight +
    ∑ t, (g t + 1) * (G.upperRow t + G.lowerRow t + G.leftCol t + G.rightCol t)

/-- The weights for the choices `c` and the values `e`, from the scalars `g`, in an algebra. -/
def skewWeightAt (φ : A →+* B) (g : Fin k → A) (c : Fin k → Bool) (e : Fin k → B) :
    Fin n × Fin n → B :=
  cornersWeight G φ fun t => skewValues (c t) (φ (g t)) (e t)

/-- Changing the ring changes the values. -/
theorem map_skewWeightAt {B' : Type*} [CommRing B'] (ψ : B →+* B') (φ : A →+* B)
    (g : Fin k → A) (c : Fin k → Bool) (e : Fin k → B) :
    ψ ∘ skewWeightAt G φ g c e = skewWeightAt G (ψ.comp φ) g c (ψ ∘ e) := by
  rw [skewWeightAt, map_cornersWeight, skewWeightAt]
  congr 1
  funext t
  exact map_skewValues ψ _ _ _

/-- **The potential is affine** in the variables of the blocks. -/
theorem potential_skewWeightAt [CharP B 2] (φ : A →+* B) (g : Fin k → A) (c : Fin k → Bool)
    (e : Fin k → B) : potential (skewWeightAt G φ g c e) =
      φ (skewPotential G g) + ∑ t, e t * φ (skewSlope G t (c t)) := by
  rw [skewWeightAt, potential_cornersWeight, skewPotential, map_add, map_sum, add_assoc,
    ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  cases c t <;> simp [skewValues, skewSlope, CharTwo.sub_eq_add] <;> ring

/-- The weights of the family, over polynomials in the variables of the blocks. -/
def skewFamilyWeight (g : Fin k → A) (c : Fin k → Bool) :
    Fin n × Fin n → MvPolynomial (Fin k) A :=
  skewWeightAt G MvPolynomial.C g c MvPolynomial.X

variable [CharP A 2]

/-- **The family of a grid with blocks for the skein cone.** -/
def skewFamily (g : Fin k → A) (S : SignAssignment n) :
    Family A k (Equiv.Perm (Fin n)) where
  mat c := weightedMatrix S (skewFamilyWeight G g c)
  omega := skewPotential G g
  slope := skewSlope G
  gauge j x := if x (G.point j).1 = (G.point j).2 then g j else 1
  sq c := by
    rw [weightedMatrix_mul_self S G.two_le, skewFamilyWeight, potential_skewWeightAt]
  intertwine c j := by
    refine Matrix.ext fun x y => ?_
    have hmap : ∀ b, (weightedMatrix S (skewFamilyWeight G g (update c j b))).map (substVar j 0) =
        weightedMatrix S (skewWeightAt G MvPolynomial.C g (update c j b)
          (update MvPolynomial.X j 0)) := by
      intro b
      refine (weightedMatrix_map S (substVar j 0).toRingHom _).trans (congrArg _ ?_)
      rw [skewFamilyWeight, map_skewWeightAt]
      congr 1
      · ext a; simp
      · funext i
        by_cases hi : i = j
        · subst hi; simp
        · simp [hi, substVar_X_of_ne hi]
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, hmap, hmap, weightedMatrix, weightedMatrix,
      rectMatrix_apply, rectMatrix_apply, mul_sum, sum_mul]
    refine sum_congr rfl fun r hr => ?_
    by_cases hy : r.tgt = y
    · rw [if_pos hy, if_pos hy, mul_smul_comm, smul_mul_assoc]
      congr 1
      have hx : r.src = x := (mem_filter.1 hr).2
      have hrest : ∀ b, (∏ t ∈ univ.erase j, cornerWeight (G.point t) (skewValues
          (update c j b t) (MvPolynomial.C (g t) : MvPolynomial (Fin k) A)
          (update MvPolynomial.X j 0 t))) = ∏ t ∈ univ.erase j, cornerWeight (G.point t)
            (skewValues (c t) (MvPolynomial.C (g t)) (MvPolynomial.X t)) := fun b =>
        prod_congr rfl fun t ht => by
          rw [update_of_ne (ne_of_mem_erase ht), update_of_ne (ne_of_mem_erase ht)]
      rw [skewWeightAt, skewWeightAt, cellWeight_cornersWeight G _ _ j,
        cellWeight_cornersWeight G _ _ j, hrest, hrest,
        cellWeight_cornerWeight G.two_le, cellWeight_cornerWeight G.two_le]
      have hb := congrArg (fun i : ℕ => (MvPolynomial.C (g j) : MvPolynomial (Fin k) A) ^ i)
        (balance_at_point (G.point j) r)
      simp only [pow_add, pow_ite, pow_one, pow_zero, hx, hy] at hb
      simp only [update_self, skewValues, cond_true, cond_false, add_zero, one_pow, one_mul,
        mul_one, apply_ite MvPolynomial.C, map_one]
      rw [← mul_assoc, ← mul_assoc, hb]
      ring
    · rw [if_neg hy, if_neg hy, mul_zero, zero_mul]

/-- The values of the family are weighted grid complexes. -/
theorem map_skewFamily_mat (g : Fin k → A) (S : SignAssignment n)
    (ψ : MvPolynomial (Fin k) A →+* B) (c : Fin k → Bool) :
    ((skewFamily G g S).mat c).map ψ =
      weightedMatrix S (skewWeightAt G (ψ.comp MvPolynomial.C) g c (ψ ∘ MvPolynomial.X)) := by
  rw [show (skewFamily G g S).mat c = weightedMatrix S (skewFamilyWeight G g c) from rfl,
    weightedMatrix_map, skewFamilyWeight, map_skewWeightAt]

/-- The square of the resolution at all blocks. -/
theorem totalOmega_skewFamily (g : Fin k → A) (S : SignAssignment n) (c : Fin k → Bool) :
    (skewFamily G g S).totalOmega 1 =
      potential (skewWeightAt G (RingHom.id A) g c fun t => skewSlope G t (!c t)) := by
  rw [potential_skewWeightAt]
  simp only [RingHom.id_apply]
  show skewPotential G g + ∑ t, 1 * skewSlope G t true * skewSlope G t false = _
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  cases c t <;> simp [mul_comm (skewSlope G t true)]

end FarTopology.KH

end
