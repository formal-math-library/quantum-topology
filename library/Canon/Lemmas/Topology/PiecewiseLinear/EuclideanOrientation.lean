/-
The orientation of a complex in `ℝⁿ` by the signs of determinants.
-/
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Order.Basic

/-!
# Complexes of full dimension are oriented

In a complex in `ℝⁿ` two `n`-simplices with a common face of dimension `n - 1` lie on opposite
sides of it, so the signs of the determinants of the rows `(1, v i)` form an orientation.

* `Geometry.SimplicialComplex.euclideanOrientation`: this orientation.
* `Geometry.SimplicialComplex.euclideanOrientation_apply`: its values on `n`-simplices.
-/

noncomputable section

namespace Geometry.SimplicialComplex

open Set Filter Topology Matrix

variable {n : ℕ}

/-- The determinant of the rows `(1, v i)`. -/
def rowsDet (v : Fin (n + 1) → Fin n → ℝ) : ℝ :=
  (Matrix.of fun i => (Fin.cons 1 (v i) : Fin (n + 1) → ℝ)).det

theorem sum_smul_rows (v : Fin (n + 1) → Fin n → ℝ) (w : Fin (n + 1) → ℝ) (x : Fin n → ℝ)
    (hw : ∑ i, w i = 1) (hx : ∑ i, w i • v i = x) :
    ∑ i, w i • (Matrix.of fun i => (Fin.cons 1 (v i) : Fin (n + 1) → ℝ)) i = Fin.cons 1 x := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [Finset.sum_apply, hw]
  · simp [Finset.sum_apply, ← hx]

/-- Replacing the first point by a combination multiplies the determinant by its coefficient. -/
theorem rowsDet_cons_sum (b : Fin n → ℝ) (g : Fin n → Fin n → ℝ) (w : Fin (n + 1) → ℝ)
    (x : Fin n → ℝ) (hw : ∑ i, w i = 1)
    (hx : ∑ i, w i • (Fin.cons b g : Fin (n + 1) → Fin n → ℝ) i = x) :
    rowsDet (Fin.cons x g) = w 0 * rowsDet (Fin.cons b g) := by
  have h := Matrix.det_updateRow_sum
    (Matrix.of fun i => (Fin.cons 1 ((Fin.cons b g : Fin (n + 1) → Fin n → ℝ) i) :
      Fin (n + 1) → ℝ)) 0 w
  rw [sum_smul_rows _ w x hw hx, smul_eq_mul] at h
  rw [rowsDet, rowsDet, ← h]
  congr 1
  ext i j
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · simp

theorem rowsDet_ne_zero {v : Fin (n + 1) → Fin n → ℝ} (hv : AffineIndependent ℝ v) :
    rowsDet v ≠ 0 := by
  intro h
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  refine hw0 (funext fun i => ?_)
  have h0 : ∑ i, w i = 0 := by
    simpa [Matrix.vecMul, dotProduct] using congrFun hw 0
  refine affineIndependent_iff.1 hv Finset.univ w h0 (funext fun k => ?_) i (Finset.mem_univ i)
  simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using congrFun hw k.succ

theorem affineIndependent_of_isOrderedFace {K : SimplicialComplex ℝ (Fin n → ℝ)}
    {v : Fin (n + 1) → Fin n → ℝ} (hv : K.IsOrderedFace v) : AffineIndependent ℝ v := by
  have h := (K.indep hv.2).comp_embedding
    ⟨fun i => (⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i)⟩ : Finset.univ.image v),
      fun _ _ h => hv.1 (congrArg Subtype.val h)⟩
  exact h

/-- Two `n`-simplices on a common face lie on opposite sides of it. -/
theorem rowsDet_mul_neg {K : SimplicialComplex ℝ (Fin n → ℝ)} {a b : Fin n → ℝ}
    {g : Fin n → Fin n → ℝ} (hab : a ≠ b) (hg : Finset.univ.image g ∈ K.faces)
    (ha : K.IsOrderedFace (Fin.cons a g : Fin (n + 1) → Fin n → ℝ))
    (hb : K.IsOrderedFace (Fin.cons b g : Fin (n + 1) → Fin n → ℝ)) :
    rowsDet (Fin.cons a g) * rowsDet (Fin.cons b g) < 0 := by
  have hA := rowsDet_ne_zero (affineIndependent_of_isOrderedFace ha)
  have hB := rowsDet_ne_zero (affineIndependent_of_isOrderedFace hb)
  by_contra hsame
  replace hsame : 0 < rowsDet (Fin.cons a g) * rowsDet (Fin.cons b g) :=
    lt_of_le_of_ne (not_lt.1 hsame) (mul_ne_zero hA hB).symm
  set B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i => (Fin.cons 1 ((Fin.cons b g : Fin (n + 1) → Fin n → ℝ) i) :
      Fin (n + 1) → ℝ) with hBdef
  have hu : IsUnit B.det := hB.isUnit
  set w : Fin (n + 1) → ℝ := (Fin.cons 1 a : Fin (n + 1) → ℝ) ᵥ* B⁻¹ with hwdef
  have hwB : w ᵥ* B = Fin.cons 1 a := by
    rw [hwdef, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul B hu, Matrix.vecMul_one]
  have hw1 : ∑ i, w i = 1 := by
    simpa [B, Matrix.vecMul, dotProduct] using congrFun hwB 0
  have hwa : ∑ i, w i • (Fin.cons b g : Fin (n + 1) → Fin n → ℝ) i = a := funext fun k => by
    simpa [B, Matrix.vecMul, dotProduct, Finset.sum_apply] using congrFun hwB k.succ
  have hratio := rowsDet_cons_sum b g w a hw1 hwa
  have hw0 : 0 < w 0 := by
    rw [hratio, mul_assoc] at hsame
    exact (pos_iff_pos_of_mul_pos hsame).2 (mul_self_pos.2 hB)
  -- a point near the centre of the common face inside both simplices
  obtain ⟨i₀⟩ : Nonempty (Fin n) := by
    obtain ⟨x, hx⟩ := K.nonempty_of_mem_faces hg
    obtain ⟨i, -, -⟩ := Finset.mem_image.1 hx
    exact ⟨i⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast i₀.pos
  let α : ℝ → Fin (n + 1) → ℝ := fun ε => Fin.cons ε fun _ => (1 - ε) / n
  let β : ℝ → Fin (n + 1) → ℝ := fun ε => Fin.cons (ε * w 0) fun j => (1 - ε) / n + ε * w j.succ
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 ∧ ∀ j, 0 ≤ β ε j := by
    refine Filter.Eventually.and (nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one))
      (eventually_all.2 fun j => ?_)
    refine Fin.cases ?_ (fun k => ?_) j
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_nonneg (le_of_lt (mem_Ioi.1 hε)) hw0.le
    · have hc : ContinuousAt (fun ε : ℝ => (1 - ε) / n + ε * w k.succ) 0 := by fun_prop
      filter_upwards [nhdsWithin_le_nhds
        (hc.preimage_mem_nhds (Ioi_mem_nhds (a := 0) (by simpa using inv_pos.2 hn)))] with ε hε
      simpa [β] using le_of_lt (mem_Ioi.1 hε)
  obtain ⟨ε, ⟨hε1, hβ⟩, hε⟩ := (hev.and self_mem_nhdsWithin).exists
  replace hε : (0 : ℝ) < ε := hε
  set y : Fin n → ℝ := ∑ i, α ε i • (Fin.cons a g : Fin (n + 1) → Fin n → ℝ) i with hy
  have hα1 : ∑ i, α ε i = 1 := by
    simp [α, Fin.sum_univ_succ, Finset.card_univ, mul_div_cancel₀ _ hn.ne']
  have hyA : y ∈ convexHull ℝ (range (Fin.cons a g : Fin (n + 1) → Fin n → ℝ)) :=
    (convex_convexHull ℝ _).sum_mem (fun i _ => by
      refine Fin.cases ?_ (fun _ => ?_) i
      · simpa [α] using hε.le
      · simpa [α] using div_nonneg (sub_nonneg.2 hε1.le) hn.le) hα1
      fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩
  have hyβ : ∑ i, β ε i • (Fin.cons b g : Fin (n + 1) → Fin n → ℝ) i = y := by
    rw [hy]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, α, β, ← hwa, smul_add,
      Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
    abel
  have hβ1 : ∑ i, β ε i = 1 := by
    have h1 : w 0 + ∑ j : Fin n, w j.succ = 1 := by rwa [← Fin.sum_univ_succ]
    simp only [β, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hn.ne']
    linear_combination ε * h1
  have hyB : y ∈ convexHull ℝ (range (Fin.cons b g : Fin (n + 1) → Fin n → ℝ)) :=
    hyβ ▸ (convex_convexHull ℝ _).sum_mem (fun i _ => hβ i) hβ1
      fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩
  have hcoe : ∀ v : Fin (n + 1) → Fin n → ℝ,
      ((Finset.univ.image v : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) = range v := fun v => by
    simp
  have hmem := K.inter_subset_convexHull ha.2 hb.2 ⟨by rw [hcoe]; exact hyA, by rw [hcoe]; exact hyB⟩
  rw [hcoe, hcoe] at hmem
  have hG : y ∈ convexHull ℝ (range g) := by
    refine convexHull_mono ?_ hmem
    rintro x ⟨⟨i, rfl⟩, j, hj⟩
    revert hj
    refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
    · exact fun h => absurd h (by simpa using hab.symm)
    · exact fun h => ⟨l, by simpa using h⟩
    · exact fun _ => ⟨k, by simp⟩
    · exact fun _ => ⟨k, by simp⟩
  have hG' : y ∈ convexHull ℝ ((Finset.univ.image g : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
    simpa using hG
  rw [Finset.mem_convexHull'] at hG'
  obtain ⟨c, -, hc1, hcy⟩ := hG'
  have hginj : Function.Injective g := fun i j h =>
    Fin.succ_injective _ (ha.1 (by simpa using h))
  rw [Finset.sum_image fun i _ j _ h => hginj h] at hc1 hcy
  have e1 := rowsDet_cons_sum a g (α ε) y hα1 hy.symm
  have e2 := rowsDet_cons_sum a g (Fin.cons 0 fun i => c (g i)) y
    (by simpa [Fin.sum_univ_succ] using hc1) (by simpa [Fin.sum_univ_succ] using hcy)
  rw [e1] at e2
  simp [α, hA, hε.ne'] at e2

open Classical in
/-- The orientation of a complex in `ℝⁿ` by the sign of the determinant of the rows `(1, v i)`. -/
def euclideanOrientation (K : SimplicialComplex ℝ (Fin n → ℝ)) : K.Orientation n where
  toFun v := if K.IsOrderedFace v then if 0 < rowsDet v then 1 else -1 else 0
  toFun_eq_zero _ hv := if_neg hv
  toFun_eq_one_or v hv := by
    rw [if_pos hv]
    split_ifs <;> simp
  toFun_comp_perm v π := by
    have hiff : K.IsOrderedFace (v ∘ π) ↔ K.IsOrderedFace v := by
      have himg : Finset.univ.image (v ∘ π) = Finset.univ.image v := by
        rw [← Finset.image_image]
        simp
      exact and_congr ⟨fun h => by simpa [Function.comp_assoc] using h.comp π.symm.injective,
        fun h => h.comp π.injective⟩ (by rw [himg])
    by_cases hv : K.IsOrderedFace v
    · rw [if_pos (hiff.2 hv), if_pos hv]
      have hd : rowsDet (v ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℝ) * rowsDet v := by
        rw [rowsDet, rowsDet, ← Matrix.det_permute]
        rfl
      have hne := rowsDet_ne_zero (affineIndependent_of_isOrderedFace hv)
      rw [hd]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
      · simp [h]
      · rcases lt_or_gt_of_ne hne with h' | h'
        · simp [h, h', not_lt.2 h'.le]
        · simp [h, h', not_lt.2 h'.le]
    · rw [if_neg (hiff.not.2 hv), if_neg hv, mul_zero]
  opposite a b g hab hg ha hb := by
    rw [if_pos ha, if_pos hb]
    rcases mul_neg_iff.1 (rowsDet_mul_neg hab hg ha hb) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, not_lt.2 h2.le]
    · simp [h2, not_lt.2 h1.le]

/-- The sign of an `n`-simplex. -/
theorem euclideanOrientation_apply {K : SimplicialComplex ℝ (Fin n → ℝ)}
    {v : Fin (n + 1) → Fin n → ℝ} (hv : K.IsOrderedFace v) :
    0 < ((euclideanOrientation K).toFun v : ℝ) * rowsDet v := by
  have hne := rowsDet_ne_zero (affineIndependent_of_isOrderedFace hv)
  rcases lt_or_gt_of_ne hne with h | h
  · simp [euclideanOrientation, hv, not_lt.2 h.le, h]
  · simp [euclideanOrientation, hv, h]

end Geometry.SimplicialComplex
