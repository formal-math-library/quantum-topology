/-
The bound of Hass, Lagarias and Pippenger on the minimal vertex solutions of the Haken cone.
-/
import Canon.NormalSurface.Cone
import Canon.Lemmas.NormalSurface.DiscCut
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-!
# Coordinates of minimal vertex solutions

Lemma 6.1 (1) of Hass, Lagarias and Pippenger: every coordinate of a minimal vertex solution of
the Haken cone of a complex with `t` tetrahedra is at most `2 ^ (7 * t - 1)`
(`NormalSurface.IsMinimalVertexSolution.le_two_pow`).  Their Lemma 6.2 (1): there are at most
`2 ^ (7 * t)` minimal vertex solutions (`NormalSurface.ncard_isMinimalVertexSolution_le`), because
a minimal vertex solution is determined by the set of its vanishing coordinates.

The proof is the one of the source.  The cone is cut out of the nonnegative orthant of `ℝᵐ`,
`m = 7 * t`, by the matching equations, whose coefficient vectors are integral of squared length
at most `4`.  A minimal vertex solution `v` spans the space of the solutions of the equations
that vanish wherever `v` does (`NormalSurface.IsMinimalVertexSolution.exists_eq_smul_of_rows`),
so some of these equations and conditions, with one unit vector `e k`, `v k ≠ 0`, are the rows of
an invertible integral matrix `A` (`NormalSurface.IsMinimalVertexSolution.exists_matrix`).  By
Cramer's rule the column of the adjugate of `A` at the row `e k` is an integral vector on the line
of `v`, and its entries are determinants with one row a unit vector, at most `2 ^ (m - 1)` in
absolute value by Hadamard's inequality (`NormalSurface.abs_det_le_prod_sqrt`,
`NormalSurface.abs_det_le_two_pow`); it is a multiple of `v` by a nonzero integer
(`NormalSurface.IsMinimalVertexSolution.le_two_pow_of_rows`).
-/

open Finset

namespace NormalSurface

/-- **Hadamard's inequality**: the determinant of a real square matrix is bounded by the product
of the Euclidean norms of its rows. -/
theorem abs_det_le_prod_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    |A.det| ≤ ∏ i, Real.sqrt (∑ j, A i j ^ 2) := by
  classical
  -- reduce to `Fin n`
  obtain ⟨n, ⟨e⟩⟩ : ∃ n : ℕ, Nonempty (ι ≃ Fin n) := ⟨_, ⟨Fintype.equivFin ι⟩⟩
  have key : ∀ B : Matrix (Fin n) (Fin n) ℝ, |B.det| ≤ ∏ i, Real.sqrt (∑ j, B i j ^ 2) := by
    intro B
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨by simp⟩
    let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
      EuclideanSpace.basisFun (Fin n) ℝ
    let o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) := b.toBasis.orientation
    have h1 := o.abs_volumeForm_apply_le fun i => WithLp.toLp 2 (B i)
    rw [o.volumeForm_robust' b] at h1
    have h2 : b.toBasis.det (fun i => WithLp.toLp 2 (B i)) = B.det := by
      rw [Module.Basis.det_apply, ← Matrix.det_transpose]
      congr 1
    rw [h2] at h1
    refine h1.trans (le_of_eq (Finset.prod_congr rfl fun i _ => ?_))
    rw [EuclideanSpace.norm_eq]
    simp
  have h := key (Matrix.reindex e e A)
  rw [Matrix.det_reindex_self] at h
  refine h.trans (le_of_eq ?_)
  rw [← e.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← e.sum_comp]
  simp

/-- The determinant of an integral square matrix whose rows have squared length at most `4`, and
one of them at most `1`, is at most `2 ^ (m - 1)` in absolute value, `m` being the size. -/
theorem abs_det_le_two_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) (r₀ : ι)
    (h0 : ∑ j, A r₀ j ^ 2 ≤ 1) (h : ∀ r, ∑ j, A r j ^ 2 ≤ 4) :
    |A.det| ≤ 2 ^ (Fintype.card ι - 1) := by
  have h1 := abs_det_le_prod_sqrt (A.map (Int.cast : ℤ → ℝ))
  have h2 : (A.map (Int.cast : ℤ → ℝ)).det = ((A.det : ℤ) : ℝ) := by
    rw [Int.cast_det]
  have hsum : ∀ r, ∑ j, (A.map (Int.cast : ℤ → ℝ)) r j ^ 2 = ((∑ j, A r j ^ 2 : ℤ) : ℝ) := by
    intro r
    push_cast
    rfl
  have h3 : ∏ i, Real.sqrt (∑ j, (A.map (Int.cast : ℤ → ℝ)) i j ^ 2) ≤
      ∏ i, (if i = r₀ then (1 : ℝ) else 2) := by
    refine Finset.prod_le_prod (fun i _ => Real.sqrt_nonneg _) fun i _ => ?_
    rw [hsum, Real.sqrt_le_iff]
    split_ifs with hi
    · subst hi
      exact ⟨zero_le_one, by exact_mod_cast h0⟩
    · exact ⟨zero_le_two, by exact_mod_cast (h i).trans (by norm_num)⟩
  have h4 : ∏ i, (if i = r₀ then (1 : ℝ) else 2) = 2 ^ (Fintype.card ι - 1) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    rw [Finset.filter_ne' Finset.univ r₀, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
  have h5 : |((A.det : ℤ) : ℝ)| ≤ 2 ^ (Fintype.card ι - 1) := by
    rw [← h2, ← h4]
    exact h1.trans h3
  exact_mod_cast h5

/-- In a cone cut out of the nonnegative orthant by integral linear equations, a vector that
satisfies the equations and vanishes wherever a minimal vertex solution `v` vanishes is a multiple
of `v`. -/
theorem IsMinimalVertexSolution.exists_eq_smul_of_rows {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (ι → ℝ)} (R : Set (ι → ℤ))
    (hC : ∀ x : ι → ℝ, x ∈ C ↔ (∀ i, 0 ≤ x i) ∧ ∀ a ∈ R, ∑ j, (a j : ℝ) * x j = 0)
    {v : ι → ℤ} (hv : IsMinimalVertexSolution C v) (y : ι → ℝ)
    (hyR : ∀ a ∈ R, ∑ j, (a j : ℝ) * y j = 0) (hy0 : ∀ i, v i = 0 → y i = 0) :
    ∃ μ : ℝ, y = μ • fun i => (v i : ℝ) := by
  obtain ⟨-, hface, -⟩ := hv
  have hvC : (fun i => (v i : ℝ)) ∈ C :=
    hface.le (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨hvnn, hvrows⟩ := (hC _).mp hvC
  have hvnn' : ∀ i, 0 ≤ v i := fun i => by exact_mod_cast hvnn i
  have hsum : 0 ≤ ∑ j, |y j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hεy : ∀ j, (1 + ∑ j, |y j|)⁻¹ * |y j| ≤ 1 := by
    intro j
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    have := Finset.single_le_sum (fun j _ => abs_nonneg (y j)) (Finset.mem_univ j)
    linarith
  have hmem : ∀ σ : ℝ, |σ| = 1 →
      (fun i => (v i : ℝ)) + (σ * (1 + ∑ j, |y j|)⁻¹) • y ∈ C := by
    intro σ hσ
    rw [hC]
    refine ⟨fun j => ?_, fun a ha => ?_⟩
    · by_cases hj : v j = 0
      · simp [hj, hy0 j hj]
      · have h1 : (1 : ℝ) ≤ v j := by
          have : 1 ≤ v j := by have := hvnn' j; omega
          exact_mod_cast this
        have h2 : |σ * (1 + ∑ j, |y j|)⁻¹ * y j| ≤ 1 := by
          rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos (by positivity)]
          exact hεy j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [neg_abs_le (σ * (1 + ∑ j, |y j|)⁻¹ * y j)]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      rw [hvrows a ha, zero_add]
      have : ∑ j, (a j : ℝ) * (σ * (1 + ∑ j, |y j|)⁻¹ * y j) =
          σ * (1 + ∑ j, |y j|)⁻¹ * ∑ j, (a j : ℝ) * y j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, hyR a ha, mul_zero]
  have h1 := hmem 1 (by simp)
  have h2 := hmem (-1) (by simp)
  have h3 : (1 : ℝ) • ((fun i => (v i : ℝ)) + (1 * (1 + ∑ j, |y j|)⁻¹) • y) +
      ((fun i => (v i : ℝ)) + (-1 * (1 + ∑ j, |y j|)⁻¹) • y) ∈
        PointedCone.hull ℝ {fun i => (v i : ℝ)} := by
    refine mem_hull_singleton.mpr ⟨2, by norm_num, ?_⟩
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨c, -, hcv⟩ := mem_hull_singleton.mp (hface.mem_of_smul_add_mem h1 h2 one_pos h3)
  refine ⟨(c - 1) * (1 + ∑ j, |y j|), ?_⟩
  ext j
  have h4 := congrFun hcv j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] at h4 ⊢
  have hpos : (0 : ℝ) < 1 + ∑ j, |y j| := by positivity
  field_simp at h4
  linarith

/-- A minimal vertex solution `v` of a cone cut out of the nonnegative orthant by integral linear
equations is the kernel of an invertible integral matrix with one row replaced: there are an
invertible square matrix `A` and a row `r₀` such that the row `r₀` is a unit vector `e k` with
`v k ≠ 0`, and every other row is one of the equations or a unit vector `e i` with `v i = 0`. -/
theorem IsMinimalVertexSolution.exists_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : PointedCone ℝ (ι → ℝ)} (R : Set (ι → ℤ))
    (hC : ∀ x : ι → ℝ, x ∈ C ↔ (∀ i, 0 ≤ x i) ∧ ∀ a ∈ R, ∑ j, (a j : ℝ) * x j = 0)
    {v : ι → ℤ} (hv : IsMinimalVertexSolution C v) :
    ∃ (A : Matrix ι ι ℤ) (r₀ k : ι), A.det ≠ 0 ∧ v k ≠ 0 ∧ A r₀ = Pi.single k 1 ∧
      ∀ r, r ≠ r₀ → A r ∈ R ∨ ∃ i, v i = 0 ∧ A r = Pi.single i 1 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv.1 (funext hcon)
  -- the integral vectors at hand, and their real forms
  let c : (ι → ℤ) → ι → ℝ := fun a j => (a j : ℝ)
  let S : Set (ι → ℤ) := insert (Pi.single k 1) (R ∪ {a | ∃ i, v i = 0 ∧ a = Pi.single i 1})
  have hk0 : c (Pi.single k 1) ≠ 0 := by
    intro h
    have := congrFun h k
    simp [c] at this
  obtain ⟨b, hbt, hsb, htb, hbli⟩ := exists_linearIndepOn_extension
    (LinearIndepOn.singleton (R := ℝ) hk0)
    (Set.singleton_subset_iff.mpr (Set.mem_insert _ _) : {Pi.single k 1} ⊆ S)
  -- the chosen vectors span the space
  have hspan : Submodule.span ℝ (c '' b) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    have hfS : ∀ a ∈ S, ∑ j, (a j : ℝ) * f (fun j' => if j = j' then 1 else 0) = 0 := by
      intro a ha
      have h1 : f (c a) = 0 := hf (htb (Set.mem_image_of_mem c ha))
      rw [LinearMap.pi_apply_eq_sum_univ] at h1
      simpa [c] using h1
    obtain ⟨μ, hμ⟩ := hv.exists_eq_smul_of_rows R hC
      (fun j => f (fun j' => if j = j' then 1 else 0))
      (fun a ha => hfS a (Set.mem_insert_of_mem _ (Or.inl ha)))
      (fun i hi => by
        have := hfS (Pi.single i 1) (Set.mem_insert_of_mem _ (Or.inr ⟨i, hi, rfl⟩))
        simpa [Pi.single_apply] using this)
    have hkf : f (fun j' => if k = j' then 1 else 0) = 0 := by
      have := hfS (Pi.single k 1) (Set.mem_insert _ _)
      simpa [Pi.single_apply] using this
    have hμ0 : μ = 0 := by
      have := congrFun hμ k
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [hkf] at this
      have hvk : (v k : ℝ) ≠ 0 := by exact_mod_cast hk
      exact (mul_eq_zero.mp this.symm).resolve_right hvk
    apply hf0
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ]
    have hz : ∀ j, f (fun j' => if j = j' then 1 else 0) = 0 := by
      intro j
      have := congrFun hμ j
      simpa [hμ0] using this
    simp [hz]
  -- index the chosen vectors by `ι`
  have hli : LinearIndependent ℝ fun x : ↥b => c x := hbli
  let B : Module.Basis ↥b ℝ (ι → ℝ) := Module.Basis.mk hli (by
    have : Set.range (fun x : ↥b => c x) = c '' b := by
      ext y
      simp
    rw [this]
    exact hspan.ge)
  let e : ι ≃ ↥b := (Pi.basisFun ℝ ι).indexEquiv B
  refine ⟨Matrix.of fun r => (e r : ι → ℤ), e.symm ⟨Pi.single k 1, hsb rfl⟩, k, ?_, hk, ?_,
    fun r hr => ?_⟩
  · -- the rows are linearly independent over the reals
    have hli' : LinearIndependent ℝ
        ((Matrix.of fun r => (e r : ι → ℤ)).map (Int.cast : ℤ → ℝ)).row :=
      hli.comp e e.injective
    have h2 := (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hli')
    intro h0
    have h3 : ((Matrix.of fun r => (e r : ι → ℤ)).map (Int.cast : ℤ → ℝ)).det =
        (((Matrix.of fun r => (e r : ι → ℤ)).det : ℤ) : ℝ) := by
      rw [Int.cast_det]
    rw [h3, h0, Int.cast_zero] at h2
    exact not_isUnit_zero h2
  · change ((e (e.symm ⟨Pi.single k 1, hsb rfl⟩) : ↥b) : ι → ℤ) = Pi.single k 1
    rw [Equiv.apply_symm_apply]
  · have h1 : (e r : ι → ℤ) ∈ S := hbt (e r).2
    rcases h1 with h1 | h1
    · exfalso
      apply hr
      rw [Equiv.eq_symm_apply]
      exact Subtype.ext h1
    · exact h1

/-- **Lemma 6.1 (1) of Hass, Lagarias and Pippenger**, in general form: in a cone cut out of the
nonnegative orthant of `ℝᵐ` by integral linear equations whose coefficient vectors have squared
length at most `4`, the coordinates of a minimal vertex solution are at most `2 ^ (m - 1)`. -/
theorem IsMinimalVertexSolution.le_two_pow_of_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : PointedCone ℝ (ι → ℝ)} (R : Set (ι → ℤ))
    (hC : ∀ x : ι → ℝ, x ∈ C ↔ (∀ i, 0 ≤ x i) ∧ ∀ a ∈ R, ∑ j, (a j : ℝ) * x j = 0)
    (hR : ∀ a ∈ R, ∑ j, a j ^ 2 ≤ 4) {v : ι → ℤ} (hv : IsMinimalVertexSolution C v) (i : ι) :
    v i ≤ 2 ^ (Fintype.card ι - 1) := by
  obtain ⟨A, r₀, k, hdet, hk, hr₀, hrows⟩ := hv.exists_matrix R hC
  have hvC : (fun i => (v i : ℝ)) ∈ C :=
    hv.2.1.le (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨hvnn, hvrows⟩ := (hC _).mp hvC
  have hvnn' : ∀ i, 0 ≤ v i := fun i => by exact_mod_cast hvnn i
  have hsingle : ∀ (i' : ι) (u : ι → ℤ), ∑ j, (Pi.single i' 1 : ι → ℤ) j * u j = u i' := by
    intro i' u
    simp [Pi.single_apply]
  have hsq : ∀ i' : ι, ∑ j, (Pi.single i' 1 : ι → ℤ) j ^ 2 = 1 := by
    intro i'
    simp [Pi.single_apply]
  -- the rows other than `r₀` vanish on `v`
  have hAv : ∀ r, r ≠ r₀ → ∑ j, A r j * v j = 0 := by
    intro r hr
    rcases hrows r hr with h | ⟨i', hi', h⟩
    · have := hvrows _ h
      exact_mod_cast this
    · rw [h, hsingle, hi']
  -- the column `r₀` of the adjugate
  have hAw : ∀ r, ∑ j, A r j * A.adjugate j r₀ = if r = r₀ then A.det else 0 := by
    intro r
    have h := congrFun (congrFun (Matrix.mul_adjugate A) r) r₀
    rw [Matrix.mul_apply] at h
    rw [h]
    simp [Matrix.one_apply]
  have hwk : A.adjugate k r₀ = A.det := by
    have h := hAw r₀
    rwa [if_pos rfl, hr₀, hsingle] at h
  have hkey : A.det • v = v k • fun j => A.adjugate j r₀ := by
    have h0 : A.mulVec (A.det • v - v k • fun j => A.adjugate j r₀) = 0 := by
      funext r
      have h1 : A.mulVec (A.det • v - v k • fun j => A.adjugate j r₀) r =
          A.det * ∑ j, A r j * v j - v k * ∑ j, A r j * A.adjugate j r₀ := by
        simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1, hAw, Pi.zero_apply]
      by_cases hr : r = r₀
      · subst hr
        rw [if_pos rfl, hr₀, hsingle]
        ring
      · rw [if_neg hr, hAv r hr]
        ring
    exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hdet h0)
  -- Hadamard's inequality bounds the entries of that column
  have hwb : ∀ j, |A.adjugate j r₀| ≤ 2 ^ (Fintype.card ι - 1) := by
    intro j
    rw [Matrix.adjugate_apply]
    refine abs_det_le_two_pow _ r₀ ?_ fun r => ?_
    · rw [Matrix.updateRow_self, hsq]
    · by_cases hr : r = r₀
      · subst hr
        rw [Matrix.updateRow_self, hsq]
        norm_num
      · rw [Matrix.updateRow_ne hr]
        rcases hrows r hr with h | ⟨i', -, h⟩
        · exact hR _ h
        · rw [h, hsq]
          norm_num
  have hvk : 0 < v k := lt_of_le_of_ne (hvnn' k) (Ne.symm hk)
  have hvkR : (0 : ℝ) < v k := by exact_mod_cast hvk
  -- the column, or its opposite, is an integral point of the ray
  have hray : ∀ σ : ℤ, 0 < σ * A.det → ∀ u : ι → ℤ, (u = σ • fun j => A.adjugate j r₀) →
      v i ≤ |A.adjugate i r₀| * |σ| := by
    intro σ hσ u hu
    have hmem : (fun j => (u j : ℝ)) ∈ PointedCone.hull ℝ {fun j => (v j : ℝ)} := by
      have hσR : (0 : ℝ) < σ * A.det := by exact_mod_cast hσ
      refine mem_hull_singleton.mpr ⟨σ * A.det / v k, by positivity, ?_⟩
      funext j
      have h1 := congrFun hkey j
      simp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢
      have h2 : (A.det : ℝ) * v j = v k * A.adjugate j r₀ := by exact_mod_cast h1
      rw [hu]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Int.cast_mul, div_mul_eq_mul_div, eq_div_iff hvkR.ne']
      linear_combination (-(σ : ℝ)) * h2
    obtain ⟨m, hm⟩ := hv.2.2 u hmem
    have hm0 : m ≠ 0 := by
      rintro rfl
      have h1 := congrFun hm k
      rw [hu] at h1
      simp only [Pi.smul_apply, smul_eq_mul, zero_smul, hwk] at h1
      rw [h1] at hσ
      exact lt_irrefl _ hσ
    have h1 := congrFun hm i
    rw [hu] at h1
    simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul] at h1
    have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
    calc v i ≤ m * v i := by nlinarith [hvnn' i]
      _ = σ * A.adjugate i r₀ := h1.symm
      _ ≤ |σ * A.adjugate i r₀| := le_abs_self _
      _ = |A.adjugate i r₀| * |σ| := by rw [abs_mul, mul_comm]
  rcases lt_or_gt_of_ne hdet with hd | hd
  · have := hray (-1) (by linarith) _ rfl
    simp only [abs_neg, abs_one, mul_one] at this
    exact this.trans (hwb i)
  · have := hray 1 (by linarith) _ rfl
    simp only [abs_one, mul_one] at this
    exact this.trans (hwb i)

/-- A minimal vertex solution of a cone cut out of the nonnegative orthant by integral linear
equations is determined by the set of its vanishing coordinates. -/
theorem IsMinimalVertexSolution.eq_of_zero_iff {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (ι → ℝ)} (R : Set (ι → ℤ))
    (hC : ∀ x : ι → ℝ, x ∈ C ↔ (∀ i, 0 ≤ x i) ∧ ∀ a ∈ R, ∑ j, (a j : ℝ) * x j = 0)
    {v v' : ι → ℤ} (hv : IsMinimalVertexSolution C v) (hv' : IsMinimalVertexSolution C v')
    (h : ∀ i, v i = 0 ↔ v' i = 0) : v = v' := by
  -- each of the two is a multiple of the other by a natural number
  have key : ∀ {u u' : ι → ℤ}, IsMinimalVertexSolution C u → IsMinimalVertexSolution C u' →
      (∀ i, u i = 0 ↔ u' i = 0) → ∃ m : ℕ, u' = m • u := by
    intro u u' hu hu' huu'
    have huC : (fun i => (u i : ℝ)) ∈ C :=
      hu.2.1.le (Submodule.subset_span (Set.mem_singleton _))
    have hu'C : (fun i => (u' i : ℝ)) ∈ C :=
      hu'.2.1.le (Submodule.subset_span (Set.mem_singleton _))
    obtain ⟨hunn, -⟩ := (hC _).mp huC
    obtain ⟨hu'nn, hu'rows⟩ := (hC _).mp hu'C
    obtain ⟨μ, hμ⟩ := hu.exists_eq_smul_of_rows R hC (fun i => (u' i : ℝ)) hu'rows
      fun i hi => by
        have := (huu' i).mp hi
        exact_mod_cast this
    obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hu.1 (funext hcon)
    have hμ0 : 0 ≤ μ := by
      have h1 := congrFun hμ k
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      have h2 : (0 : ℝ) < u k := lt_of_le_of_ne (hunn k) (by exact_mod_cast Ne.symm hk)
      by_contra hneg
      push Not at hneg
      have h3 := hu'nn k
      nlinarith
    exact hu.2.2 u' (mem_hull_singleton.mpr ⟨μ, hμ0, hμ⟩)
  obtain ⟨m, hm⟩ := key hv hv' h
  obtain ⟨m', hm'⟩ := key hv' hv fun i => (h i).symm
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv.1 (funext hcon)
  have h1 : v k = (m' * m : ℕ) * v k := by
    have e1 := congrFun hm k
    have e2 := congrFun hm' k
    simp only [Pi.smul_apply, nsmul_eq_mul] at e1 e2
    push_cast
    rw [mul_assoc, ← e1, ← e2]
  have h2 : ((m' * m : ℕ) : ℤ) = 1 := by
    have h3 : (((m' * m : ℕ) : ℤ) - 1) * v k = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · linarith
    · exact absurd h4 hk
  have h5 : m' * m = 1 := by exact_mod_cast h2
  have h6 : m = 1 := Nat.eq_one_of_mul_eq_one_left h5
  rw [hm, h6, one_smul]

/-- A cone cut out of the nonnegative orthant of `ℝᵐ` by integral linear equations has finitely
many minimal vertex solutions, at most `2 ^ m`. -/
theorem ncard_isMinimalVertexSolution_le_of_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : PointedCone ℝ (ι → ℝ)} (R : Set (ι → ℤ))
    (hC : ∀ x : ι → ℝ, x ∈ C ↔ (∀ i, 0 ≤ x i) ∧ ∀ a ∈ R, ∑ j, (a j : ℝ) * x j = 0) :
    {v | IsMinimalVertexSolution C v}.Finite ∧
      {v | IsMinimalVertexSolution C v}.ncard ≤ 2 ^ Fintype.card ι := by
  have hinj : Set.InjOn (fun v : ι → ℤ => Finset.univ.filter fun i => v i = 0)
      {v | IsMinimalVertexSolution C v} := by
    intro v hv v' hv' hvv'
    refine IsMinimalVertexSolution.eq_of_zero_iff R hC hv hv' fun i => ?_
    have := Finset.ext_iff.mp hvv' i
    simpa using this
  refine ⟨Set.Finite.of_finite_image (Set.toFinite _) hinj, ?_⟩
  rw [← hinj.ncard_image]
  refine (Set.ncard_le_card _).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_finset]

section Haken

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

open Classical in
/-- The coefficients of the arc count: `1` at the disc types of the tetrahedron `s` that have an
arc cutting off the corner `u` of the face `F`, and `0` elsewhere. -/
noncomputable def arcRow (s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}) (F : Finset (Fin n))
    (u : Fin n) : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℤ :=
  fun i => if i.1 = s ∧ (discCut s.1 i.2 ∩ F = {u} ∨ F \ discCut s.1 i.2 = {u}) then 1 else 0

/-- The arc count is the linear form with the coefficients `arcRow`. -/
theorem arcCount_eq_sum_arcRow [Fintype {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}]
    (x : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℝ)
    (s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}) (F : Finset (Fin n)) (u : Fin n) :
    arcCount K x s F u = ∑ i, (arcRow K s F u i : ℝ) * x i := by
  classical
  unfold arcCount arcRow
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : discCut s.1 k ∩ F = {u} ∨ F \ discCut s.1 k = {u}
    · simp [h]
    · simp [h]
  · intro s' _ hs'
    exact Finset.sum_eq_zero fun k _ => by simp [hs']
  · intro h
    exact absurd (Finset.mem_univ s) h

/-- The coefficients of an arc count are `0` or `1`, and two of them are `1`. -/
theorem sum_arcRow [Fintype {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}]
    {s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}} {F : Finset (Fin n)}
    (hF : F ⊆ s.1) (hF3 : F.card = 3) {u : Fin n} (hu : u ∈ F) :
    (∀ i, arcRow K s F u i = 0 ∨ arcRow K s F u i = 1) ∧ ∑ i, arcRow K s F u i = 2 := by
  classical
  obtain ⟨k₁, k₂, hk₁, hk₂, hk⟩ := exists_arc_types s.2.2 hF hF3 hu
  have hne : k₁ ≠ k₂ := by
    rintro rfl
    omega
  refine ⟨fun i => ?_, ?_⟩
  · unfold arcRow
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · have h1 : ∀ i, arcRow K s F u i = if i = (s, k₁) ∨ i = (s, k₂) then 1 else 0 := by
      rintro ⟨s', k⟩
      unfold arcRow
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨rfl, h⟩
        exact ((hk k).mp h).imp (fun e => by rw [e]) fun e => by rw [e]
      · rintro (h | h)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact ⟨rfl, (hk k).mpr (Or.inl rfl)⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact ⟨rfl, (hk k).mpr (Or.inr rfl)⟩
    simp only [h1]
    rw [← Finset.sum_filter]
    have hfilter : (Finset.univ.filter fun i : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} ×
        Fin 7 => i = (s, k₁) ∨ i = (s, k₂)) = {(s, k₁), (s, k₂)} := by
      ext i
      simp
    rw [hfilter, Finset.sum_pair (fun e => hne (Prod.mk.inj e).2)]
    rfl

/-- The coefficient vectors of the matching equations of `K`: the differences of the coefficient
vectors of the arc counts, at a corner of a common face, of two tetrahedra. -/
def matchingRows : Set ({s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℤ) :=
  {a | ∃ (s s' : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}) (F : Finset (Fin n)) (u : Fin n),
    F.card = 3 ∧ F ⊆ s.1 ∧ F ⊆ s'.1 ∧ u ∈ F ∧ a = arcRow K s F u - arcRow K s' F u}

/-- The Haken cone is cut out of the nonnegative orthant by the matching equations. -/
theorem mem_hakenCone_iff_matchingRows [Fintype {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}]
    (x : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℝ) :
    x ∈ hakenCone K ↔ (∀ i, 0 ≤ x i) ∧ ∀ a ∈ matchingRows K, ∑ j, (a j : ℝ) * x j = 0 := by
  have hrow : ∀ (s s' : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}) (F : Finset (Fin n))
      (u : Fin n), ∑ j, (((arcRow K s F u - arcRow K s' F u) j : ℤ) : ℝ) * x j =
        arcCount K x s F u - arcCount K x s' F u := by
    intro s s' F u
    rw [arcCount_eq_sum_arcRow, arcCount_eq_sum_arcRow, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.sub_apply, Int.cast_sub]
    ring
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro hm a ⟨s, s', F, u, hF3, hFs, hFs', hu, rfl⟩
    rw [hrow, hm s s' F hF3 hFs hFs' u hu, sub_self]
  · intro h s s' F hF3 hFs hFs' u hu
    have := h _ ⟨s, s', F, u, hF3, hFs, hFs', hu, rfl⟩
    rw [hrow] at this
    exact sub_eq_zero.mp this

/-- A matching equation has four terms: its coefficient vector has squared length at most `4`. -/
theorem sum_sq_le_of_mem_matchingRows [Fintype {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}]
    {a : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℤ} (ha : a ∈ matchingRows K) :
    ∑ j, a j ^ 2 ≤ 4 := by
  obtain ⟨s, s', F, u, hF3, hFs, hFs', hu, rfl⟩ := ha
  obtain ⟨h01, hsum⟩ := sum_arcRow K hFs hF3 hu
  obtain ⟨h01', hsum'⟩ := sum_arcRow K hFs' hF3 hu
  calc ∑ j, (arcRow K s F u - arcRow K s' F u) j ^ 2
      ≤ ∑ j, (arcRow K s F u j + arcRow K s' F u j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [Pi.sub_apply]
        rcases h01 j with h | h <;> rcases h01' j with h' | h' <;> rw [h, h'] <;> norm_num
    _ = 4 := by rw [Finset.sum_add_distrib, hsum, hsum']; norm_num

/-- **Lemma 6.1 (1) of Hass, Lagarias and Pippenger**: every coordinate of a minimal vertex
solution of the Haken cone of a complex with `t` tetrahedra is at most `2 ^ (7 * t - 1)`. -/
theorem IsMinimalVertexSolution.le_two_pow
    {v : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℤ}
    (hv : IsMinimalVertexSolution (hakenCone K) v)
    (i : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7) :
    v i ≤ 2 ^ (7 * Nat.card {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} - 1) := by
  classical
  have : Fintype {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} := Fintype.ofFinite _
  have h := hv.le_two_pow_of_rows (matchingRows K) (mem_hakenCone_iff_matchingRows K)
    (fun a ha => sum_sq_le_of_mem_matchingRows K ha) i
  rwa [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card, mul_comm] at h

/-- **Lemma 6.2 (1) of Hass, Lagarias and Pippenger**: the Haken cone of a complex with `t`
tetrahedra has finitely many minimal vertex solutions, at most `2 ^ (7 * t)`. -/
theorem ncard_isMinimalVertexSolution_le :
    {v | IsMinimalVertexSolution (hakenCone K) v}.Finite ∧
      {v | IsMinimalVertexSolution (hakenCone K) v}.ncard ≤
        2 ^ (7 * Nat.card {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}) := by
  classical
  have : Fintype {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} := Fintype.ofFinite _
  have h := ncard_isMinimalVertexSolution_le_of_rows (matchingRows K)
    (mem_hakenCone_iff_matchingRows K)
  rwa [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card, mul_comm] at h

end Haken

end NormalSurface
