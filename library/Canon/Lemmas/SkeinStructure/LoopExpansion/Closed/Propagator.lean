/-
The propagator of an equivariant linking matrix.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.Gaussian
import Canon.Lemmas.SkeinStructure.LoopExpansion.MarkedSpan
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The propagator of an equivariant linking matrix

Let `W` be a Hermitian matrix of Laurent polynomials that vanishes at `1` and let the rings be
paired with the nonzero weights `a`. The solution of `B = A + A D B`, with `A = 2 a` diagonal and
`D = W (e ^ x)`, is minus the inverse of `D - A⁻¹`, so its entries are fractions over the
determinant of `W - A⁻¹`, and a marked graph paired with these struts is, in two or more loops,
a sum of graphs marked by such fractions.

## Main definitions

* `SkeinStructure.LoopExpansion.rationalMarks a`: the series `p (e ^ x) / a` over `ℚ`.
* `SkeinStructure.LoopExpansion.covariantMatrix a W`: the matrix `W - (2 a)⁻¹`.

## Main results

* `SkeinStructure.LoopExpansion.exists_propagator`: the propagator and its entries.
* `SkeinStructure.LoopExpansion.totalValue_mem_loopGraphSpan_rationalMarks`: the loop parts.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.GaussianParts

namespace SkeinStructure.LoopExpansion

/-- The entries of an inverse of a matrix over a subring are fractions with the determinant as
denominator, and this determinant is in the subring. -/
theorem exists_mul_det_eq {R S ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [CommRing S] (e : S →+* R) {X : Matrix ι ι R}
    (W : Matrix ι ι S) (hX : X * W.map e = 1) (i j : ι) :
    ∃ p : S, X i j * e W.det = e p := by
  refine ⟨W.adjugate i j, ?_⟩
  have h : X * (W.map e * (W.map e).adjugate) = (W.map e).adjugate := by
    rw [← Matrix.mul_assoc, hX, Matrix.one_mul]
  rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at h
  have h' := congrFun (congrFun h i) j
  have hd : (W.map e).det = e W.det := (e.map_det W).symm
  rw [Matrix.smul_apply, smul_eq_mul, hd, mul_comm] at h'
  have h'' := congrFun (congrFun (e.map_adjugate W) i) j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply] at h''
  exact h'.trans h''.symm

/-- The series `p (e ^ x)` of a rational Laurent polynomial, over `ℚ`; `map_rational_laurentExp`
sends it to `laurentExp p`, the same series over `ℂ`. -/
abbrev expHom : LaurentPolynomial ℚ →+* PowerSeries ℚ :=
  LaurentPolynomial.eval₂ (algebraMap ℚ (PowerSeries ℚ)) (IsUnit.unit (PowerSeries.isUnit_exp ℚ))

/-- The series `s` over `ℚ` with `s a = p (e ^ x)` for a Laurent polynomial `p`, as `fractionMarks`
has them over `ℂ`. -/
def rationalMarks (a : PowerSeries ℚ) : Submodule ℚ (PowerSeries ℚ) where
  carrier := {s | ∃ p : LaurentPolynomial ℚ, s * a = expHom p}
  add_mem' := by
    rintro s t ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨p + q, by rw [add_mul, hp, hq, map_add]⟩
  zero_mem' := ⟨0, by rw [zero_mul, map_zero]⟩
  smul_mem' := by
    rintro c s ⟨p, hp⟩
    exact ⟨LaurentPolynomial.C c * p, by
      rw [smul_mul_assoc, hp, map_mul, Algebra.smul_def, LaurentPolynomial.eval₂_C]⟩

/-- Membership. -/
theorem mem_rationalMarks {a s : PowerSeries ℚ} :
    s ∈ rationalMarks a ↔ ∃ p : LaurentPolynomial ℚ, s * a = expHom p :=
  Iff.rfl

/-- Inverting `t` changes `x` into `-x`. -/
theorem rescale_expHom (p : LaurentPolynomial ℚ) :
    PowerSeries.rescale (-1 : ℚ) (expHom p) = expHom (LaurentPolynomial.invert p) := by
  have hu : Units.map (PowerSeries.rescale (-1 : ℚ)).toMonoidHom (PowerSeries.isUnit_exp ℚ).unit =
      (PowerSeries.isUnit_exp ℚ).unit⁻¹ := by
    refine eq_inv_of_mul_eq_one_left (Units.ext ?_)
    rw [Units.val_mul, Units.coe_map, Units.val_one, IsUnit.unit_spec]
    change PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) * PowerSeries.exp ℚ = 1
    conv_lhs => arg 2; rw [← RingHom.id_apply (PowerSeries.exp ℚ), ← PowerSeries.rescale_one]
    rw [PowerSeries.exp_mul_exp_eq_exp_add, neg_add_cancel, PowerSeries.rescale_zero_apply,
      PowerSeries.constantCoeff_exp, map_one]
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T j c =>
    simp only [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
      LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, _root_.zpow_neg]
    rw [← _root_.inv_zpow, ← hu, ← map_zpow]
    congr 1
    ext d
    rw [PowerSeries.algebraMap_eq, PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    split_ifs with h <;> simp [h]

/-- The constant term of `p (e ^ x)` is `p (1)`. -/
theorem constantCoeff_expHom (p : LaurentPolynomial ℚ) :
    PowerSeries.constantCoeff (expHom p) = LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 p := by
  have hu : Units.map (PowerSeries.constantCoeff (R := ℚ)).toMonoidHom
      (PowerSeries.isUnit_exp ℚ).unit = 1 := Units.ext (by simp)
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T j c =>
    have h := congrArg Units.val (map_zpow
      (Units.map (PowerSeries.constantCoeff (R := ℚ)).toMonoidHom)
      (PowerSeries.isUnit_exp ℚ).unit j)
    rw [hu, _root_.one_zpow, Units.val_one, Units.coe_map] at h
    simp only [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, RingHom.id_apply,
      _root_.one_zpow, Units.val_one, mul_one]
    refine (congrArg (_ * ·) h).trans ?_
    rw [mul_one, PowerSeries.algebraMap_eq, PowerSeries.constantCoeff_C]

variable {m : ℕ}

/-- The matrix `W - (2 a)⁻¹`. -/
def covariantMatrix (a : Fin m → ℚ) (W : Matrix (Fin m) (Fin m) (LaurentPolynomial ℚ)) :
    Matrix (Fin m) (Fin m) (LaurentPolynomial ℚ) :=
  W - Matrix.diagonal fun i => LaurentPolynomial.C (2 * a i)⁻¹

variable {a : Fin m → ℚ} {W : Matrix (Fin m) (Fin m) (LaurentPolynomial ℚ)}

/-- **The propagator.** It solves `B = A + A D B` and its entries are fractions over the
determinant of `W - (2 a)⁻¹`. -/
theorem exists_propagator (ha : ∀ i, a i ≠ 0)
    (hW1 : ∀ i j, LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 (W i j) = 0) :
    ∃ B : Matrix (Fin m) (Fin m) (PowerSeries ℚ),
      (∀ i l, B i l = PowerSeries.C (Matrix.diagonal (fun i => 2 * a i) i l) +
        ∑ j, ∑ j', Matrix.diagonal (fun i => 2 * a i) i j • (expHom (W j j') * B j' l)) ∧
      ∀ i j, B i j ∈ rationalMarks (expHom (covariantMatrix a W).det) := by
  set E : Matrix (Fin m) (Fin m) (PowerSeries ℚ) := (covariantMatrix a W).map expHom with hE
  have hb : ∀ i, (2 * a i) ≠ 0 := fun i => mul_ne_zero two_ne_zero (ha i)
  have hunit : IsUnit E.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply, hE,
      Matrix.map_map, show (covariantMatrix a W).map (PowerSeries.constantCoeff ∘ expHom) =
        -Matrix.diagonal (fun i => (2 * a i)⁻¹) from ?_, Matrix.det_neg, Matrix.det_diagonal]
    · exact (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hb i))).isUnit
    ext i j
    rw [Matrix.map_apply, Function.comp_apply, constantCoeff_expHom, covariantMatrix,
      Matrix.sub_apply, map_sub, hW1, zero_sub, Matrix.neg_apply]
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  refine ⟨-E⁻¹, fun i l => ?_, fun i j => ?_⟩
  · have hrow : E * -E⁻¹ = -1 := by rw [Matrix.mul_neg, Matrix.mul_nonsing_inv E hunit]
    have h := congrFun (congrFun hrow i) l
    have hC : ∀ j, E i j = expHom (W i j) - if i = j then PowerSeries.C (2 * a i)⁻¹ else 0 := by
      intro j
      rw [hE, Matrix.map_apply, covariantMatrix, Matrix.sub_apply, map_sub, Matrix.diagonal_apply]
      split_ifs
      · rw [LaurentPolynomial.eval₂_C, PowerSeries.algebraMap_eq]
      · rw [map_zero]
    rw [Matrix.mul_apply] at h
    simp only [hC, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Matrix.neg_apply, Matrix.one_apply] at h
    have hsum : ∑ j, ∑ j', Matrix.diagonal (fun i => 2 * a i) i j •
        (expHom (W j j') * (-E⁻¹) j' l) =
        (2 * a i) • ∑ j', expHom (W i j') * (-E⁻¹) j' l := by
      rw [Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun j' _ => by
        rw [Matrix.diagonal_apply_ne _ hj.symm, zero_smul]) (by simp),
        Matrix.diagonal_apply_eq, ← Finset.smul_sum]
    have hBne : (2 * a i) • (PowerSeries.C (2 * a i)⁻¹ * (-E⁻¹) i l) = (-E⁻¹) i l := by
      rw [PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hb i), map_one,
        one_mul]
    simp only [Matrix.neg_apply] at hsum hBne ⊢
    rw [hsum, sub_eq_iff_eq_add.1 h, smul_add, hBne, Matrix.diagonal_apply]
    split_ifs
    · rw [smul_neg, PowerSeries.smul_eq_C_mul, mul_one]
      abel
    · simp
  · rw [Matrix.neg_apply]
    refine Submodule.neg_mem _ (mem_rationalMarks.2 ?_)
    exact exists_mul_det_eq (S := LaurentPolynomial ℚ) expHom (covariantMatrix a W)
      (Matrix.nonsing_inv_mul E hunit) i j

variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

/-- **Marked graphs paired with equivariant struts.** A graph with legs on vertices whose marks
are Laurent polynomials in `e ^ x` has as values with two or more loops sums of graphs marked
by fractions over the determinant of `W - (2 a)⁻¹`. -/
theorem totalValue_mem_loopGraphSpan_rationalMarks {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (ha : ∀ i, a i ≠ 0)
    (hW : ∀ i j, LaurentPolynomial.invert (W i j) = W j i)
    (hW1 : ∀ i j, LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 (W i j) = 0)
    (G : Diagram V L) (c : L → Fin m) (f : HalfEdge V L → PowerSeries ℚ)
    (hG : G.LegsOnVertices) (hf : ∀ h, ∃ p, f h = expHom p) :
    (fun n => if Fintype.card V / 2 ≤ n then
      totalValue ℓ (Matrix.diagonal fun i => 2 * a i) (fun i j => expHom (W i j)) G c f
        (n - Fintype.card V / 2) else 0) ∈
      loopGraphSpan ℓ (rationalMarks (expHom (covariantMatrix a W).det)) := by
  obtain ⟨B, hB, hBS⟩ := exists_propagator ha hW1
  classical
  obtain ⟨g, hg, hleg, hf⟩ : ∃ g : HalfEdge V L → PowerSeries ℚ,
      (∀ d, totalValue ℓ (Matrix.diagonal fun i => 2 * a i) (fun i j => expHom (W i j)) G c g d =
        totalValue ℓ (Matrix.diagonal fun i => 2 * a i) (fun i j => expHom (W i j)) G c f d) ∧
      (∀ l, g (Sum.inr l) = 1) ∧ ∀ h, ∃ p, g h = expHom p := by
    suffices H : ∀ s : Finset L, ∃ g : HalfEdge V L → PowerSeries ℚ,
        (∀ d, totalValue ℓ (Matrix.diagonal fun i => 2 * a i) (fun i j => expHom (W i j)) G c g d =
          totalValue ℓ (Matrix.diagonal fun i => 2 * a i) (fun i j => expHom (W i j)) G c f d) ∧
        (∀ l ∈ s, g (Sum.inr l) = 1) ∧ ∀ h, ∃ p, g h = expHom p by
      obtain ⟨g, h1, h2, h3⟩ := H Finset.univ
      exact ⟨g, h1, fun l => h2 l (Finset.mem_univ l), h3⟩
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨f, fun _ => rfl, by simp, hf⟩
    | insert l s hl ih =>
      obtain ⟨g, h1, h2, h3⟩ := ih
      obtain ⟨q, hq⟩ := hG l
      obtain ⟨m0, m1, m2⟩ := mergeMark_values (Sum.inl q) G g
      have hpq : G.pair (Sum.inl q) = Sum.inr l := by rw [← hq, G.pair_pair]
      refine ⟨mergeMark G g (Sum.inl q), fun d => (totalValue_mergeMark _ d).trans (h1 d),
        fun l' hl' => ?_, fun h => ?_⟩
      · by_cases e : l' = l
        · rw [e, ← hpq, m1]
        · rw [m2 _ Sum.inr_ne_inl (by rw [hpq]; exact fun e' => e (Sum.inr_injective e'))]
          exact h2 l' ((Finset.mem_insert.1 hl').resolve_left e)
      · by_cases e : h = Sum.inl q
        · obtain ⟨p, hp⟩ := h3 (Sum.inl q)
          obtain ⟨r, hr⟩ := h3 (G.pair (Sum.inl q))
          exact ⟨p * LaurentPolynomial.invert r, by
            rw [e, m0, hp, hr, rescale_expHom, map_mul]⟩
        by_cases e' : h = G.pair (Sum.inl q)
        · exact ⟨1, by rw [e', m1, map_one]⟩
        · rw [m2 h e e']
          exact h3 h
  simp only [← hg]
  refine totalValue_mem_loopGraphSpan (P := MonoidHom.mrange (expHom : _ →+* PowerSeries ℚ))
    (B := B) hℓ (Matrix.isSymm_diagonal _) (fun i j => by rw [rescale_expHom, hW]) (fun i j => ?_)
    hB ?_ ?_ hBS G c g hG hleg (fun l => ?_) fun v w _ => Or.inl ?_
  · rw [PowerSeries.X_dvd_iff, constantCoeff_expHom, hW1]
  · rintro _ ⟨p, rfl⟩
    exact ⟨LaurentPolynomial.invert p, (rescale_expHom p).symm⟩
  · rintro _ ⟨p, rfl⟩ s ⟨q, hq⟩
    exact ⟨p * q, by rw [mul_assoc, hq, map_mul]⟩
  · obtain ⟨p, hp⟩ := hf (G.pair (Sum.inr l))
    exact ⟨p, hp.symm⟩
  · obtain ⟨p, hp⟩ := hf (Sum.inl v)
    obtain ⟨q, hq⟩ := hf (Sum.inl w)
    refine ⟨p * LaurentPolynomial.invert q * (covariantMatrix a W).det, ?_⟩
    rw [hp, hq, rescale_expHom, ← map_mul, ← map_mul]

end SkeinStructure.LoopExpansion

end
