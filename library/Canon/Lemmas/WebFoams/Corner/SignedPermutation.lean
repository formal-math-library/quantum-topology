/-
Corner maps with the same singular rays.
-/
import Canon.Lemmas.GaugeAnalysis.WebAtlas.LorentzRays

/-!
# Corner maps with the same singular rays

A corner map followed by a Lorentz map is determined by its three singular rays up to a signed
permutation of the coordinates.

## Main result

* `WebFoams.exists_signedPerm_corner`.
-/

open scoped RealInnerProductSpace
open InstantonWeb InstantonWeb.FlatModel GaugeAnalysis.WebAtlas

noncomputable section

namespace WebFoams

/-- Null vectors over the three model rays, with the same products. -/
def cornerFrame : Fin 3 → ℝ × E3 := ![(2, pt 0 0 2), (1, pt 1 0 0), (1, pt (-1) 0 0)]

/-- Half the coordinates of the null vector of the corner map in this frame. -/
def cornerCoeff (x : E3) (i : Fin 3) : ℝ := x i ^ 2 * ‖x‖ ^ 2 - ∏ j ∈ Finset.univ.erase i, x j ^ 2

/-- The null vector of the corner map is symmetric in the three coordinates. -/
theorem cornerNull_eq_sum (x : E3) : cornerNull x =
    (∑ i, (2 * cornerCoeff x i) • cornerFrame i) - (8 * ‖x‖ * ∏ i, x i) • ((0 : ℝ), pt 0 1 0) := by
  have h0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have h1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have h2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  refine Prod.ext ?_ (coord_ext fun k => ?_)
  · simp [cornerNull, cornerFrame, cornerCoeff, Fin.sum_univ_three, h0, h1, h2, norm_sq_eq, cW, cA,
      cB, sq3]
    ring
  · fin_cases k <;>
    simp [cornerNull, cornerFrame, cornerCoeff, Fin.sum_univ_three, Fin.prod_univ_three, h0, h1, h2,
      norm_sq_eq, cW, cA, cB, cq, sq3] <;>
    ring

/-- The null vector over a point of an axis. -/
theorem cornerNull_of_axis {x : E3} {i : Fin 3} (h : ∀ k, k ≠ i → x k = 0) :
    cornerNull x = (2 * x i ^ 4) • cornerFrame i := by
  refine Prod.ext ?_ (coord_ext fun k => ?_) <;> fin_cases i <;>
    first
      | (have h1 := h 1 (by decide); have h2 := h 2 (by decide))
      | (have h0 := h 0 (by decide); have h2 := h 2 (by decide))
      | (have h0 := h 0 (by decide); have h1 := h 1 (by decide))
  all_goals try fin_cases k
  all_goals simp [cornerNull, cornerFrame, cW, cA, cB, cq, sq3, *]
  all_goals ring

theorem lorentz_cornerFrame (i j : Fin 3) :
    lorentz (cornerFrame i) (cornerFrame j) = if i = j then 0 else -2 := by
  fin_cases i <;> fin_cases j <;>
    simp [cornerFrame, lorentz_apply, inner_eq_coords, norm_sq_eq, sq3] <;> norm_num

theorem norm_cornerFrame (i : Fin 3) : ‖(cornerFrame i).2‖ = (cornerFrame i).1 ∧
    0 < (cornerFrame i).1 := by
  have h : 0 < (cornerFrame i).1 := by fin_cases i <;> simp [cornerFrame]
  refine ⟨(sq_eq_sq₀ (norm_nonneg _) h.le).1 ?_, h⟩
  rw [norm_sq_eq]
  fin_cases i <;> simp [cornerFrame, sq3]

section

variable {L : (ℝ × E3) →ₗ[ℝ] (ℝ × E3)} (hL : ∀ a b, lorentz (L a) (L b) = lorentz a b)
  (hL0 : ∀ x : E3, x ≠ 0 → 0 < (L (‖x‖, x)).1)
include hL hL0

/-- The images of the frame are null vectors of the future. -/
theorem map_cornerFrame_pos (i : Fin 3) :
    0 < (L (cornerFrame i)).1 ∧ ‖(L (cornerFrame i)).2‖ = (L (cornerFrame i)).1 := by
  obtain ⟨h1, h2⟩ := norm_cornerFrame i
  have h3 : 0 < (L (cornerFrame i)).1 := by
    have := hL0 (cornerFrame i).2 (norm_pos_iff.1 (h1 ▸ h2))
    rwa [h1] at this
  refine ⟨h3, (sq_eq_sq₀ (norm_nonneg _) h3.le).1 ?_⟩
  have := hL (cornerFrame i) (cornerFrame i)
  rw [lorentz_cornerFrame, if_pos rfl, lorentz_apply, real_inner_self_eq_norm_sq] at this
  linarith

/-- The image of a point of an axis. -/
theorem radial_corner_of_axis {x : E3} {i : Fin 3} (h : ∀ k, k ≠ i → x k = 0) :
    radial L (corner x) = (x i ^ 2 / (L (cornerFrame i)).1) • (L (cornerFrame i)).2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [corner_zero, radial]
  have hi : x i ≠ 0 := fun h0 => hx (coord_ext fun k => by
    by_cases e : k = i
    · rw [e, h0]; rfl
    · rw [h k e]; rfl)
  have hp := (map_cornerFrame_pos hL hL0 i).1.ne'
  have hs : sq3 x = x i ^ 2 := by
    rw [← norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i
      (fun k _ hk => by simp [h k hk]) (fun h => absurd (Finset.mem_univ i) h), Real.norm_eq_abs,
      sq_abs]
  rw [radial_corner L hx, cornerNull_of_axis h, map_smul, Prod.smul_fst, Prod.smul_snd, smul_smul,
    smul_eq_mul, hs]
  congr 1
  field_simp

end

/-- Linear maps that agree on the frame up to a permutation, and on the normal of its plane up to
the sign, give corner maps that differ by a signed permutation of the coordinates. -/
theorem exists_signedPerm (σ : Equiv.Perm (Fin 3)) (ε : ℤˣ) : ∃ R : Coord 3 ≃ₗᵢ[ℝ] Coord 3,
    ∀ L L' : (ℝ × E3) →ₗ[ℝ] (ℝ × E3), (∀ i, L (cornerFrame i) = L' (cornerFrame (σ i))) →
      L (0, pt 0 1 0) = ε • L' (0, pt 0 1 0) →
        ∀ x, radial L (corner x) = radial L' (corner (R x)) := by
  have key : ∀ (ε : ℝ) (_ : ε ^ 2 = 1) (R : Coord 3 ≃ₗᵢ[ℝ] Coord 3), (∀ x k, R x (σ k) = ε * x k) →
      ∀ L L' : (ℝ × E3) →ₗ[ℝ] (ℝ × E3), (∀ i, L (cornerFrame i) = L' (cornerFrame (σ i))) →
      L (0, pt 0 1 0) = ε • L' (0, pt 0 1 0) →
        ∀ x, radial L (corner x) = radial L' (corner (R x)) := fun ε hε R hR L L' hσ hN x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [corner_zero, radial]
    have hs : sq3 (R x) = sq3 x := by rw [← norm_sq_eq, ← norm_sq_eq, R.norm_map]
    have hsq : ∀ k, R x (σ k) ^ 2 = x k ^ 2 := fun k => by rw [hR, mul_pow, hε, one_mul]
    have hcoeff : ∀ i, cornerCoeff (R x) (σ i) = cornerCoeff x i := fun i => by
      rw [cornerCoeff, cornerCoeff, hsq, R.norm_map, Finset.prod_equiv σ
        (s := Finset.univ.erase i) (t := Finset.univ.erase (σ i)) (g := fun k => R x k ^ 2)
        (by simp) fun k _ => (hsq k).symm]
    have hprod' : ∏ k, R x k = ε * ∏ k, x k := by
      rw [← Equiv.prod_comp σ]
      simp only [hR, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [pow_succ, hε, one_mul]
    have hnull : L (cornerNull x) = L' (cornerNull (R x)) := by
      rw [cornerNull_eq_sum, cornerNull_eq_sum (R x), ← Equiv.sum_comp σ fun k =>
        (2 * cornerCoeff (R x) k) • cornerFrame k, map_sub, map_sub, map_sum, map_sum, map_smul,
        map_smul, hN, hprod', R.norm_map, smul_smul]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, map_smul, hσ, hcoeff]
      · congr 1
        ring
    rw [radial_corner L hx, radial_corner L' (by simpa using hx), hnull, hs]
  have hP : ∀ (x : Coord 3) k, LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ x (σ k) = x k :=
    fun x k => by simp [LinearIsometryEquiv.piLpCongrLeft_apply]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨_, fun L L' hσ hN => key 1 (one_pow 2) _ (fun x k => by rw [hP, one_mul]) L L' hσ
      (by rw [hN, one_smul, one_smul])⟩
  · exact ⟨_, fun L L' hσ hN => key (-1) (by norm_num)
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).trans (LinearIsometryEquiv.neg ℝ))
      (fun x k => by simp [hP]) L L' hσ (by rw [hN, Units.neg_smul, one_smul, neg_one_smul])⟩

section

variable {L L' : (ℝ × E3) →ₗ[ℝ] (ℝ × E3)}
  (hL : ∀ a b, lorentz (L a) (L b) = lorentz a b) (hL0 : ∀ x : E3, x ≠ 0 → 0 < (L (‖x‖, x)).1)
  (hL' : ∀ a b, lorentz (L' a) (L' b) = lorentz a b)
  (hL0' : ∀ x : E3, x ≠ 0 → 0 < (L' (‖x‖, x)).1)
  (h : ∀ x : E3, ¬ IsFree (Finset.univ : Finset (Fin 3)) x →
    ∃ y, ¬ IsFree (Finset.univ : Finset (Fin 3)) y ∧ radial L (corner x) = radial L' (corner y))
include hL hL0 hL' hL0' h

/-- Lorentz maps whose corner maps have the same singular rays agree on the frame up to a
permutation, and on the normal of its plane up to the sign. -/
theorem exists_perm_cornerFrame : ∃ (σ : Equiv.Perm (Fin 3)) (ε : ℤˣ),
    (∀ i, L (cornerFrame i) = L' (cornerFrame (σ i))) ∧
      L (0, pt 0 1 0) = ε • L' (0, pt 0 1 0) := by
  have haxis : ∀ {y : E3}, ¬ IsFree (Finset.univ : Finset (Fin 3)) y →
      ∃ j, ∀ k, k ≠ j → y k = 0 := fun {y} hy => by
    rw [isFree_iff] at hy
    push Not at hy
    obtain ⟨i, -, j, -, hi, hj, hij⟩ := hy
    obtain ⟨l, hl⟩ : ∃ l : Fin 3, ∀ k, k ≠ l → k = i ∨ k = j := by
      clear hi hj; revert i j; decide
    exact ⟨l, fun k hk => (hl k hk).elim (fun e => e ▸ hi) fun e => e ▸ hj⟩
  -- the null vectors over the model rays are permuted
  have hperm : ∀ i, ∃ j, ∃ c : ℝ, 0 < c ∧ L (cornerFrame i) = c • L' (cornerFrame j) := fun i => by
    have hi : ∀ k, k ≠ i → (EuclideanSpace.single i (1 : ℝ)) k = 0 := fun k hk => by simp [hk]
    obtain ⟨y, hy, he⟩ := h (EuclideanSpace.single i 1) fun hfree => by
      obtain ⟨j, k, hj, hk, hjk⟩ : ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
        clear hi hfree; revert i; decide
      exact hjk (isFree_iff.1 hfree j (Finset.mem_univ _) k (Finset.mem_univ _) (hi j hj) (hi k hk))
    obtain ⟨j, hj⟩ := haxis hy
    obtain ⟨p, hp⟩ := map_cornerFrame_pos hL hL0 i
    obtain ⟨p', hp'⟩ := map_cornerFrame_pos hL' hL0' j
    rw [radial_corner_of_axis hL hL0 hi, radial_corner_of_axis hL' hL0' hj] at he
    have h1 : y j ^ 2 = 1 := by
      have hn := congrArg norm he
      rw [norm_smul, norm_smul, hp, hp', Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ p.ne',
        div_mul_cancel₀ _ p'.ne'] at hn
      simpa using hn.symm
    refine ⟨j, _, div_pos p p', Prod.ext ?_ ?_⟩
    · rw [Prod.smul_fst, smul_eq_mul, div_mul_cancel₀ _ p'.ne']
    · have := congrArg (fun v => (L (cornerFrame i)).1 • v) he
      simp only [PiLp.single_apply, if_pos, one_pow, h1, smul_smul] at this
      rwa [mul_one_div_cancel p.ne', one_smul, mul_one_div] at this
  choose σ c hc hσ using hperm
  have hprod : ∀ i j, i ≠ j → σ i ≠ σ j ∧ c i * c j = 1 := fun i j hij => by
    have := hL (cornerFrame i) (cornerFrame j)
    rw [hσ, hσ, map_smul, map_smul, LinearMap.smul_apply, hL', lorentz_cornerFrame,
      lorentz_cornerFrame, if_neg hij] at this
    split_ifs at this with e
    · norm_num at this
    · exact ⟨e, by simp only [smul_eq_mul] at this; linarith⟩
  have hc1 : ∀ i, c i = 1 := fun i => by
    obtain ⟨j, k, hij, hik, hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      revert i; decide
    have h1 := (hprod i j hij).2
    have h2 := (hprod i k hik).2
    have h3 := (hprod j k hjk).2
    have : c i ^ 2 = 1 := by linear_combination -c i ^ 2 * h3 + c i * c j * h2 + h1
    nlinarith [hc i]
  have hbij : Function.Bijective σ := Finite.injective_iff_bijective.1 fun i j e =>
    by_contra fun hij => (hprod i j hij).1 e
  replace hσ : ∀ i, L (cornerFrame i) = L' (cornerFrame (σ i)) := fun i => by
    rw [hσ, hc1, one_smul]
  -- the normal of their plane goes to the normal up to the sign
  set N : ℝ × E3 := (0, pt 0 1 0)
  obtain ⟨ε, hε, hN⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ L N = ε • L' N := by
    obtain ⟨m, hm⟩ := LinearMap.injective_iff_surjective.1 (injective_of_lorentz hL') (L N)
    have h0 : ∀ j, lorentz m (cornerFrame j) = 0 := fun j => by
      obtain ⟨i, rfl⟩ := hbij.2 j
      rw [← hL', hm, ← hσ, hL]
      fin_cases i <;> simp [N, cornerFrame, lorentz_apply, inner_eq_coords]
    have e0 := h0 0
    have e1 := h0 1
    have e2 := h0 2
    simp only [cornerFrame, lorentz_apply, inner_eq_coords, Matrix.cons_val, pt_zero, pt_one,
      pt_two] at e0 e1 e2
    have hm' : m = m.2 1 • N := Prod.ext (by simp [N]; linarith) (coord_ext fun k => by
      fin_cases k <;> simp [N] <;> linarith)
    refine ⟨m.2 1, ?_, by rw [← hm, ← map_smul, ← hm']⟩
    have h1 := hL' m m
    rw [hm, hL, hm'] at h1
    simp [N, lorentz_apply, norm_sq_eq, sq3] at h1
    linarith
  rcases mul_self_eq_one_iff.1 ((pow_two ε).symm.trans hε) with rfl | rfl
  · exact ⟨.ofBijective σ hbij, 1, hσ, by rw [hN, one_smul, one_smul]⟩
  · exact ⟨.ofBijective σ hbij, -1, hσ, by rw [hN, Units.neg_smul, one_smul, neg_one_smul]⟩

/-- Two corner maps with the same singular rays differ by a signed permutation of the
coordinates. -/
theorem exists_signedPerm_corner :
    ∃ R : Coord 3 ≃ₗᵢ[ℝ] Coord 3, ∀ x, radial L (corner x) = radial L' (corner (R x)) := by
  obtain ⟨σ, ε, hσ, hε⟩ := exists_perm_cornerFrame hL hL0 hL' hL0' h
  exact (exists_signedPerm σ ε).imp fun R hR => hR L L' hσ hε

end

end WebFoams
