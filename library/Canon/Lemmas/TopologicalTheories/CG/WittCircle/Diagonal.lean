/-
Diagonalisation of hermitian forms over complex Laurent polynomials.
-/
import Canon.Knot.CassonGordonTau
import Canon.Lemmas.TopologicalTheories.CG.WittCircle.Metabolic

/-!
# Diagonalisation

A nonsingular hermitian matrix over `ℂ[t, t⁻¹]` has an orthogonal family of anisotropic vectors
of full length.  At a point of the circle where nothing degenerates the values of the diagonal
entries have the signs of the eigenvalues of the value of the matrix.

## Main results

* `FarTopology.CG.WittCircle.exists_orthogonal`: the orthogonal family.
* `FarTopology.CG.WittCircle.card_pos_eq_of_orthogonal`: the signs.
-/

open scoped LaurentPolynomial ComplexConjugate Matrix
open Knot.IsTwistedIntersectionMatrix (conjugate conjugate_mul conjugate_zero conjugateHom
  conjugateHom_apply conjugate_conjugate eval_conjugate)
open Knot.HasZeroCassonGordonTau (hermitianValue)

noncomputable section

namespace FarTopology.CG.WittCircle

variable {ι : Type} [Fintype ι]

/-- The value of a combination in the first argument. -/
theorem hermitianValue_sum_left {κ : Type*} [Fintype κ] (A : Matrix ι ι ℂ[T;T⁻¹])
    (c : κ → ℂ[T;T⁻¹]) (v : κ → ι → ℂ[T;T⁻¹]) (w : ι → ℂ[T;T⁻¹]) :
    hermitianValue A (∑ k, c k • v k) w = ∑ k, c k * hermitianValue A (v k) w := by
  simp only [hermitianValue, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => Finset.sum_comm) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The form is hermitian. -/
theorem conjugate_hermitianValue {A : Matrix ι ι ℂ[T;T⁻¹]}
    (hA : ∀ i j, conjugate (A j i) = A i j) (v w : ι → ℂ[T;T⁻¹]) :
    conjugate (hermitianValue A v w) = hermitianValue A w v := by
  simp only [hermitianValue, ← conjugateHom_apply, map_sum, map_mul]
  simp only [conjugateHom_apply, conjugate_conjugate, hA]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **An orthogonal family.**  A nonsingular hermitian matrix has as many orthogonal anisotropic
vectors as rows. -/
theorem exists_orthogonal [DecidableEq ι] {A : Matrix ι ι ℂ[T;T⁻¹]}
    (hA : ∀ i j, conjugate (A j i) = A i j) (hdet : A.det ≠ 0) :
    ∃ (u : Fin (Fintype.card ι) → ι → ℂ[T;T⁻¹]) (e : Fin (Fintype.card ι) → ℂ[T;T⁻¹]),
      (∀ i, e i ≠ 0) ∧ ∀ i j, hermitianValue A (u i) (u j) = if i = j then e i else 0 := by
  classical
  suffices H : ∀ k, k ≤ Fintype.card ι → ∃ (u : Fin k → ι → ℂ[T;T⁻¹]) (e : Fin k → ℂ[T;T⁻¹]),
      (∀ i, e i ≠ 0) ∧ ∀ i j, hermitianValue A (u i) (u j) = if i = j then e i else 0 from
    H _ le_rfl
  intro k hk
  induction k with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨u, e, he, hu⟩ := ih (by omega)
    have hconj : ∀ v w, conjugate (hermitianValue A v w) = hermitianValue A w v :=
      conjugate_hermitianValue hA
    have hadd : ∀ (a b : ℂ[T;T⁻¹]) (x y z : ι → ℂ[T;T⁻¹]),
        hermitianValue A (a • x + b • y) z =
          a * hermitianValue A x z + b * hermitianValue A y z := fun a b x y z => by
      simpa [Fin.sum_univ_two] using hermitianValue_sum_left A ![a, b] ![x, y] z
    have hadd' : ∀ (a b : ℂ[T;T⁻¹]) (x y z : ι → ℂ[T;T⁻¹]),
        hermitianValue A z (a • x + b • y) =
          conjugate a * hermitianValue A z x + conjugate b * hermitianValue A z y :=
      fun a b x y z => by
        rw [← hconj, hadd, ← conjugateHom_apply, map_add, map_mul, map_mul]
        simp only [conjugateHom_apply, hconj]
    let D := ∏ i, e i
    let q : Fin k → ℂ[T;T⁻¹] := fun i => ∏ j ∈ Finset.univ.erase i, e j
    obtain ⟨P, hP⟩ : ∃ P : (ι → ℂ[T;T⁻¹]) → ι → ℂ[T;T⁻¹], ∀ w,
        P w = D • w + (-1 : ℂ[T;T⁻¹]) • ∑ i, (q i * hermitianValue A w (u i)) • u i :=
      ⟨_, fun _ => rfl⟩
    have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => he i
    have hPorth : ∀ w j, hermitianValue A (P w) (u j) = 0 := fun w j => by
      rw [hP, hadd, hermitianValue_sum_left, Finset.sum_eq_single j
        (fun i _ hij => by rw [hu, if_neg hij, mul_zero])
        (fun h => absurd (Finset.mem_univ j) h), hu, if_pos rfl, mul_right_comm,
        Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
      ring
    -- some vector is not a combination of the family
    obtain ⟨w, hw⟩ : ∃ w, P w ≠ 0 := by
      by_contra h
      push Not at h
      have hspan : ∀ w, D • w ∈ Submodule.span ℂ[T;T⁻¹] (Set.range u) := fun w => by
        rw [show D • w = ∑ i, (q i * hermitianValue A w (u i)) • u i by
          simpa [hP, add_neg_eq_zero] using h w]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hli : LinearIndependent ℂ[T;T⁻¹] fun i : ι => D • (Pi.single i 1 : ι → ℂ[T;T⁻¹]) := by
        refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
        have := congrFun hc i
        simp [Finset.sum_apply, Pi.single_apply, hD] at this
        exact this
      have h1 := linearIndependent_le_span_aux' _ hli (Set.range u)
        (by rintro _ ⟨i, rfl⟩; exact hspan _)
      have h2 := Fintype.card_range_le u
      rw [Fintype.card_fin] at h2
      omega
    obtain ⟨y, hy⟩ : ∃ y, hermitianValue A (P w) y ≠ 0 := by
      by_contra h
      push Not at h
      refine hw ?_
      have hrow : Matrix.vecMul (P w) A = 0 := funext fun j => by
        have := h (Pi.single j 1)
        simp only [hermitianValue] at this
        rw [Matrix.vecMul, dotProduct, Pi.zero_apply, ← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single j (fun l _ hl => by
          rw [Pi.single_eq_of_ne hl, conjugate_zero, mul_zero])
          (fun hj => absurd (Finset.mem_univ j) hj), Pi.single_eq_same,
          show conjugate (1 : ℂ[T;T⁻¹]) = 1 from isSelfConj_one, mul_one]
      exact Matrix.eq_zero_of_vecMul_eq_zero hdet hrow
    have hpair : hermitianValue A (P w) (P y) ≠ 0 := by
      have h0 : hermitianValue A (P w) (∑ i, (q i * hermitianValue A y (u i)) • u i) = 0 := by
        rw [← hconj, hermitianValue_sum_left, ← conjugateHom_apply, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [conjugateHom_apply, conjugate_mul, hconj, hPorth, mul_zero]
      rw [hP y, hadd', h0, mul_zero, add_zero]
      exact mul_ne_zero (fun h => hD (by rw [← conjugate_conjugate D, h, conjugate_zero])) hy
    -- an anisotropic vector orthogonal to the family
    obtain ⟨x, hx, hxo⟩ : ∃ x, hermitianValue A x x ≠ 0 ∧ ∀ j, hermitianValue A x (u j) = 0 := by
      by_contra h
      push Not at h
      have hz : ∀ x, (∀ j, hermitianValue A x
          (u j) = 0) → hermitianValue A x x = 0 := fun x hx => by
        by_contra hne
        exact (h x hne).elim fun j hj => hj (hx j)
      set b := hermitianValue A (P w) (P y) with hb
      have h1 := hz ((1 : ℂ[T;T⁻¹]) • P w + b • P y) fun j => by
        rw [hadd, hPorth, hPorth, mul_zero, mul_zero, add_zero]
      rw [hadd, hadd', hadd', hz _ (hPorth w), hz _ (hPorth y), ← hconj (P w) (P y), ← hb,
        show conjugate (1 : ℂ[T;T⁻¹]) = 1 from isSelfConj_one] at h1
      have hcb : conjugate b ≠ 0 := fun h => hpair (by
        rw [← conjugate_conjugate b, h, conjugate_zero])
      have htwo : (2 : ℂ[T;T⁻¹]) ≠ 0 := fun h => by
        have h2 := congrArg (ev 0) h
        rw [show (2 : ℂ[T;T⁻¹]) = 1 + 1 from one_add_one_eq_two.symm, map_add, map_one,
          map_zero] at h2
        norm_num at h2
      refine mul_ne_zero htwo (mul_ne_zero hpair hcb) ?_
      linear_combination h1
    refine ⟨Fin.cons x u, Fin.cons (hermitianValue A x x) e, Fin.cases hx he,
      Fin.cases (Fin.cases ?_ fun j => ?_) fun i => Fin.cases ?_ fun j => ?_⟩
    · simp
    · simpa [(Fin.succ_ne_zero j).symm] using hxo j
    · rw [Fin.cons_succ, Fin.cons_zero, ← hconj, hxo i, conjugate_zero,
        if_neg (Fin.succ_ne_zero i)]
    · simp only [Fin.cons_succ, hu, Fin.succ_inj]

/-- **The signs of a diagonalisation.**  At a point where the matrix and the diagonal entries do
not degenerate, the eigenvalues of either sign are as many as the entries of that sign. -/
theorem card_pos_eq_of_orthogonal [DecidableEq ι] {A : Matrix ι ι ℂ[T;T⁻¹]} {n : ℕ}
    (hn : n = Fintype.card ι) {u : Fin n → ι → ℂ[T;T⁻¹]} {e : Fin n → ℂ[T;T⁻¹]}
    (hu : ∀ i j, hermitianValue A (u i) (u j) = if i = j then e i else 0) {x : ℝ}
    (hAx : (A.map (ev x)).IsHermitian) (hdet : (A.map (ev x)).det ≠ 0)
    (he : ∀ i, (ev x (e i)).re ≠ 0) :
    Fintype.card {i // 0 < 1 * hAx.eigenvalues i} = Fintype.card {i // 0 < (ev x (e i)).re} ∧
      Fintype.card {i // 0 < (-1) * hAx.eigenvalues i} =
        Fintype.card {i // (ev x (e i)).re < 0} := by
  classical
  have key : ∀ ε : ℝ, Fintype.card {i // 0 < ε * (ev x (e i)).re} ≤
      Fintype.card {i // 0 < ε * hAx.eigenvalues i} := by
    intro ε
    let L : ({i // 0 < ε * (ev x (e i)).re} → ℂ) →ₗ[ℂ] ι → ℂ :=
      Fintype.linearCombination ℂ fun k => fun i => conj (ev x (u k.1 i))
    have hval : ∀ c, star (L c) ⬝ᵥ (A.map (ev x)) *ᵥ L c =
        ∑ k, ((Complex.normSq (c k) : ℝ) : ℂ) * ev x (e k.1) := by
      intro c
      have h : ∀ k l, ∑ i, ∑ j, ev x (u k i) * ev x (A i j) * conj (ev x (u l j)) =
          ev x (if k = l then e k else 0) := fun k l => by
        rw [← hu, hermitianValue, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [map_mul, ev, eval_conjugate]
      calc star (L c) ⬝ᵥ (A.map (ev x)) *ᵥ L c
          = ∑ k, ∑ l, conj (c k) * c l *
              ∑ i, ∑ j, ev x (u k.1 i) * ev x (A i j) * conj (ev x (u l.1 j)) := by
            simp only [L, Fintype.linearCombination_apply, dotProduct, Matrix.mulVec,
              Pi.star_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul',
              Complex.star_def, Complex.conj_conj, Matrix.map_apply, Finset.mul_sum,
              Finset.sum_mul]
            refine Eq.trans (Finset.sum_congr rfl fun i _ =>
              (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans Finset.sum_comm) ?_
            refine Eq.trans Finset.sum_comm (Finset.sum_congr rfl fun k _ => ?_)
            refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm) ?_
            refine Eq.trans Finset.sum_comm (Finset.sum_congr rfl fun l _ => ?_)
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single k (fun l _ hl => by
              rw [h, if_neg fun h => hl (Subtype.ext h.symm), map_zero, mul_zero])
              (fun hk => absurd (Finset.mem_univ k) hk), h, if_pos rfl,
                  Complex.normSq_eq_conj_mul_self]
    have hpos : ∀ c, c ≠ 0 → 0 < ε * (star (L c) ⬝ᵥ (A.map (ev x)) *ᵥ L c).re := by
      intro c hc
      rw [hval, Complex.re_sum, Finset.mul_sum]
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hc
      refine Finset.sum_pos' (fun l _ => ?_) ⟨k, Finset.mem_univ _, ?_⟩ <;>
        rw [Complex.re_ofReal_mul, mul_left_comm]
      · exact mul_nonneg (Complex.normSq_nonneg _) l.2.le
      · exact mul_pos (Complex.normSq_pos.2 hk) k.2
    have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun c hc => by
      by_contra hne
      simpa [hc] using hpos c hne
    have := hAx.finrank_le_card_pos ε (LinearMap.range L) fun v hv hne => by
      obtain ⟨c, rfl⟩ := hv
      exact hpos c fun h => hne (by rw [h, map_zero])
    rwa [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card] at this
  have h1 := key 1
  have h2 := key (-1)
  have h3 := hAx.card_pos_add_card_neg hdet
  have h4 : Fintype.card {i // 0 < (ev x (e i)).re} + Fintype.card {i // (ev x (e i)).re < 0} =
      Fintype.card ι := by
    rw [Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.2 fun i _ a b => by linarith), ← hn]
    rw [show Finset.univ.filter (fun i => 0 < (ev x (e i)).re) ∪
      Finset.univ.filter (fun i => (ev x (e i)).re < 0) = Finset.univ from
      Finset.eq_univ_of_forall fun i => by
        simpa [or_comm] using (he i).lt_or_gt, Finset.card_univ, Fintype.card_fin]
  simp only [one_mul, neg_mul, neg_pos] at h1 h2 h3 ⊢
  omega

end FarTopology.CG.WittCircle
