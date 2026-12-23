/-
Points in the image of a polynomial self-map with invertible linear part.
-/
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The image of a polynomial map over a finite field

A polynomial map of bounded degree of the `n`-space over a finite field with `q` elements, whose
linear part at the origin is invertible, takes at least `q ^ n / B` values, for a constant `B`
which depends only on `n` and the degree, once `q ≥ B`.

The coordinates of the map are algebraically independent, so by counting monomials each variable
satisfies an equation of bounded degree over them, and off the zeros of finitely many polynomials
of bounded degree the fibres have bounded size.

## Main results

* `MasbaumReid.aeval_ne_zero_of_det_linearPart_ne_zero`: the algebraic independence.
* `MasbaumReid.exists_le_mul_card_image`: the count.
-/

noncomputable section

open Finset

namespace MasbaumReid

open MvPolynomial

variable {σ : Type*} {F : Type} [Field F]

/-- Scaling all variables by one polynomial variable. -/
def scaleHom : MvPolynomial σ F →ₐ[F] Polynomial (MvPolynomial σ F) :=
  aeval fun j => Polynomial.C (X j) * Polynomial.X

/-- A homogeneous polynomial scales by the power of its degree. -/
theorem aeval_mul_of_isHomogeneous {A : Type*} [CommRing A] [Algebra F A] {h : MvPolynomial σ F}
    {k : ℕ} (hh : h.IsHomogeneous k) (s : A) (v : σ → A) :
    aeval (fun i => v i * s) h = aeval v h * s ^ k := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, sum_mul]
  refine sum_congr rfl fun e he => ?_
  rw [mul_assoc]
  congr 1
  simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  congr 2
  have := hh (mem_support_iff.1 he)
  have hdeg : e.degree = Finsupp.weight (1 : σ → ℕ) e := by rw [Finsupp.degree_eq_weight_one]; rfl
  exact hdeg.trans this

/-- The coefficients of a scaled polynomial are its homogeneous parts. -/
theorem coeff_scaleHom (p : MvPolynomial σ F) (k : ℕ) :
    (scaleHom p).coeff k = homogeneousComponent k p := by
  conv_lhs => rw [← sum_homogeneousComponent p]
  simp only [map_sum, Polynomial.finsetSum_coeff]
  have h : ∀ i, scaleHom (homogeneousComponent i p) =
      Polynomial.C (homogeneousComponent i p) * Polynomial.X ^ i := fun i => by
    rw [scaleHom, aeval_mul_of_isHomogeneous (homogeneousComponent_isHomogeneous i p)]
    congr 1
    induction homogeneousComponent i p using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a j ha => simp [map_mul, ha]
  simp only [h, Polynomial.coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [homogeneousComponent_eq_zero]
    simpa using hk

variable {n : ℕ}

/-- The matrix of the linear part of a polynomial map. -/
def linearPart (f : Fin n → MvPolynomial (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  fun i j => coeff (Finsupp.single j 1) (f i)

/-- The linear part is the homogeneous component of degree one. -/
theorem homogeneousComponent_one_eq (p : MvPolynomial (Fin n) F) :
    homogeneousComponent 1 p = ∑ j, C (coeff (Finsupp.single j 1) p) * X j := by
  classical
  ext e
  rw [coeff_homogeneousComponent, coeff_sum]
  simp only [coeff_C_mul, coeff_X]
  by_cases he : e.degree = 1
  · obtain ⟨i, rfl⟩ : ∃ i, e = Finsupp.single i 1 := by
      obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
        by_contra hc
        push Not at hc
        simp [show e = 0 from Finsupp.ext hc] at he
      have hsplit := map_add Finsupp.degree (e.erase i) (Finsupp.single i (e i))
      rw [Finsupp.erase_add_single, he, Finsupp.degree_single] at hsplit
      have hz : (e.erase i).degree = 0 := by omega
      have hi1 : e i = 1 := by omega
      exact ⟨i, by rw [← Finsupp.erase_add_single i e, hi1, (Finsupp.degree_eq_zero_iff _).1 hz,
        zero_add]⟩
    simp [Finsupp.single_eq_single_iff, eq_comm]
  · rw [if_neg he, sum_eq_zero]
    intro j _
    rw [if_neg, mul_zero]
    rintro rfl
    simp at he

/-- Substituting an invertible linear map is injective. -/
theorem aeval_linear_injective {L : Matrix (Fin n) (Fin n) F} (hL : L.det ≠ 0) :
    Function.Injective
      (aeval fun i => ∑ j, C (L i j) * X j : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F) := by
  refine Function.LeftInverse.injective
    (g := (aeval fun i => ∑ j, C (L⁻¹ i j) * X j :
      MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F)) fun p => ?_
  rw [← AlgHom.comp_apply]
  conv_rhs => rw [← AlgHom.id_apply (R := F) p]
  congr 1
  refine algHom_ext fun i => ?_
  have h1 := Matrix.mul_nonsing_inv L (Ne.isUnit hL)
  simp only [AlgHom.comp_apply, aeval_X, map_sum, map_mul, aeval_C, AlgHom.id_apply, mul_sum]
  rw [sum_comm]
  simp only [← mul_assoc, algebraMap_eq, ← map_mul, ← sum_mul, ← map_sum, ← Matrix.mul_apply, h1]
  simp [Matrix.one_apply]

/-- **Algebraic independence.**  A polynomial map without constant term and with invertible linear
part satisfies no relation. -/
theorem aeval_ne_zero_of_det_linearPart_ne_zero {f : Fin n → MvPolynomial (Fin n) F}
    (h0 : ∀ i, coeff 0 (f i) = 0) (hL : (linearPart f).det ≠ 0) {H : MvPolynomial (Fin n) F}
    (hH : H ≠ 0) : aeval f H ≠ 0 := by
  classical
  intro h
  have hex : ∃ k, homogeneousComponent k H ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hH (by rw [← sum_homogeneousComponent H]; exact sum_eq_zero fun i _ => hc i)
  let k := Nat.find hex
  refine Nat.find_spec hex (aeval_linear_injective hL ?_)
  rw [map_zero]
  let G : Fin n → Polynomial (MvPolynomial (Fin n) F) := fun i => (scaleHom (f i)).divX
  have hG : ∀ i, scaleHom (f i) = G i * Polynomial.X := fun i => by
    conv_lhs => rw [← Polynomial.divX_mul_X_add (scaleHom (f i))]
    simp [coeff_scaleHom, h0, G]
  have hG0 : ∀ i, (G i).coeff 0 = ∑ j, C (linearPart f i j) * X j := fun i => by
    rw [Polynomial.coeff_divX, coeff_scaleHom, homogeneousComponent_one_eq]
    rfl
  have key : scaleHom (aeval f H) =
      ∑ j ∈ range (H.totalDegree + 1), aeval G (homogeneousComponent j H) * Polynomial.X ^ j := by
    conv_lhs => rw [← sum_homogeneousComponent H]
    simp only [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [comp_aeval_apply]
    rw [show (fun i => scaleHom (f i)) = fun i => G i * Polynomial.X from funext hG]
    exact aeval_mul_of_isHomogeneous (homogeneousComponent_isHomogeneous j H) _ _
  have hc := congrArg (fun P => Polynomial.coeff P k) key
  rw [h, map_zero, Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc
  rw [sum_eq_single k] at hc
  · rw [Polynomial.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self] at hc
    refine Eq.trans ?_ hc.symm
    let φ : Polynomial (MvPolynomial (Fin n) F) →ₐ[F] MvPolynomial (Fin n) F :=
      (Polynomial.aeval (0 : MvPolynomial (Fin n) F)).restrictScalars F
    have hφ : ∀ P, φ P = P.coeff 0 := fun P => by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact Polynomial.aeval_def _ _ |>.trans rfl
    rw [← hφ, comp_aeval_apply]
    simp only [hφ, hG0]
    rfl
  · intro j _ hj
    rw [Polynomial.coeff_mul_X_pow']
    split_ifs with hjk
    · rw [show homogeneousComponent j H = 0 by
        by_contra hne
        exact hj (le_antisymm hjk (Nat.find_min' hex hne))]
      simp
    · rfl
  · intro hk
    rw [homogeneousComponent_eq_zero _ H (by simpa using hk)]
    simp

/-- Each variable satisfies an equation of bounded degree over the coordinates. -/
theorem exists_relation (f : Fin n → MvPolynomial (Fin n) F) {d E : ℕ}
    (hd : ∀ i, (f i).totalDegree ≤ d) (hE : ((n * d + 1) * E) ^ n < E ^ (n + 1)) (i : Fin n) :
    ∃ h : Fin E → MvPolynomial (Fin n) F, h ≠ 0 ∧ (∀ a, (h a).totalDegree ≤ n * E) ∧
      ∑ a : Fin E, X i ^ (a : ℕ) * aeval f (h a) = 0 := by
  classical
  let expo : (Fin n → Fin E) → (Fin n →₀ ℕ) := fun b =>
    Finsupp.equivFunOnFinite.symm fun j => (b j : ℕ)
  let P : Fin E × (Fin n → Fin E) → MvPolynomial (Fin n) F := fun x =>
    X i ^ (x.1 : ℕ) * aeval f (monomial (expo x.2) (1 : F))
  have hP : ∀ x, (P x).totalDegree < (n * d + 1) * E := fun x => by
    refine (totalDegree_mul _ _).trans_lt ?_
    have h1 : (X i ^ (x.1 : ℕ) : MvPolynomial (Fin n) F).totalDegree ≤ x.1 := by
      rw [totalDegree_X_pow]
    have h2 : (aeval f (monomial (expo x.2) (1 : F))).totalDegree ≤ ∑ _j : Fin n, d * E := by
      rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
      refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun j _ => ?_)
      refine (totalDegree_pow _ _).trans ((mul_comm _ _).trans_le ?_)
      exact Nat.mul_le_mul (hd j) (by simp [expo, le_of_lt (x.2 j).isLt])
    have := x.1.isLt
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
    refine lt_of_le_of_lt (Nat.add_le_add h1 h2) ?_
    rw [add_one_mul, mul_assoc]
    omega
  let Φ : (Fin E × (Fin n → Fin E) → F) →ₗ[F]
      ((Fin n → Fin ((n * d + 1) * E)) → F) :=
    LinearMap.pi fun e => ∑ x, coeff (Finsupp.equivFunOnFinite.symm fun j => (e j : ℕ)) (P x) •
      LinearMap.proj x
  obtain ⟨c, hc, hc0⟩ : ∃ c, Φ c = 0 ∧ c ≠ 0 := by
    by_contra hne
    push Not at hne
    have := LinearMap.finrank_le_finrank_of_injective (f := Φ)
      (LinearMap.ker_eq_bot.1 (eq_bot_iff.2 fun c hc => hne c hc))
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin] at this
    rw [pow_succ'] at hE
    omega
  refine ⟨fun a => ∑ b, C (c (a, b)) * monomial (expo b) 1, ?_, fun a => ?_, ?_⟩
  · intro h
    obtain ⟨⟨a, b⟩, hab⟩ := Function.ne_iff.1 hc0
    have := congrArg (coeff (expo b)) (congrFun h a)
    simp only [Pi.zero_apply, coeff_sum, coeff_C_mul, coeff_monomial, coeff_zero] at this
    rw [sum_eq_single b] at this
    · simpa using hab (by simpa using this)
    · intro b' _ hb'
      rw [if_neg, mul_zero]
      intro he
      exact hb' (funext fun j => Fin.ext (by simpa [expo] using DFunLike.congr_fun he j))
    · simp
  · refine totalDegree_finsetSum_le fun b _ => ?_
    rw [C_mul_monomial]
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (by simp)]
    refine (sum_le_sum fun j _ => (le_of_lt (b j).isLt : (expo b j) ≤ E)).trans ?_
    simp
  · have hzero : ∑ x, C (c x) * P x = 0 := by
      ext e
      rw [coeff_zero, coeff_sum]
      by_cases he : ∀ j, e j < (n * d + 1) * E
      · have := congrFun hc fun j => ⟨e j, he j⟩
        simp only [Φ, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply, Pi.zero_apply,
          LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] at this
        refine Eq.trans (sum_congr rfl fun x _ => ?_) this
        rw [coeff_C_mul, mul_comm]
        congr 2
        exact Finsupp.ext fun j => rfl
      · push Not at he
        obtain ⟨j, hj⟩ := he
        refine sum_eq_zero fun x _ => ?_
        rw [coeff_C_mul, coeff_eq_zero_of_totalDegree_lt, mul_zero]
        refine (hP x).trans_le (hj.trans ?_)
        by_cases hs : j ∈ e.support
        · exact single_le_sum (fun k _ => Nat.zero_le _) hs
        · simp [Finsupp.notMem_support_iff.1 hs]
    refine Eq.trans ?_ hzero
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [map_mul, aeval_C, algebraMap_eq]
    show _ = C (c (a, b)) * P (a, b)
    simp only [P]
    ring

variable [Fintype F] [DecidableEq F]

/-- The number of zeros of a polynomial. -/
theorem card_zeros_le {p : MvPolynomial (Fin n) F} (hp : p ≠ 0) {D : ℕ}
    (hD : p.totalDegree ≤ D) :
    #{t : Fin n → F | eval t p = 0} * Fintype.card F ≤ D * Fintype.card F ^ n := by
  have h := schwartz_zippel_totalDegree hp univ
  rw [Fintype.piFinset_univ, card_univ] at h
  have hq : (0 : NNRat) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ (by positivity) hq] at h
  have : (#{t : Fin n → F | eval t p = 0} : NNRat) * Fintype.card F ≤
      (D : NNRat) * (Fintype.card F : NNRat) ^ n :=
    h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hD) zero_le)
  exact_mod_cast this

/-- **The count.** -/
theorem exists_le_mul_card_image (n d : ℕ) :
    ∃ B : ℕ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
      (f : Fin n → MvPolynomial (Fin n) F), (∀ i, (f i).totalDegree ≤ d) →
        (∀ i, coeff 0 (f i) = 0) → (linearPart f).det ≠ 0 → B ≤ Fintype.card F →
          Fintype.card F ^ n ≤ B * #(univ.image fun t : Fin n → F => fun i => eval t (f i)) := by
  set E : ℕ := (n * d + 1) ^ n + 1 with hEdef
  have hE : ((n * d + 1) * E) ^ n < E ^ (n + 1) := by
    rw [mul_pow, pow_succ']
    exact mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) n)
  refine ⟨2 * E ^ n + 2 * (n * (n * E * d)) + 1, fun F _ _ _ f hd h0 hL hq => ?_⟩
  set q := Fintype.card F
  choose h hh hdeg hrel using exists_relation f hd hE
  choose a ha using fun i => Function.ne_iff.1 (hh i)
  have hne : ∀ i, aeval f (h i (a i)) ≠ 0 := fun i =>
    aeval_ne_zero_of_det_linearPart_ne_zero h0 hL (ha i)
  have hdeg' : ∀ i, (aeval f (h i (a i))).totalDegree ≤ n * E * d := fun i => by
    rw [(h i (a i)).as_sum, map_sum]
    refine totalDegree_finsetSum_le fun e he => ?_
    rw [aeval_monomial, algebraMap_eq]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Finsupp.prod]
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (sum_le_sum fun j _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hd j))).trans ?_
    rw [← sum_mul]
    exact Nat.mul_le_mul_right _ ((le_totalDegree he).trans (hdeg i _))
  set ev : (Fin n → F) → (Fin n → F) := fun t i => eval t (f i)
  have hev : ∀ t p, eval t (aeval f p) = eval (ev t) p := fun t p => by
    rw [← aeval_eq_eval (f := t), comp_aeval_apply, aeval_eq_eval]
    rfl
  set bad : Finset (Fin n → F) :=
    univ.biUnion fun i => {t | eval t (aeval f (h i (a i))) = 0} with hbad
  have hbadcard : bad.card * q ≤ n * (n * E * d) * q ^ n := by
    refine (Nat.mul_le_mul_right q card_biUnion_le).trans ?_
    rw [sum_mul]
    refine (sum_le_sum fun i _ => card_zeros_le (hne i) (hdeg' i)).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    exact le_of_eq (by simp only [q]; ring)
  have hgood : #(univ \ bad) ≤ E ^ n * #((univ \ bad).image ev) := by
    refine card_le_mul_card_image _ _ fun y hy => ?_
    obtain ⟨t₀, ht₀, rfl⟩ := mem_image.1 hy
    simp only [bad, mem_sdiff, mem_univ, true_and, mem_biUnion, mem_filter, not_exists] at ht₀
    let Q : Fin n → Polynomial F := fun i =>
      ∑ b : Fin E, Polynomial.C (eval (ev t₀) (h i b)) * Polynomial.X ^ (b : ℕ)
    have hQ : ∀ i, Q i ≠ 0 := fun i hz => by
      have := congrArg (fun P => Polynomial.coeff P (a i : ℕ)) hz
      simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_zero, Fin.val_inj, sum_ite_eq, mem_univ, if_true] at this
      exact ht₀ i (by rw [hev]; exact this)
    have hQd : ∀ i, #(Q i).roots.toFinset ≤ E := fun i => by
      refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_of_lt b.isLt)
    refine (card_le_card (t := Fintype.piFinset fun i => (Q i).roots.toFinset) fun t ht => ?_).trans
      ?_
    · simp only [mem_filter] at ht
      simp only [Fintype.mem_piFinset, Multiset.mem_toFinset, Polynomial.mem_roots', ne_eq]
      refine fun i => ⟨hQ i, ?_⟩
      have := congrArg (eval t) (hrel i)
      simp only [map_sum, map_mul, map_pow, eval_X, hev, ht.2, map_zero] at this
      simp only [Q, Polynomial.IsRoot, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      refine Eq.trans (sum_congr rfl fun b _ => ?_) this
      exact mul_comm _ _
    · rw [Fintype.card_piFinset]
      exact (prod_le_prod' fun i _ => hQd i).trans (by simp)
  have himg : #((univ \ bad).image ev) ≤ #(univ.image ev) :=
    card_le_card (image_subset_image (subset_univ _))
  have htot : q ^ n ≤ bad.card + #(univ \ bad) := by
    rw [add_comm, card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fun,
      Fintype.card_fin]
  have h2 : 2 * bad.card ≤ q ^ n := by
    refine Nat.le_of_mul_le_mul_right (c := q) ?_ Fintype.card_pos
    have := Nat.mul_le_mul_left (q ^ n) (show 2 * (n * (n * E * d)) ≤ q by omega)
    nlinarith
  have h3 := hgood.trans (Nat.mul_le_mul_left _ himg)
  have h4 : (2 * E ^ n) * #(univ.image ev) ≤
      (2 * E ^ n + 2 * (n * (n * E * d)) + 1) * #(univ.image ev) :=
    Nat.mul_le_mul_right _ (by omega)
  linarith

end MasbaumReid
