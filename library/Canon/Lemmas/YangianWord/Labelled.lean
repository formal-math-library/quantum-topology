/-
Words with labelled letters and polynomials in the labels.
-/
import Canon.Lemmas.YangianWord.Triangular

/-!
# Labelled words

A word of letters `(colour, label)` with distinct labels and a polynomial in variables indexed by
the labels give an element of the free lowering module: a monomial gives the word whose modes are
its exponents.  On such elements the Cartan series multiply the polynomial by their factors, and a
raising operator removes one letter and takes the residue in its variable.

## Main declarations

* `YangianWord.word w`: the element of a labelled word and a polynomial.
* `YangianWord.cartanSeries B δ i w`: the Cartan series of colour `i` on the labelled word `w`.
* `YangianWord.cartan_word`, `YangianWord.raise_word`: the two formulas.
-/

noncomputable section

open PowerSeries (coeff)
open MvPolynomial
open Finset (antidiagonal)

namespace YangianWord

variable {K : Type*} [CommRing K] {ι : Type*}

/-- The word whose modes are read off an exponent vector. -/
def exponents (w : List (ι × ℕ)) (e : ℕ →₀ ℕ) : List (ι × ℕ) :=
  w.map fun x => (x.1, e x.2)

/-- The element of the free lowering module of a labelled word and a polynomial in the labels. -/
def word (w : List (ι × ℕ)) : MvPolynomial ℕ K →ₗ[K] Word K ι :=
  (MvPolynomial.basisMonomials ℕ K).constr K fun e => Finsupp.single (exponents w e) 1

/-- The element of a monomial. -/
theorem word_monomial (w : List (ι × ℕ)) (e : ℕ →₀ ℕ) (c : K) :
    word w (monomial e c) = Finsupp.single (exponents w e) c := by
  have h := (MvPolynomial.basisMonomials ℕ K).constr_basis K
    (fun e => Finsupp.single (exponents w e) (1 : K)) e
  simp only [MvPolynomial.coe_basisMonomials] at h
  rw [show (monomial e c : MvPolynomial ℕ K) = c • monomial e 1 by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, word, h, Finsupp.smul_single_one]

/-- A lowering operator adds a letter with a new label. -/
theorem lower_word (j : ι) (a : ℕ) {l : ℕ} {w : List (ι × ℕ)} (hl : l ∉ w.map Prod.snd)
    {g : MvPolynomial ℕ K} (hg : g ∈ supported K ({l}ᶜ : Set ℕ)) :
    lower (j, a) (word w g) = word ((j, l) :: w) (X l ^ a * g) := by
  classical
  rw [g.as_sum, map_sum, map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hel : e l = 0 := by
    by_contra h
    have hmem : l ∈ g.vars :=
      (MvPolynomial.mem_vars_iff_mem_support _).2 ⟨e, he, Finsupp.mem_support_iff.2 h⟩
    simpa using mem_supported.1 hg hmem
  rw [X_pow_eq_monomial, monomial_mul, one_mul, word_monomial, word_monomial, lower_single]
  congr 1
  simp only [exponents, List.map_cons]
  congr 1
  · simp [hel]
  · refine List.map_congr_left fun x hx => ?_
    have hne : x.2 ≠ l := fun h => hl (h ▸ List.mem_map_of_mem hx)
    simp [Finsupp.single_eq_of_ne hne]

/-- A polynomial lowering operator adds a letter with a new label. -/
theorem lowerPoly_word (j : ι) (q : Polynomial K) {l : ℕ} {w : List (ι × ℕ)}
    (hl : l ∉ w.map Prod.snd) {g : MvPolynomial ℕ K} (hg : g ∈ supported K ({l}ᶜ : Set ℕ)) :
    lowerPoly j q (word w g) = word ((j, l) :: w) (Polynomial.aeval (X l) q * g) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, map_add, add_mul, map_add]
  | monomial a c =>
    rw [lowerPoly_monomial, LinearMap.smul_apply, lower_word j a hl hg, Polynomial.aeval_monomial,
      MvPolynomial.algebraMap_eq, mul_assoc, ← MvPolynomial.smul_eq_C_mul, map_smul]

variable (B : ι → ι → K) (δ : ι → ℕ → K)

/-- The factor by which the Cartan series of colour `i` passes the labelled letter `x`. -/
def passLabel (i : ι) (x : ι × ℕ) : PowerSeries (MvPolynomial ℕ K) :=
  transfer (C (B i x.1)) (X x.2)

/-- The series by which the Cartan series of colour `i` acts on a labelled word. -/
def cartanSeries (i : ι) (w : List (ι × ℕ)) : PowerSeries (MvPolynomial ℕ K) :=
  PowerSeries.map C (series δ i) * (w.map (passLabel B i)).prod

/-- A letter contributes its factor to the Cartan series of a word. -/
theorem cartanSeries_cons (i : ι) (x : ι × ℕ) (w : List (ι × ℕ)) :
    cartanSeries B δ i (x :: w) = passLabel B i x * cartanSeries B δ i w := by
  rw [cartanSeries, cartanSeries, List.map_cons, List.prod_cons, mul_left_comm]

/-- Rearranged words have the same Cartan series. -/
theorem cartanSeries_perm (i : ι) {w w' : List (ι × ℕ)} (h : w.Perm w') :
    cartanSeries B δ i w = cartanSeries B δ i w' := by
  rw [cartanSeries, cartanSeries, (h.map _).prod_eq]

/-- The coefficients of a product of series lie in any subalgebra containing those of the
factors. -/
theorem coeff_mul_mem {T : Subalgebra K (MvPolynomial ℕ K)}
    {S U : PowerSeries (MvPolynomial ℕ K)} (hS : ∀ n, coeff n S ∈ T) (hU : ∀ n, coeff n U ∈ T)
    (n : ℕ) : coeff n (S * U) ∈ T := by
  rw [PowerSeries.coeff_mul]
  exact sum_mem fun p _ => mul_mem (hS _) (hU _)

/-- The coefficients of a geometric series lie in a subalgebra containing its ratio. -/
theorem coeff_geom_mem {T : Subalgebra K (MvPolynomial ℕ K)} {c : MvPolynomial ℕ K} (hc : c ∈ T)
    (n : ℕ) : coeff n (geom c) ∈ T := by
  rw [coeff_geom]; exact pow_mem hc n

/-- The coefficients of `1 - c t` lie in a subalgebra containing `c`. -/
theorem coeff_one_sub_mem {T : Subalgebra K (MvPolynomial ℕ K)} {c : MvPolynomial ℕ K} (hc : c ∈ T)
    (n : ℕ) : coeff n (1 - PowerSeries.C c * PowerSeries.X) ∈ T := by
  rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  refine sub_mem ?_ (mul_mem hc ?_) <;> split_ifs
  exacts [one_mem _, zero_mem _, one_mem _, zero_mem _]

/-- The Cartan series of a word involves only variables of a set containing its labels. -/
theorem coeff_cartanSeries_mem (i : ι) {t : Set ℕ} {w : List (ι × ℕ)}
    (hw : ∀ x ∈ w, x.2 ∈ t) (n : ℕ) : coeff n (cartanSeries B δ i w) ∈ supported K t := by
  have hC : ∀ c : K, C c ∈ supported K t := fun c => (supported K t).algebraMap_mem c
  induction w generalizing n with
  | nil =>
    rw [cartanSeries, List.map_nil, List.prod_nil, mul_one, PowerSeries.coeff_map]
    exact hC _
  | cons x w ih =>
    rw [cartanSeries_cons]
    refine coeff_mul_mem (fun m => ?_) (fun m => ih (fun y hy => hw y (by simp [hy])) m) n
    have hX : X x.2 ∈ supported K t :=
      Algebra.subset_adjoin (Set.mem_image_of_mem _ (hw x (by simp)))
    exact coeff_mul_mem (coeff_one_sub_mem (add_mem hX (hC _)))
      (coeff_geom_mem (sub_mem hX (hC _))) m

/-- The Cartan series of a word is free of labels not in it. -/
theorem coeff_cartanSeries_free (i : ι) {l : ℕ} {w : List (ι × ℕ)} (hl : l ∉ w.map Prod.snd)
    (n : ℕ) : coeff n (cartanSeries B δ i w) ∈ supported K ({l}ᶜ : Set ℕ) :=
  coeff_cartanSeries_mem B δ i (t := ({l}ᶜ : Set ℕ))
    (fun x hx h => hl (List.mem_map.2 ⟨x, hx, Set.mem_singleton_iff.1 h⟩)) n

/-- A Cartan coefficient multiplies the polynomial of a labelled word. -/
theorem cartan_word (i : ι) (n : ℕ) {w : List (ι × ℕ)} (hw : (w.map Prod.snd).Nodup)
    (g : MvPolynomial ℕ K) :
    cartan B δ i n (word w g) = word w (g * coeff n (cartanSeries B δ i w)) := by
  induction w generalizing n g with
  | nil =>
    induction g using MvPolynomial.induction_on' with
    | monomial e c =>
      rw [cartanSeries, List.map_nil, List.prod_nil, mul_one, PowerSeries.coeff_map, mul_comm,
        C_mul_monomial, word_monomial, word_monomial, ← Finsupp.smul_single_one, map_smul,
        cartan_single]
      simp [exponents, cartanWord, mul_comm]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_mul, map_add]
  | cons x w ih =>
    obtain ⟨j, l⟩ := x
    rw [List.map_cons, List.nodup_cons] at hw
    induction g using induction_on_var l with
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_mul, map_add]
    | pow a m hm =>
      rw [← lower_word j a hw.1 hm, cartan_lower, cartanSeries_cons, PowerSeries.coeff_mul,
        Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [ih p.2 hw.2, lowerPoly_word j _ hw.1
        (mul_mem hm (coeff_cartanSeries_free B δ i hw.1 _))]
      congr 1
      rw [map_mul, map_pow, Polynomial.aeval_X, passFactor, passLabel]
      have h : Polynomial.aeval (X l : MvPolynomial ℕ K)
          (coeff p.1 (transfer (Polynomial.C (B i j)) Polynomial.X))
          = coeff p.1 (transfer (C (B i j)) (X l)) := by
        rw [← AlgHom.coe_toRingHom, ← PowerSeries.coeff_map, map_transfer]
        simp
      rw [h]; ring

variable [DecidableEq ι]

/-- The part of a word after a letter. -/
def after (x : ι × ℕ) : List (ι × ℕ) → List (ι × ℕ)
  | [] => []
  | y :: w => if y = x then w else after x w

/-- The part of a word before a letter. -/
def before (x : ι × ℕ) : List (ι × ℕ) → List (ι × ℕ)
  | [] => []
  | y :: w => if y = x then [] else y :: before x w

/-- A word splits at each of its letters. -/
theorem before_append_after {x : ι × ℕ} {w : List (ι × ℕ)} (hx : x ∈ w) :
    before x w ++ x :: after x w = w := by
  induction w with
  | nil => simp at hx
  | cons y w ih =>
    by_cases h : y = x
    · simp [before, after, h]
    · simp only [before, after, h, ↓reduceIte, List.cons_append]
      rw [ih ((List.mem_cons.1 hx).resolve_left (Ne.symm h))]

/-- Removing a letter joins the two parts of the word. -/
theorem erase_eq_before_append_after {x : ι × ℕ} {w : List (ι × ℕ)} (hx : x ∈ w) :
    w.erase x = before x w ++ after x w := by
  induction w with
  | nil => simp at hx
  | cons y w ih =>
    by_cases h : y = x
    · simp [before, after, h]
    · rw [List.erase_cons_tail (by simpa using h),
        ih ((List.mem_cons.1 hx).resolve_left (Ne.symm h))]
      simp [before, after, h]

/-- The part after a letter consists of letters of the word. -/
theorem after_subset (x : ι × ℕ) (w : List (ι × ℕ)) : after x w ⊆ w := by
  induction w with
  | nil => simp [after]
  | cons y w ih =>
    rw [after]; split
    · exact List.subset_cons_self _ _
    · exact List.Subset.trans ih (List.subset_cons_self _ _)

/-- A raising operator removes a letter and takes a residue in its variable. -/
theorem raise_word (i : ι) (r : ℕ) {w : List (ι × ℕ)} (hw : (w.map Prod.snd).Nodup)
    (g : MvPolynomial ℕ K) :
    raise B δ i r (word w g) = ∑ x ∈ w.toFinset with x.1 = i,
      word (w.erase x) (res x.2 (cartanSeries B δ i (after x w)) (X x.2 ^ r * g)) := by
  induction w generalizing g with
  | nil =>
    induction g using MvPolynomial.induction_on' with
    | monomial e c => simp [word_monomial, exponents]
    | add p q hp hq => rw [map_add, map_add, hp, hq]; simp
  | cons x w ih =>
    obtain ⟨j, l⟩ := x
    rw [List.map_cons, List.nodup_cons] at hw
    induction g using induction_on_var l with
    | add p q hp hq =>
      rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
      simp only [mul_add, map_add]
    | pow a m hm =>
      have hmem : (j, l) ∉ w.toFinset := fun h =>
        hw.1 (List.mem_map_of_mem (List.mem_toFinset.1 h))
      rw [← lower_word j a hw.1 hm, raise_lower, ih hw.2, List.toFinset_cons,
        Finset.filter_insert]
      have htail : lower (j, a) (∑ x ∈ w.toFinset with x.1 = i,
            word (w.erase x) (res x.2 (cartanSeries B δ i (after x w)) (X x.2 ^ r * m)))
          = ∑ x ∈ w.toFinset with x.1 = i, word (((j, l) :: w).erase x)
              (res x.2 (cartanSeries B δ i (after x ((j, l) :: w)))
                (X x.2 ^ r * (X l ^ a * m))) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_filter, List.mem_toFinset] at hx
        have hne : (j, l) ≠ x := fun h => hmem (List.mem_toFinset.2 (h ▸ hx.1))
        have hlx : x.2 ≠ l := fun h => hw.1 (List.mem_map.2 ⟨x, hx.1, h⟩)
        have hlw : ∀ {w' : List (ι × ℕ)}, w' ⊆ w → l ∉ w'.map Prod.snd := fun hs h =>
          hw.1 (List.map_subset _ hs h)
        rw [List.erase_cons_tail (by simpa using hne)]
        simp only [after, hne, ↓reduceIte]
        have hXl : (X l ^ a : MvPolynomial ℕ K) ∈ supported K ({x.2}ᶜ : Set ℕ) :=
          pow_mem (Algebra.subset_adjoin (Set.mem_image_of_mem _ (Ne.symm hlx))) a
        have hXx : (X x.2 ^ r : MvPolynomial ℕ K) ∈ supported K ({l}ᶜ : Set ℕ) :=
          pow_mem (Algebra.subset_adjoin (Set.mem_image_of_mem _ hlx)) r
        rw [lower_word j a (hlw List.erase_subset) (res_mem_supported_of_mem
          (coeff_cartanSeries_free B δ i (hlw (after_subset x w))) (mul_mem hXx hm)),
          mul_left_comm (X x.2 ^ r), res_mul_of_free hXl]
      rw [htail]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, Finset.sum_insert (fun h => hmem (Finset.mem_filter.1 h).1),
          add_comm, cartan_word B δ i _ hw.2, List.erase_cons_head]
        simp only [after, ↓reduceIte]
        rw [← mul_assoc, ← pow_add, res_X_pow_mul _ _ hm, mul_comm]
      · rw [if_neg hij, add_zero, if_neg (show ¬ (j, l).1 = i from fun h => hij h.symm)]

end YangianWord
