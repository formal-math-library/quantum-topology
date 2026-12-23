import Canon.Lemmas.Soergel.BlockBimodule.Basic
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Finset.Max

/-!
# The diagonal class of `R ⊗_{R^P} R` and its highest divided difference

For a colouring `c` of the variables the element `Δ = ∏ (x_a ⊗ 1 - 1 ⊗ x_b)`, over the pairs
`a < b` of one colour, of `R ⊗_{R^P} R` is central: every variable acts on it in the same way
from both sides (`Soergel.xl_blockDiagonal`).  When the colour classes are intervals, a word of
neighbouring transpositions inside them, of the length of the longest one, has divided differences
that take `Δ` to `1 ⊗ 1` (`Soergel.exists_foldr_blockDemazure_blockDiagonal`): up to terms of
lower degree on the left, which they kill, `Δ` is the staircase monomial.
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Soergel

section Product

variable {α A : Type*} [LinearOrder α] [CommRing A]

open scoped Classical in
/-- The product of the differences `x a - y b` over the pairs `a < b` in a finite set. -/
def pairProd (x y : α → A) (s : Finset α) : A :=
  ∏ a ∈ s, ∏ b ∈ s with a < b, (x a - y b)

/-- Adding an element below all of a finite set adds its row of differences. -/
theorem pairProd_insert (x y : α → A) {a : α} {s : Finset α} (ha : ∀ b ∈ s, a < b) :
    pairProd x y (insert a s) = (∏ b ∈ s, (x a - y b)) * pairProd x y s := by
  classical
  have has : a ∉ s := fun h => lt_irrefl a (ha a h)
  unfold pairProd
  rw [Finset.prod_insert has]
  congr 1
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext b
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun h => h.1.resolve_left h.2.ne', fun h => ⟨Or.inr h, ha b h⟩⟩
  · refine Finset.prod_congr rfl fun b hb => Finset.prod_congr ?_ fun _ _ => rfl
    rw [Finset.filter_insert, if_neg (ha b hb).not_gt]

/-- If two families have the same characteristic polynomial after multiplication by `e`, their
differences kill `e` times the product of the differences over the ordered pairs. -/
theorem sub_mul_pairProd_eq_zero (x y : α → A) (s : Finset α) (e : A)
    (h : Polynomial.C e * ∏ b ∈ s, (Polynomial.X - Polynomial.C (x b)) =
      Polynomial.C e * ∏ b ∈ s, (Polynomial.X - Polynomial.C (y b))) :
    ∀ p ∈ s, (x p - y p) * (e * pairProd x y s) = 0 := by
  classical
  induction s using Finset.induction_on_min generalizing e with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.prod_insert has, Finset.prod_insert has] at h
    have h0 := congrArg (Polynomial.eval (x a)) h
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_prod, sub_self, zero_mul, mul_zero] at h0
    rw [pairProd_insert x y ha]
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · linear_combination -pairProd x y s * h0
    · rw [← mul_assoc e]
      refine ih (e * ∏ b ∈ s, (x a - y b)) ?_ p hp
      have hC : Polynomial.C (e * ∏ b ∈ s, (x a - y b)) *
          (Polynomial.C (x a) - Polynomial.C (y a)) = 0 := by
        rw [← Polynomial.C_sub, ← Polynomial.C_mul, show e * (∏ b ∈ s, (x a - y b)) * (x a - y a) =
          0 by linear_combination -h0, map_zero]
      refine (Polynomial.monic_X_sub_C (x a)).isRegular.left ?_
      simp only [map_mul] at hC ⊢
      linear_combination Polynomial.C (∏ b ∈ s, (x a - y b)) * h +
        (∏ b ∈ s, (Polynomial.X - Polynomial.C (y b))) * hC

end Product

variable {k : Type} [CommRing k] {n : ℕ} {ι : Type*}

section Diagonal

open scoped Classical in
/-- The ordered pairs of distinct variables of one colour. -/
def colourPairs (c : Fin n → ι) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun q => q.1 < q.2 ∧ c q.1 = c q.2

open scoped Classical in
/-- The number of later variables of the colour of the variable `a`. -/
def laterCount (c : Fin n → ι) (a : Fin n) : ℕ :=
  (Finset.univ.filter fun b => a < b ∧ c a = c b).card

variable (k) in
/-- The ring `R ⊗_{R^P} R` underlying the bimodule of the colouring `c`. -/
abbrev BlockRing (c : Fin n → ι) : Type :=
  MvPolynomial (Fin n) k ⊗[blockInvariants k c] MvPolynomial (Fin n) k

variable (k) in
/-- The diagonal class `∏ (x_a ⊗ 1 - 1 ⊗ x_b)` of `R ⊗_{R^P} R`, over the pairs `a < b` of one
colour. -/
def blockDiagonal (c : Fin n → ι) : BlockRing k c :=
  ∏ q ∈ colourPairs c, ((X q.1 : MvPolynomial (Fin n) k) ⊗ₜ[blockInvariants k c]
    (1 : MvPolynomial (Fin n) k) - 1 ⊗ₜ[blockInvariants k c] X q.2)

open scoped Classical in
/-- The characteristic polynomial of the variables of one colour has symmetric coefficients. -/
theorem coeff_colourPoly_mem (c : Fin n → ι) (γ : ι) (m : ℕ) :
    (∏ b ∈ Finset.univ.filter (fun b => c b = γ),
      (Polynomial.X - Polynomial.C (X b : MvPolynomial (Fin n) k))).coeff m ∈
        blockInvariants k c := by
  intro i j hij
  have hσ : ∀ b : Fin n, c (Equiv.swap i j b) = c b := by
    intro b
    rcases eq_or_ne b i with rfl | hi
    · rw [Equiv.swap_apply_left, hij]
    · rcases eq_or_ne b j with rfl | hj
      · rw [Equiv.swap_apply_right, hij]
      · rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  let φ : MvPolynomial (Fin n) k →+* MvPolynomial (Fin n) k :=
    (rename (Equiv.swap i j)).toRingHom
  change φ _ = _
  rw [← Polynomial.coeff_map, Polynomial.map_prod]
  congr 1
  refine Finset.prod_equiv (Equiv.swap i j) (fun b => by simp [hσ]) fun b _ => ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  simp [φ]

open scoped Classical in
/-- The two systems of variables of `R ⊗_{R^P} R` have the same characteristic polynomial in each
colour. -/
theorem prod_colour_left_eq_right (c : Fin n → ι) (γ : ι) :
    (∏ b ∈ Finset.univ.filter (fun b => c b = γ), (Polynomial.X - Polynomial.C
      ((X b : MvPolynomial (Fin n) k) ⊗ₜ[blockInvariants k c] (1 : MvPolynomial (Fin n) k)))) =
    ∏ b ∈ Finset.univ.filter (fun b => c b = γ), (Polynomial.X - Polynomial.C
      ((1 : MvPolynomial (Fin n) k) ⊗ₜ[blockInvariants k c] (X b : MvPolynomial (Fin n) k))) := by
  let L : MvPolynomial (Fin n) k →+*
      MvPolynomial (Fin n) k ⊗[blockInvariants k c] MvPolynomial (Fin n) k :=
    Algebra.TensorProduct.includeLeftRingHom
  let R' : MvPolynomial (Fin n) k →+*
      MvPolynomial (Fin n) k ⊗[blockInvariants k c] MvPolynomial (Fin n) k :=
    (Algebra.TensorProduct.includeRight (R := blockInvariants k c)
      (A := MvPolynomial (Fin n) k)).toRingHom
  obtain ⟨P, hP⟩ : ∃ P : Polynomial (MvPolynomial (Fin n) k),
      P = ∏ b ∈ Finset.univ.filter (fun b => c b = γ),
        (Polynomial.X - Polynomial.C (X b : MvPolynomial (Fin n) k)) := ⟨_, rfl⟩
  have h1 : P.map L = P.map R' := by
    refine Polynomial.ext fun m => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    have hm : P.coeff m ∈ blockInvariants k c := hP ▸ coeff_colourPoly_mem c γ m
    have := TensorProduct.smul_tmul (R := blockInvariants k c)
      (⟨P.coeff m, hm⟩ : blockInvariants k c) (1 : MvPolynomial (Fin n) k)
      (1 : MvPolynomial (Fin n) k)
    simpa [L, R', Subalgebra.smul_def] using this
  rw [hP, Polynomial.map_prod, Polynomial.map_prod] at h1
  simpa [L, R'] using h1

/-- Every variable kills the diagonal class from the two sides in the same way. -/
theorem sub_mul_blockDiagonal (c : Fin n → ι) (p : Fin n) :
    ((X p : MvPolynomial (Fin n) k) ⊗ₜ[blockInvariants k c] (1 : MvPolynomial (Fin n) k) -
        1 ⊗ₜ[blockInvariants k c] X p) * blockDiagonal k c = 0 := by
  classical
  let x : Fin n → MvPolynomial (Fin n) k ⊗[blockInvariants k c] MvPolynomial (Fin n) k :=
    fun b => X b ⊗ₜ 1
  let y : Fin n → MvPolynomial (Fin n) k ⊗[blockInvariants k c] MvPolynomial (Fin n) k :=
    fun b => 1 ⊗ₜ X b
  let s := Finset.univ.filter fun b => c b = c p
  have h : (x p - y p) * (1 * pairProd x y s) = 0 :=
    sub_mul_pairProd_eq_zero x y s 1 (by rw [prod_colour_left_eq_right c (c p)]) p (by simp [s])
  rw [one_mul] at h
  have hs : pairProd x y s =
      ∏ q ∈ (colourPairs c).filter (fun q => c q.1 = c p), (x q.1 - y q.2) := by
    rw [pairProd]
    refine (Finset.prod_finset_product ((colourPairs c).filter fun q => c q.1 = c p) s
      (fun a => s.filter (a < ·)) ?_ (f := fun q => x q.1 - y q.2)).symm
    intro q
    simp only [colourPairs, s, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h3, h2.symm.trans h3, h1⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h3, h1.trans h2.symm⟩, h1⟩
  change (x p - y p) * ∏ q ∈ colourPairs c, (x q.1 - y q.2) = 0
  rw [← Finset.prod_filter_mul_prod_filter_not (colourPairs c) fun q => c q.1 = c p, ← mul_assoc,
    ← hs, h, zero_mul]

/-- The diagonal class is central. -/
theorem xl_blockDiagonal (c : Fin n → ι) (p : Fin n) :
    (blockBimodule k c).xl p (blockDiagonal k c) =
      (blockBimodule k c).xr p (blockDiagonal k c) := by
  have h := sub_mul_blockDiagonal (k := k) c p
  rw [sub_mul, sub_eq_zero] at h
  exact h

end Diagonal

section Demazure

open scoped Classical in
variable (k) in
/-- The divided difference of a neighbouring transposition on the left factor of
`R ⊗_{R^P} R`; it is zero if the two variables have different colours. -/
def blockDemazure (c : Fin n → ι) (i : Fin (n - 1)) : BlockRing k c →ₗ[k] BlockRing k c :=
  if h : c (lo n i) = c (hi n i) then
    (TensorProduct.map
      (demazureOver (blockInvariants k c) (lo_ne_hi n i) fun _ hs => hs _ _ h)
      LinearMap.id).restrictScalars k
  else 0

/-- The divided difference of a transposition inside the blocks is a descent. -/
theorem isDescent_blockDemazure {c : Fin n → ι} {i : Fin (n - 1)}
    (h : c (lo n i) = c (hi n i)) :
    BimoduleComplex.IsDescent (lo n i) (hi n i) (blockBimodule k c) (blockDemazure k c i) := by
  have e : blockDemazure k c i = (TensorProduct.map
      (demazureOver (blockInvariants k c) (lo_ne_hi n i) fun _ hs => hs _ _ h)
      LinearMap.id).restrictScalars k := dif_pos h
  rw [e]
  exact isDescent_leftDemazure _ _ _

/-- A word of divided differences acts on the left factor. -/
theorem foldr_blockDemazure_tmul {c : Fin n → ι} {w : List (Fin (n - 1))}
    (hw : ∀ i ∈ w, c (lo n i) = c (hi n i)) (f g : MvPolynomial (Fin n) k) :
    w.foldr (fun i t => blockDemazure k c i t) (f ⊗ₜ[blockInvariants k c] g) =
      ((w.foldr (fun i h => demazure (lo n i) (hi n i) h) f) ⊗ₜ[blockInvariants k c] g :
        MvPolynomial (Fin n) k ⊗[blockInvariants k c] MvPolynomial (Fin n) k) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.foldr_cons, List.foldr_cons, ih fun j hj => hw j (List.mem_cons_of_mem i hj),
      blockDemazure, dif_pos (hw i List.mem_cons_self)]
    rfl

/-- A word of divided differences lowers the degree by twice its length. -/
theorem foldr_demazure_mem (w : List (Fin (n - 1))) {p : ℤ} {f : MvPolynomial (Fin n) k}
    (hf : f ∈ polyPiece k n p) :
    w.foldr (fun i h => demazure (lo n i) (hi n i) h) f ∈ polyPiece k n (p - 2 * w.length) := by
  induction w with
  | nil => simpa using hf
  | cons i w ih =>
    have := Crossing.demazure_mem_polyPiece k n (lo_ne_hi n i) ih
    rw [List.length_cons, List.foldr_cons]
    rwa [show p - 2 * ((w.length + 1 : ℕ) : ℤ) = p - 2 * (w.length : ℤ) - 2 by push_cast; ring]

/-- The monomial with the given exponents. -/
def monomialOf (e : Fin n → ℕ) : MvPolynomial (Fin n) k := ∏ a, X a ^ e a

/-- An exponent function is a staircase for a colouring when it falls by at most one at each step
inside a colour and ends every colour at zero. -/
def IsStaircase (c : Fin n → ι) (e : Fin n → ℕ) : Prop :=
  ∀ a : Fin n, (∀ h : (a : ℕ) + 1 < n, c a = c ⟨a + 1, h⟩ →
      e ⟨a + 1, h⟩ ≤ e a ∧ e a ≤ e ⟨a + 1, h⟩ + 1) ∧
    ((∀ h : (a : ℕ) + 1 < n, c a ≠ c ⟨a + 1, h⟩) → e a = 0)

/-- A staircase monomial is sent to `1` by a word of divided differences inside the colours whose
length is its degree. -/
theorem exists_foldr_demazure_monomialOf (c : Fin n → ι) (N : ℕ) (e : Fin n → ℕ)
    (he : IsStaircase c e) (hN : ∑ a, e a = N) :
    ∃ w : List (Fin (n - 1)), (∀ i ∈ w, c (lo n i) = c (hi n i)) ∧ w.length = N ∧
      w.foldr (fun i h => demazure (lo n i) (hi n i) h) (monomialOf e) =
        (1 : MvPolynomial (Fin n) k) := by
  classical
  induction N generalizing e with
  | zero =>
    refine ⟨[], by simp, rfl, ?_⟩
    have h0 : ∀ a, e a = 0 := fun a =>
      (Finset.sum_eq_zero_iff.1 hN) a (Finset.mem_univ a)
    simp [monomialOf, h0]
  | succ N ih =>
    let desc := Finset.univ.filter fun a : Fin n => ∃ h : (a : ℕ) + 1 < n,
      c a = c ⟨a + 1, h⟩ ∧ e a = e ⟨a + 1, h⟩ + 1
    have hne : desc.Nonempty := by
      have hex : (Finset.univ.filter fun a : Fin n => e a ≠ 0).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
        rw [Finset.sum_eq_zero fun a _ => not_not.1 (h (Finset.mem_univ a))] at hN
        omega
      obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image _ (fun a : Fin n => (a : ℕ)) hex
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hmax
      have hsucc : ∃ h : (a : ℕ) + 1 < n, c a = c ⟨a + 1, h⟩ := by
        by_contra h
        exact ha ((he a).2 fun h' hc => h ⟨h', hc⟩)
      obtain ⟨h, hc⟩ := hsucc
      have hz : e ⟨a + 1, h⟩ = 0 := by
        by_contra hz
        have := hmax _ hz
        simp at this
      have := ((he a).1 h hc).2
      exact ⟨a, by
        simp only [desc, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨h, hc, by omega⟩⟩
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image desc (fun a : Fin n => (a : ℕ)) hne
    simp only [desc, Finset.mem_filter, Finset.mem_univ, true_and] at ha hmin
    obtain ⟨h, hc, hea⟩ := ha
    obtain ⟨i, hi'⟩ : ∃ i : Fin (n - 1), (i : ℕ) = a := ⟨⟨a, by omega⟩, rfl⟩
    have hlo : lo n i = a := Fin.ext hi'
    have hhi : hi n i = ⟨a + 1, h⟩ := Fin.ext (by simp [hi, hi'])
    let e' := Function.update e a (e a - 1)
    have he'a : e' a = e a - 1 := Function.update_self ..
    have he'b : ∀ b, b ≠ a → e' b = e b := fun b hb => Function.update_of_ne hb ..
    have hst : IsStaircase c e' := by
      intro b
      refine ⟨fun hb hcb => ?_, fun hb => ?_⟩
      · obtain ⟨h1, h2⟩ := (he b).1 hb hcb
        by_cases hba : b = a
        · subst hba
          have : (⟨(b : ℕ) + 1, hb⟩ : Fin n) ≠ b := fun hh => by
            have := congrArg Fin.val hh
            simp at this
          rw [he'a, he'b _ this]
          omega
        · rw [he'b b hba]
          by_cases hsa : (⟨(b : ℕ) + 1, hb⟩ : Fin n) = a
          · have hnd : e b ≠ e a + 1 := fun hh => by
              have hle := hmin b ⟨hb, hcb, by rw [hsa]; exact hh⟩
              have hv := congrArg Fin.val hsa
              simp only at hv
              omega
            rw [hsa] at h1 h2 ⊢
            rw [he'a]
            omega
          · rw [he'b _ hsa]
            exact ⟨h1, h2⟩
      · have h0 := (he b).2 hb
        have hba : b ≠ a := fun hh => by subst hh; exact hb h hc
        rw [he'b b hba, h0]
    have hsum : ∑ b, e' b = N := by
      have h1 := Finset.add_sum_erase Finset.univ e' (Finset.mem_univ a)
      have h2 := Finset.add_sum_erase Finset.univ e (Finset.mem_univ a)
      have h3 : ∑ b ∈ Finset.univ.erase a, e' b = ∑ b ∈ Finset.univ.erase a, e b :=
        Finset.sum_congr rfl fun b hb => he'b b (Finset.ne_of_mem_erase hb)
      omega
    obtain ⟨w, hw1, hw2, hw3⟩ := ih e' hst hsum
    refine ⟨w ++ [i], fun j hj => ?_, by simp [hw2], ?_⟩
    · rcases List.mem_append.1 hj with hj | hj
      · exact hw1 j hj
      · rw [List.mem_singleton] at hj
        subst hj
        rw [hlo, hhi]
        exact hc
    · rw [List.foldr_append, List.foldr_cons, List.foldr_nil]
      have hinv : rename (Equiv.swap (lo n i) (hi n i))
          (monomialOf e' : MvPolynomial (Fin n) k) = monomialOf e' := by
        simp only [monomialOf, map_prod, map_pow, rename_X]
        have hval : ∀ b, e' (Equiv.swap (lo n i) (hi n i) b) = e' b := by
          have hne' : hi n i ≠ a := hlo ▸ (lo_ne_hi n i).symm
          have heq : e' (hi n i) = e' (lo n i) := by
            rw [he'b _ hne', hlo, he'a, hhi]
            omega
          intro b
          rcases eq_or_ne b (lo n i) with rfl | h1
          · rw [Equiv.swap_apply_left, heq]
          · rcases eq_or_ne b (hi n i) with rfl | h2
            · rw [Equiv.swap_apply_right, heq]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        refine Fintype.prod_equiv (Equiv.swap (lo n i) (hi n i)) _ _ fun b => ?_
        rw [hval]
      have hfac : (monomialOf e : MvPolynomial (Fin n) k) = monomialOf e' * X (lo n i) := by
        have hrest : ∏ b ∈ Finset.univ.erase a, (X b : MvPolynomial (Fin n) k) ^ e' b =
            ∏ b ∈ Finset.univ.erase a, X b ^ e b :=
          Finset.prod_congr rfl fun b hb => by rw [he'b b (Finset.ne_of_mem_erase hb)]
        rw [hlo, monomialOf, monomialOf, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), hrest, he'a]
        conv_lhs => rw [show e a = e a - 1 + 1 by omega, pow_succ]
        ring
      rw [hfac, demazure_invariant_mul (lo_ne_hi n i) hinv,
        demazure_X_left (lo_ne_hi n i), mul_one, hw3]

/-- The colours of a colouring are intervals. -/
def HasIntervalFibres (c : Fin n → ι) : Prop :=
  ∀ a b e : Fin n, a ≤ b → b ≤ e → c a = c e → c b = c a

/-- For colours that are intervals the numbers of later variables of the same colour form a
staircase. -/
theorem isStaircase_laterCount {c : Fin n → ι} (hc : HasIntervalFibres c) :
    IsStaircase c (laterCount c) := by
  classical
  intro a
  refine ⟨fun h hca => ?_, fun h => ?_⟩
  · have heq : (Finset.univ.filter fun b => a < b ∧ c a = c b) =
        insert (⟨a + 1, h⟩ : Fin n)
          (Finset.univ.filter fun b => (⟨a + 1, h⟩ : Fin n) < b ∧ c ⟨a + 1, h⟩ = c b) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ← hca,
        Fin.lt_def, Fin.ext_iff]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hb : (b : ℕ) = a + 1
        · exact Or.inl hb
        · exact Or.inr ⟨by omega, h2⟩
      · rintro (hb | ⟨h1, h2⟩)
        · exact ⟨by omega, hca.trans (congrArg c (Fin.ext hb.symm))⟩
        · exact ⟨by omega, h2⟩
    have : laterCount c a = laterCount c ⟨a + 1, h⟩ + 1 := by
      unfold laterCount
      rw [heq, Finset.card_insert_of_notMem (by simp)]
    omega
  · unfold laterCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro b - ⟨hab, hcb⟩
    rw [Fin.lt_def] at hab
    exact h (by omega) (hc a _ b (Fin.le_def.2 (by simp)) (Fin.le_def.2 (by simp; omega)) hcb).symm

/-- The product of the differences `u ⊗ 1 - 1 ⊗ v` of elements of degree two is the product of
the `u`, up to terms whose left factor has lower degree. -/
theorem prod_sub_mem_span {α : Type*} (s : Finset α) (u v : α → MvPolynomial (Fin n) k)
    (hu : ∀ a, u a ∈ polyPiece k n 2) :
    (∏ a ∈ s, (u a ⊗ₜ[k] (1 : MvPolynomial (Fin n) k) - 1 ⊗ₜ[k] v a)) -
        (∏ a ∈ s, u a) ⊗ₜ[k] 1 ∈
      Submodule.span k {t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k |
        ∃ (p : ℤ) (f g : MvPolynomial (Fin n) k),
          p < 2 * s.card ∧ f ∈ polyPiece k n p ∧ f ⊗ₜ[k] g = t} := by
  classical
  have hprod : ∀ s : Finset α, ∏ a ∈ s, u a ∈ polyPiece k n (2 * s.card) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using one_mem_polyPiece k n
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have := mul_mem_polyPiece k n 2 _ _ _ (hu a) ih
      rwa [show (2 : ℤ) * ((s.card + 1 : ℕ) : ℤ) = 2 + 2 * (s.card : ℤ) by push_cast; ring]
  induction s using Finset.induction_on with
  | empty => simp [Algebra.TensorProduct.one_def]
  | insert a s ha ih =>
    obtain ⟨P, hP⟩ : ∃ P, P = ∏ b ∈ s, u b := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = (∏ b ∈ s, (u b ⊗ₜ[k] (1 : MvPolynomial (Fin n) k) -
      1 ⊗ₜ[k] v b)) - P ⊗ₜ[k] 1 := ⟨_, rfl⟩
    rw [← hP, ← hr] at ih
    have hid : (∏ b ∈ insert a s, (u b ⊗ₜ[k] (1 : MvPolynomial (Fin n) k) - 1 ⊗ₜ[k] v b)) -
        (∏ b ∈ insert a s, u b) ⊗ₜ[k] 1 =
        -(P ⊗ₜ[k] v a) + (u a ⊗ₜ[k] 1) * r - (1 ⊗ₜ[k] v a) * r := by
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ← hP, hr]
      simp only [mul_sub, sub_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      abel
    rw [hid, Finset.card_insert_of_notMem ha]
    refine sub_mem (add_mem (neg_mem (Submodule.subset_span
      ⟨2 * (s.card : ℤ), P, v a, by omega, hP ▸ hprod s, rfl⟩)) ?_) ?_
    · clear hr hid
      induction ih using Submodule.span_induction with
      | mem t ht =>
        obtain ⟨p, f, g, hp, hf, rfl⟩ := ht
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        exact Submodule.subset_span
          ⟨2 + p, _, g, by omega, mul_mem_polyPiece k n 2 p _ _ (hu a) hf, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
      | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
    · clear hr hid
      induction ih using Submodule.span_induction with
      | mem t ht =>
        obtain ⟨p, f, g, hp, hf, rfl⟩ := ht
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        exact Submodule.subset_span ⟨p, f, _, by omega, hf, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
      | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

/-- For colours that are intervals there is a word of divided differences inside the colours, as
long as there are pairs of one colour, that takes the diagonal class to `1 ⊗ 1`. -/
theorem exists_foldr_blockDemazure_blockDiagonal {c : Fin n → ι} (hc : HasIntervalFibres c) :
    ∃ w : List (Fin (n - 1)), (∀ i ∈ w, c (lo n i) = c (hi n i)) ∧
      w.length = (colourPairs c).card ∧
      w.foldr (fun i t => blockDemazure k c i t) (blockDiagonal k c) =
        ((1 : MvPolynomial (Fin n) k) ⊗ₜ[blockInvariants k c] (1 : MvPolynomial (Fin n) k) :
          MvPolynomial (Fin n) k ⊗[blockInvariants k c] MvPolynomial (Fin n) k) := by
  classical
  have hcard : ∑ a, laterCount c a = (colourPairs c).card := by
    unfold laterCount colourPairs
    rw [← Finset.card_sigma]
    refine Finset.card_equiv (Equiv.sigmaEquivProd (Fin n) (Fin n)) fun q => ?_
    simp
  obtain ⟨w, hw1, hw2, hw3⟩ := exists_foldr_demazure_monomialOf (k := k) c _ _
    (isStaircase_laterCount hc) hcard
  refine ⟨w, hw1, hw2, ?_⟩
  have hmono : ∏ q ∈ colourPairs c, (X q.1 : MvPolynomial (Fin n) k) =
      monomialOf (laterCount c) := by
    unfold monomialOf laterCount
    rw [Finset.prod_finset_product (r := colourPairs c) Finset.univ
      (fun a => Finset.univ.filter fun b => a < b ∧ c a = c b)]
    · exact Finset.prod_congr rfl fun a _ => by simp
    · intro q
      simp [colourPairs]
  let φ : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k →ₐ[k]
      MvPolynomial (Fin n) k ⊗[blockInvariants k c] MvPolynomial (Fin n) k :=
    Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeLeft : MvPolynomial (Fin n) k →ₐ[k] _))
      ((Algebra.TensorProduct.includeRight : MvPolynomial (Fin n) k →ₐ[blockInvariants k c]
        _).restrictScalars k) fun _ _ => Commute.all _ _
  have hφ : ∀ f g : MvPolynomial (Fin n) k,
      φ (f ⊗ₜ[k] g) = f ⊗ₜ[blockInvariants k c] g := by
    intro f g
    simp [φ, Algebra.TensorProduct.tmul_mul_tmul]
  let D : MvPolynomial (Fin n) k ⊗[blockInvariants k c] MvPolynomial (Fin n) k →ₗ[k]
      MvPolynomial (Fin n) k ⊗[blockInvariants k c] MvPolynomial (Fin n) k :=
    w.foldr (fun i g => blockDemazure k c i ∘ₗ g) LinearMap.id
  have hD : ∀ t, D t = w.foldr (fun i t => blockDemazure k c i t) t := by
    intro t
    clear hw2 hw3 hw1
    induction w with
    | nil => rfl
    | cons i w ih => simp only [D, List.foldr_cons, LinearMap.comp_apply] at ih ⊢; rw [ih]
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = ∏ q ∈ colourPairs c,
      ((X q.1 : MvPolynomial (Fin n) k) ⊗ₜ[k] (1 : MvPolynomial (Fin n) k) - 1 ⊗ₜ[k] X q.2) :=
    ⟨_, rfl⟩
  have hdiag : φ t₀ = blockDiagonal k c := by
    rw [ht₀, map_prod]
    exact Finset.prod_congr rfl fun q _ => by rw [map_sub, hφ, hφ]
  have hlow := prod_sub_mem_span (colourPairs c) (fun q => (X q.1 : MvPolynomial (Fin n) k))
    (fun q => X q.2) (fun q => X_mem_polyPiece k n q.1)
  rw [← ht₀, hmono] at hlow
  have hzero : D (φ (t₀ - monomialOf (laterCount c) ⊗ₜ[k] 1)) = 0 := by
    clear hdiag ht₀
    revert hlow
    generalize t₀ - monomialOf (laterCount c) ⊗ₜ[k] 1 = t₁
    intro hlow
    induction hlow using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨p, f, g, hp, hf, rfl⟩ := ht
      rw [hφ, hD, foldr_blockDemazure_tmul hw1]
      have h0 := foldr_demazure_mem w hf
      rw [polyPiece_eq_bot_of_neg k n (by omega), Submodule.mem_bot] at h0
      rw [h0, TensorProduct.zero_tmul]
    | zero => rw [map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [map_smul, map_smul, hx, smul_zero]
  rw [map_sub, map_sub, sub_eq_zero, hdiag, hφ, hD, hD, foldr_blockDemazure_tmul hw1, hw3]
    at hzero
  exact hzero

end Demazure

end Soergel
