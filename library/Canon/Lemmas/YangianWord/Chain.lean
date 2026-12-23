/-
Iterated residues of multiples of a product of differences.
-/
import Canon.Lemmas.YangianWord.Vandermonde
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.AdjoinRoot

/-!
# Iterated residues against a ratio `P (u + d) / P u`

Let the series `D` in `t = u⁻¹` satisfy `D * P.reverse = (P (u + d)).reverse` for a monic `P`, and
take residues one after the other in the variables of a list, each against `D` times the block
series of the variables still to come.  On a multiple of the product of differences the result is
zero as soon as the list is longer than the degree of `P`: the last residue only depends on its
argument modulo `P`, and at a root of `P` the remaining ones are those of `P` without that root.

## Main declarations

* `YangianWord.chain D d l`: the iterated residue.
* `YangianWord.chain_vdm_eq_zero`: the vanishing.
-/

noncomputable section

open PowerSeries (coeff)
open MvPolynomial

namespace YangianWord

variable {R : Type*} [CommRing R]

/-- The series against which a residue is taken while the variables of `l` are still to come. -/
def chainSeries (D : PowerSeries R) (d : R) (l : List ℕ) : PowerSeries (MvPolynomial ℕ R) :=
  PowerSeries.map C D * (l.map fun y => PowerSeries.X * geom (X y - C d)).prod

/-- The residues in the variables of a list, the first one first. -/
def chain (D : PowerSeries R) (d : R) : List ℕ → MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R
  | [] => LinearMap.id
  | x :: l => chain D d l ∘ₗ res x (chainSeries D d l)

@[simp] theorem chain_nil (D : PowerSeries R) (d : R) (g : MvPolynomial ℕ R) :
    chain D d [] g = g := rfl

@[simp] theorem chain_cons (D : PowerSeries R) (d : R) (x : ℕ) (l : List ℕ)
    (g : MvPolynomial ℕ R) : chain D d (x :: l) g = chain D d l (res x (chainSeries D d l) g) := rfl

/-- A polynomial free of the variables of a chain passes through it. -/
theorem chain_mul_of_free (D : PowerSeries R) (d : R) {l : List ℕ} {a : MvPolynomial ℕ R}
    (ha : ∀ x ∈ l, a ∈ supported R ({x}ᶜ : Set ℕ)) (g : MvPolynomial ℕ R) :
    chain D d l (a * g) = a * chain D d l g := by
  induction l generalizing g with
  | nil => rfl
  | cons x l ih =>
    rw [chain_cons, chain_cons, res_mul_of_free (ha x (by simp)), ih fun y hy => ha y (by simp [hy])]

/-- Linear factors `X z - a` of the argument cancel a factor `t / (1 - (a - d) t)` of the
series down to `(1 - a t) / (1 - (a - d) t)`. -/
theorem chain_mul_prod_sub (D : PowerSeries R) (d a : R) {l : List ℕ} (hl : l.Nodup)
    (g : MvPolynomial ℕ R) :
    chain (D * (PowerSeries.X * geom (a - d))) d l (g * (l.map fun z => X z - C a).prod)
      = chain (D * ((1 - PowerSeries.C a * PowerSeries.X) * geom (a - d))) d l g := by
  induction l generalizing g with
  | nil => simp
  | cons y l ih =>
    rw [List.nodup_cons] at hl
    have hP : (l.map fun z => X z - C a).prod ∈ supported R ({y}ᶜ : Set ℕ) := by
      refine list_prod_mem fun q hq => ?_
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hq
      refine sub_mem (Algebra.subset_adjoin (Set.mem_image_of_mem _ ?_))
        ((supported R _).algebraMap_mem a)
      exact fun h => hl.1 (Set.mem_singleton_iff.1 h ▸ hz)
    rw [List.map_cons, List.prod_cons, chain_cons, chain_cons,
      show g * ((X y - C a) * (l.map fun z => X z - C a).prod)
        = (l.map fun z => X z - C a).prod * ((X y - C a) * g) by ring,
      res_mul_of_free hP,
      show chainSeries (D * (PowerSeries.X * geom (a - d))) d l = PowerSeries.X
        * (PowerSeries.map C (D * geom (a - d))
          * (l.map fun y => PowerSeries.X * geom (X y - C d)).prod) by
        simp only [chainSeries, map_mul, PowerSeries.map_X]; ring,
      res_X_mul_series (c := C a) ((supported R _).algebraMap_mem a),
      show (1 - PowerSeries.C (C a) * PowerSeries.X) * (PowerSeries.map C (D * geom (a - d))
          * (l.map fun y => PowerSeries.X * geom (X y - C d)).prod)
        = chainSeries (D * ((1 - PowerSeries.C a * PowerSeries.X) * geom (a - d))) d l by
        simp only [chainSeries, map_mul, map_sub, map_one, PowerSeries.map_X, PowerSeries.map_C]
        ring,
      mul_comm _ (res y _ g)]
    exact ih hl.2 _

/-- A ring homomorphism carries the reverse of a monic polynomial, as a series, to that of its
image. -/
theorem map_coe_reverse {S : Type*} [CommRing S] [Nontrivial S] (f : R →+* S) {P : Polynomial R}
    (hP : P.Monic) : PowerSeries.map f (P.reverse : PowerSeries R) = ((P.map f).reverse : PowerSeries S) := by
  ext n
  simp [Polynomial.coeff_reverse, hP.natDegree_map f]

/-- Reversing a monic polynomial turns a factor `X - c` into `1 - c t`. -/
theorem coe_reverse_X_sub_C_mul (c : R) {Q : Polynomial R} (hQ : Q.Monic) :
    (((Polynomial.X - Polynomial.C c) * Q).reverse : PowerSeries R)
      = (1 - PowerSeries.C c * PowerSeries.X) * (Q.reverse : PowerSeries R) := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact PowerSeries.ext fun n => Subsingleton.elim _ _
  rw [Polynomial.reverse_mul (by rw [Polynomial.leadingCoeff_X_sub_C, hQ.leadingCoeff]; simp),
    Polynomial.coe_mul]
  congr 1
  rw [Polynomial.reverse, Polynomial.natDegree_X_sub_C, Polynomial.reflect_sub,
    Polynomial.reflect_C, pow_one]
  simp

/-- The reverse of a product of linear factors. -/
theorem coe_reverse_prod_X_sub_C (l : List R) :
    ((((l.map fun c => Polynomial.X - Polynomial.C c).prod).reverse : Polynomial R) : PowerSeries R)
      = (l.map fun c => 1 - PowerSeries.C c * PowerSeries.X).prod := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, ← Polynomial.C_1, Polynomial.reverse_C, Polynomial.C_1,
      Polynomial.coe_one, List.map_nil, List.prod_nil]
  | cons c l ih =>
    rw [List.map_cons, List.prod_cons, coe_reverse_X_sub_C_mul c
      (Q := (l.map fun c => Polynomial.X - Polynomial.C c).prod)
      (by simpa using Polynomial.monic_multisetProd_X_sub_C (l : Multiset R)), ih,
      List.map_cons, List.prod_cons]

/-- The functional `X ^ n ↦ coeff (n + 1) D`, the residue at infinity against `D`. -/
def residueFunctional (D : PowerSeries R) : Polynomial R →ₗ[R] R :=
  (Polynomial.basisMonomials R).constr R fun n => coeff (n + 1) D

/-- The functional on a monomial. -/
theorem residueFunctional_monomial (D : PowerSeries R) (n : ℕ) (c : R) :
    residueFunctional D (Polynomial.monomial n c) = c * coeff (n + 1) D := by
  have h := (Polynomial.basisMonomials R).constr_basis R (fun n => coeff (n + 1) D) n
  simp only [Polynomial.coe_basisMonomials] at h
  rw [show Polynomial.monomial n c = c • Polynomial.monomial n (1 : R) by
    rw [Polynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, residueFunctional, h,
    smul_eq_mul]

/-- The functional on a multiple of a power reads off a coefficient of the product with the
reflected polynomial. -/
theorem residueFunctional_mul_monomial (D : PowerSeries R) (k M : ℕ) (c : R) {Q : Polynomial R}
    (hQ : Q.natDegree ≤ M) :
    residueFunctional D (Q * Polynomial.monomial k c)
      = c * coeff (M + k + 1) (D * (Q.reflect M : PowerSeries R)) := by
  refine Polynomial.induction_with_natDegree_le (fun Q => residueFunctional D
    (Q * Polynomial.monomial k c) = c * coeff (M + k + 1) (D * (Q.reflect M : PowerSeries R))) M
    (by simp) (fun n r _ hn => ?_) (fun f g _ _ hf hg => ?_) Q hQ
  · rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.monomial_mul_monomial,
      residueFunctional_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le hn, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C, mul_left_comm D,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', if_pos (by omega),
      show M + k + 1 - (M - n) = n + k + 1 by omega]
    ring
  · rw [add_mul, map_add, hf, hg, Polynomial.reflect_add, Polynomial.coe_add, mul_add, map_add,
      mul_add]

/-- The functional of a ratio `P (u + d) / P u` kills the multiples of `P`. -/
theorem residueFunctional_mul_eq_zero {D : PowerSeries R} {d : R} {P : Polynomial R}
    (hD : D * (P.reverse : PowerSeries R)
      = ((P.comp (Polynomial.X + Polynomial.C d)).reverse : PowerSeries R))
    (f : Polynomial R) : residueFunctional D (P * f) = 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]
  | monomial k c =>
    rw [residueFunctional_mul_monomial D k P.natDegree c le_rfl, show P.reflect P.natDegree
      = P.reverse from rfl, hD, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
    refine lt_of_le_of_lt (Polynomial.reverse_natDegree_le _) ?_
    rcases subsingleton_or_nontrivial R with h | h
    · simp [Subsingleton.elim (P.comp _) 0]
    · have h1 := Polynomial.natDegree_comp_le (p := P) (q := Polynomial.X + Polynomial.C d)
      rw [Polynomial.natDegree_X_add_C, mul_one] at h1
      omega

/-- The last residue of a chain is taken modulo `P`, at the root. -/
theorem coeff_chain_append {D : PowerSeries R} {d : R} {P : Polynomial R} (hP : P.Monic)
    (hD : D * (P.reverse : PowerSeries R)
      = ((P.comp (Polynomial.X + Polynomial.C d)).reverse : PowerSeries R))
    {x : ℕ} {l : List ℕ} (hx : x ∉ l) (G : MvPolynomial ℕ R) (e : ℕ →₀ ℕ) :
    MvPolynomial.coeff e (chain D d (l ++ [x]) G) =
      residueFunctional D (AdjoinRoot.modByMonicHom hP (MvPolynomial.coeff e
        (chain (PowerSeries.map (AdjoinRoot.of P) D
            * (PowerSeries.X * geom (AdjoinRoot.root P - AdjoinRoot.of P d)))
          (AdjoinRoot.of P d) l
          (eval₂Hom (C.comp (AdjoinRoot.of P))
            (fun y => if y = x then C (AdjoinRoot.root P) else X y) G)))) := by
  set F := eval₂Hom (C.comp (AdjoinRoot.of P))
    (fun y => if y = x then C (AdjoinRoot.root P) else X y)
  have hfree : ∀ m ∈ supported R ({x}ᶜ : Set ℕ), F m = map (AdjoinRoot.of P) m := by
    intro m hm
    induction hm using Algebra.adjoin_induction with
    | mem q hq =>
      obtain ⟨z, hz, rfl⟩ := hq
      simp [F, show z ≠ x from hz]
    | algebraMap r => simp [F, MvPolynomial.algebraMap_eq]
    | add p q _ _ hp hq => rw [map_add, map_add, hp, hq]
    | mul p q _ _ hp hq => rw [map_mul, map_mul, hp, hq]
  induction l generalizing G with
  | nil =>
    simp only [List.nil_append, chain_cons, chain_nil, chainSeries, List.map_nil, List.prod_nil,
      mul_one]
    induction G using induction_on_var x with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
    | pow a m hm =>
      rw [res_X_pow_mul _ _ hm, PowerSeries.coeff_map, coeff_C_mul, map_mul, map_pow, hfree m hm,
        show F (X x) = C (AdjoinRoot.root P) by simp [F], ← map_pow, coeff_C_mul, coeff_map]
      have h : AdjoinRoot.root P ^ a * AdjoinRoot.of P (MvPolynomial.coeff e m)
          = AdjoinRoot.mk P (Polynomial.monomial a (MvPolynomial.coeff e m)) := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X,
          AdjoinRoot.mk_C, mul_comm]
      rw [h, AdjoinRoot.modByMonicHom_mk]
      have h2 := congrArg (residueFunctional D)
        (Polynomial.modByMonic_add_div (Polynomial.monomial a (MvPolynomial.coeff e m)) P)
      rw [map_add, residueFunctional_mul_eq_zero hD, add_zero,
        residueFunctional_monomial] at h2
      rw [h2, mul_comm]
  | cons y l ih =>
    simp only [List.mem_cons, not_or] at hx
    rw [List.cons_append, chain_cons, chain_cons, ih hx.2]
    congr 4
    rw [res_map F (by simp [F, Ne.symm hx.1]) ?_]
    · congr 2
      simp only [chainSeries, map_mul, map_list_prod, List.map_append, List.map_cons,
        List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one, List.map_map,
        PowerSeries.map_X, map_geom, map_sub]
      have hC : (PowerSeries.map F).comp (PowerSeries.map (C : R →+* MvPolynomial ℕ R))
          = (PowerSeries.map C).comp (PowerSeries.map (AdjoinRoot.of P)) :=
        RingHom.ext fun S => by ext n : 1; simp [F]
      have hD' := RingHom.congr_fun hC D
      simp only [RingHom.comp_apply] at hD'
      rw [hD', List.map_congr_left (g := fun z => PowerSeries.X
        * geom (X z - C (AdjoinRoot.of P d))) fun z hz => ?_]
      · simp [F]; ring
      · have : z ≠ x := fun h => hx.2 (h ▸ hz)
        simp [map_geom, F, this]
    · intro m hm
      induction hm using Algebra.adjoin_induction with
      | mem q hq =>
        obtain ⟨z, hz, rfl⟩ := hq
        simp only [F, eval₂Hom_X']
        split
        · exact (supported _ _).algebraMap_mem _
        · exact Algebra.subset_adjoin (Set.mem_image_of_mem _ hz)
      | algebraMap r => simpa [F, MvPolynomial.algebraMap_eq] using (supported _ _).algebraMap_mem _
      | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
      | mul p q _ _ hp hq => rw [map_mul]; exact mul_mem hp hq

/-- A ring homomorphism preserves products of differences. -/
theorem map_pairProd_zero {S : Type*} [CommRing S] {ι : Type*} (f : R →+* S) (w : List (ι × ℕ)) :
    map f (pairProd (fun _ _ => 0) w) = pairProd (fun _ _ => 0) w := by
  induction w with
  | nil => simp [pairProd]
  | cons x w ih =>
    rw [pairProd, pairProd, map_mul, ih, map_list_prod, List.map_map]
    congr 2
    refine List.map_congr_left fun y _ => ?_
    simp [pairFactor, pairSign, apply_ite (map f)]

universe u in
/-- **Residue chains longer than the degree vanish on multiples of the product of differences.** -/
theorem chain_vdm_eq_zero {ι : Type*} (i : ι) : ∀ (n : ℕ) {R : Type u} [CommRing R]
    (D : PowerSeries R) (d : R) (P : Polynomial R), P.Monic →
      D * (P.reverse : PowerSeries R)
        = ((P.comp (Polynomial.X + Polynomial.C d)).reverse : PowerSeries R) →
      P.natDegree < n → ∀ l : List ℕ, l.length = n → l.Nodup →
      ∀ g, chain D d l (g * vdm R i l.toFinset) = 0 := by
  intro n
  induction n with
  | zero => exact fun D d P _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro R _ D d P hP hD hdeg l hlen hnd g
    obtain ⟨l, x, rfl⟩ := (List.eq_nil_or_concat' l).resolve_left (fun h => by simp [h] at hlen)
    rw [List.nodup_append] at hnd
    have hx : x ∉ l := fun h => hnd.2.2 x h x (by simp) rfl
    refine MvPolynomial.ext _ _ fun e => ?_
    rw [coeff_chain_append hP hD hx, MvPolynomial.coeff_zero]
    set S := AdjoinRoot P
    set f := AdjoinRoot.of P
    set a := AdjoinRoot.root P
    set F := eval₂Hom (C.comp f) (fun y => if y = x then C a else X y)
    suffices h : chain (PowerSeries.map f D * (PowerSeries.X * geom (a - f d))) (f d) l
        (F (g * vdm R i (l ++ [x]).toFinset)) = 0 by
      rw [h, MvPolynomial.coeff_zero, map_zero, map_zero]
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have : Nontrivial R := f.domain_nontrivial
    have hN : 1 ≤ P.natDegree := by
      by_contra h
      have h1 : P = 1 := hP.natDegree_eq_zero.1 (by omega)
      exact zero_ne_one (AdjoinRoot.mk_self (f := P) |>.symm.trans
        ((congrArg (AdjoinRoot.mk P) h1).trans (map_one _)))
    set P' := P.map f /ₘ (Polynomial.X - Polynomial.C a)
    have hfac : (Polynomial.X - Polynomial.C a) * P' = P.map f :=
      Polynomial.mul_divByMonic_eq_iff_isRoot.2 (AdjoinRoot.isRoot_root P)
    have hP' : P'.Monic :=
      (Polynomial.monic_X_sub_C a).of_mul_monic_left (hfac.symm ▸ hP.map f)
    have hdeg' : P'.natDegree < n := by
      rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C a),
        Polynomial.natDegree_X_sub_C, hP.natDegree_map f]
      omega
    have hD' : PowerSeries.map f D * ((1 - PowerSeries.C a * PowerSeries.X) * geom (a - f d))
          * (P'.reverse : PowerSeries S)
        = ((P'.comp (Polynomial.X + Polynomial.C (f d))).reverse : PowerSeries S) := by
      have h := congrArg (PowerSeries.map f) hD
      rw [map_mul, map_coe_reverse f hP, map_coe_reverse f (hP.comp_X_add_C d), Polynomial.map_comp,
        Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, ← hfac, coe_reverse_X_sub_C_mul a hP',
        Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
        show Polynomial.X + Polynomial.C (f d) - Polynomial.C a
          = Polynomial.X - Polynomial.C (a - f d) by simp [Polynomial.C_sub]; ring,
        coe_reverse_X_sub_C_mul _ (hP'.comp_X_add_C _)] at h
      calc PowerSeries.map f D * ((1 - PowerSeries.C a * PowerSeries.X) * geom (a - f d))
            * (P'.reverse : PowerSeries S)
          = geom (a - f d) * (PowerSeries.map f D
              * ((1 - PowerSeries.C a * PowerSeries.X) * (P'.reverse : PowerSeries S))) := by ring
        _ = geom (a - f d) * (1 - PowerSeries.C (a - f d) * PowerSeries.X)
              * ((P'.comp (Polynomial.X + Polynomial.C (f d))).reverse : PowerSeries S) := by
            rw [h, mul_assoc]
        _ = _ := by rw [geom_mul, one_mul]
    have herase : (l ++ [x]).toFinset.erase x = l.toFinset := by
      ext b
      by_cases h : b = x <;> simp [h, hx]
    have hvdm : F (vdm R i l.toFinset) = vdm S i l.toFinset := by
      rw [vdm, vdm, ← map_pairProd_zero f]
      refine MvPolynomial.hom_congr_vars (f₂ := map f) (RingHom.ext fun r => by simp [F])
        (fun b hb _ => ?_) rfl
      have hb' := MvPolynomial.mem_supported.1
        (pairProd_mem_supported (K := R) (fun _ _ => 0) (t := (↑l.toFinset : Set ℕ))
          (w := l.toFinset.toList.map fun b => (i, b)) (by simp)) hb
      have : b ≠ x := fun h => hx (List.mem_toFinset.1 (h ▸ hb'))
      simp [F, this]
    rw [vdm_eq_mul_erase i (by simp : x ∈ (l ++ [x]).toFinset), herase, List.prod_toFinset _ hnd.1,
      map_mul F, map_mul F, hvdm]
    have hlin : F (l.map fun z => pairSign (i, x) (i, z) * (X x - X z)).prod
        = F (l.map fun z => -pairSign (i, x) (i, z)).prod * (l.map fun z => X z - C a).prod := by
      rw [map_list_prod, map_list_prod, List.map_map, List.map_map, ← List.prod_map_mul]
      congr 1
      refine List.map_congr_left fun z hz => ?_
      have : z ≠ x := fun h => hx (h ▸ hz)
      simp [F, this]
      ring
    rw [hlin, show ∀ u v w z : MvPolynomial ℕ S, u * (v * w * z) = u * v * z * w from
      fun u v w z => by ring, chain_mul_prod_sub _ _ _ hnd.1]
    exact ih _ (f d) P' hP' hD' hdeg' l (by simpa using hlen) hnd.1 _

end YangianWord
