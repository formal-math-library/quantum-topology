import Mathlib.Algebra.MvPolynomial.Division
import Canon.Lemmas.Soergel.Basic

/-!
# The polynomials in one variable, resolved by free bimodules

For the polynomials `R` in one variable the complex of bimodules `R ⊗ R → R ⊗ R → R` is exact.  Its
first map is multiplication by the difference of the right and the left variable and its second map
is the multiplication of `R`.  It is contractible as a complex of left modules, but not as a complex
of bimodules.

The ring `R ⊗ R` is written as the polynomials in two variables: `X 0` is the left variable and
`X 1` the difference, so that the right variable is `X 0 + X 1`.

## Main results

* `Supplements.DiagonalResolution.diagonalResolution`: the complex.
* `Supplements.DiagonalResolution.exists_left_contraction`: the complex is contractible as a
  complex of left modules.
* `Supplements.DiagonalResolution.contraction_ne`: no map that commutes with both actions
  contracts it.
-/

noncomputable section

open MvPolynomial Soergel

namespace Supplements.DiagonalResolution

variable (k : Type) [CommRing k]

/-! ### The maps between the free bimodules -/

/-- The multiplication `R ⊗ R → R`. -/
def diagonalMul : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 1) k :=
  aeval ![X 0, 0]

/-- The multiplication is a map of left modules. -/
theorem diagonalMul_X_zero_mul (p : MvPolynomial (Fin 2) k) :
    diagonalMul k (X 0 * p) = X 0 * diagonalMul k p := by
  simp [diagonalMul]

/-- The multiplication kills the multiples of the difference of the two variables. -/
theorem diagonalMul_X_one_mul (p : MvPolynomial (Fin 2) k) : diagonalMul k (X 1 * p) = 0 := by
  simp [diagonalMul]

/-- The multiplication preserves degrees. -/
theorem diagonalMul_mem {a : ℤ} {p : MvPolynomial (Fin 2) k} (hp : p ∈ polyPiece k 2 a) :
    diagonalMul k p ∈ polyPiece k 1 a := by
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have h := (mem_polyPiece_iff k 2).1 hp d (mem_support_iff.1 hd)
  rw [diagonalMul, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two]
  obtain h1 | h1 := eq_or_ne (d 1) 0
  · have e : 2 * ((Finsupp.single (0 : Fin 1) (d 0)).degree : ℤ) = a := by
      rw [← h, Finsupp.degree_single, Finsupp.degree_eq_sum, Fin.sum_univ_two, h1, add_zero]
    have := monomial_mem_polyPiece k 1 (Finsupp.single 0 (d 0)) (p.coeff d)
    rw [e] at this
    simpa [h1, monomial_eq, algebraMap_eq] using this
  · simp [h1]

/-- The inclusion of `R` into `R ⊗ R` as the left factor. -/
def leftInclusion : MvPolynomial (Fin 1) k →ₐ[k] MvPolynomial (Fin 2) k :=
  rename fun _ => 0

/-- The inclusion preserves degrees. -/
theorem leftInclusion_mem {a : ℤ} {p : MvPolynomial (Fin 1) k} (hp : p ∈ polyPiece k 1 a) :
    leftInclusion k p ∈ polyPiece k 2 a :=
  (mem_polyPiece_iff k 2).2 fun d hd => by
    obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
    rw [Finsupp.degree_mapDomain]
    exact (mem_polyPiece_iff k 1).1 hp u hu

/-- Division with remainder by the difference of the two variables: the remainder is the product,
read in the left factor. -/
theorem X_mul_divMonomial_add (q : MvPolynomial (Fin 2) k) :
    X 1 * q.divMonomial (Finsupp.single 1 1) + leftInclusion k (diagonalMul k q) = q := by
  have h : (Ideal.Quotient.mkₐ k (Ideal.span {(X 1 : MvPolynomial (Fin 2) k)})).comp
      ((leftInclusion k).comp (diagonalMul k)) = Ideal.Quotient.mkₐ k _ := by
    refine algHom_ext fun i => ?_
    fin_cases i
    · simp [diagonalMul, leftInclusion]
    · simp [diagonalMul]
  have hd : X 1 ∣ q - leftInclusion k (diagonalMul k q) :=
    Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (DFunLike.congr_fun h q).symm)
  rw [(eq_modMonomial_single_iff hd).2 fun n hn => ?_, divMonomial_add_modMonomial_single]
  obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 hn)
  exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)

/-- Division by the difference of the two variables lowers the degree by two. -/
theorem divMonomial_mem {a : ℤ} {q : MvPolynomial (Fin 2) k} (hq : q ∈ polyPiece k 2 a) :
    q.divMonomial (Finsupp.single 1 1) ∈ polyPiece k 2 (a - 2) :=
  (mem_polyPiece_iff k 2).2 fun d hd => by
    rw [coeff_divMonomial] at hd
    have := (mem_polyPiece_iff k 2).1 hq _ hd
    rw [map_add, Finsupp.degree_single] at this
    omega

/-! ### The complex -/

/-- A polynomial of degree two raises the internal degree by two in a slice of the polynomial ring
placed in one homological degree. -/
theorem mul_mem_slice {n : ℕ} {u : MvPolynomial (Fin n) k} (hu : u ∈ polyPiece k n 2) {b₀ a b : ℤ}
    {f : MvPolynomial (Fin n) k} (hf : f ∈ if b = b₀ then polyPiece k n a else ⊥) :
    u * f ∈ if b = b₀ then polyPiece k n (a + 2) else ⊥ := by
  split_ifs at hf ⊢
  · rw [add_comm]
    exact mul_mem_polyPiece k n 2 a u f hu hf
  · rw [(Submodule.mem_bot k).1 hf, mul_zero]
    exact zero_mem _

/-- The complex `R ⊗ R → R ⊗ R → R` in homological degrees `-2`, `-1` and `0`. -/
def diagonalResolution : BimoduleComplex k 1 where
  carrier := MvPolynomial (Fin 2) k × MvPolynomial (Fin 2) k × MvPolynomial (Fin 1) k
  xl _ := (LinearMap.mulLeft k (X 0)).prodMap
    ((LinearMap.mulLeft k (X 0)).prodMap (LinearMap.mulLeft k (X 0)))
  xr _ := (LinearMap.mulLeft k (X 0 + X 1)).prodMap
    ((LinearMap.mulLeft k (X 0 + X 1)).prodMap (LinearMap.mulLeft k (X 0)))
  xl_comm _ _ := rfl
  xr_comm _ _ := rfl
  xl_xr_comm _ _ := by ext m <;> simp [mul_left_comm]
  piece a b := (if b = -2 then polyPiece k 2 (a - 2) else ⊥).prod
    ((if b = -1 then polyPiece k 2 a else ⊥).prod (if b = 0 then polyPiece k 1 a else ⊥))
  isInternal := Internal.isInternal_prod
    (fun p : ℤ × ℤ => if p.2 = -2 then polyPiece k 2 (p.1 - 2) else ⊥)
    (fun p : ℤ × ℤ => (if p.2 = -1 then polyPiece k 2 p.1 else ⊥).prod
      (if p.2 = 0 then polyPiece k 1 p.1 else ⊥))
    (Internal.isInternal_comp_equiv (fun p : ℤ × ℤ => if p.2 = -2 then polyPiece k 2 p.1 else ⊥)
      (Internal.isInternal_slice (polyPiece k 2) (isInternal_polyPiece k 2) (-2))
      ((Equiv.subRight 2).prodCongr (Equiv.refl ℤ)))
    (Internal.isInternal_prod
      (fun p : ℤ × ℤ => if p.2 = -1 then polyPiece k 2 p.1 else ⊥)
      (fun p : ℤ × ℤ => if p.2 = 0 then polyPiece k 1 p.1 else ⊥)
      (Internal.isInternal_slice (polyPiece k 2) (isInternal_polyPiece k 2) (-1))
      (Internal.isInternal_slice (polyPiece k 1) (isInternal_polyPiece k 1) 0))
  xl_mem _ a b m hm := by
    have h := mul_mem_slice k (X_mem_polyPiece k 2 0) hm.1
    rw [sub_add_eq_add_sub] at h
    exact ⟨h, mul_mem_slice k (X_mem_polyPiece k 2 0) hm.2.1,
      mul_mem_slice k (X_mem_polyPiece k 1 0) hm.2.2⟩
  xr_mem _ a b m hm := by
    have hu := add_mem (X_mem_polyPiece k 2 0) (X_mem_polyPiece k 2 1)
    have h := mul_mem_slice k hu hm.1
    rw [sub_add_eq_add_sub] at h
    exact ⟨h, mul_mem_slice k hu hm.2.1, mul_mem_slice k (X_mem_polyPiece k 1 0) hm.2.2⟩
  d := LinearMap.prod 0 (LinearMap.prod (LinearMap.mulLeft k (X 1) ∘ₗ LinearMap.fst k _ _)
    ((diagonalMul k).toLinearMap ∘ₗ LinearMap.fst k _ _ ∘ₗ LinearMap.snd k _ _))
  d_xl _ := LinearMap.ext fun m => Prod.ext (mul_zero (X 0)).symm
    (Prod.ext (mul_left_comm (X 1) (X 0) m.1) (diagonalMul_X_zero_mul k m.2.1))
  d_xr _ := by
    refine LinearMap.ext fun m => Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp [mul_left_comm]
    · simp [add_mul, diagonalMul_X_zero_mul, diagonalMul_X_one_mul]
  d_mem a b m hm := by
    refine ⟨zero_mem _, ?_, ?_⟩
    · have h := mul_mem_slice k (X_mem_polyPiece k 2 1) hm.1
      rw [sub_add_cancel] at h
      simpa [show b + 1 = -1 ↔ b = -2 by omega] using h
    · have h := hm.2.1
      change diagonalMul k m.2.1 ∈ _
      by_cases hb : b = -1
      · rw [if_pos hb] at h
        rw [if_pos (by omega)]
        exact diagonalMul_mem k h
      · rw [if_neg hb] at h
        rw [(Submodule.mem_bot k).1 h, map_zero]
        exact zero_mem _
  d_comp_d := LinearMap.ext fun m =>
    Prod.ext rfl (Prod.ext (mul_zero _) (diagonalMul_X_one_mul k m.1))

/-- No linear map that commutes with both actions contracts the complex: it would send the unit of
`R`, on which the two actions agree, to a cycle. -/
theorem contraction_ne [Nontrivial k]
    {h : (diagonalResolution k).carrier →ₗ[k] (diagonalResolution k).carrier}
    (hl : h ∘ₗ (diagonalResolution k).xl 0 = (diagonalResolution k).xl 0 ∘ₗ h)
    (hr : h ∘ₗ (diagonalResolution k).xr 0 = (diagonalResolution k).xr 0 ∘ₗ h) :
    (diagonalResolution k).d ∘ₗ h + h ∘ₗ (diagonalResolution k).d ≠ -LinearMap.id := by
  intro e
  let v : (diagonalResolution k).carrier :=
    ((0, 0, 1) : MvPolynomial (Fin 2) k × MvPolynomial (Fin 2) k × MvPolynomial (Fin 1) k)
  have hv : (diagonalResolution k).xl 0 v = (diagonalResolution k).xr 0 v :=
    Prod.ext ((mul_zero _).trans (mul_zero _).symm)
      (Prod.ext ((mul_zero _).trans (mul_zero _).symm) rfl)
  have hdv : (diagonalResolution k).d v = 0 :=
    Prod.ext rfl (Prod.ext (mul_zero _) (map_zero (diagonalMul k)))
  -- the difference of the two variables kills the image of `v`
  have hw : (diagonalResolution k).xl 0 (h v) = (diagonalResolution k).xr 0 (h v) :=
    (LinearMap.congr_fun hl v).symm.trans ((congrArg h hv).trans (LinearMap.congr_fun hr v))
  have key {p : MvPolynomial (Fin 2) k} (hp : X 0 * p = (X 0 + X 1) * p) : p = 0 := by
    rw [add_mul, left_eq_add] at hp
    exact X_mul_cancel_left_iff.1 (hp.trans (mul_zero _).symm)
  have hdw : (diagonalResolution k).d (h v) = 0 := by
    have h1 : (h v).1 = 0 := key congr(($hw).1)
    have h2 : (h v).2.1 = 0 := key congr(($hw).2.1)
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · exact (congrArg (X 1 * ·) h1).trans (mul_zero _)
    · exact (congrArg (diagonalMul k) h2).trans (map_zero _)
  have h0 := LinearMap.congr_fun e v
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hdw, hdv, map_zero,
    add_zero, LinearMap.neg_apply, LinearMap.id_apply, eq_comm, neg_eq_zero] at h0
  exact one_ne_zero congr(($h0).2.2)

/-- As a complex of graded left modules the complex is contractible. -/
theorem exists_left_contraction :
    ∃ h : (diagonalResolution k).carrier →ₗ[k] (diagonalResolution k).carrier,
      (∀ i, h ∘ₗ (diagonalResolution k).xl i = (diagonalResolution k).xl i ∘ₗ h) ∧
      (∀ a b m, m ∈ (diagonalResolution k).piece a b →
        h m ∈ (diagonalResolution k).piece a (b + -1)) ∧
      (diagonalResolution k).d ∘ₗ h + h ∘ₗ (diagonalResolution k).d = LinearMap.id := by
  obtain ⟨D, hq⟩ : ∃ D : MvPolynomial (Fin 2) k →ₗ[k] MvPolynomial (Fin 2) k,
      ∀ q, D q = q.divMonomial (Finsupp.single 1 1) :=
    ⟨{ toFun q := q.divMonomial (Finsupp.single 1 1)
       map_add' p q := add_divMonomial p q _
       map_smul' c q := by
         ext d
         simp [coeff_divMonomial] }, fun _ => rfl⟩
  have hD (q : MvPolynomial (Fin 2) k) : X 1 * D q = q - leftInclusion k (diagonalMul k q) := by
    rw [hq]
    exact eq_sub_of_add_eq (X_mul_divMonomial_add k q)
  refine ⟨LinearMap.prod (D ∘ₗ LinearMap.fst k _ _ ∘ₗ LinearMap.snd k _ _) (LinearMap.prod
    ((leftInclusion k).toLinearMap ∘ₗ LinearMap.snd k _ _ ∘ₗ LinearMap.snd k _ _) 0),
    fun i => LinearMap.ext fun m => Prod.ext ?_ (Prod.ext ?_ (mul_zero _).symm),
    fun a b m hm => ⟨?_, ?_, zero_mem _⟩, LinearMap.ext fun m => Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · change D (X 0 * m.2.1) = X 0 * D m.2.1
    rw [← X_mul_cancel_left_iff (i := 1), hD, mul_left_comm, hD, diagonalMul_X_zero_mul, map_mul,
      mul_sub, leftInclusion, rename_X]
  · change leftInclusion k (X 0 * m.2.2) = X 0 * leftInclusion k m.2.2
    rw [map_mul, leftInclusion, rename_X]
  · have h := hm.2.1
    change D m.2.1 ∈ _
    by_cases hb : b = -1
    · rw [if_pos hb] at h
      rw [if_pos (by omega), hq]
      exact divMonomial_mem k h
    · rw [if_neg hb] at h
      rw [(Submodule.mem_bot k).1 h, map_zero]
      exact zero_mem _
  · have h := hm.2.2
    change leftInclusion k m.2.2 ∈ _
    by_cases hb : b = 0
    · rw [if_pos hb] at h
      rw [if_pos (by omega)]
      exact leftInclusion_mem k h
    · rw [if_neg hb] at h
      rw [(Submodule.mem_bot k).1 h, map_zero]
      exact zero_mem _
  · change 0 + D (X 1 * m.1) = m.1
    rw [zero_add, ← X_mul_cancel_left_iff (i := 1), hD, diagonalMul_X_one_mul, map_zero, sub_zero]
  · change X 1 * D m.2.1 + leftInclusion k (diagonalMul k m.2.1) = m.2.1
    rw [hD, sub_add_cancel]
  · change diagonalMul k (leftInclusion k m.2.2) + 0 = m.2.2
    have h : (diagonalMul k).comp (leftInclusion k) = AlgHom.id k _ :=
      algHom_ext fun i => by simp [diagonalMul, leftInclusion, Subsingleton.elim i 0]
    exact (add_zero _).trans (DFunLike.congr_fun h m.2.2)

end Supplements.DiagonalResolution
