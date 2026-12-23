import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.InternalDivision
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.KoszulFactorization
import Mathlib.RingTheory.AdjoinRoot

/-!
# Koszul factorizations over the root of a monic polynomial

Adjoining to the polynomials in the external variables the root `ξ`, of degree `2`, of a monic
homogeneous polynomial of degree `d` gives a free graded algebra with basis `1, ξ, …, ξ ^ (d-1)`.
Koszul factorizations over it are of finite rank; a parity offset is allowed, for rows whose
roles were exchanged.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

variable {σ : Type} {M : Polynomial (MvPolynomial σ ℚ)}

/-- The coordinates of `a` in the powers of the root make it homogeneous of degree `d`. -/
def HasRootDegree (hM : M.Monic) (a : AdjoinRoot M) (d : ℤ) : Prop :=
  ∀ j : ℕ, HasDegree ((AdjoinRoot.modByMonicHom hM a).coeff j) (d - 2 * j)

/-- A scalar of degree `d` times a homogeneous polynomial. -/
lemma HasDegree.mul_congr {p q : MvPolynomial σ ℚ} {d e f : ℤ} (hp : HasDegree p d)
    (hq : HasDegree q e) (h : d + e = f) : HasDegree (p * q) f :=
  (hp.mul hq).congr h

namespace HasRootDegree

variable {hM : M.Monic} {a b : AdjoinRoot M} {d e : ℤ}

/-- The degree may be rewritten. -/
lemma congr (ha : HasRootDegree hM a d) (h : d = e) : HasRootDegree hM a e := h ▸ ha

/-- Zero has every degree. -/
lemma zero (d : ℤ) : HasRootDegree hM (0 : AdjoinRoot M) d := fun j => by
  rw [map_zero, Polynomial.coeff_zero]
  exact HasDegree.zero _

/-- Sums keep the degree. -/
lemma add (ha : HasRootDegree hM a d) (hb : HasRootDegree hM b d) : HasRootDegree hM (a + b) d :=
  fun j => by
  rw [map_add, Polynomial.coeff_add]
  exact (ha j).add (hb j)

/-- Negatives keep the degree. -/
lemma neg (ha : HasRootDegree hM a d) : HasRootDegree hM (-a) d := fun j => by
  rw [map_neg, Polynomial.coeff_neg]
  exact (ha j).neg

/-- Sums over finite sets keep the degree. -/
lemma sum {α : Type*} (t : Finset α) {f : α → AdjoinRoot M}
    (h : ∀ i ∈ t, HasRootDegree hM (f i) d) : HasRootDegree hM (∑ i ∈ t, f i) d :=
  Finset.sum_induction f (HasRootDegree hM · d) (fun _ _ => add) (zero d) h

/-- Scalars add their degree. -/
lemma smul {c : MvPolynomial σ ℚ} (hc : HasDegree c e) (ha : HasRootDegree hM a d) :
    HasRootDegree hM (c • a) (d + e) := fun j => by
  rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]
  exact hc.mul_congr (ha j) (by ring)

/-- The root times a homogeneous element has degree two more. -/
lemma root_mul (hH : HasUnivariateDegree M (2 * M.natDegree)) (ha : HasRootDegree hM a d) :
    HasRootDegree hM (AdjoinRoot.root M * a) (d + 2) := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
  intro j
  have hq : ∀ i, HasDegree ((q %ₘ M).coeff i) (d - 2 * i) := fun i => by
    have := ha i
    rwa [AdjoinRoot.modByMonicHom_mk] at this
  have e1 : AdjoinRoot.root M * AdjoinRoot.mk M q = AdjoinRoot.mk M (Polynomial.X * (q %ₘ M)) := by
    rw [map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_eq_mk.2]
    rw [Polynomial.modByMonic_eq_sub_mul_div, sub_sub_cancel]
    exact dvd_mul_right _ _
  rw [e1, AdjoinRoot.modByMonicHom_mk]
  refine (hasUnivariateDegree_divByMonic hM rfl hH fun i => ?_).1 j
  cases i with
  | zero => rw [Polynomial.coeff_X_mul_zero]; exact HasDegree.zero _
  | succ i => rw [Polynomial.coeff_X_mul]; exact (hq i).congr (by push_cast; ring)

/-- The unit has degree zero. -/
lemma one : HasRootDegree hM (1 : AdjoinRoot M) 0 := fun j => by
  rw [← map_one (AdjoinRoot.mk M), AdjoinRoot.modByMonicHom_mk]
  by_cases h0 : M.natDegree = 0
  · rw [show M = 1 from hM.natDegree_eq_zero.1 h0, Polynomial.modByMonic_one,
      Polynomial.coeff_zero]
    exact HasDegree.zero _
  rw [Polynomial.modByMonic_eq_self_iff hM |>.2 ?_, Polynomial.coeff_one]
  · split
    · next hj => subst hj; exact HasDegree.one.congr (by simp)
    · exact HasDegree.zero _
  · rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hM.ne_zero]
    exact_mod_cast Nat.pos_of_ne_zero h0

/-- Powers of the root are homogeneous. -/
lemma root_pow (hH : HasUnivariateDegree M (2 * M.natDegree)) :
    ∀ i : ℕ, HasRootDegree hM (AdjoinRoot.root M ^ i) (2 * i)
  | 0 => by simpa using one (hM := hM)
  | i + 1 => by
    rw [pow_succ']
    exact ((root_pow hH i).root_mul hH).congr (by push_cast; ring)

/-- An element is the sum of its coordinates times the powers of the root. -/
lemma sum_coordinates (hM : M.Monic) (a : AdjoinRoot M) :
    ∑ i ∈ (AdjoinRoot.modByMonicHom hM a).support,
      (AdjoinRoot.modByMonicHom hM a).coeff i • AdjoinRoot.root M ^ i = a := by
  conv_rhs => rw [← AdjoinRoot.mk_leftInverse hM a, ← Polynomial.sum_monomial_eq
    (AdjoinRoot.modByMonicHom hM a), Polynomial.sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    Algebra.smul_def, AdjoinRoot.algebraMap_eq]

/-- Products add degrees. -/
lemma mul (hH : HasUnivariateDegree M (2 * M.natDegree)) (ha : HasRootDegree hM a d)
    (hb : HasRootDegree hM b e) : HasRootDegree hM (a * b) (d + e) := by
  rw [← sum_coordinates hM a, Finset.sum_mul]
  refine sum _ fun i _ => ?_
  rw [smul_mul_assoc]
  have hpow : ∀ k : ℕ, HasRootDegree hM (AdjoinRoot.root M ^ k * b) (e + 2 * k) := by
    intro k
    induction k with
    | zero => simpa using hb
    | succ k ih => rw [pow_succ', mul_assoc]; exact (ih.root_mul hH).congr (by push_cast; ring)
  exact ((hpow i).smul (ha i)).congr (by ring)

/-- A scalar has the degree it has as a polynomial. -/
lemma algebraMap {c : MvPolynomial σ ℚ} (hc : HasDegree c d) :
    HasRootDegree hM (algebraMap (MvPolynomial σ ℚ) (AdjoinRoot M) c) d := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact ((one (hM := hM)).smul hc).congr (zero_add d)

/-- Powers multiply the degree. -/
lemma pow (hH : HasUnivariateDegree M (2 * M.natDegree)) (ha : HasRootDegree hM a d) :
    ∀ k : ℕ, HasRootDegree hM (a ^ k) (k * d)
  | 0 => by simpa using one (hM := hM)
  | k + 1 => by
    rw [pow_succ]
    exact ((ha.pow hH k).mul hH ha).congr (by push_cast; ring)

end HasRootDegree

variable {hM : M.Monic}

/-- Substituting elements of degree two for internal variables keeps degrees. -/
lemma hasRootDegree_aeval (hH : HasUnivariateDegree M (2 * M.natDegree)) {ι : Type}
    {f : ι → AdjoinRoot M}
    (hf : ∀ i, HasRootDegree hM (f i) 2) {u : MvPolynomial ι (MvPolynomial σ ℚ)} {d : ℤ}
    (hu : HasTotalDegree u d) : HasRootDegree hM (aeval f u) d := by
  classical
  rw [aeval_def, eval₂_eq]
  refine HasRootDegree.sum _ fun a _ => ?_
  have hprod : HasRootDegree hM (∏ i ∈ a.support, f i ^ a i) (2 * (a.degree : ℤ)) := by
    rw [Finsupp.degree_apply, Nat.cast_sum, Finset.mul_sum]
    refine Finset.induction_on a.support ?_ fun i s hi ih => ?_
    · simpa using HasRootDegree.one (hM := hM)
    · rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact (((hf i).pow hH (a i)).congr (by ring)).mul hH ih
  have hc : HasDegree (u.coeff a) (d - 2 * (a.degree : ℤ)) := fun b hb => by
    have := hu a b hb; omega
  rw [← Algebra.smul_def]
  exact (hprod.smul hc).congr (by ring)

variable (hM) in
/-- The free graded module on the sets of rows times the powers of the root. -/
def rootModule {m : ℕ} (deg : Finset (Fin m) → ℤ) (par : ZMod 2) : GradedFreeModule σ where
  Carrier := Finset (Fin m) → AdjoinRoot M
  Index := Σ _ : Finset (Fin m), Fin M.natDegree
  basis := Pi.basis fun _ => AdjoinRoot.powerBasisAux' hM
  parity x := x.1.card + par
  degree x := deg x.1 + 2 * (x.2 : ℕ)

/-- The basis vector of a set of rows and a power of the root. -/
lemma rootModule_basis {m : ℕ} (deg : Finset (Fin m) → ℤ) (par : ZMod 2) (S : Finset (Fin m))
    (k : Fin M.natDegree) :
    (rootModule hM deg par).basis ⟨S, k⟩ =
      (Pi.single S (AdjoinRoot.root M ^ (k : ℕ)) : Finset (Fin m) → AdjoinRoot M) := by
  show (Pi.basis fun _ => AdjoinRoot.powerBasisAux' hM) ⟨S, k⟩ = _
  rw [Pi.basis_apply]
  exact congrArg _ ((AdjoinRoot.powerBasis' hM).basis_eq_pow k)

/-- The coordinates in the basis of a set of rows and a power of the root. -/
lemma rootModule_repr {m : ℕ} (deg : Finset (Fin m) → ℤ) (par : ZMod 2)
    (v : Finset (Fin m) → AdjoinRoot M) (S : Finset (Fin m)) (k : Fin M.natDegree) :
    (rootModule hM deg par).basis.repr v ⟨S, k⟩ =
      (AdjoinRoot.modByMonicHom hM (v S)).coeff (k : ℕ) := by
  show (Pi.basis fun _ => AdjoinRoot.powerBasisAux' hM).repr v ⟨S, k⟩ = _
  rw [Pi.basis_repr, AdjoinRoot.powerBasisAux'_repr_apply_to_fun]

/-- A map of root modules, linear over the external variables, is homogeneous if it is so on the
powers of the root. -/
lemma isHomogeneousMap_rootModule {m m' : ℕ} {deg : Finset (Fin m) → ℤ}
    {deg' : Finset (Fin m') → ℤ} {par par' : ZMod 2} {k : ℤ} {q : ZMod 2}
    {M' : Polynomial (MvPolynomial σ ℚ)} {hM' : M'.Monic}
    (f : (Finset (Fin m) → AdjoinRoot M) →ₗ[MvPolynomial σ ℚ]
      (Finset (Fin m') → AdjoinRoot M'))
    (hf : ∀ S (a : Fin M.natDegree) T, f (Pi.single S (AdjoinRoot.root M ^ (a : ℕ))) T ≠ 0 →
      (T.card + par' : ZMod 2) = S.card + par + q ∧
        HasRootDegree hM' (f (Pi.single S (AdjoinRoot.root M ^ (a : ℕ))) T)
          (deg S + 2 * (a : ℕ) + k - deg' T)) :
    GradedFreeModule.IsHomogeneousMap (M := rootModule hM deg par)
      (N := rootModule hM' deg' par') f k q := by
  classical
  rintro ⟨S, a⟩ ⟨T, c⟩ e h
  rw [rootModule_basis] at h
  erw [rootModule_repr] at h
  have h0 : f (Pi.single S (AdjoinRoot.root M ^ (a : ℕ))) T ≠ 0 := fun h0 => h (by
    erw [h0, map_zero]
    rw [Polynomial.coeff_zero, coeff_zero])
  obtain ⟨hp, hd⟩ := hf S a T h0
  refine ⟨hp, ?_⟩
  have := hd c e h
  show 2 * (e.degree : ℤ) + (deg' T + 2 * ((c : ℕ) : ℤ)) = deg S + 2 * ((a : ℕ) : ℤ) + k
  omega

variable {n : ℕ} {w : MvPolynomial σ ℚ} {m : ℕ}

variable (hM) in
/-- The Koszul factorization `{a, b}` over the algebra of the root. -/
def rootFactorization (hH : HasUnivariateDegree M (2 * M.natDegree)) (a b : Fin m → AdjoinRoot M)
    (shift : Fin m → ℤ) (offset : ℤ) (par : ZMod 2)
    (hw : ∑ i, a i * b i = algebraMap (MvPolynomial σ ℚ) (AdjoinRoot M) w)
    (ha : ∀ i, HasRootDegree hM (a i) (n + 1 - shift i))
    (hb : ∀ i, HasRootDegree hM (b i) (n + 1 + shift i)) : MatrixFactorization n w where
  toGradedFreeModule := rootModule hM (fun S => offset + ∑ i ∈ S, shift i) par
  differential := LinearMap.restrictScalars
    (M := Finset (Fin m) → AdjoinRoot M) (M₂ := Finset (Fin m) → AdjoinRoot M)
    (MvPolynomial σ ℚ) (koszulDifferential a b)
  differential_sq v := by
    refine (koszulDifferential_sq a b v).trans (funext fun S => ?_)
    exact (congrArg (· * _) hw).trans (Algebra.smul_def _ _).symm
  differential_isHomogeneous := by
    classical
    refine isHomogeneousMap_rootModule _ fun S c T h => ?_
    have hsingle : koszulDifferential a b (Pi.single S (AdjoinRoot.root M ^ (c : ℕ))) T =
        AdjoinRoot.root M ^ (c : ℕ) * koszulDifferential a b (Pi.single S 1) T := by
      rw [show (Pi.single S (AdjoinRoot.root M ^ (c : ℕ)) : Finset (Fin m) → AdjoinRoot M) =
        (AdjoinRoot.root M ^ (c : ℕ)) • (Pi.single S 1 : Finset (Fin m) → AdjoinRoot M) by
        rw [← Pi.single_smul', smul_eq_mul, mul_one], map_smul, Pi.smul_apply, smul_eq_mul]
    rw [LinearMap.restrictScalars_apply, hsingle] at h ⊢
    rw [koszulDifferential_eq_sum, LinearMap.sum_apply, Finset.sum_apply] at h ⊢
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
    rw [koszulTerm_single] at hi
    refine ⟨?_, ?_⟩
    · split at hi
      · next hS =>
        rw [← hS, card_symmDiff_singleton,
          show ∀ x y : ZMod 2, x + 1 + y + 1 = x + y by decide]
      · exact absurd rfl hi
    refine ((HasRootDegree.root_pow hH (c : ℕ)).mul hH (HasRootDegree.sum _ (d := offset +
      ∑ i ∈ S, shift i + (n + 1) - (offset + ∑ i ∈ T, shift i)) fun i _ => ?_)).congr (by ring)
    rw [koszulTerm_single]
    split
    · next hS =>
      subst hS
      have hsign : ∀ x : AdjoinRoot M, ∀ e, HasRootDegree hM x e →
          HasRootDegree hM (koszulSign T i * x) e := fun x e hx => by
        rcases neg_one_pow_eq_or (AdjoinRoot M) (T.filter fun t => i < t).card with h' | h'
        · simpa [koszulSign, h'] using hx
        · simpa [koszulSign, h'] using hx.neg
      by_cases hi : i ∈ T
      · have h : symmDiff T {i} = T.erase i := by
          ext r; by_cases hr : r = i <;> simp [Finset.mem_symmDiff, hr, hi]
        rw [if_pos hi, h]
        exact (hsign _ _ (ha i)).congr (by rw [← Finset.sum_erase_add _ _ hi]; ring)
      · have h : symmDiff T {i} = insert i T := by
          ext r; by_cases hr : r = i <;> simp [Finset.mem_symmDiff, hr, hi]
        rw [if_neg hi, h]
        exact (hsign _ _ (hb i)).congr (by rw [Finset.sum_insert hi]; ring)
    · exact HasRootDegree.zero _

end Canon.LinkHomology.KhovanovRozansky
