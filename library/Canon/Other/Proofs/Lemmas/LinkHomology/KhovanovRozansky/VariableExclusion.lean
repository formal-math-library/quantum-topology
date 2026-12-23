import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RowExclusion
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.KoszulFactorization
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.MatrixFactorization.Homotopy
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Excluding an internal variable of a Koszul factorization

If a row of a Koszul factorization has `± (x - p)` in its second column, `x` an internal variable
and `p` a linear form in the others, the factorization is homotopy equivalent to the one of the
other rows with `p` substituted for `x`, over one internal variable less.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

variable {ι κ σ : Type}

/-- A coefficient all of whose monomials have one degree, as a polynomial in both kinds of
variables. -/
lemma hasTotalDegree_C_of_forall {q : MvPolynomial σ ℚ} {d : ℤ}
    (h : ∀ b, q.coeff b ≠ 0 → 2 * (b.degree : ℤ) = d) :
    HasTotalDegree (C q : MvPolynomial ι (MvPolynomial σ ℚ)) d := fun a b hab => by
  classical
  rw [coeff_C] at hab
  split at hab
  · next ha => simpa [← ha] using h b hab
  · exact absurd (coeff_zero b) hab

/-- A linear map that shifts the degree of every monomial by `k` shifts every degree by `k`. -/
lemma HasTotalDegree.map_linearMap
    (L : MvPolynomial ι (MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] MvPolynomial κ (MvPolynomial σ ℚ))
    {k : ℤ} (hL : ∀ a, HasTotalDegree (L (monomial a 1)) (2 * (a.degree : ℤ) + k))
    {u : MvPolynomial ι (MvPolynomial σ ℚ)} {d : ℤ} (hu : HasTotalDegree u d) :
    HasTotalDegree (L u) (d + k) := by
  rw [u.as_sum, map_sum]
  refine HasTotalDegree.sum _ fun a _ => ?_
  have h : monomial a (u.coeff a) = u.coeff a • monomial a (1 : MvPolynomial σ ℚ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, smul_eq_C_mul]
  refine ((hasTotalDegree_C_of_forall (d := d - 2 * (a.degree : ℤ)) fun b hb => ?_).mul
    (hL a)).congr (by ring)
  have := hu a b hb
  omega

/-- An algebra map sending each variable to a form of degree two keeps degrees. -/
lemma HasTotalDegree.map_algHom
    (φ : MvPolynomial ι (MvPolynomial σ ℚ) →ₐ[MvPolynomial σ ℚ] MvPolynomial κ (MvPolynomial σ ℚ))
    (hφ : ∀ i, HasTotalDegree (φ (X i)) 2) {u : MvPolynomial ι (MvPolynomial σ ℚ)} {d : ℤ}
    (hu : HasTotalDegree u d) : HasTotalDegree (φ u) d := by
  refine (hu.map_linearMap φ.toLinearMap (k := 0) fun a => ?_).congr (add_zero d)
  rw [AlgHom.toLinearMap_apply, add_zero]
  induction a using Finsupp.induction_linear with
  | zero => simpa using hasTotalDegree_one (ι := κ) (σ := σ)
  | add a b ha hb =>
    rw [← one_mul (1 : MvPolynomial σ ℚ), ← monomial_mul, map_mul, map_add, Nat.cast_add, mul_add]
    exact ha.mul hb
  | single i c =>
    rw [← X_pow_eq_monomial, map_pow, Finsupp.degree_single]
    exact ((hφ i).pow c).congr (by ring)

variable {ι' : Type} (e : Option ι' ≃ ι) (p : MvPolynomial ι' (MvPolynomial σ ℚ))

/-- The substitution of `p` for the variable `e none`, the others keeping their names. -/
def substitution : MvPolynomial ι (MvPolynomial σ ℚ) →ₐ[MvPolynomial σ ℚ]
    MvPolynomial ι' (MvPolynomial σ ℚ) :=
  aeval fun i => (e.symm i).elim p X

@[simp]
lemma substitution_X_none : substitution e p (X (e none)) = p := by simp [substitution]

@[simp]
lemma substitution_X_some (i : ι') : substitution e p (X (e (some i))) = X i := by
  simp [substitution]

@[simp]
lemma substitution_rename (u : MvPolynomial ι' (MvPolynomial σ ℚ)) :
    substitution e p (rename (fun i => e (some i)) u) = u := by
  simp [substitution, aeval_rename, Function.comp_def, aeval_X_left_apply]

/-- The linear form `x - p` that the substitution kills. -/
def exclusionForm : MvPolynomial ι (MvPolynomial σ ℚ) :=
  X (e none) - rename (fun i => e (some i)) p

lemma exclusionForm_ne_zero : exclusionForm e p ≠ 0 := fun h => by
  have h' := congrArg (aeval fun i => (e.symm i).elim
    (p + 1 : MvPolynomial ι' (MvPolynomial σ ℚ)) X) h
  simp [exclusionForm, aeval_rename, Function.comp_def, aeval_X_left_apply] at h'

lemma exclusionForm_dvd (u : MvPolynomial ι (MvPolynomial σ ℚ)) :
    exclusionForm e p ∣ u - rename (fun i => e (some i)) (substitution e p u) := by
  induction u using MvPolynomial.induction_on with
  | C c => simp [substitution]
  | add u v hu hv =>
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add hu hv
  | mul_X u i hu =>
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [map_mul, map_mul]
    cases j with
    | none =>
      rw [substitution_X_none,
        show u * X (e none) - rename (fun i => e (some i)) (substitution e p u) *
            rename (fun i => e (some i)) p =
          (u - rename (fun i => e (some i)) (substitution e p u)) * X (e none) +
            rename (fun i => e (some i)) (substitution e p u) * exclusionForm e p from by
          rw [exclusionForm]; ring]
      exact dvd_add (hu.mul_right _) (dvd_mul_left _ _)
    | some j =>
      rw [substitution_X_some, rename_X, ← sub_mul]
      exact hu.mul_right _

/-- Division by `x - p` next to the substitution of `p` for `x`. -/
def substitutionSection : RowSection (substitution e p) (exclusionForm e p) :=
  RowSection.ofDvd (rename fun i => e (some i)).toLinearMap
    (by simp [exclusionForm])
    (IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (exclusionForm_ne_zero e p))
    (fun v => substitution_rename e p v) (exclusionForm_dvd e p)

lemma substitutionSection_lift (u : MvPolynomial ι' (MvPolynomial σ ℚ)) :
    (substitutionSection e p).lift u = rename (fun i => e (some i)) u := rfl

lemma quot_mul_eq (u v : MvPolynomial ι (MvPolynomial σ ℚ)) :
    (substitutionSection e p).quot (u * v) = (substitutionSection e p).quot u * v +
      rename (fun i => e (some i)) (substitution e p u) * (substitutionSection e p).quot v := by
  refine mul_left_cancel₀ (exclusionForm_ne_zero e p) ?_
  rw [mul_add, ← mul_assoc, mul_left_comm _ (rename _ _), (substitutionSection e p).mul_quot,
    (substitutionSection e p).mul_quot, (substitutionSection e p).mul_quot,
    substitutionSection_lift, substitutionSection_lift, substitutionSection_lift, map_mul, map_mul]
  ring

lemma quot_one : (substitutionSection e p).quot 1 = 0 := by
  refine mul_left_cancel₀ (exclusionForm_ne_zero e p) ?_
  rw [(substitutionSection e p).mul_quot, substitutionSection_lift, map_one, map_one, sub_self,
    mul_zero]

/-- A monomial has twice its total exponent as degree. -/
lemma hasTotalDegree_monomial_one (a : κ →₀ ℕ) :
    HasTotalDegree (monomial a (1 : MvPolynomial σ ℚ)) (2 * (a.degree : ℤ)) := fun c b h => by
  classical
  rw [coeff_monomial] at h
  split at h
  · next hac =>
    rw [coeff_one] at h
    split at h
    · next hb => simp [← hac, ← hb]
    · exact absurd rfl h
  · exact absurd (coeff_zero b) h

variable {e p}

lemma hasTotalDegree_rename_some {u : MvPolynomial ι' (MvPolynomial σ ℚ)} {d : ℤ}
    (hu : HasTotalDegree u d) : HasTotalDegree (rename (fun i => e (some i)) u) d :=
  hu.map_algHom _ fun i => by rw [rename_X]; exact hasTotalDegree_X _

lemma hasTotalDegree_substitution (hp : HasTotalDegree p 2)
    {u : MvPolynomial ι (MvPolynomial σ ℚ)} {d : ℤ} (hu : HasTotalDegree u d) :
    HasTotalDegree (substitution e p u) d :=
  hu.map_algHom _ fun i => by
    obtain ⟨j, rfl⟩ := e.surjective i
    cases j with
    | none => rwa [substitution_X_none]
    | some j => rw [substitution_X_some]; exact hasTotalDegree_X j

lemma hasTotalDegree_quot (hp : HasTotalDegree p 2) {u : MvPolynomial ι (MvPolynomial σ ℚ)}
    {d : ℤ} (hu : HasTotalDegree u d) :
    HasTotalDegree ((substitutionSection e p).quot u) (d - 2) := by
  set s := substitutionSection e p
  refine (hu.map_linearMap s.quot (k := -2) fun a => ?_).congr (by ring)
  induction a using Finsupp.induction_linear with
  | zero => simp [s, quot_one, hasTotalDegree_zero]
  | add a b ha hb =>
    rw [← one_mul (1 : MvPolynomial σ ℚ), ← monomial_mul, quot_mul_eq, map_add, Nat.cast_add]
    refine ((ha.mul (hasTotalDegree_monomial_one b)).congr (by ring)).add
        (((hasTotalDegree_rename_some
      (hasTotalDegree_substitution hp (hasTotalDegree_monomial_one a))).mul hb).congr (by ring))
  | single i c =>
    induction c with
    | zero => simp [s, quot_one, hasTotalDegree_zero]
    | succ c ih =>
      have hX : HasTotalDegree (s.quot (X i)) 0 := by
        have h := s.mul_quot (X i)
        obtain ⟨j, rfl⟩ := e.surjective i
        cases j with
        | none =>
          have h1 : s.quot (X (e none)) = 1 := by
            refine mul_left_cancel₀ (exclusionForm_ne_zero e p) (h.trans ?_)
            rw [substitutionSection_lift, substitution_X_none, mul_one, exclusionForm]
          rw [h1]
          exact hasTotalDegree_one
        | some j =>
          have h1 : s.quot (X (e (some j))) = 0 := by
            refine mul_left_cancel₀ (exclusionForm_ne_zero e p) (h.trans ?_)
            rw [substitutionSection_lift, substitution_X_some, rename_X, sub_self, mul_zero]
          rw [h1]
          exact hasTotalDegree_zero _
      rw [Finsupp.single_add, ← one_mul (1 : MvPolynomial σ ℚ), ← monomial_mul,
        show monomial (Finsupp.single i 1) (1 : MvPolynomial σ ℚ) = X i from rfl, quot_mul_eq,
        map_add, Finsupp.degree_single, Finsupp.degree_single, Nat.cast_add, Nat.cast_one]
      refine ((ih.mul (hasTotalDegree_X i)).congr ?_).add
        (((hasTotalDegree_rename_some (hasTotalDegree_substitution hp
          (hasTotalDegree_monomial_one (Finsupp.single i c)))).mul hX).congr ?_) <;>
      simp only [Finsupp.degree_single] <;> ring

/-- A map between Koszul modules, linear over the external variables, is homogeneous if its
values at the monomials are. -/
lemma isHomogeneousMap_koszulModule {m m' : ℕ} {deg : Finset (Fin m) → ℤ}
    {deg' : Finset (Fin m') → ℤ} {k : ℤ} {q : ZMod 2}
    (f : (Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ)) →ₗ[MvPolynomial σ ℚ]
      (Finset (Fin m') → MvPolynomial κ (MvPolynomial σ ℚ)))
    (hp : ∀ S a T, f (Pi.single S (monomial a 1)) T ≠ 0 → (T.card : ZMod 2) = S.card + q)
    (hd : ∀ S a T, f (Pi.single S (monomial a 1)) T ≠ 0 →
      HasTotalDegree (f (Pi.single S (monomial a 1)) T)
        (deg S + 2 * (a.degree : ℤ) + k - deg' T)) :
    GradedFreeModule.IsHomogeneousMap (M := koszulModule ι σ deg) (N := koszulModule κ σ deg')
      f k q := by
  classical
  rintro ⟨S, a⟩ ⟨T, c⟩ m h
  change ((Pi.basis fun _ => basisMonomials κ (MvPolynomial σ ℚ)).repr
    (f ((Pi.basis fun _ => basisMonomials ι (MvPolynomial σ ℚ)) ⟨S, a⟩)) ⟨T, c⟩).coeff m ≠ 0 at h
  rw [Pi.basis_repr, Pi.basis_apply, coe_basisMonomials] at h
  change ((f (Pi.single S (monomial a 1)) T).coeff c).coeff m ≠ 0 at h
  have h0 : f (Pi.single S (monomial a 1)) T ≠ 0 := fun h0 => h (by rw [h0, coeff_zero, coeff_zero])
  refine ⟨hp S a T h0, ?_⟩
  have h' := hd S a T h0 c m h
  show 2 * (m.degree : ℤ) + (deg' T + 2 * (c.degree : ℤ)) = deg S + 2 * (a.degree : ℤ) + k
  omega

/-- Differences of homogeneous maps are homogeneous. -/
lemma isHomogeneousMap_sub {M N : GradedFreeModule σ}
    {f g : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier} {k : ℤ} {q : ZMod 2}
    (hf : GradedFreeModule.IsHomogeneousMap f k q) (hg : GradedFreeModule.IsHomogeneousMap g k q) :
    GradedFreeModule.IsHomogeneousMap (f - g) k q := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

section Maps

variable {m : ℕ} {a b : Fin (m + 1) → MvPolynomial ι (MvPolynomial σ ℚ)} {r : Fin (m + 1)}
  {shift : Fin (m + 1) → ℤ} {offset : ℤ} (hb : b r = exclusionForm e p ∨ b r = -exclusionForm e p)

/-- The section at the row `r`. -/
abbrev exclusionSection : RowSection (substitution e p) (b r) where
  lift := (substitutionSection e p).lift
  quot :=
    open Classical in if b r = exclusionForm e p then (substitutionSection e p).quot
    else -(substitutionSection e p).quot
  map_eq_zero := by rcases hb with h | h <;> simp [h, (substitutionSection e p).map_eq_zero]
  map_lift := (substitutionSection e p).map_lift
  mul_quot u := by
    split
    · next h => rw [h]; exact (substitutionSection e p).mul_quot u
    · next h => rw [hb.resolve_left h]; exact (substitutionSection e p).neg.mul_quot u
  quot_mul u := by
    split
    · next h => rw [h]; exact (substitutionSection e p).quot_mul u
    · next h => rw [hb.resolve_left h]; exact (substitutionSection e p).neg.quot_mul u

lemma exclusionSection_lift (u : MvPolynomial ι' (MvPolynomial σ ℚ)) :
    (exclusionSection hb).lift u = rename (fun i => e (some i)) u := rfl

lemma hasTotalDegree_exclusionSection_quot (hp : HasTotalDegree p 2)
    {u : MvPolynomial ι (MvPolynomial σ ℚ)} {d : ℤ} (hu : HasTotalDegree u d) :
    HasTotalDegree ((exclusionSection hb).quot u) (d - 2) := by
  classical
  show HasTotalDegree ((if b r = exclusionForm e p then (substitutionSection e p).quot
    else -(substitutionSection e p).quot) u) (d - 2)
  split
  · exact hasTotalDegree_quot hp hu
  · exact (hasTotalDegree_quot hp hu).neg

lemma sum_withoutRow {S : Finset (Fin (m + 1))} (h : r ∉ S) :
    ∑ i ∈ withoutRow r S, shift (r.succAbove i) = ∑ i ∈ S, shift i := by
  conv_rhs => rw [← withRow_withoutRow h, withRow, Finset.sum_map]
  rfl

lemma rowProjection_isHomogeneousMap (hp : HasTotalDegree p 2) :
    GradedFreeModule.IsHomogeneousMap
      (M := koszulModule ι σ fun S => offset + ∑ i ∈ S, shift i)
      (N := koszulModule ι' σ fun S => offset + ∑ i ∈ S, shift (r.succAbove i))
      (rowProjection (substitution e p) r) 0 0 := by
  classical
  refine isHomogeneousMap_koszulModule _ (fun S c T h => ?_) fun S c T h => ?_
  all_goals
    simp only [rowProjection, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      AlgHom.toLinearMap_apply] at h ⊢
    by_cases hS : withRow r T = S
    swap
    · exact absurd (by simp [Pi.single_eq_of_ne hS]) h
    subst hS
  · rw [card_withRow, add_zero]
  · rw [Pi.single_eq_same]
    refine (hasTotalDegree_substitution hp (hasTotalDegree_monomial_one c)).congr ?_
    rw [withRow, Finset.sum_map]
    simp only [Fin.succAboveEmb_apply]
    ring

lemma rowLift_isHomogeneousMap :
    GradedFreeModule.IsHomogeneousMap
      (M := koszulModule ι' σ fun S => offset + ∑ i ∈ S, shift (r.succAbove i))
      (N := koszulModule ι σ fun S => offset + ∑ i ∈ S, shift i)
      (exclusionSection hb).rowLift 0 0 := by
  classical
  refine isHomogeneousMap_koszulModule _ (fun S c T h => ?_) fun S c T h => ?_
  all_goals
    by_cases hT : r ∈ T
    · exact absurd (RowSection.rowLift_apply_of_mem _ _ hT) h
    rw [RowSection.rowLift_apply_of_notMem _ _ hT, exclusionSection_lift] at h
    by_cases hS : withoutRow r T = S
    swap
    · exact absurd (by simp [Pi.single_eq_of_ne hS]) h
    subst hS
  · conv_lhs => rw [← withRow_withoutRow hT, card_withRow]
    rw [add_zero]
  · rw [RowSection.rowLift_apply_of_notMem _ _ hT, exclusionSection_lift, Pi.single_eq_same,
      rename_monomial]
    refine (hasTotalDegree_monomial_one _).congr ?_
    rw [sum_withoutRow hT, Finsupp.degree_mapDomain]
    ring

lemma rowHomotopy_isHomogeneousMap {n : ℕ} (hp : HasTotalDegree p 2)
    (hs : shift r = 1 - (n : ℤ)) :
    GradedFreeModule.IsHomogeneousMap
      (M := koszulModule ι σ fun S => offset + ∑ i ∈ S, shift i)
      (N := koszulModule ι σ fun S => offset + ∑ i ∈ S, shift i)
      (exclusionSection hb).rowHomotopy (-(n + 1)) 1 := by
  classical
  refine isHomogeneousMap_koszulModule _ (fun S c T h => ?_) fun S c T h => ?_
  all_goals
    by_cases hT : r ∈ T
    swap
    · exact absurd (RowSection.rowHomotopy_apply_of_notMem _ _ hT) h
    rw [RowSection.rowHomotopy_apply_of_mem _ _ hT] at h
    by_cases hS : T.erase r = S
    swap
    · exact absurd (by simp [Pi.single_eq_of_ne hS]) h
    subst hS
  · rw [← Finset.card_erase_add_one hT, Nat.cast_add, Nat.cast_one]
  · rw [RowSection.rowHomotopy_apply_of_mem _ _ hT, Pi.single_eq_same]
    refine ((hasTotalDegree_koszulSign T r).mul (hasTotalDegree_exclusionSection_quot hb hp
      (hasTotalDegree_monomial_one c))).congr ?_
    rw [← Finset.sum_erase_add _ _ hT, hs]
    ring

end Maps

variable {n : ℕ} {w : MvPolynomial σ ℚ} {m : ℕ}
  {a b : Fin (m + 1) → MvPolynomial ι (MvPolynomial σ ℚ)} {shift : Fin (m + 1) → ℤ} {offset : ℤ}
  {r : Fin (m + 1)} (hb : b r = exclusionForm e p ∨ b r = -exclusionForm e p)
      (hp : HasTotalDegree p 2)
  (hs : shift r = 1 - (n : ℤ)) (hw : ∑ i, a i * b i = C w)
  (ha : ∀ i, HasTotalDegree (a i) (n + 1 - shift i))
  (hb' : ∀ i, HasTotalDegree (b i) (n + 1 + shift i))

include hb hw in
lemma sum_rowRest : ∑ i, rowRest (substitution e p) r a i * rowRest (substitution e p) r b i =
    C w := by
  have h := congrArg (substitution e p) hw
  rw [map_sum, Fin.sum_univ_succAbove _ r, map_mul, (exclusionSection hb).map_eq_zero] at h
  simpa [rowRest, substitution, exclusionForm, aeval_rename, Function.comp_def,
    aeval_X_left_apply] using h

/-- The factorization of the rows other than `r` with `p` substituted for the excluded
variable. -/
def excludedFactorization : MatrixFactorization n w :=
  koszulFactorization (rowRest (substitution e p) r a) (rowRest (substitution e p) r b)
    (fun i => shift (r.succAbove i)) offset (sum_rowRest hb hw)
    (fun i => hasTotalDegree_substitution hp (ha (r.succAbove i)))
    (fun i => hasTotalDegree_substitution hp (hb' (r.succAbove i)))

/-- The projection of a Koszul factorization to the one with the variable excluded. -/
def exclusionHom : koszulFactorization a b shift offset hw ha hb' ⟶
    excludedFactorization (r := r) (offset := offset) hb hp hw ha hb' :=
  ⟨rowProjection (substitution e p) r, rowProjection_isHomogeneousMap hp,
    LinearMap.ext fun v =>
      (rowProjection_koszulDifferential (exclusionSection hb).map_eq_zero v).symm⟩

/-- The inclusion of the factorization with the variable excluded. -/
def exclusionInv : excludedFactorization (r := r) (offset := offset) hb hp hw ha hb' ⟶
    koszulFactorization a b shift offset hw ha hb' :=
  ⟨(exclusionSection hb).rowInclusion a, by
    have hL := rowLift_isHomogeneousMap (shift := shift) (offset := offset) hb
    have hh := (hL.comp (koszulFactorization a b shift offset hw ha hb').differential_isHomogeneous
      ).comp (rowHomotopy_isHomogeneousMap (offset := offset) hb hp hs)
    rw [show ((0 : ℤ) + (n + 1) + -(n + 1)) = 0 by ring,
      show ((0 : ZMod 2) + 1 + 1) = 0 by decide] at hh
    exact isHomogeneousMap_sub hL hh,
    LinearMap.ext fun v => (exclusionSection hb).rowInclusion_koszulDifferential w hw v⟩

lemma exclusionInv_comp_exclusionHom :
    exclusionInv hb hp hs hw ha hb' (offset := offset) ≫ exclusionHom hb hp hw ha hb' = 𝟙 _ :=
  MatrixFactorization.hom_ext <| LinearMap.ext fun v =>
    (exclusionSection hb).rowProjection_rowInclusion v

lemma homotopic_exclusionHom_comp_exclusionInv :
    MatrixFactorization.homotopic n w
      (exclusionHom hb hp hw ha hb' ≫ exclusionInv hb hp hs hw ha hb'
          (offset := offset)) (𝟙 _) := by
  refine ⟨-(exclusionSection hb).rowHomotopy,
    (rowHomotopy_isHomogeneousMap hb hp hs).neg,
    LinearMap.ext fun (v : Finset (Fin (m + 1)) → MvPolynomial ι (MvPolynomial σ ℚ)) => ?_⟩
  have h := (exclusionSection hb).id_sub_rowInclusion_rowProjection (a := a) v
  show (exclusionSection hb).rowInclusion a (rowProjection (substitution e p) r v) - v =
    koszulDifferential a b (-(exclusionSection hb).rowHomotopy v) +
      -(exclusionSection hb).rowHomotopy (koszulDifferential a b v)
  rw [map_neg, ← neg_add, ← h, neg_sub]

/-- Exclusion of a variable is an isomorphism up to homotopy. -/
def exclusionIso :
    (CategoryTheory.Quotient.functor (MatrixFactorization.homotopic n w)).obj
        (koszulFactorization a b shift offset hw ha hb') ≅
      (CategoryTheory.Quotient.functor _).obj
        (excludedFactorization (r := r) (offset := offset) hb hp hw ha hb') where
  hom := (CategoryTheory.Quotient.functor _).map (exclusionHom hb hp hw ha hb')
  inv := (CategoryTheory.Quotient.functor _).map (exclusionInv hb hp hs hw ha hb')
  hom_inv_id := by
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact CategoryTheory.Quotient.sound _
      (homotopic_exclusionHom_comp_exclusionInv hb hp hs hw ha hb')
  inv_hom_id := by
    rw [← Functor.map_comp, exclusionInv_comp_exclusionHom hb hp hs hw ha hb',
      CategoryTheory.Functor.map_id]

end Canon.LinkHomology.KhovanovRozansky
