/-
Signed counts on an admissible multi-diagram with one basepoint.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.ChainLaws
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.Proofs.TorsionSettings

/-!
# Signed counts on an admissible multi-diagram

On an admissible multi-diagram with one basepoint all closed sets of common points have the
antichains of domains that the laws of signed counts need.  So lawful signs make them complexes with
products, and a cycle in the second corner gives a map of complexes.

## Main results

* `RefinedNotions.SignedNaturality.isProductSetting_hat`: the antichains.
* `RefinedNotions.SignedNaturality.SignRule.IsLawful.differential_product_right`: cycles in the second
  corner.
-/

open Set HeegaardFloer FloerAnalysis
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l o : Fin N}

/-- Discs of an admissible multi-diagram. -/
theorem isDiscSetting_hat (hD : D.IsAdmissible) {hij : i ≠ j} {S : Set (D.Generator i j)}
    (hS : IsClassClosed (D.pair i j hij) S) : IsDiscSetting (D.pair i j hij) .hat S where
  closed := hS
  antichain := FlavourLevels.hasDomainAntichain_of_isAdmissible (hD.pair hij) _
  strong h := absurd (show (-1 : ℤ) = 0 from h) (by norm_num)

/-- **Triangles of an admissible multi-diagram.** -/
theorem isProductSetting_hat (hk : D.k = 1) (hD : D.IsAdmissible) {hij : i ≠ j} {hjl : j ≠ l}
    {hil : i ≠ l} {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator j l)}
    {S₃ : Set (D.Generator i l)} (h₁ : IsClassClosed (D.pair i j hij) S₁)
    (h₂ : IsClassClosed (D.pair j l hjl) S₂) (h₃ : IsClassClosed (D.pair i l hil) S₃) :
    IsProductSetting D m .hat .hat .hat S₁ S₂ S₃ where
  ne := ⟨hij, hjl, hil⟩
  one := hk
  fst := isDiscSetting_hat hD h₁
  snd := isDiscSetting_hat hD h₂
  top := isDiscSetting_hat hD h₃
  triangles x _ y _ v _ := hasTriangleAntichain_of_isAdmissible hD hij hjl hil x y v
  finite h := absurd (show (-1 : ℤ) = 0 from h) (by norm_num)

namespace SignRule

variable {σ : SignRule D.Surface D.d} {J : Fin N → Fin N → D.PathOn} {S₁ : Set (D.Generator i j)}
  {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)} {K : D.FamilyOn}

/-- The coordinates after the sign change. -/
theorem involution_apply (t : S₁ →₀ ℤ) (y : S₁) :
    σ.involution S₁ t y = t y * (-1) ^ (σ.parity _ _ y.1).val := by
  classical
  induction t using Finsupp.induction_linear with
  | zero => simp
  | add t t' ht ht' => rw [map_add, Finsupp.add_apply, ht, ht', Finsupp.add_apply, add_mul]
  | single x r =>
    rw [involution_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · rw [zero_mul]

/-- The sign change is an involution. -/
theorem involution_involution (s : S₁ →₀ ℤ) : σ.involution S₁ (σ.involution S₁ s) = s := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, hs, ht]
  | single x r =>
    rw [involution_single, involution_single, mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩,
      mul_one]

/-- So are its powers. -/
theorem involution_pow_involution_pow (n : ℕ) (s : S₁ →₀ ℤ) :
    (σ.involution S₁ ^ n) ((σ.involution S₁ ^ n) s) = s := by
  have h : σ.involution S₁ ^ 2 = 1 := LinearMap.ext fun s => by
    rw [pow_two, Module.End.mul_apply, involution_involution, Module.End.one_apply]
  rw [← Module.End.mul_apply, ← pow_add, ← two_mul, pow_mul, h, one_pow, Module.End.one_apply]

namespace IsLawful

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D} (hσ : σ.IsLawful m)
include hσ

/-- The differential and the sign change anticommute. -/
theorem differential_involution {hij : i ≠ j} (hP : Δ.IsRegularPath 3 i j hij (J i j))
    (s : S₁ →₀ ℤ) : σ.differential m (J i j) S₁ (σ.involution S₁ s) =
      -σ.involution S₁ (σ.differential m (J i j) S₁ s) := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht, neg_add]
  | single x r =>
    refine Finsupp.ext fun y => ?_
    rw [involution_single, differential, matrixMap_single_apply, Finsupp.neg_apply,
      involution_apply, matrixMap_single_apply]
    by_cases h : σ.discs m (J i j) x.1 y.1 = 0
    · rw [h]
      simp
    · rw [hσ.parity_disc hP h, neg_one_pow_val_add, show (1 : ZMod 2).val = 1 from rfl, pow_one]
      ring

/-- The powers of the sign change. -/
theorem differential_involution_pow {hij : i ≠ j} (hP : Δ.IsRegularPath 3 i j hij (J i j)) (n : ℕ)
    (s : S₁ →₀ ℤ) : σ.differential m (J i j) S₁ ((σ.involution S₁ ^ n) s) =
      (-1 : ℤ) ^ n • (σ.involution S₁ ^ n) (σ.differential m (J i j) S₁ s) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih, hσ.differential_involution hP, map_neg, pow_succ,
      mul_neg_one, neg_smul, smul_neg, Module.End.mul_apply]

/-- **The sign change of a product.** -/
theorem involution_product (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hK : Δ.IsRegularFamily 3 J i j l K) (s : S₁ →₀ ℤ) (t : S₂ →₀ ℤ) :
    σ.involution S₃ (σ.product m K S₁ S₂ S₃ s t) = (-1 : ℤˣ) ^ D.d •
      σ.product m K S₁ S₂ S₃ (σ.involution S₁ s) (σ.involution S₂ t) := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs', smul_add]
  | single x r =>
  induction t using Finsupp.induction_linear with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht', smul_add]
  | single y q =>
    refine Finsupp.ext fun v => ?_
    rw [involution_apply, involution_single, involution_single, Finsupp.smul_apply, product,
      productMap_single, productMap_single, LinearMap.smul_apply, LinearMap.smul_apply,
      Finsupp.smul_apply, Finsupp.smul_apply, matrixMap_single_apply, matrixMap_single_apply]
    simp only [smul_eq_mul, Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    by_cases h : σ.triangles m K x.1 y.1 v.1 = 0
    · rw [h]
      simp
    · rw [hσ.parity_triangle hK h, neg_one_pow_val_add, neg_one_pow_val_add, ZMod.val_natCast,
        ← neg_one_pow_eq_pow_mod_two]
      ring

/-- The powers of the sign change. -/
theorem involution_pow_product (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hK : Δ.IsRegularFamily 3 J i j l K) (n : ℕ) (s : S₁ →₀ ℤ) (t : S₂ →₀ ℤ) :
    (σ.involution S₃ ^ n) (σ.product m K S₁ S₂ S₃ s t) = ((-1 : ℤˣ) ^ D.d) ^ n •
      σ.product m K S₁ S₂ S₃ ((σ.involution S₁ ^ n) s) ((σ.involution S₂ ^ n) t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, Units.smul_def, map_smul,
      hσ.involution_product hij hjl hil hK, ← Units.smul_def, smul_smul, ← pow_succ,
      pow_succ' (σ.involution S₁), pow_succ' (σ.involution S₂), Module.End.mul_apply,
      Module.End.mul_apply]

variable (hk : D.k = 1) (hD : D.IsAdmissible) {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
  (h₁ : Δ.IsRegularPath 3 i j hij (J i j)) (h₂ : Δ.IsRegularPath 3 j l hjl (J j l))
  (h₃ : Δ.IsRegularPath 3 i l hil (J i l)) (hK : Δ.IsRegularFamily 3 J i j l K)
  (hS₁ : IsClassClosed (D.pair i j hij) S₁) (hS₂ : IsClassClosed (D.pair j l hjl) S₂)
  (hS₃ : IsClassClosed (D.pair i l hil) S₃)
include hk hD h₁ h₂ h₃ hK hS₁ hS₂ hS₃

/-- **A cycle in the second corner** gives a map of complexes. -/
theorem differential_product_right (s : S₁ →₀ ℤ) {t : S₂ →₀ ℤ}
    (ht : σ.differential m (J j l) S₂ t = 0) :
    σ.differential m (J i l) S₃ (σ.product m K S₁ S₂ S₃ s t) =
      σ.product m K S₁ S₂ S₃ (σ.differential m (J i j) S₁ s) t := by
  rw [hσ.differential_product (isProductSetting_hat hk hD hS₁ hS₂ hS₃) h₁ h₂ h₃ hK, ht, map_zero,
    add_zero]

/-- **A cycle in the first corner** gives a map of complexes up to signs. -/
theorem differential_product_left {s : S₁ →₀ ℤ} (hs : σ.differential m (J i j) S₁ s = 0)
    (t : S₂ →₀ ℤ) : σ.differential m (J i l) S₃ (σ.product m K S₁ S₂ S₃ (σ.involution S₁ s) t) =
      σ.product m K S₁ S₂ S₃ s (σ.differential m (J j l) S₂ t) := by
  rw [hσ.differential_product (isProductSetting_hat hk hD hS₁ hS₂ hS₃) h₁ h₂ h₃ hK,
    hσ.differential_involution h₁, hs, involution_involution]
  simp

end IsLawful

end SignRule

end RefinedNotions.SignedNaturality
