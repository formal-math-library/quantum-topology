import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.EquivariantTensor
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Order

/-!
# Variables with given derivatives

Let a Lie ring `L` act on a ring `S`, and let `c j` be one-cocycles on `L` with values in `S`.
Then `L` acts on the polynomials in variables `t j` with coefficients in an equivariant `S`-module
`N`, such that `x` in `L` takes `t j` to `c j x`.  The partial derivatives commute with this action.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Fibres.PolynomialExtension`: the module of polynomials.
* `SatakeTheory.CoarseFunctor.Fibres.PolynomialExtension.lie_monomial`: the action.
* `SatakeTheory.CoarseFunctor.Fibres.PolynomialExtension.deriv_lie`: derivatives are horizontal.
* `SatakeTheory.CoarseFunctor.Fibres.PolynomialExtension.deriv_eq_zero_iff`: polynomials with
  derivatives zero are constant.
-/

open ClassicalLanglands

noncomputable section

namespace SatakeTheory.CoarseFunctor.Fibres

section Cocycles

variable (A L S : Type*) [CommRing A] [LieRing L] [Module A L] [AddCommGroup S] [Module A S]
  [LieRingModule L S]

/-- The linear maps `c` from a Lie ring to a module over it with `c [x, y] = x c(y) - y c(x)`. -/
def oneCocycles : AddSubgroup (L →ₗ[A] S) where
  carrier := {c | ∀ x y, c ⁅x, y⁆ = ⁅x, c y⁆ - ⁅y, c x⁆}
  zero_mem' := by simp
  add_mem' {c c'} h h' x y := by
    simp only [LinearMap.add_apply, lie_add, h x y, h' x y]
    abel
  neg_mem' {c} h x y := by
    simp only [LinearMap.neg_apply, lie_neg, h x y]
    abel

end Cocycles

variable {A L S : Type*} [CommRing A] [LieRing L] [Module A L] [CommRing S] [Module A S]
  [LieRingModule L S]

/-- Polynomials with coefficients in `N` in variables whose derivatives are the cocycles `c`. -/
def PolynomialExtension {ι : Type*} (_c : ι → oneCocycles A L S) (N : Type*) [Zero N] : Type _ :=
  (ι →₀ ℕ) →₀ N

namespace PolynomialExtension

open Finsupp (single)

variable {ι : Type*} (c : ι → oneCocycles A L S) {N N' : Type*} [AddCommGroup N] [AddCommGroup N']

instance : AddCommGroup (PolynomialExtension c N) :=
  inferInstanceAs (AddCommGroup ((ι →₀ ℕ) →₀ N))

instance {R : Type*} [Semiring R] [Module R N] : Module R (PolynomialExtension c N) :=
  inferInstanceAs (Module R ((ι →₀ ℕ) →₀ N))

/-- Multiples of a monomial. -/
def monomial (m : ι →₀ ℕ) : N →+ PolynomialExtension c N :=
  Finsupp.singleAddHom m

variable {c}

theorem smul_monomial {R : Type*} [Semiring R] [Module R N] (r : R) (m : ι →₀ ℕ) (n : N) :
    r • monomial c m n = monomial c m (r • n) :=
  Finsupp.smul_single r m n

/-- The coefficient of a monomial. -/
def coeff (m : ι →₀ ℕ) : PolynomialExtension c N →+ N :=
  Finsupp.applyAddHom m

@[simp]
theorem coeff_smul {R : Type*} [Semiring R] [Module R N] (m : ι →₀ ℕ) (r : R)
    (p : PolynomialExtension c N) : coeff m (r • p) = r • coeff m p :=
  rfl

@[ext]
theorem ext {p q : PolynomialExtension c N} (h : ∀ m, coeff m p = coeff m q) : p = q :=
  Finsupp.ext h

theorem coeff_monomial [DecidableEq (ι →₀ ℕ)] (m m' : ι →₀ ℕ) (n : N) :
    coeff m' (monomial c m n) = if m = m' then n else 0 :=
  Finsupp.single_apply

@[ext high]
theorem addHom_ext {M : Type*} [AddZeroClass M] {f g : PolynomialExtension c N →+ M}
    (h : ∀ m, f.comp (monomial c m) = g.comp (monomial c m)) : f = g :=
  Finsupp.addHom_ext fun m n => DFunLike.congr_fun (h m) n

/-- Induction on the number of monomials. -/
theorem induction_on {P : PolynomialExtension c N → Prop} (p : PolynomialExtension c N)
    (hm : ∀ m n, P (monomial c m n)) (ha : ∀ p q, P p → P q → P (p + q)) : P p :=
  Finsupp.induction_linear p (map_zero (monomial c (N := N) 0) ▸ hm 0 0) ha hm

variable (c) in
/-- An additive map applied to the coefficients. -/
def map (f : N →+ N') : PolynomialExtension c N →+ PolynomialExtension c N' :=
  Finsupp.mapRange.addMonoidHom f

@[simp]
theorem coeff_map (f : N →+ N') (m : ι →₀ ℕ) (p : PolynomialExtension c N) :
    coeff m (map c f p) = f (coeff m p) :=
  rfl

theorem map_monomial (f : N →+ N') (m : ι →₀ ℕ) (n : N) :
    map c f (monomial c m n) = monomial c m (f n) :=
  Finsupp.mapRange_single (hf := map_zero f)

variable (c N) in
/-- The partial derivatives. -/
def deriv (j : ι) : PolynomialExtension c N →+ PolynomialExtension c N :=
  Finsupp.liftAddHom fun m => m j • monomial c (m - single j 1)

theorem deriv_monomial (j : ι) (m : ι →₀ ℕ) (n : N) :
    deriv c N j (monomial c m n) = m j • monomial c (m - single j 1) n :=
  Finsupp.liftAddHom_apply_single _ m n

@[simp]
theorem coeff_deriv (j : ι) (m : ι →₀ ℕ) (p : PolynomialExtension c N) :
    coeff m (deriv c N j p) = (m j + 1) • coeff (m + single j 1) p := by
  classical
  suffices h : (coeff m).comp (deriv c N j) = (m j + 1) • coeff (m + single j 1) from
    DFunLike.congr_fun h p
  ext m' n
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, deriv_monomial, AddMonoidHom.comp_apply,
    AddMonoidHom.smul_apply, map_nsmul, coeff_monomial, coeff_monomial]
  split_ifs with h h' h'
  · rw [h', Finsupp.add_apply, Finsupp.single_eq_same]
  · have : m' j = 0 := by
      by_contra h₀
      refine h' ?_
      rw [← h, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h₀))]
    rw [this, zero_smul, smul_zero]
  · exact absurd (by rw [h', add_tsub_cancel_right]) h
  · rw [smul_zero, smul_zero]

theorem deriv_comm (i j : ι) (p : PolynomialExtension c N) :
    deriv c N i (deriv c N j p) = deriv c N j (deriv c N i p) := by
  classical
  ext m
  simp only [coeff_deriv, smul_smul, Finsupp.add_apply, Finsupp.single_apply]
  rw [add_right_comm m]
  congr 1
  split_ifs with h h' h'
  · rw [h]
  · exact absurd h.symm h'
  · exact absurd h'.symm h
  · ring

theorem deriv_smul {R : Type*} [Semiring R] [Module R N] (r : R) (j : ι)
    (p : PolynomialExtension c N) : deriv c N j (r • p) = r • deriv c N j p := by
  ext m
  rw [coeff_deriv, coeff_smul, coeff_smul, coeff_deriv, smul_comm]

theorem map_deriv (f : N →+ N') (j : ι) (p : PolynomialExtension c N) :
    map c f (deriv c N j p) = deriv c N' j (map c f p) := by
  ext m
  rw [coeff_map, coeff_deriv, coeff_deriv, coeff_map, map_nsmul]

/-- Polynomials whose derivatives are zero are constant. -/
theorem deriv_eq_zero_iff [IsAddTorsionFree N] {p : PolynomialExtension c N} :
    (∀ j, deriv c N j p = 0) ↔ monomial c 0 (coeff 0 p) = p := by
  classical
  refine ⟨fun h => ext fun m => ?_, fun h j => ?_⟩
  · rw [coeff_monomial]
    split_ifs with hm
    · rw [hm]
    · obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
        by_contra! h₀
        exact hm (Finsupp.ext h₀).symm
      have := congrArg (coeff (m - single j 1)) (h j)
      rw [coeff_deriv, map_zero, tsub_add_cancel_of_le (Finsupp.single_le_iff.2
        (Nat.one_le_iff_ne_zero.2 hj))] at this
      exact ((nsmul_eq_zero_iff_right (Nat.succ_ne_zero _)).1 this).symm
  · rw [← h, deriv_monomial, Finsupp.coe_zero, Pi.zero_apply, zero_smul]

/-- Polynomials in one variable have a degree. -/
theorem exists_coeff_single_eq_zero {c : Unit → oneCocycles A L S} (p : PolynomialExtension c N) :
    ∃ n : ℕ, ∀ i > n, coeff (single () i) p = 0 := by
  classical
  induction p using induction_on with
  | hm m n =>
    refine ⟨m (), fun i hi => ?_⟩
    rw [coeff_monomial, if_neg]
    rintro rfl
    simp at hi
  | ha p q hp hq =>
    obtain ⟨n, hp⟩ := hp
    obtain ⟨n', hq⟩ := hq
    exact ⟨max n n', fun i hi => by
      rw [map_add, hp i (by omega), hq i (by omega), add_zero]⟩

section Lie

variable [Fintype ι] [Module S N] [LieRingModule L N] [Module S N'] [LieRingModule L N']

omit [Fintype ι] [Module S N] in
variable (N) in
/-- The action of an element of a Lie ring on a module. -/
def lieAddHom (x : L) : N →+ N :=
  AddMonoidHom.mk' (fun n => ⁅x, n⁆) (lie_add x)

instance : Bracket L (PolynomialExtension c N) where
  bracket x p := map c (lieAddHom N x) p + ∑ j, (c j).1 x • deriv c N j p

theorem lie_def (x : L) (p : PolynomialExtension c N) :
    ⁅x, p⁆ = map c (lieAddHom N x) p + ∑ j, (c j).1 x • deriv c N j p :=
  rfl

/-- **The action on monomials.** -/
theorem lie_monomial (x : L) (m : ι →₀ ℕ) (n : N) :
    ⁅x, monomial c m n⁆ =
      monomial c m ⁅x, n⁆ + ∑ j, m j • monomial c (m - single j 1) ((c j).1 x • n) := by
  rw [lie_def, map_monomial]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [deriv_monomial, smul_comm, smul_monomial]

theorem coeff_lie (x : L) (m : ι →₀ ℕ) (p : PolynomialExtension c N) :
    coeff m ⁅x, p⁆ = ⁅x, coeff m p⁆ + ∑ j, (m j + 1) • (c j).1 x • coeff (m + single j 1) p := by
  rw [lie_def, map_add, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [coeff_smul, coeff_deriv, smul_comm]

/-- Constants with their action. -/
theorem lie_monomial_zero (x : L) (n : N) : ⁅x, monomial c 0 n⁆ = monomial c 0 ⁅x, n⁆ := by
  simp [lie_monomial]

/-- **Derivatives commute with the action.** -/
theorem deriv_lie (j : ι) (x : L) (p : PolynomialExtension c N) :
    deriv c N j ⁅x, p⁆ = ⁅x, deriv c N j p⁆ := by
  simp only [lie_def, map_add, map_sum, map_deriv, deriv_smul, deriv_comm]

/-- Horizontal maps of the coefficients are horizontal. -/
theorem map_lie {f : N →+ N'} (hf : ∀ (x : L) n, f ⁅x, n⁆ = ⁅x, f n⁆)
    (hs : ∀ (s : S) n, f (s • n) = s • f n) (x : L) (p : PolynomialExtension c N) :
    map c f ⁅x, p⁆ = ⁅x, map c f p⁆ := by
  ext m
  simp only [coeff_map, coeff_lie, map_add, map_sum, map_nsmul, hf, hs]

variable [IsEquivariantModule S L N]

omit [Fintype ι] in
theorem map_lieAddHom_smul (x : L) (s : S) (p : PolynomialExtension c N) :
    map c (lieAddHom N x) (s • p) = ⁅x, s⁆ • p + s • map c (lieAddHom N x) p :=
  ext fun m => IsEquivariantModule.lie_smul x s (coeff m p)

theorem lie_lie_eq (x y : L) (p : PolynomialExtension c N) :
    ⁅x, ⁅y, p⁆⁆ = map c (lieAddHom N x) (map c (lieAddHom N y) p) +
      ∑ j, ⁅x, (c j).1 y⁆ • deriv c N j p +
        (∑ j, (c j).1 y • deriv c N j (map c (lieAddHom N x) p) +
          ∑ j, (c j).1 x • deriv c N j (map c (lieAddHom N y) p)) +
            ∑ i, ∑ j, ((c i).1 x * (c j).1 y) • deriv c N i (deriv c N j p) := by
  rw [lie_def x, lie_def y]
  simp only [map_add, map_sum, map_lieAddHom_smul, map_deriv, deriv_smul, smul_add,
    Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  abel

instance : LieRingModule L (PolynomialExtension c N) where
  add_lie x y p := ext fun m => by
    simp only [coeff_lie, map_add, add_lie, add_smul, smul_add, Finset.sum_add_distrib]
    abel
  lie_add x p q := ext fun m => by
    simp only [coeff_lie, map_add, lie_add, smul_add, Finset.sum_add_distrib]
    abel
  leibniz_lie x y p := by
    have h₁ : map c (lieAddHom N ⁅x, y⁆) p = map c (lieAddHom N x) (map c (lieAddHom N y) p) -
        map c (lieAddHom N y) (map c (lieAddHom N x) p) := ext fun m => lie_lie x y (coeff m p)
    have h₂ : ∑ i, ∑ j, ((c i).1 y * (c j).1 x) • deriv c N i (deriv c N j p) =
        ∑ i, ∑ j, ((c i).1 x * (c j).1 y) • deriv c N i (deriv c N j p) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [deriv_comm, mul_comm]
    rw [lie_lie_eq, lie_lie_eq, lie_def ⁅x, y⁆, h₁, h₂]
    simp only [(c _).2 x y, sub_smul, Finset.sum_sub_distrib]
    abel

end Lie

section Base

variable {A L S : Type*} [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [CommRing S] [Algebra A S] [LieRingModule L S] {ι : Type*} [Fintype ι]
  {c : ι → oneCocycles A L S} {N : Type*} [AddCommGroup N] [Module S N] [LieRingModule L N]
  [IsEquivariantModule S L N] [Module A N] [IsScalarTower A S N] [IsFlatConnection A L N]

/-- **Polynomials with coefficients in a flat connection are a flat connection.** -/
instance : IsFlatConnection A L (PolynomialExtension c N) where
  smul_lie a x p := ext fun m => by
    simp only [coeff_lie, coeff_smul, IsFlatConnection.smul_lie, map_smul, smul_add,
      Finset.smul_sum, smul_assoc, smul_comm a]
  lie_smul x a p := ext fun m => by
    simp only [coeff_lie, coeff_smul, map_add, IsFlatConnection.lie_smul, smul_add,
      Finset.smul_sum, smul_comm a, add_assoc]

end Base

end PolynomialExtension

end SatakeTheory.CoarseFunctor.Fibres
