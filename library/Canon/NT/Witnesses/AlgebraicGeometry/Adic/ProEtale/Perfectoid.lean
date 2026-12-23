import Canon.AlgebraicGeometry.Adic.ProEtale.Perfectoid
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Etale.StandardEtale

open Polynomial

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.Adic.ProEtale.Perfectoid

variable (p : ℕ) [Fact p.Prime]

/-- `A = ℚ_p[T^{±1}]`, the algebraic coordinate ring of the torus `𝕋¹` over `ℚ_p`. -/
abbrev TorusRing : Type := LaurentPolynomial ℚ_[p]

/-- `A⁺ = ℤ_p[T^{±1}]`. -/
abbrev TorusPlus : Type := LaurentPolynomial ℤ_[p]

instance torusAlgebra : Algebra (TorusPlus p) (TorusRing p) :=
  (AddMonoidAlgebra.mapRingHom ℤ (algebraMap ℤ_[p] ℚ_[p])).toAlgebra

/-- The coordinate `T ∈ A`. -/
abbrev coordT : TorusRing p := LaurentPolynomial.T 1

/-- `X^{p^n} - T ∈ A[X]`. -/
def rootPoly (n : ℕ) : (TorusRing p)[X] := X ^ p ^ n - C (coordT p)

theorem rootPoly_monic (n : ℕ) : (rootPoly p n).Monic :=
  monic_X_pow_sub_C _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

theorem natDegree_rootPoly (n : ℕ) : (rootPoly p n).natDegree = p ^ n :=
  natDegree_X_pow_sub_C

/-- `Rₙ = A[X]/(X^{p^n} - T) = ℚ_p[T^{±1/p^n}]`. -/
abbrev Level (n : ℕ) : Type := AdjoinRoot (rootPoly p n)

instance finite_level (n : ℕ) : Module.Finite (TorusRing p) (Level p n) :=
  (rootPoly_monic p n).finite_adjoinRoot

/-- `(X^{p^n} - T, 1)` is a standard étale pair: `p^n T` is a unit of `A`, and
`(X^{p^n} - T)' · X - p^n (X^{p^n} - T) = p^n T`. -/
def rootPair (n : ℕ) : StandardEtalePair (TorusRing p) where
  f := rootPoly p n
  monic_f := rootPoly_monic p n
  g := 1
  cond := by
    have hN : IsUnit ((p ^ n : ℕ) : TorusRing p) := by
      rw [← map_natCast (algebraMap ℚ_[p] (TorusRing p))]
      exact (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2
        (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))).map _
    obtain ⟨u, hu⟩ := hN.mul (LaurentPolynomial.isUnit_T 1)
    refine ⟨C (↑u⁻¹ : TorusRing p) * X, -C ((↑u⁻¹ : TorusRing p) * (p ^ n : ℕ)), 0, ?_⟩
    have hX : (X : (TorusRing p)[X]) ^ (p ^ n - 1) * X = X ^ p ^ n :=
      pow_sub_one_mul (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) _
    have hu' : C (↑u⁻¹ : TorusRing p) * C ((p ^ n : ℕ) * coordT p) = 1 := by
      rw [← C_mul, ← hu, Units.inv_mul, C_1]
    rw [C_mul, map_natCast] at hu'
    rw [rootPoly, derivative_sub, derivative_X_pow, derivative_C, sub_zero, pow_zero, C_mul,
      map_natCast]
    linear_combination (C (↑u⁻¹ : TorusRing p) * ((p ^ n : ℕ) : (TorusRing p)[X])) * hX + hu'

instance etale_level (n : ℕ) : Algebra.Etale (TorusRing p) (Level p n) := by
  have H : Submonoid.powers (AdjoinRoot.mk (rootPair p n).f (rootPair p n).g) ≤
      IsUnit.submonoid (AdjoinRoot (rootPair p n).f) :=
    Submonoid.powers_le.2 (by rw [show (rootPair p n).g = 1 from rfl, map_one]; exact isUnit_one)
  exact Algebra.Etale.of_equiv ((rootPair p n).equivAwayAdjoinRoot.trans
    ((IsLocalization.atUnits (AdjoinRoot (rootPair p n).f) _
      (S := Localization.Away (AdjoinRoot.mk (rootPair p n).f (rootPair p n).g))
      H).symm.restrictScalars (TorusRing p)))

/-- `root^{p^m} = T` in `Rₘ`. -/
theorem root_pow (m : ℕ) :
    AdjoinRoot.root (rootPoly p m) ^ p ^ m =
      algebraMap (TorusRing p) (Level p m) (coordT p) := by
  have h := AdjoinRoot.eval₂_root (rootPoly p m)
  rw [rootPoly, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
  exact h

/-- The transition map `Rₙ → Rₘ`, `X ↦ X^{p^{m-n}}` (`T^{1/p^n} ↦ (T^{1/p^m})^{p^{m-n}}`). -/
def trans (n m : ℕ) (h : n ≤ m) : Level p n →ₐ[TorusRing p] Level p m :=
  AdjoinRoot.liftAlgHom (rootPoly p n) (Algebra.ofId _ _)
    (AdjoinRoot.root (rootPoly p m) ^ p ^ (m - n)) (by
    rw [show rootPoly p n = X ^ p ^ n - C (coordT p) from rfl, eval₂_sub, eval₂_X_pow, eval₂_C,
      ← pow_mul, ← pow_add, Nat.sub_add_cancel h, root_pow]
    exact sub_self _)

theorem trans_root (n m : ℕ) (h : n ≤ m) :
    trans p n m h (AdjoinRoot.root (rootPoly p n)) =
      AdjoinRoot.root (rootPoly p m) ^ p ^ (m - n) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem trans_mk (n m : ℕ) (h : n ≤ m) (g : (TorusRing p)[X]) :
    trans p n m h (AdjoinRoot.mk _ g) = AdjoinRoot.mk _ (expand _ (p ^ (m - n)) g) := by
  rw [← AdjoinRoot.aeval_eq, ← AdjoinRoot.aeval_eq, expand_aeval, ← aeval_algHom_apply,
    trans_root]

theorem expand_rootPoly (n m : ℕ) (h : n ≤ m) :
    expand _ (p ^ (m - n)) (rootPoly p n) = rootPoly p m := by
  rw [rootPoly, rootPoly, map_sub, map_pow, expand_X, expand_C, ← pow_mul, ← pow_add,
    Nat.sub_add_cancel h]

theorem trans_injective (n m : ℕ) (h : n ≤ m) : Function.Injective (trans p n m h) := by
  have hk : 0 < p ^ (m - n) := pow_pos (Fact.out : p.Prime).pos _
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [trans_mk, AdjoinRoot.mk_eq_zero] at hx
  rw [AdjoinRoot.mk_eq_zero, ← modByMonic_eq_zero_iff_dvd (rootPoly_monic p n)]
  by_contra hr
  have hne : rootPoly p n ≠ 1 := fun h1 => by
    have := natDegree_rootPoly p n
    rw [h1, natDegree_one] at this
    exact pow_ne_zero n (Fact.out : p.Prime).ne_zero this.symm
  have hlt := natDegree_modByMonic_lt g (rootPoly_monic p n) hne
  rw [natDegree_rootPoly] at hlt
  have hdvd : rootPoly p m ∣ expand _ (p ^ (m - n)) (g %ₘ rootPoly p n) := by
    have e := modByMonic_add_div g (rootPoly p n)
    have e' := congrArg (expand (TorusRing p) (p ^ (m - n))) e
    rw [map_add, map_mul, expand_rootPoly p n m h] at e'
    rw [← e'] at hx
    exact (dvd_add_left (dvd_mul_right _ _)).1 hx
  refine (rootPoly_monic p m).not_dvd_of_natDegree_lt
    (fun h0 => hr ((expand_eq_zero hk).1 h0)) ?_ hdvd
  rw [natDegree_expand, natDegree_rootPoly]
  calc (g %ₘ rootPoly p n).natDegree * p ^ (m - n) < p ^ n * p ^ (m - n) :=
        Nat.mul_lt_mul_of_pos_right hlt hk
    _ = p ^ m := by rw [← pow_add, Nat.add_sub_cancel' h]

theorem trans_surjective_comap (n m : ℕ) (h : n ≤ m) :
    Function.Surjective (PrimeSpectrum.comap (trans p n m h : Level p n →+* Level p m)) := by
  refine RingHom.IsIntegral.comap_surjective ?_ (trans_injective p n m h)
  refine RingHom.IsIntegral.tower_top (algebraMap (TorusRing p) (Level p n)) _ ?_
  rw [(trans p n m h).comp_algebraMap]
  exact fun x => Algebra.IsIntegral.isIntegral x

/-- The tower of `p`-power root covers `𝕋¹_n → 𝕋¹` of the torus over `Spa(ℚ_p, ℤ_p)` (Example 4.4,
`n = 1`, before completion), as a pro-étale presentation over `U₀ = Spa(ℚ_p[T^{±1}], ℤ_p[T^{±1}])`:
indices `ℕ`, `Rₙ = ℚ_p[T^{±1}][X]/(X^{p^n} - T)`, transition maps `X ↦ X^{p^{m-n}}`.
See more: scholze-padic-hodge-rigid, Definition 4.3(i), Example 4.4.
Catalogue: nt-def-affinoid-perfectoid-object. -/
def torusTower : ProEtale.FiniteEtaleTower (TorusPlus p) (TorusRing p) where
  I := ℕ
  R := Level p
  f := trans p
  map_self n x := by
    have : trans p n n le_rfl = AlgHom.id _ _ :=
      AdjoinRoot.algHom_ext (by rw [trans_root, Nat.sub_self, pow_zero, pow_one]; rfl)
    rw [this]; rfl
  map_map i j k hij hjk x := by
    have : (trans p j k hjk).comp (trans p i j hij) = trans p i k (hij.trans hjk) := by
      refine AdjoinRoot.algHom_ext ?_
      rw [AlgHom.comp_apply, trans_root, map_pow, trans_root, trans_root, ← pow_mul, ← pow_add,
        Nat.sub_add_sub_cancel hjk hij]
    exact DFunLike.congr_fun this x
  surjective_comap := trans_surjective_comap p

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The `2`-power root tower of the torus over `Spa(ℚ_2, ℤ_2)`: `Rₙ = ℚ_2[T^{±1/2^n}]`.
See more: scholze-padic-hodge-rigid, Definition 4.3(i), Example 4.4.
Catalogue: nt-def-affinoid-perfectoid-object. -/
def torusTowerTwo : ProEtale.FiniteEtaleTower (TorusPlus 2) (TorusRing 2) :=
  torusTower 2

end NT.Witnesses.AlgebraicGeometry.Adic.ProEtale.Perfectoid
