import Canon.MainEquivalence.OpenOrbit
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Powers of the multiplicative group on the line

The multiplicative group acts on the line by `t · x = t ^ n x`, for `n ≥ 1`.  The orbit of `1` is
the punctured line, and its stabiliser is the group of the `n`-th roots of unity.  For `n ≥ 2` the
orbit map has no section over an open part of the line.

## Main results

* `RefinedNotions.OpenOrbit.isOpenOrbit_powerAction`: the open orbit.
* `RefinedNotions.OpenOrbit.not_exists_section`: it has no sections.
-/

noncomputable section

universe u

open MainEquivalence SatakeTheory.DerivedFoundations Polynomial
open scoped TensorProduct

namespace RefinedNotions.OpenOrbit

/-- An injective map from a principal ideal domain to a domain is flat. -/
theorem flat_of_injective {A B : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    [CommRing B] [IsDomain B] {f : A →+* B} (hf : Function.Injective f) : f.Flat := by
  let _ : Algebra A B := f.toAlgebra
  have : Module.IsTorsionFree A B := Module.isTorsionFree_iff_algebraMap_injective.2 hf
  exact Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2
    (Submodule.isTorsionFree_iff_torsion_eq_bot.1 this)

variable (k : Type u) [Field k] (n : ℕ)

/-- The multiplicative group acts on the line by `t · x = t ^ n x`. -/
def powerAction : AffineCoaction k (AddMonoidAlgebra k ℤ) k[X] where
  coact := aeval (.single (n : ℤ) 1 ⊗ₜ X)
  counit_coact := Polynomial.algHom_ext (by simp)
  comul_coact := Polynomial.algHom_ext (by simp)

/-- The inclusion of the `n`-th roots of unity into the multiplicative group. -/
def rootsHom : AddMonoidAlgebra k ℤ →ₐc[k] AddMonoidAlgebra k (ZMod n) :=
  AddMonoidAlgebra.mapDomainBialgHom k (Int.castAddHom (ZMod n))

theorem rootsHom_single (a : ℤ) (r : k) : rootsHom k n (.single a r) = .single (a : ZMod n) r :=
  AddMonoidAlgebra.mapDomainBialgHom_single _ _ _

/-- The orbit map of `1` is `t ↦ t ^ n`. -/
theorem orbitMap_X : orbitMap (powerAction k n) (aeval 1) X = .single (n : ℤ) 1 := by
  simp [orbitMap, translate, powerAction]

variable [NeZero n]

/-- The orbit map is flat. -/
theorem flat_orbitMap : (orbitMap (powerAction k n) (aeval 1)).toRingHom.Flat := by
  refine flat_of_injective ?_
  have h : orbitMap (powerAction k n) (aeval 1) = toLaurentAlg.comp (expand k n) :=
    Polynomial.algHom_ext ((orbitMap_X k n).trans (by
      rw [AlgHom.comp_apply, expand_X, toLaurentAlg_apply, toLaurent_X_pow]
      rfl))
  exact (DFunLike.coe_fn_eq.2 h).symm ▸ toLaurent_injective.comp (expand_injective (NeZero.pos n))

/-- The punctured line lies in the orbit. -/
theorem mem_range {q : PrimeSpectrum k[X]} (hq : X ∉ q.asIdeal) :
    q ∈ Set.range (PrimeSpectrum.comap (orbitMap (powerAction k n) (aeval 1)).toRingHom) := by
  let K := AlgebraicClosure q.asIdeal.ResidueField
  let e : k[X] →ₐ[k] K := IsScalarTower.toAlgHom k k[X] K
  have he (f : k[X]) : e f = 0 ↔ f ∈ q.asIdeal := by
    have h : e f = algebraMap q.asIdeal.ResidueField K (algebraMap k[X] q.asIdeal.ResidueField f) :=
      IsScalarTower.algebraMap_apply ..
    rw [h, map_eq_zero, Ideal.algebraMap_residueField_eq_zero]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (e X) (NeZero.pos n)
  have hz₀ : z ≠ 0 := fun h => hq ((he X).1 (by rw [← hz, h, zero_pow (NeZero.ne n)]))
  let g : AddMonoidAlgebra k ℤ →ₐ[k] K :=
    AddMonoidAlgebra.lift k K ℤ ((Units.coeHom K).comp (zpowersHom Kˣ (Units.mk0 z hz₀)))
  have hg : g.comp (orbitMap (powerAction k n) (aeval 1)) = e := Polynomial.algHom_ext (by
    rw [AlgHom.comp_apply, orbitMap_X, AddMonoidAlgebra.lift_single, one_smul]
    simpa using hz)
  refine ⟨PrimeSpectrum.comap g.toRingHom ⊥, PrimeSpectrum.ext (Ideal.ext fun f => ?_)⟩
  exact Iff.trans (b := e f = 0) (by rw [← hg]; rfl) (he f)

/-- **The punctured line is one orbit** of the action `t · x = t ^ n x`, with stabiliser the `n`-th
roots of unity. -/
theorem isOpenOrbit_powerAction :
    IsOpenOrbit (powerAction k n) (aeval 1) (rootsHom k n) (Ideal.span {X}) where
  surjective b := by
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add f g hf hg =>
      obtain ⟨x, rfl⟩ := hf
      obtain ⟨y, rfl⟩ := hg
      exact ⟨x + y, map_add _ _ _⟩
    | single a r =>
      obtain ⟨m, rfl⟩ := ZMod.intCast_surjective a
      exact ⟨.single m r, rootsHom_single k n m r⟩
  comp_orbitMap := by
    have h : rootsHom k n (.single (n : ℤ) 1) = 1 := by
      rw [rootsHom_single, Int.cast_natCast, ZMod.natCast_self]
      rfl
    exact Polynomial.algHom_ext ((congrArg (rootsHom k n) (orbitMap_X k n)).trans
      (h.trans (by rw [AlgHom.comp_apply, aeval_X, map_one])))
  exists_comp_eq {A _ _ g} hg := by
    have h : g (.single (n : ℤ) 1) = 1 := by
      rw [← orbitMap_X]
      exact (DFunLike.congr_fun hg X).trans (by rw [AlgHom.comp_apply, aeval_X, map_one])
    let φ : Multiplicative ℤ →* Aˣ := ((g : _ →* A).comp (AddMonoidAlgebra.of k ℤ)).toHomUnits
    let ψ : ZMod n →+ Additive Aˣ := ZMod.lift n ⟨AddMonoidHom.toMultiplicativeLeft.symm φ,
      Additive.toMul.injective (Units.ext h)⟩
    refine ⟨AddMonoidAlgebra.lift k A (ZMod n)
      ((Units.coeHom A).comp (AddMonoidHom.toMultiplicativeLeft ψ)), ?_⟩
    refine (AddMonoidAlgebra.lift k A ℤ).symm.injective (MonoidHom.ext_mint ?_)
    change AddMonoidAlgebra.lift k A (ZMod n) _ (rootsHom k n (.single 1 1)) = g (.single 1 1)
    rw [rootsHom_single, AddMonoidAlgebra.lift_single, one_smul]
    have h₁ : ψ ((1 : ℤ) : ZMod n) = Additive.ofMul (φ (.ofAdd 1)) := ZMod.lift_coe n _ 1
    exact congrArg (fun x => ((Additive.toMul x : Aˣ) : A)) h₁
  coact_mem {r} hr := by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    have h : (powerAction k n).coact X = (.single (n : ℤ) 1 ⊗ₜ 1) * (1 ⊗ₜ X) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      exact aeval_X _
    rw [map_mul, h]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
      (Ideal.mem_map_of_mem Algebra.TensorProduct.includeRight (Ideal.mem_span_singleton_self _)))
  map_eq_top := by
    rw [Ideal.map_span, Set.image_singleton, aeval_X, Ideal.span_singleton_one]
  flat_orbitMap := flat_orbitMap k n
  mem_range hq := mem_range k n fun h => hq ((Ideal.span_singleton_le_iff_mem _).2 h)

omit [NeZero n] in
/-- For `n ≥ 2` the orbit map has no section over an open part of the line: the coordinate of the
line has no `n`-th root there. -/
theorem not_exists_section (hn : 2 ≤ n) {r : k[X]} (hr : r ≠ 0) :
    ¬ ∃ s : AddMonoidAlgebra k ℤ →ₐ[k] Localization.Away r,
      s.comp (orbitMap (powerAction k n) (aeval 1)) =
        IsScalarTower.toAlgHom k k[X] (Localization.Away r) := by
  rintro ⟨s, hs⟩
  have h : s (.single 1 1) ^ n = algebraMap k[X] (Localization.Away r) X := by
    rw [← map_pow, AddMonoidAlgebra.single_pow, one_pow, nsmul_one]
    exact (congrArg s (orbitMap_X k n).symm).trans (DFunLike.congr_fun hs X)
  obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers r) (s (.single 1 1))
  have h₁ : a ^ n = X * (r ^ m) ^ n :=
    IsLocalization.injective (Localization.Away r) (powers_le_nonZeroDivisors_of_noZeroDivisors hr)
      (by rw [map_pow, ← ha, mul_pow, h, map_mul, map_pow _ (r ^ m)])
  have h₂ := congrArg natDegree h₁
  rw [natDegree_pow, natDegree_mul X_ne_zero (pow_ne_zero _ (pow_ne_zero _ hr)), natDegree_X,
    natDegree_pow] at h₂
  have h₃ : n ∣ 1 := (Nat.dvd_add_left (dvd_mul_right n _)).1 (h₂ ▸ dvd_mul_right n a.natDegree)
  exact absurd (Nat.le_of_dvd one_pos h₃) (by omega)

end RefinedNotions.OpenOrbit
