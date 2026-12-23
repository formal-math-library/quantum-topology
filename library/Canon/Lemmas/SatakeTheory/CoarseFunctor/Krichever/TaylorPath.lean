import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ChartTorsor

/-!
# Taylor polynomials along a nilpotent line

A series without pole, with coefficients in a ring `R` over `T`, has values at the multiples of a
nilpotent element `s` of `T`.  They are a polynomial path in `T`, whose derivative is `s` times the
path of the derivative of the series.

## Main definitions

* `SatakeTheory.CoarseFunctor.taylorPath`: the path of a series.

## Main results

* `SatakeTheory.CoarseFunctor.taylorPath_mul`: the path of a product.
* `SatakeTheory.CoarseFunctor.derivative_taylorPath`: the derivative of a path.
-/

noncomputable section

universe u

open Polynomial
open scoped LaurentSeries TensorProduct

attribute [local instance 2000] HahnSeries.instAlgebra

namespace SatakeTheory.CoarseFunctor

variable {k R : Type u} {T : Type*} [Field k] [CommRing R] [Algebra k R] [CommRing T] [Algebra k T]

/-- The coefficients of a product of series without pole. -/
theorem coeff_mul_of_mem_regularSeries {x y : R⸨X⸩} (hx : x ∈ regularSeries k R)
    (hy : y ∈ regularSeries k R) (n : ℕ) :
    (x * y).coeff n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, x.coeff p.1 * y.coeff p.2 := by
  have h {x : R⸨X⸩} (hx : x ∈ regularSeries k R) :
      x = HahnSeries.ofPowerSeries ℤ R (.mk fun i => x.coeff i) := by
    refine HahnSeries.ext (funext fun m => ?_)
    rw [PowerSeries.coeff_coe]
    split_ifs with hm
    · exact hx m hm
    · rw [PowerSeries.coeff_mk, Int.natCast_natAbs, abs_of_nonneg (not_lt.1 hm)]
  rw [h hx, h hy, ← map_mul, PowerSeries.coeff_coe, if_neg (by omega), Int.natAbs_natCast,
    PowerSeries.coeff_mul, ← h hx, ← h hy]
  simp only [PowerSeries.coeff_mk]

/-- The values of a series at the multiples of a nilpotent element. -/
def taylorPath (f : R →ₐ[k] T) (s : T) (N : ℕ) : R⸨X⸩ →ₗ[k] T[X] where
  toFun x := ∑ j ∈ Finset.range N, monomial j (f (x.coeff j) * s ^ j)
  map_add' x y := by
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [HahnSeries.coeff_smul, map_smul, smul_mul_assoc, ← smul_monomial, Finset.smul_sum,
      RingHom.id_apply]

variable {f : R →ₐ[k] T} {s : T} {N : ℕ}

theorem coeff_taylorPath (hs : s ^ N = 0) (x : R⸨X⸩) (j : ℕ) :
    (taylorPath f s N x).coeff j = f (x.coeff j) * s ^ j := by
  change (∑ j ∈ Finset.range N, monomial j (f (x.coeff j) * s ^ j)).coeff j = _
  rw [finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [pow_eq_zero_of_le (not_lt.1 h) hs, mul_zero]

/-- **The path of a product.** -/
theorem taylorPath_mul (hs : s ^ N = 0) {x y : R⸨X⸩} (hx : x ∈ regularSeries k R)
    (hy : y ∈ regularSeries k R) :
    taylorPath f s N (x * y) = taylorPath f s N x * taylorPath f s N y := by
  ext n
  rw [coeff_taylorPath hs, coeff_mul_of_mem_regularSeries hx hy, coeff_mul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [coeff_taylorPath hs, coeff_taylorPath hs, map_mul,
    ← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]
  ring

/-- **The derivative of a path.** -/
theorem derivative_taylorPath (hs : s ^ N = 0) (x : R⸨X⸩) :
    derivative (taylorPath f s N x) =
      C s * taylorPath f s N (LaurentSeries.derivative R x) := by
  ext n
  rw [coeff_derivative, coeff_C_mul, coeff_taylorPath hs, coeff_taylorPath hs,
    LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  have h : f (Ring.choose ((n : ℤ) + (1 : ℕ)) 1 • x.coeff ((n : ℤ) + (1 : ℕ))) =
      (n + 1) * f (x.coeff ((n : ℤ) + (1 : ℕ))) := by
    rw [Ring.choose_one_right, zsmul_eq_mul, map_mul]
    simp
  rw [h, Nat.cast_add]
  ring

theorem taylorPath_one (hs : s ^ N = 0) : taylorPath f s N 1 = 1 := by
  ext n
  rw [coeff_taylorPath hs, coeff_one]
  rcases n with _ | n
  · rw [show (1 : R⸨X⸩).coeff ((0 : ℕ) : ℤ) = 1 from HahnSeries.coeff_single_same .., map_one,
      pow_zero, mul_one, if_pos rfl]
  · rw [show (1 : R⸨X⸩).coeff ((n + 1 : ℕ) : ℤ) = 0 from HahnSeries.coeff_single_of_ne (by omega),
      map_zero, zero_mul, if_neg (by omega)]

/-- **The path of an expansion**: functions with a derivation, given by series without pole, are a
path that moves with the derivation. -/
theorem exists_expansionPath {H A : Type*} [CommRing H] [Algebra k H] [CommRing A] [Algebra k A]
    {δ : Derivation k A A} {ε : A →ₐ[k] R⸨X⸩ ⊗[k] H} {h h' : k⸨X⸩}
    (hreg : ∀ a, ε a ∈ (Algebra.TensorProduct.map (regularSeries k R).val (AlgHom.id k H)).range)
    (hδ : ∀ a, ε (δ a) = ((seriesField (mapSeries (Algebra.ofId k R) h)).restrictScalars k :
      R⸨X⸩ →ₗ[k] R⸨X⸩).rTensor H (ε a)) (hh : h' * h = 1) (hh' : ∀ m < 0, h'.coeff m = 0)
    (hs : s ^ N = 0) (f : R →ₐ[k] T) (γ : H →ₐ[k] T) :
    ∃ (p : A →ₐ[k] T[X]) (c : T[X]), (∀ a, derivative (p a) = C s * c * p (δ a)) ∧
      ∀ (a : A) (n : ℕ) (y : Fin n → R⸨X⸩) (g : Fin n → H), ε a = ∑ i, y i ⊗ₜ g i →
        p a = ∑ i, taylorPath f s N (y i) * C (γ (g i)) := by
  let J := Algebra.TensorProduct.map (regularSeries k R).val (AlgHom.id k H)
  have hJ : Function.Injective J.toLinearMap :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := H) (regularSeries k R).val.toLinearMap
      Subtype.val_injective
  obtain ⟨l, hl⟩ : ∃ l : A →ₐ[k] regularSeries k R ⊗[k] H, ∀ a, J (l a) = ε a :=
    ⟨(AlgEquiv.ofInjective J hJ).symm.toAlgHom.comp (ε.codRestrict J.range hreg), fun a =>
      congrArg Subtype.val ((AlgEquiv.ofInjective J hJ).apply_symm_apply ⟨ε a, hreg a⟩)⟩
  let K : H →ₐ[k] T[X] := ((CAlgHom : T →ₐ[T] T[X]).restrictScalars k).comp γ
  let Λ : R⸨X⸩ ⊗[k] H →ₗ[k] T[X] :=
    LinearMap.mul' k T[X] ∘ₗ TensorProduct.map (taylorPath f s N) K.toLinearMap
  have hΛ (y g) : Λ (y ⊗ₜ g) = taylorPath f s N y * C (γ g) := rfl
  let ev : regularSeries k R →ₐ[k] T[X] :=
    AlgHom.ofLinearMap (taylorPath f s N ∘ₗ (regularSeries k R).val.toLinearMap)
      (taylorPath_one hs) fun x y => taylorPath_mul hs x.2 y.2
  let Φ : regularSeries k R ⊗[k] H →ₐ[k] T[X] := Algebra.TensorProduct.productMap ev K
  have hΦ (z) : Φ z = Λ (J z) := by
    induction z with
    | zero => simp
    | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
    | tmul y g => exact Algebra.TensorProduct.productMap_apply_tmul _ _ _ _
  have hp (a) : Φ (l a) = Λ (ε a) := by rw [hΦ, hl]
  refine ⟨Φ.comp l, taylorPath f s N (mapSeries (Algebra.ofId k R) h'), fun a => ?_,
    fun a n y g ha => ?_⟩
  · have hder (z : R⸨X⸩ ⊗[k] H) : derivative (Λ z) =
        C s * Λ (((LaurentSeries.derivative R).restrictScalars k).rTensor H z) := by
      induction z with
      | zero => simp
      | add y z hy hz => simp only [map_add, hy, hz, mul_add]
      | tmul y g =>
        rw [hΛ, LinearMap.rTensor_tmul, hΛ, derivative_mul, derivative_C, mul_zero, add_zero,
          derivative_taylorPath hs, mul_assoc]
        rfl
    have hmul (w : regularSeries k R ⊗[k] H) :
        Λ ((mapSeries (Algebra.ofId k R) h' ⊗ₜ 1) * J w) =
          taylorPath f s N (mapSeries (Algebra.ofId k R) h') * Λ (J w) := by
      let x : regularSeries k R := ⟨_, mapSeries_mem_regularSeries hh'⟩
      have hx : mapSeries (Algebra.ofId k R) h' ⊗ₜ 1 = J (x ⊗ₜ 1) := by simp [J, x]
      rw [hx, ← map_mul, ← hΦ, map_mul, ← hΦ w, Algebra.TensorProduct.productMap_apply_tmul,
        map_one, mul_one]
      rfl
    have hfield : ((LaurentSeries.derivative R).restrictScalars k).rTensor H (ε a) =
        (mapSeries (Algebra.ofId k R) h' ⊗ₜ 1) * ε (δ a) := by
      rw [hδ]
      induction ε a with
      | zero => simp
      | add y z hy hz => simp only [map_add, hy, hz, mul_add]
      | tmul y g =>
        rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul]
        refine congrArg (· ⊗ₜ g) ?_
        change LaurentSeries.derivative R y = _ * (_ * LaurentSeries.derivative R y)
        rw [← mul_assoc, ← map_mul, hh, map_one, one_mul]
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hp, hder, hfield, ← hl, hmul, hΦ, mul_assoc]
  · rw [AlgHom.comp_apply, hp, ha, map_sum]
    rfl

variable {Q Z U : Type*} [CommRing Q] [Algebra k Q] [CommRing Z] [Algebra k Z] [CommRing U]
  [Algebra k U] {B : R ⊗[k] Z →ₐ[k] U} {z : Z}

/-- The end of a path over a chart. -/
theorem eval_one_taylorPath (y : R⸨X⸩) :
    (taylorPath (B.comp Algebra.TensorProduct.includeLeft) (B (1 ⊗ₜ z)) N y).eval 1 =
      B (∑ j ∈ Finset.range N, y.coeff j ⊗ₜ (z ^ j)) := by
  change (∑ j ∈ Finset.range N, monomial j (B (y.coeff j ⊗ₜ 1) * B (1 ⊗ₜ z) ^ j)).eval 1 = _
  rw [eval_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_monomial, one_pow, mul_one, ← map_pow, Algebra.TensorProduct.tmul_pow,
    one_pow, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The Taylor expansions of the functions on a chart are their values. -/
theorem sum_coeff_expandOver {e : Q →ₐ[k] k⸨X⸩} {ν : Q →ₐ[k] Z}
    (hν : ∀ f, ν f = ∑ j ∈ Finset.range N, (e f).coeff j • z ^ j) (b : R ⊗[k] Q) :
    ∑ j ∈ Finset.range N, (expandOver R e b).coeff j ⊗ₜ (z ^ j) =
      Algebra.TensorProduct.map (AlgHom.id k R) ν b := by
  induction b with
  | zero => simp only [map_zero, HahnSeries.coeff_zero, TensorProduct.zero_tmul,
      Finset.sum_const_zero]
  | add b b' hb hb' =>
    simp only [map_add, ← hb, ← hb', HahnSeries.coeff_add, TensorProduct.add_tmul,
      Finset.sum_add_distrib]
  | tmul c φ =>
    rw [Algebra.TensorProduct.map_tmul, hν, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [expandOver_tmul, HahnSeries.coeff_smul, coeff_mapSeries, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
    refine congrArg (· ⊗ₜ (z ^ j)) ?_
    rw [AlgHom.id_apply, smul_eq_mul, mul_comm]
    exact (Algebra.smul_def _ _).symm

/-- **The path of a torsor over a chart**: the functions on the torsor are given by expansions `ε`,
those on the chart by `e`. -/
theorem exists_chartPath {H A : Type*} [CommRing H] [Algebra k H] [CommRing A] [Algebra k A]
    {δ : Derivation k A A} {ε : A →ₐ[k] R⸨X⸩ ⊗[k] H} {h h' : k⸨X⸩}
    (hreg : ∀ a, ε a ∈ (Algebra.TensorProduct.map (regularSeries k R).val (AlgHom.id k H)).range)
    (hδ : ∀ a, ε (δ a) = ((seriesField (mapSeries (Algebra.ofId k R) h)).restrictScalars k :
      R⸨X⸩ →ₗ[k] R⸨X⸩).rTensor H (ε a)) (hh : h' * h = 1) (hh' : ∀ m < 0, h'.coeff m = 0)
    {e : Q →ₐ[k] k⸨X⸩} {i : R ⊗[k] Q → A} (hi : ∀ b, ε (i b) = expandOver R e b ⊗ₜ 1)
    {ν : Q →ₐ[k] Z} (hν : ∀ f, ν f = ∑ j ∈ Finset.range N, (e f).coeff j • z ^ j)
    (hz : z ^ N = 0) (B : R ⊗[k] Z →ₐ[k] U) (γ : H →ₐ[k] U) :
    ∃ (p : A →ₐ[k] U[X]) (s : U) (c : U[X]), IsNilpotent s ∧
      (∀ a, derivative (p a) = C s * c * p (δ a)) ∧
      (∀ b, (p (i b)).eval 1 = B (Algebra.TensorProduct.map (AlgHom.id k R) ν b)) ∧
      ∀ (a : A) (n : ℕ) (y : Fin n → R⸨X⸩) (g : Fin n → H), ε a = ∑ i, y i ⊗ₜ g i →
        (p a).coeff 0 = ∑ i, B ((y i).coeff 0 ⊗ₜ 1) * γ (g i) ∧
        (p a).eval 1 = ∑ i, B (∑ j ∈ Finset.range N, (y i).coeff j ⊗ₜ (z ^ j)) * γ (g i) := by
  have hs : B (1 ⊗ₜ z) ^ N = 0 := by
    rw [← map_pow, Algebra.TensorProduct.tmul_pow, hz, TensorProduct.tmul_zero, map_zero]
  obtain ⟨p, c, hp, hpa⟩ := exists_expansionPath hreg hδ hh hh' hs
    (B.comp Algebra.TensorProduct.includeLeft) γ
  refine ⟨p, _, c, ⟨N, hs⟩, hp, fun b => ?_, fun a n y g ha => ⟨?_, ?_⟩⟩
  · rw [hpa _ 1 (fun _ => expandOver R e b) (fun _ => 1) (by rw [hi]; simp), Fin.sum_univ_one,
      map_one, map_one, mul_one, eval_one_taylorPath, sum_coeff_expandOver hν]
  · rw [hpa a n y g ha, finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_coeff_zero, coeff_taylorPath hs, pow_zero, mul_one, coeff_C_zero]
    rfl
  · rw [hpa a n y g ha, eval_finsetSum]
    exact Finset.sum_congr rfl fun i _ => by rw [eval_mul, eval_C, eval_one_taylorPath]

end SatakeTheory.CoarseFunctor

end
