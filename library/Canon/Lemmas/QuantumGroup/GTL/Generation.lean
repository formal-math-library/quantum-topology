/-
The loop elements of a representation generate the images of the generators of the Yangian.
-/
import Canon.Lemmas.QuantumGroup.GTL.Expansion
import Canon.Lemmas.QuantumGroup.GTL.Uniqueness
import Mathlib.Algebra.Algebra.Epi
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Lagrange

/-!
# Generation by the loop elements

If the values of the functions `ξ_i(u)` are units off non-congruent sets, a subalgebra containing
the loop currents `GTL.loopX` and the coefficients `GTL.loopPsi` contains the images of all
`ξ_{i,r}` and `x^±_{i,r}`: the monodromy determines `ξ_i(u)`, and a finite epimorphism of
commutative rings is surjective.

## Main results

* `QuantumGroup.GTL.IsPoleBound.xiSeq_mem`
* `QuantumGroup.GTL.IsPoleBound.xSeq_mem`
-/

noncomputable section

open Filter Topology Finset Polynomial TensorProduct
open scoped Real

namespace QuantumGroup.GTL

universe v

section Algebraic

/-- A polynomial in an element acts on an eigenvector by the value at the eigenvalue. -/
theorem aeval_mul_of_mul_eq {R : Type*} [CommRing R] [Algebra ℂ R] {x e : R} {a : ℂ}
    (h : x * e = a • e) (q : ℂ[X]) : aeval x q * e = q.eval a • e := by
  induction q using Polynomial.induction_on with
  | C b => simp [Algebra.smul_def]
  | add f g hf hg => rw [map_add, add_mul, hf, hg, eval_add, add_smul]
  | monomial n b ih =>
    rw [pow_succ, ← mul_assoc (Polynomial.C b) (X ^ n) X, map_mul, aeval_X, mul_assoc, h,
      mul_smul_comm, ih, smul_smul]
    congr 1
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    ring

/-- An element killed by distinct linear factors is a polynomial in an exponential of a multiple of
it, when the exponential separates the roots. -/
theorem mem_adjoin_exp_smul {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {ι : Type*} {x : R} {S : Finset ι} {v : ι → ℂ}
    (hx : aeval x (Lagrange.nodal S v) = 0) {c : ℂ}
    (hc : Set.InjOn (fun m => Complex.exp (c * v m)) S) :
    x ∈ Algebra.adjoin ℂ {NormedSpace.exp (c • x)} := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have h1 : (1 : R) = 0 := by simpa using hx
    rw [← mul_one x, h1, mul_zero]
    exact zero_mem _
  have hv : Set.InjOn v S := fun a ha b hb e => hc ha hb (by simp [e])
  set w : ι → ℂ := fun m => Complex.exp (c * v m)
  set e : ι → R := fun m => aeval x (Lagrange.basis S v m)
  have hxe : ∀ m ∈ S, x * e m = v m • e m := by
    intro m hm
    have hb : (X - Polynomial.C (v m)) * Lagrange.basis S v m =
        Polynomial.C (Lagrange.nodalWeight S v m) * Lagrange.nodal S v := by
      rw [Lagrange.nodal_eq_mul_nodal_erase hm, Lagrange.basis, Lagrange.nodalWeight,
        Lagrange.nodal, map_prod]
      simp only [Lagrange.basisDivisor, prod_mul_distrib]
      ring
    have := congrArg (aeval x) hb
    rw [map_mul, map_mul, map_sub, aeval_X, aeval_C, hx, mul_zero, sub_mul, sub_eq_zero,
      ← Algebra.smul_def] at this
    exact this
  have hexp : ∀ m ∈ S, NormedSpace.exp (c • x) * e m = w m • e m := by
    intro m hm
    refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • x)).mul_right (e m)).unique ?_
    have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c * v m)).smul_const (e m)
    rw [← Complex.exp_eq_exp_ℂ] at hs
    refine hs.congr_fun fun n => ?_
    have hp := aeval_mul_of_mul_eq (hxe m hm) (X ^ n)
    rw [map_pow, aeval_X, eval_pow, eval_X] at hp
    simp only [smul_mul_assoc, _root_.smul_pow, hp, smul_smul, smul_eq_mul, mul_pow, mul_assoc]
  have hsum : ∑ m ∈ S, e m = 1 := by
    simp only [e, ← map_sum, Lagrange.sum_basis hv hS, map_one]
  have hx' : x = aeval (NormedSpace.exp (c • x)) (Lagrange.interpolate S w v) := by
    calc x = ∑ m ∈ S, x * e m := by rw [← mul_sum, hsum, mul_one]
      _ = ∑ m ∈ S, aeval (NormedSpace.exp (c • x)) (Lagrange.interpolate S w v) * e m :=
          sum_congr rfl fun m hm => by
            rw [hxe m hm, aeval_mul_of_mul_eq (hexp m hm),
              Lagrange.eval_interpolate_at_node _ hc hm]
      _ = _ := by rw [← mul_sum, hsum, mul_one]
  have := aeval_mem_adjoin_singleton ℂ (p := Lagrange.interpolate S w v)
    (NormedSpace.exp (c • x))
  rwa [← hx'] at this

/-- A subalgebra on which any two homomorphisms into finite-dimensional commutative normed
algebras that agree on it agree on a set of generators is everything. -/
theorem eq_top_of_forall_algHom_eq {R : Type v} [CommRing R] [Algebra ℂ R]
    [FiniteDimensional ℂ R] {T : Subalgebra ℂ R} {s : Set R} (hs : Algebra.adjoin ℂ s = ⊤)
    (h : ∀ {B : Type v} [NormedCommRing B] [NormedAlgebra ℂ B] [FiniteDimensional ℂ B]
      (φ ψ : R →ₐ[ℂ] B), (∀ t ∈ T, φ t = ψ t) → ∀ x ∈ s, φ x = ψ x) : T = ⊤ := by
  classical
  have : Module.Finite T R := Module.Finite.of_restrictScalars_finite ℂ T R
  have : FiniteDimensional ℂ (R ⊗[T] R) := Module.Finite.trans R (R ⊗[T] R)
  let b := Module.finBasis ℂ (R ⊗[T] R)
  let := Matrix.linftyOpNormedRing (n := Fin (Module.finrank ℂ (R ⊗[T] R))) (α := ℂ)
  let := Matrix.linftyOpNormedAlgebra (R := ℂ)
    (n := Fin (Module.finrank ℂ (R ⊗[T] R))) (α := ℂ)
  let : NormedCommRing (R ⊗[T] R) := NormedCommRing.induced (R ⊗[T] R) _
    (Algebra.leftMulMatrix b) (Algebra.leftMulMatrix_injective b)
  let : NormedAlgebra ℂ (R ⊗[T] R) := NormedAlgebra.induced ℂ (R ⊗[T] R) _
    (Algebra.leftMulMatrix b)
  let φ : R →ₐ[ℂ] R ⊗[T] R := Algebra.TensorProduct.includeLeft
  let ψ : R →ₐ[ℂ] R ⊗[T] R :=
    (Algebra.TensorProduct.includeRight : R →ₐ[T] R ⊗[T] R).restrictScalars ℂ
  have hT : ∀ t ∈ T, φ t = ψ t := fun t ht => by
    change t ⊗ₜ[T] (1 : R) = (1 : R) ⊗ₜ[T] t
    have e : t = (⟨t, ht⟩ : T) • (1 : R) := by simp [Subalgebra.smul_def]
    conv_lhs => rw [e, TensorProduct.smul_tmul, ← e]
  have heq : ∀ r, φ r = ψ r := fun r =>
    (le_of_eq_of_le hs.symm (Algebra.adjoin_le (S := AlgHom.equalizer φ ψ)
      fun x hx => (AlgHom.mem_equalizer φ ψ x).2 (h φ ψ hT x hx))) (Algebra.mem_top (x := r))
  have hepi : Algebra.IsEpi T R :=
    (Algebra.isEpi_iff_forall_one_tmul_eq T R).2 fun a => (heq a).symm
  refine eq_top_iff.2 fun r _ => ?_
  obtain ⟨t, rfl⟩ := Algebra.isEpi_iff_surjective_algebraMap_of_finite.1 hepi r
  exact t.2

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] {c : ℕ → M} {P Q : Finset ℂ} {K : ℕ}

/-- A sequence whose partial fraction vanishes off a finite set vanishes. -/
theorem IsAdapted.eq_zero_of_value (hc : IsAdapted c P K) (hPQ : P ⊆ Q)
    (h : ∀ w ∉ Q, evalSeq c (resolvent P K w) = 0) : ∀ r, c r = 0 := by
  have hrec : ∀ w ∉ Q, ∀ r : ℕ, evalSeq c (resolvent P K w * X ^ (r + 1)) =
      w • evalSeq c (resolvent P K w * X ^ r) - c r := by
    intro w hw r
    conv_rhs => rw [← evalSeq_X_pow c r, ← hc.evalSeq_resolvent_mul
      (fun hP => hw (hPQ hP)) (X ^ r)]
    rw [← map_smul, ← map_sub, Polynomial.smul_eq_C_mul]
    congr 1
    ring
  have hlim : ∀ f : ℂ[X], Tendsto (fun w => evalSeq c (resolvent P K w * f))
      (Bornology.cobounded ℂ) (𝓝 0) := by
    intro f
    simp only [resolvent, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul]
    rw [← Finset.sum_const_zero (s := P)]
    refine tendsto_finsetSum P fun p _ => ?_
    rw [← Finset.sum_const_zero (s := range K)]
    refine tendsto_finsetSum (range K) fun l _ => ?_
    have := (((Filter.tendsto_inv₀_cobounded (α := ℂ)).comp
      (tendsto_sub_const_cobounded p)).pow (l + 1)).smul_const
      (evalSeq c (interp P K p l * f))
    simpa [Function.comp_def, inv_pow] using this
  have hQ : ∀ᶠ w in Bornology.cobounded ℂ, w ∉ Q :=
    Bornology.isBounded_def.1 Q.finite_toSet.isBounded
  have step : ∀ r, (∀ w ∉ Q, evalSeq c (resolvent P K w * X ^ r) = 0) → c r = 0 := by
    intro r hr
    refine neg_eq_zero.1 (tendsto_nhds_unique ?_ (hlim (X ^ (r + 1))))
    refine tendsto_const_nhds.congr' (hQ.mono fun w hw => ?_)
    dsimp only
    rw [hrec w hw, hr w hw, smul_zero, zero_sub]
  suffices H : ∀ r, ∀ w ∉ Q, evalSeq c (resolvent P K w * X ^ r) = 0 from fun r => step r (H r)
  intro r
  induction r with
  | zero => simpa using h
  | succ r ih =>
    intro w hw
    rw [hrec w hw, ih w hw, step r ih, smul_zero, sub_zero]

end Algebraic

section Map

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R] [FiniteDimensional ℂ R]
  {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] {ξ : ℂ → R} {a : R} {P Q : Finset ℂ}

/-- A homomorphism sends regular functions to regular functions. -/
theorem IsRegular.map (h : IsRegular ξ a P) (φ : R →ₐ[ℂ] B) (hPQ : P ⊆ Q) :
    IsRegular (fun u => φ (ξ u)) (φ a) Q := by
  set L : R →L[ℂ] B := LinearMap.toContinuousLinearMap φ.toLinearMap
  refine ⟨fun u hu => (L.analyticAt _).comp (h.analytic u fun hP => hu (hPQ hP)), ?_⟩
  obtain ⟨f, hf, h0, hd, N, hN⟩ := h.atInfty
  refine ⟨fun t => φ (f t), (L.analyticAt _).comp hf, by simp [h0],
    L.hasFDerivAt.comp_hasDerivAt 0 hd, N, fun u hu => ?_⟩
  simp [hN u hu]

/-- A homomorphism sends the monodromy to the monodromy. -/
theorem IsRegular.monodromy_map [CompleteSpace R] (h : IsRegular ξ a P) (φ : R →ₐ[ℂ] B) {u : ℂ}
    (hu : u ∈ perSet P) : monodromy (fun z => φ (ξ z)) u = φ (monodromy ξ u) := by
  refine Tendsto.limUnder_eq ?_
  have := (φ.toLinearMap.continuous_of_finiteDimensional.tendsto _).comp (h.tendsto_monodromy hu)
  exact this.congr fun N => by simp [window, map_prod]

end Map

open Yangian

universe u

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [FiniteDimensional ℂ A] {ρ : Yangian C ħ →ₐ[ℂ] A} {P Q : I → Finset ℂ} {K : ℕ}

/-- `ξ_{i,0} / d_i` is killed by distinct integral linear factors. -/
theorem exists_nodal_xiElt_zero (i : I) : ∃ S : Finset ℤ,
    aeval ((C.d i : ℂ)⁻¹ • xiElt ρ i 0) (Lagrange.nodal S fun m : ℤ => (m : ℂ)) = 0 := by
  set d := ((C.d i : ℕ) : ℂ)
  have hd : d ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have hp : (C.pairing i i : ℂ) = 2 * d := by
    rw [CartanDatum.pairing, C.cartan_diag]
    push_cast
    ring
  have hw := fun s => xiSeq_zero_mul_xSeq ρ s i i 0
  have hc := xSeq_commutator ρ i i 0 0
  rw [if_pos rfl, sub_eq_iff_eq_add'] at hc
  have t : IsTriple (Algebra.lmul ℂ A (xSeq ρ true i 0))
      (Algebra.lmul ℂ A (d⁻¹ • xSeq ρ false i 0)) (Algebra.lmul ℂ A (d⁻¹ • xiSeq ρ i 0)) := by
    constructor <;> intro v
    · simp only [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', smul_mul_assoc, mul_smul_comm,
        ← mul_assoc, hw, hp, sgn, if_true, one_mul, add_mul, smul_add, smul_smul]
      congr 2
      field_simp
    · simp only [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', smul_mul_assoc, mul_smul_comm,
        ← mul_assoc, hw, hp, sgn, if_false, Bool.false_eq_true, neg_mul, one_mul, add_mul,
        smul_add, smul_smul, neg_smul, smul_neg, sub_eq_add_neg]
      congr 3
      field_simp
    · simp only [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', smul_mul_assoc, mul_smul_comm,
        ← mul_assoc, hc, add_mul, smul_add, add_zero]
  obtain ⟨S, hS⟩ := t.exists_aeval_eq_zero
  refine ⟨S, Subtype.ext ?_⟩
  rw [← Subalgebra.coe_val, ← aeval_algHom_apply, map_zero]
  refine Algebra.lmul_injective (R := ℂ) (A := A) ?_
  rw [← aeval_algHom_apply, map_zero]
  exact hS

/-- The exponential of an irrational multiple separates the integers. -/
theorem injective_exp_mul_intCast (hħ : ∀ q : ℚ, ħ ≠ q) {d : ℕ} (hd : 0 < d) :
    Function.Injective fun m : ℤ => Complex.exp (π * Complex.I * ħ * d * m) := by
  intro m n hmn
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hmn
  by_contra hne
  refine hħ (2 * k / (d * (m - n))) ?_
  push_cast
  rw [eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.2 hd.ne')
    (sub_ne_zero.2 (Int.cast_injective.ne hne)))]
  refine mul_left_cancel₀
    (mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero) ?_
  linear_combination hk

/-- **The coefficients of the monodromy generate the Cartan subalgebra.** -/
theorem IsPoleBound.cartan_le (h : IsPoleBound ρ P K)
    (hQ : ∀ i, Complex.IsNonCongruent (Q i : Set ℂ)) (hPQ : ∀ i, P i ⊆ Q i)
    (hunit : ∀ i, ∀ u ∉ Q i, IsUnit (xiCartan ρ P K i u)) (hħ : ∀ q : ℚ, ħ ≠ q)
    {S : Subalgebra ℂ A} (hψ : ∀ i n, (loopPsi ρ P K true i n : A) ∈ S) : cartan ρ ≤ S := by
  suffices hT : S.comap (cartan ρ).val = ⊤ from
    fun a ha => (SetLike.ext_iff.1 hT ⟨a, ha⟩).2 Algebra.mem_top
  refine eq_top_of_forall_algHom_eq (Algebra.adjoin_adjoin_coe_preimage (R := ℂ)
    (s := Set.range fun p : I × ℕ => xiSeq ρ p.1 p.2)) fun {B} _ _ _ φ ψ hφψ x hx => ?_
  obtain ⟨⟨i, r⟩, hx⟩ := hx
  obtain rfl : xiElt ρ i r = x := Subtype.ext hx
  have : CompleteSpace B := FiniteDimensional.complete ℂ B
  have hP : Complex.IsNonCongruent (P i : Set ℂ) := fun a ha b hb =>
    hQ i a (hPQ i ha) b (hPQ i hb)
  have h0 : φ (xiElt ρ i 0) = ψ (xiElt ρ i 0) := by
    obtain ⟨S', hS'⟩ := exists_nodal_xiElt_zero (ρ := ρ) i
    have hd : (C.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
    have hle : Algebra.adjoin ℂ {loopPsi ρ P K true i 0} ≤ S.comap (cartan ρ).val :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 (hψ i 0))
    have hexp : loopPsi ρ P K true i 0 = NormedSpace.exp
        ((π * Complex.I * ħ * C.d i) • ((C.d i : ℂ)⁻¹ • xiElt ρ i 0)) := by
      simp [loopPsi, sgn, xiResidue, smul_smul, hd]
    have := hφψ _ (hle (hexp ▸ mem_adjoin_exp_smul hS'
      (injective_exp_mul_intCast hħ (C.d_pos i)).injOn))
    simpa [hd] using this
  have hper : perSet (Q i) ⊆ perSet (P i) := fun u hu p hp => hu p (hPQ i hp)
  have hreg := h.isRegular_xiCartan i
  have hs : Set.EqOn (fun u => φ (sCartan ρ P K i u)) (fun u => ψ (sCartan ρ P K i u))
      (perSet (P i)) := by
    obtain ⟨R, hR⟩ := h.hasSum_loopPsi hP
    obtain ⟨z, hz, hzR⟩ : ∃ z, z ∈ perSet (P i) ∧ z.im < -R := by
      refine ((eventually_mem_perSet (P i) ((-R - 1 : ℝ) * Complex.I)).and
        (eventually_nhdsWithin_of_eventually_nhds ?_)).exists
      refine (Complex.continuous_im.continuousAt).eventually_lt continuousAt_const ?_
      simp
    have han : ∀ f : cartan ρ →ₐ[ℂ] B,
        AnalyticOnNhd ℂ (fun u => f (sCartan ρ P K i u)) (perSet (P i)) := fun f u hu =>
      ((LinearMap.toContinuousLinearMap f.toLinearMap).analyticAt _).comp
        (hreg.analyticAt_monodromy hu)
    refine (han φ).eqOn_of_preconnected_of_eventuallyEq (han ψ) ?_ hz ?_
    · have e : perSet (P i) = (⋃ p ∈ P i, Set.range fun n : ℤ => p + (n : ℂ))ᶜ := by
        ext u
        simp only [perSet, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_range,
          not_exists]
        exact forall₃_congr fun p _ n => ne_comm
      rw [e]
      exact ((Set.Countable.biUnion (P i).countable_toSet fun p _ => Set.countable_range _)
        |>.isConnected_compl_of_one_lt_rank
          (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)).isPreconnected
    · filter_upwards [Complex.continuous_im.continuousAt.eventually_lt continuousAt_const hzR]
        with u hu
      have hmap := fun f : cartan ρ →ₐ[ℂ] B => ((hR u).1 hu).map f.toLinearMap
        f.toLinearMap.continuous_of_finiteDimensional
      refine (hmap φ).unique ((hmap ψ).congr_fun fun n => ?_)
      exact hφψ _ ((S.comap (cartan ρ).val).smul_mem (hψ i n) _)
  have hval : ∀ u ∉ Q i, φ (xiCartan ρ P K i u) = ψ (xiCartan ρ P K i u) := by
    intro u hu
    have h2 : IsRegular (fun z => ψ (xiCartan ρ P K i z)) (φ (xiResidue ρ i)) (Q i) := by
      rw [show φ (xiResidue ρ i) = ψ (xiResidue ρ i) by simp [xiResidue, h0]]
      exact hreg.map ψ (hPQ i)
    refine (hreg.map φ (hPQ i)).eq_of_monodromy_eq h2 (fun v hv => (hunit i v hv).map φ)
      (fun v hv => (hunit i v hv).map ψ) (hQ i) (fun v hv => ?_) hu
    rw [hreg.monodromy_map φ (hper hv), hreg.monodromy_map ψ (hper hv)]
    exact hs (hper hv)
  refine sub_eq_zero.1 (((h.xiElt_adapted i).map (φ.toLinearMap - ψ.toLinearMap)).eq_zero_of_value
    (hPQ i) (fun w hw => ?_) r)
  have hħ0 : ħ ≠ 0 := fun e => hħ 0 (by simp [e])
  rw [← map_evalSeq, evalSeq_resolvent]
  have := hval w hw
  simp only [xiCartan, map_add, map_one, map_smul, add_right_inj] at this
  rw [LinearMap.sub_apply, sub_eq_zero]
  exact smul_right_injective B hħ0 this

/-- The images of the `ξ_{i,r}` lie in a subalgebra containing the coefficients of the
monodromy. -/
theorem IsPoleBound.xiSeq_mem (h : IsPoleBound ρ P K)
    (hQ : ∀ i, Complex.IsNonCongruent (Q i : Set ℂ)) (hPQ : ∀ i, P i ⊆ Q i)
    (hunit : ∀ i, ∀ u ∉ Q i, IsUnit (xiCartan ρ P K i u)) (hħ : ∀ q : ℚ, ħ ≠ q)
    {S : Subalgebra ℂ A} (hψ : ∀ i n, (loopPsi ρ P K true i n : A) ∈ S) (i : I) (r : ℕ) :
    xiSeq ρ i r ∈ S :=
  h.cartan_le hQ hPQ hunit hħ hψ (xiElt ρ i r).2

/-- **The loop elements generate the currents of the Yangian.** -/
theorem IsPoleBound.xSeq_mem (h : IsPoleBound ρ P K)
    (hQ : ∀ i, Complex.IsNonCongruent (Q i : Set ℂ)) (hPQ : ∀ i, P i ⊆ Q i)
    (hunit : ∀ i, ∀ u ∉ Q i, IsUnit (xiCartan ρ P K i u)) (hħ : ∀ q : ℚ, ħ ≠ q)
    {S : Subalgebra ℂ A} (hψ : ∀ i n, (loopPsi ρ P K true i n : A) ∈ S)
    {c : Bool → I → ℂ} (hc : ∀ s i, c s i ≠ 0)
    (hX : ∀ s i k, loopX ρ P K c s i k ∈ S) (s : Bool) (i : I) (r : ℕ) : xSeq ρ s i r ∈ S := by
  classical
  have hcart := h.cartan_le hQ hPQ hunit hħ hψ
  have hP : Complex.IsNonCongruent (P i : Set ℂ) := fun a ha b hb =>
    hQ i a (hPQ i ha) b (hPQ i hb)
  have hη := sgn_eq_one_or s
  have hreg := h.isRegular_xiCartan i
  set g := gCartan ρ P K (sgn s) i
  have hg : ∀ p ∈ P i, AnalyticAt ℂ g p := fun p hp =>
    hreg.analyticAt_regProd hη (mem_regSet_of_mem hP hη hp)
  have hgu : ∀ p ∈ P i, IsUnit (g p) := fun p hp =>
    hreg.isUnit_regProd hη (mem_regSet_of_mem hP hη hp) fun n =>
      hunit i _ (mem_regSet_of_mem (hQ i) hη (hPQ i hp) n)
  have hfg : ∀ (f : ℂ[X]), ∀ p ∈ P i, AnalyticAt ℂ (fun u => f.eval (cycExp u) • g u) p :=
    fun f p hp => (f.differentiable.analyticAt _ |>.comp (analyticAt_cycExp p)).fun_smul (hg p hp)
  have hpoly : ∀ f : ℂ[X],
      applyFun ρ P K s i (fun u => ((f.eval (cycExp u) • g u : cartan ρ) : A)) ∈ S := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ =>
      simp only [eval_add, add_smul, Subalgebra.coe_add]
      rw [applyFun_add (fun p hp => analyticAt_incl (hfg f₁ p hp))
        (fun p hp => analyticAt_incl (hfg f₂ p hp))]
      exact S.add_mem h₁ h₂
    | monomial n b =>
      have e : (fun u => (((monomial n b).eval (cycExp u) • g u : cartan ρ) : A)) =
          fun u => b • (current ρ P K s i ((n : ℤ) : ℂ) u : A) := by
        funext u
        simp [current, g, cycExp, ← Complex.exp_nat_mul, smul_smul, mul_left_comm, mul_assoc]
      rw [e, applyFun_smul fun p hp => analyticAt_incl (h.analyticAt_current hP s _ hp)]
      refine S.smul_mem ?_ b
      have := S.smul_mem (hX s i n) (c s i * ħ)⁻¹
      rwa [loopX, inv_smul_smul₀ (mul_ne_zero (hc s i) fun e => hħ 0 (by simp [e]))] at this
  have hinj : ∀ p ∈ P i, ∀ q ∈ P i, cycExp p = cycExp q → p = q := by
    intro p hp q hq e
    obtain ⟨n, hn⟩ := cycExp_eq_one_iff.1 (show cycExp (p - q) = 1 by
      rw [sub_eq_add_neg, cycExp_add, cycExp_neg, e, mul_inv_cancel₀ (cycExp_ne_zero q)])
    simpa [hP p hp q hq n hn, sub_eq_zero] using hn
  have hpart : ∀ n, ∀ p ∈ P i, ∀ l, K ≤ n + l → xPart ρ P K s i p l ∈ S := by
    intro n
    induction n with
    | zero =>
      intro p _ l hl
      rw [xPart, part_eq_zero fun _ => by omega]
      exact S.zero_mem
    | succ n ih =>
      intro p hp l hl
      rcases le_or_gt K l with hKl | hlK
      · rw [xPart, part_eq_zero fun _ => hKl]
        exact S.zero_mem
      set E := fun q u => dslope cycExp q u
      have hE : ∀ q u, cycExp u - cycExp q = (u - q) * E q u := fun q u =>
        (sub_smul_dslope cycExp q u).symm
      have hEa : ∀ q, AnalyticAt ℂ (E q) q := fun q => analyticAt_dslope (analyticAt_cycExp q)
      set κ : ℂ → ℂ := fun u => ∏ q ∈ (P i).erase p, (cycExp u - cycExp q) ^ K
      have hκ : ∀ u, AnalyticAt ℂ κ u := fun u => Finset.analyticAt_fun_prod _ fun q _ =>
        ((analyticAt_cycExp u).sub analyticAt_const).fun_pow K
      set f : ℂ[X] := (∏ q ∈ (P i).erase p, (X - Polynomial.C (cycExp q)) ^ K) *
        (X - Polynomial.C (cycExp p)) ^ l
      have hf : ∀ u, f.eval (cycExp u) = κ u * (cycExp u - cycExp p) ^ l := fun u => by
        simp [f, κ, eval_prod]
      -- the product vanishes to order `K` at the other poles
      have hvan : ∀ q ∈ (P i).erase p, ∀ m < K,
          jet (fun u => f.eval (cycExp u) • g u) q m = 0 := by
        intro q hq m hm
        set H : ℂ → cartan ρ := fun u => (E q u ^ K *
          ((∏ q' ∈ ((P i).erase p).erase q, (cycExp u - cycExp q') ^ K) *
            (cycExp u - cycExp p) ^ l)) • g u
        have hH : AnalyticAt ℂ H q := ((hEa q).fun_pow K |>.mul
          ((Finset.analyticAt_fun_prod _ fun q' _ =>
              ((analyticAt_cycExp q).sub analyticAt_const).fun_pow K).mul
            (((analyticAt_cycExp q).sub analyticAt_const).fun_pow l))).fun_smul
          (hg q (Finset.mem_of_mem_erase hq))
        rw [show (fun u => f.eval (cycExp u) • g u) = fun u => (u - q) ^ K • H u from
          funext fun u => by
          simp only [hf, κ, H, smul_smul]
          rw [← Finset.mul_prod_erase _ _ hq, hE, mul_pow]
          congr 1
          ring]
        exact jet_pow_smul_eq_zero hH hm
      set H : ℂ → cartan ρ := fun u => (κ u * E p u ^ l) • g u
      have hH : AnalyticAt ℂ H p := ((hκ p).mul ((hEa p).fun_pow l)).fun_smul (hg p hp)
      have hF : (fun u => f.eval (cycExp u) • g u) = fun u => (u - p) ^ l • H u :=
        funext fun u => by
        simp only [hf, H, smul_smul, hE p u, mul_pow]
        congr 1
        ring
      have hne : κ p * E p p ^ l ≠ 0 := by
        refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun q hq => pow_ne_zero _ (sub_ne_zero.2
          fun e => Finset.ne_of_mem_erase hq
            (hinj p hp q (Finset.mem_of_mem_erase hq) e).symm)) (pow_ne_zero _ ?_)
        have hd : HasDerivAt cycExp (cycExp p * (2 * π * Complex.I)) p := by
          unfold cycExp
          exact ((hasDerivAt_id' p).const_mul (2 * π * Complex.I)).cexp.congr_deriv (by simp)
        simp [E, hd.deriv, cycExp_ne_zero, Real.pi_ne_zero]
      have hmem := hpoly f
      rw [applyFun, ← Finset.add_sum_erase _ _ hp, Finset.sum_eq_zero (s := (P i).erase p)
        (fun q hq => Finset.sum_eq_zero fun m hm => by
          rw [jet_incl (hfg f q (Finset.mem_of_mem_erase hq)), hvan q hq m (mem_range.1 hm),
            Subalgebra.coe_zero, zero_mul]), add_zero,
        ← Finset.add_sum_erase _ _ (mem_range.2 hlK)] at hmem
      have hrest : ∑ m ∈ (range K).erase l,
          jet (fun u => ((f.eval (cycExp u) • g u : cartan ρ) : A)) p m * xPart ρ P K s i p m ∈
            S := by
        refine S.sum_mem fun m hm => ?_
        rw [jet_incl (hfg f p hp)]
        rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hm) with hlt | hlt
        · rw [hF, jet_pow_smul_eq_zero hH hlt, Subalgebra.coe_zero, zero_mul]
          exact S.zero_mem
        · exact S.mul_mem (hcart (SetLike.coe_mem _)) (ih p hp m (by omega))
      have htop := S.sub_mem hmem hrest
      rw [add_sub_cancel_right, jet_incl (hfg f p hp), hF] at htop
      have hl' := jet_pow_smul hH l 0
      rw [add_zero, jet_zero] at hl'
      rw [hl'] at htop
      have hU : IsUnit (H p) := (hgu p hp).smul (Units.mk0 _ hne)
      have := S.mul_mem (hcart (hU.unit⁻¹ : (cartan ρ)ˣ).1.2) htop
      rwa [← mul_assoc, ← MulMemClass.coe_mul, IsUnit.val_inv_mul hU, OneMemClass.coe_one,
        one_mul] at this
  rw [(h s i).apply_eq_sum r]
  exact S.sum_mem fun p hp => S.sum_mem fun l _ =>
    S.smul_mem (hpart K p hp l (Nat.le_add_right K l)) _

end QuantumGroup.GTL
