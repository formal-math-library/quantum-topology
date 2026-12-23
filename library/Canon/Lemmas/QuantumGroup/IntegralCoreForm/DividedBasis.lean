import Canon.Lemmas.QuantumGroup.CartanProduct
import Canon.Lemmas.QuantumGroup.CartanQValues
import Canon.Lemmas.QuantumGroup.IntegralCoreForm.CartanBasis
import Canon.Lemmas.QuantumGroup.IntegralCoreForm.SquareRoots
import Canon.Lemmas.QuantumGroup.KBinomialLusztig
import Canon.Lemmas.QuantumGroup.PBW.Assembly
import Canon.Lemmas.QuantumGroup.PBW.DividedBasis
import Canon.Lemmas.QuantumGroup.PBW.Theorem
import Canon.Lemmas.QuantumGroup.UhIntegral.Generic
import Canon.Lemmas.RootSystem.LongestWords
import Canon.QuantumGroup.PBWDividedElement
import Mathlib.RingTheory.Flat.Basic

/-!
# The elements `e(n, δ)` of a quantum group are linearly independent

For a longest reduced word the ordered monomials in the root vectors and the elements `K_μ` give a
basis of the quantum group over `k(v)`. As the elements `Q(n, δ)` of the Cartan part are linearly
independent, so are the elements `e(n, δ) = F^(n₁) K_(n₁) Q(n₂, δ) E^(n₃)` of Habiro and Lê. The
extension `Ã` of `A = ℤ[v, v⁻¹]` by the square roots of the cyclotomic values is flat, so they stay
linearly independent in `Ã ⊗ U`.

## Main results

* `QuantumGroup.Uq.linearIndependent_pbwDividedElement`: over `k(v)`.
* `QuantumGroup.Uq.linearIndependent_one_tmul_pbwDividedElement`: over `Ã`.
* `QuantumGroup.Uq.pbwDividedElement_pos`: the elements `e(n, δ)` that are monomials in the `E_γ`.
* `LinearIndependent.smul_mem_span_smul_iff`: the multiples of the vectors `e i` of a linearly
  independent family that lie in the span of the vectors `s i • e i`.
-/

noncomputable section

open AddMonoidAlgebra TensorProduct

/-- In the span of the multiples `s i • e i` of linearly independent vectors the multiple `c • e i`
lies exactly when `s i` divides `c`. -/
theorem LinearIndependent.smul_mem_span_smul_iff {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {e : ι → M} (he : LinearIndependent R e) (s : ι → R) (i : ι) (c : R) :
    c • e i ∈ Submodule.span R (Set.range fun j => s j • e j) ↔ s i ∣ c := by
  classical
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h
    have h1 : ∑ j ∈ a.support, Finsupp.single j (a j * s j) = Finsupp.single i c := by
      refine he ?_
      rw [map_sum, Finsupp.linearCombination_single, ← ha, Finsupp.sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Finsupp.linearCombination_single, mul_smul]
    have h2 := DFunLike.congr_fun h1 i
    rw [Finsupp.finsetSum_apply, Finsupp.single_eq_same] at h2
    simp only [Finsupp.single_apply, Finset.sum_ite_eq'] at h2
    split_ifs at h2
    · exact ⟨a i, by rw [← h2, mul_comm]⟩
    · exact h2 ▸ dvd_zero _
  · rintro ⟨c, rfl⟩
    rw [mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

namespace QuantumGroup.Uq

variable {I : Type*} [Fintype I]

/-- The coordinates of an element `f_a K_μ Q e_c`, where `Q` is a Laurent polynomial in the `K_j`,
in a basis of elements `f_n K_μ e_m`. -/
theorem constr_mul_ofLaurent {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {κ κ' : Type*}
    {f : κ → Uq k q (RootDatum.rootLattice C)} {e : κ' → Uq k q (RootDatum.rootLattice C)}
    (b : Module.Basis (κ × (I →₀ ℤ) × κ') k (Uq k q (RootDatum.rootLattice C)))
    (hb : ∀ n μ m, b (n, μ, m) = f n * K k q (RootDatum.rootLattice C) μ * e m)
    (a : κ) (c : κ') (μ : I →₀ ℤ) (Q : AddMonoidAlgebra k (I → ℤ)) :
    b.constr k (fun p => Finsupp.single (p.1, p.2.2) (single (⇑p.2.1) (1 : k)))
        (f a * K k q (RootDatum.rootLattice C) μ * ofLaurent k q C Q * e c) =
      Finsupp.single (a, c) (single (⇑μ) 1 * Q) := by
  induction Q using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, mul_add, add_mul, map_add, hx, hy, mul_add, Finsupp.single_add]
  | single ν r =>
    rw [ofLaurent, lift_single, mul_smul_comm, smul_mul_assoc, map_smul]
    change r • b.constr k _ (f a * K k q (RootDatum.rootLattice C) μ *
      K k q (RootDatum.rootLattice C) ((Finsupp.linearEquivFunOnFinite ℤ ℤ I).symm ν) * e c) = _
    rw [mul_assoc (f a), K_mul_K, ← hb, Module.Basis.constr_basis, Finsupp.smul_single,
      smul_single, single_mul_single, smul_eq_mul, mul_one, one_mul]
    rfl

variable [DecidableEq I]

/-- For a longest word the ordered monomials in the divided powers of the root vectors, with the
`K_μ` between them, are a basis of the quantum group. -/
theorem exists_basis_dividedMonomial (k : Type*) [Field k] {q : kˣ} {C : CartanDatum I}
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I} (hw : C.IsLongestWord w) :
    ∃ b : Module.Basis ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) k
        (Uq k q (RootDatum.rootLattice C)),
      ∀ n μ m, b (n, μ, m) = negDividedMonomial k q C w n *
        K k q (RootDatum.rootLattice C) μ * posDividedMonomial k q C w m := by
  obtain ⟨-, -, ⟨hE, hEs⟩, hF, hFs⟩ :=
    linearIndependent_pbwMonomial (k := k) (q := q) hw.isFiniteType hq hw
  have hc : ∀ n : Fin w.length → ℕ,
      (∏ r, Ring.inverse (qFactorial (q ^ C.d (w.get r)) (n r))) ≠ 0 := fun n =>
    Finset.prod_ne_zero_iff.mpr fun r _ => by
      rw [Ring.inverse_eq_inv']
      exact inv_ne_zero (KBinomial.qFactorial_ne_zero (pow_d_ne_one hq (w.get r)) (n r))
  obtain ⟨h1, h2⟩ := linearIndependent_and_span_of_eq_smul
    (y := posDividedMonomial k q C w) _ hc (fun n => pbwDividedE_eq_smul q C _ _ _ _ w n) hE
  obtain ⟨h3, h4⟩ := linearIndependent_and_span_of_eq_smul
    (y := negDividedMonomial k q C w) _ hc (fun n => pbwDividedF_eq_smul q C _ _ _ _ w n) hF
  exact (exists_basis_of_span_eq k q _ _ _ h1 (h2.trans hEs) h3 (h4.trans hFs)).2.2

variable {k : Type*} [Field k] {C : CartanDatum I} {w : List I}

omit [Fintype I] [DecidableEq I] in
/-- Multiplication with a monomial keeps Laurent polynomials linearly independent. -/
theorem linearIndependent_single_mul {ι : Type*} {Q : ι → AddMonoidAlgebra k (I → ℤ)}
    (hQ : LinearIndependent k Q) (μ : I → ℤ) :
    LinearIndependent k fun i => single μ (1 : k) * Q i :=
  hQ.map' (LinearMap.mulLeft k (single μ 1)) (LinearMap.ker_eq_bot.2 fun x y hxy => by
    have h : single (-μ) (1 : k) * (single μ 1 * x) = single (-μ) (1 : k) * (single μ 1 * y) :=
      congrArg _ hxy
    rwa [← mul_assoc, ← mul_assoc, single_mul_single, neg_add_cancel, one_mul, ← one_def, one_mul,
      one_mul] at h)

/-- **The elements `e(n, δ)` of a longest word are linearly independent** over `k(v)`, in
characteristic other than `2`. -/
theorem linearIndependent_pbwDividedElement (h2 : (2 : k) ≠ 0) (hw : C.IsLongestWord w) :
    LinearIndependent (RatFunc k)
      fun p : ((Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ)) × (I → Fin 2) =>
        pbwDividedElement k C w p.1 p.2 := by
  have hv : ∀ n : ℕ, n ≠ 0 → (Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero) ^ n ≠ 1 :=
    fun n hn => by simpa using pow_pow_ne_one_of_eq_X _ rfl one_ne_zero n hn
  obtain ⟨b, hb⟩ := exists_basis_dividedMonomial (RatFunc k) hv hw
  have h : ∀ p : ((Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ)) × (I → Fin 2),
      b.constr (RatFunc k)
          (fun p => Finsupp.single (p.1, p.2.2) (single (⇑p.2.1) (1 : RatFunc k)))
          (pbwDividedElement k C w p.1 p.2) =
        Finsupp.single (p.1.1, p.1.2.2) (single (⇑(∑ j, p.1.1 j • C.wordRoot w j)) 1 *
          HabiroLe.cartanQ k C.d p.1.2.1 p.2) := fun p => by
    rw [pbwDividedElement, pbwCartan, prod_ofFn_K_pow]
    exact constr_mul_ofLaurent b hb _ _ _ _
  have hli := Finsupp.linearIndependent_single (R := RatFunc k)
    (φ := fun _ : (Fin w.length → ℕ) × (Fin w.length → ℕ) => (I → ℕ) × (I → Fin 2)) _
    fun i => linearIndependent_single_mul
      (HabiroLe.linearIndependent_cartanQ h2 fun j => (C.d_pos j).ne')
      (⇑(∑ j, i.1 j • C.wordRoot w j))
  refine LinearIndependent.of_comp (b.constr (RatFunc k)
    fun p => Finsupp.single (p.1, p.2.2) (single (⇑p.2.1) (1 : RatFunc k))) ?_
  have hcomp := hli.comp
    (fun p : ((Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ)) × (I → Fin 2) =>
      ⟨(p.1.1, p.1.2.2), (p.1.2.1, p.2)⟩) ?_
  · simpa only [Function.comp_def, h] using hcomp
  rintro ⟨⟨a, b, c⟩, d⟩ ⟨⟨a', b', c'⟩, d'⟩ hp
  simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at hp
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hp
  rfl

/-- The elements `e(n, δ)` with `n = 0` in the first two blocks and `δ = 0` are the ordered monomials
in the divided powers of the root vectors `E_γ`. -/
theorem pbwDividedElement_pos (k : Type*) [Field k] (C : CartanDatum I) (w : List I)
    (m : Fin w.length → ℕ) :
    pbwDividedElement k C w (0, 0, m) 0 =
      posDividedMonomial (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C w m := by
  have hQ : HabiroLe.cartanQ k C.d 0 0 = 1 := by
    rw [HabiroLe.cartanQ_zero]
    rfl
  simp [pbwDividedElement, hQ, negDividedMonomial, pbwCartan, dividedPowerB]

/-- In characteristic `0` the ring `A = ℤ[v, v⁻¹]` is a subring of `k(v)`. -/
theorem eval₂_X_injective (k : Type*) [Field k] [CharZero k] :
    Function.Injective (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc k))
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨N, P, hP⟩ := LaurentPolynomial.exists_T_pow a
  have hcomp : (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc k))
        (Units.mk0 RatFunc.X RatFunc.X_ne_zero)).comp Polynomial.toLaurent =
      (algebraMap (Polynomial k) (RatFunc k)).comp (Polynomial.mapRingHom (Int.castRingHom k)) := by
    refine Polynomial.ringHom_ext (fun r => ?_) ?_
    · simp
    · simp [LaurentPolynomial.eval₂_T, RatFunc.algebraMap_X]
  have h0 : algebraMap (Polynomial k) (RatFunc k) (P.map (Int.castRingHom k)) = 0 :=
    (RingHom.congr_fun hcomp P).symm.trans (by simp [hP, ha])
  rw [map_eq_zero_iff _ (RatFunc.algebraMap_injective k),
    Polynomial.map_eq_zero_iff (Int.castRingHom k).injective_int] at h0
  rw [h0, map_zero] at hP
  exact (mul_eq_zero.1 hP.symm).resolve_right (LaurentPolynomial.isUnit_T (N : ℤ)).ne_zero

/-- The elements `e(n, δ)` of a longest word are linearly independent over `Ã` in the extension of
the quantum group to `Ã`, if `A = ℤ[v, v⁻¹]` is a subring of `k(v)`. -/
theorem linearIndependent_one_tmul_pbwDividedElement (h2 : (2 : k) ≠ 0)
    [Algebra (LaurentPolynomial ℤ) (RatFunc k)]
    (hA : Function.Injective (algebraMap (LaurentPolynomial ℤ) (RatFunc k)))
    (hw : C.IsLongestWord w) :
    LinearIndependent CyclotomicSqrtExtension
      fun p : ((Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ)) × (I → Fin 2) =>
        (1 : CyclotomicSqrtExtension) ⊗ₜ[LaurentPolynomial ℤ] pbwDividedElement k C w p.1 p.2 := by
  have := CyclotomicSqrtExtension.free
  refine Module.Flat.linearIndependent_one_tmul
    ((linearIndependent_pbwDividedElement h2 hw).restrict_scalars fun x y hxy => hA ?_)
  simpa [Algebra.smul_def] using hxy

end QuantumGroup.Uq
