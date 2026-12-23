/-
Generators of the polynomial ring paired with a nilpotent Lie algebra.
-/
import Canon.Lemmas.RingTheory.DerivationPairing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Nilpotent.Exp

/-!
# The polynomials as functions on the Lie algebra

In the setting of `DerivationPairing`, the polynomials are, through the exponential, exactly the
polynomial functions in the coordinates of the Lie algebra, and the matrix coefficients of a
faithful representation generate them.

## Main results

* `DerivationPairing.injective_evalHom`: a polynomial is determined by its values at the
  exponentials.
* `DerivationPairing.adjoin_coefficient_eq_top`: the matrix coefficients of a faithful
  finite-dimensional representation killed by the words of large weight generate.
* `DerivationPairing.exists_eq_sum_smul_pow`: a nilpotent element is a combination of the powers
  of its truncated exponential.
-/

noncomputable section

open MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

namespace DerivationPairing

universe u

variable {K : Type*} [Field K] [CharZero K]

/-- The powers of the truncated exponential of a nilpotent element. -/
theorem sum_smul_pow_pow {A : Type*} [Ring A] [Algebra K A] {N : A} {M : ℕ}
    (hN : N ^ (M + 1) = 0) (m : ℕ) :
    (∑ k ∈ Finset.range (M + 1), (k.factorial : K)⁻¹ • N ^ k) ^ m =
      ∑ k ∈ Finset.range (M + 1), ((k.factorial : K)⁻¹ * (m : K) ^ k) • N ^ k := by
  let : Module ℚ A := Module.compHom A (algebraMap ℚ K)
  have hsmul : ∀ (q : ℚ) (x : A), q • x = algebraMap ℚ K q • x := fun _ _ => rfl
  have hm : ∀ m : ℕ, (m • N) ^ (M + 1) = 0 := fun m => by rw [smul_pow, hN, smul_zero]
  have hexp : ∀ m : ℕ, IsNilpotent.exp (m • N) =
      ∑ k ∈ Finset.range (M + 1), ((k.factorial : K)⁻¹ * (m : K) ^ k) • N ^ k := fun m => by
    rw [IsNilpotent.exp_eq_sum (hm m)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hsmul, smul_pow, ← Nat.cast_smul_eq_nsmul K (m ^ k), smul_smul, map_inv₀, map_natCast,
      Nat.cast_pow]
  rw [← hexp m]
  have h1 : ∑ k ∈ Finset.range (M + 1), (k.factorial : K)⁻¹ • N ^ k = IsNilpotent.exp N := by
    simpa using (hexp 1).symm
  rw [h1]
  clear h1
  induction m with
  | zero => rw [pow_zero, zero_smul, IsNilpotent.exp_zero]
  | succ m ih =>
    rw [pow_succ, ih, succ_nsmul, IsNilpotent.exp_add_of_commute
      ((Commute.refl N).smul_left m) ⟨_, hm m⟩ ⟨_, hN⟩]

/-- A nilpotent element is a combination of the powers of its truncated exponential. -/
theorem exists_eq_sum_smul_pow (M : ℕ) : ∃ a : ℕ → K, ∀ {A : Type u} [Ring A] [Algebra K A] (N : A),
    N ^ (M + 1) = 0 →
      N = ∑ m ∈ Finset.range (M + 1),
        a m • (∑ k ∈ Finset.range (M + 1), (k.factorial : K)⁻¹ • N ^ k) ^ m := by
  classical
  let L : ℕ → Polynomial K := Lagrange.basis (Finset.range (M + 1)) fun m : ℕ => (m : K)
  refine ⟨fun m => (L m).derivative.eval 0, fun {A} _ _ N hN => ?_⟩
  have hsum : ∀ k ≤ M, ∑ m ∈ Finset.range (M + 1), (L m).derivative.eval 0 * (m : K) ^ k =
      if k = 1 then 1 else 0 := fun k hk => by
    have hdeg : (Polynomial.X ^ k : Polynomial K).degree < (Finset.range (M + 1)).card := by
      rw [Polynomial.degree_X_pow, Finset.card_range]
      exact_mod_cast Nat.lt_succ_of_le hk
    have h := congrArg (fun p : Polynomial K => p.derivative.eval 0)
      (Lagrange.eq_interpolate (v := fun m : ℕ => (m : K)) Nat.cast_injective.injOn hdeg)
    simp only [Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Lagrange.interpolate_apply, Polynomial.derivative_sum,
      Polynomial.derivative_C_mul, Polynomial.eval_finsetSum] at h
    calc
      _ = ∑ m ∈ Finset.range (M + 1), (m : K) ^ k * (L m).derivative.eval 0 :=
        Finset.sum_congr rfl fun m _ => mul_comm _ _
      _ = (k : K) * 0 ^ (k - 1) := h.symm
      _ = _ := by
        rcases k with _ | _ | k <;> simp
  simp only [sum_smul_pow_pow hN, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have h := hsum 0 le_rfl
    simp only [pow_zero, mul_one, zero_ne_one, if_false] at h
    rw [zero_add, pow_one] at hN
    simp only [zero_add, Finset.sum_range_one] at h ⊢
    simp [hN, h]
  rw [Finset.sum_eq_single 1]
  · have h := hsum 1 hM
    simp only [pow_one, if_true] at h
    simp [h]
  · intro k hk hk1
    have h := hsum k (by simpa [Nat.lt_succ_iff] using hk)
    rw [if_neg hk1] at h
    rw [Finset.sum_congr rfl fun m _ => mul_left_comm _ _ _, ← Finset.mul_sum, h, mul_zero,
      zero_smul]
  · intro h1
    exact absurd (by simp [hM]) h1

variable {σ : Type*} [Fintype σ] {n : Type*} [LieRing n] [LieAlgebra K n]
  {ρ : n →ₗ⁅K⁆ Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
  {h : σ → ℕ} {b : Module.Basis σ K n}

variable (ρ h) in
/-- A polynomial as a function on the Lie algebra, through the exponential. -/
def evalHom : MvPolynomial σ K →ₐ[K] n → K :=
  AlgHom.ofLinearMap (LinearMap.pi fun x => (expEval ρ h x).toLinearMap)
    (by ext x; simp) (fun f g => by ext x; simp)

omit [Fintype σ] [CharZero K] in
/-- The values of `evalHom`. -/
theorem evalHom_apply (f : MvPolynomial σ K) (x : n) : evalHom ρ h f x = expEval ρ h x f :=
  rfl

variable [DecidableEq σ]
  (hdeg : ∀ i j, ∀ a ∈ (ρ (b i) (X j)).support, Finsupp.weight h a + h i ≤ h j)
  (hpos : ∀ i, 0 < h i) (hδ : ∀ i j, constantCoeff (ρ (b i) (X j)) = if i = j then 1 else 0)

include hdeg hpos hδ

/-- A polynomial is determined by its values at the exponentials. -/
theorem injective_evalHom : Function.Injective (evalHom ρ h) :=
  (injective_iff_map_eq_zero _).2 fun _ hf =>
    eq_zero_of_forall_expEval_eq_zero hdeg hpos hδ fun x => congrFun hf x

omit hδ [DecidableEq σ] in
/-- The value at the exponential is polynomial in the coordinates. -/
theorem evalHom_mem_adjoin_repr (f : MvPolynomial σ K) :
    evalHom ρ h f ∈ Algebra.adjoin K (Set.range fun i (x : n) => b.repr x i) := by
  set C := Algebra.adjoin K (Set.range fun i (x : n) => b.repr x i)
  have hpow : ∀ (k : ℕ) (u : UniversalEnvelopingAlgebra K n),
      (fun x => pairing ρ f (u * UniversalEnvelopingAlgebra.ι K x ^ k)) ∈ C := by
    intro k
    induction k with
    | zero =>
      intro u
      simp only [pow_zero, mul_one]
      exact C.algebraMap_mem (pairing ρ f u)
    | succ k ih =>
      intro u
      have hsplit : (fun x => pairing ρ f (u * UniversalEnvelopingAlgebra.ι K x ^ (k + 1))) =
          ∑ i, (fun x => b.repr x i) * fun x =>
            pairing ρ f (u * UniversalEnvelopingAlgebra.ι K (b i) *
              UniversalEnvelopingAlgebra.ι K x ^ k) := by
        funext x
        rw [Finset.sum_apply, pow_succ']
        simp only [Pi.mul_apply]
        generalize UniversalEnvelopingAlgebra.ι K x ^ k = w
        conv_lhs => rw [← b.sum_repr x, map_sum, Finset.sum_mul, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul,
          mul_assoc]
      rw [hsplit]
      exact sum_mem fun i _ => mul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) (ih _)
  have hN := mem_shiftDegLE_self h f
  have hfun : evalHom ρ h f = ∑ k ∈ Finset.range (f.support.sup (Finsupp.weight h) + 1),
      (k.factorial : K)⁻¹ • fun x => pairing ρ f (1 * UniversalEnvelopingAlgebra.ι K x ^ k) := by
    funext x
    simp [evalHom_apply, expEval_apply hdeg hpos x hN, Finset.sum_apply,
      -UniversalEnvelopingAlgebra.ι_apply]
  rw [hfun]
  exact sum_mem fun k _ => C.smul_mem (hpow k 1) _

/-- Preimages of the coordinates generate. -/
theorem adjoin_eq_top_of_coordinates {G : Set (MvPolynomial σ K)}
    (hG : ∀ j, (fun x => b.repr x j) ∈ (Algebra.adjoin K G).map (evalHom ρ h)) :
    Algebra.adjoin K G = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  have hle : Algebra.adjoin K (Set.range fun i (x : n) => b.repr x i) ≤
      (Algebra.adjoin K G).map (evalHom ρ h) :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hG i)
  obtain ⟨g, hg, hgf⟩ := Subalgebra.mem_map.1 (hle (evalHom_mem_adjoin_repr hdeg hpos f))
  exact injective_evalHom hdeg hpos hδ hgf ▸ hg

/-- The matrix coefficients of the exponential in a faithful representation killed by the words
of large weight generate the polynomials. -/
theorem adjoin_coefficient_eq_top {V : Type u} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (τ : n →ₗ⁅K⁆ Module.End K V) (hinj : Function.Injective τ) {M : ℕ}
    (hτ : ∀ l : List σ, M < (l.map h).sum → (l.map fun i => τ (b i)).prod = 0)
    {G : Set (MvPolynomial σ K)}
    (hG : ∀ (φ : Module.Dual K V) (v : V), ∃ f ∈ G, ∀ x : n, expEval ρ h x f =
      φ (∑ k ∈ Finset.range (M + 1), (k.factorial : K)⁻¹ • (τ x ^ k) v)) :
    Algebra.adjoin K G = ⊤ := by
  classical
  set S := (Algebra.adjoin K G).map (evalHom ρ h)
  let E : n → Module.End K V := fun x =>
    ∑ k ∈ Finset.range (M + 1), (k.factorial : K)⁻¹ • τ x ^ k
  let bV := Module.finBasis K V
  have hE : ∀ (m : ℕ) (φ : Module.Dual K V) (v : V), (fun x => φ ((E x ^ m) v)) ∈ S := by
    intro m
    induction m with
    | zero =>
      intro φ v
      simp only [pow_zero, Module.End.one_apply]
      exact S.algebraMap_mem (φ v)
    | succ m ih =>
      intro φ v
      have hsplit : (fun x => φ ((E x ^ (m + 1)) v)) =
          ∑ i, (fun x => bV.coord i (E x v)) * fun x => φ ((E x ^ m) (bV i)) := by
        funext x
        rw [pow_succ, Module.End.mul_apply]
        conv_lhs => rw [← bV.sum_repr (E x v)]
        rw [map_sum, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, map_smul, smul_eq_mul]
        rfl
      rw [hsplit]
      refine sum_mem fun i _ => mul_mem ?_ (ih _ _)
      obtain ⟨f, hfG, hf⟩ := hG (bV.coord i) v
      refine ⟨f, Algebra.subset_adjoin hfG, funext fun x => ?_⟩
      simpa [E, LinearMap.sum_apply, evalHom_apply] using hf x
  obtain ⟨a, ha⟩ := exists_eq_sum_smul_pow.{u} (K := K) M
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (τ : n →ₗ[K] Module.End K V)
    (LinearMap.ker_eq_bot.2 hinj)
  refine adjoin_eq_top_of_coordinates hdeg hpos hδ fun j => ?_
  let L : Module.End K V →ₗ[K] K := (b.coord j) ∘ₗ g
  have hL : (fun x => b.repr x j) = ∑ m ∈ Finset.range (M + 1), a m • ∑ p,
      L (bV.end p) • fun x => bV.coord p.1 ((E x ^ m) (bV p.2)) := by
    funext x
    have hx : b.repr x j = L (τ x) := by
      change b.repr x j = b.coord j ((g.comp (τ : n →ₗ[K] Module.End K V)) x)
      rw [hg]
      rfl
    rw [hx, ha (τ x) (pow_eq_zero_of_words hpos τ hτ (Nat.lt_succ_self M) x), map_sum,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, Pi.smul_apply, Finset.sum_apply]
    congr 1
    conv_lhs => rw [← bV.end.sum_repr (E x ^ m), map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    congr 1
    simp [Module.Basis.end, Matrix.stdBasis, LinearMap.toMatrix_apply]
  rw [hL]
  exact sum_mem fun m _ => S.smul_mem (sum_mem fun p _ => S.smul_mem (hE m _ _) _) _

end DerivationPairing

end
