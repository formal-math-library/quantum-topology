/-
The push-forwards of equal factors as an exponential sequence.
-/
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.PushPolynomial
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.ExpSeq

/-!
# Equal factors

The push-forward `K(W_1, …, W_m)` of `kappaPush` does not depend on the order of the factors.
So for equal factors `K(W, …, W) / m!` is the exponential sequence of the classes `κ(W^(i+1))`,
and a homomorphism that sends these to sums sends it to the product.

## Main definitions

* `StableMappingClass.Recon.kappaSeries M g n w m`: the term `K(w, …, w) / m!`.

## Main results

* `StableMappingClass.Recon.kappaPush_comp_perm`: symmetry.
* `StableMappingClass.Recon.isExpSeq_kappaSeries`: the recursion.
* `StableMappingClass.Recon.pullback_kappaSeries_eq`, `pullback_kappaSeries_sum`,
  `pullback_kappaSeries_forget`: pullbacks.
-/

open AlgebraicTopology ModuliIntersectionData Polynomial Finset

noncomputable section

namespace StableMappingClass.Recon

variable (M : ModuliIntersectionData.{1}) {g n : ℕ}

/-- The term `K(w, …, w) / m!` of the series of a translation. -/
def kappaSeries (g n : ℕ) (w : ℂ[X]) (m : ℕ) : ComplexCohomology (M.space g n) :=
  ((m.factorial : ℂ))⁻¹ • kappaPush M g n m fun _ => w

variable {M}

/-- The recursion of `kappaPush`. -/
theorem kappaPush_snoc (m : ℕ) (W : Fin m → ℂ[X]) (a : ℂ[X]) :
    kappaPush M g n (m + 1) (Fin.snoc W a) = kappaPush M g n m W * kappaPoly M g n a +
      ∑ i, kappaPush M g n m (Function.update W i (W i * a)) := by
  rw [kappaPush, Fin.init_snoc, Fin.snoc_last]

variable (hc : ∀ (w : ℂ[X]) (x : ComplexCohomology (M.space g n)), Commute (kappaPoly M g n w) x)

include hc

/-- The last two factors may be exchanged. -/
theorem kappaPush_snoc_snoc (m : ℕ) (Y : Fin m → ℂ[X]) (a b : ℂ[X]) :
    kappaPush M g n (m + 1 + 1) (Fin.snoc (Fin.snoc Y a : Fin (m + 1) → ℂ[X]) b) =
      kappaPush M g n (m + 1 + 1) (Fin.snoc (Fin.snoc Y b : Fin (m + 1) → ℂ[X]) a) := by
  have e : ∀ a b : ℂ[X],
      kappaPush M g n (m + 1 + 1) (Fin.snoc (Fin.snoc Y a : Fin (m + 1) → ℂ[X]) b) =
        kappaPush M g n m Y * (kappaPoly M g n a * kappaPoly M g n b + kappaPoly M g n (a * b)) +
          (∑ i, kappaPush M g n m (Function.update Y i (Y i * a)) * kappaPoly M g n b +
            ∑ i, kappaPush M g n m (Function.update Y i (Y i * b)) * kappaPoly M g n a) +
          (∑ i, ∑ j, kappaPush M g n m (Function.update (Function.update Y i (Y i * b)) j
              (Function.update Y i (Y i * b) j * a)) +
            ∑ i, kappaPush M g n m (Function.update Y i (Y i * (a * b)))) := fun a b => by
    rw [kappaPush_snoc (m + 1), kappaPush_snoc m, Fin.sum_univ_castSucc]
    have h1 : ∀ i, kappaPush M g n (m + 1)
        (Function.update (Fin.snoc Y a : Fin (m + 1) → ℂ[X]) i.castSucc (Y i * b)) =
          kappaPush M g n m (Function.update Y i (Y i * b)) * kappaPoly M g n a +
            ∑ j, kappaPush M g n m (Function.update (Function.update Y i (Y i * b)) j
              (Function.update Y i (Y i * b) j * a)) := fun i => by
      rw [← Fin.snoc_update, kappaPush_snoc]
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.update_snoc_last]
    rw [Finset.sum_congr rfl fun i _ => h1 i, kappaPush_snoc m Y (a * b)]
    simp only [Finset.sum_add_distrib, add_mul, mul_add, Finset.sum_mul, mul_assoc]
    abel
  rw [e, e, (hc a _).eq, mul_comm a b]
  refine congrArg₂ (fun x y => x + y) (congrArg₂ (fun x y => x + y) rfl (add_comm _ _)) ?_
  refine congrArg₂ (fun x y => x + y) ?_ rfl
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ ?_
    rcases eq_or_ne i j with rfl | hij
    · simp only [Function.update_idem, Function.update_self]
      rw [mul_right_comm]
    · rw [Function.update_of_ne hij, Function.update_of_ne hij.symm,
        Function.update_comm hij]

/-- **The push-forward does not depend on the order of the factors.** -/
theorem kappaPush_comp_perm (m : ℕ) (σ : Equiv.Perm (Fin m)) (W : Fin m → ℂ[X]) :
    kappaPush M g n m (W ∘ σ) = kappaPush M g n m W := by
  induction m with
  | zero => rw [show W ∘ σ = W from funext fun i => i.elim0]
  | succ m ih =>
    have hgen : σ ∈ Submonoid.closure
        (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hgen using Submonoid.closure_induction generalizing W with
    | one => rfl
    | mul x y _ _ hx hy =>
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hy, hx]
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨Y, a, rfl⟩ : ∃ Y a, W = Fin.snoc Y a := ⟨Fin.init W, W (Fin.last m),
        (Fin.snoc_init_self W).symm⟩
      by_cases hi : (i : ℕ) + 1 < m
      · let j : Fin m := ⟨(i : ℕ) + 1, hi⟩
        have hs : i.succ = j.castSucc := Fin.ext (by simp [j])
        have hcomp : (Fin.snoc Y a : Fin (m + 1) → ℂ[X]) ∘ Equiv.swap i.castSucc i.succ =
            Fin.snoc (Y ∘ Equiv.swap i j) a := by
          funext k
          refine Fin.lastCases ?_ (fun l => ?_) k
          · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last i).ne'
              (by rw [hs]; exact (Fin.castSucc_lt_last j).ne'), Fin.snoc_last, Fin.snoc_last]
          · rw [Function.comp_apply, hs, (Fin.castSucc_injective m).swap_apply, Fin.snoc_castSucc,
              Fin.snoc_castSucc, Function.comp_apply]
        rw [hcomp, kappaPush_snoc, kappaPush_snoc, ih]
        refine congrArg _ (Fintype.sum_equiv (Equiv.swap i j) _ _ fun k => ?_)
        rw [← ih (Equiv.swap i j) (Function.update Y (Equiv.swap i j k) _),
          Function.update_comp_equiv]
        simp
      · obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by have := i.2; omega⟩
        obtain rfl : i = Fin.last m := Fin.ext (by have := i.2; simp; omega)
        obtain ⟨Z, b, rfl⟩ : ∃ Z b, Y = Fin.snoc Z b := ⟨Fin.init Y, Y (Fin.last m),
          (Fin.snoc_init_self Y).symm⟩
        simp only [Fin.succ_last]
        rw [kappaPush_snoc_snoc hc m Z b a]
        refine congrArg _ (funext fun k => ?_)
        refine Fin.lastCases ?_ (fun l => ?_) k
        · simp
        · refine Fin.lastCases ?_ (fun p => ?_) l
          · simp
          · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
              (fun h => (Fin.castSucc_lt_last p).ne (Fin.castSucc_injective _ h))
              (Fin.castSucc_lt_last _).ne]
            simp

/-- All factors but one equal. -/
theorem kappaPush_const_snoc (m : ℕ) (w u : ℂ[X]) :
    kappaPush M g n (m + 1) (Fin.snoc (fun _ => w) u) =
      ∑ p ∈ antidiagonal m, ((m.factorial : ℂ) / p.2.factorial) •
        (kappaPoly M g n (w ^ p.1 * u) * kappaPush M g n p.2 fun _ => w) := by
  induction m generalizing u with
  | zero =>
    rw [kappaPush_snoc, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [kappaPush]
  | succ m ih =>
    rw [kappaPush_snoc, Finset.Nat.sum_antidiagonal_succ]
    simp only [pow_zero, one_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [div_self (by exact_mod_cast (Nat.factorial_ne_zero _)), one_smul, (hc u _).eq]
    · have e : ∀ i : Fin (m + 1),
          kappaPush M g n (m + 1) (Function.update (fun _ => w) i (w * u)) =
            kappaPush M g n (m + 1) (Fin.snoc (fun _ => w) (w * u)) := fun i => by
        rw [← kappaPush_comp_perm hc (m + 1) (Equiv.swap i (Fin.last m))]
        refine congrArg _ (funext fun k => ?_)
        refine Fin.lastCases ?_ (fun l => ?_) k
        · simp
        · rw [Function.comp_apply, Fin.snoc_castSucc]
          refine Function.update_of_ne ?_ _ _
          intro h
          exact (Fin.castSucc_lt_last l).ne ((Equiv.swap_apply_eq_iff.1 h).trans (by simp))
      rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ih, ← Nat.cast_smul_eq_nsmul ℂ, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_div_assoc, pow_succ, mul_assoc]

/-- **The terms are the exponential sequence of `κ(w^(i+1))`.** -/
theorem isExpSeq_kappaSeries (w : ℂ[X]) :
    IsExpSeq (fun i => kappaPoly M g n (w ^ (i + 1))) (kappaSeries M g n w) where
  zero := by simp [kappaSeries, kappaPush]
  succ m := by
    rw [kappaSeries, smul_smul, show (fun _ : Fin (m + 1) => w) = Fin.snoc (fun _ => w) w from
      funext fun k => by refine Fin.lastCases ?_ (fun l => ?_) k <;> simp,
      kappaPush_const_snoc hc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [kappaSeries, mul_smul_comm, smul_smul, pow_succ]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul]
    have h1 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have h2 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    field_simp

variable {X : Type 1} [TopologicalSpace X] (φ : C(X, M.space g n))

/-- A map that keeps the classes `κ` keeps the terms. -/
theorem pullback_kappaSeries_eq {g' n' : ℕ} (ψ : C(M.space g' n', M.space g n))
    (hc' : ∀ (w : ℂ[X]) (x : ComplexCohomology (M.space g' n')),
      Commute (kappaPoly M g' n' w) x)
    (h : ∀ w, ComplexCohomology.pullback ψ (kappaPoly M g n w) = kappaPoly M g' n' w)
    (w : ℂ[X]) (m : ℕ) :
    ComplexCohomology.pullback ψ (kappaSeries M g n w m) = kappaSeries M g' n' w m := by
  have h1 := (isExpSeq_kappaSeries hc w).map (ComplexCohomology.pullback ψ)
  simp only [h] at h1
  exact congrFun (h1.unique (isExpSeq_kappaSeries hc' w)) m

/-- A map that makes the classes `κ` sums makes the terms products. -/
theorem pullback_kappaSeries_sum {g₁ n₁ g₂ n₂ : ℕ} (a : C(X, M.space g₁ n₁))
    (b : C(X, M.space g₂ n₂))
    (hc₁ : ∀ (w : ℂ[X]) (x : ComplexCohomology (M.space g₁ n₁)),
      Commute (kappaPoly M g₁ n₁ w) x)
    (hc₂ : ∀ (w : ℂ[X]) (x : ComplexCohomology (M.space g₂ n₂)),
      Commute (kappaPoly M g₂ n₂ w) x)
    (hb : ∀ (w : ℂ[X]) (x : ComplexCohomology X),
      Commute (ComplexCohomology.pullback b (kappaPoly M g₂ n₂ w)) x)
    (h : ∀ w, ComplexCohomology.pullback φ (kappaPoly M g n w) =
      ComplexCohomology.pullback a (kappaPoly M g₁ n₁ w) +
        ComplexCohomology.pullback b (kappaPoly M g₂ n₂ w)) (w : ℂ[X]) (m : ℕ) :
    ComplexCohomology.pullback φ (kappaSeries M g n w m) =
      ∑ p ∈ antidiagonal m, ComplexCohomology.pullback a (kappaSeries M g₁ n₁ w p.1) *
        ComplexCohomology.pullback b (kappaSeries M g₂ n₂ w p.2) := by
  have h1 := (isExpSeq_kappaSeries hc w).map (ComplexCohomology.pullback φ)
  simp only [h] at h1
  exact congrFun (h1.unique (((isExpSeq_kappaSeries hc₁ w).map (ComplexCohomology.pullback a)).mul
    ((isExpSeq_kappaSeries hc₂ w).map (ComplexCohomology.pullback b)) fun i x => hb _ x)) m

/-- **Forgetting a point** multiplies the series by `1 - w(ψ)`. -/
theorem pullback_kappaSeries_forget {g' n' : ℕ} (ψ : C(M.space g' n', M.space g n))
    (hc' : ∀ (w : ℂ[X]) (x : ComplexCohomology (M.space g' n')),
      Commute (kappaPoly M g' n' w) x)
    {c : ComplexCohomology (M.space g' n')}
    (hψ : ∀ x : ComplexCohomology (M.space g' n'), Commute c x)
    (h : ∀ w, ComplexCohomology.pullback ψ (kappaPoly M g n w) =
      kappaPoly M g' n' w - aeval c w)
    (w : ℂ[X]) (m : ℕ) :
    ComplexCohomology.pullback ψ (kappaSeries M g n w m) =
      ∑ p ∈ antidiagonal m, kappaSeries M g' n' w p.1 *
        (if p.2 = 0 then 1 else if p.2 = 1 then -aeval c w else 0) := by
  have h1 := (isExpSeq_kappaSeries hc w).map (ComplexCohomology.pullback ψ)
  simp only [h, map_pow, sub_eq_add_neg] at h1
  exact congrFun (h1.unique ((isExpSeq_kappaSeries hc' w).mul (isExpSeq_one_neg (aeval c w))
    fun i x => ((commute_aeval hψ w x).pow_left _).neg_left)) m

end StableMappingClass.Recon
