/-
Operators of first order with exact symbol, and fields with an odd variable.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Convergence.SmoothlyMaps
import Canon.Lemmas.RefinedNotions.LocalConstancy.Partial
import Canon.Lemmas.RefinedNotions.LocalConstancy.SuperArray

/-!
# Operators of first order with exact symbol

An operator of degree one and of first order that squares to zero makes an elliptic complex if at
every nonzero covector its symbol kills no values but its own.

## Main definitions

* `BVTheory.IsFirstOrderExact`: operators of first order with exact symbol.

## Main results

* `BVTheory.IsFirstOrderExact.isEllipticComplex`: they make elliptic complexes.
-/

open scoped Manifold ContDiff Topology
open Function Finset

noncomputable section

universe u

namespace BVTheory

section

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {A : FieldOp E}

/-- `A` is an operator of first order, and at every nonzero covector the values that its symbol
kills are values of the symbol. -/
structure IsFirstOrderExact (A : FieldOp E) : Prop where
  /-- It has order one. -/
  isDiffOp : IsDiffOpOfOrder (𝓡 n) 1 A
  /-- The symbol is exact. -/
  exists_symbol_eq : ∀ (x : M) (f : M → ℝ), ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0 → ∀ v, A.symbol 1 f x v = 0 → ∃ w, A.symbol 1 f x w = v

/-- Symbols commute with scalars. -/
theorem symbol_smul {r : ℕ} (hA : IsDiffOpOfOrder (𝓡 n) r A) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) (c : ℝ) (v : Fin E.size → ℝ) :
    A.symbol 1 f x (c • v) = c • A.symbol 1 f x v := by
  have h1 := hA.map_smul c (f • fun _ => v) (hf.smul contMDiff_const)
  have h2 := hA.map_smul c (fun _ => v) contMDiff_const
  rw [smul_comm] at h1
  change (A (f • c • fun _ => v) - f • A (c • fun _ => v)) x = c • (A (f • fun _ => v) x -
    f x • A (fun _ => v) x)
  rw [h1, h2, Pi.sub_apply, smul_sub, smul_comm c (f x)]
  rfl

/-- **Elliptic complexes of first order.** -/
theorem IsFirstOrderExact.isEllipticComplex (hA : IsFirstOrderExact A) (hA' : IsFieldOperator 1 A)
    (hsq : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → A (A u) = 0) :
    IsEllipticComplex A where
  isFieldOperator := hA'
  apply_apply := hsq
  exists_orders := by
    let π : ℤ → (Fin E.size → ℝ) →L[ℝ] Fin E.size → ℝ := fun p =>
      ContinuousLinearMap.pi fun a => if E.degree a = p then ContinuousLinearMap.proj a else 0
    have hπ : ∀ p v a, π p v a = if E.degree a = p then v a else 0 := fun p v a => by
      simp only [π, ContinuousLinearMap.pi_apply]
      split_ifs <;> simp
    have hdeg : ∀ p, A.onDegree p = fun u => A fun x => π p (u x) := fun p => funext fun u =>
      congrArg A (funext fun x => funext fun a => (hπ p (u x) a).symm)
    have hsymb : ∀ p f x v, (A.onDegree p).symbol 1 f x v = A.symbol 1 f x (π p v) :=
      fun p f x v => by
        rw [hdeg]
        change A (fun y => π p (f y • v)) x - f x • A (fun _ => π p v) x =
          A (fun y => f y • π p v) x - f x • A (fun _ => π p v) x
        simp only [map_smul]
    refine ⟨fun _ => 1, fun p => ?_, fun x f hf hdf p v _ hv h0 => ?_⟩
    · rw [hdeg]
      exact hA.isDiffOp.comp (isDiffOpOfOrder_clm (π p))
    have hv' : π p v = v := funext fun a => by
      rw [hπ]
      split_ifs with h
      exacts [rfl, (hv a h).symm]
    rw [hsymb, hv'] at h0
    obtain ⟨w, rfl⟩ := hA.exists_symbol_eq x f hf hdf v h0
    have hsm : ∀ u : Fin E.size → ℝ,
        ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (f • fun _ : M => u) := fun u =>
      hf.smul contMDiff_const
    have hzero : ∀ (u : Fin E.size → ℝ) a, (∀ c, E.degree c + 1 = E.degree a → u c = 0) →
        A.symbol 1 f x u a = 0 := fun u a h => by
      have h1 := hA'.apply_eq_zero _ (hsm u) a x fun y c hc => mul_eq_zero_of_right (f y) (h c hc)
      have h2 := hA'.apply_eq_zero _ (contMDiff_const (c := u)) a x fun _ c hc => h c hc
      change A (f • fun _ => u) x a - f x * A (fun _ => u) x a = 0
      rw [h1, h2, mul_zero, sub_zero]
    have hadd : ∀ a b : Fin E.size → ℝ,
        A.symbol 1 f x (a + b) = A.symbol 1 f x a + A.symbol 1 f x b := fun a b => by
      have h1 := hA.isDiffOp.map_add _ _ (hsm a) (hsm b)
      have h2 := hA.isDiffOp.map_add _ _ (contMDiff_const (c := a)) (contMDiff_const (c := b))
      rw [← smul_add] at h1
      change (A (f • ((fun _ => a) + fun _ => b)) - f • A ((fun _ => a) + fun _ => b)) x =
        (A (f • fun _ => a) - f • A fun _ => a) x + (A (f • fun _ => b) - f • A fun _ => b) x
      rw [h1, h2, ← Pi.add_apply]
      exact congrFun (by rw [smul_add]; abel) x
    refine ⟨w, (hsymb _ _ _ _).trans (funext fun a => ?_)⟩
    by_cases ha : E.degree a = p
    · rw [← add_sub_cancel (π (p - 1) w) w, hadd, Pi.add_apply,
        hzero (w - π (p - 1) w) a fun c hc => ?_, add_zero, add_sub_cancel]
      rw [Pi.sub_apply, hπ, if_pos (by omega), sub_self]
    · rw [hv a ha]
      exact hzero _ a fun c hc => by rw [hπ, if_neg (by omega)]

end

open FurtherTheory.BVExamples (euclideanBundle)

attribute [-simp] Fin.natAdd_eq_addNat

variable {n N : ℕ} {deg : Fin N → ℤ} {d e : ℤ} {P R : MultiOp (euclideanBundle n deg) 1}

/-- An operator `P + θ R` with one argument on fields. -/
theorem toFieldOp_superOp (u : EuclideanSpace ℝ (Fin n) → Fin (N + N) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (superOp (d := d) e P R).toFieldOp u x =
      Fin.append (P.toFieldOp (fun y => u y ∘ Fin.castAdd N) x)
        ((-1 : ℝ) ^ e • P.toFieldOp (fun y => u y ∘ Fin.natAdd N) x +
          R.toFieldOp (fun y => u y ∘ Fin.castAdd N) x) := by
  have h : thetaCoeff (d := d) (deg := deg) (n := n) (fun x α => u (x 0) (α (0 : Fin 1))) =
      fun x α => u (x 0) (Fin.natAdd N (α 0)) :=
    funext fun x => funext fun α => thetaCoeff_one _ x α
  rw [MultiOp.toFieldOp, superOp, h]
  rfl

/-- The symbol of an operator `P + θ R`. -/
theorem symbol_superOp (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (v : Fin (N + N) → ℝ) :
    (superOp (d := d) e P R).toFieldOp.symbol 1 f x v =
      Fin.append (P.toFieldOp.symbol 1 f x (v ∘ Fin.castAdd N))
        ((-1 : ℝ) ^ e • P.toFieldOp.symbol 1 f x (v ∘ Fin.natAdd N) +
          R.toFieldOp.symbol 1 f x (v ∘ Fin.castAdd N)) := by
  change (superOp e P R).toFieldOp (f • fun _ => v) x -
    f x • (superOp e P R).toFieldOp (fun _ => v) x = _
  have hsymb : ∀ (B : MultiOp (euclideanBundle n deg) 1) (w : Fin N → ℝ),
      B.toFieldOp.symbol 1 f x w =
        B.toFieldOp (f • fun _ => w) x - f x • B.toFieldOp (fun _ => w) x := fun _ _ => rfl
  have hcomp : ∀ g : Fin N → Fin (N + N),
      (fun y : EuclideanSpace ℝ (Fin n) => (f • fun _ => v) y ∘ g) = f • fun _ => v ∘ g :=
    fun _ => rfl
  rw [toFieldOp_superOp, toFieldOp_superOp, hsymb, hsymb, hsymb, hcomp, hcomp]
  funext c
  refine Fin.addCases (fun a => ?_) (fun a => ?_) c
  · simp
  · simp only [Pi.sub_apply, Pi.smul_apply, Fin.append_right, Pi.add_apply, smul_eq_mul]
    ring

/-- With the variable operators keep their order. -/
theorem isDiffOpOfOrder_superOp {r : ℕ} (hP : IsDiffOpOfOrder (𝓡 n) r P.toFieldOp)
    (hR : IsDiffOpOfOrder (𝓡 n) r R.toFieldOp) :
    IsDiffOpOfOrder (𝓡 n) r (superOp (d := d) e P R).toFieldOp := by
  let π : (Fin N → Fin (N + N)) → (Fin (N + N) → ℝ) →L[ℝ] Fin N → ℝ := fun g =>
    ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (g a)
  let ι₀ : (Fin N → ℝ) →L[ℝ] Fin (N + N) → ℝ :=
    ContinuousLinearMap.pi (Fin.addCases (fun a => ContinuousLinearMap.proj a) fun _ => 0)
  let ι₁ : (Fin N → ℝ) →L[ℝ] Fin (N + N) → ℝ :=
    ContinuousLinearMap.pi (Fin.addCases (fun _ => 0) fun a => ContinuousLinearMap.proj a)
  have h : ∀ {A : FieldOp (euclideanBundle n deg)}, IsDiffOpOfOrder (𝓡 n) r A →
      ∀ (g : Fin N → Fin (N + N)) (ι : (Fin N → ℝ) →L[ℝ] Fin (N + N) → ℝ),
        IsDiffOpOfOrder (𝓡 n) r fun (u : EuclideanSpace ℝ (Fin n) → Fin (N + N) → ℝ) x =>
          ι (A (fun y => π g (u y)) x) := fun hA g ι => by
    simpa using (isDiffOpOfOrder_clm ι).comp (hA.comp (isDiffOpOfOrder_clm (π g)))
  have h3 := ((h hP (Fin.castAdd N) ι₀).add (h hP (Fin.natAdd N) ((-1 : ℝ) ^ e • ι₁))).add
    (h hR (Fin.castAdd N) ι₁)
  rw [max_self, max_self] at h3
  convert h3 using 1
  funext u x c
  rw [toFieldOp_superOp]
  refine Fin.addCases (fun a => ?_) (fun a => ?_) c
  · simp [ι₀, ι₁, π]
    rfl
  · simp [ι₀, ι₁, π]
    rfl

/-- The symbol of `P + θ R` is exact where that of `P` is and that of `R` vanishes. -/
theorem exists_symbol_superOp_eq {r : ℕ} (hP : IsDiffOpOfOrder (𝓡 n) r P.toFieldOp)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {x : EuclideanSpace ℝ (Fin n)} (hR : ∀ v, R.toFieldOp.symbol 1 f x v = 0)
    (h : ∀ v, P.toFieldOp.symbol 1 f x v = 0 → ∃ w, P.toFieldOp.symbol 1 f x w = v)
    (v : Fin (N + N) → ℝ) (hv : (superOp (d := d) e P R).toFieldOp.symbol 1 f x v = 0) :
    ∃ w, (superOp (d := d) e P R).toFieldOp.symbol 1 f x w = v := by
  have he : (-1 : ℝ) ^ e * (-1 : ℝ) ^ e = 1 := neg_one_zpow_mul_self e
  simp only [symbol_superOp, hR, add_zero] at hv ⊢
  obtain ⟨a, ha⟩ := h (v ∘ Fin.castAdd N) (funext fun c => by
    simpa using congrFun hv (Fin.castAdd N c))
  obtain ⟨b, hb⟩ := h (v ∘ Fin.natAdd N) (funext fun c => by
    simpa [left_ne_zero_of_mul_eq_one he] using congrFun hv (Fin.natAdd N c))
  refine ⟨Fin.append a ((-1 : ℝ) ^ e • b), funext fun c => ?_⟩
  have h1 : Fin.append a ((-1 : ℝ) ^ e • b) ∘ Fin.castAdd N = a := funext fun c => by simp
  have h2 : Fin.append a ((-1 : ℝ) ^ e • b) ∘ Fin.natAdd N = (-1 : ℝ) ^ e • b :=
    funext fun c => by simp
  rw [h1, h2, symbol_smul hP hf, ha, hb, smul_smul, he, one_smul]
  exact Fin.addCases (fun c => by simp) (fun c => by simp) c

/-- The symbol of `P + θ R` is exact where that of `R` is multiplication by a nonzero number. -/
theorem exists_symbol_superOp_eq_of_ne_zero {r : ℕ} (he : Odd e)
    (hP : IsDiffOpOfOrder (𝓡 n) r P.toFieldOp) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {x : EuclideanSpace ℝ (Fin n)} {τ : ℝ} (hτ : τ ≠ 0)
    (hR : ∀ v, R.toFieldOp.symbol 1 f x v = τ • v) (v : Fin (N + N) → ℝ)
    (hv : (superOp (d := d) e P R).toFieldOp.symbol 1 f x v = 0) :
    ∃ w, (superOp (d := d) e P R).toFieldOp.symbol 1 f x w = v := by
  simp only [symbol_superOp, hR, he.neg_one_zpow] at hv ⊢
  have h1 : P.toFieldOp.symbol 1 f x (v ∘ Fin.natAdd N) = τ • v ∘ Fin.castAdd N :=
    funext fun c => by
      have h := congrFun hv (Fin.natAdd N c)
      simp only [Fin.append_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
      linarith
  refine ⟨Fin.append (τ⁻¹ • v ∘ Fin.natAdd N) ((0 : ℝ) • v ∘ Fin.natAdd N), funext fun c => ?_⟩
  have h2 : Fin.append (τ⁻¹ • v ∘ Fin.natAdd N) ((0 : ℝ) • v ∘ Fin.natAdd N) ∘ Fin.castAdd N =
      τ⁻¹ • v ∘ Fin.natAdd N := funext fun c => by simp
  have h3 : Fin.append (τ⁻¹ • v ∘ Fin.natAdd N) ((0 : ℝ) • v ∘ Fin.natAdd N) ∘ Fin.natAdd N =
      (0 : ℝ) • v ∘ Fin.natAdd N := funext fun c => by simp
  rw [h2, h3, symbol_smul hP hf, symbol_smul hP hf, h1, inv_smul_smul₀ hτ, smul_inv_smul₀ hτ]
  exact Fin.addCases (fun c => by simp) (fun c => by simp) c

end BVTheory
