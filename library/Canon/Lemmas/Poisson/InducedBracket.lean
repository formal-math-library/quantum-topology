/-
The Poisson bracket of a deformation quantization.
-/
import Canon.RingTheory.Poisson.Quantization
import Mathlib.Tactic.NoncommRing

/-!
# The bracket that a deformation quantization induces

In a deformation quantization `A` of a commutative algebra `A₀` the variable `h` is not a zero
divisor and every commutator is a multiple of `h`.  The reduction of a commutator divided by `h`
depends only on the reductions of the two elements and is a Poisson bracket on `A₀`.

## Main results

* `DeformationQuantization.eq_zero_of_X_smul_eq_zero`: `h` is not a zero divisor.
* `DeformationQuantization.exists_inducesBracket`: the induced Poisson bracket exists.
-/

noncomputable section

open PowerSeries

namespace DeformationQuantization

variable {k A₀ A : Type*} [CommRing k] [CommRing A₀] [Algebra k A₀] [Ring A] [Algebra k⟦X⟧ A]

/-- A topologically free module has no `h`-torsion. -/
theorem eq_zero_of_X_smul_eq_zero (Q : DeformationQuantization k A₀ A) {a : A}
    (h : (X : k⟦X⟧) • a = 0) : a = 0 := by
  obtain ⟨e⟩ := Q.topologicallyFree
  have h1 : (X : k⟦X⟧) • e a = 0 := by rw [← map_smul, h, map_zero]
  refine e.injective (PowerSeries.ext fun n => ?_)
  have h2 := congrArg (coeff (n + 1)) h1
  rw [Algebra.smul_def, algebraMap_apply'', map_X, map_zero, coeff_succ_X_mul] at h2
  rw [h2, map_zero, map_zero]

/-- The multiples of `h` reduce to zero. -/
theorem reduction_X_smul (Q : DeformationQuantization k A₀ A) (a : A) :
    Q.reduction ((X : k⟦X⟧) • a) = 0 :=
  (Q.reduction_eq_zero_iff _).2 ⟨a, rfl⟩

/-- The reduction is linear over the constant series. -/
theorem reduction_smul (Q : DeformationQuantization k A₀ A) (f : k⟦X⟧) (a : A) :
    Q.reduction (f • a) = constantCoeff f • Q.reduction a := by
  rw [Algebra.smul_def, map_mul, Q.reduction_algebraMap, ← Algebra.smul_def]

/-- **The induced Poisson bracket.**  Every deformation quantization induces a Poisson bracket. -/
theorem exists_inducesBracket (Q : DeformationQuantization k A₀ A) :
    ∃ P : PoissonAlgebra k A₀, Q.InducesBracket P := by
  have htf : ∀ a b : A, (X : k⟦X⟧) • a = (X : k⟦X⟧) • b → a = b := fun a b h =>
    sub_eq_zero.1 (Q.eq_zero_of_X_smul_eq_zero (by rw [smul_sub, h, sub_self]))
  have hdiv : ∀ a b : A, ∃ c, a * b - b * a = (X : k⟦X⟧) • c := fun a b =>
    (Q.reduction_eq_zero_iff _).1 (by rw [map_sub, map_mul, map_mul, mul_comm, sub_self])
  choose D hD using hdiv
  set σ := Function.surjInv Q.reduction_surjective
  have hσ : ∀ a, Q.reduction (σ a) = a := Function.surjInv_eq Q.reduction_surjective
  let φ : A₀ → A₀ → A₀ := fun a b => Q.reduction (D (σ a) (σ b))
  -- the value from any lifts
  have hwd : ∀ a b c : A, a * b - b * a = (X : k⟦X⟧) • c →
      φ (Q.reduction a) (Q.reduction b) = Q.reduction c := by
    intro a b c hc
    set a' := σ (Q.reduction a)
    set b' := σ (Q.reduction b)
    obtain ⟨u, hu⟩ := (Q.reduction_eq_zero_iff (a - a')).1 (by rw [map_sub, hσ, sub_self])
    obtain ⟨v, hv⟩ := (Q.reduction_eq_zero_iff (b - b')).1 (by rw [map_sub, hσ, sub_self])
    have ha : a = a' + (X : k⟦X⟧) • u := by rw [← hu]; abel
    have hb : b = b' + (X : k⟦X⟧) • v := by rw [← hv]; abel
    have key : c = D a' b' + (a' * v - v * a') + (u * b' - b' * u) +
        (X : k⟦X⟧) • (u * v - v * u) := by
      apply htf
      rw [← hc, smul_add, smul_add, smul_add, ← hD, ha, hb]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, smul_smul]
      abel
    rw [key]
    simp only [map_add, map_sub, map_mul, Q.reduction_X_smul]
    show Q.reduction (D a' b') = _
    ring
  have hval : ∀ (a b : A₀) (a' b' c : A), Q.reduction a' = a → Q.reduction b' = b →
      a' * b' - b' * a' = (X : k⟦X⟧) • c → φ a b = Q.reduction c := by
    rintro _ _ a' b' c rfl rfl hc
    exact hwd a' b' c hc
  have hskew : ∀ a b, φ b a = -φ a b := fun a b => by
    rw [hval b a (σ b) (σ a) (-D (σ a) (σ b)) (hσ b) (hσ a)
      (by rw [smul_neg, ← hD, neg_sub]), map_neg]
  have hadd : ∀ a a' b, φ (a + a') b = φ a b + φ a' b := fun a a' b => by
    rw [hval (a + a') b (σ a + σ a') (σ b) (D (σ a) (σ b) + D (σ a') (σ b))
      (by rw [map_add, hσ, hσ]) (hσ b) (by rw [smul_add, ← hD, ← hD]; noncomm_ring), map_add]
  have hsmul : ∀ (r : k) a b, φ (r • a) b = r • φ a b := fun r a b => by
    rw [hval (r • a) b ((C r : k⟦X⟧) • σ a) (σ b) ((C r : k⟦X⟧) • D (σ a) (σ b))
      (by rw [Q.reduction_smul, constantCoeff_C, hσ]) (hσ b)
      (by rw [smul_comm, ← hD, smul_mul_assoc, mul_smul_comm, smul_sub]),
      Q.reduction_smul, constantCoeff_C]
  let P : A₀ →ₗ[k] A₀ →ₗ[k] A₀ := LinearMap.mk₂ k φ hadd hsmul
    (fun a b b' => by rw [hskew _ a, hadd, hskew _ b, hskew _ b', neg_add]; simp only [neg_neg])
    (fun r a b => by rw [hskew _ a, hsmul, hskew _ b, smul_neg, neg_neg])
  refine ⟨⟨P, fun a => ?_, fun a b c => ?_, fun a b c => ?_⟩, fun a b c h => hwd a b c h⟩
  · show φ a a = 0
    rw [hval a a (σ a) (σ a) 0 (hσ a) (hσ a) (by rw [sub_self, smul_zero]), map_zero]
  · show φ a (φ b c) = φ (φ a b) c + φ b (φ a c)
    set p := D (σ a) (D (σ b) (σ c))
    set q := D (D (σ a) (σ b)) (σ c)
    set r := D (σ b) (D (σ a) (σ c))
    rw [hval a (φ b c) _ _ p (hσ a) rfl (hD _ _), hval (φ a b) c _ _ q rfl (hσ c) (hD _ _),
      hval b (φ a c) _ _ r (hσ b) rfl (hD _ _), ← map_add]
    refine congrArg Q.reduction (htf _ _ (htf _ _ ?_))
    have eL : ∀ x y z : A, (X : k⟦X⟧) • (z * D x y) = z * (x * y - y * x) := fun x y z => by
      rw [← mul_smul_comm, ← hD]
    have eR : ∀ x y z : A, (X : k⟦X⟧) • (D x y * z) = (x * y - y * x) * z := fun x y z => by
      rw [← smul_mul_assoc, ← hD]
    rw [smul_add, smul_add, ← hD, ← hD, ← hD, smul_sub, smul_sub, smul_sub]
    simp only [eL, eR]
    noncomm_ring
  · show φ a (b * c) = φ a b * c + b * φ a c
    rw [hval a (b * c) (σ a) (σ b * σ c) (D (σ a) (σ b) * σ c + σ b * D (σ a) (σ c)) (hσ a)
      (by rw [map_mul, hσ, hσ]) (by
        rw [smul_add, ← smul_mul_assoc, ← hD, ← mul_smul_comm, ← hD]
        noncomm_ring),
      map_add, map_mul, map_mul, hσ, hσ]

end DeformationQuantization
