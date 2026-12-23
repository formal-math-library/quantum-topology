/-
The sections of the Verlinde bundle of the group SU(1) in genus two.
-/
import Canon.Lemmas.QuantumRep.SUnRankOne

/-!
# The Verlinde bundle of `SU(1)` in genus two

The power `k` of the unit section spans the Verlinde bundle of level `k`, one line at every point
of Teichmüller space, and is a section at no higher level.

## Main results

* `QuantisationTheory.conjPow_mem_verlindeFibre`: the powers of the unit section.
* `QuantisationTheory.eq_smul_conjPow`: they span.
* `QuantisationTheory.conjPow_notMem_verlindeFibre`: they belong to no higher level.
-/

open FlatConnection QuantumRep.SUn QuantumRep.SUn.RankOne
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace QuantisationTheory

/-- The conjugate coordinate to the power `m`, on the circle of `SU(1)`. -/
def conjPow (m : ℕ) (p : {p : quantumModuli.Total //
    quantumModuli.proj p ∈ irreducibleModuli 2 1 (0 : ZMod 1)}) : ℂ :=
  (starRingEnd ℂ) (coordinate p) ^ m

/-- The powers of the conjugate coordinate are smooth. -/
theorem contMDiff_conjPow (m : ℕ) :
    ContMDiff (𝓡 (moduliDim 2 1 + 1)) 𝓘(ℝ, ℂ) ∞ (conjPow m) :=
  (contDiff_id.pow m).contMDiff.comp
    (Complex.conjCLE.toContinuousLinearMap.contMDiff.comp contMDiff_coordinate)

/-- The powers of the conjugate coordinate are parallel. -/
theorem covDeriv_conjPow (m : ℕ) (r : overIrreducible) (v : EuclideanSpace ℝ (Fin 1)) :
    covDeriv (𝓡 1) angle m (fun r => (starRingEnd ℂ) (coordinate r) ^ m) r v = 0 := by
  set z := (starRingEnd ℂ) (coordinate r) with hz
  have hf : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun r => (starRingEnd ℂ) (coordinate r)) r :=
    ((Complex.conjCLE.toContinuousLinearMap.contMDiff.comp contMDiff_coordinate) r).mdifferentiableAt
      (by simp)
  have hd := ((((hasDerivAt_pow m z).hasFDerivAt).restrictScalars ℝ).hasMFDerivAt.comp r
    hf.hasMFDerivAt).mfderiv
  rw [show (fun r => (starRingEnd ℂ) (coordinate r) ^ m) =
    (fun y : ℂ => y ^ m) ∘ fun r => (starRingEnd ℂ) (coordinate r) from rfl]
  have h1 := covDeriv_conjCoordinate r v
  change (id (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun r => (starRingEnd ℂ) (coordinate r)) r v) : ℂ) +
    (((1 : ℕ) * angle r v : ℝ) : ℂ) * Complex.I * z = 0 at h1
  change (id (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) ((fun y : ℂ => y ^ m) ∘ fun r =>
      (starRingEnd ℂ) (coordinate r)) r v) : ℂ) + ((m * angle r v : ℝ) : ℂ) * Complex.I * z ^ m = 0
  erw [hd]
  change ((id (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun r => (starRingEnd ℂ) (coordinate r)) r v) : ℂ)) •
      ((m : ℂ) * z ^ (m - 1)) + ((m * angle r v : ℝ) : ℂ) * Complex.I * z ^ m = 0
  rw [smul_eq_mul]
  cases m with
  | zero => simp
  | succ m =>
    simp only [Nat.cast_one, one_mul] at h1
    push_cast
    rw [eq_neg_of_add_eq_zero_left h1, pow_succ]
    ring

/-- The power `k` of the unit section is a holomorphic section of level `k`. -/
theorem conjPow_mem_verlindeFibre (k : ℕ+) (h : SurfaceGroupExtension 2 →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) : conjPow k ∈ quantumModuli.verlindeFibre k h hh := by
  refine ⟨⟨contMDiff_conjPow k, fun (c : Circle) (r r' : overIrreducible) e => ?_⟩,
    fun (r : overIrreducible) v w _ => ?_, fun z : Circle => (starRingEnd ℂ) (z : ℂ) ^ (k : ℕ),
    (Complex.continuous_conj.comp continuous_subtype_val).pow _, fun _ => rfl⟩
  · have e' : coordinate r' = c * coordinate r := (congrArg Subtype.val e).symm
    show (starRingEnd ℂ) (coordinate r') ^ (k : ℕ) * (c : ℂ) ^ (k : ℕ) =
      (starRingEnd ℂ) (coordinate r) ^ (k : ℕ)
    rw [← mul_pow, e', map_mul, mul_right_comm, ← Complex.normSq_eq_conj_mul_self,
      Circle.normSq_coe, Complex.ofReal_one, one_mul]
  · show covDeriv (𝓡 1) angle k (fun r => (starRingEnd ℂ) (coordinate r) ^ (k : ℕ)) r w =
      Complex.I * covDeriv (𝓡 1) angle k (fun r => (starRingEnd ℂ) (coordinate r) ^ (k : ℕ)) r v
    rw [covDeriv_conjPow, covDeriv_conjPow, mul_zero]

/-- The unit section is one at the point `1`. -/
theorem conjPow_one_apply (m : ℕ) :
    conjPow m (⟨1, mem_overIrreducible 1⟩ : overIrreducible) = 1 := by
  show (starRingEnd ℂ) ((1 : Circle) : ℂ) ^ m = 1
  simp

/-- A section of level `k` is the multiple of the power `k` of the unit section by its value at
the point `1`. -/
theorem eq_smul_conjPow {k : ℕ+}
    {f : {p : quantumModuli.Total // quantumModuli.proj p ∈ irreducibleModuli 2 1 (0 : ZMod 1)} → ℂ}
    (hf : f ∈ quantumModuli.smoothSections k) :
    f = f (⟨1, mem_overIrreducible 1⟩ : overIrreducible) • conjPow k := by
  funext r
  let z : Circle := r.1
  have e := hf.2 z (⟨1, mem_overIrreducible 1⟩ : overIrreducible) r (mul_one z)
  show f r = f _ * (starRingEnd ℂ) (z : ℂ) ^ (k : ℕ)
  rw [← e, mul_assoc, ← mul_pow, mul_comm (z : ℂ), ← Complex.normSq_eq_conj_mul_self,
    Circle.normSq_coe, Complex.ofReal_one, one_pow, mul_one]

/-- The fibres are one line at all points of Teichmüller space. -/
theorem verlindeFibre_eq_span (k : ℕ+) (h : SurfaceGroupExtension 2 →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) :
    quantumModuli.verlindeFibre k h hh = Submodule.span ℂ {conjPow k} :=
  le_antisymm (fun _ hf => eq_smul_conjPow hf.1 ▸
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (conjPow_mem_verlindeFibre k h hh))

/-- The unit section has no zeros. -/
theorem conjPow_ne_zero (m : ℕ) : conjPow m ≠ 0 :=
  fun e => one_ne_zero ((conjPow_one_apply m).symm.trans (congrFun e _))

/-- The power `m` of the unit section is a section at no higher level. -/
theorem conjPow_notMem_verlindeFibre {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {k : ℕ+} {m : ℕ} (hm : m < k) :
    conjPow m ∉ quantumModuli.verlindeFibre k h hh := fun H => by
  let z : Circle := Circle.exp (Real.pi / ((k : ℕ) - m : ℕ))
  have e := H.1.2 z (⟨1, mem_overIrreducible 1⟩ : overIrreducible)
    (⟨z, mem_overIrreducible z⟩ : overIrreducible) (mul_one z)
  change (starRingEnd ℂ) (z : ℂ) ^ m * (z : ℂ) ^ (k : ℕ) =
    (starRingEnd ℂ) ((1 : Circle) : ℂ) ^ m at e
  rw [show (k : ℕ) = m + ((k : ℕ) - m) by omega, pow_add, ← mul_assoc, ← mul_pow,
    ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one, one_pow, one_mul,
    Circle.coe_one, map_one, one_pow, Circle.coe_exp, ← Complex.exp_nat_mul] at e
  have hne : (((k : ℕ) - m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [show ((((k : ℕ) - m : ℕ) : ℂ)) * ((Real.pi / (((k : ℕ) - m : ℕ) : ℝ) : ℝ) * Complex.I) =
    Real.pi * Complex.I by push_cast; field_simp, Complex.exp_pi_mul_I] at e
  norm_num at e

/-- The derivative in a parameter of sections of level `k` is one: the bundle is trivial. -/
theorem deriv_mem_verlindeFibre {k : ℕ+}
    {s : ℝ → {p : quantumModuli.Total //
      quantumModuli.proj p ∈ irreducibleModuli 2 1 (0 : ZMod 1)} → ℂ}
    (hs : ∀ τ, s τ ∈ quantumModuli.smoothSections k) (t : ℝ)
    (h : SurfaceGroupExtension 2 →* SL(2, ℝ)) (hh : IsTeichmullerPoint h) :
    (fun p => deriv (fun τ => s τ p) t) ∈ quantumModuli.verlindeFibre k h hh := by
  rw [verlindeFibre_eq_span, Submodule.mem_span_singleton]
  refine ⟨deriv (fun τ => s τ (⟨1, mem_overIrreducible 1⟩ : overIrreducible)) t, funext fun p => ?_⟩
  rw [show (fun τ => s τ p) = fun τ => s τ (⟨1, mem_overIrreducible 1⟩ : overIrreducible) *
    conjPow k p from funext fun τ => congrFun (eq_smul_conjPow (hs τ)) p, deriv_mul_const_field]
  rfl

end QuantisationTheory

end
