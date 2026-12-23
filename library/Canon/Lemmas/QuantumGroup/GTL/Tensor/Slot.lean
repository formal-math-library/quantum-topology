/-
The multipliers of the currents of either factor of a tensor product.
-/
import Canon.Lemmas.QuantumGroup.GTL.Generation
import Canon.Lemmas.QuantumGroup.GTL.Spectrum
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RegularInverse
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RepPair
import Canon.Lemmas.QuantumGroup.GTL.Tensor.XiLog

/-!
# The multipliers of the currents

The commutative R-matrix moves the currents `x^ε_k` of the first factor by `ξ'_k(u + s)^ε`, `ξ'` of
the second, and those of the second by `ξ_k(u - s)^(-ε)`, `ξ` of the first.  `RepPair.slotMult` is
this function of `μ u + s` with `μ = 1`, resp. `-1`; `RepPair.slotLog` is its logarithm near
infinity.
-/

noncomputable section

open Filter Topology Finset Bornology

namespace QuantumGroup.GTL

open Yangian

universe u

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
  (π : RepPair C ħ R) (P : Bool → I → Finset ℂ) (K : ℕ)

/-- `ξ_k(y)` of one representation, in the algebra of the pair. -/
def RepPair.xiPair (b : Bool) (k : I) (y : ℂ) : π.cartan :=
  π.incl b (xiCartan (π.rep b) (P b) K k y)

/-- The direction of a slot. -/
def slotDir (b : Bool) : ℂ :=
  if b then 1 else -1

/-- The sign of the exponent of the multiplier. -/
def slotSign (b ε : Bool) : ℂ :=
  slotDir b * sgn ε

/-- The logarithm at infinity of the multiplier of the currents of the slot `b`. -/
def RepPair.slotLog (b ε : Bool) (k : I) (y : ℂ) : π.cartan :=
  slotSign b ε • logVal (π.log (!b) k) (slotDir b * y)

/-- The multiplier of the currents of the slot `b`: `ξ'_k(y)` or its inverse for the first,
`ξ_k(-y)` or its inverse for the second. -/
def RepPair.slotMult (b ε : Bool) (k : I) (y : ℂ) : π.cartan :=
  if b = ε then π.xiPair P K (!b) k (slotDir b * y)
  else Ring.inverse (π.xiPair P K (!b) k (slotDir b * y))

omit [NormedRing R] [NormedAlgebra ℂ R] in
/-- The direction has square one. -/
theorem slotDir_mul_self (b : Bool) : slotDir b * slotDir b = 1 := by
  cases b <;> simp [slotDir]

omit [NormedRing R] [NormedAlgebra ℂ R] in
/-- The direction is of norm one. -/
theorem norm_slotDir (b : Bool) : ‖slotDir b‖ = 1 := by
  cases b <;> simp [slotDir]

omit [NormedRing R] [NormedAlgebra ℂ R] in
/-- The sign is one exactly when the multiplier is not inverted. -/
theorem slotSign_eq (b ε : Bool) : slotSign b ε = if b = ε then 1 else -1 := by
  cases b <;> cases ε <;> simp [slotSign, slotDir, sgn]

variable [FiniteDimensional ℂ R] {π P K}

omit [FiniteDimensional ℂ R] in
/-- The residue at infinity. -/
theorem RepPair.incl_xiResidue (b : Bool) (k : I) :
    π.incl b (xiResidue (π.rep b) k) = π.log b k 0 := by
  rw [π.log_zero, xiResidue, map_smul]
  rfl

/-- **`ξ_k` of a factor near infinity is the exponential of the series of its logarithm.** -/
theorem RepPair.exists_slotLog (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (b : Bool) (k : I) :
    ∃ r D : ℝ, 0 < r ∧ (∀ q, ‖π.log b k q‖ ≤ D * r ^ q) ∧
      ∀ y : ℂ, r < ‖y‖ → y ∉ P b k ∧
        π.xiPair P K b k y = NormedSpace.exp (logVal (π.log b k) y) := by
  obtain ⟨r, D, hr, ht, hexp⟩ := (h b).exists_logVal k
  set φ := π.incl b
  set t : ℕ → GTL.cartan (π.rep b) :=
    fun q => logCoeff (unitSeries ħ (xiElt (π.rep b) k)) (q + 1)
  have hφt : ∀ q, φ (t q) = π.log b k q := fun q => by
    rw [map_logCoeff]
    simp only [map_unitSeries]
    rfl
  have hnorm : ∀ a, ‖φ a‖ = ‖a‖ := fun a => rfl
  refine ⟨r, D, hr, fun q => ?_, fun y hy => ⟨(hexp y hy).1, ?_⟩⟩
  · rw [← hφt, hnorm]
    exact ht q
  · set φL : GTL.cartan (π.rep b) →L[ℂ] π.cartan := LinearMap.toContinuousLinearMap φ.toLinearMap
    let := NormedAlgebra.restrictScalars ℚ ℂ (GTL.cartan (π.rep b))
    let := NormedAlgebra.restrictScalars ℚ ℂ π.cartan
    rw [RepPair.xiPair, (hexp y hy).2, NormedSpace.map_exp φ φL.continuous, logVal, logVal]
    congr 1
    have hs : Summable fun q : ℕ => (y ^ (q + 1))⁻¹ • t q := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_)
        ((summable_geometric_of_lt_one (r := r / ‖y‖) (by positivity)
          ((div_lt_one (hr.trans hy)).2 hy)).mul_left (D * ‖y‖⁻¹)))
      rw [norm_smul, norm_inv, norm_pow, div_pow]
      refine (mul_le_mul_of_nonneg_left (ht q) (by positivity)).trans_eq ?_
      rw [pow_succ, div_eq_mul_inv, mul_inv]
      ring
    refine (φL.map_tsum hs).trans (tsum_congr fun q => ?_)
    rw [← hφt, map_smul]
    rfl

/-- The multiplier is regular off the image, by the direction, of a set off which the series of the
other slot is regular with unit values. -/
theorem RepPair.isRegular_slotMult {b ε : Bool} {k : I} {Q₀ : Finset ℂ}
    (hreg : IsRegular (π.xiPair P K (!b) k) (π.log (!b) k 0) Q₀)
    (hu : ∀ y ∉ Q₀, IsUnit (π.xiPair P K (!b) k y)) :
    IsRegular (π.slotMult P K b ε k) (sgn ε • π.log (!b) k 0) (Q₀.image (slotDir b * ·)) := by
  set d := !b
  set Q : Finset ℂ := Q₀.image (slotDir b * ·)
  have hQ : ∀ y ∉ Q, slotDir b * y ∉ Q₀ := fun y hy hm => hy (mem_image.2
    ⟨_, hm, by rw [← mul_assoc, slotDir_mul_self, one_mul]⟩)
  have hξ : IsRegular (fun y => π.xiPair P K d k (slotDir b * y)) (slotDir b • π.log d k 0) Q := by
    cases b with
    | true => simpa [slotDir, Q] using hreg
    | false => simpa [slotDir, Q, d] using hreg.comp_neg
  by_cases hbε : b = ε
  · subst hbε
    rw [show sgn b = slotDir b by cases b <;> simp [sgn, slotDir]]
    rw [show π.slotMult P K b b k = fun y => π.xiPair P K d k (slotDir b * y) from
      funext fun y => if_pos rfl]
    exact hξ
  · have := hξ.inverse subset_rfl fun y hy => hu _ (hQ y hy)
    rw [← neg_smul, show -slotDir b = sgn ε by
      revert hbε; cases b <;> cases ε <;> simp [sgn, slotDir]] at this
    rw [show π.slotMult P K b ε k = fun y => Ring.inverse (π.xiPair P K d k (slotDir b * y)) from
      funext fun y => if_neg hbε]
    exact this

/-- **The multiplier is regular at infinity**, analytic off a finite set, with unit values there,
and is the exponential of its logarithm near infinity. -/
theorem RepPair.exists_slotMult (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (b ε : Bool) (k : I) :
    ∃ Q : Finset ℂ, IsRegular (π.slotMult P K b ε k) (sgn ε • π.log (!b) k 0) Q ∧
      (∀ y ∉ Q, IsUnit (π.slotMult P K b ε k y) ∧ slotDir b * y ∉ P (!b) k) ∧
      ∃ r : ℝ, (∀ y : ℂ, r < ‖y‖ → AnalyticAt ℂ (π.slotLog b ε k) y ∧
          π.slotMult P K b ε k y = NormedSpace.exp (π.slotLog b ε k y)) ∧
        Tendsto (π.slotLog b ε k) (cobounded ℂ) (𝓝 0) := by
  classical
  set d := !b
  set Q₀ : Finset ℂ := P d k ∪ ((h d).finite_not_isUnit k).toFinset
  have hreg : IsRegular (π.xiPair P K d k) (π.log d k 0) Q₀ := by
    rw [← π.incl_xiResidue]
    exact ((h d).isRegular_xiCartan k).map (π.incl d) subset_union_left
  have hu : ∀ y ∉ Q₀, IsUnit (π.xiPair P K d k y) := fun y hy => by
    simp only [Q₀, Finset.mem_union, Set.Finite.mem_toFinset, not_or] at hy
    refine IsUnit.map (π.incl d) ?_
    by_contra hn
    exact hy.2 ⟨hy.1, hn⟩
  obtain ⟨r, D, hr, ht, hexp⟩ := RepPair.exists_slotLog h d k
  have hμ : ∀ y : ℂ, ‖slotDir b * y‖ = ‖y‖ := fun y => by rw [norm_mul, norm_slotDir, one_mul]
  set Q : Finset ℂ := Q₀.image (slotDir b * ·)
  have hQ : ∀ y ∉ Q, slotDir b * y ∉ Q₀ := fun y hy hm => hy (mem_image.2
    ⟨_, hm, by rw [← mul_assoc, slotDir_mul_self, one_mul]⟩)
  refine ⟨Q, RepPair.isRegular_slotMult hreg hu,
    fun y hy => ⟨?_, fun hm => hQ y hy (mem_union_left _ hm)⟩, r, fun y hy => ?_, ?_⟩
  · simp only [RepPair.slotMult]
    split_ifs with hbε
    · exact hu _ (hQ y hy)
    · obtain ⟨x, hx⟩ := hu _ (hQ y hy)
      rw [← hx, Ring.inverse_unit]
      exact x⁻¹.isUnit
  · have hy' : r < ‖slotDir b * y‖ := (hμ y).symm ▸ hy
    refine ⟨((analyticAt_logVal hr ht hy').comp_of_eq (f := fun z => slotDir b * z) (by fun_prop)
      rfl).fun_const_smul, ?_⟩
    rw [RepPair.slotMult, (hexp _ hy').2, RepPair.slotLog, slotSign_eq]
    split_ifs with hbε
    · rw [one_smul]
    · rw [neg_one_smul]
      let := NormedAlgebra.restrictScalars ℚ ℂ π.cartan
      exact Ring.inverse_exp _
  · obtain hlim := tendsto_jet_logVal_cobounded hr ht 0
    have hdir : Tendsto (fun y : ℂ => slotDir b * y) (cobounded ℂ) (cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      simpa only [hμ] using tendsto_norm_cobounded_atTop
    have := ((hlim.comp hdir).congr fun y => jet_zero _ _).const_smul (slotSign b ε)
    rw [smul_zero] at this
    exact this

end QuantumGroup.GTL
