import Canon.Kontsevich.Framed
import Canon.ChordDiagram.Completion
import Canon.Lemmas.ChordDiagram.Completion
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.Kontsevich.HumpDegreeTwo
import Canon.Lemmas.Kontsevich.Rationality.Final
import Canon.Lemmas.Kontsevich.Wheels.Formula
import Canon.Lemmas.StrandChord.RationalPart

/-!
# The invariant of the unknot over a field of characteristic zero

The final framed Kontsevich integral of the hump with framing zero has rational coefficients, and
a rational combination of chord diagrams that vanishes over `ℂ` vanishes over `ℚ`. So over every
field of characteristic zero there is exactly one series that has the same rational coefficients
(the series `ν` of the noose condition of Bar-Natan and Dancso). Its first terms are computed,
and over `ℂ` its image among the closed Jacobi diagrams is the symmetrization of the wheels
element.

## Main results

* `Kontsevich.RationalHump.existsUnique`: existence and uniqueness.
* `Kontsevich.RationalHump.apply_two`: the term of degree two.
* `Kontsevich.RationalHump.ofCompletedChordSpace_eq`: the wheels formula.
-/

namespace Kontsevich.RationalHump

open ChordDiagram

variable {K : Type*} [Field K] [CharZero K]

/-- A rational combination of chord diagrams that vanishes in the space over a field of
characteristic zero vanishes in the space over every other such field. -/
theorem sum_cast_smul_eq_zero {L : Type*} [Field L] [CharZero L] {c : OnCircles 1 →₀ ℚ}
    (h : (c.sum fun D q => (q : L) • Space.of L D) = 0) :
    (c.sum fun D q => (q : K) • Space.of K D) = 0 := by
  obtain ⟨φ, hφ, hφs⟩ := Space.exists_addMonoidHom_of_rat K 1
  have e : ∀ {M : Type _} [Field M] [CharZero M] (χ : Space ℚ 1 →+ Space M 1),
      (∀ D, χ (Space.of ℚ D) = Space.of M D) →
      (∀ (q : ℚ) v, χ (q • v) = algebraMap ℚ M q • χ v) →
      χ (c.sum fun D q => q • Space.of ℚ D) = c.sum fun D q => (q : M) • Space.of M D := by
    intro M _ _ χ h1 h2
    rw [map_finsuppSum]
    exact Finsupp.sum_congr fun D _ => by rw [h2, h1, eq_ratCast]
  rw [← e φ hφ hφs]
  suffices hv : (c.sum fun D q => q • Space.of ℚ D) = 0 by rw [hv, map_zero]
  by_contra hv
  obtain ⟨g, hg⟩ : ∃ g : Space ℚ 1 →ₗ[ℚ] ℚ, g (c.sum fun D q => q • Space.of ℚ D) ≠ 0 := by
    by_contra hg
    exact hv ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun g => not_not.1 fun h => hg ⟨g, h⟩)
  obtain ⟨Λ, hΛ⟩ := Space.exists_linearMap_of_diagram L (N := L)
    (fun D => (g (Space.of ℚ D) : L)) (by
      intro w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne
      exact_mod_cast (by
        rw [← map_sub, ← map_add, ← map_sub,
          Space.of_sub_of_add_of_sub_of ℚ w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne, map_zero] :
        g (Space.of ℚ (OnCircles.mk _ h₁)) - g (Space.of ℚ (OnCircles.mk _ h₂))
          + g (Space.of ℚ (OnCircles.mk _ h₃)) - g (Space.of ℚ (OnCircles.mk _ h₄)) = 0))
  have h' := congrArg Λ h
  rw [map_zero, map_finsuppSum] at h'
  refine hg ?_
  rw [map_finsuppSum]
  have h'' : ((c.sum fun D q => g (q • Space.of ℚ D) : ℚ) : L) = 0 := by
    rw [Finsupp.sum, Rat.cast_sum]
    refine Eq.trans (Finset.sum_congr rfl fun D _ => ?_) h'
    simp only [map_smul, hΛ, smul_eq_mul, Rat.cast_mul]
  exact_mod_cast h''

/-- Over every field of characteristic zero there is exactly one invariant of the unknot. -/
theorem existsUnique :
    ∃! ν : Space.Completed K 1, ∀ m, ∃ c : OnCircles 1 →₀ ℚ,
      (∀ D ∈ c.support, D.order = m) ∧
      (finalFramedIntegral hump 0 m : Space ℂ 1) =
          c.sum (fun D q => (q : ℂ) • Space.of ℂ D) ∧
      (ν m : Space K 1) = c.sum (fun D q => (q : K) • Space.of K D) := by
  obtain ⟨Ψ, hrat, hΨ⟩ :=
    StrandChord.exists_rational_associator_of_isAssociator StrandChord.kzAssociator_isAssociator
  have hZ := (isRational_of_isAssociator StrandChord.kzAssociator_isAssociator ⟨Ψ, hrat, hΨ⟩
    hump Invariance.isMorse_hump).2.2.2 0
  choose c hc hcZ using hZ
  have hmem : ∀ m, (c m).sum (fun D q => (q : K) • Space.of K D) ∈ Space.degree K 1 m := fun m =>
    Submodule.sum_mem _ fun D hD => Submodule.smul_mem _ _ (hc m D hD ▸ Space.of_mem_degree K D)
  refine ⟨fun m => ⟨_, hmem m⟩, fun m => ⟨c m, hc m, ?_, rfl⟩, fun ν hν => ?_⟩
  · rw [hcZ m]
    exact Finsupp.sum_congr fun D _ => by rw [eq_ratCast]
  · funext m
    refine Subtype.ext ?_
    obtain ⟨c', -, hZ', hν'⟩ := hν m
    change (ν m : Space K 1) = (c m).sum fun D q => (q : K) • Space.of K D
    rw [hν', ← sub_eq_zero, ← Finsupp.sum_sub_index
      (fun D q r => by rw [Rat.cast_sub, sub_smul])]
    refine sum_cast_smul_eq_zero (L := ℂ) ?_
    rw [Finsupp.sum_sub_index (fun D q r => by rw [Rat.cast_sub, sub_smul]), sub_eq_zero, ← hZ',
      hcZ m]
    exact Finsupp.sum_congr fun D _ => by rw [eq_ratCast]

/-- The term of a series with the rational coefficients of the unknot's integral: if a rational
combination gives the term of the integral, then it gives the term of the series. -/
theorem apply_eq {ν : Space.Completed K 1}
    (h : ∀ m, ∃ c : OnCircles 1 →₀ ℚ, (∀ D ∈ c.support, D.order = m) ∧
      (finalFramedIntegral hump 0 m : Space ℂ 1) =
          c.sum (fun D q => (q : ℂ) • Space.of ℂ D) ∧
      (ν m : Space K 1) = c.sum (fun D q => (q : K) • Space.of K D)) {m : ℕ}
    {c : OnCircles 1 →₀ ℚ}
    (hc : (finalFramedIntegral hump 0 m : Space ℂ 1) =
      c.sum fun D q => (q : ℂ) • Space.of ℂ D) :
    (ν m : Space K 1) = c.sum fun D q => (q : K) • Space.of K D := by
  obtain ⟨c', -, hZ', hν'⟩ := h m
  rw [hν', ← sub_eq_zero,
    ← Finsupp.sum_sub_index (fun D q r => by rw [Rat.cast_sub, sub_smul])]
  refine sum_cast_smul_eq_zero (L := ℂ) ?_
  rw [Finsupp.sum_sub_index (fun D q r => by rw [Rat.cast_sub, sub_smul]), sub_eq_zero, ← hZ', hc]

/-- The integral of the hump with its normalisation is the inverse of its framed integral. -/
theorem finalFramedIntegral_hump_zero :
    finalFramedIntegral hump 0 = Ring.inverse (framedIntegral hump 0) := by
  rw [finalFramedIntegral_eq_inverse_of_isotopic_unknot hump Invariance.isMorse_hump
    Invariance.unknot_isotopic_hump.symm, framedIntegral_zero]

/-- The invariant of the unknot begins with the diagram without chords. -/
theorem apply_zero {ν : Space.Completed K 1}
    (h : ∀ m, ∃ c : OnCircles 1 →₀ ℚ, (∀ D ∈ c.support, D.order = m) ∧
      (finalFramedIntegral hump 0 m : Space ℂ 1) =
          c.sum (fun D q => (q : ℂ) • Space.of ℂ D) ∧
      (ν m : Space K 1) = c.sum (fun D q => (q : K) • Space.of K D)) :
    (ν 0 : Space K 1) = 1 := by
  rw [apply_eq h (c := Finsupp.single (OnCircles.mk _ isCode_empty) 1)]
  · rw [Finsupp.sum_single_index (by simp), Rat.cast_one, one_smul, Space.one_eq_of]
  · rw [Finsupp.sum_single_index (by simp), Rat.cast_one, one_smul,
      finalFramedIntegral_hump_zero,
      Space.Completed.ringInverse_apply_zero (framedIntegral_apply_zero hump 0), Space.one_eq_of]

/-- The invariant of the unknot has no term of degree one. -/
theorem apply_one {ν : Space.Completed K 1}
    (h : ∀ m, ∃ c : OnCircles 1 →₀ ℚ, (∀ D ∈ c.support, D.order = m) ∧
      (finalFramedIntegral hump 0 m : Space ℂ 1) =
          c.sum (fun D q => (q : ℂ) • Space.of ℂ D) ∧
      (ν m : Space K 1) = c.sum (fun D q => (q : K) • Space.of K D)) :
    (ν 1 : Space K 1) = 0 := by
  rw [apply_eq h (c := 0), Finsupp.sum_zero_index]
  rw [Finsupp.sum_zero_index, finalFramedIntegral_hump_zero,
    Space.Completed.ringInverse_apply_one (framedIntegral_apply_zero hump 0),
    framedIntegral_apply_one]
  simp

/-- The term of degree two of the invariant of the unknot: `1/24` times the difference of the
diagrams with two chords side by side and with two crossing chords. -/
theorem apply_two {ν : Space.Completed K 1}
    (h : ∀ m, ∃ c : OnCircles 1 →₀ ℚ, (∀ D ∈ c.support, D.order = m) ∧
      (finalFramedIntegral hump 0 m : Space ℂ 1) =
          c.sum (fun D q => (q : ℂ) • Space.of ℂ D) ∧
      (ν m : Space K 1) = c.sum (fun D q => (q : K) • Space.of K D)) :
    (ν 2 : Space K 1) = (1 / 24 : K) • (Space.of K (OnCircles.mk ![[0, 0, 1, 1]] (by decide))
      - Space.of K (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) := by
  have h1 : (framedIntegral hump 0 1 : Space ℂ 1) = 0 := by
    rw [framedIntegral_apply_one]
    simp
  rw [apply_eq h (c := Finsupp.single (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) (1 / 24) +
    Finsupp.single (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) (-(1 / 24)))]
  · rw [Finsupp.sum_add_index' (by simp) (fun D q r => by rw [Rat.cast_add, add_smul]),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), Rat.cast_neg,
      neg_smul, ← sub_eq_add_neg, ← smul_sub]
    norm_num
  · rw [Finsupp.sum_add_index' (by simp) (fun D q r => by rw [Rat.cast_add, add_smul]),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      finalFramedIntegral_hump_zero,
      Space.Completed.ringInverse_apply_two (framedIntegral_apply_zero hump 0) h1,
      framedIntegral_hump_apply_two, Rat.cast_neg, neg_smul, ← sub_eq_add_neg, ← smul_sub,
      ← smul_neg, neg_sub]
    norm_num

/-- Over the complex numbers the invariant of the unknot is the final framed integral itself,
and so its image among closed Jacobi diagrams is the symmetrization of the wheels element. -/
theorem ofCompletedChordSpace_eq {ν : Space.Completed ℂ 1}
    (h : ∀ m, ∃ c : OnCircles 1 →₀ ℚ, (∀ D ∈ c.support, D.order = m) ∧
      (finalFramedIntegral hump 0 m : Space ℂ 1) =
          c.sum (fun D q => (q : ℂ) • Space.of ℂ D) ∧
      (ν m : Space ℂ 1) = c.sum (fun D q => (q : ℂ) • Space.of ℂ D)) :
    Jacobi.ofCompletedChordSpace ℂ ν =
      Jacobi.completedSymmetrization ℂ (Jacobi.wheelsElement ℂ) := by
  have e : ν = finalFramedIntegral hump 0 := funext fun m => Subtype.ext <| by
    obtain ⟨c, -, hZ, hν⟩ := h m
    rw [hν, hZ]
  rw [e]
  exact ofCompletedChordSpace_finalFramedIntegral_eq_wheels hump Invariance.isMorse_hump
    Invariance.unknot_isotopic_hump.symm

end Kontsevich.RationalHump
