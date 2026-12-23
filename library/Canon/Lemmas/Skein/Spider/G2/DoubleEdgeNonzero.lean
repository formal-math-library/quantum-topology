/-
The double edge of the G2 spider is not zero away from roots of unity.
-/
import Canon.Lemmas.Skein.Spider.G2.DoubleEdge
import Canon.Lemmas.Skein.Spider.G2.Interpretation

/-!
# The double edge does not vanish

When the parameter is not a root of unity, the value of a loop of a double edge is a product of
cyclotomic values and so is not zero, and the empty web is not zero by the interpretation in
representations.  Hence the double edge is a non-zero multiple of an idempotent.

* `Skein.G2.id_strandsObj_zero_ne_zero`: the empty web is not zero.
* `Skein.G2.doubleEdge_ne_zero`: the double edge is not zero.
-/

open CategoryTheory MonoidalCategory QuantumGroup PresentedBicategory

namespace Skein.G2

open PlanarWebSignature

noncomputable section

variable {K : Type} [Field K] (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The empty web is not zero. -/
theorem id_strandsObj_zero_ne_zero : 𝟙 (strandsObj q 0) ≠ 0 := by
  intro h
  have hm : (1 : singleSignature.Diagram K) ∈ webSpan K (S := singleSignature) [] [] :=
      one_mem_cells () _
  have h' := wordCoord_map q (X := ⟨[]⟩) (Y := ⟨[]⟩) hm (1 : K)
  have hz : (interpretationFunctor q).map
      (PlanarWebCategory.homMk (1 : singleSignature.Diagram K) hm : (⟨[]⟩ : Spider q) ⟶ ⟨[]⟩) =
          0 := by
    rw [show (PlanarWebCategory.homMk (1 : singleSignature.Diagram K) hm :
      (⟨[]⟩ : Spider q) ⟶ ⟨[]⟩) = (0 : K) • 𝟙 _ from h.trans (zero_smul K _).symm,
      Functor.map_smul, zero_smul]
  rw [hz] at h'
  change (realization q).wordCoord [] 0 =
    stateOp (model q).loc 1 (Finsupp.single [] 1) at h'
  rw [map_zero, stateOp_one, LinearMap.id_apply] at h'
  simpa using congrArg (fun v : List Label →₀ K => v []) h'

omit hq in
/-- A power of `q ^ 2` as a power of `q`. -/
theorem sq_pow_eq (n : ℕ) : ((q ^ (2 * n) : Kˣ) : K) = ((q : K) ^ 2) ^ n := by
  rw [Units.val_pow_eq_pow_val, pow_mul]

include hq in
/-- No positive power of `q ^ 2` is one. -/
theorem sq_pow_ne_one {n : ℕ} (hn : n ≠ 0) : ((q : K) ^ 2) ^ n ≠ 1 := fun h =>
  hq.out (2 * n) (by omega) (Units.ext (by rw [sq_pow_eq, h, Units.val_one]))

include hq in
/-- The scalar of the closed double edge is not zero. -/
theorem doubleLoop_scalar_ne_zero :
    (power q 2 + 1 + power q (-2)) * (power q 4 - 1 + power q (-4)) *
      (power q 2 + 2 + power q (-2)) *
      (power q 18 + power q 12 + power q 10 + power q 8 + power q 6 + power q 2 + 2 +
        power q (-2) + power q (-6) + power q (-8) + power q (-10) + power q (-12) +
        power q (-18)) ≠ 0 := by
  obtain ⟨h4, h6, h8, h10, h12, h18, g4, g6, g8, g10, g12, g18⟩ := power_eqs q
  have hab := power_two_mul_neg_two q
  have ha : power q 2 = (q : K) ^ 2 := by simp [power]
  have H : ∀ {n : ℕ}, n ≠ 0 → power q 2 ^ n ≠ 1 := fun hn => ha ▸ sq_pow_ne_one q hn
  rw [h4, h6, h8, h10, h12, h18, g4, g6, g8, g10, g12, g18]
  generalize power q 2 = w, power q (-2) = u at hab H ⊢
  intro h
  have key : ((((w ^ 2 + w + 1) * (w ^ 4 - w ^ 2 + 1)) * (w ^ 2 + 2 * w + 1)) *
      (w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w + 1) * (w ^ 4 + 1)) *
      (w ^ 8 - w ^ 7 + w ^ 5 - w ^ 4 + w ^ 3 - w + 1) = 0 := by grind
  simp only [mul_eq_zero] at key
  rcases key with ((((h | h) | h) | h) | h) | h
  · exact H (n := 3) (by omega) (by linear_combination (w - 1) * h)
  · exact H (n := 12) (by omega) (by linear_combination (w ^ 2 + 1) * (w ^ 6 - 1) * h)
  · have hw : w + 1 = 0 := pow_eq_zero_iff (n := 2) (by omega) |>.1 (by linear_combination h)
    exact H (n := 2) (by omega) (by linear_combination (w - 1) * hw)
  · exact H (n := 7) (by omega) (by linear_combination (w - 1) * h)
  · exact H (n := 8) (by omega) (by linear_combination (w ^ 4 - 1) * h)
  · exact H (n := 15) (by omega)
      (by linear_combination (w ^ 7 + w ^ 6 + w ^ 5 - w ^ 2 - w - 1) * h)

/-- The double edge is not zero. -/
theorem doubleEdge_ne_zero : doubleEdge q ≠ 0 := by
  intro h
  have e := closeStrands_doubleEdge q
  rw [h, map_zero, eq_comm, smul_eq_zero] at e
  exact e.elim (doubleLoop_scalar_ne_zero q) (id_strandsObj_zero_ne_zero q)

end

end Skein.G2
