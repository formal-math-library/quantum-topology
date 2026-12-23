/-
The basic data and the modified dimensions of the lines indexed by the integers.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.BasicData
import Canon.Lemmas.FurtherTheory.RelativeModular.IntegerLines
import Canon.RelativeModular.Spherical.TrivalentAmbidextrous

/-!
# The basic data of the lines indexed by the integers

For the pivotal structure of the character `n ↦ a ^ n` the lines indexed by the integers have basic
data. They form a trivalent-ambidextrous pair with a function that is not zero exactly when `a` is a
sign and the function is a multiple of the character.
-/

namespace FurtherTheory.IntegerLines

open CategoryTheory MonoidalCategory TensorCat

/-- The lines indexed by the integers have basic data for every pivotal character. -/
theorem nonempty_basicData_line (a : ℚˣ) :
    letI := pivotal a
    Nonempty (BasicData ℚ line) := by
  let _ := pivotal a
  refine (nonempty_basicData_iff (fun i => Pointed.isSimple _)
    (fun i j hij f => Pointed.eq_zero_of_deg_ne f hij) fun i =>
      ⟨-i, ⟨Pointed.isoOfUnit 1 (neg_neg i).symm⟩⟩).2 fun i ⟨e⟩ => ?_
  have hi : i = -i := Pointed.deg_eq_of_iso e
  obtain rfl : i = 0 := by omega
  exact ⟨e, Pointed.hom_ext (by simp)⟩

/-- The dimension of a line for a pivotal character. -/
theorem scalar_dim_line (a : ℚˣ) (V : Line) :
    letI := pivotal a
    Pointed.scalar (PivotalCategoryB.dim V) = ((a : ℚ) ^ V.deg)⁻¹ := by
  let _ := pivotal a
  simp [PivotalCategoryB.dim, PivotalCategoryB.leftTrace]

/-- The law of a trivalent-ambidextrous pair on all lines, for a function that is not zero. -/
theorem isTrivalentAmbidextrous_line_iff (a : ℚˣ) {d : Line → ℚ} (hd : d (line 0) ≠ 0) :
    (letI := pivotal a
     IsTrivalentAmbidextrous ℚ (fun W => ∃ i, Nonempty (W ≅ line i)) d) ↔
      (a = 1 ∨ a = -1) ∧ ∀ n, d (line n) = d (line 0) * (a : ℚ) ^ n := by
  let _ := pivotal a
  have hA (W : Line) : ∃ i, Nonempty (W ≅ line i) := ⟨W.deg, ⟨Iso.refl _⟩⟩
  constructor
  · intro h
    have key (v w : ℤ) : d (line v) * (a : ℚ) ^ w = d (line (v + w)) ∧
        d (line w) * ((a : ℚ) ^ v)⁻¹ = d (line (v + w)) := by
      have := h.cut_eq_cut (line v) (line w) (line (v + w)) (hA _) (hA _) (hA _)
        (Pointed.ofScalar 1 rfl) (Pointed.ofScalar 1 rfl) ((a : ℚ) ^ w) ((a : ℚ) ^ v)⁻¹ 1
        (Pointed.hom_ext ((scalar_partialTracePlus a _).trans (by simp)))
        (Pointed.hom_ext ((scalar_partialTraceMinus a _).trans (by simp)))
        (Pointed.hom_ext (by simp))
      simpa using this
    have h1 := (key 0 1).1
    have h2 := (key 1 0).2
    simp only [zero_add, add_zero] at h1 h2
    rw [← h1, mul_right_inj' hd, zpow_one] at h2
    refine ⟨?_, fun n => by simpa using (key 0 n).1.symm⟩
    have h3 : (a : ℚ) * a = 1 := by
      nth_rewrite 1 [← h2]
      exact inv_mul_cancel₀ a.ne_zero
    exact (mul_self_eq_one_iff.1 h3).imp (fun h => Units.ext h) fun h =>
      Units.ext (by simpa using h)
  · rintro ⟨ha, hd'⟩
    have ha2 (n : ℤ) : ((a : ℚ) ^ n)⁻¹ = (a : ℚ) ^ n := by
      rcases ha with rfl | rfl
      · simp
      · simpa using inv_neg_one_zpow n
    refine ⟨fun V _ => Pointed.isSimple V, fun V _ => hA _, fun V _ => ?_, fun V W _ _ e => ?_,
      fun V W S _ _ _ f g x y z hx hy hz => ?_⟩
    · change d (line (-V.deg)) = d (line V.deg)
      rw [hd', hd' V.deg, zpow_neg, ha2]
    · exact congrArg (fun n => d (line n)) (Pointed.deg_eq_of_iso e)
    · change d (line V.deg) * x = d (line S.deg) * z ∧ d (line W.deg) * y = d (line S.deg) * z
      rw [hd' V.deg, hd' W.deg, hd' S.deg, ← scalar_eq_of_eq_smul hx, ← scalar_eq_of_eq_smul hy,
        ← scalar_eq_of_eq_smul hz, scalar_partialTracePlus, scalar_partialTraceMinus,
        Pointed.scalar_comp, Pointed.scalar_comp]
      by_cases h : V.deg + W.deg = S.deg
      · rw [← h, zpow_add₀ a.ne_zero, ha2]
        constructor <;> ring
      · simp [Pointed.scalar_eq_zero f h]

end FurtherTheory.IntegerLines
