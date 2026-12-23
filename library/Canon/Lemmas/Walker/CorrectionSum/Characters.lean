/-
The characters of a handlebody that vanish on the curves of all handles but one.
-/
import Canon.Casson.Walker.CorrectionTerm
import Canon.Lemmas.Casson.HomologyMatrix
import Canon.Lemmas.Walker.Assembly.Slopes
import Canon.Lemmas.Walker.CorrectionSum.Parity
import Canon.Lemmas.Walker.CorrectionSum.Slide

/-!
# Characters of a handlebody

A handlebody is given by the words `u` in its free group that the standard generators of the
punctured boundary surface become.  Fix a slope on every handle but one.  The characters of the
handlebody that are `1` on the curves of these slopes contain a one-parameter group.  On the last
handle its rate on the curve of slope `c` is the determinant that belongs to this slope.  They also
contain a character of order two that is `-1` on one of any two curves on the last handle that cross
once.

## Main definitions

* `ComparisonTheorems.Walker.slopeDet u s`: the determinant of the classes of the curves of slope `s i`.
* `ComparisonTheorems.Walker.slopeValue i s`: the value of characters on the curve of slope `s` on the
  handle `i`.
* `ComparisonTheorems.Walker.handleCharacters u s j`: the characters of the handlebody that are `1` on the
  curves of slope `s i` on the handles `i ≠ j`.
* `ComparisonTheorems.Walker.handleLine u s j`: the direction of the one-parameter group.

## Main results

* `ComparisonTheorems.Walker.slideData_handle`: the characters slide along the one-parameter group.
* `ComparisonTheorems.Walker.exists_involution`: the character of order two.
-/

open Casson.IsCassonOrientation Function
open scoped Matrix Real

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ}

/-! ### Slopes -/

/-- The value of characters on the class `q a + p b`, where `a` and `b` are the two generators of
the handle `i` and `(p, q) = s`. -/
def slopeValue (i : Fin g) (s : ℤ × ℤ) : (FreeGroup (Fin (2 * g)) →* Circle) →* Circle :=
  MonoidHom.eval (evenTerms FreeGroup.of i) ^ s.2 * MonoidHom.eval (oddTerms FreeGroup.of i) ^ s.1

/-- The value of a character on a curve of given slope. -/
theorem slopeValue_apply (i : Fin g) (s : ℤ × ℤ) (χ : FreeGroup (Fin (2 * g)) →* Circle) :
    slopeValue i s χ =
      χ (evenTerms FreeGroup.of i) ^ s.2 * χ (oddTerms FreeGroup.of i) ^ s.1 := by
  simp [slopeValue]

/-- The values on the curves of a handle are additive in the slope. -/
theorem slopeValue_add (i : Fin g) (s t : ℤ × ℤ) :
    slopeValue i (s + t) = slopeValue i s * slopeValue i t := by
  simp [slopeValue, zpow_add, mul_mul_mul_comm]

/-- The value of a character with a logarithm on a curve of given slope. -/
theorem slopeValue_character (i : Fin g) (s : ℤ × ℤ)
    (v : Additive (FreeGroup (Fin (2 * g))) →+ ℝ) :
    slopeValue i s (character v) = Circle.exp (2 * π *
      (s.2 * v (.ofMul (evenTerms FreeGroup.of i)) +
        s.1 * v (.ofMul (oddTerms FreeGroup.of i)))) := by
  simp [slopeValue_apply, character, mul_add, Circle.exp_add, mul_left_comm,
    ← Circle.exp_intCast_mul]

/-! ### Integral classes -/

/-- The homomorphism to the real numbers that takes an element to the product of its class in the
homology of a free group, a vector of integers, with `w`. -/
def integralClass {F : Type*} [Group F] (h : F →* FreeGroup (Fin g)) (w : Fin g → ℤ) :
    Additive F →+ ℝ where
  toFun γ := (w ⬝ᵥ exponentSum (FreeGroupBasis.ofFreeGroup (Fin g)) (h γ.toMul) : ℤ)
  map_zero' := by simp [Casson.exponentSum_one]
  map_add' γ δ := by simp [Casson.exponentSum_mul, dotProduct_add]

variable (u : Fin (2 * g) → FreeGroup (Fin g)) (s : Fin g → ℤ × ℤ) (j : Fin g)

/-- The value of an integral class on a curve of given slope. -/
theorem slopeValue_integralClass (w : Fin g → ℤ) (t : ℝ) (i : Fin g) :
    slopeValue i (s i) (character (t • integralClass (FreeGroup.lift u) w)) =
      Circle.exp (2 * π * (((w ᵥ* slopeMatrix (classMatrix (evenTerms u))
        (classMatrix (oddTerms u)) s) i : ℤ) * t)) := by
  rw [slopeValue_character]
  congr 2
  simp only [AddMonoidHom.smul_apply, integralClass, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    toMul_ofMul, smul_eq_mul, Matrix.vecMul, dotProduct, slopeMatrix, classMatrix, Matrix.of_apply,
    evenTerms, oddTerms, FreeGroup.lift_apply_of, Int.cast_sum, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

/-- The characters with an integral logarithm come from the handlebody. -/
theorem exists_comp_eq_character (w : Fin g → ℤ) (t : ℝ) : ∃ ψ : FreeGroup (Fin g) →* Circle,
    ψ.comp (FreeGroup.lift u) = character (t • integralClass (FreeGroup.lift u) w) :=
  ⟨character (t • integralClass (MonoidHom.id _) w), rfl⟩

/-! ### The one-parameter group -/

/-- The characters of the handlebody that are `1` on the curves of slope `s i` on the handles
`i ≠ j`. -/
def handleCharacters : Subgroup (FreeGroup (Fin (2 * g)) →* Circle) :=
  (MonoidHom.compHom' (FreeGroup.lift u)).range ⊓ ⨅ i, ⨅ _ : i ≠ j, (slopeValue i (s i)).ker

/-- The determinant of the classes of the curves of slope `s i` in the homology of the handlebody
with the words `u`. -/
def slopeDet : ℤ :=
  (slopeMatrix (classMatrix (evenTerms u)) (classMatrix (oddTerms u)) s).det

/-- The direction of the one-parameter group of characters of the handlebody that are `1` on the
curves of slope `s i` on the handles `i ≠ j`. -/
def handleLine : Additive (FreeGroup (Fin (2 * g))) →+ ℝ :=
  integralClass (FreeGroup.lift u)
    ((slopeMatrix (classMatrix (evenTerms u)) (classMatrix (oddTerms u)) s).adjugate j)

variable {u s j}

/-- The conditions for the characters of the handlebody that are `1` on the curves of the handles
`i ≠ j`. -/
theorem mem_handleCharacters {χ : FreeGroup (Fin (2 * g)) →* Circle} : χ ∈ handleCharacters u s j ↔
    (∃ ψ : FreeGroup (Fin g) →* Circle, ψ.comp (FreeGroup.lift u) = χ) ∧
      ∀ i ≠ j, slopeValue i (s i) χ = 1 := by
  refine and_congr Iff.rfl ?_
  simp [MonoidHom.mem_ker]

/-- The product of the row `j` of the adjugate with the classes of the curves on the handles: it
vanishes except on the handle `j`, where it is the determinant. -/
theorem adjugate_vecMul_slopeMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (α β : Matrix ι ι ℤ)
    (s : ι → ℤ × ℤ) (j : ι) (c : ℤ × ℤ) (i : ι) :
    ((slopeMatrix α β s).adjugate j ᵥ* slopeMatrix α β (update s j c)) i =
      if i = j then (slopeMatrix α β (update s j c)).det else 0 := by
  have h : ((slopeMatrix α β s).adjugate j ᵥ* slopeMatrix α β (update s j c)) i =
      ((slopeMatrix α β s).updateCol j ((slopeMatrix α β (update s j c)).col i)).det := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    rfl
  rw [h]
  split_ifs with hi
  · rw [hi, slopeMatrix_update]
    congr 1
    ext k l
    rcases eq_or_ne l j with rfl | hl <;> simp [*]
  · rw [← Matrix.det_updateCol_eq_zero hi]
    congr 2
    ext k
    simp [slopeMatrix, hi]

/-- The values of the one-parameter group on the curves of the handles. -/
theorem slopeValue_handleLine (c : ℤ × ℤ) (t : ℝ) (i : Fin g) :
    slopeValue i (update s j c i) (character (t • handleLine u s j)) =
      Circle.exp (2 * π * ((if i = j then slopeDet u (update s j c) else 0 : ℤ) * t)) := by
  rw [handleLine, slopeValue_integralClass, adjugate_vecMul_slopeMatrix, slopeDet]

/-- The one-parameter group consists of characters that are `1` on the curves of the other
handles. -/
theorem character_handleLine_mem (t : ℝ) :
    character (t • handleLine u s j) ∈ handleCharacters u s j :=
  mem_handleCharacters.2 ⟨exists_comp_eq_character _ _ _, fun i hi => by
    have h1 := slopeValue_handleLine (u := u) (s := s) (j := j) (s j) t i
    simpa [hi] using h1⟩

/-- **Sliding the characters of a handlebody** from one slope on the handle `j` to others, along the
one-parameter group of those that are `1` on the curves of the other handles. -/
theorem slideData_handle {σ τ : ℤ × ℤ} (hσ : 0 < slopeDet u (update s j σ))
    (hτ : 0 < slopeDet u (update s j τ)) {ε : handleCharacters u s j} (hε : ε * ε = 1)
    (hεσ : slopeValue j σ ε = -1) :
    SlideData ((slopeValue j σ).comp (Subgroup.subtype _))
      ((slopeValue j τ).comp (Subgroup.subtype _))
      (fun t => ⟨_, character_handleLine_mem t⟩) (slopeDet u (update s j σ))
      (slopeDet u (update s j τ)) ε where
  add t u := Subtype.ext <| MonoidHom.ext fun γ => by
    simp [character, add_mul, mul_add, Circle.exp_add]
  left t := by simpa using slopeValue_handleLine (u := u) (s := s) (j := j) σ t j
  right t := by simpa using slopeValue_handleLine (u := u) (s := s) (j := j) τ t j
  left_pos := by exact_mod_cast hσ
  right_pos := by exact_mod_cast hτ
  sq := hε
  left_eps := hεσ

/-- There is a character of order two of the handlebody that is `1` on the curves of slope `s i` on
the handles `i ≠ j`, and `-1` on one of two curves on the handle `j` that cross once. -/
theorem exists_involution (hu : commutatorWord u = 1) (hu' : Surjective (FreeGroup.lift u))
    (hs : ∀ i, IsCoprime (s i).1 (s i).2) {σ τ : ℤ × ℤ} (hστ : σ.1 * τ.2 - σ.2 * τ.1 = 1) :
    ∃ ε ∈ handleCharacters u s j, ε * ε = 1 ∧ (slopeValue j σ ε = -1 ∨ slopeValue j τ ε = -1) := by
  choose y v hyv using hs
  let t := update (fun i => (-v i, y i)) j τ
  have hst : ∀ i, (update s j σ i).1 * (t i).2 - (update s j σ i).2 * (t i).1 = 1 := fun i => by
    rcases eq_or_ne i j with rfl | hi
    · simpa [t] using hστ
    · simp only [t, update_of_ne hi]
      linear_combination hyv i
  obtain ⟨w, hw, hwj⟩ := exists_odd_slopeMatrix (classMatrix_mul_transpose_comm hu)
    (exists_classMatrix_mulVec hu') hst j
  have heven : ∀ n : ℤ, Even n → Circle.exp (2 * π * (n * (1 / 2))) = 1 := fun n ⟨m, hm⟩ =>
    Circle.exp_eq_one.2 ⟨m, by rw [hm]; push_cast; ring⟩
  have hodd : ∀ n : ℤ, Odd n → Circle.exp (2 * π * (n * (1 / 2))) = -1 := fun n ⟨m, hm⟩ => by
    have h1 : 2 * π * ((n : ℝ) * (1 / 2)) = 2 * π * ((2 * m : ℤ) * (1 / 2)) + π := by
      rw [hm]
      push_cast
      ring
    rw [h1, Circle.exp_add, heven _ (even_two_mul m), exp_pi, one_mul]
  refine ⟨character ((1 / 2 : ℝ) • integralClass (FreeGroup.lift u) w), mem_handleCharacters.2
    ⟨exists_comp_eq_character _ _ _, fun i hi => ?_⟩, ?_, hwj.imp (fun h => ?_) fun h => ?_⟩
  · have h1 := slopeValue_integralClass u (update s j σ) w (1 / 2) i
    rwa [update_of_ne hi, heven _ (hw i hi)] at h1
  · refine MonoidHom.ext fun γ => ?_
    show Circle.exp _ * Circle.exp _ = 1
    rw [← Circle.exp_add, Circle.exp_eq_one]
    exact ⟨w ⬝ᵥ exponentSum _ (FreeGroup.lift u γ), by simp [integralClass]; ring⟩
  · have h1 := slopeValue_integralClass u (update s j σ) w (1 / 2) j
    rwa [update_self, hodd _ h] at h1
  · have h1 := slopeValue_integralClass u t w (1 / 2) j
    rwa [show t j = τ from update_self .., hodd _ h] at h1

end ComparisonTheorems.Walker

end
