/-
Logarithms of the common characters of two sides of a splitting, for the standard slopes.
-/
import Canon.Lemmas.Walker.CorrectionSum.Order
import Canon.Lemmas.Walker.Exchange.StratifiedFamily
import Canon.Lemmas.Walker.Turning.Formula
import Canon.Lemmas.Walker.Turning.Logarithm

/-!
# The line of characters for the standard slopes

The second side of a splitting has the slope `(1, 0)` on all handles but one.  When the slope on the
last handle changes, the characters that the two sides have in common move along the one-parameter
group `handleLine`.  This file gives the values of this group on the curves of the handles, for the
standard slopes, together with the logarithms of the characters at the start and the arguments of
the normal vectors of the first side along the line.

## Main results

* `ComparisonTheorems.Walker.exists_standardLogarithm`: the logarithm of a character of slope `(1, 1)`.
* `ComparisonTheorems.Walker.handleLine_standard`: the values of the one-parameter group.
* `ComparisonTheorems.Walker.exists_isArgument_line`: an argument of the normal vectors along the line.
-/

open Casson.IsCassonOrientation Function
open scoped Real

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {u : Fin (2 * g) → FreeGroup (Fin g)} {s : Fin g → ℤ × ℤ} {j : Fin g}

/-- Every character of a free group has a logarithm. -/
theorem exists_character_eq {ι G : Type*} [Group G] (x : FreeGroupBasis ι G) (ψ : G →* Circle) :
    ∃ y : Additive G →+ ℝ, character y = ψ :=
  ⟨basisLogarithm x (MonoidHom.id G) fun i => turn (ψ (x i)), x.ext_hom _ _ fun i => by
    have h1 : basisLogarithm x (MonoidHom.id G) (fun i => turn (ψ (x i))) (.ofMul (x i)) =
        turn (ψ (x i)) := by simp [basisLogarithm]
    exact (congrArg (fun r => Circle.exp (2 * π * r)) h1).trans (exp_turn _)⟩

/-- The standard logarithm of a character of slope `(1, 1)` on the handle `j` and `(1, 0)` on the
others: it is `0` on the second curve of each other handle, and on the handle `j` its values are
opposite. -/
theorem exists_standardLogarithm (hs : ∀ i, s i = (1, 0)) {χ : FreeGroup (Fin (2 * g)) →* Circle}
    (hχ : χ ∈ slopeCharacters u (update s j (1, 1))) :
    ∃ v : Additive (FreeGroup (Fin (2 * g))) →+ ℝ, character v = χ ∧
      (∀ i ≠ j, v (.ofMul (oddTerms FreeGroup.of i)) = 0) ∧
      v (.ofMul (evenTerms FreeGroup.of j)) = turn (χ (evenTerms FreeGroup.of j)) ∧
      v (.ofMul (oddTerms FreeGroup.of j)) = -turn (χ (evenTerms FreeGroup.of j)) := by
  obtain ⟨B, ha, hb⟩ := exists_basis_evenTerms_oddTerms (FreeGroupBasis.ofFreeGroup (Fin (2 * g)))
  have ha' (i : Fin g) : evenTerms FreeGroup.of i = B (.inl i) := congrFun ha i
  have hb' (i : Fin g) : oddTerms FreeGroup.of i = B (.inr i) := congrFun hb i
  let f : Fin g ⊕ Fin g → ℝ := Sum.elim (fun i => turn (χ (evenTerms FreeGroup.of i)))
    fun i => if i = j then -turn (χ (evenTerms FreeGroup.of j)) else 0
  have hf (k : Fin g ⊕ Fin g) : basisLogarithm B (MonoidHom.id _) f (.ofMul (B k)) = f k := by
    simp [basisLogarithm]
  refine ⟨basisLogarithm B (MonoidHom.id _) f, ?_, fun i hi => ?_, ?_, ?_⟩
  · refine B.ext_hom _ _ fun k => ?_
    change Circle.exp (2 * π * basisLogarithm B (MonoidHom.id _) f (.ofMul (B k))) = χ (B k)
    rw [hf]
    rcases k with i | i
    · simp only [f, Sum.elim_inl, ← ha', exp_turn]
    · simp only [f, Sum.elim_inr, ← hb']
      have h1 := hχ.2 i
      rw [slopeValue_apply] at h1
      rcases eq_or_ne i j with rfl | hi
      · rw [if_pos rfl, mul_neg, Circle.exp_neg, exp_turn]
        simp only [update_self, zpow_one] at h1
        exact inv_eq_of_mul_eq_one_right h1
      · rw [if_neg hi, mul_zero, Circle.exp_zero]
        simpa [hi, hs] using h1.symm
  · exact (congrArg (fun γ => basisLogarithm B (MonoidHom.id _) f (.ofMul γ)) (hb' i)).trans
      ((hf _).trans (if_neg hi))
  · exact (congrArg (fun γ => basisLogarithm B (MonoidHom.id _) f (.ofMul γ)) (ha' j)).trans (hf _)
  · exact (congrArg (fun γ => basisLogarithm B (MonoidHom.id _) f (.ofMul γ)) (hb' j)).trans
      ((hf _).trans (if_pos rfl))

/-- The value of the one-parameter group on a curve of the slope `c` is `0` on each handle other
than `j`, and on the handle `j` it is the determinant for the slope `c`. -/
theorem handleLine_apply (c : ℤ × ℤ) (i : Fin g) :
    (update s j c i).2 * handleLine u s j (.ofMul (evenTerms FreeGroup.of i)) +
        (update s j c i).1 * handleLine u s j (.ofMul (oddTerms FreeGroup.of i)) =
      if i = j then (slopeDet u (update s j c) : ℝ) else 0 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (adjugate_vecMul_slopeMatrix (classMatrix (evenTerms u))
    (classMatrix (oddTerms u)) s j c i)
  rw [apply_ite Int.cast, Int.cast_zero] at h
  refine Eq.trans ?_ h
  simp only [handleLine, integralClass, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul,
    Matrix.vecMul, dotProduct, slopeMatrix, classMatrix, Matrix.of_apply, evenTerms, oddTerms,
    FreeGroup.lift_apply_of, Int.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

/-- The values of the one-parameter group for the standard slopes. -/
theorem handleLine_standard (hs : ∀ i, s i = (1, 0)) :
    handleLine u s j (.ofMul (evenTerms FreeGroup.of j)) = slopeDet u (update s j (0, 1)) ∧
      handleLine u s j (.ofMul (oddTerms FreeGroup.of j)) = slopeDet u (update s j (1, 0)) ∧
      ∀ i ≠ j, handleLine u s j (.ofMul (oddTerms FreeGroup.of i)) = 0 := by
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · simpa using handleLine_apply (u := u) (s := s) (j := j) (0, 1) j
  · simpa using handleLine_apply (u := u) (s := s) (j := j) (1, 0) j
  · simpa [hi, hs] using handleLine_apply (u := u) (s := s) (j := j) (1, 0) i

/-- The normal vectors of a handlebody moved by twists have an argument along a line of characters,
for all times of the twists. -/
theorem exists_isArgument_line {F Γ G : Type*} [Group F] [Group Γ] [Group G] {a b : Fin g → F}
    {B : FreeGroupBasis (Fin g ⊕ Fin g) F} (ha : a = fun i => B (.inl i))
    (hb : b = fun i => B (.inr i)) {p : F →* Γ} (hp : Surjective p)
    (hR : p (SU2Rep.commutatorProd a b g) = 1) {j : Γ →* G} (hj : Surjective j)
    (x : FreeGroupBasis (Fin g) G) {m : ℕ} (T : Fin m → HandleCurve Γ g) {y₀ y₁ : Additive G →+ ℝ}
    {v ℓ : Additive F →+ ℝ} (hv : character (y₀.comp (j.comp p).toAdditive) = character v)
    (hℓ : y₁.comp (j.comp p).toAdditive = ℓ) :
    ∃ A, IsArgument a b (fun q : ℝ × (Fin m → ℝ) => v + q.1 • ℓ)
      (fun q => normalVectors (movedRestrictions p j (twistProd T q.2)) (character (v + q.1 • ℓ)))
      A := by
  let ν : Additive F →+ ℝ := v - y₀.comp (j.comp p).toAdditive
  have hν : character ν = 1 := character_sub_eq_one hv.symm
  let w (q : ℝ × (Fin m → ℝ)) : Additive G →+ ℝ := y₀ + q.1 • y₁
  have hw (q : ℝ × (Fin m → ℝ)) : (w q).comp (j.comp p).toAdditive + ν = v + q.1 • ℓ := by
    subst hℓ
    refine AddMonoidHom.ext fun γ => ?_
    change y₀ (.ofMul (j (p γ.toMul))) + q.1 * y₁ (.ofMul (j (p γ.toMul))) +
      (v γ - y₀ (.ofMul (j (p γ.toMul)))) = v γ + q.1 * y₁ (.ofMul (j (p γ.toMul)))
    ring
  obtain ⟨V, hV⟩ := (isStratifiedFamily_twistProd T).exists_hasMatrix ha hb hp hR hj x
    (S := ℝ × (Fin m → ℝ)) (τ := Prod.snd) continuous_snd (w := w)
    (v := fun q => (w q).comp (j.comp p).toAdditive)
    (fun i => by simp only [w, AddMonoidHom.add_apply, AddMonoidHom.smul_apply]; fun_prop)
    fun _ _ => rfl
  obtain ⟨A, hA⟩ := exists_isArgument hV
  refine ⟨_, (hA.add hν fun i => ?_).comp (f := id) continuous_id (fun q => (hw q)) fun q => ?_⟩
  · simp only [w, AddMonoidHom.comp_apply, AddMonoidHom.add_apply, AddMonoidHom.smul_apply]
    fun_prop
  · rw [← hw, character_add, hν, mul_one]
    rfl

end ComparisonTheorems.Walker
