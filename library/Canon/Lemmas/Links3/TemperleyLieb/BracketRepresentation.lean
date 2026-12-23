/-
Values of the bracket representation of the braid groups.
-/
import Canon.Lemmas.Links3.TemperleyLieb.TensorAction
import Canon.Published3.TemperleyLieb.BracketRepresentation

/-!
# Values of the bracket representation

* `Published3.TemperleyLieb.bracketRep_sigma`, `Published3.TemperleyLieb.bracketRep_sigma_inv`: the
  generators and their inverses.
* `Published3.TemperleyLieb.cupCapOp_apply_eq`: the operator `e_i` in coordinates, as in a vertex
  model: equal letters give zero, and different letters are kept with a weight or exchanged.
-/

namespace Published3.TemperleyLieb

variable {R : Type*} [CommRing R] (A : Rˣ) {n : ℕ}

/-- A generator acts by `A + A⁻¹ e_i`. -/
theorem bracketRep_sigma (i : Fin (n - 1)) :
    bracketRep A n (BraidGroup.sigma i) =
      (A : R) • 1 + ((A⁻¹ : Rˣ) : R) • Export.cupCapOp (A ^ 2) (Export.leftPos i)
        (Export.rightPos i) := by
  have h : TemperleyLieb.braidRep n A (BraidGroup.sigma i) = TemperleyLieb.braidGenerator n A i :=
    PresentedGroup.toGroup.of _
  have h1 : bracketRep A n (BraidGroup.sigma i) = Export.tlTensorAction (A ^ 2) n
      (TemperleyLieb.braidGenerator n A i : (TemperleyLieb R _ n)ˣ) :=
    congrArg (fun u : (TemperleyLieb R _ n)ˣ => Export.tlTensorAction (A ^ 2) n u) h
  have h2 : Export.tlTensorAction (A ^ 2) n (TemperleyLieb.e R _ n i) =
      Export.cupCapOp (A ^ 2) (Export.leftPos i) (Export.rightPos i) :=
    TemperleyLieb.Model.lift_e ..
  rw [h1, ← h2]
  exact (map_add _ _ _).trans (congrArg₂ _ ((map_smul _ _ _).trans (congrArg _ (map_one _)))
    (map_smul _ _ _))

/-- The inverse of a generator acts by `A⁻¹ + A e_i`. -/
theorem bracketRep_sigma_inv (i : Fin (n - 1)) :
    bracketRep A n (BraidGroup.sigma i)⁻¹ =
      ((A⁻¹ : Rˣ) : R) • 1 + (A : R) • Export.cupCapOp (A ^ 2) (Export.leftPos i)
        (Export.rightPos i) := by
  have h : TemperleyLieb.braidRep n A (BraidGroup.sigma i)⁻¹ =
      (TemperleyLieb.braidGenerator n A i)⁻¹ :=
    (map_inv _ _).trans (congrArg _ (PresentedGroup.toGroup.of _))
  have h1 : bracketRep A n (BraidGroup.sigma i)⁻¹ = Export.tlTensorAction (A ^ 2) n
      ((TemperleyLieb.braidGenerator n A i)⁻¹ : (TemperleyLieb R _ n)ˣ) :=
    congrArg (fun u : (TemperleyLieb R _ n)ˣ => Export.tlTensorAction (A ^ 2) n u) h
  have h2 : Export.tlTensorAction (A ^ 2) n (TemperleyLieb.e R _ n i) =
      Export.cupCapOp (A ^ 2) (Export.leftPos i) (Export.rightPos i) :=
    TemperleyLieb.Model.lift_e ..
  rw [h1, ← h2]
  exact (map_add _ _ _).trans (congrArg₂ _ ((map_smul _ _ _).trans (congrArg _ (map_one _)))
    (map_smul _ _ _))

/-- The cup after the cap on the factors `a` and `b`, in coordinates. Equal letters give zero; two
different letters stay, with the weight `-ζ` if the first of them is `0` and `-ζ⁻¹` if it is `1`, or
change places, with the weight `1`. -/
theorem cupCapOp_apply_eq (ζ : Rˣ) {a b : Fin n} (hab : a ≠ b) (f : (Fin n → Fin 2) → R)
    (s : Fin n → Fin 2) :
    Export.cupCapOp ζ a b f s = if s a = s b then 0 else
      (if s a = 0 then -(ζ : R) else -((ζ⁻¹ : Rˣ) : R)) * f s + f (s ∘ Equiv.swap a b) := by
  have h1 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have h2 : Export.setLetters s a b (s a) (s b) = s := by
    funext c
    simp only [Export.setLetters, Function.update_apply]
    split_ifs with h h' <;> simp [*]
  have h3 : Export.setLetters s a b (s b) (s a) = s ∘ Equiv.swap a b := by
    funext c
    simp only [Export.setLetters, Function.update_apply, Function.comp_apply,
      Equiv.swap_apply_def]
    split_ifs with h h' h' <;> simp_all
  obtain ⟨h00, h01, h10, h11⟩ := Export.cupWeight_values ζ
  rw [Export.cupCapOp_apply]
  rcases h1 (s a) with ha | ha <;> rcases h1 (s b) with hb | hb <;> rw [ha, hb] at h2 h3 ⊢
  · simp [h00]
  · rw [h2, h3, h01]
    simp only [zero_ne_one, if_false, if_true]
    linear_combination f (s ∘ Equiv.swap a b) * ζ.mul_inv
  · rw [h2, h3, h10]
    simp only [one_ne_zero, if_false]
    ring
  · simp [h11]

end Published3.TemperleyLieb
