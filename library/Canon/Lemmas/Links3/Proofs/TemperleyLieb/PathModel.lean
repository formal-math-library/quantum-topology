import Canon.Lemmas.JonesDichotomy.NormalForm
import Canon.Published3.TemperleyLieb.BraidWord
import Canon.Published3.TemperleyLieb.PathModel

/-!
# The path model at a generic loop value

The matrices of the Temperley–Lieb generators at a generic loop value are those of the path model
with the ratios of the weights as coefficients. The matrices of the letters of a braid word are the
resolved letters, and their normal forms are these up to a scalar.

## Main results

* `Published3.Links.PathModel.tl_eq_generator`: the generators.
* `Published3.Links.PathModel.letterMatrix_eq_resolveLetter`: the letters of a braid word.
* `Published3.Links.PathModel.normLetter_eq_smul_resolveLetter`: their normal forms.
-/

open JonesRep.Generic

namespace Published3.Links.PathModel

variable {K : Type*} [Field K] (r n ℓ : ℕ)

/-- **The generators.**  The matrices at the loop value `δ` are those of the path model in which a
minimum contributes the ratio of the weights on its two sides and a maximum contributes `1`. -/
theorem tl_eq_generator (δ : K) :
    tl δ r n ℓ = Published3.PathModel.generator (fun z x => weight δ x / weight δ z)
      (fun _ _ => 1) r n ℓ := by
  funext i p q
  simp only [tl, Published3.PathModel.generator, mul_one]

/-- **The letters of a braid word.**  The matrix of a letter is the letter with its crossing
resolved, for the scalars `A` and `A⁻¹`. -/
theorem letterMatrix_eq_resolveLetter (A : Kˣ) :
    letterMatrix A r n ℓ = resolveLetter (A : K) ((A⁻¹ : Kˣ) : K) (tl (loop A) r n ℓ) := by
  funext x
  rw [letterMatrix, resolveLetter, add_comm (_ • tl _ _ _ _ _) (((A⁻¹ : Kˣ) : K) • _)]

/-- For every `z` the normal form of a letter is a resolved letter, with scalars that depend on the
sign of the letter. -/
theorem normLetter_eq_resolveLetter (z : K) (x : Fin (n - 1) × Bool) :
    normLetter z r n ℓ x = resolveLetter (if x.2 then 1 else -z) (if x.2 then z else -z ^ 2)
      (tl (-z - z⁻¹) r n ℓ) x := by
  rcases x with ⟨i, _ | _⟩ <;> simp [normLetter, resolveLetter, sub_eq_add_neg]

/-- **The normal form of a letter.**  For `z = A⁻²` the normal form of a letter is the resolved
letter, for the scalars `A` and `A⁻¹`, divided by `A` for a generator and by `-A³` for an
inverse. -/
theorem normLetter_eq_smul_resolveLetter (A : Kˣ) (x : Fin (n - 1) × Bool) :
    normLetter (((A⁻¹ : Kˣ) : K) ^ 2) r n ℓ x = (if x.2 then (A : K) else -(A : K) ^ 3)⁻¹ •
      resolveLetter (A : K) ((A⁻¹ : Kˣ) : K) (tl (loop A) r n ℓ) x := by
  have h : (if x.2 then (A : K) else -(A : K) ^ 3) ≠ 0 := by
    split_ifs <;> simp
  rw [← letterMatrix_eq_resolveLetter, letterMatrix_eq_smul_normLetter, smul_smul,
    inv_mul_cancel₀ h, one_smul]

end Published3.Links.PathModel
