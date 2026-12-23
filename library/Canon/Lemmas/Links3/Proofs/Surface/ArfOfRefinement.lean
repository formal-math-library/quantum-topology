import Canon.Lemmas.FoundationalLemmas.StableStem.Refinements
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.Standard
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.RefinementTransitivity

/-!
# The Arf invariant of a quadratic refinement on the integral homology

The computation of the abelianised Torelli group uses functions `q` on the free abelian group `H`
with basis `a i`, `b i` and with `q (x + y) = q x + q y + x · y` modulo two, and the sum over the
handles of the products `q (a i) q (b i)`.  Such a function is a quadratic form on `H / 2 H`, and
the sum is the Arf invariant of this form.

## Main results

* `Published3.Links.ArfSum.existsUnique_quadraticForm`
* `Published3.Links.ArfSum.arf_eq_arfSum`
-/

open StableMappingClass StableMappingClass.TorelliAbelianisation
open Surface.Johnson (Homology form form_single J_entries)

noncomputable section

namespace Published3.Links.ArfSum

variable {g : ℕ}

/-- The class modulo two of an integral vector. -/
abbrev modTwo (x : Homology g) : Fin g ⊕ Fin g → ZMod 2 := fun z => (x z : ZMod 2)

/-- The class of a sum is the sum of the classes. -/
theorem modTwo_add (x y : Homology g) : modTwo (x + y) = modTwo x + modTwo y :=
  funext fun z => by simp [modTwo]

/-- Every vector modulo two is the class of an integral vector. -/
theorem modTwo_surjective : Function.Surjective (modTwo (g := g)) := fun v =>
  ⟨Finsupp.equivFunOnFinite.symm fun z => ((v z).val : ℤ), funext fun z => by simp [modTwo]⟩

/-- A refinement depends on the class modulo two only. -/
theorem eq_of_modTwo_eq {q : Homology g → ZMod 2} (hq : IsRefinement q) {x y : Homology g}
    (h : modTwo x = modTwo y) : q x = q y := by
  have hd : ∀ z, ∃ n : ℤ, x z = y z + 2 * n := fun z => by
    obtain ⟨n, hn⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun h z).symm
    exact ⟨n, by push_cast at hn; omega⟩
  choose n hn using hd
  let u : Homology g := Finsupp.equivFunOnFinite.symm n
  have hx : x = y + (u + u) := Finsupp.ext fun z => by
    simp only [Finsupp.add_apply, hn z]
    change _ = y z + (n z + n z)
    ring
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [hx, hq, hq u u, map_add, Unimodular.form_self]
  push_cast
  linear_combination (q u + (form y u : ZMod 2)) * h2

/-- The form modulo two is the standard symplectic form over the field with two elements. -/
theorem form_modTwo (x y : Homology g) :
    (form x y : ZMod 2) = Matrix.toBilin' (Matrix.J (Fin g) (ZMod 2)) (modTwo x) (modTwo y) := by
  have hJ : ∀ p q, (Matrix.J (Fin g) ℤ p q : ZMod 2) = Matrix.J (Fin g) (ZMod 2) p q := by
    rintro (p | p) (q | q) <;> simp [Matrix.J, Matrix.one_apply]
  simp only [form, Finsupp.linearCombination_apply, Finsupp.sum_fintype, zero_smul, implies_true,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, zero_mul, Matrix.toBilin'_apply]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by rw [hJ]; ring

/-- **Refinements are quadratic forms modulo two.** -/
theorem existsUnique_quadraticForm {q : Homology g → ZMod 2} (hq : IsRefinement q) :
    ∃! Q : QuadraticForm (ZMod 2) (Fin g ⊕ Fin g → ZMod 2), ∀ x : Homology g,
      Q (modTwo x) = q x := by
  choose lift hlift using modTwo_surjective (g := g)
  obtain ⟨r, hr, -⟩ := FoundationalLemmas.StableStem.existsUnique_refinement_of_add
    (b := Matrix.toBilin' (Matrix.J (Fin g) (ZMod 2))) (fun v => q (lift v)) fun v w => by
      conv_rhs => rw [← hlift v, ← hlift w, ← form_modTwo, hlift, hlift, ← hq]
      refine eq_of_modTwo_eq hq ((hlift _).trans ?_)
      rw [modTwo_add, hlift, hlift]
  have hQ : ∀ x, r.toQuadraticForm (modTwo x) = q x := fun x =>
    (hr _).trans (eq_of_modTwo_eq hq (hlift _))
  refine ⟨r.toQuadraticForm, hQ, fun Q h => QuadraticMap.ext fun v => ?_⟩
  obtain ⟨x, rfl⟩ := modTwo_surjective v
  rw [h, hQ]

/-- **The Arf invariant** of a refinement, computed on the handles, is the Arf invariant of its
quadratic form modulo two. -/
theorem arf_eq_arfSum {q : Homology g → ZMod 2} (hq : IsRefinement q)
    (Q : QuadraticForm (ZMod 2) (Fin g ⊕ Fin g → ZMod 2)) (hQ : ∀ x : Homology g,
      Q (modTwo x) = q x) : Q.arf = arfSum q := by
  have hB : ∀ z, Pi.basisFun (ZMod 2) (Fin g ⊕ Fin g) z = modTwo (Finsupp.single z 1) := fun z =>
    funext fun w => by simp [modTwo, Finsupp.single_apply, Pi.single_apply, eq_comm]
  have hp : ∀ x y : Homology g, QuadraticMap.polar Q (modTwo x) (modTwo y) = form x y :=
    fun x y => by
      rw [QuadraticMap.polar, ← modTwo_add, hQ, hQ, hQ, hq]
      ring
  have hnd : ∀ v, (∀ w, QuadraticMap.polar Q v w = 0) → v = 0 := fun v h => by
    obtain ⟨x, rfl⟩ := modTwo_surjective v
    funext z
    rcases z with i | i
    · simpa [hp, Unimodular.form_single_inr] using h (modTwo (Finsupp.single (.inr i) 1))
    · simpa [hp, Unimodular.form_single_inl] using h (modTwo (Finsupp.single (.inl i) 1))
  have key := FoundationalLemmas.StableStem.coe_arf_eq_signClass Q hnd
  rw [QuadraticForm.signedCount_of_symplecticBasis Q (Pi.basisFun (ZMod 2) (Fin g ⊕ Fin g))
    (fun i j => by rw [hB, hB, hp, form_single, (J_entries i j).1, Int.cast_zero])
    (fun i j => by rw [hB, hB, hp, form_single, (J_entries i j).2.1, Int.cast_zero])
    (fun i j => by
      rw [hB, hB, hp, form_single, (J_entries i j).2.2.1]
      split_ifs <;> simp [CharTwo.neg_eq]),
    QuadraticForm.signClass_pos_mul_zmodTwoSign (by positivity)] at key
  simpa only [hB, hQ] using WithTop.coe_injective key

end Published3.Links.ArfSum
