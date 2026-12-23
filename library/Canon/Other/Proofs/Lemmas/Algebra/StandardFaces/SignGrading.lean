import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.Graded
import Mathlib.Algebra.Field.ZMod

/-!
# Gradings by the signs of endomorphisms

Leading-term data are graded by an elementary abelian group of exponent two as soon as
endomorphisms of the algebra multiply the basis by signs that tell the classes apart.
-/

noncomputable section

namespace Canon.StandardFaces.Data

variable {ι G k A J : Type*} [AddCommGroup G] {S : Shape ι} [Field k] [Ring A] [Algebra k A]
  {D : Data S k A} {cls : (ι → ℕ) →+ G}

/-- An endomorphism that multiplies the basis by signs multiplies each coordinate by its sign. -/
theorem repr_of_signs (W : G →+ (J → ZMod 2)) (σ : J → A →ₐ[k] A)
    (hσ : ∀ j (s : S.L), σ j (D.basis s) = (-1 : k) ^ (W (cls s) j).val • D.basis s) (j : J)
    (x : A) (z : S.L) :
    D.basis.repr (σ j x) z = (-1 : k) ^ (W (cls z) j).val * D.basis.repr x z := by
  refine LinearMap.congr_fun (f := (Finsupp.lapply z).comp
      (D.basis.repr.toLinearMap.comp (σ j).toLinearMap))
    (g := (-1 : k) ^ (W (cls z) j).val • (Finsupp.lapply z).comp D.basis.repr.toLinearMap)
    (D.basis.ext fun u => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_coe, hσ,
    map_smul, LinearMap.smul_apply, Finsupp.lapply_apply, D.basis.repr_self, smul_eq_mul]
  rcases eq_or_ne z u with rfl | hne
  · rfl
  · simp [Ne.symm hne]

/-- Data whose basis consists of common eigenvectors of algebra endomorphisms, with signs that
determine the class, are graded. -/
theorem isGraded_of_signs (h2 : (-1 : k) ≠ 1) (W : G →+ (J → ZMod 2))
    (hW : Function.Injective W) (σ : J → A →ₐ[k] A)
    (hσ : ∀ j (s : S.L), σ j (D.basis s) = (-1 : k) ^ (W (cls s) j).val • D.basis s) :
    D.IsGraded cls := by
  intro s t z hz
  apply hW
  funext j
  set ε : ZMod 2 → k := fun a => (-1) ^ a.val
  have hεinj : Function.Injective ε := by
    have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    intro a b e
    rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
      simp [ε, ZMod.val_one, h2, h2.symm] at e ⊢
  have hεadd : ∀ a b, ε (a + b) = ε a * ε b := by
    have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    intro a b
    rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
      simp [ε, ZMod.val_one, show (1 : ZMod 2) + 1 = 0 from by decide]
  have key : ∀ x, D.basis.repr (σ j x) z = ε (W (cls z) j) * D.basis.repr x z :=
    fun x => repr_of_signs W σ hσ j x z
  have h := key (D.basis s * D.basis t)
  rw [map_mul, hσ, hσ, smul_mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
  have := mul_right_cancel₀ hz h
  rw [map_add, Pi.add_apply]
  exact (hεinj (this.symm.trans (hεadd _ _).symm))

/-- An element fixed by endomorphisms whose signs tell the classes apart has class zero. -/
theorem mem_degreeZero_of_signs [Finite G] (h2 : (-1 : k) ≠ 1) (W : G →+ (J → ZMod 2))
    (hW : Function.Injective W) (σ : J → A →ₐ[k] A)
    (hσ : ∀ j (s : S.L), σ j (D.basis s) = (-1 : k) ^ (W (cls s) j).val • D.basis s)
    (hD : D.IsGraded cls) {x : A} (hx : ∀ j, σ j x = x) : x ∈ degreeZero hD := by
  intro z hz
  refine hW (funext fun j => ?_)
  have h := repr_of_signs W σ hσ j x z
  rw [hx j] at h
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (W (cls z) j) with e | e
  · rw [e, map_zero, Pi.zero_apply]
  · rw [e, ZMod.val_one, pow_one] at h
    exact absurd (mul_right_cancel₀ hz ((one_mul _).trans h)).symm h2

end Canon.StandardFaces.Data
