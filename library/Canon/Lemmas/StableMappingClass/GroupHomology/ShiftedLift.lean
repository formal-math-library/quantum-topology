/-
Maps from projective objects into an exact sequence, lifted degree by degree.
-/
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Comparison of a complex of projectives with an exact sequence

Let `⋯ → P (n+1) → P n → ⋯ → P 0` be a complex of projective objects of an abelian category and
`⋯ → C (n+1) → C n → ⋯ → C 0` one that is exact at every `C (n+1)`.  A map `P 0 ⟶ C 0` which sends
the image of `P 1` into that of `C 1` extends to a map of the complexes
(`StableMappingClass.exists_shiftedLift`), and two extensions are homotopic as soon as they agree
at `P 0` up to the image of `C 1` (`StableMappingClass.exists_shiftedLift_homotopy`).  The second
complex is usually a shift of a complex with homology in a single degree.
-/

universe v u

open CategoryTheory Limits

namespace StableMappingClass

variable {A : Type u} [Category.{v} A] [Abelian A] {P C : ℕ → A}
  (dP : ∀ n, P (n + 1) ⟶ P n) (dC : ∀ n, C (n + 1) ⟶ C n) [∀ n, Projective (P n)]

/-- **Comparison**: a map in degree zero that respects boundaries extends to all degrees. -/
theorem exists_shiftedLift (hP : ∀ n, dP (n + 1) ≫ dP n = 0)
    (wC : ∀ n, dC (n + 1) ≫ dC n = 0) (hC : ∀ n, (ShortComplex.mk _ _ (wC n)).Exact)
    (φ : P 0 ⟶ C 0) (hφ : ∃ ψ : P 1 ⟶ C 1, ψ ≫ dC 0 = dP 0 ≫ φ) :
    ∃ f : ∀ n, P n ⟶ C n, f 0 = φ ∧ ∀ n, f (n + 1) ≫ dC n = dP n ≫ f n := by
  obtain ⟨ψ, hψ⟩ := hφ
  let T : ∀ n, { q : (P n ⟶ C n) × (P (n + 1) ⟶ C (n + 1)) // q.2 ≫ dC n = dP n ≫ q.1 } :=
    fun n => Nat.rec ⟨(φ, ψ), hψ⟩
      (fun n q => ⟨(q.1.2, (hC n).liftFromProjective (dP (n + 1) ≫ q.1.2)
        (show (dP (n + 1) ≫ q.1.2) ≫ dC n = 0 by
          rw [Category.assoc, q.2, ← Category.assoc, hP, zero_comp])),
        (hC n).liftFromProjective_comp _ _⟩) n
  exact ⟨fun n => (T n).1.1, rfl, fun n => (T n).2⟩

/-- **Uniqueness up to homotopy**: two extensions that agree in degree zero up to a boundary
differ by a homotopy. -/
theorem exists_shiftedLift_homotopy (hP : ∀ n, dP (n + 1) ≫ dP n = 0)
    (wC : ∀ n, dC (n + 1) ≫ dC n = 0) (hC : ∀ n, (ShortComplex.mk _ _ (wC n)).Exact)
    (f f' : ∀ n, P n ⟶ C n) (hf : ∀ n, f (n + 1) ≫ dC n = dP n ≫ f n)
    (hf' : ∀ n, f' (n + 1) ≫ dC n = dP n ≫ f' n)
    (h₀ : ∃ e : P 0 ⟶ C 1, e ≫ dC 0 = f 0 - f' 0) :
    ∃ h : ∀ n, P n ⟶ C (n + 1), f 0 - f' 0 = h 0 ≫ dC 0 ∧
      ∀ n, f (n + 1) - f' (n + 1) = h (n + 1) ≫ dC (n + 1) + dP n ≫ h n := by
  obtain ⟨e, he⟩ := h₀
  have hz : ∀ n (a : P n ⟶ C (n + 1)), dP n ≫ a ≫ dC n = dP n ≫ (f n - f' n) →
      ((f (n + 1) - f' (n + 1)) - dP n ≫ a) ≫ dC n = 0 := fun n a ha => by
    rw [Preadditive.sub_comp, Preadditive.sub_comp, hf, hf', Category.assoc, ha,
      Preadditive.comp_sub, sub_self]
  let T : ∀ n, { a : P n ⟶ C (n + 1) // dP n ≫ a ≫ dC n = dP n ≫ (f n - f' n) } :=
    fun n => Nat.rec ⟨e, by rw [he]⟩
      (fun n q => ⟨(hC n).liftFromProjective _ (hz n q.1 q.2), by
        rw [(hC n).liftFromProjective_comp, Preadditive.comp_sub (dP (n + 1)),
          ← Category.assoc (dP (n + 1)), hP, zero_comp, sub_zero]⟩) n
  refine ⟨fun n => (T n).1, he.symm, fun n => ?_⟩
  show _ = (hC n).liftFromProjective _ (hz n (T n).1 (T n).2) ≫ dC (n + 1) + _
  rw [(hC n).liftFromProjective_comp, sub_add_cancel]

end StableMappingClass
