import Canon.Lemmas.StatementNotions.WebsterWilliamson.LerayHirsch
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Relations between the classes of two lines

If two sections of a bundle of projective lines exchange the restrictions of two classes of degree
two, and the difference of the restrictions is no divisor of zero, then the product of the two
classes comes from the base.
-/

universe w u

open CategoryTheory Limits TopCat.Sheaf.Microlocal

noncomputable section

namespace StatementNotions.WebsterWilliamson

attribute [local instance] sheafLinear endGRing endGAlgebra

variable {k : Type u} [CommRing k] {X Y : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

section Polynomial

variable {ι : Type*} (A : MvPolynomial ι k ≃ₐ[k] CohomologyRing k X) {a : ι → CohomologyClass k X 2}
  (hA : ∀ i, A (MvPolynomial.X i) = DirectSum.of (CohomologyClass k X) 2 (a i)) (i j : ι)

include hA

/-- The generators of a polynomial cohomology ring commute. -/
theorem comp_comm_of_polynomial :
    (a i).comp (a j) (show 2 + 2 = (4 : ℤ) from rfl) = (a j).comp (a i) rfl := by
  have h := congrArg A (mul_comm (MvPolynomial.X (R := k) j) (MvPolynomial.X i))
  rw [map_mul, map_mul, hA, hA, DirectSum.of_mul_of, DirectSum.of_mul_of] at h
  exact DirectSum.of_injective (β := CohomologyClass k X) _ h

/-- The difference of two generators of a polynomial cohomology ring is not a divisor of zero. -/
theorem eq_zero_of_polynomial [IsDomain k] (hij : i ≠ j) {m m' : ℤ} (h : 2 + m = m')
    (c : CohomologyClass k X m) (hc : c.comp (a i) h = c.comp (a j) h) : c = 0 := by
  subst h
  have h₁ : DirectSum.of (CohomologyClass k X) 2 (a i) * DirectSum.of (CohomologyClass k X) m c =
      DirectSum.of (CohomologyClass k X) 2 (a j) * DirectSum.of (CohomologyClass k X) m c := by
    rw [DirectSum.of_mul_of, DirectSum.of_mul_of]
    exact congrArg (DirectSum.of (CohomologyClass k X) (2 + m)) hc
  obtain ⟨p, hp⟩ := A.surjective (DirectSum.of (CohomologyClass k X) m c)
  rw [← hA, ← hA, ← hp, ← map_mul, ← map_mul] at h₁
  have h₂ : p = 0 := by_contra fun h ↦
    hij (MvPolynomial.X_injective (mul_right_cancel₀ h (A.injective h₁)))
  rw [h₂, map_zero] at hp
  exact DirectSum.of_injective (β := CohomologyClass k X) _ (hp.symm.trans (map_zero _).symm)

end Polynomial

/-- The inverse images under a section undo those under the projection. -/
theorem pullClass_section {π : Y ⟶ X} {s : X ⟶ Y} (hs : s ≫ π = 𝟙 X) {n : ℤ}
    (a : CohomologyClass k X n) : pullClass s (pullClass π a) = a := by
  rw [← pullClass_comp, hs, pullClass_id]

variable {π : Y ⟶ X} {s₀ s₁ : X ⟶ Y} (hs₀ : s₀ ≫ π = 𝟙 X) (hs₁ : s₁ ≫ π = 𝟙 X)
  {u v : CohomologyClass k Y 2} {a b : CohomologyClass k X 2}
  (hπ : IsIso (biprod.desc ((directImageAdjunction k π).unit.app (constantPlus k X))
    (lower (classEquiv π 2 u)))) (h₀u : pullClass s₀ u = a) (h₀v : pullClass s₀ v = b)
  (h₁u : pullClass s₁ u = b) (h₁v : pullClass s₁ v = a)

include hs₀ hs₁ hπ h₀u h₀v h₁u h₁v

/-- If two sections of a sphere bundle exchange two classes, then their product comes from the
base. -/
theorem comp_eq_pullClass (hc : a.comp b (show 2 + 2 = (4 : ℤ) from rfl) = b.comp a rfl)
    (hab : ∀ c : CohomologyClass k X 2, c.comp a (show 2 + 2 = (4 : ℤ) from rfl) = c.comp b rfl →
      c = 0) :
    u.comp v (show 2 + 2 = (4 : ℤ) from rfl) = pullClass π (a.comp b rfl) := by
  obtain ⟨⟨β, γ⟩, hz, -⟩ := existsUnique_pullClass_add hπ (show 2 + 2 = (4 : ℤ) from rfl)
    (u.comp v rfl)
  dsimp at hz
  have e₀ := congrArg (pullClass s₀) hz
  have e₁ := congrArg (pullClass s₁) hz
  rw [pullClass_add, pullClass_mul, pullClass_mul, pullClass_section hs₀, pullClass_section hs₀,
    h₀u, h₀v] at e₀
  rw [pullClass_add, pullClass_mul, pullClass_mul, pullClass_section hs₁, pullClass_section hs₁,
    h₁u, h₁v] at e₁
  obtain rfl := hab γ (by linear_combination (norm := module) e₀ - e₁ + hc)
  rw [ShiftedHom.zero_comp, add_zero] at e₀
  rw [← hz, pullClass_zero, ShiftedHom.zero_comp, add_zero, e₀]

end StatementNotions.WebsterWilliamson
