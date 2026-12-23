import Canon.Lemmas.TensorCat.DualCoendFunctor
import Canon.StatementNotions.LyubashenkoRepresentation

/-!
# Lyubashenko's operators are unique

A morphism out of the coend is known from its composites with the legs.  So the counit, the twist,
the monodromies and the Fourier transform of the coend are unique, and with them Lyubashenko's
operators for the cycles of the handles.

## Main results

* `StatementNotions.IsCycleOperators.unique`
-/

open CategoryTheory MonoidalCategory TensorCat BraidRep

universe v u

namespace StatementNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : IsDualCoend (𝟭 C) F i}
  {Λ : 𝟙_ C ⟶ F} {n : ℕ}
  {A B D E A' B' D' E' : Fin (n + 1) → (tensorPow F (n + 1) ≅ tensorPow F (n + 1))}

/-- The twist and the integral determine Lyubashenko's operators. -/
theorem IsCycleOperators.unique (h : IsCycleOperators θ hF Λ A B D E)
    (h' : IsCycleOperators θ hF Λ A' B' D' E') : A = A' ∧ B = B' ∧ D = D' ∧ E = E' := by
  obtain ⟨-, _, ε, hε, Ω, hΩ, R, T, S, -, -, hR, hT, hS, h0, hA, h⟩ := h
  obtain ⟨-, _, ε', hε', Ω', hΩ', R', T', S', -, -, hR', hT', hS', h0', hA', h'⟩ := h'
  have eε : ε = ε' := hF.hom_ext fun X => by rw [hε.2, hε'.2]
  have eT : T = T' := Iso.ext (hF.hom_ext fun X => by rw [hT, hT'])
  have eΩ : Ω = Ω' := Iso.ext (hΩ.2.1 _ _ fun X Y => by rw [hΩ.2.2, hΩ'.2.2])
  have eR : R = R' := funext fun m => Iso.ext <|
    (hF.whiskerRight (tensorPow F m)).hom_ext fun X => ((hR m).2 X).trans ((hR' m).2 X).symm
  subst eε eT eΩ eR
  have eS : S = S' := Iso.ext (hS.trans hS'.symm)
  subst eS
  have hB : B = B' := funext fun j => by rw [(h j).1, (h' j).1]
  have hD : D = D' := funext fun j => by rw [(h j).2.1, (h' j).2.1]
  have hE : E = E' := funext fun j => by rw [(h j).2.2, (h' j).2.2]
  exact ⟨funext (Fin.cases (by rw [h0, h0', hD]) fun j => by rw [hA, hA']), hB, hD, hE⟩

end StatementNotions
