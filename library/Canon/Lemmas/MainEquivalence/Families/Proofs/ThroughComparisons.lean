import Canon.Lemmas.MainEquivalence.Families.Proofs.Comparisons

/-!
# Comparisons of readings that go through others

The readings of tuples at one operation may be carried further by a functor.  Comparisons are
carried along, and they commute with the same arrows.

## Main definitions and results

* `SatakeTheory.MainEquivalence.Comparison.through`: the maps of the other readings.
* `SatakeTheory.MainEquivalence.Comparison.Commutes.through`: they commute with arrows.
-/

universe u

open CategoryTheory InfinityCat
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {O E : Type (u + 1)} [Category.{0} O] [Category.{0} E]
  {π : O ⥤ FinPtd.{u + 1}} {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴₁ 𝒴₂ ℰ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] [Category* ℰ] {P₁ : 𝒴₁ ⥤ O} {P₂ : 𝒴₂ ⥤ O}
  {R₁ : ImagedReadings hlift hfac P₁} {R₂ : ImagedReadings hlift hfac P₂}
  {Z : ObjectProperty (Operation π)} {x₁ y₁ : 𝒴₁} {x₂ y₂ : 𝒴₂} {ρ : Operation π} (hρ : Z ρ)
  {T : E ⥤ RootTuple ρ}
  {N : ((SSet.truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory ⥤ ℰ}
  {G₁ : BaseChange (T ⋙ RootTuple.operator ρ) P₁ ⥤ ℰ}
  {G₂ : BaseChange (T ⋙ RootTuple.operator ρ) P₂ ⥤ ℰ}
  (h₁ : moveBase P₁ T rfl ⋙ R₁.read ρ ⋙ N = G₁) (h₂ : moveBase P₂ T rfl ⋙ R₂.read ρ ⋙ N = G₂)

namespace Comparison

/-- **Comparisons of readings that go through others.** -/
def through (c : Comparison R₁ R₂ Z x₁ x₂) (e : E)
    (k₁ : P₁.obj x₁ = (RootTuple.operator ρ).obj (T.obj e))
    (k₂ : P₂.obj x₂ = (RootTuple.operator ρ).obj (T.obj e)) :
    G₁.obj ⟨e, x₁, k₁⟩ ⟶ G₂.obj ⟨e, x₂, k₂⟩ :=
  (eqToHom h₁.symm).app ⟨e, x₁, k₁⟩ ≫ N.map (c.app hρ (T.obj e) k₁ k₂) ≫
    (eqToHom h₂).app ⟨e, x₂, k₂⟩

theorem through_heq (c : Comparison R₁ R₂ Z x₁ x₂) (e : E) (k₁ k₂) :
    c.through hρ h₁ h₂ e k₁ k₂ ≍ N.map (c.app hρ (T.obj e) k₁ k₂) := by
  subst h₁ h₂
  exact heq_of_eq ((Category.id_comp _).trans (Category.comp_id _))

/-- **They commute with arrows.** -/
theorem Commutes.through {c : Comparison R₁ R₂ Z x₁ x₂} {d : Comparison R₁ R₂ Z y₁ y₂}
    {b₁ : x₁ ⟶ y₁} {b₂ : x₂ ⟶ y₂} (h : c.Commutes d b₁ b₂) {e e' : E} (f : e ⟶ e') (k₁ k₂ l₁ l₂)
    (i₁ : P₁.IsHomLift ((T ⋙ RootTuple.operator ρ).map f) b₁)
    (i₂ : P₂.IsHomLift ((T ⋙ RootTuple.operator ρ).map f) b₂) :
    G₁.map (⟨f, b₁, i₁⟩ : (⟨e, x₁, k₁⟩ : BaseChange (T ⋙ RootTuple.operator ρ) P₁) ⟶
          ⟨e', y₁, l₁⟩) ≫ d.through hρ h₁ h₂ e' l₁ l₂ =
      c.through hρ h₁ h₂ e k₁ k₂ ≫ G₂.map
        (⟨f, b₂, i₂⟩ : (⟨e, x₂, k₂⟩ : BaseChange (T ⋙ RootTuple.operator ρ) P₂) ⟶
          ⟨e', y₂, l₂⟩) := by
  subst h₁ h₂
  have key := congrArg N.map (h.map_comp_app hρ (T.map f) k₁ k₂ l₁ l₂ i₁ i₂)
  rw [N.map_comp, N.map_comp] at key
  have e₁ {y : 𝒴₁} {y' : 𝒴₂} (c : Comparison R₁ R₂ Z y y') (e k₁ k₂) :
      c.through hρ (rfl : moveBase P₁ T rfl ⋙ R₁.read ρ ⋙ N = _)
        (rfl : moveBase P₂ T rfl ⋙ R₂.read ρ ⋙ N = _) e k₁ k₂ = N.map (c.app hρ (T.obj e) k₁ k₂) :=
    (Category.id_comp _).trans (Category.comp_id _)
  rw [e₁, e₁]
  exact key

end Comparison

end SatakeTheory.MainEquivalence

end
