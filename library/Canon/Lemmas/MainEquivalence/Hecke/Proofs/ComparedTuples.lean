import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledComparisons
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.TupleComparisons

/-!
# Comparisons of tuples of colours

Comparisons of two tuples of colours are the same as comparisons of all their colours.  They commute
with arrows to the tuples if those of the colours do.

## Main results

* `SatakeTheory.MainEquivalence.ComparedLetters.existsUnique`: comparisons of the colours give one of
  the tuples.
* `SatakeTheory.MainEquivalence.ComparedLetters.commutes`: arrows to the tuples.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open LanglandsTheory (IsNodeBijective)

noncomputable section

namespace SatakeTheory.MainEquivalence.ComparedLetters

variable {k : Type u} [Field k] [CharZero k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {R₁ : ColourReadings hlift hfac P₁}
  {R₂ : ColourReadings hlift hfac P₂} {D : FactorisationOperad.{u + 1}} {S₁ T₁ : 𝒳₁} {S₂ T₂ : 𝒳₂}
  (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
    (pullImaged (hlift := hlift) (hfac := hfac)
      (ModuleOperation.toOperation.map o)).IsEquivalence)

include hE

/-- **Comparisons of colours commute with arrows to tuples** if they do so for each colour. -/
theorem commutes (H₂ : R₂.IsRead) (l : ComparedLetters R₁ R₂ D T₁ T₂) (hT : P₁.obj T₁ = D)
    {c : ColourComparison R₁ R₂ S₁ S₂} {d : ColourComparison R₁ R₂ T₁ T₂}
    (hd : ∀ i, d.Commutes (l.comparison i) (l.toLeft i) (l.toRight i)) {a₁ : S₁ ⟶ T₁} {a₂ : S₂ ⟶ T₂}
    (h : ∀ i, c.Commutes (l.comparison i) (a₁ ≫ l.toLeft i) (a₂ ≫ l.toRight i)) :
    c.Commutes d a₁ a₂ := fun g h₁ h₂ h₁' h₂' e₁ e₂ =>
  Restricts.commutes hE H₂ (l := l) (fun i _ q => hd i q h₁' h₂') (h₁'.symm.trans hT) g e₁ e₂
    fun i _ q => h i (g ≫ q) h₁ h₂

/-- **Comparisons of tuples of colours** are comparisons of all the colours. -/
theorem existsUnique (H₁ : R₁.IsRead) (H₂ : R₂.IsRead) (l : ComparedLetters R₁ R₂ D T₁ T₂)
    (h₁ : P₁.obj T₁ = D) (h₂ : P₂.obj T₂ = D) : ∃! c : ColourComparison R₁ R₂ T₁ T₂,
      ∀ i, c.Commutes (l.comparison i) (l.toLeft i) (l.toRight i) := by
  have id_comp {X Y : PlainOperator.{u + 1}} {k₁ : P₁.obj T₁ = X.points} {k₂ : P₂.obj T₂ = X.points}
      {c : Comparison R₁ R₂ moduleOutputs ⟨X, T₁, k₁⟩ ⟨X, T₂, k₂⟩} (hc : l.Restricts c) (q : X ⟶ Y)
      (i) (m₁ m₂) : ∀ {b₁ b₂} (_ : b₁ = l.toLeft i) (_ : b₂ = l.toRight i) (f₁ f₂),
        c.Commutes ((l.comparison i).app m₁ m₂) ⟨q, b₁, f₁⟩ ⟨q, b₂, f₂⟩ := by
    rintro _ _ rfl rfl
    exact hc i q m₁ m₂
  choose c hc using fun (X : PlainOperator.{u + 1}) (k₁ : P₁.obj T₁ = X.points)
    (k₂ : P₂.obj T₂ = X.points) => l.exists_restricts hE H₁ H₂ (k₁.symm.trans h₁) k₁ k₂
  let c' : ColourComparison R₁ R₂ T₁ T₂ := ⟨h₁.trans h₂.symm, c _, fun g k₁ k₂ m₁ m₂ e₁ e₂ =>
    Restricts.commutes hE H₂ (hc _ m₁ m₂) (m₁.symm.trans h₁) g e₁ e₂ fun i _ q n₁ n₂ =>
      id_comp (hc _ k₁ k₂) (g ≫ q) i n₁ n₂ (Category.id_comp _) (Category.id_comp _)⟩
  have hc' (i) : c'.Commutes (l.comparison i) (l.toLeft i) (l.toRight i) := fun q k₁ k₂ =>
    hc _ k₁ k₂ i q
  refine ⟨c', hc', fun d hd => ColourComparison.ext_app fun k₁ k₂ =>
    Comparison.Commutes.eq_of_id (l.commutes hE H₂ h₁ hc' (fun i => ?_) (𝟙 _) k₁ k₂ k₁ k₂
      (IsHomLift.id k₁) (IsHomLift.id k₂))⟩
  rw [Category.id_comp, Category.id_comp]
  exact hd i

end SatakeTheory.MainEquivalence.ComparedLetters

end
