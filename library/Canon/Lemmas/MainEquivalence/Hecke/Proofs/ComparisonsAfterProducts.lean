import Canon.Lemmas.MainEquivalence.Hecke.Proofs.FurtherProducts

/-!
# Comparisons of colours after products and isomorphisms

Comparisons of colours commute with arrows from a product of colours if they do so with the arrows
from its factors.  Isomorphic colours have the same comparisons.

## Main results

* `SatakeTheory.MainEquivalence.ColourComparison.Commutes.of_comp_left`: arrows from products.
* `SatakeTheory.MainEquivalence.ColourComparison.exists_commutes_isIso`: isomorphic colours.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open LanglandsTheory (IsNodeBijective)

noncomputable section

namespace SatakeTheory.MainEquivalence.ColourComparison

variable {k : Type u} [Field k] [CharZero k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂]
  {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}}
  {R₁ : ColourReadings hlift hfac P₁} {R₂ : ColourReadings hlift hfac P₂}
  {T₁ L₁ : 𝒳₁} {T₂ L₂ : 𝒳₂}
  (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
    (pullImaged (hlift := hlift) (hfac := hfac) (ModuleOperation.toOperation.map o)).IsEquivalence)
  (H₁ : R₁.IsRead) (H₂ : R₂.IsRead) (hP : R₁.HasProducts)

include hE H₁ H₂ hP in
/-- **Comparisons of products of colours** commute with further arrows if this is so for the
colours. -/
theorem Commutes.of_comp_left {S₁ : 𝒳₁} {S₂ : 𝒳₂} {C : FactorisationOperad.{u + 1}} {m n : ℕ}
    {c : ColourComparison R₁ R₂ S₁ S₂} {d : ColourComparison R₁ R₂ T₁ T₂}
    {e : ColourComparison R₁ R₂ L₁ L₂} {a₁ : S₁ ⟶ T₁} {a₂ : S₂ ⟶ T₂} {b₁ : T₁ ⟶ L₁} {b₂ : T₂ ⟶ L₂}
    (h : c.Commutes d a₁ a₂) (h' : c.Commutes e (a₁ ≫ b₁) (a₂ ≫ b₂))
    {s : C ⟶ (heckeObject m).points} (hs : ∀ i, s.index i = some (0 : Fin 1))
    (ha₁ : P₁.IsStronglyCocartesian s a₁) (ha₂ : P₂.IsHomLift s a₂)
    {t : (heckeObject m).points ⟶ (heckeObject n).points} (ht : ∀ i, t.index i = some (0 : Fin 1))
    (hb₁ : P₁.IsStronglyCocartesian t b₁) (hb₂ : P₂.IsHomLift t b₂) : d.Commutes e b₁ b₂ := by
  rw [← Category.comp_id b₁] at h' ⊢
  exact fun {_ _} => h.of_comp hE H₁ H₂ hP h' hs ha₁ ha₂ ht hb₁ hb₂
    (IsHomLift.id (IsHomLift.codomain_eq P₁ t b₁))

include hE H₁ H₂ hP in
/-- Comparisons may be restricted along isomorphisms of colours. -/
theorem exists_commutes_isIso {n : ℕ} (d : ColourComparison R₁ R₂ L₁ L₂) {f₁ : T₁ ⟶ L₁}
    {f₂ : T₂ ⟶ L₂} (i₁ : IsIso f₁) (i₂ : IsIso f₂)
    (h₁ : P₁.IsHomLift (𝟙 (heckeObject n).points) f₁)
    (h₂ : P₂.IsHomLift (𝟙 (heckeObject n).points) f₂) :
    ∃ c : ColourComparison R₁ R₂ T₁ T₂, c.Commutes d f₁ f₂ := by
  have hs (i : Fin 1) : (𝟙 (heckeObject.{u + 1} n).points : (heckeObject n).points ⟶ _).index i =
      some (0 : Fin 1) := congrArg some (Subsingleton.elim i 0)
  have h₃ : P₁.IsStronglyCocartesian (𝟙 (heckeObject n).points) (inv f₁) := .of_isIso P₁ _ _
  have h₄ : P₂.IsHomLift (𝟙 (heckeObject n).points) (inv f₂) := inferInstance
  obtain ⟨c, hc, -⟩ := existsUnique_product hE H₁ H₂ hP hs d h₃ h₄
  have h₅ : d.Commutes d (inv f₁ ≫ f₁) (inv f₂ ≫ f₂) := by
    rw [IsIso.inv_hom_id, IsIso.inv_hom_id]
    exact fun {_ _} g => d.commutes g
  exact ⟨c, fun {_ _} => Commutes.of_comp_left hE H₁ H₂ hP hc h₅ hs h₃ h₄ hs
    (.of_isIso P₁ (𝟙 (heckeObject n).points) f₁) h₂⟩

end SatakeTheory.MainEquivalence.ColourComparison

end
