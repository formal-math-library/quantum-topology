import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColoursInTurn
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ProductComparisons

/-!
# Comparisons of products of colours and further arrows

A comparison of colours that extends along a product of colours extends along the arrows from the
product, and the extension commutes with them.

## Main results

* `SatakeTheory.MainEquivalence.ColourComparison.Commutes.of_comp`: comparisons of products commute
  with arrows if this is so for the colours.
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
  {C D : FactorisationOperad.{u + 1}} {m n : ℕ} {S₁ T₁ K₁ L₁ : 𝒳₁} {S₂ T₂ K₂ : 𝒳₂}

/-- **Comparisons of products of colours** commute with further arrows to one colour if this is so
for the colours. -/
theorem Commutes.of_comp
    (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
      (pullImaged (hlift := hlift) (hfac := hfac)
        (ModuleOperation.toOperation.map o)).IsEquivalence)
    (H₁ : R₁.IsRead) (H₂ : R₂.IsRead) (hP : R₁.HasProducts) {c : ColourComparison R₁ R₂ S₁ S₂}
    {d : ColourComparison R₁ R₂ T₁ T₂} {e : ColourComparison R₁ R₂ K₁ K₂} {a₁ : S₁ ⟶ T₁}
    {a₂ : S₂ ⟶ T₂} {r : T₁ ⟶ L₁} {f : L₁ ⟶ K₁} {b₂ : T₂ ⟶ K₂} (h : c.Commutes d a₁ a₂)
    (h' : c.Commutes e (a₁ ≫ r ≫ f) (a₂ ≫ b₂)) {s : C ⟶ (heckeObject m).points}
    (hs : ∀ i, s.index i = some (0 : Fin 1)) (ha₁ : P₁.IsStronglyCocartesian s a₁)
    (ha₂ : P₂.IsHomLift s a₂) {t : (heckeObject m).points ⟶ (heckeObject n).points}
    (ht : ∀ i, t.index i = some (0 : Fin 1)) (hr : P₁.IsStronglyCocartesian t r)
    (hb₂ : P₂.IsHomLift t b₂) (hf : P₁.IsHomLift (𝟙 D) f) : d.Commutes e (r ≫ f) b₂ := by
  obtain ⟨d', hd', -⟩ := existsUnique_product hE H₁ H₂ hP ht d hr hb₂
  have hst (i) : (s ≫ t).index i = some (0 : Fin 1) :=
    (congrArg (Option.bind · t.index) (hs i)).trans (ht (0 : Fin 1))
  have hc : c.Commutes (e.precomp f hf) (a₁ ≫ r) (a₂ ≫ b₂) :=
    (commutes_precomp_iff hf).2 ((Category.assoc a₁ r f).symm ▸ h')
  obtain rfl : e.precomp f hf = d' := (existsUnique_product hE H₁ H₂ hP hst c
    (inferInstanceAs (P₁.IsStronglyCocartesian (s ≫ t) (a₁ ≫ r)))
      (inferInstanceAs (P₂.IsHomLift (s ≫ t) (a₂ ≫ b₂)))).unique hc
        (h.comp hd' ha₁.toIsHomLift ha₂ hr.toIsHomLift hb₂ fun i => ht i ▸ rfl)
  rw [← commutes_precomp_iff hf]
  exact hd'

end SatakeTheory.MainEquivalence.ColourComparison

end
