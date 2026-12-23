import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColoursInTurn
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ProductComparisons

/-!
# Comparisons of colours that a restriction determines

Colours with labels are restricted along maps of the labels, for example to one where all labels are
equal.  Let a comparison of colours be determined by its restriction.  Then comparisons commute with
arrows to these colours if they do so after the restriction.

## Main results

* `SatakeTheory.MainEquivalence.ColourComparison.commutes_of_restriction`
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement
open LanglandsTheory (IsNodeBijective)

noncomputable section

namespace SatakeTheory.MainEquivalence.ColourComparison

variable {k : Type u} [Field k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {R₁ : ColourReadings hlift hfac P₁}
  {R₂ : ColourReadings hlift hfac P₂} {S₁ T₁ M₁ A₁ D₁ : 𝒳₁} {T₂ A₂ D₂ : 𝒳₂}

/-- Comparisons commute with identities. -/
theorem commutes_id (c : ColourComparison R₁ R₂ T₁ T₂) : c.Commutes c (𝟙 T₁) (𝟙 T₂) :=
  fun g _ _ _ _ e₁ e₂ => c.commutes g _ _ _ _ e₁ e₂

/-- Comparisons commute with arrows that are composites. -/
theorem Commutes.of_eq_comp {c : ColourComparison R₁ R₂ T₁ T₂} {d : ColourComparison R₁ R₂ A₁ A₂}
    {e : ColourComparison R₁ R₂ D₁ D₂} {a₁ : T₁ ⟶ A₁} {a₂ : T₂ ⟶ A₂} {b₁ : A₁ ⟶ D₁} {b₂ : A₂ ⟶ D₂}
    (h : c.Commutes d a₁ a₂) (h' : d.Commutes e b₁ b₂) {A B C : FactorisationOperad.{u + 1}}
    {s : A ⟶ B} (hs₁ : P₁.IsHomLift s a₁) (hs₂ : P₂.IsHomLift s a₂) {t : B ⟶ C}
    (ht₁ : P₁.IsHomLift t b₁) (ht₂ : P₂.IsHomLift t b₂) (ht : ∀ i, (t.index i).isSome)
    {x₁ : T₁ ⟶ D₁} {x₂ : T₂ ⟶ D₂} (e₁ : x₁ = a₁ ≫ b₁) (e₂ : x₂ = a₂ ≫ b₂) :
    c.Commutes e x₁ x₂ := by
  subst e₁ e₂
  intro _ _
  exact h.comp h' hs₁ hs₂ ht₁ ht₂ ht

/-- **Comparisons commute with arrows to one colour** if they do so after a restriction `l` of the
labels that determines comparisons. -/
theorem commutes_of_restriction [CharZero k]
    (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
      (pullImaged (hlift := hlift) (hfac := hfac)
        (ModuleOperation.toOperation.map o)).IsEquivalence)
    (H₁ : R₁.IsRead) (H₂ : R₂.IsRead) (hP : R₁.HasProducts) {C : FactorisationOperad.{u + 1}}
    {Q Q' : NewLabels.{u + 1} 0} {s : C ⟶ NewLabels.colour.obj Q}
    (hs : ∀ i, s.index i = some (0 : Fin 1)) (l : Q ⟶ Q')
    -- the arrows
    {r : T₁ ⟶ M₁} (hr : P₁.IsStronglyCocartesian s r) {f : M₁ ⟶ A₁}
    (hf : P₁.IsHomLift (𝟙 (NewLabels.colour.obj Q)) f) {a₁ : T₁ ⟶ A₁} (e : r ≫ f = a₁)
    {a₂ : T₂ ⟶ A₂} (ha₂ : P₂.IsHomLift s a₂)
    -- the restriction
    {t₁ : A₁ ⟶ D₁} (ht₁ : P₁.IsHomLift (NewLabels.colour.map l) t₁) {t₂ : A₂ ⟶ D₂}
    (ht₂ : P₂.IsHomLift (NewLabels.colour.map l) t₂) {t : M₁ ⟶ S₁}
    (ht : P₁.IsStronglyCocartesian (NewLabels.colour.map l) t) {c : ColourComparison R₁ R₂ T₁ T₂}
    {d : ColourComparison R₁ R₂ A₁ A₂} {κ : ColourComparison R₁ R₂ D₁ D₂} (h : d.Commutes κ t₁ t₂)
    (h' : c.Commutes κ (a₁ ≫ t₁) (a₂ ≫ t₂))
    (hA : ∀ {d d' : ColourComparison R₁ R₂ M₁ A₂} {κ : ColourComparison R₁ R₂ S₁ D₂},
      d.Commutes κ t t₂ → d'.Commutes κ t t₂ → d = d') : c.Commutes d a₁ a₂ := by
  subst e
  obtain ⟨a, ha, -⟩ := existsUnique_product hE H₁ H₂ hP hs c hr ha₂
  have ht' : P₁.IsHomLift (NewLabels.colour.map l) (f ≫ t₁) :=
    (congrArg (P₁.IsHomLift · (f ≫ t₁)) (Category.id_comp (NewLabels.colour.map l))).mp
      inferInstance
  have hl (i : Fin 1) : (NewLabels.colour.map l).index i = some (0 : Fin 1) := rfl
  obtain ⟨f', ⟨hf', e'⟩, -⟩ := ht.existsUnique_comp (Category.comp_id _) ht'
  have h₁ : (d.precomp f hf).Commutes (κ.precomp f' hf') t t₂ := by
    rw [commutes_precomp_iff, e']
    have h₀ : (d.precomp f hf).Commutes d (𝟙 _ ≫ f) (𝟙 _) :=
      (commutes_precomp_iff hf).1 (commutes_id (d.precomp f hf))
    rw [Category.id_comp] at h₀
    have h₃ : (d.precomp f hf).Commutes κ (f ≫ t₁) (𝟙 _ ≫ t₂) :=
      h₀.comp h hf (IsHomLift.id (IsHomLift.domain_eq P₂ (NewLabels.colour.map l) t₂)) ht₁ ht₂
        fun (i : Fin 1) => rfl
    rwa [Category.id_comp] at h₃
  have h₂ : a.Commutes (κ.precomp f' hf') t t₂ := by
    obtain ⟨b, hb', -⟩ := existsUnique_product hE H₁ H₂ hP hl a ht ht₂
    have h₃ : c.Commutes b (r ≫ t) (a₂ ≫ t₂) :=
      ha.comp hb' hr.toIsHomLift ha₂ ht.toIsHomLift ht₂ fun (i : Fin 1) => rfl
    have h₄ : c.Commutes (κ.precomp f' hf') (r ≫ t) (a₂ ≫ t₂) := by
      rwa [commutes_precomp_iff, Category.assoc, e', ← Category.assoc]
    have hsl (i) : (s ≫ NewLabels.colour.map l).index i = some (0 : Fin 1) :=
      (congrArg (Option.bind · (NewLabels.colour.map l).index) (hs i)).trans (hl 0)
    have k₁ : P₁.IsStronglyCocartesian (s ≫ NewLabels.colour.map l) (r ≫ t) := inferInstance
    have k₂ : P₂.IsHomLift (s ≫ NewLabels.colour.map l) (a₂ ≫ t₂) := inferInstance
    rwa [(existsUnique_product hE H₁ H₂ hP hsl c k₁ k₂).unique h₃ h₄] at hb'
  obtain rfl := hA h₁ h₂
  rwa [commutes_precomp_iff] at ha

end SatakeTheory.MainEquivalence.ColourComparison

end
