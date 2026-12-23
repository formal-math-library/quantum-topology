import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparedProducts
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.DeterminedComparisons

/-!
# Comparisons of pairs of colours

The further colour of a pair may be restricted to other labels, and comparisons of the pair restrict
with it.  So comparisons of two colours commute with products of them if they do so where labels are
equal, and if comparisons are determined there.

## Main results

* `SatakeTheory.MainEquivalence.ColourComparison.exists_pair`: comparisons of pairs of colours.
* `SatakeTheory.MainEquivalence.ColourComparison.exists_restrictedPair`: the restriction.
* `SatakeTheory.MainEquivalence.ColourComparison.commutes_of_pair`: products of two colours.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement
open LanglandsTheory (IsNodeBijective)
open SatakeTheory.NewLabels (besideColour keepLabels keepFurther)

noncomputable section

namespace SatakeTheory

/-- **Arrows from the further colour of a pair** give arrows of pairs. -/
theorem SplitsColours.exists_arrow {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u}}
    (hP : SplitsColours P) {J Q Q' : NewLabels.{u} 0} (s : Q ⟶ Q') {T T' A B B' : 𝒳} {a : T ⟶ A}
    {b : T ⟶ B} (ha : P.IsStronglyCocartesian (keepLabels.app (J, Q)) a)
    (hb : P.IsStronglyCocartesian (keepFurther.app (J, Q)) b) {a' : T' ⟶ A} {b' : T' ⟶ B'}
    (ha' : P.IsStronglyCocartesian (keepLabels.app (J, Q')) a')
    (hb' : P.IsStronglyCocartesian (keepFurther.app (J, Q')) b') {g : B ⟶ B'}
    (hg : P.IsHomLift (NewLabels.colour.map s) g) :
    ∃ l : T ⟶ T', P.IsHomLift ((besideColour ⋙ LabelledOperator.colours).map
      ((𝟙 J, s) : (J, Q) ⟶ (J, Q'))) l ∧ l ≫ a' = a ∧ l ≫ b' = b ≫ g := by
  have h₁ := keepLabels.naturality ((𝟙 J, s) : (J, Q) ⟶ (J, Q'))
  have h₂ := keepFurther.naturality ((𝟙 J, s) : (J, Q) ⟶ (J, Q'))
  have h₃ : P.IsHomLift (keepFurther.app (J, Q) ≫ NewLabels.colour.map s) (b ≫ g) := inferInstance
  exact (hP.existsUnique ha' hb' _ ((congrArg (P.IsHomLift · a) (h₁.trans ((congrArg (_ ≫ ·)
    (NewLabels.colour.map_id J)).trans (Category.comp_id _)))).mpr ha.toIsHomLift)
      ((congrArg (P.IsHomLift · (b ≫ g)) h₂).mpr h₃)).exists

namespace MainEquivalence.ColourComparison

variable {k : Type u} [Field k] [CharZero k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {R₁ : ColourReadings hlift hfac P₁}
  {R₂ : ColourReadings hlift hfac P₂}
  (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
    (pullImaged (hlift := hlift) (hfac := hfac)
      (ModuleOperation.toOperation.map o)).IsEquivalence)
  (H₁ : R₁.IsRead) (H₂ : R₂.IsRead)

include hE H₁ H₂

/-- **Comparisons of two colours** give one of the pair, and comparisons commute with arrows to the
pair if they do so for both colours. -/
theorem exists_pair {Z : NewLabels.{u + 1} 0 × NewLabels.{u + 1} 0} {T₁ A₁ B₁ : 𝒳₁} {T₂ A₂ B₂ : 𝒳₂}
    {a₁ : T₁ ⟶ A₁} {b₁ : T₁ ⟶ B₁} {a₂ : T₂ ⟶ A₂} {b₂ : T₂ ⟶ B₂}
    (ha₁ : P₁.IsStronglyCocartesian (keepLabels.app Z) a₁)
    (hb₁ : P₁.IsStronglyCocartesian (keepFurther.app Z) b₁)
    (ha₂ : P₂.IsStronglyCocartesian (keepLabels.app Z) a₂)
    (hb₂ : P₂.IsStronglyCocartesian (keepFurther.app Z) b₂) (c : ColourComparison R₁ R₂ A₁ A₂)
    (d : ColourComparison R₁ R₂ B₁ B₂) :
    ∃ e : ColourComparison R₁ R₂ T₁ T₂, e.Commutes c a₁ a₂ ∧ e.Commutes d b₁ b₂ ∧
      ∀ {S₁ S₂} {e' : ColourComparison R₁ R₂ S₁ S₂} {r₁ : S₁ ⟶ T₁} {r₂ : S₂ ⟶ T₂},
        e'.Commutes c (r₁ ≫ a₁) (r₂ ≫ a₂) → e'.Commutes d (r₁ ≫ b₁) (r₂ ≫ b₂) →
          e'.Commutes e r₁ r₂ := by
  obtain ⟨⟨n, f⟩, m, g⟩ := Z
  obtain rfl : f = Fin.elim0 := Subsingleton.elim _ _
  obtain rfl : g = Fin.elim0 := Subsingleton.elim _ _
  obtain ⟨e, ⟨he, he'⟩, -⟩ := existsUnique_pair ha₁ hb₁ ha₂ hb₂ c d hE H₁ H₂
  exact ⟨e, he, he', commutes_pair ha₁ hb₁ ha₂ hb₂ hE H₂ he he'⟩

variable (hP₁ : SplitsColours P₁) (hP₂ : SplitsColours P₂) {L N N' M M' : NewLabels.{u + 1} 0}
  (s : N ⟶ N') {T₁ A₁ B₁ C₁ : 𝒳₁} {T₂ A₂ B₂ C₂ : 𝒳₂} {a₁ : T₁ ⟶ A₁} {b₁ : T₁ ⟶ B₁} {a₂ : T₂ ⟶ A₂}
  {b₂ : T₂ ⟶ B₂} (ha₁ : P₁.IsStronglyCocartesian (keepLabels.app (L, N)) a₁)
  (hb₁ : P₁.IsStronglyCocartesian (keepFurther.app (L, N)) b₁)
  (ha₂ : P₂.IsStronglyCocartesian (keepLabels.app (L, N)) a₂)
  (hb₂ : P₂.IsStronglyCocartesian (keepFurther.app (L, N)) b₂) {t₁ : B₁ ⟶ C₁} {t₂ : B₂ ⟶ C₂}
  (ht₁ : P₁.IsHomLift (NewLabels.colour.map s) t₁) (ht₂ : P₂.IsHomLift (NewLabels.colour.map s) t₂)
  {c : ColourComparison R₁ R₂ T₁ T₂} {u : ColourComparison R₁ R₂ A₁ A₂} (hc : c.Commutes u a₁ a₂)
  {d : ColourComparison R₁ R₂ B₁ B₂} (hd : c.Commutes d b₁ b₂) {κ : ColourComparison R₁ R₂ C₁ C₂}
  (hκ : d.Commutes κ t₁ t₂)

include hP₁ hP₂ ha₁ hb₁ ha₂ hb₂ ht₁ ht₂ hc hd hκ

/-- **Comparisons of a pair restrict the further colour**: they commute with an arrow to a pair
whose further colour is restricted. -/
theorem exists_restrictedPair :
    ∃ (S₁ : 𝒳₁) (x₁ : S₁ ⟶ A₁) (y₁ : S₁ ⟶ C₁) (S₂ : 𝒳₂) (x₂ : S₂ ⟶ A₂) (y₂ : S₂ ⟶ C₂)
      (l₁ : T₁ ⟶ S₁) (l₂ : T₂ ⟶ S₂) (e : ColourComparison R₁ R₂ S₁ S₂),
      P₁.IsStronglyCocartesian (keepLabels.app (L, N')) x₁ ∧
      P₁.IsStronglyCocartesian (keepFurther.app (L, N')) y₁ ∧
      P₂.IsStronglyCocartesian (keepLabels.app (L, N')) x₂ ∧
      P₂.IsStronglyCocartesian (keepFurther.app (L, N')) y₂ ∧
      l₁ ≫ x₁ = a₁ ∧ l₁ ≫ y₁ = b₁ ≫ t₁ ∧ l₂ ≫ x₂ = a₂ ∧ l₂ ≫ y₂ = b₂ ≫ t₂ ∧
      P₁.IsHomLift ((besideColour ⋙ LabelledOperator.colours).map
        ((𝟙 L, s) : (L, N) ⟶ (L, N'))) l₁ ∧
      P₂.IsHomLift ((besideColour ⋙ LabelledOperator.colours).map
        ((𝟙 L, s) : (L, N) ⟶ (L, N'))) l₂ ∧
      e.Commutes u x₁ x₂ ∧ e.Commutes κ y₁ y₂ ∧ c.Commutes e l₁ l₂ := by
  obtain ⟨S₁, x₁, y₁, hx₁, hy₁⟩ := hP₁.exists_parts (L, N')
    (IsHomLift.codomain_eq P₁ (keepLabels.app (L, N)) a₁)
    (IsHomLift.codomain_eq P₁ (NewLabels.colour.map s) t₁)
  obtain ⟨S₂, x₂, y₂, hx₂, hy₂⟩ := hP₂.exists_parts (L, N')
    (IsHomLift.codomain_eq P₂ (keepLabels.app (L, N)) a₂)
    (IsHomLift.codomain_eq P₂ (NewLabels.colour.map s) t₂)
  obtain ⟨l₁, hl₁, k₁, k₁'⟩ := hP₁.exists_arrow s ha₁ hb₁ hx₁ hy₁ ht₁
  obtain ⟨l₂, hl₂, k₂, k₂'⟩ := hP₂.exists_arrow s ha₂ hb₂ hx₂ hy₂ ht₂
  obtain ⟨e, he, he', hu⟩ := exists_pair hE H₁ H₂ hx₁ hy₁ hx₂ hy₂ u κ
  refine ⟨S₁, x₁, y₁, S₂, x₂, y₂, l₁, l₂, e, hx₁, hy₁, hx₂, hy₂, k₁, k₁', k₂, k₂', hl₁, hl₂, he,
    he', hu ?_ ?_⟩
  · rwa [k₁, k₂]
  · rw [k₁', k₂']
    exact hd.comp hκ hb₁.toIsHomLift hb₂.toIsHomLift ht₁ ht₂ fun (i : Fin 1) => rfl

/-- **Comparisons of two colours commute with their product** if they do so where labels are equal,
and if comparisons are determined there. -/
theorem commutes_of_pair (hP : R₁.HasProducts) (l : M ⟶ M')
    -- the product
    {W₁ D₁ : 𝒳₁} {W₂ D₂ : 𝒳₂}
    {v : (besideColour ⋙ LabelledOperator.colours).obj (L, N) ⟶ NewLabels.colour.obj M}
    (hv : ∀ i, v.index i = some (0 : Fin 1)) {j₁ : T₁ ⟶ W₁} (hj₁ : P₁.IsStronglyCocartesian v j₁)
    {j₂ : T₂ ⟶ W₂} (hj₂ : P₂.IsHomLift v j₂) {q₁ : W₁ ⟶ D₁} {q₂ : W₂ ⟶ D₂}
    (hq₁ : P₁.IsStronglyCocartesian (NewLabels.colour.map l) q₁)
    (hq₂ : P₂.IsHomLift (NewLabels.colour.map l) q₂) {e : ColourComparison R₁ R₂ W₁ W₂}
    {μ : ColourComparison R₁ R₂ D₁ D₂} (he : e.Commutes μ q₁ q₂)
    -- the product where labels are equal
    {v' : (besideColour ⋙ LabelledOperator.colours).obj (L, N') ⟶ NewLabels.colour.obj M'}
    (hv' : ∀ i, v'.index i = some (0 : Fin 1))
    (h : ∀ {S₁ S₂} {x₁ : S₁ ⟶ A₁} {y₁ : S₁ ⟶ C₁} {x₂ : S₂ ⟶ A₂} {y₂ : S₂ ⟶ C₂}
      (_ : P₁.IsStronglyCocartesian (keepLabels.app (L, N')) x₁)
      (_ : P₁.IsStronglyCocartesian (keepFurther.app (L, N')) y₁)
      (_ : P₂.IsStronglyCocartesian (keepLabels.app (L, N')) x₂)
      (_ : P₂.IsStronglyCocartesian (keepFurther.app (L, N')) y₂)
      {r₁ : T₁ ⟶ S₁} {r₂ : T₂ ⟶ S₂} (_ : r₁ ≫ x₁ = a₁) (_ : r₁ ≫ y₁ = b₁ ≫ t₁)
      (_ : r₂ ≫ x₂ = a₂) (_ : r₂ ≫ y₂ = b₂ ≫ t₂) {e' : ColourComparison R₁ R₂ S₁ S₂}
      (_ : e'.Commutes u x₁ x₂) (_ : e'.Commutes κ y₁ y₂),
        ∃ (z₁ : S₁ ⟶ D₁) (z₂ : S₂ ⟶ D₂), P₁.IsHomLift v' z₁ ∧ P₂.IsHomLift v' z₂ ∧
          e'.Commutes μ z₁ z₂ ∧ j₁ ≫ q₁ = r₁ ≫ z₁ ∧ j₂ ≫ q₂ = r₂ ≫ z₂)
    (hA : ∀ {e e' : ColourComparison R₁ R₂ W₁ W₂} {μ : ColourComparison R₁ R₂ D₁ D₂},
      e.Commutes μ q₁ q₂ → e'.Commutes μ q₁ q₂ → e = e') : c.Commutes e j₁ j₂ := by
  obtain ⟨S₁, x₁, y₁, S₂, x₂, y₂, r₁, r₂, e', hx₁, hy₁, hx₂, hy₂, k₁, k₁', k₂, k₂', hr₁, hr₂, he₁,
    he₂, hr⟩ := exists_restrictedPair hE H₁ H₂ hP₁ hP₂ s ha₁ hb₁ ha₂ hb₂ ht₁ ht₂ hc hd hκ
  obtain ⟨z₁, z₂, hz₁, hz₂, hz, e₁, e₂⟩ := h hx₁ hy₁ hx₂ hy₂ k₁ k₁' k₂ k₂' he₁ he₂
  have hp (i : Fin 2) : (v'.index i).isSome := by
    rw [hv' i]
    rfl
  have h' : c.Commutes μ (r₁ ≫ z₁) (r₂ ≫ z₂) := hr.comp hz hr₁ hr₂ hz₁ hz₂ hp
  rw [← e₁, ← e₂] at h'
  intro _ _
  exact commutes_of_restriction hE H₁ H₂ hP hv l hj₁ (IsHomLift.id
    (IsHomLift.domain_eq P₁ (NewLabels.colour.map l) q₁)) (Category.comp_id j₁) hj₂ hq₁.toIsHomLift
      hq₂ hq₁ he h' hA

end MainEquivalence.ColourComparison

end SatakeTheory

end
