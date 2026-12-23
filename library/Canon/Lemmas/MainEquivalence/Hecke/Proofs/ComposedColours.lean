import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourComparisons
import Canon.Lemmas.MainEquivalence.Families.Proofs.CancelledComparisons

/-!
# Comparisons of colours and composites

A comparison of colours may be preceded by a map over the identity.  Such a map may also be a part
of the arrows that the comparison commutes with.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ColourComparison.precomp`: a comparison after a map.
* `SatakeTheory.MainEquivalence.ColourComparison.commutes_precomp_iff`: the arrows it commutes with.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence.ColourComparison

variable {k : Type u} [CommRing k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {R₁ : ColourReadings hlift hfac P₁}
  {R₂ : ColourReadings hlift hfac P₂} {S₁ T₁ K₁ L₁ : 𝒳₁} {S₂ T₂ K₂ L₂ : 𝒳₂}
  {A B C : FactorisationOperad.{u + 1}}

section Precomp

variable {f : L₁ ⟶ K₁} (hf : P₁.IsHomLift (𝟙 C) f)

include hf

theorem obj_eq_of_isHomLift_id : P₁.obj L₁ = P₁.obj K₁ :=
  (IsHomLift.domain_eq P₁ (𝟙 C) f).trans (IsHomLift.codomain_eq P₁ (𝟙 C) f).symm

theorem map_eq_of_isHomLift_id : P₁.map f = eqToHom (obj_eq_of_isHomLift_id hf) := by
  rw [IsHomLift.fac' P₁ (𝟙 C) f]
  simp

/-- Maps over an identity may be added or left out. -/
theorem isHomLift_comp_iff {s : A ⟶ B} {a : T₁ ⟶ L₁} (h : P₁.obj L₁ = B) :
    P₁.IsHomLift s (a ≫ f) ↔ P₁.IsHomLift s a := by
  have hK := (obj_eq_of_isHomLift_id hf).symm.trans h
  refine ⟨fun e => IsHomLift.of_fac P₁ s a (IsHomLift.domain_eq P₁ s (a ≫ f)) h ?_,
    fun e => IsHomLift.of_fac P₁ s _ (IsHomLift.domain_eq P₁ s a) hK ?_⟩
  · refine (IsHomLift.fac P₁ s (a ≫ f)).trans ?_
    rw [P₁.map_comp, map_eq_of_isHomLift_id hf]
    simp
  · refine (IsHomLift.fac P₁ s a).trans ?_
    rw [P₁.map_comp, map_eq_of_isHomLift_id hf]
    simp

end Precomp

/-- The map of colours beside given labels. -/
abbrev besideHom {f : L₁ ⟶ K₁} (hf : P₁.IsHomLift (𝟙 C) f) {X : PlainOperator.{u + 1}}
    (h : P₁.obj L₁ = X.points) (h' : P₁.obj K₁ = X.points) :
    (⟨X, L₁, h⟩ : BaseChange PlainOperator.colours P₁) ⟶ ⟨X, K₁, h'⟩ :=
  ⟨𝟙 X, f, IsHomLift.of_fac' P₁ _ f h h' (by
    rw [map_eq_of_isHomLift_id hf, CategoryTheory.Functor.map_id, Category.id_comp]
    exact (eqToHom_trans h h'.symm).symm)⟩

/-- A comparison of colours, after a map over the identity. -/
def precomp (f : L₁ ⟶ K₁) (hf : P₁.IsHomLift (𝟙 C) f) (c : ColourComparison R₁ R₂ K₁ K₂) :
    ColourComparison R₁ R₂ L₁ K₂ where
  obj_eq := (obj_eq_of_isHomLift_id hf).trans c.obj_eq
  app {X} h₁ h₂ := (Comparison.ofHom (besideHom hf h₁ (c.obj_eq.trans h₂)) rfl
    (PlainOperator.toHecke.map_id X)).trans (c.app _ h₂)
  commutes {X Y} g h₁ h₂ h₁' h₂' e₁ e₂ := by
    have e₃ : P₁.IsHomLift (PlainOperator.colours.map g) (𝟙 K₁) :=
      isHomLift_id e₁ (obj_eq_of_isHomLift_id hf)
    have h := ((Comparison.commutes_ofHom_trans_iff _ _).1 (Comparison.commutes_id
      ((Comparison.ofHom (besideHom hf h₁ (c.obj_eq.trans h₂)) rfl
        (PlainOperator.toHecke.map_id X)).trans (c.app _ h₂)))).comp
          (c.commutes g _ h₂ (c.obj_eq.trans h₂') h₂' e₃ e₂)
    refine (Comparison.commutes_ofHom_trans_iff _ _).2 ?_
    refine cast (congrArg₂ (Comparison.Commutes _ _) (BaseChange.Hom.ext ?_ ?_)
      (BaseChange.Hom.ext ?_ ?_)) h <;> simp

/-- A map over the identity may be part of the arrow or of the comparison. -/
theorem commutes_precomp_iff {f : L₁ ⟶ K₁} (hf : P₁.IsHomLift (𝟙 C) f)
    {c : ColourComparison R₁ R₂ T₁ T₂} {d : ColourComparison R₁ R₂ K₁ K₂} {a₁ : T₁ ⟶ L₁}
    {a₂ : T₂ ⟶ K₂} : c.Commutes (d.precomp f hf) a₁ a₂ ↔ c.Commutes d (a₁ ≫ f) a₂ := by
  refine ⟨fun H X Y g h₁ h₂ h₁' h₂' e₁ e₂ => ?_, fun H X Y g h₁ h₂ h₁' h₂' e₁ e₂ => ?_⟩
  · have hL := (obj_eq_of_isHomLift_id hf).trans h₁'
    have h := (Comparison.commutes_ofHom_trans_iff _ _).1
      (H g h₁ h₂ hL h₂' ((isHomLift_comp_iff hf hL).1 e₁) e₂)
    refine cast (congrArg (Comparison.Commutes _ _ · _) (BaseChange.Hom.ext ?_ ?_)) h <;> simp
  · refine (Comparison.commutes_ofHom_trans_iff _ _).2 ?_
    have h := H g h₁ h₂ (d.obj_eq.trans h₂') h₂' ((isHomLift_comp_iff hf h₁').2 e₁) e₂
    refine cast (congrArg (Comparison.Commutes _ _ · _) (BaseChange.Hom.ext ?_ ?_)) h <;> simp

end SatakeTheory.MainEquivalence.ColourComparison

end
