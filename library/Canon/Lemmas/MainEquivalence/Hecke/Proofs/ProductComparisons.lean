import Canon.Lemmas.MainEquivalence.Hecke.Proofs.JoinedComparisons
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LetterComparisons

/-!
# Products of comparisons of colours

Colours that go to one colour have a product.  A comparison of the colours gives one of their
products, and it is determined by the maps of the sheaves.

## Main results

* `SatakeTheory.MainEquivalence.ColourComparison.Commutes.joined_comp_map`: comparisons that commute
  with arrows to one colour have sheaves that do so.
* `SatakeTheory.MainEquivalence.ColourComparison.existsUnique_product`: products of comparisons.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open LanglandsTheory (IsNodeBijective)
open SatakeTheory.ModuleFibre (mapOperation)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {R₁ : ColourReadings hlift hfac P₁}
  {R₂ : ColourReadings hlift hfac P₂} {C : FactorisationOperad.{u + 1}} {n : ℕ}
  {s : C ⟶ (heckeObject n).points} {T₁ K₁ : 𝒳₁} {T₂ K₂ : 𝒳₂}

/-- The reading of an arrow to one colour lies over the operation. -/
theorem ColourReadings.isHomLift_joined (R : ColourReadings hlift hfac P₁) (h₁ : P₁.obj T₁ = C)
    (h₁' : P₁.obj K₁ = (heckeObject n).points) {a : T₁ ⟶ K₁} (ha : P₁.IsHomLift s a) :
    (imagedIndex hlift hfac _).IsHomLift ((RootTuple.part _).map ((RootTuple.along (toJoined s)).map
      (RootTuple.operation (joinedColours s)))) (R.joined h₁ h₁' ha) := by
  have l := isHomLift_of_comp_eq (R.read_index (joinedAction s).toOperationObj)
    (⟨(RootTuple.along (toJoined s)).map (RootTuple.operation (joinedColours s)),
      ⟨PlainOperator.besideModule.map s, a, ha⟩, ?_⟩ :
      (⟨(RootTuple.along (toJoined s)).obj (RootTuple.inputs _), alone h₁, rfl⟩ :
        Functor.BaseChange _ (Functor.BaseChange.toBase PlainOperator.colours P₁ ⋙
          PlainOperator.toHecke)) ⟶
        ⟨(RootTuple.along (toJoined s)).obj (RootTuple.output _), alone h₁', rfl⟩)
  exact @IsHomLift.comp_lift_id_right' _ _ _ _ _ _ _ _ _ _ _ _ l _ _
    (IsHomLift.eqToHom_codomain_lift_id (R.read_joined h₁' s) rfl)

namespace ColourComparison

/-- Comparisons that commute with arrows to one colour have sheaves that do so. -/
theorem Commutes.joined_comp_map {c : ColourComparison R₁ R₂ T₁ T₂}
    {d : ColourComparison R₁ R₂ K₁ K₂} {a₁ : T₁ ⟶ K₁} {a₂ : T₂ ⟶ K₂} (h : c.Commutes d a₁ a₂)
    (h₁ : P₁.obj T₁ = C) (h₂ : P₂.obj T₂ = C)
    (h₁' : P₁.obj K₁ = (heckeObject n).points) (h₂' : P₂.obj K₂ = (heckeObject n).points)
    (e₁ : P₁.IsHomLift s a₁) (e₂ : P₂.IsHomLift s a₂) :
    R₁.joined h₁ h₁' e₁ ≫ (pullImaged (ModuleOperation.toOperation.map (toOneStep s))).map
      (d.letter h₁' h₂') = c.letters s h₁ h₂ ≫ R₂.joined h₂ h₂' e₂ :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (d.app_comp_read_joined h₁' h₂' s).symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((h (PlainOperator.besideModule.map s) h₁ h₂ h₁' h₂' e₁ e₂).map_comp_app rfl
        ((RootTuple.along (toJoined s)).map (RootTuple.operation (joinedColours s)))
          rfl rfl rfl rfl _ _)).trans (Category.assoc _ _ _))))

/-- **Products of comparisons.**  A comparison of colours extends along a universal arrow to one
colour, for each arrow of the other colours over the same map. -/
theorem existsUnique_product [CharZero k] (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ),
      IsNodeBijective o → (pullImaged (hlift := hlift) (hfac := hfac)
        (ModuleOperation.toOperation.map o)).IsEquivalence) (H₁ : R₁.IsRead) (H₂ : R₂.IsRead)
    (hP : R₁.HasProducts) (hs : ∀ i, s.index i = some (0 : Fin 1))
    (c : ColourComparison R₁ R₂ T₁ T₂) {a₁ : T₁ ⟶ K₁} (ha₁ : P₁.IsStronglyCocartesian s a₁)
    {a₂ : T₂ ⟶ K₂} (ha₂ : P₂.IsHomLift s a₂) :
    ∃! d : ColourComparison R₁ R₂ K₁ K₂, c.Commutes d a₁ a₂ := by
  have h₁ : P₁.obj T₁ = C := IsHomLift.domain_eq P₁ s a₁
  have h₂ : P₂.obj T₂ = C := IsHomLift.domain_eq P₂ s a₂
  have h₁' : P₁.obj K₁ = (heckeObject n).points := IsHomLift.codomain_eq P₁ s a₁
  have h₂' : P₂.obj K₂ = (heckeObject n).points := IsHomLift.codomain_eq P₂ s a₂
  have l₁ := (c.app (X := ⟨_, 0⟩) h₁ h₂).isHomLift (ρ := (joinedAction s).toOperationObj) rfl
    ((RootTuple.along (toJoined s)).obj (RootTuple.inputs (joinedColours s))) rfl rfl
  have l₂ := R₂.isHomLift_joined h₂ h₂' ha₂
  obtain ⟨f, ⟨hf, ef⟩, uf⟩ := hP hs h₁ h₁' ha₁ (c.letters s h₁ h₂ ≫ R₂.joined h₂ h₂' ha₂) (by
    rw [Category.comp_id]
    exact @IsHomLift.comp_lift_id_left' _ _ _ _ _ _ _ _ _ _ l₁ _ _ _ _ l₂)
  obtain ⟨d, rfl, ud⟩ := existsUnique_of_letter hE H₁ H₂ h₁' h₂' hf
  refine ⟨d, commutes_of_joined hE H₁ H₂ hs c d h₁ h₂ h₁' h₂' ha₁.toIsHomLift ha₂ ef,
    fun d' hd' => ud d' (uf _ ⟨?_, hd'.joined_comp_map h₁ h₂ h₁' h₂' ha₁.toIsHomLift ha₂⟩)⟩
  exact (d'.app (X := ⟨_, 0⟩) h₁' h₂').isHomLift
    (ρ := (mapOperation (heckeMap n)).toOperationObj) rfl
      (RootTuple.single (toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl)) rfl rfl

end ColourComparison

end SatakeTheory.MainEquivalence

end
