import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilyComparison

/-!
# Right adjoints in the homotopy bicategory

An arrow of a simplicial infinity-category with the Segal condition has a right adjoint exactly when
it is a left adjoint in the homotopy bicategory.

## Main results

* `Supplements.hasRightAdjointArrow_iff`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace Supplements

/-- If a composite and its first factor are invertible, so is the second factor. -/
theorem isIso_of_isComposite {Z : SimplicialObject SSet.{u}} (hZ : IsSegalSpace Z)
    {f g h : HoArrow Z} (H : HoArrow.IsComposite f g h) (hf : f.IsIso) (hh : h.IsIso) :
    g.IsIso := by
  obtain ⟨x, y, z, a, b, c, hc, rfl, rfl, rfl⟩ := H
  let a' : (⟨x⟩ : HoPoint hZ) ⟶ ⟨y⟩ := a
  let b' : (⟨y⟩ : HoPoint hZ) ⟶ ⟨z⟩ := b
  have : IsIso a' := (HoPoint.isIso_iff a').2 hf
  have : IsIso (a' ≫ b') := (HoPoint.isIso_iff _).2
    ((congrArg (fun t => HoArrow.IsIso (⟨x, z, t⟩ : HoArrow Z))
      (HoPoint.composite_eq hZ hc)).mpr hh)
  exact (HoPoint.isIso_iff b').1 (IsIso.of_isIso_comp_left a' b')

variable {Φ : SimplicialObject SSet.{u}}

/-- The unit and the counit of an adjunction are 2-morphisms. -/
theorem isTwoMorphism_of_unitCounitCellOf (h₀ : IsSegalSpace (chains Φ _⦋0⦌))
    {ω : levelPoint (chains Φ) 4} {η ε : HoArrow (chains Φ _⦋1⦌)}
    (h : UnitCounitCellOf (chains Φ) ω η ε) : IsTwoMorphism η ∧ IsTwoMorphism ε := by
  obtain ⟨T, T', η', ε', -, -, -, -, -, -, hT, hT', -, -, -, -, hη, hε, ⟨W, -, -, hW₂, hW₀, -⟩,
    ⟨D, -, -, hD₂, hD₀, -⟩, ⟨A, -, -, hA₂, hA₀, -⟩, ⟨B, -, -, hB₂, hB₀, -⟩, -⟩ := h
  -- the middle vertex of a triangle
  have hδ (U : HoArrow (chains Φ _⦋2⦌)) : (U.map ((chains Φ).δ 2)).map ((chains Φ).δ 0) =
      (U.map ((chains Φ).δ 0)).map ((chains Φ).δ 1) := by
    rw [HoArrow.map_map, HoArrow.map_map]
    exact congrArg U.map ((chains Φ).δ_comp_δ (i := 0) (j := 1) (Fin.zero_le _))
  have hT'i : T'.IsIso := ⟨⟨T, hT.endpoints.1 ▸ hT'⟩, T, hT'.endpoints.1 ▸ hT⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← hW₀, ← hδ, hW₂, HoArrow.map_id_arrow]
    exact HoArrow.isIso_id _
  · refine isIso_of_isComposite h₀ (hη.map ((chains Φ).δ 0)) ?_ ?_
    · exact (((hT'i.map _).map _).map _).map _
    · rw [← hA₂, hδ, hA₀, HoArrow.map_id_arrow]
      exact HoArrow.isIso_id _
  · refine isIso_of_isComposite h₀ (hε.map ((chains Φ).δ 1)) ?_ ?_
    · exact (hT'i.map _).map _
    · rw [← hB₀, ← hδ, hB₂, HoArrow.map_id_arrow]
      exact HoArrow.isIso_id _
  · rw [← hD₂, hδ, hD₀, HoArrow.map_id_arrow]
    exact HoArrow.isIso_id _

/-- An arrow has a right adjoint exactly when it is the left member of an adjoint pair of the spaces
of chains. -/
theorem hasRightAdjointArrow_iff_isAdjointPair (hΦ : IsSegalFamily Φ) (f : Φ _⦋1⦌ _⦋0⦌) :
    HasRightAdjointArrow f ↔ ∃ r, AdmitsAdjoints.IsAdjointPair (chains Φ) (chainPoint f) r := by
  have h₁ := hΦ.isCompleteSegalSpace_chains (op ⦋1⦌)
  have := h₁.1.kanComplex_obj (op ⦋0⦌)
  constructor
  · rintro ⟨ω, η, ε, hω, -, -, h⟩
    refine ⟨edgeOf (chains Φ) ω 2 3, ω, (unitCounitCell_iff_exists_unitCounitCellOf ω).2 ⟨η, ε, hω⟩,
      exists_isIso_of_π₀_eq h.symm, HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩
  · rintro ⟨r, ω, hω, ⟨e, he, hs, ht⟩, -⟩
    obtain ⟨η, ε, h⟩ := (unitCounitCell_iff_exists_unitCounitCellOf ω).1 hω
    obtain ⟨hη, hε⟩ := isTwoMorphism_of_unitCounitCellOf (hΦ.isCompleteSegalSpace_chains _).1 h
    exact ⟨ω, η, ε, h, hη, hε, ht ▸ hs ▸ (π₀_eq_of_isIso_arrow h₁ e he).symm⟩

/-- **An arrow has a right adjoint** exactly when it is a left adjoint in the homotopy
bicategory. -/
theorem hasRightAdjointArrow_iff (hΦ : IsSegalFamily Φ) {a b : Φ _⦋0⦌ _⦋0⦌}
    (f : (arrowsBetween Φ a b : SSet.{u}) _⦋0⦌) :
    HasRightAdjointArrow f.1 ↔ ∃ g : (show FamilyBicat hΦ from b) ⟶ (show FamilyBicat hΦ from a),
      Nonempty (Bicategory.Adjunction (FamilyBicat.arrow hΦ f) g) := by
  have (a b : FamilyBicat hΦ) : ((familyComparison hΦ).hom a b).IsEquivalence :=
    isEquivalence_hom_familyReading hΦ a b
  refine (hasRightAdjointArrow_iff_isAdjointPair hΦ f.1).trans
    (CobordismLurie.HomotopyBicategory.MarkedComparison.exists_isAdjointPair_right_of_π₀_iff
      (hrows := fun k => (hΦ.isCompleteSegalSpace_chains k).1)
      (hcols := hΦ.isSegalSpace_chains_column) (familyComparison hΦ)
      (hΦ.isCompleteSegalSpace_chains _) (hΦ.isCompleteSegalSpace_chains _)
      (FamilyBicat.arrow hΦ f) (congrArg SSet.π₀.mk ?_))
  have h : toPinned (CobordismLurie.LabelledSimplex.pair a b) ≫ (pinnedι (chains Φ)).app (op ⦋1⦌) =
      InfinityCat.classifyingDiagramMap (arrowsBetween Φ a b).ι :=
    hoPullbackFunctor.lift_comp_fst _
  exact (constantPoints_naturality (arrowsBetween Φ a b).ι (op ⦋0⦌) f).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h (op ⦋0⦌)) (op ⦋0⦌))
      ((constantPoints (arrowsBetween Φ a b)).app (op ⦋0⦌) f)).symm

end Supplements
