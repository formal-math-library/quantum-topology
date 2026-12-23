import Canon.Bridge.Proofs.InfinityCat.DerivedStable.LocalizationShift
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# Distinguished triangles of the derived category

The homotopy category of the derived infinity-category of a Grothendieck abelian category is the
derived category.  We show that distinguished triangles of the derived category have the objects of
distinguished triangles of this homotopy category, and the same for every infinity-category that is
a localisation of the complexes at quasi-isomorphisms.

See more: Lurie, *Higher algebra*, 1.3.5.

## Main results

* `MainEquivalence.exists_triangle_derived`: the derived infinity-category.
* `MainEquivalence.exists_triangle_of_isLocalizationAt`: localisations of complexes.
-/

universe w' w v u

open CategoryTheory Limits Simplicial Opposite SSet Pretriangulated MonoidalCategory
  EnrichedDGCategory ZeroObject InfinityCat InfinityCat.DerivedHo InfinityFoundations SatakeTheory

noncomputable section

namespace MainEquivalence

/-- The triangle of a pushout square with a zero corner. -/
theorem exists_triangle_of_square {C : SSet.{u}} (hC : IsStableCategory C)
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (h₀₁ : IsZeroVertex C (z.app _ (unitSquareVertex 0 1)))
    (hpo : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    ∃ T ∈ distTriang (StableHomotopy hC), T.obj₁ = hoObj (z.app _ (unitSquareVertex 0 0)) ∧
      T.obj₂ = hoObj (z.app _ (unitSquareVertex 1 0)) ∧
      T.obj₃ = hoObj (z.app _ (unitSquareVertex 1 1)) := by
  have := hC.quasicategory
  obtain ⟨D, hD, hz⟩ := exists_cofibreDiagram_of_square hC z h₀₁ hpo
  have hv : ∀ (a : Fin 2) (b : Fin 2),
      D.app _ (cofiberShapeVertex a.castSucc b) = z.app _ (unitSquareVertex a b) := fun a b => by
    rw [← hz]
    exact congrArg (D.app _) (Prod.ext
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; fin_cases a <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  let := hoPreadditive hC
  let := suspensionHasShift hC
  exact ⟨_, (⟨D, hD, ⟨Iso.refl _⟩⟩ : IsCofiberTriangle (suspensionShiftIso hC) _),
    congrArg hoObj (hv 0 0), congrArg hoObj (hv 1 0), congrArg hoObj (hv 1 1)⟩

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w'} A]

/-- **Distinguished triangles of the derived category** are those of the derived
infinity-category, up to isomorphisms of their objects. -/
theorem exists_triangle_derived [IsGrothendieckAbelian.{w} A] {T : Triangle (DerivedCategory A)}
    (hT : T ∈ distTriang _) :
    ∃ T' ∈ distTriang (StableHomotopy (isStableCategory_derivedInfinityCategory A)),
      Nonempty ((toDerived A).obj T'.obj₁ ≅ T.obj₁) ∧
      Nonempty ((toDerived A).obj T'.obj₂ ≅ T.obj₂) ∧
      Nonempty ((toDerived A).obj T'.obj₃ ≅ T.obj₃) := by
  have := essSurj_toDerived.{w', w} (A := A)
  have h (K : DerivedCategory A) : ∃ x, Nonempty ((toDerived A).obj (hoObj x) ≅ K) := by
    obtain ⟨x, hx⟩ := Truncated.HomotopyCategory.mk_surjective ((toDerived A).objPreimage K)
    exact ⟨x, ⟨(toDerived A).mapIso (eqToIso hx) ≪≫ (toDerived A).objObjPreimageIso K⟩⟩
  obtain ⟨x, ⟨i⟩⟩ := h T.obj₁
  obtain ⟨y, ⟨j⟩⟩ := h T.obj₂
  obtain ⟨f, hf⟩ := (toDerived A).map_surjective (i.hom ≫ T.mor₁ ≫ j.inv)
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
  obtain ⟨φ, hφ⟩ := exists_eq_chainEdge e
  obtain ⟨z, htop, h₀₁, hpo, hcorner⟩ := exists_cofibreSquare e φ hφ
  obtain ⟨T', hT', h₁, h₂, h₃⟩ := exists_triangle_of_square _ z h₀₁ hpo
  have hx : z.app _ (unitSquareVertex 0 0) = x :=
    ((unitSquareEdge 0 0 1 0).map z).src_eq.symm.trans
      ((congrArg _ htop).trans e.src_eq)
  have hy : z.app _ (unitSquareVertex 1 0) = y :=
    ((unitSquareEdge 0 0 1 0).map z).tgt_eq.symm.trans
      ((congrArg _ htop).trans e.tgt_eq)
  let K : CochainComplex A ℤ := reindexUp A (ofUp 0)
  let a := CochainComplex.spanApex.homotopyEquivCone φ (0 : complexOf x ⟶ K)
  have : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient A _).map a.hom)) :=
    have : IsIso ((HomotopyCategory.quotient A _).map a.hom) :=
      (HomotopyCategory.isoOfHomotopyEquiv a).isIso_hom
    inferInstance
  have comm : DerivedCategory.Q.map φ ≫ ((toDerivedObjIso y).symm ≪≫ j).hom =
      ((toDerivedObjIso x).symm ≪≫ i).hom ≫ T.mor₁ := by
    have h : (toDerived A).map (Truncated.HomotopyCategory.homMk e.toTruncated) ≫
        (toDerivedObjIso y).hom = (toDerivedObjIso x).hom ≫ DerivedCategory.Q.map φ :=
      (congrArg (· ≫ _) (congrArg DerivedCategory.Qh.map (toHomotopy_map e hφ))).trans
        ((DerivedCategory.quotientCompQhIso A).hom.naturality φ)
    rw [hf, ← Iso.inv_comp_eq] at h
    simp [← h]
  let t := isoTriangleOfIso₁₂ (DerivedCategory.Q.mapTriangle.obj
    (CochainComplex.mappingCone.triangle φ)) T
    (DerivedCategory.mappingCone_triangle_distinguished φ) hT _ _ comm
  exact ⟨T', hT', ⟨(toDerived A).mapIso (eqToIso (h₁.trans (congrArg hoObj hx))) ≪≫ i⟩,
    ⟨(toDerived A).mapIso (eqToIso (h₂.trans (congrArg hoObj hy))) ≪≫ j⟩,
    ⟨(toDerived A).mapIso (eqToIso h₃) ≪≫ toDerivedObjIso _ ≪≫
      DerivedCategory.Q.mapIso (eqToIso (congrArg (reindexUp A) hcorner) ≪≫ upIso _) ≪≫
      ((DerivedCategory.quotientCompQhIso A).app _).symm ≪≫
      (asIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient A _).map a.hom))).symm ≪≫
      (DerivedCategory.quotientCompQhIso A).app _ ≪≫
      DerivedCategory.Q.mapIso (mappingConeLiftIso φ (-0)
        ((isZero_zero (CochainComplex A ℤ)).of_iso (upIso 0))) ≪≫ Triangle.π₃.mapIso t⟩⟩

/-- **Distinguished triangles of the derived category** in the homotopy category of a localisation
of complexes. -/
theorem exists_triangle_of_isLocalizationAt [IsGrothendieckAbelian.{w} A] {C : SSet.{max u v}}
    {hC : IsStableCategory C} {L : nerve (CochainComplex A ℤ) ⟶ C}
    (hL : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))) L)
    {E : DerivedCategory A ⥤ StableHomotopy hC}
    (e : ∀ K, Nonempty (E.obj (DerivedCategory.Q.obj K) ≅
      hoObj (L.app (op ⦋0⦌) (ComposableArrows.mk₀ K))))
    {T : Triangle (DerivedCategory A)} (hT : T ∈ distTriang _) :
    ∃ T' ∈ distTriang (StableHomotopy hC), Nonempty (T'.obj₁ ≅ E.obj T.obj₁) ∧
      Nonempty (T'.obj₂ ≅ E.obj T.obj₂) ∧ Nonempty (T'.obj₃ ≅ E.obj T.obj₃) := by
  have := hC.quasicategory
  have := quasicategory_derivedInfinityCategory A
  obtain ⟨q, hq, hQ⟩ := exists_isLocalizationAt_derived_iso.{w', w} A
  obtain ⟨F, hF, h⟩ := exists_isEquivalence_of_isLocalizationAt hq hL
  obtain ⟨T', hT', ⟨i₁⟩, ⟨i₂⟩, ⟨i₃⟩⟩ := exists_triangle_derived.{w', w} hT
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{max u v}
    (hC := isStableCategory_derivedInfinityCategory A) (hD := hC) hF.preservesSmallColimits
  have key (X : StableHomotopy (isStableCategory_derivedInfinityCategory A)) :
      Nonempty ((StableHomotopy.map _ hC F).obj X ≅ E.obj ((toDerived A).obj X)) := by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨a⟩ := hQ (complexOf x)
    obtain ⟨b⟩ := nonempty_hoObj_iso_of_derived_iso a
    obtain ⟨c⟩ := nonempty_iso_app_of_natEquiv h (ComposableArrows.mk₀ (complexOf x))
    obtain ⟨d⟩ := e (complexOf x)
    exact ⟨(StableHomotopy.map _ hC F).mapIso b.symm ≪≫ c ≪≫ d.symm ≪≫
      E.mapIso (toDerivedObjIso x).symm⟩
  exact ⟨_, (StableHomotopy.map _ hC F).map_distinguished _ hT', ⟨(key _).some ≪≫ E.mapIso i₁⟩,
    ⟨(key _).some ≪≫ E.mapIso i₂⟩, ⟨(key _).some ≪≫ E.mapIso i₃⟩⟩

end MainEquivalence
