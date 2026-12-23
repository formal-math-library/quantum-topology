import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.SeparatedLabels
import Canon.Lemmas.MainEquivalence.Local.SplitImages
import Canon.Lemmas.SatakeTheory.Unique.KeptValues

/-!
# Maps of sheaves that split at distinct points

Sheaves on the spread prestack are representations over one Hecke colour.  A map of sheaves that is
a split epimorphism at the tuples of distinct points of a collision of labels has a split image
along the operation that identifies these labels and separates the others.  Maps of families that
preserve values keep such maps.

## Main results

* `MainEquivalence.isSplitEpi_separateLabels`: transport to separate labels.
* `MainEquivalence.hasSplitImage_hoSpread`: transport where labels are identified.
* `MainEquivalence.HasSplitImage.mapHo`: the images under a map of families.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsTheory ClassicalLanglands
  SatakeTheory SatakeTheory.MainEquivalence SatakeTheory.Tori SatakeTheory.CoarseFunctor
  SatakeTheory.LocalHecke
open LanglandsTheory.RanTuples (Labels)

namespace MainEquivalence

section Functors

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- Isomorphic functors make the same arrows split epimorphisms. -/
theorem isSplitEpi_map_of_iso {F G : C ⥤ D} (e : F ≅ G) {x y : C} {f : x ⟶ y}
    (h : IsSplitEpi (F.map f)) : IsSplitEpi (G.map f) := by
  have e' : G.map f = e.inv.app x ≫ F.map f ≫ e.hom.app y := by simp
  rw [e']
  infer_instance

variable [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ] [Preadditive C] [Preadditive D]
  [Preadditive E] [HasZeroObject C] [HasZeroObject D] [HasZeroObject E]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated C] [Pretriangulated D]
  [Pretriangulated E] {P : C ⥤ D} {R : D ⥤ C} (adj : P ⊣ R) (hR : IsIso adj.counit)
  (hP : IsExactFunctor P) {T : C ⥤ E} (hT : IsExactFunctor T)
  (h : ∀ K, IsZero (P.obj K) → IsZero (T.obj K))

include hR hP hT h

/-- An exact functor that vanishes where a localisation does inverts the unit. -/
theorem isIso_map_unit_of_isZero (A : C) : IsIso (T.map (adj.unit.app A)) := by
  obtain ⟨K, g, d, hK⟩ := distinguished_cocone_triangle (adj.unit.app A)
  obtain ⟨d₁, h₁⟩ := hP _ hK
  obtain ⟨d₂, h₂⟩ := hT _ hK
  have hi : P.map (adj.unit.app A) ≫ adj.counit.app (P.obj A) = 𝟙 _ :=
    adj.left_triangle_components A
  have : IsIso (P.map (adj.unit.app A)) := IsIso.of_isIso_fac_right hi
  exact (Triangle.isZero₃_iff_isIso₁ _ h₂).1 (h K (Triangle.isZero₃_of_isIso₁ _ h₁ this))

/-- An exact functor that vanishes where a localisation does keeps the arrows that split there. -/
theorem isSplitEpi_map_of_isZero {A B : C} {f : A ⟶ B} (hf : IsSplitEpi (P.map f)) :
    IsSplitEpi (T.map f) := by
  have := isIso_map_unit_of_isZero adj hR hP hT h A
  have := isIso_map_unit_of_isZero adj hR hP hT h B
  have e : T.map f = T.map (adj.unit.app A) ≫ T.map (R.map (P.map f)) ≫
      inv (T.map (adj.unit.app B)) := by
    rw [← Category.assoc, IsIso.eq_comp_inv, ← T.map_comp, ← T.map_comp]
    exact congrArg T.map (adj.unit.naturality f)
  rw [e]
  infer_instance

end Functors

section Sheaves

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {W : Prestack k} {n r : ℕ}

/-- **Transport to separate labels** keeps the arrows that split at distinct points. -/
theorem isSplitEpi_separateLabels [InnerFibration (representationFamily.proj X W)]
    (hr : IsCoCartesianFibration (representationFamily.proj X W))
    {A B : StableHomotopy (isStableCategory_qcoh (spreadPrestack X W (Labels.{u} n)))} {μ : A ⟶ B}
    (h : IsSplitEpi ((StableHomotopy.map _ (isStableCategory_qcoh _)
      (underlyingPullback (distinctSpreadInclusion X W (Labels.{u} n)))).map μ)) :
    IsSplitEpi ((hoSpread X W n ⋙ sheafTransport hr (separateLabels n)).map μ) := by
  obtain ⟨R, adj, hR⟩ : ∃ (R : StableHomotopy (isStableCategory_qcoh (distinctSpread X W
      (Labels.{u} n))) ⥤ StableHomotopy (isStableCategory_qcoh (spreadPrestack X W (Labels.{u} n))))
      (adj : StableHomotopy.map _ _ (underlyingPullback (distinctSpreadInclusion X W _)) ⊣ R),
      IsIso adj.counit := by
    obtain ⟨R, -, adj, hR, hR'⟩ := exists_pushforward_distinct_preimage
      (spreadProj X W (Labels.{u} n))
    exact ⟨_, adj, @Adjunction.counit_isIso_of_R_fully_faithful _ _ _ _ _ _ adj hR hR'⟩
  have h' := hasColourStrata_sheafTransport (labelledRepresentations X W) hr
  exact isSplitEpi_map_of_isZero adj hR (StableHomotopy.isExactFunctor_map.{u, u + 1}
      (preservesSmallColimits_underlyingPullback_field _))
    (T := hoSpread X W n ⋙ sheafTransport hr (separateLabels n))
    ((isExactFunctor_hoSpread n).comp (h'.isExact (isUnaryMap_separateLabels.{u + 1} n)))
    (fun K => isZero_separateLabels_of_isZero_distinct hr) h

/-- **Maps of sheaves near tuples of points that split at distinct points**, where labels are
identified, split along the operation. -/
theorem hasSplitImage_hoSpread [InnerFibration (representationFamily.proj X W)]
    (hr : IsCoCartesianFibration (representationFamily.proj X W)) {q : Fin (n + 1) → Fin (r + 1)}
    (hq : Function.Surjective q)
    {A B : StableHomotopy (isStableCategory_qcoh (spreadPrestack X W (Labels.{u} n)))} {μ : A ⟶ B}
    (h : IsSplitEpi ((sheafPullback (distinctSpreadInclusion X W _ ≫
      spreadDiagonal X W fun i : Labels.{u} n => (⟨q i.down⟩ : Labels.{u} r))).map μ)) :
    HasSplitImage (indexFunctor (representationFamily.proj X W))
      (identifyLabels q hq ≫ separateLabels r)
        (((spectralRealisation hr).incl _).map ((hoSpread X W n).map μ)) := by
  have h' := hasColourStrata_sheafTransport (labelledRepresentations X W) hr
  obtain ⟨i⟩ := nonempty_hoSpread_identifyLabels hr hq
  obtain ⟨j⟩ := h'.nonempty_comp (identifyLabels q hq) (separateLabels.{u + 1} r)
  let M := spectralRealisation hr
  let g := identifyLabels q hq ≫ separateLabels r
  have e : hoSpread X W n ⋙ sheafTransport hr g ≅
      StableHomotopy.map _ (isStableCategory_qcoh _) (underlyingPullback
        (spreadDiagonal X W fun i : Labels.{u} n => (⟨q i.down⟩ : Labels.{u} r))) ⋙
          hoSpread X W r ⋙ sheafTransport hr (separateLabels r) :=
    Functor.isoWhiskerLeft _ j.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight i _ ≪≫ Functor.associator _ _ _
  have hs : IsSplitEpi ((hoSpread X W n ⋙ sheafTransport hr g).map μ) := by
    refine isSplitEpi_map_of_iso e.symm (isSplitEpi_separateLabels hr ?_)
    rw [sheafPullback_comp] at h
    exact h
  exact ⟨_, _, (M.push g).app ((hoSpread X W n).obj A), (M.push g).app ((hoSpread X W n).obj B),
    (M.incl _).map ((sheafTransport hr g).map ((hoSpread X W n).map μ)),
    M.isStronglyCocartesian g _, M.isStronglyCocartesian g _, M.isHomLift _,
    ⟨⟨hs.exists_splitEpi.some.map (M.incl _)⟩⟩,
    ((M.push g).naturality _).symm⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **Satake maps** keep arrows that split along operations. -/
theorem HasSplitImage.mapHo (hA : IsCoCartesianFibration (automorphicFamily.proj k H X))
    (hS : PreservesValuesAndColimits (representationFamily.proj X W)
      (automorphicFamily.proj k H X) S) {Y Z : FactorisationOperad.{u + 1}} {g : Y ⟶ Z}
    {x y : ((truncation 2).obj (representationFamily X W)).HomotopyCategory} {φ : x ⟶ y}
    (h : HasSplitImage (indexFunctor (representationFamily.proj X W)) g φ) :
    HasSplitImage (twistedIndex k H X) g ((SegalFibration.mapHo S).map φ) := by
  have hr := LanglandsSpectral.isCoCartesianFibration_representationFamily X W
  have := hr.1
  have := hA.1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  have hk := keepsAt_of_preservesValuesAndColimits hr hA hS g
  exact h.map ((mapHomotopyCategory_comp_indexFunctor _ _).trans
    (congrArg indexFunctor hS.choose)) (hk x) (hk y)

end Sheaves

end MainEquivalence

end
