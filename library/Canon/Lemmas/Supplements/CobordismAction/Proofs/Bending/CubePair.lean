import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.Reading
import Canon.TangleGeneral.Values.Proofs.Exports.Boxes

/-!
# Cancelling pairs times an edge along a reading

Let a diagram in three directions be a plane in the last two when the first is fixed at an edge or
at a vertex.  Configurations of cancelling pairs times an edge, with their old data and their ends
in a subdiagram, have two boxes each: the upper left one and the long one.  If the old data carry
the unit of an adjunction, then the upper left boxes generate the diagram if and only if the long
ones do.

## Main results

* `Supplements.extendsOver_edgeWith`: extension relative to the ends of the edge.
* `Supplements.isGeneratedAlong_cube_upperLeft_iff`: the two boxes over a cube.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.Local (pairIndex pairOld pairCell pairLong pairRegion pairCell_le pairLong_le
  pairOld_le_long upperLeftVertices longVertices hullBoundary)
open CobordismGeneral.Generation (cubeFaces cubeWith cubeWith_le cubeFaces_le_cubeWith cubeIndex
  cubeBox cubeOld cubeRegion cubeOld_le cubeCell_le cubeOld_le_long cubeLong_le)
open CobordismGeneral.Values (consIndex)
open TangleGeneral.Values
open TangleGeneral.Local (ExtendsOver classesOver Diagram)
open Canon (mapSpace IsInjectivelyFibrant)

noncomputable section

namespace Supplements

/-- **Extension relative to the ends of an edge.**  An extension of shapes which holds in every
plane, for components kept by maps of planes, holds for the shapes times an edge. -/
theorem extendsOver_edgeWith {s t : Faces pairIndex} (hst : s ≤ t)
    {T : ∀ Y : Diagram 2, IsPlane Y → Set (SSet.π₀ (mapSpace (shape s).toDiagram Y))}
    (hT : ∀ {Y Y' : Diagram 2} (φ : Y ⟶ Y') (hY : IsPlane Y) (hY' : IsPlane Y'),
      ∀ c ∈ T Y hY, SSet.mapπ₀ (mapSpace.postcomp _ φ) c ∈ T Y' hY')
    (h : ∀ (Y : Diagram 2) (hY : IsPlane Y), ExtendsOver Y (T Y hY) (shapeMap hst))
    {Z : Diagram 3} (hZ : IsInjectivelyFibrant Z) (h₁ : IsPlane (plane 1 Z))
    (h₀ : IsPlane ((consIndex ⦋0⦌ 2).op ⋙ Z)) :
    ExtendsOver Z (SSet.mapπ₀ (cubeReading 1 (cubeFaces_le_cubeWith 1 hst) Z) ⁻¹' T _ h₁)
      (shapeMap (cubeWith_le 1 t s)) := by
  have step := extendsOver_endsWith hZ (cubeWith_le 0 t s)
    (extendsOver_cubeWith hst hT h 0 (C := (consIndex ⦋1⦌ 2).op ⋙ Z) h₁.fibrant h₁.segal
      h₁.complete h₁)
    (extendsOver_cubeWith hst hT h 0 (C := (consIndex ⦋0⦌ 2).op ⋙ Z) h₀.fibrant h₀.segal
      h₀.complete h₀)
    fun x c hc => by
      obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
      have hy := hT (Functor.whiskerLeft (planeIndex 0).op (Functor.whiskerRight
        (NatTrans.op (consIndexMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ x) 2)) Z)) _ h₀ _ hc
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, cubeReading, ← NatTrans.comp_app_apply,
        Category.assoc, ← cubeShapeMaps_postcomp] at hy
      rw [SSet.mapπ₀_mk, Set.mem_preimage, SSet.mapπ₀_mk, cubeReading, ← NatTrans.comp_app_apply]
      exact hy
  have key : ∀ (V : Faces _) (_ : V = endsWith (cubeWith 0 t s) (cubeFaces 0 t))
      (hs : cubeFaces 1 s ≤ V) (hV : V ≤ cubeFaces 1 t),
      ExtendsOver Z (SSet.mapπ₀ (cubeReading 1 hs Z) ⁻¹' T _ h₁) (shapeMap hV) := by
    rintro V rfl hs hV
    refine step.mono fun c hc => ?_
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
    have e : mapSpace.precomp (shapeMap (consFaces_le_endsWith (cubeWith 0 t s)
          (cubeFaces 0 t))) Z ≫ consShapeMaps (cubeWith 0 t s) Z ≫
            cubeReading 0 (cubeFaces_le_cubeWith 0 hst) _ = cubeReading 1 hs Z := by
      rw [cubeReading, cubeReading, cubeShapeMaps_succ, ← Category.assoc (consShapeMaps _ Z),
        consShapeMaps_precomp, Category.assoc, ← Category.assoc, ← Canon.mapSpace.precomp_comp]
      rfl
    rw [Set.mem_preimage, SSet.mapπ₀_mk, ← e] at hc
    rw [TangleGeneral.Local.mk_mem_classesOver, Set.mem_preimage, SSet.mapπ₀_mk, Set.mem_preimage,
      SSet.mapπ₀_mk]
    exact hc
  exact key _ (cubeWith_succ 0) _ _

/-- The upper left box times the edge generates the configuration. -/
theorem extendsOver_edgeCell {Z : Diagram 3} (hZ : IsInjectivelyFibrant Z)
    (h₁ : IsPlane (plane 1 Z)) (h₀ : IsPlane ((consIndex ⦋0⦌ 2).op ⋙ Z)) :
    ExtendsOver Z Set.univ (shapeMap (cubeCell_le 1)) :=
  (extendsOver_edgeWith pairCell_le (T := fun _ _ => Set.univ) (fun _ _ _ _ _ => Set.mem_univ _)
    (fun Y hY => ExtendsOver.of_precomp hY.fibrant (isLocal_shapeMap_pairCell Y hY.isTarget)) hZ
    h₁ h₀).mono fun _ _ => Set.mem_univ _

/-- The long box times the edge generates the configuration over unit data. -/
theorem extendsOver_edgeLong {Z : Diagram 3} (hZ : IsInjectivelyFibrant Z)
    (h₁ : IsPlane (plane 1 Z)) (h₀ : IsPlane ((consIndex ⦋0⦌ 2).op ⋙ Z)) :
    ExtendsOver Z (classesOver Z (shapeMap (cubeOld_le_long 1)) (cubeUnitClasses h₁))
      (shapeMap (cubeLong_le 1)) :=
  (extendsOver_edgeWith pairLong_le
    (T := fun Y hY => classesOver Y (shapeMap pairOld_le_long) (unitClasses hY))
    postcomp_mem_classesOver_unitClasses (fun _ hY => extendsOver_pair hY) hZ h₁ h₀).mono
      (classesOver_cubeUnitClasses_subset h₁)

variable {J K : Type} [SmallCategory J] {j : ℕ}
  {φ : (Fin (j + 2) → SimplexCategory)ᵒᵖ ⥤ J} {M P T : J ⥤ SSet.{0}} {Y : Diagram (j + 2)}
  {η : φ ⋙ M ⟶ Y} {i : P ⟶ T} {x : K → ((shape (cubeRegion j)).toDiagram ⟶ φ ⋙ T)}
  {p : K → ((shape (cubeOld j)).toDiagram ⟶ φ ⋙ P)}

/-- **Cancelling pairs over a cube.**  Configurations in `T` have their old data in `P`, and over
the classes of the maps out of `P` the configuration is generated by each of its two boxes.  Then
the upper left boxes generate `T` if and only if the long boxes do. -/
theorem isGeneratedAlong_cube_upperLeft_iff (hM : IsInjectivelyFibrant M)
    (hY : IsInjectivelyFibrant Y) {S : Set (SSet.π₀ (mapSpace (shape (cubeOld j)).toDiagram Y))}
    (h : ExtendsOver Y (classesOver Y (shapeMap (cubeOld_le j)) S) (shapeMap (cubeCell_le j)))
    (h' : ExtendsOver Y (classesOver Y (shapeMap (cubeOld_le_long j)) S) (shapeMap (cubeLong_le j)))
    (w : ∀ k, shapeMap ((cubeOld_le j).trans (cubeCell_le j)) ≫ x k =
      p k ≫ Functor.whiskerLeft φ i)
    (hp : ∀ k (z : (mapSpace P M) _⦋0⦌), SSet.π₀.mk ((readAlong η (p k)).app _ z) ∈ S) :
    IsGeneratedAlong η i (shape (hullBoundary 1 (cubeIndex (j + 2)))).ι
        (fun k => faceBox (cubeBox j upperLeftVertices) cubeBox_upperLeft.1 ≫
          shapeMap (cubeCell_le j) ≫ x k)
        (fun k => faceBoxBoundary (cubeBox j upperLeftVertices)
          (fun G hG => (cubeBox_upperLeft.2.1 G).2 hG) ≫ p k) ↔
      IsGeneratedAlong η i (shape (hullBoundary 1 (cubeIndex (j + 2)))).ι
        (fun k => faceBox (cubeBox j longVertices) cubeBox_long.1 ≫
          shapeMap (cubeLong_le j) ≫ x k)
        (fun k => faceBoxBoundary (cubeBox j longVertices)
          (fun G hG => (cubeBox_long.2.1 G).2 hG) ≫ p k) := by
  have w₁ : ∀ k, shapeMap (cubeOld_le j) ≫ shapeMap (cubeCell_le j) ≫ x k =
      p k ≫ Functor.whiskerLeft φ i := fun k => by
    rw [← w, ← Category.assoc, TangleGeneral.Local.Sub.homOfLE_comp]
  have w₂ : ∀ k, shapeMap (cubeOld_le_long j) ≫ shapeMap (cubeLong_le j) ≫ x k =
      p k ≫ Functor.whiskerLeft φ i := fun k => by
    rw [← w, ← Category.assoc, TangleGeneral.Local.Sub.homOfLE_comp]
  have hcell := isGeneratedAlong_iff_of_extendsOver (j := shapeMap (cubeOld_le j)) hM hY h hp w₁
  have hlong := isGeneratedAlong_iff_of_extendsOver (j := shapeMap (cubeOld_le_long j)) hM hY h' hp
    w₂
  rw [TangleGeneral.Local.Sub.homOfLE_comp] at hcell hlong
  exact (isGeneratedAlong_iff_of_isPushout hY (isPushout_cubeCell j) w₁).trans
    (hcell.trans (hlong.symm.trans
      (isGeneratedAlong_iff_of_isPushout hY (isPushout_cubeLong j) w₂).symm))

end Supplements
