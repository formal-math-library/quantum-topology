import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.FlatBaseChange
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.CompositeExtension

/-!
# Flat neighbours of a point

Let `s` and `r` be points of a stack over algebras `B` and `Q` that agree over an algebra `C`.  If
`C` is flat over `Q` and extension of scalars from `B` to `C` has a left inverse, the maps from a
compact object to the value of an exact functor at the direct image of `B` come from those to the
value at the direct image of `Q`.

## Main results

* `SatakeTheory.MainEquivalence.exists_sum_comp_map_eq_of_edge`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat Pretriangulated

noncomputable section

/-- If the left adjoint has a left inverse, each object is a retract of its image under the two
adjoints. -/
def CategoryTheory.Adjunction.retractOfLeftInverse {B C : Type*} [Category* B] [Category* C]
    {q : B ⥤ C} {q' : C ⥤ B} (adj : q ⊣ q') {z : C ⥤ B} (ι : q ⋙ z ≅ 𝟭 B) (X : B) :
    Retract X (q'.obj (q.obj X)) where
  i := adj.unit.app X
  r := ι.inv.app _ ≫ z.map (adj.counit.app (q.obj X)) ≫ ι.hom.app X
  retract := by
    have h : adj.unit.app X ≫ ι.inv.app (q'.obj (q.obj X)) =
        ι.inv.app X ≫ z.map (q.map (adj.unit.app X)) := ι.inv.naturality (adj.unit.app X)
    rw [← Category.assoc, h, Category.assoc, ← Category.assoc (z.map _), ← z.map_comp,
      adj.left_triangle_components, z.map_id, Category.id_comp]
    exact ι.inv_hom_id_app X

namespace SatakeTheory.MainEquivalence

open DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat Triangulated.CompactThick

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
  {r c s : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {Q C B : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {hr : (dgPoints.algebra Y).app _ r = algebraVertex Q}
  {hs : (dgPoints.algebra Y).app _ s = algebraVertex B} {G G'} (adj : pointValueFunctor hr ⊣ G)
  (adj' : pointValueFunctor hs ⊣ G') [G.CommShift ℤ] [G.IsTriangulated]
  [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G] {D : Type*} [Category* D]
  [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [HasCoproducts.{u} D]
  (H : StableHomotopy (isStableCategory_qcoh Y) ⥤ D) [H.CommShift ℤ] [H.IsTriangulated]
  [∀ J : Type u, PreservesColimitsOfShape (Discrete J) H] {P : D} (hP : factorsFiniteSums.{u} D P)
  {φ : Q.1 ⟶ C.1} {χ : B.1 ⟶ C.1}

include adj adj' hP in
/-- **Flat neighbours reach a point.** -/
theorem exists_sum_comp_map_eq_of_edge (hφ : IsFlatMap φ) {Z} (z : extendScalars χ ⋙ Z ≅ 𝟭 _)
    (e : SSet.Edge r c) (he : (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge)
    (e' : SSet.Edge s c) (he' : (dgPoints.algebra Y).app _ e'.edge = (algebraEdge χ).edge)
    (x : P ⟶ H.obj (G'.obj (freeModule B))) :
    ∃ (κ : Type) (_ : Fintype κ) (m : κ → (P ⟶ H.obj (G.obj (freeModule Q))))
      (g : κ → (G.obj (freeModule Q) ⟶ G'.obj (freeModule B))), ∑ i, m i ≫ H.map (g i) = x := by
  have hc : (dgPoints.algebra Y).app _ c = algebraVertex C :=
    ((e.map (dgPoints.algebra Y)).tgt_eq.symm.trans (congrArg _ he)).trans (algebraEdge φ).tgt_eq
  obtain ⟨i⟩ := nonempty_pointValueFunctor_iso hr hc e he
  obtain ⟨i'⟩ := nonempty_pointValueFunctor_iso hs hc e' he'
  have := isLeftAdjoint_extendScalars φ
  have := isLeftAdjoint_extendScalars χ
  let adjφ := CategoryTheory.Adjunction.ofIsLeftAdjoint (extendScalars φ)
  let adjχ := CategoryTheory.Adjunction.ofIsLeftAdjoint (extendScalars χ)
  let ι := ((adj.comp adjφ).ofNatIsoLeft i).rightAdjointUniq ((adj'.comp adjχ).ofNatIsoLeft i')
  obtain ⟨j⟩ := nonempty_extendScalars_freeModule_iso χ
  let t : Retract (G'.obj (freeModule B))
      (G.obj ((extendScalars φ).rightAdjoint.obj (freeModule C))) :=
    ((adjχ.retractOfLeftInverse z (freeModule B)).map G').trans
      (.ofIso (G'.mapIso ((extendScalars χ).rightAdjoint.mapIso j) ≪≫ ι.symm.app _))
  obtain ⟨κ, _, m, g, h⟩ := exists_sum_comp_map_eq_of_isFlatMap hφ adjφ (G ⋙ H) hP
    (x ≫ H.map t.i)
  refine ⟨κ, inferInstance, m, fun l => G.map (g l) ≫ t.r, ?_⟩
  have h' := congrArg (· ≫ H.map t.r) h
  simp only [Preadditive.sum_comp, Category.assoc, ← H.map_comp, t.retract, H.map_id,
    Category.comp_id] at h'
  rw [← h']
  exact Finset.sum_congr rfl fun l _ => congrArg (m l ≫ ·) (H.map_comp _ _)

end SatakeTheory.MainEquivalence

end
