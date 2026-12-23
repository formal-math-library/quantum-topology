import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.VectorSections

/-!
# Values of sections of pullbacks

The value of the pullback of a sheaf along a map `g` at a dg point over `b` is the value of the
sheaf at `b`.  So the values of the sections of the pullback are elements of the value at `b`, and
those of pullbacks of sections are their images along maps of points.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.pullbackValue`: the value of a section of a pullback.
* `SatakeTheory.CoarseFunctor.bijective_pullbackValue`: the sections at an initial point.
* `SatakeTheory.CoarseFunctor.pullbackValue_pullSection`: pullbacks of sections.
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat DerivedGeometry.Prestack
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- An identification of functors whose source is a composite. -/
theorem exists_eqToHom_of_app {A C D : Type*} [Category* A] [Category* C] [Category* D] {F : A ⥤ C}
    {G : C ⥤ D} {L : A ⥤ D} {α : F ⋙ G ⟶ L} {K : A} (h : ∃ h, α.app K = eqToHom h) :
    ∃ h, @Eq (G.obj (F.obj K) ⟶ L.obj K) (α.app K) (eqToHom h) :=
  h

variable {k : Type u} [Field k] [CharZero k] {B Y : Prestack k}

/-- The values of sections along an identification of sheaves. -/
theorem exists_sectionValue_comp {K K' : StableHomotopy (isStableCategory_qcoh Y)} {φ : K ⟶ K'}
    (hφ : ∃ h, φ = eqToHom h) (x : unitObject Y ⟶ K) (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ h : sheafValue K v = sheafValue K' v,
      sectionValue K' v (x ≫ φ) = (eqToHom h).map (sectionValue K v x) := by
  obtain ⟨h, rfl⟩ := hφ
  exact ⟨_, sectionValue_comp_eqToHom h x v⟩

variable (g : Y ⟶ B)
  (K : StableHomotopy (isStableCategory_qcoh B)) {v v₁ : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {b b₁ : (dgPoints B : SSet.{u + 1}) _⦋0⦌} (e : (dgPointsMap g).app (op ⦋0⦌) v = b)
  (e₁ : (dgPointsMap g).app (op ⦋0⦌) v₁ = b₁)

include e in
/-- The value of a pullback at a dg point over `b`. -/
theorem sheafValue_pullback_eq : sheafValue ((hoPull g).obj K) v = sheafValue K b :=
  (sheafValue_pullback g K v).trans (congrArg (sheafValue K) e)

/-- **The value of a section of a pullback** at a dg point over `b`, as an element of the value of
the sheaf at `b`. -/
def pullbackValue : (unitObject Y ⟶ (hoPull g).obj K) →+ (sheafValue K b).module :=
  (eqToHom (sheafValue_pullback_eq g K e)).map.comp (sectionValue _ v)

/-- At a strongly initial point the sections are the elements of the value. -/
theorem bijective_pullbackValue (hv : IsStronglyInitial v) :
    Function.Bijective (pullbackValue g K e) :=
  (bijective_eqToHom_map _).comp (bijective_sectionValue _ hv)

variable {K}

/-- The values are linear over the functions. -/
theorem pullbackValue_comp (a : End (unitObject Y)) (x : unitObject Y ⟶ (hoPull g).obj K) :
    pullbackValue g K e (a ≫ x) =
      (eqToHom (sheafValue_pullback_eq g K e)).ring.hom (functionValue _ v a) •
        pullbackValue g K e x :=
  (congrArg _ (sectionValue_comp _ a x)).trans (RingModule.Hom.map_smul _ _ _)

/-- The values are natural in the dg point. -/
theorem sheafValueMap_pullbackValue (E : SSet.Edge v v₁) (x : unitObject Y ⟶ (hoPull g).obj K) :
    (sheafValueMap K ((E.map (dgPointsMap g)).ofEq e e₁)).map (pullbackValue g K e x) =
      pullbackValue g K e₁ x := by
  subst e e₁
  have h : Arrow.mk (sheafValueMap K (E.map (dgPointsMap g))) =
      Arrow.mk (sheafValueMap ((hoPull g).obj K) E) :=
    congrArg (fun F => Arrow.mk (F.map (HomotopyCategory.homMk E.toTruncated)))
      (sheafPointHomology_pullback g K.as.as).symm
  exact (map_eqToHom_of_arrowMk h (sheafValue_pullback g K v) (sheafValue_pullback g K v₁)
    (sectionValue _ v x)).trans (congrArg _ (sheafValueMap_sectionValue _ E x))

/-- **The values of pullbacks of sections** are the images of the values along maps of points. -/
theorem pullbackValue_pullSection {Y' : Prestack k} {j : Y' ⟶ Y} {g' : Y' ⟶ B} (w : j ≫ g = g')
    {v' : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌} (e' : (dgPointsMap g').app (op ⦋0⦌) v' = b₁)
    (E : SSet.Edge v ((dgPointsMap j).app (op ⦋0⦌) v'))
    (e₁ : (dgPointsMap g).app (op ⦋0⦌) ((dgPointsMap j).app (op ⦋0⦌) v') = b₁)
    (x : unitObject Y ⟶ (hoPull g).obj K) :
    pullbackValue g' K e' (pullSection j x ≫ (hoPullComp w).hom.app K) =
      (sheafValueMap K ((E.map (dgPointsMap g)).ofEq e e₁)).map (pullbackValue g K e x) := by
  obtain ⟨h, hw⟩ := exists_sectionValue_comp (exists_eqToHom_of_app (exists_hoPullComp_app w K))
    (pullSection j x) v'
  refine Eq.trans ?_ (sheafValueMap_pullbackValue g e e₁ E x).symm
  refine (congrArg (eqToHom (sheafValue_pullback_eq g' K e')).map hw).trans ?_
  refine (eqToHom_map_eqToHom_map _ _ (sheafValue_pullback j _ v')
    (sheafValue_pullback_eq g K e₁) _).trans ?_
  exact congrArg (eqToHom (sheafValue_pullback_eq g K e₁)).map (sectionValue_pullSection j v' x)

end SatakeTheory.CoarseFunctor

end
