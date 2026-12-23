import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ConstantSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.TensoredSquares

/-!
# Exterior products with constant sheaves

Let a functor commute with exterior products with a sheaf, in any way.  Then it keeps universal
arrows to constant sheaves on the tuples of points of a smooth proper scheme.

## Main results

* `SatakeTheory.CoarseFunctor.isUniversalArrowTo_constant_comp`
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours hasShiftColours

variable {k : Type u} [Field k] [CharZero k]

/-- **Constant sheaves and tensor products**: base change. -/
theorem nonempty_constant_tensor_iso {T Q B : Prestack k} (q : Q ⟶ T) (b : Q ⟶ B)
    (x : sheafColours B) : Nonempty (colourPullback (toPoint T) ⋙
      colourPullback q ⋙ tensorRight ((colourPullback b).obj x) ≅
        (colourPullback (toPoint B) ⋙ tensorRight x) ⋙ colourPullback b) := by
  obtain ⟨e, -, -⟩ := exists_colourPullback_square (toPoint_ext (q ≫ toPoint T) (b ≫ toPoint B))
  exact ⟨tensoredSquareIso e x⟩

variable {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [IsProper X.hom] {J : Type u}
  [Finite J] {Q B : Prestack k} {q : Q ⟶ tuplesDeRham X J} {b : Q ⟶ B}
  (sq : IsPullback q.hom.left b.hom.left (toPoint (tuplesDeRham X J)).hom.left
    (toPoint B).hom.left) (x : sheafColours B) [LocallySmall.{u} (sheafColours B)]

include sq

/-- **Functors that commute with exterior products keep universal arrows** to constant sheaves on
the tuples of points. -/
theorem isUniversalArrowTo_constant_comp {C D : Type*} [Category* C] [Category* D]
    {A : D ⥤ sheafColours Q} {p : C ⥤ D} {a : C ⥤ sheafColours B}
    (α : p ⋙ A ≅ a ⋙ colourPullback b) {F : sheafColours (tuplesDeRham X J) ⥤ D}
    {L : sheafColours (point k) ⥤ C} (ν : colourPullback (toPoint (tuplesDeRham X J)) ⋙ F ≅ L ⋙ p)
    (u : F ⋙ A ≅ colourPullback q ⋙ tensorRight ((colourPullback b).obj x))
    (g : L ⋙ a ≅ colourPullback (toPoint B) ⋙ tensorRight x) {N : sheafColours (tuplesDeRham X J)}
    {H : sheafColours (point k)} {h : N ⟶ (colourPullback (toPoint (tuplesDeRham X J))).obj H}
    (hh : (colourPullback (toPoint (tuplesDeRham X J))).IsUniversalArrowTo h) :
    (colourPullback b).IsUniversalArrowTo
      (A.map (F.map h ≫ ν.hom.app H) ≫ α.hom.app (L.obj H)) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨e, -, he⟩ := exists_colourPullback_square
    (toPoint_ext (q ≫ toPoint (tuplesDeRham X J)) (b ≫ toPoint B))
  have hp := isUniversallyLeftAdjointable_toPoint_tuplesDeRham X
    isUniversallyLeftAdjointable_projectiveLine J
  have : (colourPullback (toPoint (tuplesDeRham X J))).IsRightAdjoint :=
    isRightAdjoint_colourPullback hm hp
  have : (colourPullback (toPoint B) ⋙ tensorRight x).IsLeftAdjoint :=
    isLeftAdjoint_pullback_tensorRight (hm := hm) (toPoint B) x
  let S (i : ℤ) : ColoursQCoh hm (point k) := (𝟙_ _)⟦i⟧
  refine isUniversalArrowTo_map_comp_of_square e x (fun hh' => isUniversalArrowTo_pullback_tensor hp
    (tuplesDeRham X J).property sq (fun A => ⟨_, he A⟩) hh' x)
    (S := S) (fun i => ?_) (fun z hz => isIso_of_agrees_on_unitShifts X J z hz) α ν u g hh
  obtain ⟨j⟩ := nonempty_unit_shift_tensor_iso (hm := hm) (Y := point k) i
  exact ⟨_, ⟨j⟩, ⟨β_ _ _ ≪≫ j⟩⟩

end SatakeTheory.CoarseFunctor

end
