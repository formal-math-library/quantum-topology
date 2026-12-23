import Canon.LanglandsSatake.ExternalProduct
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.ProductModule
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PushforwardParts

/-!
# External products and the projections onto open and closed parts

An external product carries the projection onto a part of either factor to that onto its preimage.

## Main results

* `LanglandsSatake.externalProduct_map_clopenProjection_app`
* `LanglandsSatake.externalProduct_obj_map_clopenProjection`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

section External

variable [CharZero k] {Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
  [Smooth (X ⨯ Y).hom]

omit [CharZero k] [Smooth X.hom] in
/-- An extension from an open vanishes on the opens missing a set containing it. -/
theorem isZeroOn_extendFromOpen_of_subset {A : X.left.Opens} {S : Set X.left}
    (hA : (A : Set X.left) ⊆ S) (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (V : X.left.Opens) (hV : Disjoint (V : Set X.left) S) :
    IsZeroOn ((extendFromOpen A (differentialOperatorSheaf X)).obj M) V :=
  isZeroOn_extendFromOpen_of_disjoint
    (Opens.ext (Set.disjoint_iff_inter_eq_empty.1 (hV.symm.mono_left hA))) M

omit [CharZero k] [Smooth Y.hom] in
/-- A module vanishes on the opens missing the whole space. -/
theorem isZeroOn_of_disjoint_univ (N : SheafOfModules.{u} (differentialOperatorSheaf Y))
    (V : Y.left.Opens) (hV : Disjoint (V : Set Y.left) Set.univ) : IsZeroOn N V := fun O hO =>
  subsingleton_of_forall_eq (0 : DSections N O) fun _ =>
    dSections_ext_nhds fun _ hz => (Set.disjoint_left.1 hV (hO hz) trivial).elim

omit [Smooth Y.hom] [Smooth X.hom] [Smooth (X ⨯ Y).hom] [CharZero k] in
/-- Vanishing of an external product, on its description by the inverse images. -/
private theorem isZeroOn_externalProduct {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} {V : (X ⨯ Y).left.Opens}
    (h : IsZeroOn ((bidifferentialBimodule (X ⨯ Y)).sheafTensorOnSheaves.obj (externalModuleOfPair
      (transferPullback (prod.fst : X ⨯ Y ⟶ X) M) (transferPullback (prod.snd : X ⨯ Y ⟶ Y) N))) V) :
    IsZeroOn (((externalProduct X Y).obj M).obj N) V :=
  (congrArg (fun L => IsZeroOn L V) (externalProduct_obj_obj X Y M N)).mpr h

/-- **An external product carries the projection onto a part of the first factor to that onto its
preimage.** -/
theorem externalProduct_map_clopenProjection_app
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) (W : X.left.Opens)
    (hW : IsClosed (W : Set X.left)) :
    ((externalProduct X Y).map ((clopenProjection _ hW).app M)).app N =
      (clopenProjection (differentialOperatorSheaf (X ⨯ Y))
        (W := (prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ W)
        (hW.preimage (prod.fst : X ⨯ Y ⟶ X).left.continuous)).app
          (((externalProduct X Y).obj M).obj N) :=
  map_clopenProjection_of_isZeroOn ((externalProduct X Y).flip.obj N) hW
    (hW.preimage (prod.fst : X ⨯ Y ⟶ X).left.continuous) M
    (isZeroOn_externalProduct
      (M := (extendFromOpen W (differentialOperatorSheaf X)).obj M) (N := N)
      (isZeroOn_pairModule _ _ hW isClosed_univ (isZeroOn_extendFromOpen_of_subset subset_rfl M)
        (isZeroOn_of_disjoint_univ N) _ (Set.disjoint_left.2 fun _ hx hx' => hx hx'.1)))
    (isZeroOn_externalProduct (N := N) (M := (extendFromOpen
        ⟨(W : Set X.left)ᶜ, hW.isOpen_compl⟩ (differentialOperatorSheaf X)).obj M)
      (isZeroOn_pairModule _ _ W.isOpen.isClosed_compl isClosed_univ
        (isZeroOn_extendFromOpen_of_subset (A := ⟨(W : Set X.left)ᶜ, hW.isOpen_compl⟩) subset_rfl M)
        (isZeroOn_of_disjoint_univ N)
        _ (Set.disjoint_left.2 fun _ hx hx' => hx'.1 hx)))

/-- **An external product carries the projection onto a part of the second factor to that onto its
preimage.** -/
theorem externalProduct_obj_map_clopenProjection
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) (W : Y.left.Opens)
    (hW : IsClosed (W : Set Y.left)) :
    ((externalProduct X Y).obj M).map ((clopenProjection _ hW).app N) =
      (clopenProjection (differentialOperatorSheaf (X ⨯ Y))
        (W := (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ W)
        (hW.preimage (prod.snd : X ⨯ Y ⟶ Y).left.continuous)).app
          (((externalProduct X Y).obj M).obj N) :=
  map_clopenProjection_of_isZeroOn ((externalProduct X Y).obj M) hW
    (hW.preimage (prod.snd : X ⨯ Y ⟶ Y).left.continuous) N
    (isZeroOn_externalProduct (M := M)
      (N := (extendFromOpen W (differentialOperatorSheaf Y)).obj N)
      (isZeroOn_pairModule _ _ isClosed_univ hW (isZeroOn_of_disjoint_univ M)
        (isZeroOn_extendFromOpen_of_subset subset_rfl N)
        _ (Set.disjoint_left.2 fun _ hx hx' => hx hx'.2)))
    (isZeroOn_externalProduct (M := M) (N := (extendFromOpen
        ⟨(W : Set Y.left)ᶜ, hW.isOpen_compl⟩ (differentialOperatorSheaf Y)).obj N)
      (isZeroOn_pairModule _ _ isClosed_univ W.isOpen.isClosed_compl (isZeroOn_of_disjoint_univ M)
        (isZeroOn_extendFromOpen_of_subset (A := ⟨(W : Set Y.left)ᶜ, hW.isOpen_compl⟩) subset_rfl N)
        _ (Set.disjoint_left.2 fun _ hx hx' => hx'.2 hx)))

end External

end SatakePackage.LanglandsSatake

end
