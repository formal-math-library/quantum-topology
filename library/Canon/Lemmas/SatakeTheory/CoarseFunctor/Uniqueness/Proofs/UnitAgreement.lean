import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ShiftAgreement
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ShiftedMaps

/-!
# Maps of constant colours on the tuples of points

Colours over the point are coproducts of shifts of the unit.  On the tuples of points of a smooth
proper scheme let a map between the pullbacks of two such colours be bijective on the maps from each
shift of the unit, up to isomorphisms on the tuples that may depend on the shift.  Then it is
invertible: this is seen on the homology of its tensor products with D-modules, where each degree
sees the maps from one shift only.

## Main results

* `SatakeTheory.CoarseFunctor.isIso_of_agrees_on_units`
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory SSet InfinityCat InfinityCat.Operators
  AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral LanglandsSpectral.RankOne CategoryTheory.Triangulated
open AlgebraicGeometry.BeilinsonDrinfeld (power property_power_hom)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh
  hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh pretriangulated_hoQCoh
  preadditiveColours hasShiftColours hasZeroObjectColours additiveShiftColours
  pretriangulatedColours commShiftLeftColours commShiftRightColours isTriangulatedRightColours
  commShiftPullback isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours
  preservesCoproducts_tensorRight Tori.preservesCoproducts_tensorLeft
  Tori.preservesCoproducts_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **Maps of constant colours on the tuples of points** that are bijective on the maps from each
shift of the unit, up to automorphisms that may depend on the shift, are invertible. -/
theorem isIso_of_agrees_on_units (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [IsProper X.hom] (J : Type u) [Finite J] (x : point k ⟶ tuplesDeRham X J)
    {c c' : ColoursQCoh hm (point k)}
    (τ : (pullbackColourMap hm (toPoint (tuplesDeRham X J))).obj c ⟶
      (pullbackColourMap hm (toPoint (tuplesDeRham X J))).obj c')
    (h : ∀ i : ℤ, ∃ (d d' : ColoursQCoh hm (point k))
      (m : (pullbackColourMap hm (toPoint (tuplesDeRham X J))).obj d ≅
        (pullbackColourMap hm (toPoint (tuplesDeRham X J))).obj c)
      (m' : (pullbackColourMap hm (toPoint (tuplesDeRham X J))).obj d' ≅
        (pullbackColourMap hm (toPoint (tuplesDeRham X J))).obj c')
      (e : ((𝟙_ (ColoursQCoh hm (point k)))⟦i⟧ ⟶ d) ≃ ((𝟙_ (ColoursQCoh hm (point k)))⟦i⟧ ⟶ d')),
      ∀ s, (pullbackColourMap hm (toPoint (tuplesDeRham X J))).map s ≫ m.hom ≫ τ =
        (pullbackColourMap hm (toPoint (tuplesDeRham X J))).map (e s) ≫ m'.hom) : IsIso τ := by
  have := property_power_hom (X := X) @IsProper inferInstance J
  have : MorphismProperty.IsMultiplicative @Smooth := { id_mem := fun _ => inferInstance }
  have := property_power_hom (X := X) @Smooth inferInstance J
  obtain ⟨_, H, ι, S, _, hH, hc, hgen, hS⟩ :=
    exists_homology_of_smooth hm (power X J) (isPointwiseEquivalence_tuplesToPower X J)
  let P := pullbackColourMap hm (toPoint (tuplesDeRham X J))
  have : P.Faithful := by
    obtain ⟨e, -, -⟩ := exists_colourPullback_id (toPoint_ext (x ≫ toPoint _) (𝟙 (point k)))
    exact Functor.Faithful.of_comp_iso e
  -- structure sheaf of the point
  obtain ⟨O, hO, _, ⟨ρ, hρ⟩, hOc, hOgen, hOsh⟩ := exists_scalars_structureSheaf_point hm
  let E := hoToColours hm (point k)
  have : E.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hm (point k))
  let : E.CommShift ℤ := (chosenColours hm (point k)).commShift
  obtain ⟨e⟩ : Nonempty (E.obj O ≅ 𝟙_ _) := hO ▸ nonempty_objColour_iso_unit
    (C := qcohMonoidal hm (point k)) ((isUnitVertex_structureSheaf (point k)).isUnitObject
      (isSymmetricMonoidal_qcohProj hm (point k)))
  have : HasCoproducts.{u} (hoFunctor.obj (underlyingSSet (qcohMonoidal hm (point k)))) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_qcoh (point k))
  let σ (i : ℤ) : E.obj (O⟦i⟧) ≅ (𝟙_ _)⟦i⟧ := (E.commShiftIso i).app O ≪≫
    (shiftFunctor _ i).mapIso e
  have : E.Additive := Functor.additive_of_preserves_binary_products _
  let Q := E ⋙ P
  have : P.Additive := inferInstance
  have : Q.Additive := inferInstanceAs (E ⋙ P).Additive
  have hQ (N : ColoursQCoh hm (tuplesDeRham X J)) (l : ℤ) :
      Nonempty (N ⊗ Q.obj (O⟦l⟧) ≅ N⟦l⟧) :=
    ⟨(tensorLeft N).mapIso (P.mapIso (σ l) ≪≫ (P.commShiftIso l).app _ ≪≫
      (shiftFunctor _ l).mapIso (Functor.Monoidal.εIso P).symm) ≪≫
        ((tensorLeft N).commShiftIso l).app _ ≪≫ (shiftFunctor _ l).mapIso (ρ_ N)⟩
  have hz := NatTrans.isIso_app_of_compact_generators ((tensoringRight _).map τ) S hc hgen
    (fun j n => hH _ fun m => ?_) (𝟙_ _)
  · exact (NatIso.isIso_map_iff (leftUnitorNatIso _) τ).1 hz
  -- one degree
  obtain ⟨d, d', a, a', b, hb⟩ := h (-m - n)
  let i := -m - n
  let α := E.objObjPreimageIso d
  let α' := E.objObjPreimageIso d'
  let A := P.mapIso α ≪≫ a
  let A' := P.mapIso α' ≪≫ a'
  let φ : Q.obj (E.objPreimage d) ⟶ Q.obj (E.objPreimage d') := A.hom ≫ τ ≫ A'.inv
  have hE := Functor.FullyFaithful.ofFullyFaithful E
  let b' : (O⟦i⟧ ⟶ E.objPreimage d) ≃ (O⟦i⟧ ⟶ E.objPreimage d') := hE.homEquiv.trans
    (((σ i).homCongr α).trans (b.trans (((σ i).homCongr α').symm.trans hE.homEquiv.symm)))
  have hφ (s) : Q.map s ≫ φ = Q.map (b' s) := by
    let t := (σ i).inv ≫ E.map s ≫ α.hom
    have ht : E.map s ≫ α.hom = (σ i).hom ≫ t := by simp [t]
    have hb' : E.map (b' s) = (σ i).hom ≫ b t ≫ α'.inv := by
      simp [b', t, Functor.FullyFaithful.homEquiv]
    change P.map (E.map s) ≫ (P.map α.hom ≫ a.hom) ≫ τ ≫ a'.inv ≫ P.map α'.inv =
      P.map (E.map (b' s))
    rw [hb', Category.assoc, ← P.map_comp_assoc, ht, P.map_comp, Category.assoc,
      reassoc_of% (hb t), Iso.hom_inv_id_assoc, P.map_comp, P.map_comp]
  let F := tensorLeft ((S j)⟦n⟧) ⋙ H m
  have : IsIso (F.map φ) := isIso_map_of_shifts hρ hOc hOgen hOsh (Q := Q) (fun l hl => by
    obtain ⟨r⟩ := hQ ((S j)⟦n⟧) l
    exact (hS j m (n + l) (by lia)).of_iso
      ((H m).mapIso (r ≪≫ ((shiftFunctorAdd _ n l).app (S j)).symm))) b' hφ
  have e : F.map τ = F.map A.inv ≫ F.map φ ≫ F.map A'.hom := by
    simp only [φ, ← F.map_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id]
  change IsIso (F.map τ)
  rw [e]
  infer_instance

end SatakeTheory.CoarseFunctor

end
