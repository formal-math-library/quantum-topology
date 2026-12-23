/-
Direct images from a point over a field are summands of those from a point over a larger field.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscretePoints
import Canon.Lemmas.MainEquivalence.FieldPoints.FieldRetracts
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.OrdinaryModules
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.PointImages
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.ResolvedDiagrams
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.RestrictionAdjoint
import Canon.Lemmas.MainEquivalence.FieldPoints.Retracts

/-!
# Points over smaller fields

A complex over a field is a direct summand of the complex that it generates over a larger field.  So
the direct images from a point of a prestack over a field are summands of the direct images from its
points over larger fields.

## Main results

* `SatakeTheory.MainEquivalence.exists_resolved_edge`: edges between points over ordinary algebras
  lift to dg points.
* `SatakeTheory.MainEquivalence.pointImages_le_of_hom`: a localizing subcategory that contains the
  direct images from the larger field contains those from the smaller one.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat Pretriangulated

noncomputable section

namespace SatakeTheory.MainEquivalence

open DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- Over a field the unit of an adjunction that does not kill the algebra has retractions. -/
theorem exists_retraction_of_isField {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : ∀ n : ℤ, n ≠ 0 → ∀ f : (freeModule R)⟦n⟧ ⟶ freeModule R, f = 0)
    (hK : IsField (zeroHomology R.1)) {D : Type*} [Category* D] [HasZeroMorphisms D]
    {F : StableHomotopy (isStableCategory_moduleCategory R) ⥤ D} [F.PreservesZeroMorphisms]
    {G : D ⥤ StableHomotopy (isStableCategory_moduleCategory R)} (adj : F ⊣ G)
    (hF : ∀ n : ℤ, ¬ IsZero (F.obj ((freeModule R)⟦n⟧)))
    (M : StableHomotopy (isStableCategory_moduleCategory R)) :
    ∃ r, adj.unit.app M ≫ r = 𝟙 M := by
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_moduleCategory R)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
      (fun K hK p => moduleCategory_exists_isColimitCocone R K hK p)
  have : LocallySmall.{u} (StableHomotopy (isStableCategory_moduleCategory R)) := by
    refine ⟨fun X Y => ?_⟩
    obtain ⟨P, rfl⟩ := exists_hoObj_eq X
    obtain ⟨Q, rfl⟩ := exists_hoObj_eq Y
    exact small_of_surjective (hoClass_bijective (R := R) (P := P) (Q := Q)).2
  have hc (n : ℤ) : Triangulated.CompactThick.factorsFiniteSums.{u}
      (StableHomotopy (isStableCategory_moduleCategory R)) ((freeModule R)⟦n⟧) := by
    let := hoPreadditive (isStableCategory_moduleCategory R)
    have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
      inferInstanceAs (HasBinaryBiproducts (StableHomotopy (isStableCategory_moduleCategory R)))
    obtain ⟨i⟩ := nonempty_shift_freeModule_iso R n
    exact (Triangulated.CompactThick.factorsFiniteSums.{u} _).prop_of_iso i.symm
      (factorsFiniteSums_shift_unit R n)
  let := hK.toField
  let ρ : zeroHomology R.1 →+* End (freeModule R) := algebraMap _ _
  refine exists_retraction_unit (K := zeroHomology R.1) (ρ := ρ) bijective_smul_id_freeModule hc
    (fun X => isZero_of_forall_hom_eq_zero) (fun a b hab f => ?_) adj hF M
  let i := (shiftFunctorAdd' _ a (-b) (a - b) (sub_eq_add_neg a b).symm).app (freeModule R)
  let j := (shiftFunctorCompIsoId _ b (-b) (add_neg_cancel b)).app (freeModule R)
  refine (shiftFunctor _ (-b)).map_injective ?_
  rw [Functor.map_zero, ← cancel_epi i.hom, ← cancel_mono j.hom, comp_zero, zero_comp]
  exact hR _ (sub_ne_zero.2 hab) _

variable {Y : Prestack k}

/-- **Edges between points over ordinary algebras** lift to dg points over their resolutions. -/
theorem exists_resolved_edge {z z' : DiscretePoint Y.proj} (e : Edge z.pt z'.pt) :
    ∃ (φ : z.R ⟶ z'.R) (v v' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (η : Edge v v'),
      (dgPoints.algebra Y).app _ v = algebraVertex (resolvedObj k z.R) ∧
      (dgPoints.algebra Y).app _ v' = algebraVertex (resolvedObj k z'.R) ∧
      (dgPoints.algebra Y).app _ η.edge = (algebraEdge (R := resolvedObj k z.R)
        (S := resolvedObj k z'.R) (resolutionMap ((degreeZeroAlgebras k).map φ))).edge ∧
      (∃ ε : Edge z.pt v.1.1, Nonempty ε.InvStruct) ∧
        ∃ ε : Edge z'.pt v'.1.1, Nonempty ε.InvStruct := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  let φ := DiscretePoint.hom e
  obtain ⟨e, he, -⟩ := DiscretePoint.exists_edge_over Y.property e
  let D : (Δ[1] : SSet.{u + 1}) ⟶ nerve (CommAlgCat.{u} k) :=
    yonedaEquiv.symm (ComposableArrows.mk₁ φ)
  let x : (Δ[1] : SSet.{u + 1}) ⟶ Y.points := yonedaEquiv.symm e.edge
  have hD : yonedaEquiv D = ComposableArrows.mk₁ φ := Equiv.apply_symm_apply _ _
  have hx' : yonedaEquiv x = e.edge := Equiv.apply_symm_apply _ _
  have hx : x ≫ Y.proj = D ≫ animatedAlgebras.ofAlgebraFunctor k := yonedaEquiv.injective
    ((congrArg (Y.proj.app _) hx').trans (he.trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌)) hD.symm)))
  obtain ⟨s, hs⟩ := exists_isResolvedLift hx
  let c := Edge.mk' (yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))
  have hv {i : (Δ[1] : SSet.{u + 1}) _⦋0⦌} {A : CommAlgCat.{u} k}
      (hi : D.app (op ⦋0⦌) i = nerveEquiv.symm A) :
      (dgPoints.algebra Y).app _ (s.app _ i) = algebraVertex (resolvedObj k A) := by
    have h₁ : (dgPoints.algebra Y).app (op ⦋0⦌) (s.app _ i) =
        (resolvedPoints k).app (op ⦋0⦌) (D.app (op ⦋0⦌) i) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hs.1 (op ⦋0⦌)) i
    rw [h₁, hi]
    exact CoherentNerve.eq_vertexOf_obj _
  have hε {i : Δ[1] _⦋0⦌} {y : Y.points _⦋0⦌} (hi : x.app _ i = y) :
      ∃ ε : Edge y (s.app _ i).1.1, Nonempty ε.InvStruct := by
    subst hi
    obtain ⟨ε, hε⟩ := hs.areNaturallyEquivalent.exists_edge i
    exact ⟨ε, hε.nonempty_invStruct⟩
  refine ⟨φ, _, _, c.map s, hv ?_, hv ?_, ?_, hε ?_, hε ?_⟩
  · exact ((δ_naturality_apply D 1 _).trans (congrArg _ hD)).trans (ComposableArrows.ext₀ rfl)
  · exact ((δ_naturality_apply D 0 _).trans (congrArg _ hD)).trans (ComposableArrows.ext₀ rfl)
  · have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hs.1 (op ⦋1⦌)) c.edge
    have h₃ : (nerveMap (resolvedSemifree k)).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) =
        ComposableArrows.mk₁ (algebraMapHom (R := resolvedObj k z.R)
          (S := resolvedObj k z'.R) (resolutionMap ((degreeZeroAlgebras k).map φ))) := by
      refine ComposableArrows.ext₁ rfl rfl (Eq.trans ?_
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
      exact Subtype.ext rfl
    refine Eq.trans ?_ (congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _) h₃)
    refine Eq.trans ?_ (congrArg ((resolvedPoints k).app _) hD)
    exact h₁
  · exact (δ_naturality_apply x 1 _).trans ((congrArg _ hx').trans e.src_eq)
  · exact (δ_naturality_apply x 0 _).trans ((congrArg _ hx').trans e.tgt_eq)

/-- **A localizing subcategory with the direct images from a point over a larger field** has those
from the point over the smaller field. -/
theorem pointImages_le_of_hom
    {P : ObjectProperty (StableHomotopy (isStableCategory_qcoh Y))} [P.IsLocalizing.{u}]
    {z z' : DiscretePoint Y.proj} (hz : IsField z.R) (hz' : IsField z'.R)
    (m : hoObj z.pt ⟶ hoObj z'.pt) (h : pointImages Y z'.pt ≤ P) : pointImages Y z.pt ≤ P := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  obtain ⟨e, -⟩ := TwoCells.exists_homMk_eq m
  obtain ⟨φ, v, v', η, hv, hv', hη, ⟨ε, hε⟩, ⟨ε', hε'⟩⟩ := exists_resolved_edge e
  intro N hN
  obtain ⟨G, adj, M, ⟨i⟩⟩ := (pointImages_iff ε hε hv).1 hN
  let f : (resolvedObj k z.R).1 ⟶ (resolvedObj k z'.R).1 :=
    resolutionMap ((degreeZeroAlgebras k).map φ)
  have := isLeftAdjoint_extendScalars f
  let a := Adjunction.ofIsLeftAdjoint (extendScalars f)
  obtain ⟨j⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh Y)
    (hD := isStableCategory_moduleCategory _) (areNaturallyEquivalent_pointValue f hv hv' η hη)
  let b := (adj.comp a).ofNatIsoLeft (j ≪≫ eqToIso (StableHomotopy.map_comp _ _)).symm
  have hP : P (G.obj (((extendScalars f) ⋙ (extendScalars f).rightAdjoint).obj M)) :=
    h _ ((pointImages_iff ε' hε' hv').2 ⟨_, b, _, ⟨Iso.refl _⟩⟩)
  have hF (n : ℤ) : ¬ IsZero ((extendScalars f).obj ((freeModule _)⟦n⟧)) := fun h₀ => by
    obtain ⟨l⟩ := nonempty_extendScalars_shift_iso f n
    have := ((resolvedZeroHomologyEquiv z'.R).toMulEquiv.isField hz').nontrivial
    exact zero_ne_one (bijective_smul_id_freeModule.1 ((shiftFunctor _ n).map_injective
      ((h₀.of_iso l.symm).eq_of_src _ _)))
  obtain ⟨r, hr⟩ := exists_retraction_of_isField
    (fun n hn => hom_shift_freeModule_eq_zero z.R hn)
    ((resolvedZeroHomologyEquiv z.R).toMulEquiv.isField hz) a hF M
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh Y) (isCocomplete_qcoh Y)
  have := ObjectProperty.IsLocalizing.isStableUnderRetracts P
  exact P.prop_of_iso i.symm (P.prop_of_retract (Retract.map ⟨_, r, hr⟩ G) hP)

end SatakeTheory.MainEquivalence
