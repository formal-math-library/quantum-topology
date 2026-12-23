import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DiagonalDualisable
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FieldEdges
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.NeighbourBaseChange
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.ResolvedDiagrams
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.Proofs.AffineFiniteType

/-!
# Points over fields and families of finite type

A point of a prestack locally of finite presentation over a field, of any size, comes from a family
over an algebra of finite type, along a flat map.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry I*, Chapter 2, 1.6-1.7.

## Main results

* `SatakeTheory.MainEquivalence.exists_edge_subalgebra`
* `SatakeTheory.MainEquivalence.exists_family_of_isField`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
open InfinityCat

noncomputable section

namespace SatakeTheory.MainEquivalence

open DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat ReducedPoints

variable {k : Type u} [CommRing k] {Z : Prestack k} {A : CommAlgCat.{u} k}

/-- **Points over ordinary algebras come from subalgebras of finite type.** -/
theorem exists_edge_subalgebra (hZ : PreservesFilteredColimitsOfTruncated 0 Z)
    {z : Z.points _⦋0⦌} (hz : Z.proj.app _ z =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A)) :
    ∃ (S : FGSubalgebra A) (y : Z.points _⦋0⦌) (e : SSet.Edge y z), Z.proj.app _ e.edge =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((cocone A).ι.app S)) := by
  obtain ⟨h, x, hh, he⟩ := exists_isColimitCocone_subCatCocone A
  have : IsFiltered (FGSubalgebra A) := inferInstance
  obtain ⟨v, y, e, hv⟩ := FurtherNotions.LocallyFiniteType.exists_edge_stage Z.property
    (h := h ≫ (animatedAlgebras.truncated 0).ι)
    (fun T _ s => exists_homotopy_const_nerve_of_isFiltered T s)
    ((isWeakEquivalence_fst_iff_pointsAtStart Z _ rfl).2
      ((Ulift.isWeakEquivalence_iff_higherCat _).1 (hZ (FGSubalgebra A) h x hh))) z (by
        rw [he, hz, ι₁_comp_assoc, ι₁_nerveCocone_assoc]
        rfl)
  obtain ⟨S, rfl⟩ := nerveEquiv.symm.surjective v
  refine ⟨AsSmall.down.obj S, y, e, hv.trans ?_⟩
  refine (congrArg (fun H => (homotopyEdge H (nerveEquiv.symm S)).edge) he).trans ?_
  refine congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌)) ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The resolution of a map of ordinary algebras. -/
theorem resolvedPoints_mk₁ [Algebra ℚ k] {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    (resolvedPoints k).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      (algebraEdge (R := resolvedObj k A) (S := resolvedObj k B)
        (resolutionMap ((degreeZeroAlgebras k).map f))).edge := by
  refine congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _)
    (ComposableArrows.ext₁ rfl rfl (Eq.trans ?_
      ((Category.id_comp _).trans (Category.comp_id _)).symm))
  exact Subtype.ext rfl

/-- **Maps of points over ordinary algebras** are maps of points over their resolutions. -/
theorem exists_dgPoints_edge [Algebra ℚ k] {A B : CommAlgCat.{u} k} (f : A ⟶ B)
    {y z : Z.points _⦋0⦌} (e : SSet.Edge y z) (he : Z.proj.app _ e.edge =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :
    ∃ (s t : (dgPoints Z : SSet.{u + 1}) _⦋0⦌) (e' : SSet.Edge s t) (ε : SSet.Edge z t.1.1),
      (dgPoints.algebra Z).app _ e'.edge = (algebraEdge (R := resolvedObj k A)
        (S := resolvedObj k B) (resolutionMap ((degreeZeroAlgebras k).map f))).edge ∧
        Nonempty ε.InvStruct := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Z.points := quasicategory_of_leftFibrations Z.property
  let x : (Δ[1] : SSet.{u + 1}) ⟶ Z.points := SSet.yonedaEquiv.symm e.edge
  let D : (Δ[1] : SSet.{u + 1}) ⟶ nerve (CommAlgCat.{u} k) :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)
  have hx : SSet.yonedaEquiv x = e.edge := Equiv.apply_symm_apply _ _
  have hD : SSet.yonedaEquiv D = ComposableArrows.mk₁ f := Equiv.apply_symm_apply _ _
  obtain ⟨s, hs⟩ := exists_isResolvedLift (D := D) (x := x) (SSet.yonedaEquiv.injective
    ((SSet.yonedaEquiv_comp _ _).trans ((congrArg (Z.proj.app _) hx).trans (he.trans
      ((congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) hD.symm).trans
        (SSet.yonedaEquiv_comp _ _).symm)))))
  let σ := SSet.yonedaEquiv s
  let v : (Δ[1] : SSet.{u + 1}) _⦋0⦌ := (Δ[1] : SSet.{u + 1}).δ 0 (SSet.yonedaEquiv (𝟙 Δ[1]))
  obtain ⟨ε, hε⟩ := hs.areNaturallyEquivalent.exists_edge v
  have hσ : (dgPoints Z : SSet.{u + 1}).δ 0 σ = s.app _ v := (δ_naturality_apply s 0 _).symm
  have hz : x.app _ v = z := (δ_naturality_apply x 0 _).trans
    ((congrArg (Z.points.δ 0) hx).trans e.tgt_eq)
  have hε' : (s ≫ dgPoints.point Z).app _ v = ((dgPoints Z : SSet.{u + 1}).δ 0 σ).1.1 :=
    congrArg (fun t : (dgPoints Z : SSet.{u + 1}) _⦋0⦌ => t.1.1) hσ.symm
  obtain ⟨I⟩ := hε.nonempty_invStruct
  refine ⟨_, _, SSet.Edge.mk' σ, ε.ofEq hz hε', ?_, ⟨I.ofEq rfl⟩⟩
  have h := congrArg SSet.yonedaEquiv hs.1
  exact ((SSet.yonedaEquiv_comp _ _).symm.trans h).trans ((SSet.yonedaEquiv_comp _ _).trans
    ((congrArg ((resolvedPoints k).app _) hD).trans (resolvedPoints_mk₁ f)))

/-- Points over an algebra are maps from its spectrum. -/
theorem exists_map_dgIdentityPoint {B : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {s : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} (hs : (dgPoints.algebra Z).app _ s = algebraVertex B) :
    ∃ σ : Spec ((toAnimated k).app _ (algebraVertex B)) ⟶ Z,
      (dgPointsMap σ).app _ (Spec.dgIdentityPoint (algebraVertex B)) = s := by
  have := animatedAlgebras.quasicategory k
  have e : Z.proj.app _ s.1.1 = (toAnimated k).app _ (algebraVertex B) := hs ▸ s.2
  obtain ⟨u, hu, h⟩ := leftFibrations.exists_map_of_isStronglyInitial Z.property
    (Spec ((toAnimated k).app _ (algebraVertex B))).proj
    (HomInitial.isStronglyInitial_identity _) s.1.1 (e.trans (Spec.proj_identityPoint _).symm)
  refine ⟨ObjectProperty.homMk (Over.homMk u hu), Subtype.ext (Prod.ext h hs.symm)⟩

end SatakeTheory.MainEquivalence

namespace SatakeTheory.MainEquivalence

open DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat ReducedPoints

attribute [local instance] DivisionRing.toRatAlgebra linearModules

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}

/-- The resolution of an algebra of finite type is almost of finite type. -/
theorem isAlmostFiniteType_resolvedObj (A : CommAlgCat.{u} k)
    (hA : Algebra.FiniteType k A) : animatedAlgebras.IsAlmostFiniteType
      ((toAnimated k).app _ (algebraVertex (resolvedObj k A))) := by
  have h : ∀ n, (DGModule.self (resolvedObj k A).1.obj).HasFiniteHomology n :=
    DGModule.hasFiniteHomology_self_of_discrete fun n hn a ha => mem_homogeneousBoundaries.1
      (mem_homogeneousBoundaries_resolvedObj A hn ⟨a, mem_homogeneousCycles.2 ha⟩)
  exact (isAlmostFiniteType_toAnimated_iff _).2 ⟨hA.equiv (AlgEquiv.ofBijective
    (resolvedZeroProj A) (bijective_resolvedZeroProj A)).symm, h⟩

/-- **Points over fields come from families of finite type.** -/
theorem exists_family_of_isField (hZ : PreservesFilteredColimitsOfTruncated 0 Z)
    {K : CommAlgCat.{u} k} (hK : IsField K) {z : Z.points _⦋0⦌} (hz : Z.proj.app _ z =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ K)) :
    ∃ (B L : {R : CommDGAlgCat.{u} k // IsSemifree R}) (κ : B.1 ⟶ L.1)
      (σ : Spec ((toAnimated k).app _ (algebraVertex B)) ⟶ Z)
      (t : (dgPoints Z : SSet.{u + 1}) _⦋0⦌)
      (e : SSet.Edge ((dgPointsMap σ).app _ (Spec.dgIdentityPoint (algebraVertex B))) t)
      (ε : SSet.Edge z t.1.1), (dgPoints.algebra Z).app _ e.edge = (algebraEdge κ).edge ∧
        Nonempty ε.InvStruct ∧ IsFlatMap κ ∧
          animatedAlgebras.IsAlmostFiniteType ((toAnimated k).app _ (algebraVertex B)) ∧
            (∀ n : ℤ, n ≠ 0 → ∀ f : (freeModule B)⟦n⟧ ⟶ freeModule B, f = 0) ∧
              IsField (zeroHomology L.1) ∧
                ∀ n : ℤ, n ≠ 0 → ∀ f : (freeModule L)⟦n⟧ ⟶ freeModule L, f = 0 := by
  obtain ⟨S, y, e, he⟩ := exists_edge_subalgebra hZ hz
  obtain ⟨s, t, e', ε, he', hε⟩ := exists_dgPoints_edge _ e he
  let B := resolvedObj k ((diagram K).obj S)
  have hs : (dgPoints.algebra Z).app _ s = algebraVertex B :=
    ((e'.map (dgPoints.algebra Z)).src_eq.symm.trans (congrArg _ he')).trans (algebraEdge _).src_eq
  obtain ⟨σ, rfl⟩ := exists_map_dgIdentityPoint hs
  refine ⟨B, resolvedObj k K, _, σ, t, e', ε, he', hε, isFlatMap_resolvedObj _
    (LanglandsTheory.flat_of_injective_of_isField _ hK Subtype.val_injective),
      isAlmostFiniteType_resolvedObj _ (finiteType_diagram K S),
        fun _ => hom_shift_freeModule_eq_zero _, ?_, fun _ => hom_shift_freeModule_eq_zero K⟩
  exact (AlgEquiv.ofBijective (resolvedZeroProj K) (bijective_resolvedZeroProj K)).isField hK

end SatakeTheory.MainEquivalence

end
