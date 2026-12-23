/-
The points of the stack of local systems over ordinary algebras, on two charts.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.SystemEquivalence
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.SystemClasses
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.SystemFamilies

/-!
# Two-chart systems as points of the stack of local systems

Over ordinary algebras the points of the stack of local systems on a curve are the families of
torsors with connection on two charts: each family gives a point, strictly over its algebra.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_functor_comp_eq`: functors to the points of a prestack
  that lie over the algebras up to isomorphism.
* `SatakeTheory.MainEquivalence.exists_chartSystemMap`: the map from families to points.
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry Simplicial Opposite ClassicalLanglands LanglandsStatement
open DerivedGeometry InfinityCat SSet LanglandsSpectral

/-- A functor to the points of a prestack which lies over a functor to algebras up to isomorphism
is isomorphic to one which lies over it. -/
theorem DerivedGeometry.ClassicalPrestack.exists_functor_comp_eq {k : Type u} [Field k]
    (P : ClassicalPrestack k) {J : Type*} [Category* J] (F : J ⥤ P.obj) {G : J ⥤ CommAlgCat.{u} k}
    (i : F ⋙ P.p ≅ G) : ∃ F' : J ⥤ P.obj, F' ⋙ P.p = G ∧ Nonempty (F ≅ F') := by
  choose b f hf using fun j => P.exists_lift (F.obj j) (i.hom.app j)
  have h (j : J) : IsIso (f j) := by
    have := P.isStronglyCocartesian (f j)
    have : IsIso (P.p.map (f j)) := by
      rw [IsHomLift.fac' P.p (i.hom.app j) (f j)]
      infer_instance
    exact Functor.IsStronglyCocartesian.isIso_of_base_isIso P.p (P.p.map (f j)) (f j)
  have h1 (j : J) : P.p.obj (b j) = G.obj j := IsHomLift.codomain_eq P.p (i.hom.app j) (f j)
  refine ⟨F.copyObj b fun j => asIso (f j), Functor.ext_of_iso
    (Functor.isoWhiskerRight (F.isoCopyObj b fun j => asIso (f j)).symm P.p ≪≫ i) h1 fun j => ?_,
    ⟨F.isoCopyObj b _⟩⟩
  exact (congrArg (· ≫ i.hom.app j) (P.p.map_inv (f j))).trans ((IsIso.inv_comp_eq _).2
    ((IsHomLift.fac P.p (i.hom.app j) (f j)).trans (Category.id_comp _)))

/-- The classes of the restriction of a map out of a nerve. -/
theorem InfinityCat.nerveClasses_comp {I J : Type v} [Category.{w} I] [Category.{w} J] (F : I ⥤ J)
    {X : SSet.{max v w}} (φ : nerve J ⟶ X) :
    nerveClasses (nerveMap F ≫ φ) = F ⋙ nerveClasses φ :=
  Functor.hext (fun _ => congrArg Truncated.HomotopyCategory.mk
      (congrArg (φ.app _) (ComposableArrows.ext₀ rfl))) fun _ _ f =>
    homMk_map_heq φ ((nerve.edgeMk f).map (nerveMap F)) (F.map f)
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}

/-- **The points of the stack of local systems over ordinary algebras** are the families of torsors
with connection on two charts. -/
theorem exists_chartSystemMap [Algebra.FinitePresentation k H]
    {η : classifyingPoints k H ⟶ BG.obj} {φ : SystemMap H X BG} (hφ : IsSystemMap η φ)
    {C : Picard.TwoChartCover X.hom} {F : C.toTwoChartCurve.CoordinateFields} (hF : F.IsDual) :
    ∃ Φ : Over.mk (nerveMap (TwoChartSystem.algebra H F) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
        (localSystems X BG).obj,
      (nerveClasses Φ.left).Full ∧ (nerveClasses Φ.left).Faithful ∧
        (∀ (y : (localSystems X BG).points _⦋0⦌) (A : CommAlgCat.{u} k),
          (localSystems X BG).proj.app _ y =
            (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A) →
          ∃ (N : TwoChartSystem H F) (e : Edge (Φ.left.app _ (ComposableArrows.mk₀ N)) y),
            IsInvertibleEdge e) ∧
        ∀ (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
          {T : BunG.TwoChartTorsor H C.toTwoChartCurve A.toBunPoint.algebra} {D : T.Connection F},
          A.IsGivenBy D → ∃ e : Edge (φ.left.app (op ⦋0⦌) (nerveEquiv.symm ⟨A, trivial⟩))
            (Φ.left.app _ (ComposableArrows.mk₀ ⟨⟨A.toBunPoint.algebra, T⟩, D⟩)),
              IsInvertibleEdge e := by
  obtain ⟨Θ, hΘ, ⟨i⟩, hA⟩ := TwoChartSystem.exists_isEquivalence (H := H) (X := X) hF
  obtain ⟨T, hT, ⟨j⟩⟩ : ∃ T : TwoChartSystem H F ⥤ (⊤ : ObjectProperty
      (LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))).FullSubcategory,
      T ⋙ propertyAlgebras ⊤ = TwoChartSystem.algebra H F ∧
        Nonempty (Θ ⋙ (ObjectProperty.topEquivalence _).inverse ≅ T) :=
    (systemPoints H X).exists_functor_comp_eq _ i
  have : T.IsEquivalence := Functor.isEquivalence_of_iso j
  have h1 := nerveClasses_comp T φ.left
  have h2 : φ.left ≫ (localSystems X BG).obj.hom =
      nerveMap (propertyAlgebras ⊤) ≫ animatedAlgebras.ofAlgebraFunctor k := Over.w φ
  have h3 : (nerveMap T ≫ φ.left) ≫ (localSystems X BG).obj.hom =
      nerveMap (TwoChartSystem.algebra H F) ≫ animatedAlgebras.ofAlgebraFunctor k := by
    rw [Category.assoc, h2, ← hT]
    rfl
  have := hφ.full_nerveClasses
  have := hφ.faithful_nerveClasses
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations (localSystems X BG).property
  refine ⟨Over.homMk (nerveMap T ≫ φ.left) h3, h1 ▸ inferInstanceAs (T ⋙ nerveClasses φ.left).Full,
    h1 ▸ inferInstanceAs (T ⋙ nerveClasses φ.left).Faithful, fun y A h => ?_,
    fun A Q D h => ?_⟩
  · obtain ⟨M, e, -, he⟩ := hφ.exists_isInvertibleEdge h
    have := (isInvertibleEdge_iff_isIso_class e).1 he
    exact ⟨T.objPreimage ⟨M, trivial⟩, exists_isInvertibleEdge_of_iso
      (eqToIso (congr($(h1).obj _)) ≪≫ (nerveClasses φ.left).mapIso (T.objObjPreimageIso _) ≪≫
        (asIso (Truncated.HomotopyCategory.homMk e.toTruncated)).symm)⟩
  · obtain ⟨e⟩ := hA A h
    exact exists_isInvertibleEdge_of_iso ((nerveClasses φ.left).mapIso
      ((ObjectProperty.topEquivalence _).inverse.mapIso e.symm ≪≫ j.app _) ≪≫
        eqToIso (congr($(h1).obj _)).symm)

end SatakeTheory.MainEquivalence
