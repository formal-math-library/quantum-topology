import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.ICN.Dictionary.Proofs.DiagramPoints
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Chart.Proofs.RestrictedFamilies

/-!
# Transports on opens and fibres of classified families of bundles

A transport of the de Rham prestack of a curve restricts to every open, compatibly.  A map from
the bundles on a smooth curve to local systems with a class of paths from its sections to the
torsors of the bundles is a weak equivalence on the fibres over algebras.

## Main definitions

* `LanglandsSpectral.openTransport`: the restricted transport.

## Main results

* `LanglandsSpectral.openTransport_comp`
* `LanglandsSpectral.isWeakEquivalence_fibrePushforward_of_class`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  InfinityCat
open InfinityCat.mappingFibration LanglandsStatement SatakeTheory.RankOne.LanglandsStatement
open InfinityCat.LeftLocalization SSet.ArrowRetraction
open HigherCat (hoMap hoVertex edgeHom)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

section

variable {k : Type u} [Field k] {X U U' : Over (Spec (CommRingCat.of k))}

variable {ρX : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  (hρX : ρX ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _))
  (hρXc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρX =
    pullback.fst (schemeDeRham X).obj.hom (𝟙 _))

variable (i : U ⟶ X) [IsOpenImmersion i.left]

/-- The transport of an open. -/
def openTransport : arrowTriples (schemeDeRham U).obj.hom (𝟙 _) ⟶ (schemeDeRham U).obj.left :=
  (exists_chartTransport i ρX hρX hρXc).choose

/-- It lies over the ends of the arrows. -/
theorem openTransport_hom :
    openTransport hρX hρXc i ≫ (schemeDeRham U).obj.hom =
      arrowTriples.hom (schemeDeRham U).obj.hom (𝟙 _) :=
  (exists_chartTransport i ρX hρX hρXc).choose_spec.1

/-- It is the identity on constant arrows. -/
theorem constTriple_openTransport :
    constTriple (schemeDeRham U).obj.hom (𝟙 _) ≫ openTransport hρX hρXc i =
      pullback.fst (schemeDeRham U).obj.hom (𝟙 _) :=
  (exists_chartTransport i ρX hρX hρXc).choose_spec.2.1

/-- It is the restriction of that of the curve. -/
theorem openTransport_chartDeRhamMap :
    openTransport hρX hρXc i ≫ (chartDeRhamMap i).left =
      arrowTriplesMap (chartDeRhamMap i).left (Over.w (chartDeRhamMap i)) (𝟙 _) ≫
        ρX :=
  (exists_chartTransport i ρX hρX hρXc).choose_spec.2.2

variable (j : U' ⟶ U) [IsOpenImmersion (j ≫ i).left]

/-- **The transports of nested opens are compatible.** -/
theorem openTransport_comp :
    openTransport hρX hρXc (j ≫ i) ≫ (chartDeRhamMap j).left =
      arrowTriplesMap (chartDeRhamMap j).left (Over.w (chartDeRhamMap j)) (𝟙 _) ≫
        openTransport hρX hρXc i := by
  have := mono_chartDeRhamMap i
  rw [← cancel_mono (chartDeRhamMap i).left, Category.assoc, Category.assoc,
    openTransport_chartDeRhamMap, ← Category.assoc _ _ (ρX), arrowTriplesMap_comp]
  refine Eq.trans ?_ ((openTransport_chartDeRhamMap hρX hρXc (j ≫ i)).trans ?_)
  · rw [chartDeRhamMap_comp]
    rfl
  · simp only [chartDeRhamMap_comp]
    rfl

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {U : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom]
  [SmoothOfRelativeDimension 1 U.hom] {BG : Prestack k}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {ρ : arrowTriples (schemeDeRham U).obj.hom (𝟙 _) ⟶ (schemeDeRham U).obj.left}
  {hρ : ρ ≫ (schemeDeRham U).obj.hom = arrowTriples.hom (schemeDeRham U).obj.hom (𝟙 _)}

/-- The map of a vertex of a space of maps over the base. -/
abbrev familyHom {C : Type (u + 1)} [Category.{u} C] {r : C ⥤ CommAlgCat.{u} k}
    {U : Over (Spec (CommRingCat.of k))} {BG : Prestack k} (g : (FamilySpace U BG r) _⦋0⦌) :
    Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems U BG).obj :=
  Over.homMk (mapOverVertex g)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) g.2).trans (lift_fst_assoc _ _ _ |>.trans
      (Category.id_comp _))))

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [IsSeparated U.hom]
    [SmoothOfRelativeDimension 1 U.hom] in
/-- A map over the base with sections in the component of the torsors is classifying. -/
theorem isClassifyingFamily_of_π₀ {C J : Type (u + 1)} [Category.{u} C] [Category.{u} J]
    {r : C ⥤ CommAlgCat.{u} k} {q : J ⥤ CommAlgCat.{u} k}
    {N : Over (animatedAlgebras k : SSet.{u + 1})} {ρ : arrowTriples N.hom (𝟙 _) ⟶ N.left}
    {hρ : ρ ≫ N.hom = arrowTriples.hom N.hom (𝟙 _)}
    {u' : Over.mk (nerveMap q ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ N}
    {Φ : C × J ⥤ LocallyTrivialTorsor k H}
    (hΦ : Φ ⋙ LocallyTrivialTorsor.forget k H = familyValues r q)
    (f : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      mappingFibration N BG.obj)
    (h : SSet.π₀.mk ((familySections r q BG.obj ρ hρ u').app (op ⦋0⦌)
        (vertexOfMap f.left (Over.w f))) = SSet.π₀.mk (TorsorValues.point ψ Φ hΦ)) :
    IsClassifyingFamily r q ψ ρ hρ u' Φ f := by
  refine (isClassifyingFamily_iff_π₀ (r := r) (q := q) hΦ).mpr ?_
  let P' := mapOver.precomp (nerveProdIso C J).inv
    ((congrArg ((nerveProdIso C J).inv ≫ ·)
      (nerveProdIso_tensorArrows_target r q).symm).trans (Iso.inv_hom_id_assoc _ _)) BG.obj.hom
  have hP : ∀ x, P'.app (op ⦋0⦌) ((mapOver.precomp (nerveProdIso C J).hom
      (nerveProdIso_tensorArrows_target r q) BG.obj.hom).app (op ⦋0⦌) x) = x := fun x =>
    Subtype.ext ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ x.1) ((comp_whiskerRight _ _ _).symm.trans
        ((congrArg (· ▷ _) (Iso.inv_hom_id _)).trans (id_whiskerRight _ _)))).trans
          (Category.id_comp _)))
  have key := congrArg (SSet.mapπ₀ P') h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at key
  refine ((congrArg SSet.π₀.mk (hP _)).symm.trans key).trans (congrArg SSet.π₀.mk ?_)
  refine Subtype.ext ?_
  change (_ ▷ _) ≫ fst _ _ ≫ nerveMap Φ ≫ ψ.left = fst _ _ ≫ torsorPoints ψ Φ
  rw [whiskerRight_fst_assoc, torsorPoints]

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [IsSeparated U.hom]
    [SmoothOfRelativeDimension 1 U.hom] in
/-- A class of paths from the sections to the torsors makes a map classifying. -/
theorem isClassifyingFamily_of_class {C : Type (u + 1)} [Category.{u} C]
    {r : C ⥤ CommAlgCat.{u} k} {Φ : C × ReductionPoint U ⥤ LocallyTrivialTorsor k H}
    (hΦ : Φ ⋙ LocallyTrivialTorsor.forget k H = familyValues r (ReductionPoint.forget U))
    (g : (FamilySpace U BG r) _⦋0⦌)
    (d : hoVertex ((sectionsAt U BG r ρ hρ).app _ g) ⟶ hoVertex (TorsorValues.point ψ Φ hΦ)) :
    IsClassifyingFamily r (ReductionPoint.forget U) ψ ρ hρ (LanglandsStatement.classicalPointsMap U)
      Φ
      (familyHom g) := by
  have := animatedAlgebras.quasicategory k
  exact isClassifyingFamily_of_π₀ hΦ (familyHom g)
    ((congrArg (fun v => SSet.π₀.mk ((sectionsAt U BG r ρ hρ).app (op ⦋0⦌) v))
      (vertexOfMap_mapOverVertex g (Over.w (familyHom g)))).trans
        (π₀_mk_eq_iff_nonempty_hom.2 ⟨d⟩))

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] in
/-- The bundles over an algebra, among all bundles. -/
theorem isEquivalence_fibreInclusion (R : CommAlgCat.{u} k)
    (hx : (Functor.Fiber.fiberInclusion ⋙
        (⊤ : ObjectProperty (LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k))))).ι) ⋙
      bundleAlgebras U H =
      (Functor.const ((propertyAlgebras
        (⊤ : ObjectProperty (LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))))).Fiber
          R)).obj R) :
    (Functor.Fiber.inducedFunctor hx).IsEquivalence := by
  let P : ObjectProperty (LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))) := ⊤
  let Φ := Functor.Fiber.inducedFunctor hx
  have : Φ.EssSurj := ⟨fun A => by
    let a : (propertyAlgebras P).Fiber R := ⟨⟨A.1, trivial⟩, A.2⟩
    exact ⟨a, ⟨eqToIso (Subtype.ext rfl)⟩⟩⟩
  have : Φ.Faithful := ⟨fun {a b} f g e => Functor.Fiber.hom_ext (ObjectProperty.hom_ext _
    (congrArg (fun z : Φ.obj a ⟶ Φ.obj b => Functor.Fiber.fiberInclusion.map z) e))⟩
  have : Φ.Full := ⟨fun {a b} f => by
    let φ : a.1 ⟶ b.1 := ObjectProperty.homMk f.1
    have := f.2
    have hφ : (propertyAlgebras P).IsHomLift (𝟙 R) φ := IsHomLift.of_fac' _ _ _ a.2 b.2
      (IsHomLift.fac' (bundleAlgebras U H) (𝟙 R) f.1 :)
    exact ⟨⟨φ, hφ⟩, Subtype.ext rfl⟩⟩
  exact { }

/-- **A classified family of all bundles is a weak equivalence on fibres.** -/
theorem isWeakEquivalence_fibrePushforward_of_class
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (hρc : constTriple (schemeDeRham U).obj.hom (𝟙 _) ≫ ρ =
      pullback.fst (schemeDeRham U).obj.hom (𝟙 _))
    (g : (FamilySpace U BG (bundleAlgebras U H)) _⦋0⦌)
    (d : hoVertex ((sectionsAt U BG (bundleAlgebras U H) ρ hρ).app _ g) ⟶
      hoVertex (TorsorValues.point ψ (connectionTorsors k H U) connectionTorsors_forget))
    (c : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (mapOver.fibrePushforward
      (P := Over.mk (nerveMap (bundleAlgebras U H))) (familyHom g).left (Over.w (familyHom g))
      (rfl : (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) c = _)) := by
  have := animatedAlgebras.quasicategory k
  have := SmoothOfRelativeDimension.smooth 1 U.hom
  refine isWeakEquivalence_fibrePushforward_of_fibreFamily (fun R => ?_) c
  have hx : (Functor.Fiber.fiberInclusion ⋙
      (⊤ : ObjectProperty (LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k))))).ι) ⋙
      bundleAlgebras U H = (Functor.const ((propertyAlgebras _).Fiber R)).obj R :=
    Functor.Fiber.fiberInclusion_comp_eq_const
  have h := (isClassifyingFamily_of_class connectionTorsors_forget g d).isWeakEquivalence_familyAt
    (hΦ := connectionTorsors_forget) (R := R)
      (x := Functor.Fiber.fiberInclusion (p := propertyAlgebras
        (⊤ : ObjectProperty (LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k))))))
          (S := R) ⋙ ObjectProperty.ι _) (hx := hx) (isEquivalence_toAnimated k)
    (fun _ => inferInstance) (schemeDeRham U).property hρc
    (fun _ => isLocalAlong_classicalPointsMap U (leftFibrations_hom BG.property)) hψ
    (isEquivalence_curried_connectionTorsors
      (⊤ : ObjectProperty (LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k))))) R
      fun _ _ => trivial)
  have := isEquivalence_fibreInclusion R hx
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.isWeakEquivalence_nerveMap_of_isEquivalence (Functor.Fiber.inducedFunctor hx))
    ((congrArg HigherCat.IsWeakEquivalence (?_ : _ = familyAt (bundleAlgebras U H) R
      (Functor.Fiber.fiberInclusion ⋙ ObjectProperty.ι _) hx (familyHom g))).mpr h)
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc]
  refine (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (Eq.trans ?_
    (pullback.lift_fst _ _ _).symm)
  rfl

end SatakeTheory.RankOne.LanglandsSpectral

end
