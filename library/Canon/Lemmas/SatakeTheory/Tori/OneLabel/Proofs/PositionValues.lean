import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.PositionValues
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusGroup
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.DiscreteGrassmannian
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.SimpleCharts

/-!
# The values of a simple sheaf of a torus at its position

For a torus a sheaf on the local Hecke space that is the simple perverse one of a cocharacter at a
rational point of the curve has cohomology in degree zero at all points of that position over
fields.

## Main results

* `SatakeTheory.Tori.not_homologyVanishes_of_hasPositionShape`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits SSet InfinityCat DerivedGeometry
open ClassicalLanglands LanglandsStatement LanglandsTheory

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {x : testScheme (CommAlgCat.of k k) ⟶ X} {l : Λ →+ ℤ}
  {M : (localHeckeSheaves k H X) _⦋0⦌}
  {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The Schubert varieties of a torus are its orbits. -/
theorem orbitClosurePoints_subset (hT : Function.Injective P.torus) :
    pointsOver x (orbitClosurePoints P x l) ⊆ pointsOver x (orbitPoints P x l) := fun b hb => by
  obtain ⟨-, m, hm, hb⟩ := mem_pointsOver_orbitClosurePoints.1 hb
  rw [HopfAlgebra.BorelTorus.DominanceLE,
    HopfAlgebra.BorelTorus.positiveCoroots_eq_empty_of_injective hT, AddSubmonoid.closure_empty,
    AddSubmonoid.mem_bot, sub_eq_zero] at hm
  exact hm ▸ hb

/-- A simple sheaf of a torus has cohomology in degree zero at a point of its position. -/
theorem exists_position_not_valueVanishes (hH : HopfAlgebra.IsReductive k H)
    (hT : Function.Injective P.torus) (hS : IsSimpleOfWeightAt P M hM x l) :
    ∃ y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbeAt (H := H) x)) :
        SSet.{u + 1}) _⦋0⦌, IsSmoothQuasiFiniteChart _ 0 y ∧
      Nonempty ((grassmannianGerbeAt (H := H) x).p.obj (deRhamPointObject _ y) ≅
          CommAlgCat.of k k) ∧
        HasPositionShape (deRhamPointObject _ y).obj.obj P l ∧
        ¬ ValueVanishes _ (fibreRestriction M hM x) y 0 := by
  obtain ⟨d, y, hy, hv⟩ := exists_not_valueVanishes _ hS.2.1
  let Y := grassmannianGerbeAt (H := H) x
  let a : Y.obj := deRhamPointObject _ y
  let R := (Prestack.dgPoints.algebra Y.deRham).app _ y
  have := hy.1.isDomain
  have := hy.1.smooth
  let e : (algebraOf R).1.zeroHomology ≃ₐ[k] Y.p.obj a :=
    (((Ideal.quotientEquivAlgOfEq k (nilradical_eq_zero _)).trans
      (AlgEquiv.quotientBot k _)).symm.trans (reducedPiZeroEquiv R)).trans
      (CommAlgCat.algEquivOfIso (eqToIso
        (((congrArg (fun s : ComposableArrows (CommAlgCat.{u} k) 0 => s.obj 0) y.1.1.2).trans
          (congrArg (fun A => ((animatedAlgebras.reducedPiZero k).app _ A).obj 0) y.2)).symm)))
  have : IsDomain (Y.p.obj a) := e.symm.toMulEquiv.isDomain _
  have : Algebra.FiniteType k (Y.p.obj a) := Algebra.FiniteType.equiv inferInstance e
  have hs := surjective_algebraMap_of_torus hH hT a hy.2
  let i : k ≃ₐ[k] Y.p.obj a := AlgEquiv.ofBijective (Algebra.ofId k _)
    ⟨(algebraMap k (Y.p.obj a)).injective, hs⟩
  have hd : d = 0 := by
    have h := (ringKrullDim_eq_of_ringEquiv (i.trans e.symm).toRingEquiv).trans hy.1.dimension
    rw [ringKrullDim_eq_zero_of_field] at h
    exact_mod_cast h.symm
  subst hd
  obtain ⟨b, hb, ⟨hbk⟩, ⟨f⟩⟩ : ∃ b ∈ pointsOver x (orbitClosurePoints P x l),
      Nonempty (Y.p.obj b ≅ CommAlgCat.of k k) ∧ Nonempty (a ⟶ b) := by
    by_contra! h
    exact hv (hS.2.2.1 0 y hy (fun b hb hk => h b hb hk) _)
  have := Y.isStronglyCocartesian f
  let ia : Y.p.obj a ≅ CommAlgCat.of k k := (CommAlgCat.isoMk i).symm
  have hf : Y.p.map f = ia.hom ≫ hbk.inv := (Iso.inv_comp_eq ia).1 (((Iso.eq_comp_inv hbk).2
    (CommAlgCat.hom_ext (Subsingleton.elim _ (AlgHom.id k k)))).trans (Category.id_comp _))
  have : IsIso (Y.p.map f) := hf ▸ inferInstance
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso Y.p (Y.p.map f) f
  exact ⟨y, hy, ⟨ia⟩, hasPositionShape_of_hom (inv f).hom.hom (hasPosition_iff_shape.1
    (mem_pointsOver_orbitPoints.1 (orbitClosurePoints_subset hT hb)).2).2, hv⟩

/-- It has such a point over a field. -/
theorem exists_fieldPoint_not_homologyVanishes (hH : HopfAlgebra.IsReductive k H)
    (hT : Function.Injective P.torus) (hS : IsSimpleOfWeightAt P M hM x l) :
    ∃ (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (z : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
        SSet.{u + 1}) _⦋0⦌), IsFieldAlgebra S ∧
      (Prestack.dgPoints.algebra _).app _ z = algebraVertex S ∧
      Nonempty ((grassmannianGerbe k H X 0).p.obj (ClassicalPrestack.classicalPointAt z) ≅
        CommAlgCat.of k k) ∧
      RootedGrassmannianPoint.IsAt x (ClassicalPrestack.classicalPointAt z) ∧
      HasPositionShape (ClassicalPrestack.classicalPointAt z).obj P l ∧
      ¬ ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) z).obj i
        ).toDGModule.HomologyVanishes 0 := by
  obtain ⟨z, hz, he, hl, hv⟩ := exists_position_not_valueVanishes hH hT hS
  rw [valueVanishes_fibreRestriction_iff, ValueVanishes, tupleOf_sectionValue] at hv
  have := hz.1.isDomain
  have : Ring.KrullDimLE 0 (algebraOf ((Prestack.dgPoints.algebra _).app _ z)).1.zeroHomology :=
    Ring.krullDimLE_iff.2 hz.1.dimension.le
  have hS := Ring.KrullDimLE.isField_of_isDomain
    (R := (algebraOf ((Prestack.dgPoints.algebra _).app _ z)).1.zeroHomology)
  refine ⟨algebraOf ((Prestack.dgPoints.algebra _).app _ z), (Prestack.dgPointsMap
    (ClassicalPrestack.deRhamMap (grassmannianGerbeAt.inclusion (H := H) x))).app _ z,
    ⟨hS, hz.1.discrete⟩, ?_, he, ?_, hl, hv⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Prestack.dgPointsMap_algebra (ClassicalPrestack.deRhamMap
      (grassmannianGerbeAt.inclusion (H := H) x))) (op ⦋0⦌)) z).trans
      (CoherentNerve.eq_ofNerve_zero _)
  · exact (deRhamPointObject _ z).property

/-- **A simple sheaf of a torus has cohomology in degree zero at the field points of its
position.** -/
theorem not_homologyVanishes_of_hasPositionShape (hH : HopfAlgebra.IsReductive k H)
    (hT : Function.Injective P.torus) (hS : IsSimpleOfWeightAt P M hM x l)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : IsFieldAlgebra R)
    {y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra _).app _ y = algebraVertex R)
    (hx : RootedGrassmannianPoint.IsAt x (ClassicalPrestack.classicalPointAt y))
    (hl : HasPositionShape (ClassicalPrestack.classicalPointAt y).obj P l) :
    ¬ ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
      ).toDGModule.HomologyVanishes 0 := by
  intro hv
  obtain ⟨S, z, hS, hz, ⟨e⟩, hx', hl', hv'⟩ := exists_fieldPoint_not_homologyVanishes hH hT hS
  let _ : Field ((grassmannianGerbe k H X 0).p.obj (ClassicalPrestack.classicalPointAt y)) :=
    (isField_classicalPointAt hR hy).toField
  let Ω := AlgebraicClosure ((grassmannianGerbe k H X 0).p.obj
    (ClassicalPrestack.classicalPointAt y) : Type u)
  refine hv' (forall_homologyVanishes_of_common_label hH M hM hR hS hy hz (𝟙 _) (𝟙 _) Ω
    (IsScalarTower.toAlgHom k _ Ω)
    ((Algebra.ofId k Ω).comp (CommAlgCat.algEquivOfIso e).toAlgHom) (fun p q => ?_) hl hl' hv)
  rw [hx p, hx' q]
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (· ≫ x) ((PuncturedDiscData.testHom_comp _ _).symm.trans
    ((congrArg LanglandsStatement.testHom (CommAlgCat.hom_ext (Subsingleton.elim _ _))).trans
      (PuncturedDiscData.testHom_comp _ _)))

end SatakeTheory.Tori

end
