import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.QuasiIso
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.DerivedCofree

/-!
# Forgetting the coaction on complexes of comodules has an exact right adjoint

Restriction of complexes of comodules along the counit of `H` forgets the coaction.  It is left
adjoint to the cofree complex, and both functors keep quasi-isomorphisms.

## Main definitions and results

* `DerivedGeometry.ComoduleTuple.pointQuasiIsos k H`: the quasi-isomorphisms of complexes;
* `DerivedGeometry.ComoduleTuple.restrictPoint h`: restriction of complexes;
* `DerivedGeometry.ComoduleTuple.exists_rightAdjoint_restrictPoint_counit`: the adjunction.
-/

universe u

open CategoryTheory Limits InfinityCat
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.RankOne.Comod

open _root_.Comod

variable (k : Type u) [Field k]

/-- Over the ground field as coalgebra the coaction is `v ↦ v ⊗ 1`. -/
theorem coact_ground (M : Comod.{u, u, u} k k) (v : M) : M.coact v = v ⊗ₜ[k] (1 : k) := by
  have h := M.counit_apply v
  rwa [show (Coalgebra.counit : k →ₗ[k] k) = LinearMap.id from rfl, LinearMap.lTensor_id,
    LinearMap.id_apply] at h

instance : (Comod.forget k k).Full where
  map_surjective {M N} g := ⟨ofHom g.hom (LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply]
    refine (coact_ground k N _).trans ?_
    rw [coact_ground k M v]
    rfl), rfl⟩

instance : (Comod.forget k k).EssSurj where
  mem_essImage V := ⟨
    { carrier := V
      coact := (TensorProduct.mk k V k).flip 1
      coassoc := by ext v; simp
      counit := by ext v; simp }, ⟨Iso.refl _⟩⟩

instance : (Comod.forget k k).IsEquivalence where

end SatakeTheory.RankOne.Comod

namespace SatakeTheory.RankOne.DerivedGeometry.ComoduleTuple

open _root_.DerivedGeometry.ComoduleTuple

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [Bialgebra k H]

/-- The quasi-isomorphisms of complexes of comodules, over the point. -/
abbrev pointQuasiIsos : MorphismProperty (Point k H) :=
  (HomologicalComplex.quasiIso (Comod.{u, u, u} k H) (ComplexShape.up ℤ)).inverseImage
    (toCochainFunctor k H)

variable {k H} {H' : Type u} [CommRing H'] [Bialgebra k H']

/-- Restriction of complexes along a map of bialgebras, over the point. -/
def restrictPoint (h : H →ₐc[k] H') : Point k H ⥤ Point k H' where
  obj X := ⟨(restrict h).obj X.1, X.2⟩
  map {X Y} f := ⟨(restrict h).map f.1,
    haveI := f.2
    IsHomLift.of_fac' (toFinPtd k H') _ _ X.2 Y.2
      (IsHomLift.fac' (toFinPtd k H) (𝟙 (FinPtd.of 1)) f.1)⟩
  map_id X := Subtype.ext ((restrict h).map_id X.1)
  map_comp f g := Subtype.ext ((restrict h).map_comp f.1 g.1)

/-- Restriction keeps quasi-isomorphisms. -/
theorem pointQuasiIsos_restrictPoint_map (h : H →ₐc[k] H') {X Y : Point k H} (f : X ⟶ Y)
    (hf : pointQuasiIsos k H f) : pointQuasiIsos k H' ((restrictPoint h).map f) :=
  (isQuasiIso_iff_quasiIso _).1 ((isQuasiIso_iff_quasiIso f).2 hf :)

/-- Restricted along the counit, a complex has the same underlying cochain complex of vector
spaces. -/
def restrictPointForgetIso :
    restrictPoint (Bialgebra.counitBialgHom k H) ⋙ toCochainFunctor k k ⋙
        (Comod.forget k k).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      toCochainFunctor k H ⋙ (Comod.forget k H).mapHomologicalComplex (ComplexShape.up ℤ) :=
  NatIso.ofComponents
    (fun X => HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) fun i j hij => by
      obtain rfl : i + 1 = j := hij
      exact ModuleCat.hom_ext (LinearMap.ext fun u => Subtype.ext
        (((complexOf X).toCochainVal_d i u).trans ((complexOf
          ((restrictPoint (Bialgebra.counitBialgHom k H)).obj X)).toCochainVal_d i u).symm)))
    fun _ => HomologicalComplex.hom_ext _ _ fun _ => rfl

/-- A functor that is a left adjoint up to equivalences of source and target has a right adjoint,
which is the given one up to these equivalences. -/
theorem exists_rightAdjoint_of_isEquivalence {P Q A B M : Type*} [Category* P] [Category* Q]
    [Category* A] [Category* B] [Category* M] {F : P ⥤ Q} {T : P ⥤ A} {S : Q ⥤ M} {U : M ⥤ B}
    {L : A ⥤ B} [T.IsEquivalence] [S.IsEquivalence] [U.IsEquivalence] (e : F ⋙ S ⋙ U ≅ T ⋙ L)
    {C : B ⥤ A} (adj : L ⊣ C) :
    ∃ r : Q ⥤ P, Nonempty (F ⊣ r) ∧ Nonempty (r ⋙ T ≅ S ⋙ U ⋙ C) := by
  let G := S ⋙ U
  let E := T.asEquivalence
  let a := E.toAdjunction.comp (adj.comp G.asEquivalence.symm.toAdjunction)
  exact ⟨G ⋙ C ⋙ E.inverse, ⟨a.ofNatIsoLeft ((Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e.symm G.inv ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ G.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _)⟩,
    ⟨Functor.isoWhiskerLeft (G ⋙ C) E.counitIso⟩⟩

/-- Values of isomorphic functors at a morphism lie in the same properties. -/
theorem map_of_natIso {P Q A M B : Type*} [Category* P] [Category* Q] [Category* A] [Category* M]
    [Category* B] (W : MorphismProperty A) [W.RespectsIso] {r : Q ⥤ P} {T : P ⥤ A} {S : Q ⥤ M}
    {U : M ⥤ B} {C : B ⥤ A} (e : r ⋙ T ≅ S ⋙ U ⋙ C) {X Y : Q} (f : X ⟶ Y)
    (h : W (C.map (U.map (S.map f)))) : W (T.map (r.map f)) :=
  (W.arrow_mk_iso_iff (((Functor.mapArrowFunctor _ _).mapIso e).app (Arrow.mk f))).2 h

variable (k H) in
/-- Forgetting the coaction of complexes has a right adjoint that keeps quasi-isomorphisms. -/
theorem exists_rightAdjoint_restrictPoint_counit :
    ∃ r : Point k k ⥤ Point k H,
      Nonempty (restrictPoint (Bialgebra.counitBialgHom k H) ⊣ r) ∧
        ∀ ⦃X Y : Point k k⦄ (f : X ⟶ Y), pointQuasiIsos k k f →
          pointQuasiIsos k H (r.map f) := by
  have : ((Comod.forget k k).mapHomologicalComplex (ComplexShape.up ℤ)).IsEquivalence :=
    ((Comod.forget k k).asEquivalence.mapHomologicalComplex
      (ComplexShape.up ℤ)).isEquivalence_functor
  obtain ⟨r, hr, ⟨e⟩⟩ := exists_rightAdjoint_of_isEquivalence restrictPointForgetIso
    (Comod.forgetCofreeAdj k H).mapComplexes
  refine ⟨r, hr, fun X Y f hf =>
    map_of_natIso _ e f ((HomologicalComplex.mem_quasiIso_iff _).2 ?_)⟩
  have hG : QuasiIso (((Comod.forget k k).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((toCochainFunctor k k).map f)) :=
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ (Comod.forget k k)).2 hf
  exact HomologicalComplex.quasiIso_map_of_preservesHomology _ (Comod.cofree k H)

end SatakeTheory.RankOne.DerivedGeometry.ComoduleTuple

end
