import Canon.Lemmas.LanglandsSatake.ExteriorProduct.TorExt
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.ProductDimension
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.InvariantFibreTor
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.PointCostalk
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.PairTor

/-!
# The costalks of an exterior product

The costalk of a D-module at a rational point is in degrees at least `a` exactly when the Tor of
its stalk with the residue field vanishes above `n - a`, `n` the dimension there.  The stalk of
an exterior product being the tensor product of the base changes of the stalks, its costalk at
`(x, y)` is in degrees at least `a + b` when those of the factors at `x` and `y` are in degrees
at least `a` and `b`.

## Main results

* `LanglandsSatake.isGE_shriekPullback_point_iff`
* `LanglandsSatake.isGE_shriekPullback_prod`: the additivity.
-/

noncomputable section

universe w w₁ w₂ w' u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands TopologicalSpace TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] sectionsAlgebra stalkFunctionModule additive_extendScalars

/-- Tor with the residue field through a local map into a local ring. -/
theorem isZero_leftDerived_residue_comp_iff {A C : Type u} [CommRing A] [IsLocalRing A] [CommRing C]
    [IsLocalRing C] (f : A →+* C) [IsLocalHom f] (M : ModuleCat.{u} A) (j : ℕ) :
    IsZero (((ModuleCat.extendScalars.{u, u, u}
        ((IsLocalRing.residue C).comp f)).leftDerived j).obj M) ↔
      IsZero (((ModuleCat.extendScalars.{u, u, u} (IsLocalRing.residue A)).leftDerived j).obj M) :=
  by
  obtain ⟨ι, hι⟩ := exists_residue_comp_eq f (Field.toIsField _) (IsLocalRing.residue A)
    IsLocalRing.residue_surjective
  rw [hι, isZero_leftDerived_extendScalars_field_iff (Field.toIsField _)]

/-- Tor with a field quotient of a local ring is that with the residue field. -/
theorem isZero_leftDerived_field_iff {A : Type u} [CommRing A] [IsLocalRing A] {L : Type u}
    [CommRing L] (hL : IsField L) (π : A →+* L) (hπ : Function.Surjective π) (M : ModuleCat.{u} A)
    (j : ℕ) :
    IsZero (((ModuleCat.extendScalars.{u, u, u} (IsLocalRing.residue A)).leftDerived j).obj M) ↔
      IsZero (((ModuleCat.extendScalars.{u, u, u} π).leftDerived j).obj M) := by
  obtain ⟨ι, hι⟩ := exists_residue_comp_eq (RingHom.id A) hL π hπ
  rw [RingHom.comp_id] at hι
  rw [hι, isZero_leftDerived_extendScalars_field_iff hL]

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'}
    (SheafOfModules.{u} (differentialOperatorSheaf (Over.mk (𝟙 (Spec (CommRingCat.of k))))))]

/-- **The derived fibre at a rational point and Tor.** -/
theorem isZero_homology_derivedInverseImage_point_iff
    (P : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (j : ℕ) :
    IsZero ((DerivedCategory.homologyFunctor _ (-(j : ℤ))).obj
        ((derivedInverseImage P).obj ((DerivedCategory.singleFunctor _ 0).obj M))) ↔
      IsZero (((ModuleCat.extendScalars.{u, u, u} (IsLocalRing.residue
        (X.left.presheaf.stalk (P.left (IsLocalRing.closedPoint k))))).leftDerived j).obj
          (functionStalk M (P.left (IsLocalRing.closedPoint k)))) := by
  have : IsClosedImmersion P.left := isClosedImmersion_of_comp_eq_id X.hom _ (Over.w P)
  let z : (Over.mk (𝟙 (Spec (CommRingCat.of k)))).left := IsLocalRing.closedPoint k
  rw [isZero_leftDerived_field_iff (isField_stalk_spec_field z) (P.left.stalkMap z).hom
    (P.left.stalkMap_surjective z)]
  have hz : ∀ F : SheafOfModules.{u}
      (differentialOperatorSheaf (Over.mk (𝟙 (Spec (CommRingCat.of k))))),
      IsZero F ↔ IsZero ((SheafOfModules.stalkAb _ z).obj F) := fun F =>
    ⟨fun h => (SheafOfModules.stalkAb _ z).map_isZero h, fun h => SheafOfModules.isZero_of_stalkAb
      _ fun y => by
        obtain rfl : y = z := (inferInstance : Subsingleton (PrimeSpectrum k)).elim _ _
        exact h⟩
  rw [hz]
  cases j with
  | zero =>
    have : (ModuleCat.extendScalars.{u, u, u} (P.left.stalkMap z).hom).IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj (P.left.stalkMap z).hom).isLeftAdjoint
    obtain ⟨e, -⟩ := exists_transferStalkEquiv P z
    refine ((SheafOfModules.stalkAb _ z).mapIso
        ((RelativeBimodule.derivedTensorSingleHomologyIso (constantsHom X)
          (transferBimodule P)).app M)).isZero_iff.trans ?_
    rw [(((ModuleCat.extendScalars.{u, u, u}
        (P.left.stalkMap z).hom).leftDerivedZeroIsoSelf).app _).isZero_iff,
      AddCommGrpCat.isZero_iff_subsingleton, ModuleCat.isZero_iff_subsingleton]
    exact (e M).toEquiv.subsingleton_congr.symm
  | succ m =>
    refine ((SheafOfModules.stalkAb _ z).mapIso
        ((RelativeBimodule.derivedTensorSingleHomology (constantsHom X) (transferBimodule P)
          (-((m + 1 : ℕ) : ℤ))).app M) ≪≫
      RelativeBimodule.tensorResolutionStalkHomologyIso (constantsHom X) (transferBimodule P) M z
        m).isZero_iff.trans ?_
    obtain ⟨V, hzV, hV, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem (X := X) (P.left z)
    let := stalkPullbackModule P z
    obtain ⟨e⟩ := (transferBimodule P).nonempty_extendScalars_iso_stalkTensor (P.left.stalkMap z)
      (isInducedRight_transferStalk P hV c hzV)
    exact isZero_leftDerived_restrictScalars_iff (stalkFrame X hV c hzV) (P.left.stalkMap z).hom e
      _ _

/-- **The costalk at a rational point and Tor.** In the part of dimension `n` the costalk is in
degrees at least `a` exactly when Tor with the residue field vanishes above `n - a`. -/
theorem isGE_shriekPullback_point_iff [Smooth (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom]
    [QuasiCompact (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom]
    (P : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {n : ℕ}
    (hn : P.left (IsLocalRing.closedPoint k) ∈ dimensionLocus X n) (a : ℤ) :
    ((shriekPullback P).obj ((DerivedCategory.singleFunctor _ 0).obj M)).IsGE a ↔
      ∀ j : ℕ, (n : ℤ) - a < j →
        IsZero (((ModuleCat.extendScalars.{u, u, u} (IsLocalRing.residue
          (X.left.presheaf.stalk (P.left (IsLocalRing.closedPoint k))))).leftDerived j).obj
            (functionStalk M (P.left (IsLocalRing.closedPoint k)))) := by
  let A := (derivedInverseImage P).obj ((DerivedCategory.singleFunctor _ 0).obj M)
  obtain ⟨e⟩ := nonempty_shriekPullback_point_iso P hn
    ((DerivedCategory.singleFunctor _ 0).obj M)
  have hA : ((shriekPullback P).obj ((DerivedCategory.singleFunctor _ 0).obj M)).IsGE a ↔
      A.IsGE (a - n) := by
    constructor <;> intro h
    · have h' : A⟦(-(n : ℤ))⟧.IsGE a := DerivedCategory.TStructure.t.isGE_of_iso e a
      exact DerivedCategory.TStructure.t.isGE_of_shift A (a - n) (-(n : ℤ)) a (by omega)
    · have h' : A⟦(-(n : ℤ))⟧.IsGE a :=
        DerivedCategory.TStructure.t.isGE_shift A (a - n) (-(n : ℤ)) a (by omega)
      exact DerivedCategory.TStructure.t.isGE_of_iso e.symm a
  rw [hA, DerivedCategory.isGE_iff]
  refine ⟨fun h j hj => (isZero_homology_derivedInverseImage_point_iff P M j).1
    (h (-(j : ℤ)) (by omega)), fun h i hi => ?_⟩
  rcases le_or_gt i 0 with hi0 | hi0
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = -(j : ℤ) := ⟨(-i).toNat, by omega⟩
    exact (isZero_homology_derivedInverseImage_point_iff P M j).2 (h j (by omega))
  · refine IsZero.of_iso ?_ ((RelativeBimodule.derivedTensorSingleHomology (constantsHom X)
      (transferBimodule P) i).app M)
    exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
      (HomologicalComplex.ExactAt.of_isZero ((transferBimodule P).sheafTensor.map_isZero
        (HomologicalComplex.isZero_extend_X _ _ i fun n (hn : -(n : ℤ) = i) => by omega)))

omit [CharZero k] [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'}
    (SheafOfModules.{u} (differentialOperatorSheaf (Over.mk (𝟙 (Spec (CommRingCat.of k))))))] in
/-- The two forms of a stalk as a module over the functions agree. -/
theorem nonempty_functionStalk_iso (F : SheafOfModules.{u} (differentialOperatorSheaf X))
    (z : X.left) :
    Nonempty (functionStalk F z ≅ ModuleCat.of (X.left.presheaf.stalk z)
      ↑(TopCat.Presheaf.stalk F.val.presheaf z)) :=
  ⟨Iso.refl _⟩

variable {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [Smooth (X ⨯ Y).hom]
  [HasDerivedCategory.{w₁} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y)))]
  [Smooth (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom]
  [QuasiCompact (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom]

/-- **The costalks of an exterior product.** At a rational point of `X × Y` the costalk of
`p^* M ⊗ q^* N` is in degrees at least `a + b` when those of `M` and `N` at the images are in
degrees at least `a` and `b`. -/
theorem isGE_shriekPullback_prod (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X ⨯ Y)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) {a b : ℤ}
    (hM : ((shriekPullback (x ≫ prod.fst)).obj
      ((DerivedCategory.singleFunctor _ 0).obj M)).IsGE a)
    (hN : ((shriekPullback (x ≫ prod.snd)).obj
      ((DerivedCategory.singleFunctor _ 0).obj N)).IsGE b) :
    ((shriekPullback x).obj ((DerivedCategory.singleFunctor _ 0).obj
      (tensorOverFunctions (transferPullback (prod.fst : X ⨯ Y ⟶ X) M)
        (transferPullback (prod.snd : X ⨯ Y ⟶ Y) N)))).IsGE (a + b) := zeta% reduceProj% clean% by
  let p : X ⨯ Y ⟶ X := prod.fst
  let q : X ⨯ Y ⟶ Y := prod.snd
  let z : (X ⨯ Y).left := x.left (IsLocalRing.closedPoint k)
  have : Flat p.left := by
    rw [← Over.prodLeftIsoPullback_hom_fst]
    infer_instance
  have : Flat q.left := by
    rw [← Over.prodLeftIsoPullback_hom_snd]
    infer_instance
  obtain ⟨m, hm⟩ := Opens.mem_iSup.1 ((iSup_dimensionLocus X).ge (trivial : p.left z ∈ (⊤ : _)))
  obtain ⟨n, hn⟩ := Opens.mem_iSup.1 ((iSup_dimensionLocus Y).ge (trivial : q.left z ∈ (⊤ : _)))
  rw [isGE_shriekPullback_point_iff _ _ hm] at hM
  rw [isGE_shriekPullback_point_iff _ _ hn] at hN
  rw [isGE_shriekPullback_point_iff x _ (mem_dimensionLocus_prod hm hn)]
  intro j hj
  -- the stalk of the product is the tensor product of the base changes
  let A := (X ⨯ Y).left.presheaf.stalk z
  let R := X.left.presheaf.stalk (p.left z)
  let R' := Y.left.presheaf.stalk (q.left z)
  let : Algebra R A := (p.left.stalkMap z).hom.toAlgebra
  let : Algebra R' A := (q.left.stalkMap z).hom.toAlgebra
  let Mx := ↑(TopCat.Presheaf.stalk M.val.presheaf (p.left z))
  let Ny := ↑(TopCat.Presheaf.stalk N.val.presheaf (q.left z))
  have : Module.Flat R (A ⊗[R'] Ny) :=
    flat_stalk_baseChange_snd (isPullback_prod_left X Y) z Ny
  have : Module.Flat R A := Flat.stalkMap p.left z
  obtain ⟨w⟩ := exists_stalkTensorEquiv (transferPullback p M) (transferPullback q N) z
  obtain ⟨eM, -⟩ := exists_transferStalkEquiv p z
  obtain ⟨eN, -⟩ := exists_transferStalkEquiv q z
  have e : ModuleCat.of A ((A ⊗[R'] Ny) ⊗[R] Mx) ≅ ModuleCat.of A ↑(TopCat.Presheaf.stalk
      (tensorOverFunctions (transferPullback p M) (transferPullback q N)).val.presheaf z) :=
    LinearEquiv.toModuleIso (((AlgebraTensorModule.cancelBaseChange R A A (A ⊗[R'] Ny) Mx).symm
      |>.trans (TensorProduct.comm A _ _)).trans ((TensorProduct.congr (eM M) (eN N)).trans w))
  refine IsZero.of_iso ?_ (Functor.mapIso _
    ((nonempty_functionStalk_iso _ z).some ≪≫ e.symm))
  refine isZero_leftDerived_tensor (R := R) (IsLocalRing.residue A) (Field.toIsField _)
    (r := (m : ℤ) - a) (s := (n : ℤ) - b) (A ⊗[R'] Ny) Mx (fun i hi => ?_) (fun i hi => ?_)
    (by omega)
  · exact (isZero_leftDerived_residue_comp_iff (p.left.stalkMap z).hom _ i).2 (hM i hi)
  · have hflat : (algebraMap R' A).Flat := Flat.stalkMap q.left z
    refine IsZero.of_iso ?_ (Functor.mapIso _ (nonempty_extendScalars_obj_iso (R := R') Ny).some)
    rw [← isZero_leftDerived_extendScalars_comp_iff _ hflat]
    exact (isZero_leftDerived_residue_comp_iff (q.left.stalkMap z).hom _ i).2 (hN i hi)

end SatakePackage.LanglandsSatake

end
