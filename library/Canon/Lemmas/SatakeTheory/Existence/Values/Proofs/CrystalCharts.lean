import Canon.Lemmas.AlgebraicGeometry.SmoothGeometricallyReduced
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.OpenSectionsAdjoint
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.CrystalChartValues

/-!
# Complexes are exact where the values of their crystals vanish

At a smooth chart of a scheme the value of the crystal of a complex of D-modules is the complex of
its sections: so the complex is exact on the chart in every degree in which the value has no
homology.

## Main results

* `SatakeTheory.exactAt_openSections_of_homologyVanishes`: exactness of the sections;
* `SatakeTheory.isOpenImmersion_toLandsIn`: the points of affine opens are smooth charts.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite Simplicial InfinityCat SSet DerivedGeometry
open DerivedGeometry.DGModule DerivedGeometry.SmoothCrystals SatakeTheory.SmoothCrystalsLight

universe u v

noncomputable section

namespace SatakeTheory

/-- Vanishing of homology passes on along a map that is surjective on homology. -/
theorem homologyVanishes_of_surjOn {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {M N : DGModule A}
    (f : M ⟶ N) {n : ℤ}
    (hsurj : ∀ y ∈ N.cycles n, ∃ x ∈ M.cycles n, f.toLinearMap x - y ∈ N.boundaries n)
    (hM : M.HomologyVanishes n) : N.HomologyVanishes n := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := hsurj y hy
  have h := sub_mem (map_mem_boundaries f (hM hx)) hxy
  rwa [sub_sub_cancel] at h

/-- A complex is exact where its dg module has no homology. -/
theorem exactAt_of_homologyVanishes_ofComplex {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (L : CochainComplex (ModuleCat.{u} A) ℤ) {m : ℤ}
    (h : (ofComplex k L).HomologyVanishes (-m)) : L.ExactAt m := by
  refine HomologicalComplex.ExactAt.of_iso ?_ (cochainOfComplexIso (k := k) L).symm
  rw [HomologicalComplex.exactAt_iff' _ (m - 1) m (m + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  obtain ⟨y, hy, hyx⟩ := h (x := cochainVal _ (m := m) x)
    ⟨cochainVal_mem _ (m := m) x,
      (cochainVal_d _ m _ rfl x).symm.trans (congrArg (cochainVal _) hx)⟩
  refine ⟨cochainMk _ (m - 1) y (by rwa [show -(m - 1) = -m + 1 by ring]), ?_⟩
  exact cochainVal_injective _ m ((cochainVal_d _ (m - 1) m (by ring) _).trans hyx)

section Fibres

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- Extension of scalars along a bijection is an equivalence. -/
theorem isEquivalence_extendScalars_of_bijective {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Bijective f) :
    (ModuleCat.extendScalars.{u, u, u} f).IsEquivalence := by
  have : (ModuleCat.restrictScalars.{u} f).IsEquivalence :=
    inferInstanceAs (ModuleCat.restrictScalars.{u}
      (RingEquiv.ofBijective f hf).toRingHom).IsEquivalence
  exact (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).isEquivalence_left_of_isEquivalence_right

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
attribute [local instance] SmoothCrystals.functionsModule in
/-- A complex is exact where its fibre at a point with the same algebra is. -/
theorem exactAt_of_fibreComplex (z : ClassicalPoint k R) (hz : Function.Bijective z.pt)
    (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) {m : ℤ}
    (h : (fibreComplex z L).ExactAt m) : L.ExactAt m := by
  let E := ModuleCat.extendScalars.{u, u, u} z.pt.toRingHom
  let F := ModuleCat.restrictScalars.{u} (R := R) (S := differentialOperators k R)
    (functionsHom k R)
  have hE : E.IsEquivalence := isEquivalence_extendScalars_of_bijective z.pt.toRingHom hz
  have h' : (((F ⋙ E).mapHomologicalComplex _).obj L).ExactAt m :=
    h.of_iso (fibreComplexIso z L).symm
  have h₁ : (((F.mapHomologicalComplex _).obj L).sc m).Exact :=
    (ShortComplex.exact_map_iff_of_faithful _ E).1 h'
  have h₂ : (L.sc m).Exact := by
    have h₃ : ((L.sc m).map F).Exact := h₁
    rw [ShortComplex.moduleCat_exact_iff] at h₃ ⊢
    exact h₃
  exact h₂

end Fibres

section Tuples

variable {k : Type u} [Field k] [CharZero k]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A complex is exact where the semifree replacement of a tuple isomorphic to its own has no
homology. -/
theorem exactAt_of_toSemifreeTuples_of_iso {A : CommAlgCat.{u} k}
    {L : CochainComplex (ModuleCat.{u} A) ℤ} {T : ModuleTuple.{u} k}
    (e : (⟨(degreeZeroAlgebras k).obj A, FinPtd.of 1, fun _ => DGModule.ofComplex k L⟩ :
      ModuleTuple.{u} k) ≅ T)
    (he : ∀ j : Fin 1, ∃ a, Koszul.fibre e.hom.indexHom a = {j} ∧
      Koszul.fibre e.inv.indexHom j = {a}) {n : ℤ}
    (h : ∀ a, (((ModuleTuple.toSemifreeTuples k).obj T).obj a).toDGModule.HomologyVanishes n) :
    L.ExactAt (-n) := by
  obtain ⟨a, hj, hj'⟩ := he 0
  let F := (ModuleTuple.toSemifreeTuplesMap k).app T
  have hi : F.indexHom = 𝟙 T.index :=
    (congrArg ModuleTuple.Hom.indexHom (ModuleTuple.replacementAlongMap_app
      (resolutionProjNat k) T)).trans (Category.id_comp _)
  have hl : Koszul.fibre (F ≫ e.symm.hom).indexHom 0 = {a} :=
    (congrArg (Koszul.fibre · 0)
      ((congrArg (· ≫ e.symm.hom.indexHom) hi).trans (Category.id_comp _))).trans hj'
  have hq := ModuleTuple.quasiIsomorphisms_unaryPart_comp_iso F
    ((ModuleTuple.isQuasiIso_toSemifreeTuplesMap k T).2 a a (congrFun hi a))
    (by rw [hi]; exact ModuleTuple.fibre_id a) e.symm (l := 0) hj' hj rfl hl
  refine exactAt_of_homologyVanishes_ofComplex (k := k) L ?_
  rw [neg_neg]
  have key := homologyVanishes_of_surjOn _ (hq n).1 (h a)
  exact key

omit [CharZero k] in
/-- The modules of a tuple have homology where its vertex of semifree tuples has. -/
theorem homologyVanishes_of_toFamily_eq {v : (moduleFamily k) _⦋0⦌} {M : SemifreeTuples k}
    (hv : v = (SemifreeTuples.toFamily k).app (op ⦋0⦌) (nerveEquiv.symm M)) {n : ℤ}
    (h : ∀ a, ((tupleOf v).obj a).toDGModule.HomologyVanishes n) :
    ∀ a, (M.obj a).toDGModule.HomologyVanishes n := by
  subst hv
  rw [tupleOf_toFamily_app] at h
  exact h

end Tuples

section Charts

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  [∀ X : P.FullSubcategory, Smooth X.obj.hom] [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]
  {X : P.FullSubcategory} {W : X.obj.left.Opens} (hW : IsAffineOpen W)

attribute [local instance] sectionsAlgebra functionsModule Scheme.functionsAlgebraStructure

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **The sections over an affine open are exact where the value at the open has no homology.** -/
theorem exactAt_openSections_of_homologyVanishes [Algebra.Smooth k Γ(X.obj.left, W)]
    (x : (finiteTypePoints k Γ(X.obj.left, W)).FullSubcategory ×
      (isKFlatDModuleComplex X.obj).FullSubcategory)
    (hx : Function.Bijective x.1.obj.pt) {n : ℤ}
    (h : ∀ a, ((tupleOf ((ReductionPoint.crystalFamily X).app (op ⦋0⦌)
      (nerveEquiv.symm ((landsInPairs hW).obj x)))).obj a).toDGModule.HomologyVanishes n) :
    ((openSectionsComplex hW).obj x.2).ExactAt (-n) := by
  obtain ⟨e, he⟩ := exists_fibreTupleIso hW
  refine exactAt_of_fibreComplex x.1.obj hx _
    (exactAt_of_toSemifreeTuples_of_iso (e.app x) (fun a => ⟨a, ?_, ?_⟩) ?_)
  · exact (congrArg (Koszul.fibre · _) (he x).2).trans (ModuleTuple.fibre_id _)
  · have he' : (e.app x).inv.indexHom = 𝟙 (FinPtd.of.{u} 1) := by
      refine Eq.trans ?_ (congrArg ModuleTuple.Hom.indexHom (e.inv_hom_id_app x))
      exact ((congrArg (_ ≫ ·) (he x).2).trans (Category.comp_id _)).symm
    rw [he']
    exact ModuleTuple.fibre_id _
  · have hfam : (ReductionPoint.crystalFamily X).app (op ⦋0⦌)
        (nerveEquiv.symm ((landsInPairs hW).obj x)) = _ :=
      affineFamily_app_vertex (landsInPairs hW) (ReductionPoint.crystalTuple X)
        (ReductionPoint.crystalBase X) (ReductionPoint.crystalTuple_proj X)
        (landsInPairs_crystalTuple_proj hW) x
    have hF : affineTuples (landsInPairs hW ⋙ ReductionPoint.crystalTuple X)
        (landsInPairs hW ⋙ ReductionPoint.crystalBase X) (landsInPairs_crystalTuple_proj hW) =
          affineCrystalTuples hW := rfl
    rw [hF] at hfam
    exact homologyVanishes_of_toFamily_eq hfam h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A reduced point with the functions on an affine open has the spectrum of these functions. -/
theorem isIso_algSpec_reduced {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {W : X.left.Opens} (z : (finiteTypePoints k Γ(X.left, W)).FullSubcategory)
    (hz : Function.Bijective z.obj.pt) [IsReduced z.obj.alg] :
    IsIso ((algSpec (CommRingCat.of k)).map (ClassicalPoint.reduced z.obj).op).left := by
  have hπ : Function.Bijective (ClassicalPoint.reduced z.obj).hom :=
    Function.Bijective.comp (g := Ideal.Quotient.mk (nilradical z.obj.alg))
      ⟨(RingHom.injective_iff_ker_eq_bot _).2
        (Ideal.mk_ker.trans (nilradical_eq_zero _)), Ideal.Quotient.mk_surjective⟩ hz
  have : IsIso (ClassicalPoint.reduced z.obj) := (ConcreteCategory.isIso_iff_bijective _).2 hπ
  exact inferInstanceAs (IsIso ((Over.forget _).map
    ((algSpec (CommRingCat.of k)).map (ClassicalPoint.reduced z.obj).op)))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The point of the functions on an affine open of a smooth scheme is a smooth chart. -/
theorem isOpenImmersion_toLandsIn {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] {W : X.left.Opens} (hW : IsAffineOpen W)
    (z : (finiteTypePoints k Γ(X.left, W)).FullSubcategory) (hz : Function.Bijective z.obj.pt) :
    Algebra.Smooth k ((toLandsIn hW).obj z).obj.1.obj ∧
      IsOpenImmersion ((toLandsIn hW).obj z).obj.2.left := by
  have := smooth_functions (k := k) hW
  have hs : Algebra.Smooth k z.obj.alg := .of_equiv (AlgEquiv.ofBijective z.obj.pt hz)
  refine ⟨hs, ?_⟩
  have : IsReduced z.obj.alg := Algebra.Smooth.isReduced_of_field k
  have := isIso_algSpec_reduced z hz
  change IsOpenImmersion
    (((algSpec (CommRingCat.of k)).map (ClassicalPoint.reduced z.obj).op).left ≫ hW.fromSpec)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Its image is the open. -/
theorem range_toLandsIn {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {W : X.left.Opens} (hW : IsAffineOpen W)
    (z : (finiteTypePoints k Γ(X.left, W)).FullSubcategory) (hz : Function.Bijective z.obj.pt)
    [IsReduced z.obj.alg] : Set.range ((toLandsIn hW).obj z).obj.2.left = W := by
  have := isIso_algSpec_reduced z hz
  change Set.range (((algSpec (CommRingCat.of k)).map (ClassicalPoint.reduced z.obj).op).left ≫
    hW.fromSpec) = W
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Set.range_eq_univ.2
    (Scheme.Hom.surjective _), Set.image_univ]
  exact hW.range_fromSpec

end Charts

end SatakeTheory

end
