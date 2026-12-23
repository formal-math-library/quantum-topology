/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Exact
import Canon.Lemmas.LanglandsSatake.Fibre.JetUnitLaws
import Canon.Lemmas.LanglandsSatake.Fibre.SmoothSystemInstances
import Canon.Lemmas.LanglandsSatake.Fibre.WindowActionMap
import Canon.Lemmas.LanglandsSatake.Fibre.WindowSystem
import Canon.Lemmas.SatakeTheory.PairData.ChartClasses
import Canon.Lemmas.SatakeTheory.PairData.Fibres
import Canon.Lemmas.SatakeTheory.PairData.PointComparisons

/-!
# Products of classes along the chart of a pair of windows

`(L, η, Γ) ↦ (L, η (Γ Λ₀))` carries products of classes of two levels, of which the second one is
invariant under the jets, to products of their images on the lattices with jets and on the window.

## Main definitions

* `SatakeTheory.jetChart`: the chart.
* `SatakeTheory.HasInvariantClasses`: invariance of the classes of a module under the jets.

## Main results

* `SatakeTheory.exists_productClasses_jetChart`
-/

noncomputable section

universe u

open Opposite CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSatake SmoothSpace

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt MatrixRealisation.smooth_latticeAmbient
  smooth_graphAmbient smooth_prod sectionsAlgebra

section Chart

/-- A map of the second factor, followed by a product and an action, is a chart. -/
theorem prod_map_associator_map {C : Type*} [Category* C] [HasBinaryProducts C] {X J A A' : C}
    (act : J ⨯ A ⟶ A) (g : A' ⟶ A) :
    prod.map (𝟙 (X ⨯ J)) g ≫ (prod.associator X J A).hom ≫ prod.map (𝟙 X) act =
      prod.lift (prod.fst ≫ prod.fst)
        (prod.lift (prod.fst ≫ prod.snd) (prod.snd ≫ g) ≫ act) := by
  have h : prod.map (𝟙 (X ⨯ J)) g ≫ prod.lift (prod.fst ≫ prod.snd) prod.snd =
      prod.lift (prod.fst ≫ prod.snd) (prod.snd ≫ g) := by
    ext <;> simp [-prod.lift_map]
  simp only [prod.associator_hom, prod.lift_map, Category.comp_id, prod.comp_lift,
    prod.map_fst_assoc, Category.id_comp]
  rw [← Category.assoc, h]

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) (N a : ℕ)

/-- The lattices of lattices with jets. -/
abbrev jetFst : ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a) ⟶ ρ.latticeAmbient N k :=
  prod.fst

/-- **The chart of a pair of windows** by lattices and jets: `(L, η, Γ) ↦ (L, η (Γ Λ₀))`. -/
abbrev jetChart :
    (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯ graphAmbient ρ 0 a ⟶
      ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k :=
  prod.lift (prod.fst ≫ prod.fst)
    (prod.lift (prod.fst ≫ prod.snd) (prod.snd ≫ graphLattice ρ 0 a) ≫ jetAction ρ a)

end Chart

variable {k : Type u} [Field k] [CharZero k]

section Units

variable (J A : SmoothSpace k)

/-- The projection of a product of smooth spaces to the first factor. -/
abbrev fstHom : J.prod A ⟶ J :=
  ⟨prod.fst, by
    rw [← Over.prodLeftIsoPullback_hom_fst]
    infer_instance⟩

/-- The comparison along the second projection, with named maps to the point. -/
theorem hasSndUnit_toPoint (h : sndHom J A ≫ toPoint A = toPoint (J.prod A)) :
    HasSndUnit (externalProduct J.toOver A.toOver)
      (modulePullback (prod.snd : J.toOver ⨯ A.toOver ⟶ _)) (modulePullback (toPoint J).map)
      (modulePullback (toPoint A).map)
      (transferPullbackCompareIso (prod.snd : J.toOver ⨯ A.toOver ⟶ _) (toPoint A).map
        (congrArg SmoothSpace.Hom.map h)).hom (pointModule k) (pointIota J A) :=
  (exists_pointUnit_comparisons J A).elim fun lam ⟨_, hlam, _⟩ =>
    ⟨lam, sndUnit_one hlam (isPullbackComposition_compMap k (sndHom J A) (toPoint A) h _)
      (carries_pointIota J A)⟩

/-- The comparison along the first projection, with named maps to the point. -/
theorem hasFstUnit_toPoint (h : fstHom J A ≫ toPoint J = toPoint (J.prod A)) :
    HasFstUnit (externalProduct J.toOver A.toOver)
      (modulePullback (prod.fst : J.toOver ⨯ A.toOver ⟶ _)) (modulePullback (toPoint J).map)
      (modulePullback (toPoint A).map)
      (transferPullbackCompareIso (prod.fst : J.toOver ⨯ A.toOver ⟶ _) (toPoint J).map
        (congrArg SmoothSpace.Hom.map h)).hom (pointModule k) (pointIota J A) :=
  (exists_pointUnit_comparisons J A).elim fun _ ⟨kap, _, hkap⟩ =>
    ⟨kap, fstUnit_one hkap (isPullbackComposition_compMap k (fstHom J A) (toPoint J) h _)
      (carries_pointIota J A)⟩

/-- The comparison along the second projection in the system of smooth spaces. -/
theorem sndUnitAlong_sndHom : SndUnitAlong (systemPoints k) (sndHom J A) := by
  unfold systemPoints smoothPointProducts PointProducts.ofPairing
  generalize_proofs
  exact sndUnitAlong_ofMaps (by assumption) (by assumption)
    (hasSndUnit_toPoint J A ((pointIsTerminal k).hom_ext _ _))

/-- The comparison along the first projection in the system of smooth spaces. -/
theorem fstUnitAlong_fstHom : FstUnitAlong (systemPoints k) (fstHom J A) := by
  unfold systemPoints smoothPointProducts PointProducts.ofPairing
  generalize_proofs
  exact fstUnitAlong_ofMaps (by assumption) (by assumption)
    (hasFstUnit_toPoint J A ((pointIsTerminal k).hom_ext _ _))

/-- The inverse image of the functions of the point of the system are the functions. -/
def pulledPointIso (P : SmoothSpace k) :
    pulled (smoothPullbackSystem k) ((systemPoints k).terminal.from P) (systemPoints k).O ≅
      (structureModule P.toOver : P.Modules) :=
  (pointUnitIso P).symm

end Units

section Spaces

variable {X J A A' : SmoothSpace k} (act : J.prod A ⟶ A) (g : A' ⟶ A)

/-- A map of the second factor, followed by a product and an action, is a chart. -/
theorem map_smoothChart :
    ((smoothExternalSystem k).tmap (𝟙 _) g ≫ (smoothAssociatorSystem k).assocV X J A ≫
        (smoothExternalSystem k).tmap (𝟙 X) act : (X.prod J).prod A' ⟶ X.prod A).map =
      prod.lift (prod.fst ≫ prod.fst)
        (prod.lift (prod.fst ≫ prod.snd) (prod.snd ≫ g.map) ≫ act.map) :=
  (congrArg₂ (fun u v => u ≫ v)
    (smoothExternalSystem_tmap_map_eq (𝟙 _) g) (congrArg₂ (fun u v => u ≫ v)
      (smoothAssociatorSystem_assocV _ _ _) (smoothExternalSystem_tmap_map_eq (𝟙 X) act))).trans
        (prod_map_associator_map act.map g.map)

variable {act g}

/-- **Products of classes along a chart of smooth spaces.** -/
theorem carriesProducts_smoothChart {B : A.Modules}
    (hB : InvariantClassesAlong (systemPoints k) act (sndHom J A) B)
    {h : (X.toOver ⨯ J.toOver) ⨯ A'.toOver ⟶ X.toOver ⨯ A.toOver} (hs : Smooth h.left)
    (hh : h = prod.lift (prod.fst ≫ prod.fst)
      (prod.lift (prod.fst ≫ prod.snd) (prod.snd ≫ g.map) ≫ act.map))
    [i₁ : PreservesFiniteLimits (modulePullback h)]
    [i₂ : PreservesFiniteColimits (modulePullback h)]
    [i₃ : PreservesFiniteLimits (modulePullback (prod.fst : X.toOver ⨯ J.toOver ⟶ _))]
    [i₄ : PreservesFiniteColimits (modulePullback (prod.fst : X.toOver ⨯ J.toOver ⟶ _))]
    [i₅ : PreservesFiniteLimits (modulePullback g.map)]
    [i₆ : PreservesFiniteColimits (modulePullback g.map)]
    {OX : SheafOfModules.{u} (differentialOperatorSheaf X.toOver)}
    (aX : pulled (smoothPullbackSystem k) ((systemPoints k).terminal.from X) (systemPoints k).O ≅
      OX)
    {OA : SheafOfModules.{u} (differentialOperatorSheaf A.toOver)}
    (aA : pulled (smoothPullbackSystem k) ((systemPoints k).terminal.from A) (systemPoints k).O ≅
      OA)
    {OXA : SheafOfModules.{u} (differentialOperatorSheaf (X.toOver ⨯ A.toOver))}
    (v : OXA ≅ ((externalProduct X.toOver A.toOver).obj OX).obj OA)
    {OXJ : SheafOfModules.{u} (differentialOperatorSheaf (X.toOver ⨯ J.toOver))}
    (eX : (modulePullback (prod.fst : X.toOver ⨯ J.toOver ⟶ _)).obj OX ≅ OXJ)
    {OA' : SheafOfModules.{u} (differentialOperatorSheaf A'.toOver)}
    (eA : (modulePullback g.map).obj OA ≅ OA')
    {B' : SheafOfModules.{u} (differentialOperatorSheaf A'.toOver)}
    (θ : (modulePullback g.map).obj B ≅ B')
    (C : SheafOfModules.{u} (differentialOperatorSheaf X.toOver)) :
    CarriesProducts (modulePullback h) (externalProduct X.toOver A.toOver)
      (externalProduct (X.toOver ⨯ J.toOver) A'.toOver)
      (modulePullback (prod.fst : X.toOver ⨯ J.toOver ⟶ _)) (modulePullback g.map) C v eX eA θ := by
  have : ∀ Q R, IsIso ((systemPoints k).iota Q R) := isIso_systemPoints_iota
  have : ∀ {Q R S : SmoothSpace k} (g : Q ⟶ R) (f : R ⟶ S) (h : Q ⟶ S) (e : g ≫ f = h)
      (K : S.Modules), IsIso (((smoothPullbackSystem k).compMap g f h e).app K) :=
    fun g f h e K =>
      ((transferPullbackCompareIso g.map f.map (congrArg SmoothSpace.Hom.map e)).app K).isIso_hom
  have : ∀ (P : SmoothSpace k) (K : P.Modules), IsIso (((smoothPullbackSystem k).idMap P).app K) :=
    isIso_idMap_app
  have : ∀ {P U Q W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W) (A : U.Modules) (B : W.Modules),
      IsIso ((smoothExternalSystem k).theta f g A B) := isIso_theta
  have : ∀ {P Q R : SmoothSpace k} (A : P.Modules) (B : Q.Modules) (C : R.Modules),
      IsIso ((smoothAssociatorSystem k).assocM A B C) := isIso_assocM
  refine carriesProducts_chart_of_eq (N := smoothAssociatorSystem k) (systemPoints k)
    (sndUnitAlong_sndHom J A) (fstUnitAlong_fstHom X J) hB g (h := ⟨h, hs⟩)
    (SmoothSpace.hom_ext ((map_smoothChart act g).trans hh.symm)) (OX := OX) aX (OA := OA) aA
    (𝓧 := SheafOfModules.{u} (differentialOperatorSheaf X.toOver))
    (𝓐 := SheafOfModules.{u} (differentialOperatorSheaf A.toOver))
    (𝓐' := SheafOfModules.{u} (differentialOperatorSheaf A'.toOver))
    (K := SheafOfModules.{u} (differentialOperatorSheaf (X.toOver ⨯ A.toOver)))
    (K₁ := SheafOfModules.{u} (differentialOperatorSheaf (X.toOver ⨯ J.toOver)))
    (K' := SheafOfModules.{u} (differentialOperatorSheaf ((X.toOver ⨯ J.toOver) ⨯ A'.toOver)))
    ?_ ?_ ?_ ?_ ?_ ?_ (F := modulePullback h) (T := externalProduct X.toOver A.toOver)
    (T' := externalProduct (X.toOver ⨯ J.toOver) A'.toOver)
    (p := modulePullback (prod.fst : X.toOver ⨯ J.toOver ⟶ _)) (r := modulePullback g.map)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ v eX eA θ
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact HEq.rfl
  · exact heq_of_eq (smoothExternalSystem_ext X A).symm
  · exact heq_of_eq (smoothExternalSystem_ext (X.prod J) A').symm
  · exact HEq.rfl
  · exact HEq.rfl
  · exact HEq.rfl
  · exact HEq.rfl
  · exact HEq.rfl

end Spaces

section Over

variable {X J A A' : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth A.hom] [Smooth A'.hom]
  [Smooth (X ⨯ A).hom] [Smooth (X ⨯ J).hom] [Smooth ((X ⨯ J) ⨯ A').hom] {act : J ⨯ A ⟶ A}
  {g : A' ⟶ A} {h : (X ⨯ J) ⨯ A' ⟶ X ⨯ A}
  [PreservesFiniteLimits (modulePullback h)] [PreservesFiniteColimits (modulePullback h)]
  [PreservesFiniteLimits (modulePullback (prod.fst : X ⨯ J ⟶ X))]
  [PreservesFiniteColimits (modulePullback (prod.fst : X ⨯ J ⟶ X))]
  [PreservesFiniteLimits (modulePullback g)] [PreservesFiniteColimits (modulePullback g)]

/-- **Products of classes along a chart**, on spaces underlying smooth spaces. -/
theorem carriesProducts_overChart (hh : h = prod.lift (prod.fst ≫ prod.fst)
      (prod.lift (prod.fst ≫ prod.snd) (prod.snd ≫ g) ≫ act)) (hs : Smooth h.left)
    {S T L L' : SmoothSpace k} (hS : S.toOver = X) (hT : T.toOver = J) (hL : L.toOver = A)
    (hL' : L'.toOver = A') {t : T.prod L ⟶ L} (ht : HEq t.map act) {l : L' ⟶ L} (hl : HEq l.map g)
    {K : L.Modules} (hK : InvariantClassesAlong (systemPoints k) t (sndHom T L) K)
    {B : SheafOfModules.{u} (differentialOperatorSheaf A)} (hKB : HEq K B)
    (v : structureModule (X ⨯ A) ≅
      ((externalProduct X A).obj (structureModule X)).obj (structureModule A))
    (eX : (modulePullback (prod.fst : X ⨯ J ⟶ X)).obj (structureModule X) ≅ structureModule (X ⨯ J))
    (eA : (modulePullback g).obj (structureModule A) ≅ structureModule A')
    {B' : SheafOfModules.{u} (differentialOperatorSheaf A')} (θ : (modulePullback g).obj B ≅ B')
    (C : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    CarriesProducts (modulePullback h) (externalProduct X A) (externalProduct (X ⨯ J) A')
      (modulePullback (prod.fst : X ⨯ J ⟶ X)) (modulePullback g) C v eX eA θ := by
  subst hS hT hL hL'
  obtain rfl := eq_of_heq ht
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hKB
  exact carriesProducts_smoothChart hK hs hh (pulledPointIso S) (pulledPointIso L) v eX eA θ C

end Over

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  (ρ : MatrixRealisation k H) (N a : ℕ) {B : (ambientSpace ρ a).Modules}

/-- **Invariance of the classes of a module under the jets**: one isomorphism of its inverse images
along the action and along the projection carries the inverse images of classes to each other. -/
def HasInvariantClasses (B : (ambientSpace ρ a).Modules) : Prop :=
  InvariantClassesAlong (systemPoints k) (jetActionHom ρ a)
    (sndHom (jetSpace k H a) (ambientSpace ρ a)) B

variable {ρ a} (hB : HasInvariantClasses ρ a B)
  [Smooth (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)).hom]
  [PreservesFiniteLimits (modulePullback (jetChart ρ N a))]
  [PreservesFiniteColimits (modulePullback (jetChart ρ N a))]
  [PreservesFiniteLimits (modulePullback (jetFst ρ N a))]
  [PreservesFiniteColimits (modulePullback (jetFst ρ N a))]
  [PreservesFiniteLimits (modulePullback (graphLattice ρ 0 a))]
  [PreservesFiniteColimits (modulePullback (graphLattice ρ 0 a))]

include hB in
/-- **Products of classes along the chart of a pair of windows.** -/
theorem exists_productClasses_jetChart
    (v : structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≅
      ((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
        (structureModule (ρ.latticeAmbient N k))).obj (structureModule (ρ.latticeAmbient a k)))
    (C : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))
    {B' : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 a))}
    (θ : (modulePullback (graphLattice ρ 0 a)).obj B ≅ B') :
    CarriesProducts (modulePullback (jetChart ρ N a))
      (externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k))
      (externalProduct (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) (graphAmbient ρ 0 a))
      (modulePullback (jetFst ρ N a)) (modulePullback (graphLattice ρ 0 a)) C v
      (transferPullbackEvalIso (jetFst ρ N a)) (transferPullbackEvalIso (graphLattice ρ 0 a))
      θ := by
  have hs : Smooth (jetChart ρ N a).left := by
    have h := map_smoothChart (X := ambientSpace ρ N) (jetActionHom ρ a)
      (⟨graphLattice ρ 0 a, smooth_graphLattice ρ 0 a⟩ : windowSpace ρ 0 a ⟶ ambientSpace ρ a)
    exact (congrArg (fun f => Smooth f.left) h).mp (SmoothSpace.Hom.smooth _)
  refine carriesProducts_overChart (X := ρ.latticeAmbient N k) (J := affineJetScheme k H (2 * a))
    (A := ρ.latticeAmbient a k) (A' := graphAmbient ρ 0 a) (act := jetAction ρ a)
    (g := graphLattice ρ 0 a) rfl hs (S := ambientSpace ρ N) (T := jetSpace k H a)
    (L := ambientSpace ρ a) (L' := windowSpace ρ 0 a) ?_ ?_ ?_ ?_ (t := jetActionHom ρ a) ?_
    (l := ⟨graphLattice ρ 0 a, smooth_graphLattice ρ 0 a⟩) ?_ hB ?_ v _ _ θ C
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact HEq.rfl
  · exact HEq.rfl
  · exact HEq.rfl

end SatakeTheory

end
