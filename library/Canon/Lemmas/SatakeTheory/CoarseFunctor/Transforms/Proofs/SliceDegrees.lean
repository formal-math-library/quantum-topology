import Canon.Lemmas.LanglandsStatement.Whittaker.OperatorDimension
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.CrystalDegrees
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.UniversalImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.SliceCharts

/-!
# Degrees of crystals on the charts of slices

Crystals on the chart of a point with a smooth algebra are complexes of modules over the
differential operators, so they have a t-structure of finite dimension.  If the point has smooth
coproducts, direct images to other charts raise degrees by a bounded number.

## Main results

* `SatakeTheory.Transforms.exists_tStructure_chart`: the t-structure.
* `SatakeTheory.Transforms.exists_forall_chart_eq_zero`: finite dimension.
* `SatakeTheory.Transforms.exists_isLE_directImage`: direct images.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Triangulated DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh preservesSmallColimits_underlyingPullback_field
  underlyingPullback)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.Transforms

/-- The inverse of an equivalence commutes with shifts of objects if the equivalence does. -/
theorem nonempty_inv_shift_iso {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ]
    [HasShift D ℤ] (F : C ⥤ D) [F.IsEquivalence]
    (hF : ∀ (M : C) (n : ℤ), Nonempty (F.obj (M⟦n⟧) ≅ (F.obj M)⟦n⟧)) (K : D) (n : ℤ) :
    Nonempty (F.inv.obj (K⟦n⟧) ≅ (F.inv.obj K)⟦n⟧) :=
  let c (K : D) : F.obj (F.inv.obj K) ≅ K := F.asEquivalence.counitIso.app K
  ⟨F.preimageIso (c _ ≪≫ (shiftFunctor D n).mapIso (c K).symm ≪≫ (hF _ n).some.symm)⟩

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {P : ClassicalPrestack k}

omit [CharZero k] in
/-- **Derived inverse image along smooth maps** is left exact. -/
theorem isGE_derivedPullback {A B : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    [CommRing B] [Algebra k B] {f : A →ₐ[k] B} (hf : f.toRingHom.Smooth)
    {L : DerivedCategory (ModuleCat.{u} (differentialOperators k A))} {n : ℤ} (hL : L.IsGE n) :
    ((derivedPullback f).obj L).IsGE n := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  have : Algebra.Smooth A B := hf
  have : Module.Flat A B := inferInstance
  obtain ⟨_, _⟩ := SmoothCrystals.preservesFiniteLimits_colimits_inverseImage (k := k) (R := A)
    (S := B)
  obtain ⟨d⟩ := IsDerivedInverseImage.nonempty_iso_mapDerivedCategory
    (isInverseImageAlong_derivedPullback f)
  refine (DerivedCategory.isGE_iff _ n).2 fun i hi => ?_
  exact ((SmoothCrystals.inverseImage k A B).map_isZero
    ((DerivedCategory.isGE_iff _ n).1 hL i hi)).of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso (d.app L) ≪≫
        ((SmoothCrystals.inverseImage k A B).mapDerivedHomologyIso i).app L)

/-- The complexes of modules over the operators of crystals on the chart of a point. -/
abbrev sliceComplex (s : P.obj) [Algebra.Smooth k (P.p.obj s)] :
    Crystals (elementsPrestack P (coyoneda.obj (op s))) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k (P.p.obj s))) :=
  Crystals.toStable _ ⋙ chartOperators s

/-- The complexes of the translates of a crystal are the translates of its complex. -/
theorem nonempty_sliceComplex_shift_iso (s : P.obj) [Algebra.Smooth k (P.p.obj s)]
    (M : Crystals (elementsPrestack P (coyoneda.obj (op s)))) (n : ℤ) :
    Nonempty ((sliceComplex s).obj (M⟦n⟧) ≅ ((sliceComplex s).obj M)⟦n⟧) := by
  let T := Crystals.toStable (elementsPrestack P (coyoneda.obj (op s)))
  obtain ⟨h, h'⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec s)))
    (hD := isStableCategory_qcoh (elementsPrestack P (coyoneda.obj (op s))).deRham)
    (F := underlyingPullback (deRhamMap (chartToScheme P s)))
    (preservesSmallColimits_underlyingPullback_field _)
  obtain ⟨i⟩ := nonempty_inv_shift_iso (ofScheme s)
    (fun M n => ⟨((ofScheme s).commShiftIso n).app M⟩) (T.obj M) n
  obtain ⟨j⟩ := nonempty_toComplex_shift_iso s ((ofScheme s).inv.obj (T.obj M)) n
  exact ⟨(chartOperators s).mapIso ((T.commShiftIso n).app M) ≪≫ (toComplex s).mapIso i ≪≫ j⟩

/-- **The t-structure on the chart of a point.** -/
theorem exists_tStructure_chart (s : P.obj) [Algebra.Smooth k (P.p.obj s)] :
    ∃ σ : TStructure (Crystals (elementsPrestack P (coyoneda.obj (op s)))), ∀ n M,
      (σ.le n M ↔ ((sliceComplex s).obj M).IsLE n) ∧
      (σ.ge n M ↔ ((sliceComplex s).obj M).IsGE n) := by
  obtain ⟨t, ht⟩ := exists_tStructure_of_equivalence DerivedCategory.TStructure.t
    (sliceComplex s).inv (nonempty_inv_shift_iso _ (nonempty_sliceComplex_shift_iso s))
  refine ⟨t, fun n M => ?_⟩
  let e : (sliceComplex s).inv.obj ((sliceComplex s).obj M) ≅ M :=
    (sliceComplex s).asEquivalence.unitIso.symm.app M
  exact ⟨((t.le n).prop_iff_of_iso e).symm.trans ((ht _ n).1.trans ⟨fun h => ⟨h⟩, fun h => h.le⟩),
    ((t.ge n).prop_iff_of_iso e).symm.trans ((ht _ n).2.trans ⟨fun h => ⟨h⟩, fun h => h.ge⟩)⟩

/-- Maps from crystals in high degrees to crystals in low degrees on the chart of a point vanish. -/
theorem exists_forall_sliceComplex_eq_zero (s : P.obj) [Algebra.Smooth k (P.p.obj s)] :
    ∃ d : ℕ, ∀ {M N : Crystals (elementsPrestack P (coyoneda.obj (op s)))} {a b : ℤ}, b + d ≤ a →
      ((sliceComplex s).obj M).IsGE a → ((sliceComplex s).obj N).IsLE b → ∀ f : M ⟶ N, f = 0 := by
  obtain ⟨d, hd⟩ := exists_hasInjectiveDimensionLT_operators k (P.p.obj s)
  refine ⟨d, fun {M N a b} hab hM hN f => (sliceComplex s).map_injective ?_⟩
  have := subsingleton_hom_of_hasInjectiveDimensionLT d hab ((sliceComplex s).obj M)
    ((sliceComplex s).obj N) fun j => hd _
  exact Subsingleton.elim _ _

/-- **Crystals on the chart of a point** have finite dimension. -/
theorem exists_forall_chart_eq_zero (s : P.obj) [Algebra.Smooth k (P.p.obj s)] :
    ∃ d : ℕ, ∀ M N : Crystals (elementsPrestack P (coyoneda.obj (op s))),
      ((sliceComplex s).obj M).IsGE 0 → ((sliceComplex s).obj N).IsLE (-d) →
        ∀ f : M ⟶ N, f = 0 := by
  obtain ⟨d, hd⟩ := exists_forall_sliceComplex_eq_zero s
  exact ⟨d, fun M N => hd (neg_add_cancel _).le⟩

/-- The complexes of crystals that are pulled back to another chart are derived inverse images. -/
theorem nonempty_sliceComplex_chartMap {s c : P.obj} [Algebra.Smooth k (P.p.obj s)]
    [Algebra.Smooth k (P.p.obj c)] (g : s ⟶ c) :
    Nonempty (sliceComplex s ⋙ derivedPullback (P.p.map g).hom ≅
      Crystals.pull (chartMap g) ⋙ sliceComplex c) := by
  obtain ⟨i⟩ := nonempty_pull_toStable (chartMap g)
  obtain ⟨e⟩ := nonempty_chartPull_iso g
  exact ⟨Functor.isoWhiskerLeft (Crystals.toStable _) e ≪≫
    Functor.isoWhiskerRight i (chartOperators c)⟩

/-- **Direct images from a slice** to another chart raise degrees by a bounded number. -/
theorem exists_isLE_directImage {s s' : P.obj} [Algebra.Smooth k (P.p.obj s)]
    [Algebra.Smooth k (P.p.obj s')] (hs : ∀ z, HasCoproductAt (smoothMaps k) z s)
    {Γ : Crystals (elementsPrestack P (coyoneda.obj (op s))) ⥤ Crystals P}
    (adj : Crystals.pull (elementsProj P (coyoneda.obj (op s))) ⊣ Γ) :
    ∃ a : ℕ, ∀ (n : ℤ) M, ((sliceComplex s).obj M).IsLE n → ((sliceComplex s').obj
      ((Crystals.pull (elementsProj P (coyoneda.obj (op s')))).obj (Γ.obj M))).IsLE (n + a) := by
  obtain ⟨c, m, m', hm, hc⟩ := hs s'
  have : Algebra.Smooth k (P.p.obj c) := smooth_of_smooth_map hm
  have := (hasUniversalPoints_chartMap (Q := smoothMaps k) hm).isLeftAdjoint_pull
  let adj' := Adjunction.ofIsLeftAdjoint (Crystals.pull (chartMap m))
  have sq : IsCartesian (chartMap m') (chartMap m) (elementsProj P (coyoneda.obj (op s)))
      (elementsProj P (coyoneda.obj (op s'))) :=
    isPullback_pointsMap_chartMap fun f g => by simpa only [and_comm] using hc g f
  obtain ⟨e, -, -⟩ := (hasUniversalPoints_chart hs).exists_baseChange adj sq adj'
  obtain ⟨d, hd⟩ := exists_forall_sliceComplex_eq_zero c
  refine ⟨d, fun n M hM => ?_⟩
  have hN : ((sliceComplex c).obj ((Crystals.pull (chartMap m')).obj M)).IsLE n :=
    (isLE_derivedPullback _ hM).of_iso ((nonempty_sliceComplex_chartMap m').some.app M)
  refine DerivedCategory.IsLE.of_iso ((DerivedCategory.isLE_iff _ _).2 fun i hi =>
    DerivedCategory.isZero_homology_of_free_shift i fun φ => ?_)
      ((sliceComplex s').mapIso (e.app M).symm)
  -- maps out of the free module
  let F := ((DerivedCategory.singleFunctor (ModuleCat.{u} (differentialOperators k (P.p.obj s')))
    0).obj (ModuleCat.of _ (differentialOperators k (P.p.obj s'))))⟦-i⟧
  have hF : F.IsGE i := DerivedCategory.TStructure.t.isGE_shift _ 0 (-i) i
  let ε : (sliceComplex s').obj ((sliceComplex s').objPreimage F) ≅ F :=
    (sliceComplex s').objObjPreimageIso F
  have hF' : ((sliceComplex c).obj ((Crystals.pull (chartMap m)).obj
      ((sliceComplex s').objPreimage F))).IsGE i := by
    have := isGE_derivedPullback hm hF
    exact DerivedCategory.TStructure.t.isGE_of_iso (((derivedPullback _).mapIso ε).symm ≪≫
      (nonempty_sliceComplex_chartMap m).some.app _) i
  have h0 : (sliceComplex s').preimage (ε.hom ≫ φ) = 0 :=
    (adj'.homEquiv _ _).symm.injective ((hd (by omega) hF' hN _).trans
      (hd (by omega) hF' hN _).symm)
  rw [← cancel_epi ε.hom, ← (sliceComplex s').map_preimage (ε.hom ≫ φ), h0]
  simp

end SatakeTheory.Transforms

end
