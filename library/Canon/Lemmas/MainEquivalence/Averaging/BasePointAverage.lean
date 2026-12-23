import Canon.Lemmas.LanglandsSatake.Convolution.SatakeWindows
import Canon.Lemmas.LanglandsSatake.Level.Spreading
import Canon.Lemmas.MainEquivalence.Averaging.NonzeroAverage

/-!
# Averages of complexes with a fibre at the base point

A holonomic complex whose inverse image at a point is not zero receives a non-zero map from a shift
of the delta module there.  The delta module at the base point of the affine Grassmannian is
invariant under the arcs.  So complexes with a fibre at the base point have averages that are not
zero.

## Main results

* `SatakeTheory.MainEquivalence.exists_pushforward_structureSheaf_ne_zero`: maps from delta modules.
* `SatakeTheory.MainEquivalence.exists_forall_not_isZero_jetAverage`: averages.
-/

noncomputable section

universe w u v

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSatake DerivedGeometry
open ClassicalLanglands.ProperComparison

/-- Objects with an extraordinary fibre at a point receive maps from the constant object there. -/
theorem ClassicalLanglands.ProperComparison.Operations.exists_push_unitObject_ne_zero {k : Type u}
    [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)] [∀ X, HasShift (H X) ℤ]
    [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
    [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)
    {X : SmoothVariety k} (s : point ⟶ X) [IsClosedImmersion (toSchemeHom s)] {W : H X}
    (h : ¬ IsZero ((O.pull s).obj W)) :
    ∃ (n : ℤ) (φ : (O.push s).obj O.unitObject ⟶ W⟦n⟧), φ ≠ 0 := by
  by_contra! h0
  let N := (O.pull s).obj W
  let Q : ObjectProperty (H point) := (ObjectProperty.singleton N).shiftClosure ℤ
  obtain ⟨b⟩ := O.bangIsoPush_of_isClosedImmersion s
  have hQ : Q.leftOrthogonal O.unitObject := by
    rintro Y f ⟨Z, a, e, hZ⟩
    obtain rfl := (ObjectProperty.singleton_iff _ _).1 hZ
    let g := f ≫ e.hom ≫ ((O.pull s).commShiftIso a).inv.app W
    have hg : g = 0 := ((O.bangAdj s).homEquiv _ _).symm.injective
      ((cancel_epi (b.inv.app _)).1 ((h0 a _).trans (h0 a _).symm))
    exact (cancel_mono (e.hom ≫ ((O.pull s).commShiftIso a).inv.app W)).1 (hg.trans zero_comp.symm)
  exact h ((IsZero.iff_id_eq_zero N).2 (O.prop_point Q.leftOrthogonal hQ N (𝟙 N)
    (ObjectProperty.le_shiftClosure _ _ ((ObjectProperty.singleton_iff _ _).2 rfl))))

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- **Maps from the delta module at a point**: a holonomic complex with a fibre at the point
receives one. -/
theorem exists_pushforward_structureSheaf_ne_zero {Y : SmoothVariety k}
    {S : Over (Spec (CommRingCat.of k))} (hS : S = (point (k := k)).obj) [Smooth S.hom]
    (s : S ⟶ Y.obj) [IsClosedImmersion s.left]
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y.obj))}
    (hK : holonomicComplexes Y.obj K) (h : ¬ IsZero ((derivedInverseImage s).obj K)) :
    ∃ (n : ℤ) (φ : (DerivedCategory.singleFunctor _ 0).obj
      ((pushforwardDModule s).obj (DModule.structureSheaf S).obj) ⟶ K⟦n⟧), φ ≠ 0 := by
  subst hS
  obtain ⟨I⟩ := nonempty_holonomicInputs (k := k) holonomicPreservation.{w}
  let s' : point ⟶ Y := ObjectProperty.homMk s
  have := Y.property.1
  have : QuasiCompact (point (k := k)).obj.hom := (point (k := k)).property.2.2
  have : IsClosedImmersion (toSchemeHom s') := ‹IsClosedImmersion s.left›
  obtain ⟨n, φ, hφ⟩ := I.operations.exists_push_unitObject_ne_zero s' (W := ⟨K, hK⟩) fun h' =>
    h ((isZero_shriekPullback_iff s K).1 ((holonomicComplexes _).ι.map_isZero h'))
  obtain ⟨e⟩ := nonempty_directImage_singleObj_iso s (structureModule (point (k := k)).obj)
  let c := ((holonomicComplexes Y.obj).ι.commShiftIso n).app ⟨K, hK⟩
  refine ⟨n, e.inv ≫ (holonomicComplexes Y.obj).ι.map φ ≫ c.hom, fun h0 =>
    hφ (((holonomicComplexes Y.obj).ι.map_eq_zero_iff).1 ?_)⟩
  have h1 := (cancel_epi e.inv).1 (h0.trans comp_zero.symm)
  exact (cancel_mono c.hom).1 (h1.trans zero_comp.symm)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  [ConnectedSpace (PrimeSpectrum H)] (ρ : MatrixRealisation k H) {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X)

include hG P in
/-- **Averages of complexes with a fibre at the base point** are not zero, on all large ambients. -/
theorem exists_forall_not_isZero_jetAverage : ∃ N₀, ∀ N, N₀ ≤ N →
    ∀ K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))),
      holonomicComplexes (ρ.latticeAmbient N k) K →
        ¬ IsZero ((derivedInverseImage (ρ.loopPoint (K := k) N 1)).obj K) →
          ¬ IsZero ((jetAverage ρ N).obj K) := by
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  obtain ⟨A, -, -, n₀, hn₀⟩ := exists_delta_satakeLevel_zero ρ P hG
  obtain ⟨n₁, hn₁⟩ := A.property
  refine ⟨max n₀ n₁, fun N hN K hK h => ?_⟩
  obtain ⟨e⟩ := hn₀ N ((le_max_left _ _).trans hN)
  have hV := MatrixRealisation.IsSatakeModule.of_iso e (hn₁ N ((le_max_right _ _).trans hN))
  have hpt : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 _ := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  have : IsClosedImmersion (ρ.loopPoint (K := k) N 1).left := by
    have := ρ.isProper_latticeAmbient N k
    have : IsClosedImmersion ((ρ.loopPoint (K := k) N 1).left ≫ (ρ.latticeAmbient N k).hom) := by
      rw [Over.w]
      exact hpt ▸ inferInstanceAs (IsClosedImmersion (𝟙 (Spec (CommRingCat.of k))))
    exact IsClosedImmersion.of_comp _ (ρ.latticeAmbient N k).hom
  have : Smooth (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))).hom :=
    LanglandsSatake.smooth_rationalPoint
  obtain ⟨n, φ, hφ⟩ := exists_pushforward_structureSheaf_ne_zero (Y := ambientVariety ρ N)
    (S := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))) (congrArg Over.mk hpt)
    (ρ.loopPoint (K := k) N 1) hK h
  exact not_isZero_jetAverage ρ N hV.1 hV.2.2 hK hφ

end SatakeTheory.MainEquivalence

end
