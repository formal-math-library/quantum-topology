import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.CodimCharts
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.AffineComplexes
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartValues
import Canon.Lemmas.SatakeTheory.Values.Proofs.StandardPoints

/-!
# Cohomology of crystals at smooth charts

The complex of modules of a coconnective crystal at a smooth chart of dimension `d` has no
cohomology below `d`.  The cohomology of a complex of modules is seen after inverse image along
smooth faithfully flat maps.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isZero_homology_of_mem_perverseCoconnective`: coconnective
  crystals.
* `SatakeTheory.CoarseFunctor.Joint.isZero_homology_derivedPullback_iff`: inverse images.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits SSet DerivedGeometry LanglandsStatement
  DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack DerivedGeometry.SmoothCrystals
open DerivedCategory (homologyFunctor)
open LanglandsTheory (CrystalPoint hasFiniteRationalFibres_of_epi)
open LanglandsTheory.CrystalPoint (dgPoint ofReductionPoint)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k]

section Charts

variable [CharZero k] {X : ClassicalPrestack k} (w : X.obj) [Algebra.Smooth k (X.p.obj w)]

/-- The point over the reduction is an image along an epimorphism. -/
theorem exists_epi_smoothPoint : ∃ m : w ⟶ (smoothPoint w).pt, Epi (X.p.map m) := by
  let y := ((ofReductionPoint (pointSpec w)).obj (spectrumPoint k (X.p.obj w))).pt
  let z := (sliceSection X (𝟙 (pointSpec w))).obj y
  refine ⟨z.2.down, ?_⟩
  have h : (sliceToScheme X (𝟙 (pointSpec w))).obj z = y :=
    Functor.congr_obj (sliceSection_comp X (𝟙 (pointSpec w))) y
  have hs : IsIso (spectrumPoint k (X.p.obj w)).2 :=
    have : IsIso ((Over.forget _).map (spectrumPoint k (X.p.obj w)).2) :=
      isIso_spectrumPoint k (X.p.obj w)
    isIso_of_reflects_iso (spectrumPoint k (X.p.obj w)).2 (Over.forget _)
  have hy : IsIso y.2 := @IsIso.comp_isIso _ _ _ _ _ _ _ (inferInstanceAs (IsIso
    ((algSpec (.of k)).map ((resolvedReductionIso k).inv.app _).op))) hs
  have hz : IsIso ((sliceToScheme X (𝟙 (pointSpec w))).obj z).2 := h.symm ▸ hy
  have hz' : IsIso ((algSpec (.of k)).map (X.p.map (Y := z.1) z.2.down).op) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ _ (𝟙 (pointSpec w)) inferInstance hz
  have := (algSpec.fullyFaithful (R := .of k)).isIso_of_isIso_map (X.p.map (Y := z.1) z.2.down).op
  have := isIso_of_op (X.p.map (Y := z.1) z.2.down)
  exact inferInstanceAs (Epi (X.p.map (Y := z.1) z.2.down))

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Coconnective crystals at smooth charts**: the complex of modules of a coconnective crystal at
a point over a smooth domain of dimension `d`, with finitely many rational points over each point,
has no cohomology below `d`. -/
theorem isZero_homology_of_mem_perverseCoconnective [IsAlgClosed k] [IsDomain (X.p.obj w)]
    (hw : HasFiniteRationalFibres X w) {d n : ℕ} (hd : ringKrullDim (X.p.obj w) = d)
    (c : CoordinateSystem k (X.p.obj w) (Fin n))
    {F : StableHomotopy (isStableCategory_qcoh X.deRham)} (hF : F.as.as ∈ perverseCoconnective X)
    {i : ℤ} (hi : i < d) : IsZero ((homologyFunctor _ i).obj ((chartComplex w).obj F)) := by
  obtain ⟨m, hm⟩ := exists_epi_smoothPoint w
  have h := (homologyVanishes_smoothPoint_iff w c F (-i)).1 ((mem_perverseCoconnective_iff _).1 hF
    (smoothPoint w) ‹_› ‹_› (hasFiniteRationalFibres_of_epi m hw) d hd (-i) (neg_lt_neg hi))
  rwa [neg_neg] at h

end Charts

attribute [local instance] functionsModule

/-- **Cohomology is seen after smooth faithfully flat inverse image.** -/
theorem isZero_homology_derivedPullback_iff {R S : Type u} [CommRing R] [Algebra k R]
    [Algebra.Smooth k R] [CommRing S] [Algebra k S] [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] {f : R →ₐ[k] S}
    (hs : f.toRingHom.Smooth) (hf : f.toRingHom.FaithfullyFlat)
    (K : DerivedCategory (ModuleCat.{u} (differentialOperators k R))) (i : ℤ) :
    IsZero ((homologyFunctor _ i).obj ((derivedPullback f).obj K)) ↔
      IsZero ((homologyFunctor _ i).obj K) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k R S := .of_algebraMap_eq fun c => (f.commutes c).symm
  have : Algebra.Smooth R S := hs
  have : Module.FaithfullyFlat R S := hf
  obtain ⟨_, _⟩ := preservesFiniteLimits_colimits_inverseImage (k := k) (R := R) (S := S)
  obtain ⟨d⟩ := IsDerivedInverseImage.nonempty_iso_mapDerivedCategory
    (isInverseImageAlong_derivedPullback f)
  rw [((homologyFunctor _ i).mapIso (d.app K) ≪≫
    ((inverseImage k R S).mapDerivedHomologyIso i).app K).isZero_iff,
    ModuleCat.isZero_iff_subsingleton, ModuleCat.isZero_iff_subsingleton]
  exact Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right R S

end SatakeTheory.CoarseFunctor.Joint

end
