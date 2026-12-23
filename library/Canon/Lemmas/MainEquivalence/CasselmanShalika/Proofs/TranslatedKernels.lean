import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.SatakeConvolution
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.WhittakerCrystals
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Translations
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FramedKernels
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LinearKernels

/-!
# Convolution keeps equivariance

A loop changes the frame off the point, so the crystals of the Satake category on pairs of points of
the affine Grassmannian do not see translations of both points.  Hence convolution commutes with
translations.  It is linear over the parameters of a family of loops, so it keeps crystals that a
translation multiplies with a sheaf of the parameters.

## Main results

* `SatakeTheory.MainEquivalence.HasKernel.nonempty_translate_iso`: translations.
* `SatakeTheory.MainEquivalence.IsEquivariantCrystal.isConvolution`: equivariant crystals.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsSpectral HopfAlgebra AlgebraicGeometry
  SatakeTheory.OneLabel LanglandsStatement
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap)

namespace SatakeTheory.MainEquivalence

/-- One of two places is the other one. -/
theorem finSuccEquiv'_symm_comp_some (i : Fin 2) : (finSuccEquiv' i).symm ∘ some = ![i.rev] := by
  funext j
  obtain rfl := Subsingleton.elim j 0
  fin_cases i <;> rfl

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {i : Fin 2}
  {Φ : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}
  {W : sheafColours (framedChains k H 1).deRham}

include hH

/-- **Convolution commutes with translations**, and with sheaves of their parameters. -/
theorem HasKernel.nonempty_translate_iso {S : sheafColours (loopPrestack k H (Fin 2)).deRham}
    (hΦ : HasKernel (deRhamMap (framedRestrict k H ![i])) (deRhamMap (framedRestrict k H ![i.rev]))
      ((colourPullback (deRhamMap (lastPair k H))).obj S) Φ)
    {Z : ClassicalPrestack k} (v : LoopFamily H Z) {N : sheafColours Z.deRham}
    (e : (colourPullback (deRhamMap (v.translate 1))).obj W ≅
      (colourPullback (deRhamMap (prodFst Z _))).obj N ⊗
        (colourPullback (deRhamMap (prodSnd Z _))).obj W) :
    Nonempty ((colourPullback (deRhamMap (v.translate 1))).obj (Φ.obj W) ≅
      (colourPullback (deRhamMap (prodFst Z _))).obj N ⊗
        (colourPullback (deRhamMap (prodSnd Z _))).obj (Φ.obj W)) := by
  have := hH.1
  have : Algebra.FiniteType k H := inferInstance
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have w {A B C B' : ClassicalPrestack k} {F : A.toBasedCategory ⥤ᵇ B.toBasedCategory}
      {G : B.toBasedCategory ⥤ᵇ C.toBasedCategory} {F' : A.toBasedCategory ⥤ᵇ B'.toBasedCategory}
      {G' : B'.toBasedCategory ⥤ᵇ C.toBasedCategory} (h : F.comp G = F'.comp G') :
      deRhamMap F ≫ deRhamMap G = deRhamMap F' ≫ deRhamMap G' := by
    rw [LanglandsTheory.deRhamMap_comp_eq, LanglandsTheory.deRhamMap_comp_eq, h]
  have hb := isUniversallyLeftAdjointable_framedRestrict hH _ (finSuccEquiv'_symm_comp_some i) 0
  have hb' := ClassicalPrestack.leftFibrations_points_deRhamMap _
    (leftFibrations_framedRestrict (k := k) (H := H) _ (finSuccEquiv'_symm_comp_some i))
  have sq := ClassicalPrestack.isPullback_points_deRhamMap
    (isPullback_mapTimes (v.isPullback_translate 2) (v.isPullback_translate 1)
      (v.translate_framedRestrict ![i.rev])) (w (v.translate_framedRestrict ![i.rev]))
  have sq' := ClassicalPrestack.isPullback_points_deRhamMap
    (isPullback_mapTimes (F := framedRestrict k H ![i.rev])
      (LanglandsTheory.isPullback_pointsMap_prod Z _) (LanglandsTheory.isPullback_pointsMap_prod Z _)
        rfl) (w rfl)
  have hc := hb.of_isPullback hb' sq'
  obtain ⟨Ψ, hΨ⟩ := exists_hasKernel (deRhamMap (mapTimes Z (framedRestrict k H ![i]))) hc
    ((colourPullback (deRhamMap (prodSnd Z _))).obj
      ((colourPullback (deRhamMap (lastPair k H))).obj S))
  obtain ⟨t⟩ := nonempty_colourPullback_iso (v.toTranslate 2)
  rw [← lastPair_eq_pointsToLoops] at t
  obtain ⟨p⟩ := hΦ.nonempty_iso_pullback hΨ hb hb' sq (w (v.translate_framedRestrict ![i]))
    (eqToIso (colourPullback_deRhamMap_comp_obj _ _ S).symm ≪≫ (t.app S).symm ≪≫
      eqToIso (colourPullback_deRhamMap_comp_obj _ _ S))
  obtain ⟨q⟩ := hΦ.nonempty_iso_pullback hΨ hb hb' (x := deRhamMap (prodSnd Z _)) sq' (w rfl)
    (Iso.refl _)
  obtain ⟨l⟩ := hΨ.nonempty_tensorLeft_iso hc (c := deRhamMap (prodFst Z _))
    (c' := deRhamMap (prodFst Z _)) (w rfl) N
  exact ⟨p.app W ≪≫ Ψ.mapIso e ≪≫ l.app _ ≪≫ whiskerLeftIso _ (q.app W).symm⟩

/-- **Convolution keeps equivariance.** -/
theorem IsEquivariantCrystal.isConvolution {ι : Type u} {Y Y' : Type*} [AddCommGroup Y]
    [AddCommGroup Y'] {D : CellDatum k H ι Y Y'} {b : D.P.Base} {m : ι → ℤ}
    {e : sheafColours (affineLine k).deRham} (hW : IsEquivariantCrystal D b m e W)
    {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    {P : BorelTorus k H X} {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
    {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
      (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP} {V : ρ.SatakeCategory P}
    (hΦ : IsConvolution L V i Φ) : IsEquivariantCrystal D b m e (Φ.obj W) := fun j n hj =>
  let ⟨t⟩ := hW j n hj
  hΦ.nonempty_translate_iso hH (rootLine D j n) t

end SatakeTheory.MainEquivalence

end
