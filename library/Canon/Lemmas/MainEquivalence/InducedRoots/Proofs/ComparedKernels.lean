import Canon.Lemmas.MainEquivalence.Deformations.Proofs.LinearSheaves
import Canon.Lemmas.MainEquivalence.HighestParts.OneLabelParts
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.DualPartSheaves
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.DualTransformations
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LeviSatake
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FactorKernels

/-!
# Kernels of representations and of their highest parts

Let `M` be a Levi subgroup of a reductive group `G`, with Satake functors that belong together.  A
graded representation of the dual group of `G` has a part of highest degree, a representation of the
dual group of `M`.  The kernels of the duals of both agree up to a shift, on the chains of bundles
of `M` that lose this degree.  The isomorphism is natural in the representations of one degree.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main result

* `MainEquivalence.nonempty_kernels_iso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory HopfAlgebra DerivedGeometry Opposite
  InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory SSet SatakeTheory FDComod
  SatakeTheory.MainEquivalence SatakeTheory.Tori
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh pullbackClass toPoint)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.CoarseFunctor (hoPull)
open SatakeTheory.Parabolic (fixedIdeal innerAction)
open TensorCat (IsSemisimple IsLocallyFinite)

namespace MainEquivalence

attribute [local instance] additiveColours

variable {k H H' Λ A A' Q : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)] [CommRing A'] [HopfAlgebra k A']
  [CommRing Q] [HopfAlgebra k Q] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H) (hH' : IsReductive k H')
  -- the Levi subgroup
  {P : Pinning k H Λ} {P' : Pinning k H' Λ} {μ : Λ →+ ℤ} {p : H →ₐc[k] H'}
  -- its dual group
  (hA : IsReductive k A) {T : BorelTorus k A (Module.Dual ℤ Λ)}
  {Pd : Pinning k A (Module.Dual ℤ Λ)} {Pd' : Pinning k A' (Module.Dual ℤ Λ)}
  {l : Module.Dual ℤ Λ →+ ℤ} (hl : T.IsDominant l) {π : A →ₐc[k] Q} {ι : Q →ₐc[k] A'}
  {ρ : A' →ₐc[k] Q} {ζ : A' →ₐc[k] AddMonoidAlgebra k ℤ} (hD : IsLeviDatum T.torus l π ι ρ ζ)
  (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (ι.comp π))
  (hT : Pd'.torus.comp (ι.comp π) = T.torus)
  (hpos : Pd'.positiveRoots = {α ∈ T.positiveRoots | l α = 0}) (hPd : Pd.torus = T.torus)
  (hPdl : Pd.IsDominant (-l)) (hPd' : Pd'.positiveRoots ⊆ Pd.positiveRoots)
  (hlρ : ∀ ν : Module.Dual ℤ Λ, ν (P.twoRho - P'.twoRho) = -l ν)
  {BG BM : Prestack k} {η : classifyingPoints k A ⟶ BG.obj} {η' : classifyingPoints k A' ⟶ BM.obj}
  -- the Satake functors
  {θ : X.left.Modules} {hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  (hS' : IsSatakeMap P'.toBorelTorus Pd'.toBorelTorus η' S')
  (h : IsLeviSatake P P' μ p Pd Pd' η η' θ S S')
  -- the lines
  {hp : ∀ a ∈ fixedIdeal (innerAction P.torus) μ, p a = 0}
  {L : StackLine (bunStack X (hopfGroup k H))} {L' : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor ((radicalLine _ hp hθ).tensor (radicalLine _ hp hθ)))
    (L.pullback (bunHopfMap X p)))
  {χ : RatioFamily.{u, u + 1} L} {χ' : RatioFamily.{u, u + 1} L'} {hχ : IsDetRatio χ}
  {hχ' : IsDetRatio χ'} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))}
  -- the degree of a chain
  {W : FDComod.{u, u} k H'} (hW : Module.finrank k W = 1)
  (hW' : weightSpace P'.torus W (P.twoRho - P'.twoRho) = ⊤)
  -- the kernels
  {s : ℕ} {e : Fin 1 → Fin s}
  {𝒦 : sheafColours (spreadPrestack X BG (Labels.{u} 0)) ⥤
    StableHomotopy (isStableCategory_qcoh (labelsActionFibre L e).deRham)}
  (h𝒦 : IsActionKernel hS.1.choose hG e 𝒦)
  {𝒦' : sheafColours (spreadPrestack X BM (Labels.{u} 0)) ⥤
    StableHomotopy (isStableCategory_qcoh (labelsActionFibre L' e).deRham)}
  (h𝒦' : IsActionKernel hS'.1.choose hG' e 𝒦')
  -- the dual sheaves
  {G : _} (hR : IsRealisation η G) {G' : _} (hR' : IsRealisation η' G')
  {V : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    T.torus)).FullSubcategoryᵒᵖ ⥤ sheafColours BG}
  (hV : AreDual (((levelRepresentations _).ι ⋙ corestrict (graphHom (.id k A) 1).toCoalgHom) ⋙
    hR.sheaves) V)
  {V' : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    T.torus)).FullSubcategoryᵒᵖ ⥤ sheafColours BM} (hV' : AreDual (D.functor ⋙ hR'.sheaves) V')
  -- the shifts
  {J : Discrete ℕ ⥤ sheafColours (Prestack.point k)}
  (hJ : ∀ (Y : Prestack k) (n : ℕ) (M N : Prestack.qcohHo.obj (op Y)),
    IsShift (Prestack.QCoh Y : SSet.{u + 1}) n M.as.as N.as.as →
      Nonempty ((toSheafColours Y).obj M ⊗ (colourPullback (toPoint Y)).obj (J.obj ⟨n⟩) ≅
        (toSheafColours Y).obj N)) (w : ℕ)

include hH hH' hA hl hD hT hpos hPd hPdl hPd' hlρ h hW hW' h𝒦 h𝒦' hR hR' hV hV' hJ

/-- **The kernels of an irreducible representation and of its highest part** agree on the chains
that lose the degree, up to a shift. -/
theorem nonempty_kernel_iso_of_simple
    (U : (ofDegreeProperty (boundedRepresentations
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)) w).FullSubcategory)
    (hU : Simple U.obj) :
    Nonempty ((hoPull (deRhamMap (losesDegreeι L' e W w))).obj (𝒦'.obj
        ((colourPullback (entryValue X BM ⟨0⟩)).obj
          (V'.obj (op ((degreeInclusion _ w ⋙ ofBounded _).obj U))))) ≅
      (hoPull (deRhamMap ((losesDegreeι L' e W w).comp (inducedFibre i _)))).obj (𝒦.obj
        ((colourPullback (entryValue X BG ⟨0⟩)).obj
          (V.obj (op ((degreeInclusion _ w ⋙ ofBounded _).obj U))) ⊗
            (colourPullback (toPoint _)).obj (J.obj ⟨w⟩)))) := by
  obtain ⟨V₀, V₀', ν, hV₀, hν, ⟨a⟩, ⟨a'⟩, hU⟩ :=
    exists_dualValues_iso hA hl hD D hT hpos hPd hPdl hPd' hR hR' hV hV' U hU
  let M := (colourPullback (entryValue X BG (⟨0⟩ : Labels.{u} 0))).obj
    (V.obj (op ((degreeInclusion _ w ⋙ ofBounded _).obj U)))
  let M' := (colourPullback (entryValue X BM (⟨0⟩ : Labels.{u} 0))).obj
    (V'.obj (op ((degreeInclusion _ w ⋙ ofBounded _).obj U)))
  let N := (colourPullback (toPoint (spreadPrestack X BG (Labels.{u} 0)))).obj (J.obj ⟨w⟩)
  have hMN := h𝒦.toSkeleton_withFactor hH hS.1 (fun Y => hJ Y w) M
  have hcl {Z : Prestack k} (f : Z ⟶ (labelsActionFibre L e).deRham) :
      toSkeleton ((toSheafColours Z).obj ((hoPull f).obj (𝒦.obj (M ⊗ N)))) =
        pullbackClass f (toSkeleton ((toSheafColours _).obj (𝒦.obj M))) *
          pullbackClass (toPoint Z) (toSkeleton (J.obj ⟨w⟩)) := by
    refine (Prestack.pullbackClass_sheafClass _ (𝒦.obj (M ⊗ N)).as.as).symm.trans
      ((congrArg (pullbackClass f) hMN).trans ?_)
    rw [map_mul, Prestack.pullbackClass_pullbackClass, Prestack.comp_toPoint]
  replace hcl := hcl (deRhamMap ((losesDegreeι L' e W w).comp (inducedFibre i _)))
  obtain ⟨B, c, hB, hc, hf⟩ := h𝒦.isActionKernelClass (leftFibrations_chains (X := X) hH).1 M
  have hv := isGivenByRepresentation_ofComodule (hR.isRepresentationClass_sheaves V₀)
    (hB.trans ((Tori.toSkeleton_colourPullback _ _).trans
      (congrArg (pullbackClass (entryValue X BG (⟨0⟩ : Labels.{u} 0)))
        (Prestack.toSkeleton_eq_toSkeleton_iff.2 ⟨a⟩))))
  rw [← hf] at hcl
  rcases hU with ⟨hU, hV₀', hν'⟩ | ⟨hU, hV₀'⟩
  · obtain ⟨B', c', hB', hc', hf'⟩ :=
      h𝒦'.isActionKernelClass (leftFibrations_chains (X := X) hH').1 M'
    have hv' := isGivenByRepresentation_ofComodule (hR'.isRepresentationClass_sheaves V₀')
      (hB'.trans ((Tori.toSkeleton_colourPullback _ _).trans
        (congrArg (pullbackClass (entryValue X BM (⟨0⟩ : Labels.{u} 0)))
          (Prestack.toSkeleton_eq_toSkeleton_iff.2 ⟨a'⟩))))
    refine Prestack.sheafClass_eq_iff.1 (Eq.trans ?_ hcl.symm)
    refine Eq.trans ?_ (h.pullbackClass_eq hW hW' i hG hG' hJ hV₀ hν hv hc e hV₀' hν'
      (hU.symm.trans (hlρ ν).symm) hv' hc').symm
    rw [hf']
    exact (Prestack.pullbackClass_sheafClass _ _).symm
  · have := h𝒦'.additive hH' hS'.1
    have := hD.finiteType
    have := hR'.additive_sheaves
    have := additive_colourPullback (entryValue X BM (⟨0⟩ : Labels.{u} 0))
    have hz : IsZero M' := ((hR'.sheaves ⋙ colourPullback (entryValue X BM
      (⟨0⟩ : Labels.{u} 0))).map_isZero ((IsZero.iff_id_eq_zero V₀').2
        (FDComod.hom_ext (LinearMap.ext fun v => hV₀'.elim _ _)))).of_iso
          ((colourPullback _).mapIso a')
    obtain ⟨C, hC⟩ := Prestack.exists_sheafClass_eq
      (pullbackClass (toPoint _) (toSkeleton (J.obj ⟨w⟩)))
    exact ⟨((𝒦' ⋙ hoPull (deRhamMap (losesDegreeι L' e W w))).map_isZero hz).iso
      (isZero_of_sheafClass_eq_mul (hcl.trans (congrArg₂ (· * ·)
        (Prestack.pullbackClass_sheafClass _ _) hC.symm))
          (h.isZero hW hW' i hG hG' hV₀ hν hv hc e ((hlρ ν).trans_lt hU)))⟩

/-- **The kernels of representations of one degree and of their highest parts** agree on the chains
that lose the degree, up to a shift. -/
theorem nonempty_kernels_iso :
    Nonempty ((degreeInclusion (boundedRepresentations
        ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)) w ⋙ ofBounded _).op ⋙ V' ⋙
          colourPullback (entryValue X BM (⟨0⟩ : Labels.{u} 0)) ⋙ 𝒦' ⋙
            hoPull (deRhamMap (losesDegreeι L' e W w)) ≅
      (degreeInclusion _ w ⋙ ofBounded _).op ⋙ V ⋙
        colourPullback (entryValue X BG (⟨0⟩ : Labels.{u} 0)) ⋙
          tensorRight ((colourPullback (toPoint _)).obj (J.obj ⟨w⟩)) ⋙ 𝒦 ⋙
            hoPull (deRhamMap ((losesDegreeι L' e W w).comp (inducedFibre i _)))) := by
  have : IsSemisimple (FDComod.{u, u} k A) := hA.isSemisimple_comod
  have : IsLocallyFinite k (FDComod.{u, u} k A) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun M N => inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
      hasFiniteLength := FDComod.hasFiniteLength }
  have := hD.finiteType
  have := hR.additive_sheaves
  have := hR'.additive_sheaves
  have := h𝒦.additive hH hS.1
  have := h𝒦'.additive hH' hS'.1
  have := additive_colourPullback (entryValue X BG (⟨0⟩ : Labels.{u} 0))
  have := additive_colourPullback (entryValue X BM (⟨0⟩ : Labels.{u} 0))
  have := monoidalPreadditive_colours (spreadPrestack X BG (Labels.{u} 0))
  refine nonempty_iso_of_areDual (fun U c => ?_) (fun U c => ?_) hV' hV (fun M c => ?_)
    (fun M c => ?_) w
    (nonempty_kernel_iso_of_simple hH hH' hA hl hD D hT hpos hPd hPdl hPd' hlρ hS hS' h i hW hW' h𝒦
      h𝒦' hR hR' hV hV' hJ w)
  · exact (congrArg hR'.sheaves.map ((D.functor.map_smul c (𝟙 U)).trans
      (congrArg (c • ·) (D.functor.map_id U)))).trans (hR'.map_smul_id _ c)
  · exact (congrArg hR.sheaves.map (FDComod.hom_ext rfl)).trans (hR.map_smul_id _ c)
  · refine (congrArg (𝒦' ⋙ hoPull (deRhamMap (losesDegreeι L' e W w))).map
      (colourPullback_map_colourScalar (entryValue X BM (⟨0⟩ : Labels.{u} 0)) M c)).trans
        ((congrArg (hoPull (deRhamMap (losesDegreeι L' e W w))).map
          (h𝒦'.map_colourScalar hH' hS'.1 hS'.2.1 _ c)).trans ?_)
    exact ((hoPull _).map_smul c (𝟙 _)).trans (congrArg (c • ·) (CategoryTheory.Functor.map_id _ _))
  · refine (congrArg (tensorRight ((colourPullback (toPoint _)).obj (J.obj ⟨w⟩)) ⋙ 𝒦 ⋙
      hoPull (deRhamMap ((losesDegreeι L' e W w).comp (inducedFibre i _)))).map
      (colourPullback_map_colourScalar (entryValue X BG (⟨0⟩ : Labels.{u} 0)) M c)).trans
        ((congrArg (𝒦 ⋙ hoPull (deRhamMap ((losesDegreeι L' e W w).comp (inducedFibre i _)))).map
          (colourScalar_whiskerRight _ _ c)).trans
          ((congrArg (hoPull (deRhamMap ((losesDegreeι L' e W w).comp (inducedFibre i _)))).map
            (h𝒦.map_colourScalar hH hS.1 hS.2.1 _ c)).trans ?_))
    exact ((hoPull _).map_smul c (𝟙 _)).trans (congrArg (c • ·) (CategoryTheory.Functor.map_id _ _))

end MainEquivalence

end
