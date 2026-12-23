import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.LabelEdges
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.RetractSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.RetractNearPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.HalfTwistedSystems

/-!
# Sections of colours of half-twisted crystals come from local systems

A compact half-twisted crystal on the stack of bundles turns every half-twisted crystal `F` into a
sheaf over the Ran space.  The sections of this sheaf over framed local systems come from the local
systems, and near a point the sheaf is a direct summand of them.  So the section of colours of `F`
is a direct summand of one from the spectral family, and hence comes from the spectral family.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.map_mem_fibrewiseImage_halfTwisted`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet LanglandsSpectral
  ClassicalLanglands LanglandsTheory SatakeTheory.ModuleFibre

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- **The sections of colours of half-twisted crystals** come from the spectral family. -/
theorem map_mem_fibrewiseImage_halfTwisted {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
    [Algebra.Smooth k Hd] [ConnectedSpace (PrimeSpectrum Hd)] {Λ : Type u} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ}
    {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)} {BG : Prestack k}
    {η : classifyingPoints k Hd ⟶ BG.obj}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    {t : newColours (representationFamily.proj X BG) ⟶ representationFamily X BG}
    {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌} (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η) (hdet : IsDetLine L)
    (hLS : (localSystems X BG).IsPerfectArtinStack) (hS : IsSatakeMap P Pd η S)
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
    (hA : SSet.IsCardinalCompact.{u} Cardinal.aleph0 A)
    (ht : t ≫ representationFamily.proj X BG =
      pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast)
    (ht' : IsTransportOf (representationFamily.proj X BG) LabelledOperator.coloursIso.hom
      (pullback.snd _ _) (pullback.fst _ _) t)
    (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (YA : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ A))
    (YB : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X BG))
    (hYB : YB.orbit = evaluationOrbit x₀ ht) (F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌) :
    YA.map.app _ (i.app _ F).1 ∈ fibrewiseImage (SectionFamily.proj _ _) YB.map := by
  obtain ⟨hL, hC⟩ := leftFibrations_chains (X := X) hG
  have hF := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have : InnerFibration (plainProj (satakeFamily.proj hχ S)) :=
    (IsCoCartesianFibration.of_isPullback (.of_hasPullback _ _)
      (isCoCartesianFibration_satakeFamily hχ hS.1 (hC L χ hχ) hL hF)).1
  obtain ⟨μ, hμ⟩ := YA.exists_ranSheaves ht ht' i fun f e hef he =>
    isCoCartesianEdge_adjoint_of_labels hS.1 hS.2.1 (hC L χ hχ) hL hF YA _ he hef
  let x : (Prestack.algebraPoints X).sections := ⟨fun _ => Over.mkIdTerminal.from _ ≫ x₀, fun _ =>
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x₀) (Over.mkIdTerminal.hom_ext _ _))⟩
  obtain ⟨Q, ⟨ε, hε⟩, M, θ, hθ⟩ := exists_systems x hG hGd hη hdet hS hi hA ht ht' YA hμ F
  obtain ⟨r⟩ := FramedFamily.nonempty_retract_restriction hGd hη x (allSpreadIso X BG).hom hε
  obtain ⟨d, ⟨r'⟩⟩ := exists_retract_sections hG hGd hη hLS hS ht ht' x₀ YA YB hYB hμ x r θ hθ
  exact mem_fibrewiseImage_of_retract YB (isFullyFaithful_evaluationEmbedding x₀
    (isEquivalenceOver_coloursLast ht ht') YB hYB.symm hη hLS _) r'

end SatakeTheory.CoarseFunctor

end
