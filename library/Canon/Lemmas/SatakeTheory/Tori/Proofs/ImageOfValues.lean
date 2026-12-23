import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ReductiveFamily
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TorusGenerators
import Canon.Lemmas.SatakeTheory.Tori.Proofs.ColourValues
import Canon.Lemmas.SatakeTheory.Tori.Proofs.ModuleImage
import Canon.Lemmas.SatakeTheory.Tori.Proofs.TorusImage

/-!
# The family of a Satake map lies in the image of the spectral family

The family over the sources of a Satake map of a torus and the spectral family embed in the sections
of colours.  If the values at characters agree, every object of the first lies in the image of the
second.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.Tori.map_mem_fibrewiseImage_of_values`: the image contains the family.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory HopfAlgebra DerivedGeometry.Prestack LanglandsTheory.ModuleLabels
  LanglandsTheory.BunPicard AlgebraicGeometry.TrivialisedTorsor
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **The family of a Satake map lies in the image of the spectral family** among sections of
colours, if the values at characters agree. -/
theorem map_mem_fibrewiseImage_of_values (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
    (hT : Function.Injective P.torus) (hdet : IsDetLine L) (hS : IsSatakeMap P Pd η S)
    {Λ' : Type u} [AddCommGroup Λ'] {ψ : Multiplicative Λ' →* (SheafClasses BG)ˣ}
    (hψ : HasWeights BG fun l : Λ' => (ψ (.ofAdd l)).val)
    (hψc : ∀ l, (ψ l).val ∈ connectiveClasses BG) {r : ℕ}
    (ed : Hd ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))
    (hW : IsPerfectArtinStack (localSystems X BG))
    {D : ∀ n, (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
      fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (HeckeActionOperad.moduleObject n))}
    (hD : ∀ n, IsEquivalence (D n))
    (hDc : ∀ {m n} (f : HeckeActionOperad.moduleObject m ⟶ HeckeActionOperad.moduleObject n),
      Carries (satakeFamily.proj hχ S) f (D m) (underlyingPullback
        (tupleChange X BG fun i : ULift.{u} (Fin m) => ULift.up (f.label i.down)) ≫ D n))
    {YA : ColourEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S)}
    (hV : HasCharacterValues ψ D YA)
    {YB : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X BG)}
    (hff : ∀ s, InfinityCat.IsFullyFaithful (InfinityCat.fibreMap YB.map YB.map_proj s))
    (hVB : HasRestrictionValues (fromTupleSheaves X BG) YB)
    (hYA : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
      IsCoCartesianEdge (SectionFamily.proj _ _) (YA.map.app _ e))
    (hYB : ∀ e, IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) e →
      IsCoCartesianEdge (SectionFamily.proj _ _) (YB.map.app _ e))
    (x₀ : point k ⟶ tuplesDeRham X (Labels.{u} 0)) (x) :
    YA.map.app _ x ∈ fibrewiseImage (SectionFamily.proj _ _) YB.map := by
  have : Algebra.Smooth k Hd := hGd.1
  have : Algebra.FiniteType k Hd := inferInstance
  obtain ⟨hlocal, hglobal⟩ := leftFibrations_chains (X := X) hG
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have : InnerFibration (plainProj (satakeFamily.proj hχ S)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _)
      (isCoCartesianFibration_satakeFamily hχ hS.1 (hglobal L χ hχ) hlocal hA)).1
  have : InnerFibration (plainProj (spectralFamily.proj X BG)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _)
      (SpectralFibration.isCoCartesianFibration_spectralFamily X BG)).1
  have hDB := isEquivalence_fromTupleSheaves X BG
  have hcol : ∀ n, IsClosedUnderSmallColimits.{u} (fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} n)) : SSet.{u + 1})
      {x | YA.map.app _ x.1 ∈ fibrewiseImage (SectionFamily.proj _ _) YB.map} := fun n =>
    isClosedUnderSmallColimits_map_satakeFamily hS.1 (hglobal L χ hχ) hlocal hA YA YB (hff _)
      (preservesSmallColimits_map_spectralFamily YB hη hW fun {m} l {E} hE =>
        hVB.exists_values hDB l hE)
      fun T hT => hasParts_of_values YA YB hη hGd hW hψ
        (fun {s m} l {E} hE => hVB.exists_values hDB l hE)
        (fun {s m} l {E} hE _ hq {T} hT c {O} hO => hV.exists_equivalence hD hDB
          (hVB.hasCharacterValues hDB) l hE hq hT c hO) T hT
  exact map_mem_fibrewiseImage_satakeFamily hS.1 (hglobal L χ hχ) hlocal hA hS.2.1
    (fun n => generatesUnderColimits_pointsStack hT hdet _) YA YB hYA hYB (fun n => hcol (n + 1)) (fun x => map_mem_fibrewiseImage_module hη ψ hψ
      (isCoCartesianFibration_satakeFamily hχ hS.1 (hglobal L χ hχ) hlocal hA) hD hDc YA
      (fun {m} l {E} hE {M} hM c => hV.nonempty_iso hD l hE hM c) YB
      (fun {m} l {E} hE {M} hM => hVB l hE hM) hGd hψc hW x₀ ed (hcol 0) x) x

end SatakeTheory.Tori
