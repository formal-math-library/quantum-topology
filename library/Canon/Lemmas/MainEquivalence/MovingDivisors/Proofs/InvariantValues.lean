import Canon.Lemmas.MainEquivalence.DegreeParts.ArrowsOfInvariants
import Canon.Lemmas.MainEquivalence.Families.Proofs.ActedValues
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.InvariantPairs

/-!
# The kernel of the value of a Hecke colour at the zeros of a section

The permutations of the labels act on the value of a Hecke colour at a crystal. Over the ordered
zeros of a section of a line the value is the image of the crystal under a kernel, and the
permutations act on it. So the invariants of the value are the image of the crystal under the
invariants of the kernel.

## Main result

* `SatakeTheory.MainEquivalence.exists_invariants_of_isActedValue`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral InfinityCat
open LanglandsTheory DerivedGeometry SSet SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd deRhamMap)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {L : StackLine (bunStack X (hopfGroup k H))} [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n : ℕ}
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀)
  {F : sheafColours (squareRootGerbe L).deRham}
  {v : Equiv.Perm (ULift.{u} (Fin (n + 1))) →
    (((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin (n + 1))))).deRham ⟶
      ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin (n + 1))))).deRham)}
  {hv : ∀ σ τ, v σ ≫ v τ = v (σ * τ)} {N : ActedSheaf hv}

/-- **The kernel of invariants**: over the ordered zeros of a section, the value of a Hecke colour
has a kernel `K` on which the permutations act. Its invariants `K'` are a labelled retract, and they
give the invariants of the value. -/
theorem exists_invariants_of_isActedValue (hA : IsActedValue hG hv₀ F N)
    (hH : HopfAlgebra.IsReductive k H) {S A : CommAlgCat.{u} k} [Algebra.FiniteType k S]
    [IsReduced S]
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
    [Mono (lift s.partToCurve s.partToBase)]
    {T U : Over (Spec (CommRingCat.of k))} {p : T ⟶ (algSpec (.of k)).obj (op S)}
    {y : ULift.{u} (Fin (n + 1)) → (T ⟶ X)} {a : Equiv.Perm (ULift.{u} (Fin (n + 1))) → (T ⟶ T)}
    (h : s.IsOrderedZeros p y a) (e : (algSpec (.of k)).obj (op A) ≅ T)
    {φ : (affineBase A).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
    {b : Equiv.Perm (ULift.{u} (Fin (n + 1))) →
      ((affineBase A).toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory)}
    (hφ : (affineMap φ).hom.toRingHom.Finite)
    (he : e.hom ≫ p = (algSpec (.of k)).map (affineMap φ).op)
    (hba : ∀ σ, e.hom ≫ a σ = (algSpec (.of k)).map (affineMap (b σ)).op ≫ e.hom)
    (hb₁ : b 1 = BasedFunctor.id _) (hb : ∀ σ τ, (b σ).comp (b τ) = b (σ * τ))
    (hbφ : ∀ σ, (b σ).comp φ = φ)
    (ht : ∀ {F : Type u} [Field F] [IsAlgClosed F] [Algebra k F]
      (x x' : (affineBase (.of k F)).toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory),
        x.comp φ = x'.comp φ → ∃ σ, x.comp (b σ) = x')
    {p' : U ⟶ (algSpec (.of k)).obj (op A)} {q : U ⟶ s.part}
    (hq : IsPullback q p' s.partToBase ((algSpec (.of k)).map (affineMap φ).op))
    (d : graphsComplement (fun i => e.hom ≫ y i) ≅ U)
    (hd : d.hom ≫ lift (q ≫ s.partToCurve) p' = graphsComplementι _) :
    ∃ (G : (fiberProduct φ (rootBase L S)).deRham ⟶
        ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin (n + 1))))).deRham)
      (_ : G ≫ Tori.bundlePart X (squareRootGerbe L) _ =
        deRhamMap (fiberProductSnd φ (rootBase L S)) ≫ deRhamMap (rootOver L))
      (_ : G ≫ Tori.tuplePart (squareRootGerbe L) _ =
        deRhamMap (fiberProductFst φ (rootBase L S)) ≫ pointsToScheme (𝟙 _) ≫
          _root_.MainEquivalence.tupleMap fun i => e.hom ≫ y i)
      (hvG : ∀ σ, deRhamMap (moveFirst (rootBase L S) (hbφ σ)) ≫ G = G ≫ v σ)
      -- the kernel
      (K : ActedSheaf (deRhamMap_moveFirst_comp hb hbφ
        (pairsToBase (p := s.partToBase) (v := s.partToCurve) L)))
      (_ : ∀ {K₀ : Type u} [Field K₀] [IsAlgClosed K₀] [Algebra k K₀]
        (x : (affineBase (.of k K₀)).toBasedCategory ⥤ᵇ
          (fiberProduct φ
            (pairsToBase (p := s.partToBase) (v := s.partToCurve) L)).toBasedCategory) (σ),
        x.comp (moveFirst (pairsToBase L) (hbφ σ)) = x →
          ∃ h, (colourPullback (deRhamMap x)).map (K.move σ).hom = eqToHom h)
      (_ : K.obj ≅ (colourPullback (deRhamMap ((coverLabels L (z := fun j => e.hom ≫ y ⟨j⟩) hq d.hom
        hd).chains (isStep_colourAction.{u} id)))).obj
          ((toSheafColours _).obj (hoObj (labelsChainSheaf hG id hv₀))))
      -- invariants
      (K' : sheafColours (rootedPairsOff L s.partToBase s.partToCurve).deRham)
      (κ : K.obj ⟶ (colourPullback (deRhamMap (fiberProductSnd φ (pairsToBase L)))).obj K')
      (Φ : sheafColours (squareRootGerbe (lineOver L S)).deRham)
      (ν : (N.pullback (deRhamMap_moveFirst_comp hb hbφ (rootBase L S)) G hvG).obj ⟶
        (colourPullback (deRhamMap (fiberProductSnd φ (rootBase L S)))).obj Φ)
      (η : (colourPullback (deRhamMap (fiberProductFst _ _))).obj
          ((colourPullback (deRhamMap (rootOver L))).obj F) ⊗ K' ⟶
        (colourPullback (deRhamMap (fiberProductSnd _ _))).obj Φ),
      IsUniversalInvariant (fun _ : Unit => K.toBase fun σ =>
        deRhamMap_moveFirst_snd (pairsToBase L) (hbφ σ)) (fun _ => κ) ∧
      IsLabelledRetract hG id hv₀ s K' ∧
      IsUniversalInvariant (fun _ : Unit =>
        (N.pullback (deRhamMap_moveFirst_comp hb hbφ (rootBase L S)) G hvG).toBase
          fun σ => deRhamMap_moveFirst_snd (rootBase L S) (hbφ σ)) (fun _ => ν) ∧
      (colourPullback (deRhamMap (fiberProductSnd _ _))).IsUniversalArrowTo η := by
  have hzb (σ : Equiv.Perm (ULift.{u} (Fin (n + 1)))) (j : ULift.{u} (Fin (n + 1))) :
      (algSpec (.of k)).map (affineMap (b σ)).op ≫ e.hom ≫ y j = e.hom ≫ y (σ j) := by
    rw [← Category.assoc, ← hba, Category.assoc, h.comp_zero]
  refine (hA hq d hd hb hbφ hzb).elim fun G h₁ => h₁.elim fun hG₁ h₂ => h₂.elim fun hG₂ h₃ =>
    h₃.elim fun hvG h₄ => h₄.elim fun K h₅ => h₅.elim fun hK h₆ => h₆.elim fun i h₇ =>
      h₇.elim fun η h₈ => ?_
  have hr : Prestack.IsUniversallyLeftAdjointable
      (deRhamMap (fiberProductSnd φ (pairsToBase (p := s.partToBase) (v := s.partToCurve) L))) :=
    isUniversallyLeftAdjointable_snd_of_finite inferInstance inferInstance hφ _
  obtain ⟨K', κ, hκ⟩ := K.exists_isUniversalInvariant
    (fun σ => deRhamMap_moveFirst_snd (pairsToBase L) (hbφ σ)) hr
  obtain ⟨Φ, ν, hν⟩ :=
    (N.pullback (deRhamMap_moveFirst_comp hb hbφ (rootBase L S)) G hvG).exists_isUniversalInvariant
      (fun σ => deRhamMap_moveFirst_snd (rootBase L S) (hbφ σ))
      (isUniversallyLeftAdjointable_snd_of_finite inferInstance inferInstance hφ _)
  have w : deRhamMap (coverSecond L φ) ≫ deRhamMap (fiberProductSnd φ (rootBase L S)) =
    deRhamMap (fiberProductSnd φ (pairsToBase (p := s.partToBase) (v := s.partToCurve) L)) ≫
      deRhamMap (fiberProductSnd _ _) :=
        (LanglandsTheory.deRhamMap_comp_eq _ _).trans (LanglandsTheory.deRhamMap_comp_eq _ _).symm
  obtain ⟨η₁, hη₁, -⟩ := ActedObject.exists_isUniversalArrowTo_invariants
    ((colourPullback_of_comp w).trans (colourPullback_comp rfl)) _ _ _ _ _ h₈.1 h₈.2
      (hκ.whiskerLeft _ hr _) hν
  have hK' : IsLabelledRetract hG id hv₀ s K' :=
    isLabelledRetract_of_isOrderedZeros (hb := hb) hG hv₀ hH inferInstance inferInstance h e he hba
      hq d.hom hd K i hκ hφ hb₁ ht
  exact ⟨G, hG₁, hG₂, hvG, K, hK, i, K', κ, Φ, ν, η₁, hκ, @hK', hν, hη₁⟩

end SatakeTheory.MainEquivalence

end
