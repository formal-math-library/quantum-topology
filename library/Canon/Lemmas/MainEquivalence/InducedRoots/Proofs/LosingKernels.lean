import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SheafFunctor
import Canon.Lemmas.MainEquivalence.HighestParts.SummedMaps
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.HighestLosses
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingCrystals

/-!
# Kernels of representations on the chains that lose their degree

Let `M` be a reductive group with a character, and let irreducible representations of its dual group
have highest weights with the value `w` at the character.  The kernels by which their colours act
vanish off the chains that lose the degree `w`.  So the maps to and from these kernels are maps on
these chains, and this holds for the sums of such kernels.

## Main results

* `MainEquivalence.IsActionKernel.losesDegree_of_not_vanishesAt`: irreducible representations.
* `MainEquivalence.bijective_hoPull_of_degree`, `MainEquivalence.injective_hoPull_of_degree`: maps
  from and to the kernels.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits HopfAlgebra DerivedGeometry Opposite InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory SSet SatakeTheory TensorCat
  SatakeTheory.MainEquivalence SatakeTheory.CoarseFunctor ClassicalLanglands
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Tori (entryValue)

namespace MainEquivalence

variable {k H' Λ A A' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [CommRing A] [HopfAlgebra k A]
  [CommRing A'] [HopfAlgebra k A'] [ConnectedSpace (PrimeSpectrum A')] (hH' : IsReductive k H')
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hA' : IsReductive k A') {P' : Pinning k H' Λ} {Pd' : Pinning k A' (Module.Dual ℤ Λ)}
  (hdual' : P'.IsDual Pd')
  {BM : Prestack k} {η' : classifyingPoints k A' ⟶ BM.obj} (hη' : IsClassifyingStack k A' η')
  -- a character
  {W : FDComod.{u, u} k H'} (hW : Module.finrank k W = 1) {ξ : Λ}
  (hW' : FDComod.weightSpace P'.torus W ξ = ⊤)
  {L' : StackLine (bunStack X (hopfGroup k H'))} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))}
  -- the Satake functor and its kernels
  {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  (hS' : IsSatakeMap P'.toBorelTorus Pd'.toBorelTorus η' S')
  {hp : S' ≫ automorphicFamily.proj k H' X = representationFamily.proj X BM} {s : ℕ}
  {e : Fin 1 → Fin s} {𝒦 : sheafColours (spreadPrestack X BM (Labels.{u} 0)) ⥤
    StableHomotopy (isStableCategory_qcoh (labelsActionFibre L' e).deRham)}
  (h𝒦 : IsActionKernel hp hG' e 𝒦)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H' X)))

include hH' hA' hdual' hη' hW hW' hS' h𝒦 hL

/-- **The kernel of an irreducible representation** vanishes at the chains that do not lose the value
of its highest weight. -/
theorem IsActionKernel.losesDegree_of_not_vanishesAt {V : FDComod.{u, u} k A'} [Simple V]
    {ν : Module.Dual ℤ Λ} (hν : Pd'.IsHighestWeight V ν) {B : sheafColours BM}
    (hB : IsRepresentationClass η' (degreeZero V) (toSkeleton B)) {q : (labelsActionFibre L' e).obj}
    (hq : IsField ((labelsActionFibre L' e).p.obj q)) (hf : ¬ VanishesAt (toSkeleton
      ((toSheafColours _).obj (𝒦.obj ((colourPullback (entryValue X BM ⟨0⟩)).obj B)))) q) :
    losesDegree L' e W (ν ξ) q := by
  have h : IsHighestKernel Pd'.toBorelTorus η' S' hG' e (fun _ => ν) (toSkeleton
      ((toSheafColours _).obj (𝒦.obj ((colourPullback (entryValue X BM ⟨0⟩)).obj B)))) := by
    refine ⟨fun _ => toSkeleton B, fun _ => ⟨V, inferInstance, hν, hB⟩, ?_⟩
    rw [Fin.prod_univ_one, ← Tori.toSkeleton_colourPullback]
    exact h𝒦.isActionKernelClass hL _
  have h' := h.losesDegree_sum hH' hA' hdual' hη' hW hq hW' hS' hf
  rwa [Fin.sum_univ_one] at h'

attribute [local instance] additiveColours

variable {ψ : A →ₐc[k] AddMonoidAlgebra k ℤ} {G' : _} (hR' : IsRealisation η' G')
  {V' : (levelRepresentations ψ).FullSubcategoryᵒᵖ ⥤ sheafColours BM} [𝒦.Additive] {w : ℕ}
  (h : ∀ U : (ofDegreeProperty (boundedRepresentations ψ) w).FullSubcategory, Simple U.obj →
    ∃ (V : FDComod.{u, u} k A') (ν : Module.Dual ℤ Λ),
      Nonempty (V'.obj (op ((degreeInclusion _ w ⋙ ofBounded ψ).obj U)) ≅ hR'.sheaves.obj V) ∧
      (ν ξ = w ∧ Simple V ∧ Pd'.IsHighestWeight V ν ∨ Subsingleton V))

include h

/-- The kernels of irreducible representations of one degree vanish at the chains that do not lose
it. -/
theorem losesDegree_or_isZero_of_degree (U : (ofDegreeProperty (boundedRepresentations ψ)
      w).FullSubcategory) (hU : Simple U.obj) :
    (∀ q, IsField ((labelsActionFibre L' e).p.obj q) → ¬ VanishesAt (toSkeleton
        ((toSheafColours _).obj (𝒦.obj ((colourPullback (entryValue X BM ⟨0⟩)).obj
          (V'.obj (op ((degreeInclusion _ w ⋙ ofBounded ψ).obj U))))))) q →
      losesDegree L' e W w q) ∨
      IsZero (𝒦.obj ((colourPullback (entryValue X BM ⟨0⟩)).obj
        (V'.obj (op ((degreeInclusion _ w ⋙ ofBounded ψ).obj U))))) := by
  obtain ⟨V, ν, ⟨i⟩, ⟨hw, _, hν⟩ | hV⟩ := h U hU
  · exact .inl fun q hq hf => hw ▸ h𝒦.losesDegree_of_not_vanishesAt hH' hA' hdual' hη' hW hW' hS' hL
      hν (Prestack.toSkeleton_eq_toSkeleton_iff.2 ⟨i⟩ ▸ hR'.isRepresentationClass_sheaves V) hq hf
  · have : Algebra.Smooth k A' := hA'.1
    have := hR'.additive_sheaves
    have := additive_colourPullback (entryValue X BM (⟨0⟩ : Labels.{u} 0))
    have hV₀ : IsZero V := (IsZero.iff_id_eq_zero V).2
      (FDComod.hom_ext (LinearMap.ext fun x => Subsingleton.elim _ _))
    have h₀ : IsZero (V'.obj (op ((degreeInclusion _ w ⋙ ofBounded ψ).obj U))) :=
      (hR'.sheaves.map_isZero hV₀).of_iso i
    have h₁ := (colourPullback (entryValue X BM (⟨0⟩ : Labels.{u} 0))).map_isZero h₀
    have h₂ := 𝒦.map_isZero h₁
    exact .inr h₂

variable [IsLocallyFinite k (FDComod.{u, u} k A)] [IsSemisimple (FDComod.{u, u} k A)] [V'.Additive]
  (hP : IsSeenAtFields (labelsActionFibre L' e))
  (U : (ofDegreeProperty (boundedRepresentations ψ) w).FullSubcategory)
  (Z : StableHomotopy (isStableCategory_qcoh (labelsActionFibre L' e).deRham))

include hP

/-- **Maps out of the kernels of representations of one degree** are their restrictions to the
chains that lose this degree. -/
theorem bijective_hoPull_of_degree :
    Function.Bijective ((hoPull (deRhamMap (losesDegreeι L' e W w))).map :
      (𝒦.obj ((colourPullback (entryValue X BM ⟨0⟩)).obj
        (V'.obj (op ((degreeInclusion _ w ⋙ ofBounded ψ).obj U)))) ⟶ Z) → _) := by
  have := additive_colourPullback (entryValue X BM (⟨0⟩ : Labels.{u} 0))
  let K : (levelRepresentations ψ).FullSubcategoryᵒᵖ ⥤
      StableHomotopy (isStableCategory_qcoh (labelsActionFibre L' e).deRham) :=
    V' ⋙ colourPullback (entryValue X BM ⟨0⟩) ⋙ 𝒦
  have key := bijective_map_of_degree (K := K) (Z := Z) (w := w)
    (hoPull (deRhamMap (losesDegreeι L' e W w)))
  refine key (fun U hU => ?_) U
  obtain hU | hU := losesDegree_or_isZero_of_degree hH' hA' hdual' hη' hW hW' hS' h𝒦 hL hR' h U hU
  · exact bijective_hoPull_losesDegreeι hW hP (fun q hq hq' => by_contra fun hf =>
      (hq ⟨q, hU q hq' hf⟩ hq').false (𝟙 q)) Z
  · exact ⟨fun _ _ _ => hU.eq_of_src _ _, fun _ =>
      ⟨0, ((hoPull (deRhamMap (losesDegreeι L' e W w))).map_isZero hU).eq_of_src _ _⟩⟩

/-- **Maps to the kernels of representations of one degree** are determined by their restrictions to
the chains that lose this degree. -/
theorem injective_hoPull_of_degree :
    Function.Injective ((hoPull (deRhamMap (losesDegreeι L' e W w))).map :
      (Z ⟶ 𝒦.obj ((colourPullback (entryValue X BM ⟨0⟩)).obj
        (V'.obj (op ((degreeInclusion _ w ⋙ ofBounded ψ).obj U))))) → _) := by
  have := additive_colourPullback (entryValue X BM (⟨0⟩ : Labels.{u} 0))
  let K : (levelRepresentations ψ).FullSubcategoryᵒᵖ ⥤
      StableHomotopy (isStableCategory_qcoh (labelsActionFibre L' e).deRham) :=
    V' ⋙ colourPullback (entryValue X BM ⟨0⟩) ⋙ 𝒦
  have key := injective_map_of_degree (K := K) (Z := Z) (w := w)
    (hoPull (deRhamMap (losesDegreeι L' e W w)))
  refine key (fun U hU => ?_) U
  obtain hU | hU := losesDegree_or_isZero_of_degree hH' hA' hdual' hη' hW hW' hS' h𝒦 hL hR' h U hU
  · exact injective_hoPull_losesDegreeι hW hP (fun q hq hq' => by_contra fun hf =>
      (hq ⟨q, hU q hq' hf⟩ hq').false (𝟙 q)) Z
  · exact fun _ _ _ => hU.eq_of_tgt _ _

end MainEquivalence

end
