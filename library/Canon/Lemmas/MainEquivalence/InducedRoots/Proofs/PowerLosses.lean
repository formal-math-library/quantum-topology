import Canon.Lemmas.MainEquivalence.HighestParts.DualParts
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingKernels
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PowerKernels
import Canon.Lemmas.MainEquivalence.LeviWeights.WeightParts

/-!
# Kernels of representations of a power on the chains that lose their degree

Let `M` be a reductive group with a character.  The kernel of a representation of a power of its
dual group of one degree vanishes off the chains that lose this degree.  So the maps to and from
this kernel are maps on these chains.

## Main results

* `MainEquivalence.weightSpace_exteriorProduct_ne_bot`: the weights of an exterior product.
* `MainEquivalence.IsActionKernel.vanishesAt_pointsOff_power`: irreducible representations.
* `MainEquivalence.bijective_hoPull_power`, `MainEquivalence.bijective_hoPull_power_to`: maps from
  and to the kernel.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits HopfAlgebra DerivedGeometry InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory SSet SatakeTheory SatakeTheory.MainEquivalence
  SatakeTheory.CoarseFunctor ClassicalLanglands
open DerivedGeometry.ClassicalPrestack (animatedPointsMap classifyingHom deRhamMap restrictPointsι)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (avoiding)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.OneLabel (mem_avoiding_of_hom)

namespace MainEquivalence

section Weights

variable {k A K : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing K] [HopfAlgebra k K]
  {ψ : A →ₐc[k] AddMonoidAlgebra k ℤ} {δ : K →ₐc[k] AddMonoidAlgebra k ℤ}

/-- **Exterior products have the sums of the weights** of their factors. -/
theorem weightSpace_exteriorProduct_ne_bot {n : ℕ} {p : Fin n → (A →ₐc[k] K)}
    (hδ : ∀ j, δ.comp (p j) = ψ) {V : Fin n → FDComod.{u, u} k A} {w : Fin n → ℤ}
    (h : ∀ j, FDComod.weightSpace ψ (V j) (w j) ≠ ⊥) :
    FDComod.weightSpace δ (exteriorProduct p V) (∑ j, w j) ≠ ⊥ := by
  induction n with
  | zero =>
    exact (Submodule.ne_bot_iff _).2 ⟨(1 : k), FDComod.mem_weightSpace_unitObj δ 1,
      one_ne_zero (α := k)⟩
  | succ n ih =>
    obtain ⟨x, hx, hx₀⟩ := (Submodule.ne_bot_iff _).1 (ih (fun j => hδ j.succ) fun j => h j.succ)
    obtain ⟨v, hv, hv₀⟩ := (Submodule.ne_bot_iff _).1 (h 0)
    have h₁ : ψ.toCoalgHom.toLinearMap =
        δ.toCoalgHom.toLinearMap ∘ₗ (p 0).toCoalgHom.toLinearMap := hδ 0 ▸ rfl
    rw [FDComod.mem_weightSpace, h₁, LinearMap.lTensor_comp_apply] at hv
    have hv' : v ∈ FDComod.weightSpace δ (FDComod.corestrictObj (p 0).toCoalgHom (V 0)) (w 0) :=
      FDComod.mem_weightSpace.2 hv
    rw [exteriorProduct, List.ofFn_succ, Fin.sum_univ_succ]
    exact (Submodule.ne_bot_iff _).2 ⟨_, FDComod.tmul_mem_weightSpace_tensorObj δ hv' hx,
      SatakeTheory.tmul_ne_zero hv₀ hx₀⟩

/-- A representation of one weight has no other weights. -/
theorem HasWeight.eq_of_weightSpace_ne_bot {v w : ℤ} {U : FDComod.{u, u} k K} (hU : HasWeight δ w U)
    (h : FDComod.weightSpace δ U v ≠ ⊥) : v = w := by
  obtain ⟨x, hx, hx₀⟩ := (Submodule.ne_bot_iff _).1 h
  by_contra h'
  exact hx₀ (Submodule.disjoint_def.1 ((FDComod.iSupIndep_weightSpace δ U).pairwiseDisjoint h') x
    hx (FDComod.mem_weightSpace.2 (hU x)))

end Weights

variable {k H' Λ A' K : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [CommRing A'] [HopfAlgebra k A']
  [ConnectedSpace (PrimeSpectrum A')] (hH' : IsReductive k H')
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hA' : IsReductive k A') {P' : Pinning k H' Λ} {Pd' : Pinning k A' (Module.Dual ℤ Λ)}
  (hdual' : P'.IsDual Pd')
  {BM : Prestack k} {η' : classifyingPoints k A' ⟶ BM.obj} (hη' : IsClassifyingStack k A' η')
  -- a character
  {W : FDComod.{u, u} k H'} (hW : Module.finrank k W = 1) {ξ : Λ}
  (hW' : FDComod.weightSpace P'.torus W ξ = ⊤) {l : Module.Dual ℤ Λ →+ ℤ}
  (hl : ∀ ν : Module.Dual ℤ Λ, ν ξ = -l ν)
  {L' : StackLine (bunStack X (hopfGroup k H'))} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))}
  -- the Satake functor and its kernels
  {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  (hS' : IsSatakeMap P'.toBorelTorus Pd'.toBorelTorus η' S')
  {hp : S' ≫ automorphicFamily.proj k H' X = representationFamily.proj X BM} {n s : ℕ}
  {e : Fin (n + 1) → Fin s} {𝒦 : sheafColours (spreadPrestack X BM (Labels.{u} n)) ⥤
    StableHomotopy (isStableCategory_qcoh (labelsActionFibre L' e).deRham)}
  (h𝒦 : IsActionKernel hp hG' e 𝒦)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H' X)))
  -- the power
  [CommRing K] [HopfAlgebra k K] [Algebra.FiniteType k K] [ConnectedSpace (PrimeSpectrum K)]
  (hK : IsReductive k K) {b : affineGroupFunctor k K ≅ powerGroup k A' (n + 1)}
  {p : Fin (n + 1) → (A' →ₐc[k] K)} (hb : ∀ (R : CommAlgCat.{u} k) (g : HopfAlgebra.Points k K R) i,
    (b.hom.app R).hom g i = pointsPrecomp (p i) R g) {G : _}
  (hR : IsRealisation (Z := prestackPower BM (n + 1))
    (animatedPointsMap (classifyingHom b.hom) ≫ powerClassifyingMap η' (n + 1)) G)
  -- the degree
  {δ : K →ₐc[k] AddMonoidAlgebra k ℤ}
  (hδ : ∀ j, δ.comp (p j) = (AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd'.torus)
  {w : ℤ} {U : FDComod.{u, u} k K} (hU : HasWeight δ (-w) U)

include hH' hA' hdual' hη' hW hW' hl hS' h𝒦 hL hb hδ hU

omit [Algebra.FiniteType k K] [ConnectedSpace (PrimeSpectrum K)] in
/-- **The kernel of an irreducible representation of a power** vanishes off the chains that lose its
degree. -/
theorem IsActionKernel.vanishesAt_pointsOff_power [Simple U] {q : (labelsActionFibre L' e).obj}
    (hq : q ∈ pointsOff (losesDegreeι L' e W w))
    (hq' : IsField ((labelsActionFibre L' e).p.obj q)) :
    VanishesAt (toSkeleton ((toSheafColours _).obj
      (𝒦.obj ((colourPullback (spreadValues X BM n)).obj (hR.sheaves.obj U))))) q := by
  have : Algebra.Smooth k A' := hA'.1
  obtain ⟨V, hV, ⟨i⟩⟩ := exists_exteriorProduct_iso_of_simple hA' b hb U
  choose ν hν using fun j => exists_isHighestWeight hA' Pd'.toBorelTorus (V j)
  have hw : ∑ j, ν j ξ = w := by
    have h := hU.eq_of_weightSpace_ne_bot (FDComod.weightSpace_ne_bot_of_iso δ i.symm
      (weightSpace_exteriorProduct_ne_bot (w := fun j => l (ν j)) hδ fun j => by
        obtain ⟨v, hv, hv₀⟩ := (Submodule.ne_bot_iff _).1
          (weightSpace_ne_bot_of_isHighestWeight hA' (hν j))
        exact (Submodule.ne_bot_iff _).2 ⟨v, mem_weightSpace_comp hv, hv₀⟩))
    rw [Finset.sum_congr rfl fun j _ => hl (ν j), Finset.sum_neg_distrib, h, neg_neg]
  by_contra hf
  obtain ⟨c, hc, -⟩ := exists_isRepresentationClass hη'
  have h : IsHighestKernel Pd'.toBorelTorus η' S' hG' e ν (toSkeleton ((toSheafColours _).obj
      (𝒦.obj ((colourPullback (spreadValues X BM n)).obj (hR.sheaves.obj U))))) := by
    refine ⟨fun j => c (degreeZero (V j)), fun j => ⟨V j, hV j, hν j, hc _⟩, ?_⟩
    rw [← pullbackClass_spreadValues hη' hb (fun a => hc (degreeZero (V a)))
      (hR.isRepresentationClass_sheaves (exteriorProduct p V)) X,
      ← Prestack.toSkeleton_eq_toSkeleton_iff.2 ⟨hR.sheaves.mapIso i⟩,
      ← Tori.toSkeleton_colourPullback]
    exact h𝒦.isActionKernelClass hL _
  have h' := h.losesDegree_sum hH' hA' hdual' hη' hW hq' hW' hS' hf
  rw [hw] at h'
  exact (hq ⟨q, h'⟩ hq').false (𝟙 q)

attribute [local instance] additiveColours

variable [𝒦.Additive] (hP : IsSeenAtFields (labelsActionFibre L' e))
  (Z : StableHomotopy (isStableCategory_qcoh (labelsActionFibre L' e).deRham))

include hK hP

/-- The kernel of a representation of a power is zero on the chains that do not lose its degree. -/
theorem isZero_hoPull_power : IsZero ((hoPull (deRhamMap (restrictPointsι (labelsActionFibre L' e)
    (avoiding _ {z | losesDegree L' e W w z}) mem_avoiding_of_hom))).obj
      (𝒦.obj ((colourPullback (spreadValues X BM n)).obj (hR.sheaves.obj U)))) := by
  have : Algebra.Smooth k A' := hA'.1
  have := hR.additive_sheaves
  have := additive_colourPullback (spreadValues X BM n)
  obtain ⟨m, S, i, p, hS, h⟩ := hU.exists_simpleParts hK
  let F := hR.sheaves ⋙ colourPullback (spreadValues X BM n) ⋙ 𝒦 ⋙ hoPull (deRhamMap
    (restrictPointsι (labelsActionFibre L' e) (avoiding _ {z | losesDegree L' e W w z})
      mem_avoiding_of_hom))
  have hF (j) : IsZero (F.obj (S j)) :=
    have := (hS j).1
    isZero_hoPull_of_cutOut (hO := mem_avoiding_of_hom) (cutOut_losesDegree L' e hW w) hP
      fun q hq hq' => h𝒦.vanishesAt_pointsOff_power hH' hA' hdual' hη' hW hW' hl hS' hL hb hR hδ
        (hS j).2 hq hq'
  refine (IsZero.iff_id_eq_zero _).2 ((F.map_id U).symm.trans ?_)
  rw [← h, F.map_sum]
  exact Finset.sum_eq_zero fun j _ => (F.map_comp _ _).trans
    ((congrArg (· ≫ _) ((hF j).eq_zero_of_tgt _)).trans zero_comp)

/-- **Maps out of the kernel of a representation of a power** are maps on the chains that lose its
degree. -/
theorem bijective_hoPull_power :
    Function.Bijective ((hoPull (deRhamMap (losesDegreeι L' e W w))).map :
      (𝒦.obj ((colourPullback (spreadValues X BM n)).obj (hR.sheaves.obj U)) ⟶ Z) → _) :=
  bijective_hoPull_map_of_cutOut (hO := mem_avoiding_of_hom) (cutOut_losesDegree L' e hW w)
    (cutOut_avoiding_losesDegree hW)
      ((isZero_hoPull_power hH' hA' hdual' hη' hW hW' hl hS' h𝒦 hL hK hb hR hδ hU hP).unique_to _)

/-- **Maps to the kernel of a representation of a power** are maps on the chains that lose its
degree. -/
theorem bijective_hoPull_power_to :
    Function.Bijective ((hoPull (deRhamMap (losesDegreeι L' e W w))).map :
      (Z ⟶ 𝒦.obj ((colourPullback (spreadValues X BM n)).obj (hR.sheaves.obj U))) → _) :=
  bijective_hoPull_map_of_cutOut (hO := mem_avoiding_of_hom) (cutOut_losesDegree L' e hW w)
    (cutOut_avoiding_losesDegree hW)
      ((isZero_hoPull_power hH' hA' hdual' hη' hW hW' hl hS' h𝒦 hL hK hb hR hδ hU hP).unique_from _)

end MainEquivalence

end
