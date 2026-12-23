import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.ReductionImages
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.FactorFunctors
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.NonzeroValues
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.PointRank
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.PointSheafImages
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.KilledSections

/-!
# Sections that a Langlands functor keeps

Let `G₁ ⟶ G₂` be an isogeny with kernel `F`, and let the left adjoint of the Langlands functor of
`G₁` be fully faithful.  Suppose that all maps from the vacuum object of `G₂` to values of the left
adjoint `e` come from sections.  If `F` fixes the values at the image of a local system, then `e`
does not kill all sections of the sheaf of the local system.

## Main results

* `SatakeTheory.MainEquivalence.subsingleton_hom_of_map_eq_zero`: local systems with killed sections.
* `SatakeTheory.MainEquivalence.exists_map_ne_zero`: a section that is not killed.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsTheory LanglandsSpectral Limits DerivedGeometry.Prestack HopfAlgebra
  _root_.MainEquivalence SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **There are no values at direct images from a local system** whose sections are killed, if all
maps from the vacuum object come from sections. -/
theorem subsingleton_hom_of_map_eq_zero {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
    {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hGd : IsReductive k Hd)
    (D : LanglandsDatum X P Pd) (h : ∀ W, Function.Surjective fun g : D.unit ⟶ W => D.e.map g)
    {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      D.LS.obj} {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))} {N : D.Sheaves}
    (hN : IsPointSheaf D.LS (localSystemPoint f A).pt N) (hv : ∀ v : D.unit ⟶ N, D.e.map v = 0)
    {V : D.Sheaves} (hV : pointImages D.LS (localSystemPoint f A).pt V) :
    Subsingleton (D.vacuum ⟶ D.e.obj V) := by
  obtain ⟨s, hs⟩ := exists_isResolvedLift (D := nerveMap (localSystemAlgebras X Hd)) (Over.w f)
  have : Algebra.Smooth k Hd := hGd.1
  have hY := isPerfectArtinStack_localSystems (X := X) hGd D.isClassifyingStack
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted D.L) (hD := isStableCategory_qcoh D.LS)
    D.preservesSmallColimits
  let := D.adj.leftAdjointCommShift ℤ
  have := D.additive
  obtain ⟨Q, adjQ, ⟨j⟩⟩ := id hN
  have h₀ (v : D.unit ⟶ Q.obj (unitObject _)) : D.e.map v = 0 :=
    (cancel_mono (D.e.map j.inv)).1
      ((D.e.map_comp _ _).symm.trans ((hv _).trans zero_comp.symm))
  refine subsingleton_of_forall_eq 0 fun a =>
    (cancel_mono ((shiftFunctorZero D.Crystals ℤ).inv.app _)).1 ((eq_zero_of_pointImages hY adjQ
      (isCocomplete_halfTwisted D.L) D.preservesSmallColimits D.adj (fun n a => ?_) hV _).trans
        zero_comp.symm)
  obtain ⟨g, hg⟩ := h _ (a ≫ (D.e.commShiftIso n).inv.app _)
  refine (cancel_mono ((D.e.commShiftIso n).inv.app _)).1
    (hg.symm.trans (Eq.trans ?_ zero_comp.symm))
  obtain rfl | hn := eq_or_ne n 0
  · exact (cancel_mono (D.e.map ((shiftFunctorZero D.Sheaves ℤ).hom.app _))).1
      ((D.e.map_comp _ _).symm.trans ((h₀ _).trans zero_comp.symm))
  · exact (congrArg D.e.map (hs.eq_zero_of_isPointSheaf (j := ⟨A, trivial⟩) hY
      ⟨Q, adjQ, ⟨Iso.refl _⟩⟩ hn g)).trans (D.e.map_zero _ _)

variable {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₁)]
  [ConnectedSpace (PrimeSpectrum H₂)]
  {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {Hd₁ Hd₂ : Type u} [CommRing Hd₁] [HopfAlgebra k Hd₁]
  [Algebra.FiniteType k Hd₁] [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₁)] [ConnectedSpace (PrimeSpectrum Hd₂)]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}

/-- **A section is not killed**, if the kernel of the isogeny fixes the values at the image of the
local system and all maps from the vacuum object come from sections. -/
theorem exists_map_ne_zero (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
    (hd₁ : IsReductive k Hd₁) (hd₂ : IsReductive k Hd₂) (hdual₂ : P₂.IsDual Pd₂)
    {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁} (h : IsIsogeny P₁ P₂ φ f) {φd : Hd₁ →ₐc[k] Hd₂}
    (hd : IsIsogeny Pd₂ Pd₁ φd f.toIntLinearMap.dualMap.toAddMonoidHom)
    {D₁ : LanglandsDatum X P₁ Pd₁} {D₂ : LanglandsDatum X P₂ Pd₂} (hθ : D₁.θ = D₂.θ)
    {r : D₂.BG ⟶ D₁.BG} (hr : IsInducedClassifyingMap φd D₂.η D₁.η r)
    (hS : AreNaturallyEquivalentOver (automorphicFamily.proj k H₁ X) D₁.S
      (representationRestriction X r ≫ D₂.S ≫ isogenyPullback (h.detTransfer h₁ h₂) X))
    (hj : SchemeTorsor.IsCentralPoint (kernelInclusion P₁ f)) [IsIso D₁.adj.unit]
    -- maps from the vacuum object
    (hU : ∀ W, Function.Surjective fun g : D₂.unit ⟶ W => D₂.e.map g) {b : SheafClasses D₂.LS}
    (t : D₂.e ⋙ D₂.functor ≅ Tori.tensorClass b)
    (hb : pullbackClass (fibreProduct.fst (localSystemsMap X r) (localSystemsMap X r)) b =
      pullbackClass (fibreProduct.snd (localSystemsMap X r) (localSystemsMap X r)) b)
    -- the local system
    {g₁ : Over.mk (nerveMap (localSystemAlgebras X Hd₁) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      D₁.LS.obj} (hg₁ : IsLocalSystemDictionary D₁.η g₁)
    {g₂ : Over.mk (nerveMap (localSystemAlgebras X Hd₂) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      D₂.LS.obj} (hg₂ : IsLocalSystemDictionary D₂.η g₂) {a : Reduction φd X}
    (ha : IsClosedPoint a.small)
    (hfix : ∀ {N}, IsPointSheaf D₁.LS (localSystemPoint g₁ a.bundle).pt N →
      D₁.fixedValues hj N 0 = ⊤)
    {W : D₂.Sheaves} (hW : IsPointSheaf D₂.LS (localSystemPoint g₂ a.small).pt W) :
    ∃ v : D₂.unit ⟶ W, D₂.e.map v ≠ 0 := by
  by_contra! hv
  have : Algebra.Smooth k Hd₁ := hd₁.1
  have : Algebra.Smooth k Hd₂ := hd₂.1
  have hY := isPerfectArtinStack_localSystems (X := X) hd₁ D₁.isClassifyingStack
  have hM := isPerfectArtinStack_localSystems (X := X) hd₂ D₂.isClassifyingStack
  obtain ⟨q₁, ⟨hq⟩⟩ := exists_hoPull_adjunction hY hM (localSystemsMap X r)
  obtain ⟨N, hN⟩ := exists_isPointSheaf hd₁ D₁ (f := g₁) a.bundle
  obtain ⟨G, adjG, i⟩ := id hN
  obtain ⟨V, hV, ⟨j⟩⟩ := exists_pointImages_small hd₁ D₁.isClassifyingStack hr hg₁ hg₂ hd₂
    D₂.isClassifyingStack a ((RingEquiv.ofBijective _ ha).symm.toMulEquiv.isField
      (Field.toIsField k)) hq ⟨G, adjG, _, i⟩
  have := subsingleton_hom_of_pullbackClass hM hV D₂.adj t hY hb
    (fun _ h => subsingleton_hom_of_map_eq_zero hd₂ D₂ hU hW hv h) hq
  obtain ⟨h₀, -⟩ := finrank_value_of_hasUnitAt h₁ hd₁ D₁ ha hN fun _ _ _ =>
    D₁.adj.fullyFaithfulLOfIsIsoUnit.map_bijective _ _
  have := Module.nontrivial_of_finrank_eq_succ h₀
  have := nontrivial_value h₁ h₂ hd₁ hd₂ hdual₂ h hd hθ hr hS hj (hfix hN)
  obtain ⟨x, hx⟩ := exists_ne (0 : D₂.Value ((hoPull (localSystemsMap X r)).obj N) 0)
  refine hx ((cancel_mono ((shiftFunctorZero D₂.Crystals ℤ).hom.app _ ≫
    D₂.e.map ((hoPull (localSystemsMap X r)).map j.hom))).1 ?_)
  exact Subsingleton.elim _ _

end SatakeTheory.MainEquivalence
