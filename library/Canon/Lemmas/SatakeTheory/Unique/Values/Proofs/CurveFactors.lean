import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.GluedFactors

/-!
# Monoidal functors that are isotypic over opens differ by crystals on the curve

Let the values of a monoidal functor to half-twisted sheaves at irreducible representations be, over
affine opens of the curve, sums of products of values of a second functor with connective crystals.
If both are full and faithful there, with the right weights, their values at an irreducible
representation differ by connective crystals on the curve.

## Main definitions and results

* `SatakeTheory.LocalHecke.isFullyFaithfulIn`: full faithfulness over an open.
* `SatakeTheory.LocalHecke.IsIsotypicIn`: sums of products with values of a second functor.
* `SatakeTheory.LocalHecke.exists_factorIn`: factors over an open.
* `SatakeTheory.LocalHecke.eq_one_of_stepClass`: factors of one functor are trivial.
* `SatakeTheory.LocalHecke.exists_factors_of_isotypic`: factors on the curve.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Simplicial Limits MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory
open LanglandsTheory.CrystalPoint (openDeRham)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X)) {U : X.left.Opens}
  {A : Type u} [CommRing A] [HopfAlgebra k A] [ConnectedSpace (PrimeSpectrum A)]
  (hHd : HopfAlgebra.IsReductive k A)
  {F G : OneLabelFunctor (FDComod.{u, u} k A) (twistedIndex k H X)}

include hH hA hHd in
/-- **A functor of one label is full and faithful over an affine open** as soon as there are only
the right maps from its values at irreducible representations to that at the unit. -/
theorem isFullyFaithfulIn [LeftRigidCategory (FDComod.{u, u} k A)]
    (hF : F.KeepsUnits (hasTuples_automorphicFamily hH hA)) (hU : IsAffineOpen U)
    [PreservesFiniteCoproducts (F.toFiber ⋙ crystalsIn hL U)]
    (hone : Function.Bijective fun f : 𝟙_ (FDComod.{u, u} k A) ⟶ 𝟙_ _ =>
      (crystalsIn hL U).map (F.toFiber.map f))
    (h : ∀ V : FDComod.{u, u} k A, Simple V → IsEmpty (V ≅ 𝟙_ _) → Subsingleton
      ((crystalsIn hL U).obj (F.toFiber.obj V) ⟶ (crystalsIn hL U).obj (F.toFiber.obj (𝟙_ _)))) :
    F.IsFullyFaithfulIn hL U :=
  bijective_crystalsIn_map hL hH hA hU hF isIso_of_mono_end
    (bijective_map_to_unit hHd.isSemisimple_comod (F.toFiber ⋙ crystalsIn hL U) hone h)

/-- The value of `F` at a representation `V` is over the open `U` a sum of products of values of `G`
at irreducible representations with connective crystals. -/
def IsIsotypicIn (F G : OneLabelFunctor (FDComod.{u, u} k A) (twistedIndex k H X))
    (U : X.left.Opens) (V : FDComod.{u, u} k A) : Prop :=
  ∃ (ι : Type u)
    (E : ι → (QCoh (CrystalPoint.schemePrestack (openOver U)).deRham : SSet.{u + 1}) _⦋0⦌)
    (W : ι → FDComod.{u, u} k A) (M : ι → HoCrystals (chainsIn hL U))
    (m : ∀ i, M i ⟶ (crystalsIn hL U).obj (F.toFiber.obj V)), Nonempty (IsColimit (Cofan.mk _ m)) ∧
      ∀ i, Simple (W i) ∧ IsConnectiveSheaf _ (E i) ∧ sheafClass (M i).as.as =
        pullbackClass (curveIn hL U) (sheafClass (E i)) * classIn hL U (G.toFiber.obj (W i))

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k A (Module.Dual ℤ Λ)}
  (hF : F.HasWeights P Pd) (hG : G.HasWeights P Pd)

include hH hA hHd hF hG in
/-- **Factors over an open**: if the value of `F` at an irreducible representation is a sum of
products of values of `G` with connective crystals, it is such a product with the value of `G` at
the same representation. -/
theorem exists_factorIn (hU : IsAffineOpen U) {x : testScheme (CommAlgCat.of k k) ⟶ X}
    (hx : Set.range x.left ⊆ U) (hff : F.IsFullyFaithfulIn hL U) {V : FDComod.{u, u} k A} [Simple V]
    (h : IsIsotypicIn hL F G U V) :
    ∃ c : SheafClasses (CrystalPoint.schemePrestack X).deRham,
      pullbackClass (openDeRham U) c ∈ Tori.connectiveClasses _ ∧ classIn hL U (F.toFiber.obj V) =
        pullbackClass (curveIn hL U) (pullbackClass (openDeRham U) c) *
          classIn hL U (G.toFiber.obj V) := by
  obtain ⟨ι, E, W, M, m, ⟨hm⟩, h⟩ := h
  obtain ⟨i, e, he, hV⟩ := exists_connectiveClass hL hff (fun _ => isIso_of_hom_simple) hm
    fun i => (h i).2
  have := (h i).1
  obtain ⟨j⟩ := nonempty_iso_of_classIn hL hH hF hG hHd hx hV
  obtain ⟨push, hp, -⟩ := exists_pushedClasses hL hH hA hU
  refine ⟨push e, (hp e).symm ▸ he, hV.trans ?_⟩
  rw [hp]
  exact congrArg _ (sheafClass_eq_iff.2 ⟨(crystalsIn hL U).mapIso (G.toFiber.mapIso j.symm)⟩)

include hH hA hHd hG in
/-- **Factors of a fully faithful functor** on irreducible representations are trivial. -/
theorem eq_one_of_stepClass (x : testScheme (CommAlgCat.of k k) ⟶ X) (hff : G.IsFullyFaithful)
    (hcan : Function.Injective fun c : SheafClasses (LanglandsStatement.schemeDeRham X) =>
      pullbackClass (kindCurve hL true) c * stepClass hL (G.toFiber.obj (𝟙_ _)))
    {V W : FDComod.{u, u} k A} [Simple V] [Simple W] [HasRightDual V]
    {c : SheafClasses (LanglandsStatement.schemeDeRham X)} (h : stepClass hL (G.toFiber.obj W) =
      pullbackClass (kindCurve hL true) c * stepClass hL (G.toFiber.obj V)) : c = 1 := by
  obtain ⟨i⟩ := nonempty_iso_of_classIn hL hH hG hG hHd (U := ⊤) (x := x) (fun _ _ => trivial)
    (classIn_eq_mul hL h)
  have h' := (sheafClass_eq_iff.2 ⟨(stepCrystals hL).mapIso (G.toFiber.mapIso i.symm)⟩).trans
    ((stepClass_eq_mul_iff hL).1 h)
  exact (mul_one c).symm.trans (mul_eq_one_of_stepClass hL hH hA hHd (Iso.refl _) hG hG hcan x hff
    ((stepClass_eq_mul_iff hL).2 h') ((one_mul _).symm.trans
      (congrArg (· * _) (map_one (pullbackClass (kindCurve hL true))).symm)))

include hH hA hHd hF hG in
/-- **Values that are isotypic over two affine opens** that cover the curve differ by connective
crystals on the curve. -/
theorem exists_factors_of_isotypic [RightRigidCategory (FDComod.{u, u} k A)]
    (e : F.toFiber.obj (𝟙_ _) ≅ G.toFiber.obj (𝟙_ _))
    (hcan : Function.Injective fun c : SheafClasses (LanglandsStatement.schemeDeRham X) =>
      pullbackClass (kindCurve hL true) c * stepClass hL (G.toFiber.obj (𝟙_ _)))
    {V₁ V₂ : X.left.Opens} (hV : V₁ ⊔ V₂ = ⊤) (h₁ : IsAffineOpen V₁) (h₂ : IsAffineOpen V₂)
    (h₁₂ : IsAffineOpen (V₁ ⊓ V₂)) {x : testScheme (CommAlgCat.of k k) ⟶ X}
    (hx : Set.range x.left ⊆ (V₁ ⊓ V₂ : X.left.Opens)) (hF₁ : F.IsFullyFaithfulIn hL V₁)
    (hF₂ : F.IsFullyFaithfulIn hL V₂) (hF₁₂ : F.IsFullyFaithfulIn hL (V₁ ⊓ V₂))
    (hG₁₂ : G.IsFullyFaithfulIn hL (V₁ ⊓ V₂))
    (hV₁ : ∀ V, Simple V → IsIsotypicIn hL F G V₁ V)
    (hV₂ : ∀ V, Simple V → IsIsotypicIn hL F G V₂ V) (V : FDComod.{u, u} k A) [Simple V] :
    (∃ c ∈ Tori.connectiveClasses (LanglandsStatement.schemeDeRham X),
      stepClass hL (F.toFiber.obj V) =
        pullbackClass (kindCurve hL true) c * stepClass hL (G.toFiber.obj V)) ∧
    ∃ c ∈ Tori.connectiveClasses (LanglandsStatement.schemeDeRham X),
      stepClass hL (G.toFiber.obj V) =
        pullbackClass (kindCurve hL true) c * stepClass hL (F.toFiber.obj V) := by
  have := simple_rightDual hHd.isSemisimple_comod (V := V)
  refine exists_factors_of_cover hL hH hA hHd e hF hG hcan hV h₁ h₂ h₁₂ hx hF₁ hF₂ hF₁₂ hG₁₂
    fun U hU W hW => ?_
  have : Simple W := by obtain rfl | rfl := hW <;> assumption
  obtain rfl | rfl := hU
  · exact exists_factorIn hL hH hA hHd hF hG h₁ (hx.trans fun _ h => h.1) hF₁ (hV₁ W ‹_›)
  · exact exists_factorIn hL hH hA hHd hF hG h₂ (hx.trans fun _ h => h.2) hF₂ (hV₂ W ‹_›)

end SatakeTheory.LocalHecke

end
