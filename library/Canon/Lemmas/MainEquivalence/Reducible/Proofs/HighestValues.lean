import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.HighestProducts
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.VanishingCrystals
import Canon.Lemmas.MainEquivalence.DeepBundles.Proofs.SmallerWeights
import Canon.Lemmas.MainEquivalence.DeepCoweights.DeepTypes
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ProductClasses
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.CarriedValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordColours

/-!
# Values at products of representations

Let `e` be the left adjoint of a Langlands functor, and `x` a point of the curve.  A product of two
irreducible representations has a highest part `W`, and the other parts have smaller highest
weights.  Let the highest weight of `W` be a large multiple of a coweight that belongs to a maximal
parabolic subgroup.  Then `e` takes the values at `x` of the other parts to half-twisted crystals
that are carried by bundles of smaller degrees.  So the value of the product and that of `W` have
the same maps to the crystals that vanish on these bundles.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_bijective_map_comp`: one product.
* `SatakeTheory.MainEquivalence.eventually_bijective_map_comp`: the products of multiples of a weight.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack
open AlgebraicSet ClassicalLanglands ClassicalLanglands.BunG CurveField LanglandsSpectral
  LanglandsSpectral.RankOne LanglandsStatement _root_.MainEquivalence TensorProduct HopfAlgebra
  SatakeTheory.CoarseFunctor Filter
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

namespace SatakeTheory.MainEquivalence

attribute [local instance] additiveColours

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {θ : X.left.Modules}
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff) (hc : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)} [e.Additive]
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  (x : point k ⟶ schemeDeRham X) {t : ℤ} (ht : Scheme.Modules.HasLineDegree X.hom θ t)
  {ι F : Type u} [Finite ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced]
  (hev : ∀ x l, D.P.toLinearMap x l = l x) {b : D.P.Base} {n : b.support → ℕ}
  (V : ∀ i : b.support, D.FundamentalRep b i (n i)) [Field F] [Algebra k F] [IsCurveField k F]
  {C : TwoChartCover X.hom} {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F}
  (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  (R : RootDecomposition P.torus D.P) (hD : D.torus = P.torus) {μ : Module.Dual ℤ Λ}
  (hμ : P.toBorelTorus.IsDominant μ.toAddMonoidHom) {j₀ : b.support} (hj₀ : μ (D.P.root j₀) < 0)
  (hj₀' : ∀ j ∈ b.support, j ≠ j₀ → μ (D.P.root j) = 0)

include hθω hG hGd hdual hη hS hcoeff hc adj ht hev hψ hδ R hD hμ hj₀ hj₀'

/-- **The value of a product and that of its highest part** have the same maps to the half-twisted
crystals that vanish on the bundles of small degrees. -/
theorem exists_forall_bijective_map_comp :
    ∃ (N : ℕ) (B : ℤ), ∀ m ≥ N, ∀ θ : b.support → ℤ,
      (startDegree P t - m • μ) ((V j₀).weight 0) ≤ θ j₀ + 1 →
      (∀ i ≠ j₀, (startDegree P t - m • μ) ((V i).weight 0) + B ≤ θ i) →
      ∀ {T : StableHomotopy (isStableCategory_halfTwisted L)},
        (vanishingHalfTwisted L fun y : BunPoint X (hopfGroup k H) ↦
          ∀ i, (restriction C y).family.LineDegreeLE (V i).c δ (genus k F) (θ i)) T →
      ∀ {U U' W : FDComod.{u, u} k Hd} [Simple U] [Simple U'] [Simple W] {l l' : Module.Dual ℤ Λ},
        Pd.IsHighestWeight U l → Pd.IsHighestWeight U' l' → Pd.IsHighestWeight W (m • μ) →
        l + l' = m • μ → ∀ {A A' B : sheafColours BG},
          IsRepresentationClass η (degreeZero U) (toSkeleton A) →
          IsRepresentationClass η (degreeZero U') (toSkeleton A') →
          IsRepresentationClass η (degreeZero W) (toSkeleton B) → ∀ {p : A ⊗ A' ⟶ B}, p ≠ 0 →
      let G := colourPullback (evaluationAt x BG) ⋙ ofSheafColours _ ⋙ e
      Function.Bijective fun f : G.obj B ⟶ T ↦ G.map p ≫ f := by
  obtain ⟨N, B, h⟩ := CellDatum.exists_forall_ofBorelDegree_sub_le hev V hψ hδ hG R hD hμ hj₀ hj₀'
    (X := X) (C := C) (startDegree P t)
  refine ⟨N, B, fun m hmN θ h₀ h₁ T hT U U' W _ _ _ l l' hl hl' hW hll A A' B hA hA' hB p hp => ?_⟩
  intro G
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have := additive_colourPullback (evaluationAt x BG)
  have := additive_ofSheafColours (localSystems X BG)
  have hG' : G.Additive := inferInstance
  rw [additiveColours_eq (hm := hm)] at hp hG'
  rw [← hll] at hW
  refine bijective_map_comp_of_isHighestWeight (hm := hm) hG hGd hdual hη hl hl' hW hA hA' hB hp G
    fun V' _ ν hν hle hne C' hC f => ?_
  obtain ⟨i⟩ : Nonempty ((hoTensor (pullbackClass (evaluationAt x BG) (toSkeleton C'))).obj
      (unitObject _) ≅ (ofSheafColours _).obj ((colourPullback (evaluationAt x BG)).obj C')) := by
    obtain ⟨j⟩ := Tori.nonempty_toSheafColours_comp_tensorRight_iso
      ((colourPullback (evaluationAt x BG)).obj C')
    obtain ⟨j'⟩ := nonempty_toSheafColours_unitObject_iso (localSystems X BG)
    rw [← Tori.toSkeleton_colourPullback]
    obtain ⟨i⟩ := nonempty_ofSheafColours_iso (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2
      ⟨(λ_ _).symm ≪≫ whiskerRightIso j'.symm _ ≪≫ j.app (unitObject _)⟩)
    exact ⟨i.symm⟩
  exact ((isCarriedOver_value hθω hG hGd hdual hη hS hcoeff hc adj x ht hν hC).mono
    (h m hmN θ h₀ h₁ ν (isDominant_of_isHighestWeight hG hGd hdual hν) (hll ▸ hle)
      (hll ▸ hne))).of_iso (e.mapIso i) T hT f

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  (β : CellDatum.DeepTypes V (t • ∑ᶠ β ∈ P.toBorelTorus.positiveCoroots, (β : Λ →+ ℤ))
    μ.toAddMonoidHom j₀)
  {W : ℕ → FDComod.{u, u} k Hd} [∀ m, Simple (W m)] (hW : ∀ m, Pd.IsHighestWeight (W m) (m • μ))
  {𝒱 : ℕ → ColoursQCoh hm BG}
  (h𝒱 : ∀ m, IsRepresentationClass η (degreeZero (W m)) (toSkeleton (𝒱 m)))

attribute [local instance] preadditiveColours in
include hW h𝒱 in
/-- **Products of multiples of a weight** have the same maps to deep crystals as the multiple. -/
theorem eventually_bijective_map_comp :
    ∀ᶠ m : ℕ in atTop, ∀ {i j : ℕ} (_ : i + j = m) {f : 𝒱 i ⊗ 𝒱 j ⟶ 𝒱 m}, f ≠ 0 → ∀ T,
      vanishingHalfTwisted L (β.below (X := X) C δ (genus k F) m) T →
        Function.Bijective fun g : e.obj _ ⟶ T ↦ e.map ((CoarseFunctor.toColours hm _).inv.map
          ((pullbackColourMap hm (evaluationAt x BG)).map f)) ≫ g := by
  obtain ⟨N, B, h⟩ := exists_forall_bijective_map_comp hθω hG hGd hdual hη hS hcoeff hc adj x ht hev
    V hψ hδ R hD hμ hj₀ hj₀'
  filter_upwards [eventually_ge_atTop N, β.eventually_le_room B] with m hm₀ hm₁ i j hij f hf T hT
  rw [← additiveColours_eq] at hf
  have hq (y : Λ) : (startDegree P t - m • μ) y =
      (t • ∑ᶠ β ∈ P.toBorelTorus.positiveCoroots, (β : Λ →+ ℤ)) y - m * μ.toAddMonoidHom y := by
    simp
  refine h m hm₀ _ ?_ (fun a ha => ?_) hT (hW i) (hW j) (hW m) (by rw [← hij, add_smul]) (h𝒱 i)
    (h𝒱 j) (h𝒱 m) hf
  · rw [hq, β.bound_self, β.type_self]
    simp
  · rw [hq, β.bound_of_ne m ha, CellDatum.DeepTypes.type]
    have := hm₁ a ha
    linarith

end SatakeTheory.MainEquivalence

end
