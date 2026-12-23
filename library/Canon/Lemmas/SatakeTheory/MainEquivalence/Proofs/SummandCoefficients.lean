import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.CoefficientExistence
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.SimpleSummands
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.VacuumPair
import Canon.Lemmas.SatakeTheory.TorusTorsors.TwistExistence

/-!
# Coefficients of the values of representations

If the values of simple representations have the coefficients of twists, then every coefficient of
the value of a representation is a coefficient of a twist.

## Main result

* `SatakeTheory.MainEquivalence.exists_hasCoefficient_of_representationActions`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits Pretriangulated MonoidalCategory
  CartesianMonoidalCategory ClassicalLanglands HopfAlgebra LanglandsStatement DerivedGeometry
  InfinityCat SSet DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor LanglandsSpectral
  LanglandsTheory SatakeTheory.Tori Triangulated
open DerivedGeometry.Prestack (QCoh underlyingPullback isStableCategory_qcoh structureSheaf)
open LanglandsTheory.RanTuples (Labels)

/-- There are no maps to an object of which the identity is a sum of maps through objects without
maps. -/
theorem CategoryTheory.Triangulated.NoMaps.of_sum_eq_id {C : Type*} [Category* C] [Preadditive C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] {ι : Type*} [Fintype ι] {y M : C}
    {N : ι → C} (π : ∀ i, M ⟶ N i) (ρ : ∀ i, N i ⟶ M) (h : ∑ i, π i ≫ ρ i = 𝟙 M) {n : ℤ}
    (hN : ∀ i, NoMaps y (N i) n) : NoMaps y M n := fun f => by
  rw [← Category.comp_id f, ← CategoryTheory.Functor.map_id, ← h, Functor.map_sum,
    Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [Functor.map_comp, ← Category.assoc, hN i (f ≫ _), zero_comp]

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  {U₀ U₁ : X.left.Opens} {r : Γ(Scheme.canonicalBundle X.hom, U₀ ⊓ U₁) → k}
  {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
  (hH : HopfAlgebra.IsReductive k H) (hHd : HopfAlgebra.IsReductive k Hd)
  (hη : IsClassifyingStack k Hd η) (hb : IsColourValue hS hG' b) (hr : IsCechTrace U₀ U₁ r)
  (he : IsExponentialCrystal e) {M : HoHalfTwisted L} {w : CharacterPair P X}

include hH hHd hη hb hr he

/-- **The coefficients of the value of a representation** are coefficients of values of simple
ones. -/
theorem exists_isSimpleSheaf_hasCoefficient (O : RepresentationSheaf X η) {x : CurvePoint X} {n : ℤ}
    (h : w.HasCoefficient r e ((representationActions η b x O).obj M) n) :
    ∃ O' : RepresentationSheaf X η, IsSimpleSheaf O' ∧
      w.HasCoefficient r e ((representationActions η b x O').obj M) n := by
  obtain ⟨m, O', hO', π, ι, hπ⟩ := exists_isSimpleSheaf_summands hH hHd hη hb O
  by_contra! hne
  obtain ⟨c, hc⟩ := w.exists_isCoefficient L hH hr he
  refine h c hc ?_
  have hi (i) : NoMaps (unitObject (Prestack.point k)) ((StableHomotopy.map
      (isStableCategory_halfTwisted L) (isStableCategory_qcoh (Prestack.point k)) c).obj
        ((representationActions η b x (O' i)).obj M)) n := by
    have h₁ := hne (O' i) (hO' i)
    rw [CharacterPair.HasCoefficient] at h₁
    push Not at h₁
    obtain ⟨c', hc', h₁⟩ := h₁
    exact (hc.noMaps_iff hH hr he hc' _ n).2 h₁
  have hcol : PreservesSmallColimits.{u} c := by
    obtain ⟨ψ, d, V, _, i, -, -, hc⟩ := hc
    exact ((coefficient_clauses hH _ ψ he d).2 c hc).2.1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh (Prestack.point k)) hcol
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} 0)))
    (hD := isStableCategory_halfTwisted L) (preservesSmallColimits_atConstant L x)
  have hV (O : RepresentationSheaf X η) : representationActions η b x O = StableHomotopy.map _ _
      (lift (SSet.const O.1) (𝟙 _) ≫ b) ⋙ StableHomotopy.map (isStableCategory_halfTwistedProd L _)
        (isStableCategory_halfTwisted L) (atConstant L x) := StableHomotopy.map_comp _ _
  simp only [hV, Functor.comp_obj] at hi ⊢
  refine NoMaps.of_sum_eq_id (fun i => (StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (Prestack.point k)) c).map ((StableHomotopy.map
      (isStableCategory_halfTwistedProd L _) (isStableCategory_halfTwisted L) (atConstant L x)).map
        ((π i).app M))) (fun i => (StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (Prestack.point k)) c).map ((StableHomotopy.map
      (isStableCategory_halfTwistedProd L _) (isStableCategory_halfTwisted L) (atConstant L x)).map
        ((ι i).app M))) ?_ hi
  have h₁ := congrArg (fun φ => (StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (Prestack.point k)) c).map ((StableHomotopy.map
      (isStableCategory_halfTwistedProd L _) (isStableCategory_halfTwisted L) (atConstant L x)).map
        (NatTrans.app φ M))) hπ
  simpa only [NatTrans.app_sum, NatTrans.comp_app, Functor.map_sum, Functor.map_comp,
    NatTrans.id_app, CategoryTheory.Functor.map_id] using h₁

/-- **Coefficients of the value of a representation** are coefficients of twists. -/
theorem exists_hasCoefficient_of_representationActions
    (hO : ∀ O : RepresentationSheaf X η, IsSimpleSheaf O → ∃ l : Λ →+ ℤ, P.IsDominant l ∧
      ShiftsCoefficients P η b r e O l) (O : RepresentationSheaf X η)
    {p : testScheme (.of k k) ⟶ X} (hw : w.IsRegularAt (p.left (IsLocalRing.closedPoint k))) {n : ℤ}
    (h : w.HasCoefficient r e ((representationActions η b (fun _ => p) O).obj M) n) :
    ∃ l w', P.IsDominant l ∧ w.IsTwist w' (-Finsupp.single p l) ∧ w'.HasCoefficient r e M n := by
  obtain ⟨O', hO', h⟩ := exists_isSimpleSheaf_hasCoefficient hH hHd hη hb hr he O h
  obtain ⟨l, hl, hl'⟩ := hO O' hO'
  obtain ⟨w', hw'⟩ := CharacterPair.exists_isTwist (D := Finsupp.single p l) w fun p' => by
    obtain rfl | h := eq_or_ne p p'
    · rwa [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne' h]
      exact fun _ _ => le_rfl
  exact ⟨l, w', hl, hw', (hl' p w w' hw hw' M n).1 h⟩

end SatakeTheory.MainEquivalence

end
