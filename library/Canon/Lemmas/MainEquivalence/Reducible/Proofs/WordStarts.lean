import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SheafFunctor
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.InvertibleFibres
import Canon.Lemmas.MainEquivalence.HighestParts.LinearGroup
import Canon.Lemmas.MainEquivalence.HighestParts.MultipleParts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DeepWord
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.EdgePairs

/-!
# Where the words at a deep stratum begin

The irreducible representations `W₀ n` of highest weights `n μ` have characters of a Levi subgroup
as highest parts. For large `N`, the maps from the value of `W₀ N` at a point of the curve to the
crystals that vanish below the stratum `N` are the maps from that of the highest part, with a fixed
invertible factor, to the restrictions to the bundles of the Levi subgroup.

## Main results

* `MainEquivalence.IsCarriedOver.shift`: shifts of carried crystals.
* `SatakeTheory.MainEquivalence.eventually_exists_start`: where the words begin.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands ClassicalLanglands.BunG CurveField DerivedGeometry
open DerivedGeometry.Prestack FDComod Filter HopfAlgebra LanglandsTheory LanglandsTheory.BunPicard
open LanglandsSpectral LanglandsStatement MonoidalCategory SatakeTheory.CoarseFunctor
open SatakeTheory.Parabolic TensorProduct _root_.MainEquivalence _root_.MainEquivalence.LeviTwist
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)

namespace SatakeTheory.MainEquivalence

/-- **Shifts of carried crystals** are carried by the same points. -/
theorem _root_.MainEquivalence.IsCarriedOver.shift {k : Type u} [Field k] [CharZero k]
    {B : ClassicalPrestack k} {L : StackLine B} {U : ObjectProperty B.obj}
    (hU : ∀ {a b : B.obj}, (a ⟶ b) → U a → U b)
    {A : HoHalfTwisted L} (h : IsCarriedOver U A) (n : ℤ) : IsCarriedOver U (A⟦n⟧) := by
  have := isStableUnderShift_vanishingHalfTwisted L hU
  exact fun Z hZ f =>
    (vanishingHalfTwisted L U).leftOrthogonal.le_shift n A (fun Z f hZ => h Z hZ f) f hZ

section Start

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  (hG : HopfAlgebra.IsReductive k H)
  {P : HopfAlgebra.Pinning k H Λ} (hGd : HopfAlgebra.IsReductive k Hd)
  {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
  (hη : IsClassifyingStack k Hd η)
  -- the Langlands functor
  {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  {L : StackLine (bunStack X (hopfGroup k H))} (hL : IsDetLine L)
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c) (x : point k ⟶ schemeDeRham X)
  -- the parabolic subgroup of the dual group
  {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {l : Module.Dual ℤ Λ →+ ℤ} {π : Hd →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A}
  {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} (hD : IsLeviDatum Pd.torus l π ι ρ ζ)
  {BM : Prestack k} {ηM : classifyingPoints k B ⟶ BM.obj} (hηM : IsClassifyingStack k B ηM)
  -- the Levi subgroup of `G`
  {μ : Module.Dual ℤ Λ} (hμ : P.IsDominant μ.toAddMonoidHom)
  (hμr : P.toBorelTorus.radicalCoroots μ.toAddMonoidHom = μ.toAddMonoidHom)
  {Pd' : HopfAlgebra.Pinning k B (Module.Dual ℤ Λ)} (hdual' : (leviPinning hG P hμ).IsDual Pd')
  (hPd' : Pd'.torus.comp (ι.comp π) = Pd.torus)
  -- the character of `P`
  {α : Module.Dual ℤ Λ} (h₀ : 0 < l α)
  (h : ∀ β ∈ Pd.toBorelTorus.simpleRoots, β ≠ α → l β = 0)
  {d : Hd} {g : GroupLike k (ParabolicFunctions Pd.torus l)} (hd : IsCellFunction Pd.torus l d g)
  (hdμ : Pd.torus d = AddMonoidAlgebra.single μ 1) (hg : IsGroupLikeElem k (ι (π d)))
  -- deep types
  {t : ℤ} (ht : Scheme.Modules.HasLineDegree X.hom θ t) {I F : Type u} [Finite I]
  {C₀ : CellDatum k H I Λ (Λ →+ ℤ)} [C₀.P.IsReduced]
  {b : C₀.P.Base} {n : b.support → ℕ} {V : ∀ i : b.support, C₀.FundamentalRep b i (n i)} [Field F]
  [Algebra k F] [IsCurveField k F] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  (R : RootDecomposition P.torus C₀.P) (hC₀ : C₀.torus = P.torus) {j₀ : b.support}
  (hj₀ : μ (C₀.P.root j₀) < 0) (hj₀' : ∀ j ∈ b.support, j ≠ j₀ → μ (C₀.P.root j) = 0)
  (hb : leviBorelTorus hG (R.toBorelTorus P.isMaximalTorus b) μ.toAddMonoidHom =
    leviBorelTorus hG P.toBorelTorus μ.toAddMonoidHom)
  (β : CellDatum.DeepTypes V (t • ∑ᶠ β ∈ P.toBorelTorus.positiveCoroots, (β : Λ →+ ℤ))
    μ.toAddMonoidHom j₀)
  -- the Langlands functor of the Levi subgroup
  {L' : StackLine (bunStack X (hopfGroup k
    (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom)))} (hL' : IsDetLine L')
  {S' : representationFamily X BM ⟶ (automorphicFamily k
    (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom) X : SSet.{u + 1})}
  (hS' : IsSatakeMap (leviPinning hG P hμ).toBorelTorus Pd'.toBorelTorus ηM S')
  {coeff' : (LanglandsStatement.halfTwisted L' : SSet.{u + 1}) ⟶ QCoh (point k)}
  (hcoeff' : CoarseFunctor.IsVacuumCoefficient (leviPinning hG P hμ) θ coeff')
  {c' : (LanglandsStatement.halfTwisted L' : SSet.{u + 1}) ⟶ QCoh (localSystems X BM)}
  (hc₁ : SSet.PreservesSmallColimits.{u} c') (hc₂ : HasLanglandsLaws ηM S' coeff' c')
  {e' : StableHomotopy (isStableCategory_qcoh (localSystems X BM)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L')}
  (adj' : e' ⊣ StableHomotopy.map (isStableCategory_halfTwisted L')
    (isStableCategory_qcoh (localSystems X BM)) c')
  {R₀ : StackLine (bunStack X (hopfGroup k
    (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom)))}
  (ε : StackLine.Iso (L'.tensor (R₀.tensor R₀))
    (L.pullback (bunStackMap X (leviInclusion (innerAction P.torus) μ.toAddMonoidHom))))
  {G : _} (hR : IsRealisation η G) {G' : _} (hR' : IsRealisation ηM G')
  (D₀ : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus) (ι.comp π))
  -- representations of highest weights `n μ`
  {V₀ : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    Pd.torus)).FullSubcategory} {m : ℤ} (hV₀ : HasWeight (degreeCocharacter k Hd) m V₀.obj)
  (i₀ : D₀.functor.obj V₀ ≅ characterObj _ hg)
  {W₀ : ℕ → (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    Pd.torus)).FullSubcategory}
  (hW₀ : ∀ n : ℕ, HasWeight (degreeCocharacter k Hd) (n * m) (W₀ n).obj) [∀ n, Simple (W₀ n).obj]
  (hW₁ : ∀ n, Pd.IsHighestWeight ((levelValues _).obj (W₀ n)) (n • μ))

include hGd hdual hη hθ hθω hL hS hcoeff hc hc' adj hD hηM hμr hdual' hPd' h₀ h hd hdμ ht hψ hδ R
  hC₀ hj₀ hj₀' hb hL' hS' hcoeff' hc₁ hc₂ adj' hV₀ i₀ hW₀ hW₁ in
/-- **Where the words begin.** For large `N`, the maps from the value of the representation of
highest weight `N μ` at a point to the crystals that vanish below the stratum `N` are those from its
highest part, with a fixed invertible factor, to their restrictions. -/
theorem eventually_exists_start :
    let V₁ (N) := (colourPullback (evaluationAt x BG)).obj
      (hR.sheaves.obj ((levelValues _).obj (W₀ N)))
    let V₁' (N) := (colourPullback (evaluationAt x BM)).obj
      (hR'.sheaves.obj (D₀.functor.obj (W₀ N)))
    let e₁ := ofSheafColours (localSystems X BG) ⋙ e
    let e₁' := ofSheafColours (localSystems X BM) ⋙ e'
    let J := StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L')
      (halfTwistedAlong _ ε)
    ∀ᶠ N : ℕ in atTop, ∃ (E₀ : sheafColours (localSystems X BM))
      (C₁ : HoHalfTwisted L' ≌ HoHalfTwisted L') (_ : tensorRight E₀ ⋙ e₁' ≅ e₁' ⋙ C₁.functor)
      (r : ℤ) (Y : HoHalfTwisted L') (_ : e₁'.obj (V₁' N ⊗ E₀) ≅ Y⟦-r⟧)
      (c₀ : ∀ {T}, (e₁.obj (V₁ N) ⟶ T) → (Y ⟶ (J ⋙ shiftFunctor _ r).obj T)),
        IsDualPair (vanishingHalfTwisted L (β.below (X := X) C δ (genus k F) N))
          (J ⋙ shiftFunctor _ r) c₀ ∧
        IsCarriedOver (ofBorelDegree (leviPinning hG P hμ).toBorelTorus {startDegree P t - N • μ})
          (e₁'.obj (V₁' N ⊗ E₀)) := by
  intro V₁ V₁' e₁ e₁' J
  have hM := isReductive_levi hG P.toBorelTorus μ.toAddMonoidHom
  have hB := hD.isReductive hGd
  have := hD.connectedSpace
  have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have hl : Pd.IsDominant l := Pd.toBorelTorus.isDominant_of_forall_simpleRoots hGd fun β hβ ↦ by
    obtain rfl | hβ' := eq_or_ne β α
    exacts [h₀.le, (h β hβ hβ').ge]
  have hm := D₀.apply_eq_of_iso_characterObj hD hdμ hg hV₀ i₀
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted L') (hD := isStableCategory_qcoh _) hc₁
  let _ := adj'.leftAdjointCommShift ℤ
  have key := eventually_exists_isDualPair hG hGd hdual hη hθ hθω hL hS hcoeff hc hc' adj x hμ hμr
    hB hdual' hηM hg ((DFunLike.congr_fun hPd' d).trans hdμ) hL' hS' hcoeff' hc₁ hc₂ adj' ε ht hψ hδ
    R hC₀ hj₀ (fun j hj => hj₀' j j.2 fun h => hj (Subtype.ext h)) hb β
  filter_upwards [key] with N hN
  have : Simple ((levelValues _).obj (W₀ N)) := simple_of_hasWeight (V := (W₀ N).obj) (hW₀ N)
  obtain ⟨D, W, s, c₀, -, _, ⟨i⟩, hc₀, hY⟩ := hN (hW₁ N) (hR.isRepresentationClass_sheaves _)
  -- the inverse of the highest part
  obtain ⟨j⟩ := D₀.nonempty_iso_characterObj hGd hl hD hd hdμ hg (hm ▸ hW₀ N) (hW₁ N)
  have hV : IsUnit (toSkeleton (hR'.sheaves.obj (D₀.functor.obj (W₀ N)))) := by
    rw [CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨hR'.sheaves.mapIso j⟩]
    exact isUnit_of_isRepresentationClass_characterObj hηM hg.pow
      (hR'.isRepresentationClass_sheaves _)
  obtain ⟨Q, W', ⟨q⟩, _, ⟨i'⟩⟩ := exists_inverse_evaluation hM hB hηM hL' hS' hc₂ adj' x hV
  -- the shift
  obtain ⟨B', ⟨i₁⟩⟩ := exists_tensorLeft_iso_shift (localSystems X BM) (-s)
  let i₁' : tensorLeft B' ⋙ e₁' ≅ e₁' ⋙ shiftFunctor _ (-s) := Functor.isoWhiskerRight i₁ e' ≪≫
    Functor.isoWhiskerLeft (ofSheafColours _) (e'.commShiftIso (-s))
  let T := W ⋙ shiftFunctor _ (-s) ⋙ W'
  let f : tensorRight (Q ⊗ B' ⊗ D) ⋙ e₁' ≅ e₁' ⋙ T :=
    Functor.isoWhiskerRight ((BraidedCategory.tensorLeftIsoTensorRight _).symm ≪≫
      tensorLeftTensor Q (B' ⊗ D) ≪≫ Functor.isoWhiskerRight (tensorLeftTensor B' D) _) e₁' ≪≫
    Functor.isoWhiskerLeft (tensorLeft D ⋙ tensorLeft B') i' ≪≫
    Functor.isoWhiskerLeft (tensorLeft D) (Functor.isoWhiskerRight i₁' W') ≪≫
    Functor.isoWhiskerRight i (shiftFunctor _ (-s) ⋙ W')
  let p : e₁'.obj (V₁' N ⊗ Q ⊗ B' ⊗ D) ≅ (e₁'.obj D)⟦-s⟧ :=
    e₁'.mapIso ((α_ _ _ _).symm ≪≫ whiskerRightIso q _ ≪≫ λ_ _) ≪≫ i₁'.app D
  exact ⟨Q ⊗ B' ⊗ D, T.asEquivalence, f, s, e₁'.obj D, p, c₀, hc₀,
    (hY.shift (fun f ⟨E₀, d, hd, h₁, h₂, ⟨j⟩⟩ => ⟨E₀, d, hd, h₁, h₂, ⟨j ≫ f⟩⟩) (-s)).of_iso p.symm⟩

end Start

end SatakeTheory.MainEquivalence

end
