import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.FrameImages
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.FunctorExists
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.UnitPoints
import Canon.Lemmas.MainEquivalence.Contraction.OrthogonalTriangle
import Canon.Lemmas.MainEquivalence.DeepBundles.LeviParts
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SheafFunctor
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.ActionLaws
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.DeepValues
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.DualActions
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.InvertibleDuals
import Canon.Lemmas.MainEquivalence.HighestParts.BoundedRepresentations
import Canon.Lemmas.MainEquivalence.HighestParts.Existence
import Canon.Lemmas.MainEquivalence.InducedRoots.ClosedSubgroups
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LeviLanglands
import Canon.Lemmas.MainEquivalence.LeviDatum.DualPinning
import Canon.Lemmas.MainEquivalence.LeviDatum.RadicalCoroots
import Canon.Lemmas.MainEquivalence.LeviTwist.Proofs.TwistedSheaves
import Canon.Lemmas.MainEquivalence.LeviTwist.RootTwist
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.CarriedMultiples
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.CharacterTwists
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DeepIsomorphisms
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DeepLabels
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DeepParts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DeepWord
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DeepWordValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DescendedActions
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExtendedCrystals
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.HighestValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.InvertibleUnits
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.MultipliedWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ProductValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PureWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.RepresentationActions
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.RepresentationWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SeenValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.StartDegrees
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TransferredMaps
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TransferredMultiples
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TwistedWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordStarts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordsWithFactor
import Canon.Lemmas.MainEquivalence.Reducible.TransferFactors
import Canon.MainEquivalence.LeviTransfer
import Canon.MainEquivalence.ParabolicComodules

/-!
# Transfers of words to a Levi subgroup

The sheaves of words of graded representations of the dual group, with a highest weight vector of
large degree as fixed factor, have values under the left adjoint of the Langlands functor.  The maps
from these values to half-twisted crystals that vanish below a deep stratum are those from the words
of highest parts to the restrictions to the bundles of a Levi subgroup, for a Langlands functor of
this subgroup.

## Main result

* `SatakeTheory.MainEquivalence.exists_leviTransfer`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral ClassicalLanglands HopfAlgebra SatakeTheory.Parabolic MonoidalCategory
  SatakeTheory.CoarseFunctor FDComod Function Filter CurveField TensorProduct _root_.MainEquivalence

open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open DerivedGeometry.ClassicalPrestack (restrictPointsι)

namespace SatakeTheory.MainEquivalence

set_option maxHeartbeats 400000 in -- many hypotheses
/-- **Transfers of words.** -/
theorem exists_leviTransfer
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {H : Type u} [CommRing H] [HopfAlgebra k H]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
    {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
    [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
    [Algebra.FiniteType k Hd]
    [ConnectedSpace (PrimeSpectrum Hd)] (hG : HopfAlgebra.IsReductive k H)
    {P : HopfAlgebra.Pinning k H Λ} (hGd : HopfAlgebra.IsReductive k Hd)
    {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    (hη : IsClassifyingStack k Hd η)
    -- the Langlands functor
    {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (hL : IsDetLine L)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hcoeff : IsVacuumCoefficient P θ coeff)
    {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)}
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c)
    -- the parabolic subgroup of the dual group
    {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
    {l : Module.Dual ℤ Λ →+ ℤ} {π : Hd →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A}
    {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} (hD : IsLeviDatum Pd.torus l π ι ρ ζ)
    {BM : Prestack k} {ηM : classifyingPoints k B ⟶ BM.obj} (hηM : IsClassifyingStack k B ηM)
    (x : point k ⟶ schemeDeRham X)
    -- the Levi subgroup of `G`
    {μ : Module.Dual ℤ Λ} (hμ : P.IsDominant μ.toAddMonoidHom)
    (hμr : P.toBorelTorus.radicalCoroots μ.toAddMonoidHom = μ.toAddMonoidHom)
    {Pd' : HopfAlgebra.Pinning k B (Module.Dual ℤ Λ)} (hdual' : (leviPinning hG P hμ).IsDual Pd')
    (hPd' : Pd'.torus.comp (ι.comp π) = Pd.torus)
    -- the character of `P`
    (hlr : Pd.toBorelTorus.radicalCoroots l = l) {α : Module.Dual ℤ Λ}
    (hα : α ∈ Pd.toBorelTorus.simpleRoots) (h₀ : 0 < l α)
    (h : ∀ β ∈ Pd.toBorelTorus.simpleRoots, β ≠ α → l β = 0)
    (hlμ : ∀ α ∈ Pd.positiveRoots, ∀ c, Pd.IsCoroot α c → (l α = 0 ↔ c μ = 0))
    {d : Hd} {g : GroupLike k (ParabolicFunctions Pd.torus l)} (hd : IsCellFunction Pd.torus l d g)
    (hdμ : Pd.torus d = AddMonoidAlgebra.single μ 1) (hg : IsGroupLikeElem k (ι (π d)))
    -- deep types
    {t : ℤ} (ht : Scheme.Modules.HasLineDegree X.hom θ t) {I F : Type u} [Finite I]
    {C₀ : CellDatum k H I Λ (Λ →+ ℤ)} [C₀.P.IsReduced] (hev : ∀ x l, C₀.P.toLinearMap x l = l x)
    {b : C₀.P.Base} {n : b.support → ℕ} (V : ∀ i : b.support, C₀.FundamentalRep b i (n i)) [Field F]
    [Algebra k F] [IsCurveField k F] {C : TwoChartCover X.hom}
    {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
    (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
    (R : RootDecomposition P.torus C₀.P) (hC₀ : C₀.torus = P.torus) {j₀ : b.support}
    (hj₀ : μ (C₀.P.root j₀) < 0) (hj₀' : ∀ j ∈ b.support, j ≠ j₀ → μ (C₀.P.root j) = 0)
    (hb : leviBorelTorus hG (R.toBorelTorus P.isMaximalTorus b) μ.toAddMonoidHom =
      leviBorelTorus hG P.toBorelTorus μ.toAddMonoidHom)
    (β : CellDatum.DeepTypes V (t • ∑ᶠ β ∈ P.toBorelTorus.positiveCoroots, (β : Λ →+ ℤ))
      μ.toAddMonoidHom j₀) :
    -- the Langlands functor of the Levi subgroup
    ∃ (L' : StackLine (bunStack X (hopfGroup k
        (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom))))
      (S' : representationFamily X BM ⟶ (automorphicFamily k
        (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom) X : SSet.{u + 1}))
      (coeff' : (LanglandsStatement.halfTwisted L' : SSet.{u + 1}) ⟶ QCoh (point k))
      (c' : (LanglandsStatement.halfTwisted L' : SSet.{u + 1}) ⟶ QCoh (localSystems X BM))
      (e' : StableHomotopy (isStableCategory_qcoh (localSystems X BM)) ⥤
        StableHomotopy (isStableCategory_halfTwisted L')),
      IsDetLine L' ∧ IsSatakeMap (leviPinning hG P hμ).toBorelTorus Pd'.toBorelTorus ηM S' ∧
        IsVacuumCoefficient (leviPinning hG P hμ) θ coeff' ∧ SSet.PreservesSmallColimits.{u} c' ∧
        HasLanglandsLaws ηM S' coeff' c' ∧
        Nonempty (e' ⊣ StableHomotopy.map (isStableCategory_halfTwisted L')
          (isStableCategory_qcoh (localSystems X BM)) c') ∧
    ∀ (D₀ : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus) (ι.comp π))
      {G : _} (hG : IsRealisation η G) {G' : _} (hG' : IsRealisation ηM G')
      -- representations of highest weights `μ` and `n μ`
      {V₀ : (levelRepresentations _).FullSubcategory} {m : ℤ}
      (_ : HasWeight (degreeCocharacter k Hd) m V₀.obj) (_ : Simple V₀.obj)
      (_ : Pd.IsHighestWeight ((corestrict (graphHom (.id k Hd) 1).toCoalgHom).obj V₀.obj) μ)
      (_ : D₀.functor.obj V₀ ≅ characterObj _ hg)
      {W₀ : ℕ → (levelRepresentations _).FullSubcategory} (_ : ∀ n, Simple (W₀ n).obj)
      (_ : ∀ n : ℕ, HasWeight (degreeCocharacter k Hd) (n * m) (W₀ n).obj)
      (_ : ∀ n, Pd.IsHighestWeight
        ((corestrict (graphHom (.id k Hd) 1).toCoalgHom).obj (W₀ n).obj) (n • μ))
      (adj₁ : ofSheafColours _ ⋙ e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (localSystems X BG)) c ⋙ toSheafColours _)
      {A : sheafColours (localSystems X BG)}
      (_ : (ofSheafColours _ ⋙ e) ⋙ StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (localSystems X BG)) c ⋙ toSheafColours _ ≅ tensorRight A),
      let V := (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus)).ι ⋙
        corestrict (graphHom (.id k Hd) 1).toCoalgHom ⋙ hG.sheaves
      let V' := D₀.functor ⋙ hG'.sheaves
      let v := colourPullback (evaluationAt x BG)
      let v' := colourPullback (evaluationAt x BM)
      let S := StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (localSystems X BG)) c ⋙ toSheafColours _
      let e₁ := ofSheafColours (localSystems X BG) ⋙ e
      let e₁' := ofSheafColours (localSystems X BM) ⋙ e'
      let 𝒪 (m : ℕ) := vanishingHalfTwisted L (β.below (X := X) C δ (genus k F) m)
      ∃ N : ℕ,
        let G := LabelWord.sheavesWith (x := x) V (W₀ N)
        let G' := LabelWord.sheavesWith (x := x) V' (W₀ N)
        let a₀ (a) := (LabelWord.mulWith (x := x) V (W₀ N) V₀ a).hom
        let a₀' (a) := (LabelWord.mulWith (x := x) V' (W₀ N) V₀ a).hom
        -- the actions of `V₀` at `x`
        ∃ (W W' : HoHalfTwisted L ⥤ HoHalfTwisted L) (adjW : W ⊣ W')
          (w : W ⋙ S ≅ S ⋙ tensorLeft (v.obj (V.obj V₀)))
          (μ₀ : ∀ a, W.obj (e₁.obj (G.obj a)) ⟶ e₁.obj (G.obj ((LabelWord.mul V₀).obj a)))
          (Λ' : HoHalfTwisted L' ⥤ HoHalfTwisted L')
          (s' : tensorLeft (v'.obj (V'.obj V₀)) ⋙ e₁' ≅ e₁' ⋙ Λ')
          (ω : ∀ a, S.obj (e₁.obj (G.obj a)) ≅ G.obj a ⊗ A)
          (T : ℕ → ObjectProperty (bunStack X (hopfGroup k
            (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom))).obj)
          (hT : ∀ d, (bunStack X _).IsOpenPart (T d))
          (R : ∀ d, HoHalfTwisted L ⥤
            HoHalfTwisted (L'.pullback (restrictPointsι _ (T d) (hT d).of_hom)))
          (E : ℕ → LabelWord x _ → Prop)
          (τ : LeviTransfer e₁ G e₁' G' adjW μ₀ (fun a => s'.inv.app _ ≫ e₁'.map (a₀' a))
            (fun d => 𝒪 (N + d)) R E),
          (∀ a, _ ◁ adj₁.unit.app _ ≫ w.inv.app _ ≫ S.map (μ₀ a) = a₀ a ≫ adj₁.unit.app _) ∧
          (∀ᶠ m in atTop, ∀ T, 𝒪 (m + 1) T → 𝒪 m (W'.obj T)) ∧
          (∀ {a b} (i : a ⟶ b), S.map (e₁.map (G.map i)) ≫ (ω b).hom = (ω a).hom ≫ G.map i ▷ A) ∧
          (∀ a, S.map (μ₀ a) ≫ (ω _).hom =
            w.hom.app _ ≫ _ ◁ (ω a).hom ≫ (α_ _ _ _).inv ≫ a₀ a ▷ A) ∧
          Λ'.Additive ∧ Λ'.IsEquivalence ∧ (∀ d, (R d).Additive) ∧
          (∀ d, (τ.functor d).Additive) ∧
          -- crystals on the deep parts
          (∀ᶠ d in atTop, ∀ Y, ∃ T, 𝒪 (N + d) T ∧ Nonempty ((R d).obj T ≅ Y) ∧
            ∀ Z, 𝒪 (N + d) Z → ∀ f : (R d).obj Z ⟶ (R d).obj T, ∃ g, (R d).map g = f) ∧
          -- the words
          (∀ {d a}, E d a → ∀ Y,
            Bijective ((τ.functor d).map : (e₁'.obj (G'.obj a) ⟶ Y) → _)) ∧
          ∀ (a : LabelWord x _) {b : ℤ} {c : Fin a.length → ℤ} {w : ℕ},
            HasWeight (degreeCocharacter k Hd) b a.labels.1.obj →
            (∀ j, HasWeight (degreeCocharacter k Hd) (c j) (a.labels.2 j).obj) →
            b + ∑ j, c j = w * m → compactCrystals X _ a.crystal →
            ∀ᶠ n in atTop, E (w + n) ((LabelWord.mul (W₀ n)).obj a) ∧
              E (w + n + 1) ((LabelWord.mul V₀).obj ((LabelWord.mul (W₀ n)).obj a)) := by
  have hM := isReductive_levi hG P.toBorelTorus μ.toAddMonoidHom
  have hB := hD.isReductive hGd
  have := hD.connectedSpace
  have := hD.finiteType
  have hb₀ : ∀ j ∈ b.support, μ (C₀.P.root j) ≤ 0 := fun j hj => by
    obtain rfl | h := eq_or_ne j j₀
    exacts [hj₀.le, (hj₀' j hj h).le]
  have h₁ := exists_leviLanglandsFunctor hG hGd hdual hη hθ hθω hL hS hD hηM hμ hdual' hPd' R hb₀ hb
  obtain ⟨Qd, L', S', coeff', c', e', hp, hQt, hQ, hL', hS', hSS, hcoeff', hc₁, hc₂, h₁⟩ := h₁
  obtain ⟨⟨adj'⟩, ⟨ε⟩⟩ := h₁
  refine ⟨L', S', coeff', c', e', hL', hS', hcoeff', hc₁, hc₂, ⟨adj'⟩, ?_⟩
  intro D₀ G₀ hR G₀' hR' V₀ m hV₀ _ hV₁ i₀ W₀ _ hW₀ hW₁ adj₁ A₁ ν V V' v v' S₁ e₁ e₁' 𝒪
  by_contra goal
  have : (toSheafColours (localSystems X BM)).IsEquivalence := isEquivalence_toSheafColours _
  let adj₁' : ofSheafColours _ ⋙ e' ⊣ StableHomotopy.map (isStableCategory_halfTwisted L')
      (isStableCategory_qcoh (localSystems X BM)) c' ⋙ toSheafColours _ :=
    (toSheafColours _).asEquivalence.symm.toAdjunction.comp adj'
  -- the actions on half-twisted crystals
  have h₃ := exists_wordActions hG hGd hη hL hS hc hc' x (levelValues _) hR
    (Functor.associator _ _ _) V₀ adj₁
  obtain ⟨W, W', adjW, w, s, D, hW', hw, hD', hcov, hbot, hΔ⟩ := h₃
  have : NatTrans.IsMonoidal (Iso.refl (D₀.functor ⋙ hR'.sheaves)).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 (D₀.functor ⋙ hR'.sheaves)))
  have h₄ := exists_wordActions hM hB hηM hL' hS' hc₁ hc₂ x D₀.functor hR' (Iso.refl _) V₀ adj₁'
  obtain ⟨Λ₁, Λ', adjΛ, w', s', D', hΛ', -, hD₁, hcov', hbot', hΔ'⟩ := h₄
  have : Simple ((corestrict (graphHom (.id k Hd) 1).toCoalgHom).obj V₀.obj) :=
    simple_of_hasWeight hV₀
  -- a deep stratum
  have ev₁ := eventually_vanishing_dualAction hG hGd hdual hη hS hev hψ hδ R hC₀ hj₀ hj₀' β
    (C := C) (X := X) hV₁ hW'
  have ev₂ := eventually_exists_isoAlong hG hGd hdual hη hθ hθω hL hS hcoeff hc hc' adj hD hηM x hμ
    hμr hdual' hPd' hlr hα h₀ h hlμ hd hdμ hg ht hψ hδ R hC₀ hj₀ hj₀' hb β hL' hS' hQt hQ hSS
    hcoeff' hc₁ hc₂ adj' ε hR hR' D₀ hV₀ i₀ hW₀ hW₁ hD' hcov hD₁ hcov' hbot'
  have ev₃ := β.eventually_exists_comp_iso hψ hδ hj₀ hj₀' hG hμ R hC₀ hb hB hdual' hηM hS' hg
    ((DFunLike.congr_fun hPd' d).trans hdμ) i₀ hΛ'
  have ev₄ := β.eventually_exists_extension hψ hδ hj₀ hj₀' hG hC₀ P.isMaximalTorus R hθ hθω hL ε
  have ev := eventually_atTop.1 (ev₁.and (ev₂.and ev₃))
  obtain ⟨N, hN⟩ := ev
  obtain ⟨E₀, C₁, i₁, s₀, τ, hcar, ⟨θ₁⟩⟩ := (hN N le_rfl).2.1
  obtain ⟨⟨φ, hφ⟩, hω⟩ := hΔ (v.obj (V.obj (W₀ N)))
  obtain ⟨ω, hω₁, hω₂⟩ := hω ν
  obtain ⟨⟨ψ', hψ'⟩, -⟩ := hΔ' (v'.obj (V'.obj (W₀ N)) ⊗ E₀)
  choose S₂ σ using fun d => (hN (N + d) (Nat.le_add_right N d)).2.2
  have hT (d : ℕ) := β.isOpenPart_leviPart (X := X) C δ (genus k F) (N + d) hC₀ hj₀ hj₀'
  let E (d : ℕ) (a : LabelWord x (levelRepresentations _).FullSubcategory) : Prop :=
    IsDeepWord Pd β m N d a ∧ IsCarriedOver (β.leviPart (X := X) C δ (genus k F) (N + d) hC₀)
      (e₁'.obj ((LabelWord.multiples V' (v'.obj (V'.obj (W₀ N)) ⊗ E₀)).obj a))
  have hV₂ : IsUnit (toSkeleton (D₀.functor.obj V₀)) := congr_toSkeleton_of_iso i₀ ▸
    isUnit_toSkeleton_characterObj hg
  have := hΛ'.isEquivalence hM hηM hV₂
  have := LeviTwist.additive_map_halfTwistedAlong _ ε
  have key := θ₁.exists_leviTransfer_multiples (E' := E) φ hφ s' ψ' hψ' C₁ i₁
    (fun {d T} h => (hN (N + d) (Nat.le_add_right N d)).1 T h)
    (fun d => pullHalfTwisted (restrictPointsι _ _ (hT d).of_hom) (.refl _)) S₂
    (fun d => (σ d).some) (fun h => h.1) fun {d a} h Y =>
      h.2.bijective_map (hT d) (fun a _ => exists_finiteType_squareRootGerbe hM L' a) Y
  obtain ⟨Λ₂, s₂, T₂, hΛ₂, hΛ₃, hT₂, hT₃⟩ := key
  refine goal ⟨N, W, W', adjW, w,
    fun a => s.inv.app _ ≫ e₁.map (LabelWord.mulMultiples V _ V₀ a).hom, Λ₂, s₂, ω, _, hT, _, E, T₂,
    fun a => adj₁.map_unit_comp_map w s hw _, ev₁, hω₁, hω₂, hΛ₂, hΛ₃, fun d => inferInstance, hT₂,
    ?_, hT₃, ?_⟩
  · obtain ⟨M, hM'⟩ := eventually_atTop.1 ev₄
    exact eventually_atTop.2 ⟨M, fun d hd => hM' (N + d) (hd.trans (Nat.le_add_left _ _)) (s₀ d)⟩
  · intro a b c w ha ha' hw hP
    have h₁ := eventually_isDeepWord hG hGd hdual hD hμ hlr h₀ h hlμ hdμ hg hev R hC₀ hj₀ hj₀' β D₀
      hV₀ hV₁ i₀ hW₀ hW₁ ha ha' hw hP N
    have h₂ := eventually_isCarriedOver hG hGd hdual hD hηM hμ hdual' hPd' hlr h₀ h hlμ hd hdμ hg hψ
      hδ R hC₀ hj₀ hj₀' hb β hL' hS' hc₁ hc₂ adj' hR' D₀ hV₀ i₀ hW₀ hW₁ a ha ha' hw N hcar
    exact (h₁.and h₂).mono fun n h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩

end SatakeTheory.MainEquivalence

end
