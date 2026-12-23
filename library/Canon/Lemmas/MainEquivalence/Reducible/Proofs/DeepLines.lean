import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.UnitPoints
import Canon.Lemmas.MainEquivalence.Reducible.ProductArrows
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DeepSections
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.EdgeValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LeviTelescopes
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PairVectors

/-!
# Lines of large degree

Let `M` be a Levi subgroup of the dual group, with a character `g`. The direct images from the local
systems of `M` are telescopes of products with sheaves `Q n`, the direct images of the functions on
a cone times the lines of degree `n`.

## Main results

* `SatakeTheory.MainEquivalence.exists_deepLines`: the sheaves `Q n`, their restrictions to the local
  systems of `M`, their cohomology with values in crystals for large `n`, and the telescopes.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack Limits Pretriangulated LanglandsStatement LanglandsTheory
  LanglandsSpectral LanglandsSpectral.RankOne ClassicalLanglands HopfAlgebra SatakeTheory
  SatakeTheory.DerivedFoundations SatakeTheory.Parabolic PositiveGradedBialgebra
  SatakeTheory.CoarseFunctor _root_.MainEquivalence MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal Filter

open LanglandsTheory.BunPicard (inducedFunctor)
open Triangulated.CompactThick (telescopeMap)
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours commShiftPullback
  isTriangulated_pullbackColourMap monoidalPreadditiveColours commShiftLeftColours

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  {l : Module.Dual ℤ Λ →+ ℤ} (x : point k ⟶ schemeDeRham X)
  {ω : Module.Dual ℤ Λ} {d : Hd} {g : GroupLike k (ParabolicFunctions Pd.torus l)}
  (hl : Pd.toBorelTorus.IsDominant l) (hl₀ : ∃ α ∈ Pd.toBorelTorus.roots, l α ≠ 0)
  (hd : IsCellFunction Pd.torus l d g) (hdω : Pd.torus d = AddMonoidAlgebra.single ω 1)
  (hlω : ∀ α ∈ Pd.toBorelTorus.positiveRoots, ∀ c, Pd.toBorelTorus.IsCoroot α c →
    (l α = 0 ↔ c ω = 0))
  {BL : Prestack k} {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj}
  (hηL : IsClassifyingStack k _ ηL)
  -- the parabolic subgroup
  {B : Type u} [CommRing B] [HopfAlgebra k B] {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}
  {BM : Prestack k} {ηM : classifyingPoints k B ⟶ BM.obj} (hηM : IsClassifyingStack k B ηM)
  {ι' : ParabolicFunctions Pd.torus l →ₐc[k] B}
  {ρ' : B →ₐc[k] ParabolicFunctions Pd.torus l} (hD : IsLeviDatum Pd.torus l
    (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction Pd.torus) l)) ι' ρ' ζ)
  (D : ParabolicStack (Bialgebra.Quotient.mkBialgHom (R := k)
    (attractorIdeal (innerAction Pd.torus) l)) ι' ρ' η ηM)
  {m : D.stack ⟶ BL} (hm' : IsInducedClassifyingMap (groupLikeHom g⁻¹) D.toStack ηL m)
  (hE : D.HasEdges X x ζ (unitBijective e))

variable [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {t : ℤ} (ht : Scheme.Modules.HasLineDegree X.hom θ t)
  -- the multiples of the highest weight
  {V : ℕ → FDComod.{u, u} k Hd} [∀ n, Simple (V n)] {v₀ : ∀ n, V n} (hv : ∀ n, v₀ n ≠ 0)
  (hvg : ∀ n, (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction Pd.torus) l)).toLinearMap.lTensor
    (V n) ((V n).coact (v₀ n)) =
      v₀ n ⊗ₜ[k] ((g ^ n : GroupLike k _) : ParabolicFunctions Pd.torus l))
  {𝒱 : ℕ → ColoursQCoh hm BG}
  (h𝒱 : ∀ n, IsRepresentationClass η (degreeZero (V n)) (toSkeleton (𝒱 n)))
  {χ : ℕ → ColoursQCoh hm BL} (hχ : ∀ n : ℕ, IsRepresentationClass ηL
    (degreeZero (characterComodule (AddMonoidAlgebra.single (n : ℤ) (1 : k))
      (AddMonoidAlgebra.isGroupLikeElem_single_one _))) (toSkeleton (χ n)))
  (p : ∀ n, χ 1 ⊗ χ n ≅ χ (n + 1)) (i : 𝟙_ _ ≅ χ 0)
  {R : ColoursQCoh hm (localSystems X BM) ⥤ ColoursQCoh hm (localSystems X BG)}
  (aR : pullbackColourMap hm (localSystemsMap X (D.ofLevi ≫ D.toWhole)) ⊣ R)

include hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' adj hl hl₀ hd hdω hlω hηL hηM hD hm' hE ht hv hvg
  h𝒱 hχ

set_option maxHeartbeats 400000 in -- many hypotheses
/-- **Deep lines.** -/
theorem exists_deepLines {A : ColoursQCoh hm (localSystems X BG)}
    (ν : ((CoarseFunctor.toColours hm _).inv ⋙ e) ⋙ StableHomotopy.map _ _ c ⋙
      CoarseFunctor.toColours hm _ ≅ tensorRight A)
    -- open parts that contain the bundles below degree `n`
    {U : ℕ → ObjectProperty (bunStack X (hopfGroup k H)).obj}
    (hU : ∀ᶠ n in atTop, (bunStack X (hopfGroup k H)).IsOpenPart (U n))
    (hU₁ : ∀ᶠ n : ℕ in atTop, ∀ T, (vanishingHalfTwisted L (U n)).leftOrthogonal T →
      ∀ (M : BunPoint X (leviGroup (innerAction P.torus) ω.toAddMonoidHom))
        [Algebra.Smooth k M.algebra], HasBorelDegree (leviBorelTorus hG P.toBorelTorus _) M
          (t • ∑ᶠ β ∈ P.toBorelTorus.positiveCoroots, (β : Λ →+ ℤ) - n • ω.toAddMonoidHom) →
        HasNoConstantTerm P.torus _ T M)
    (hU₂ : ∀ᶠ n : ℕ in atTop, ∀ {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.toBorelTorus.borel},
      (∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1) →
      ∀ {V : BunPoint X P.toBorelTorus.torusGroup}, (∀ χ, HasFibreDegree
        (V.torsor.associatedBundle (FDComod.character k χ)) ((t • ∑ᶠ β ∈
          P.toBorelTorus.positiveCoroots, (β : Λ →+ ℤ) - n • ω.toAddMonoidHom) χ)) →
      ∀ E : BundlesOfType X (groupMap r) V, Function.Bijective (algebraMap k E.right.algebra) →
        ¬ U n ((inducedFunctor X P.toBorelTorus.borelInclusion).obj E.right) →
          ∃ W : BunPoint X (leviBorelTorus hG P.toBorelTorus ω.toAddMonoidHom).borelGroup, Nonempty
            (E.right ≅ (inducedFunctor X (groupMap
              (leviBorelInclusion P.toBorelTorus hG ω.toAddMonoidHom))).obj W))
    (hU₃ : ∀ᶠ n : ℕ in atTop, ∀ {a b : ℕ} (_ : a + b = n) {f : 𝒱 a ⊗ 𝒱 b ⟶ 𝒱 n}, f ≠ 0 →
      ∀ T, vanishingHalfTwisted L (U n) T → Function.Bijective fun g : e.obj _ ⟶ T =>
        e.map ((CoarseFunctor.toColours hm _).inv.map
          ((pullbackColourMap hm (evaluationAt x BG)).map f)) ≫ g) :
    let v := pullbackColourMap hm (evaluationAt x BG)
    let v' := pullbackColourMap hm (evaluationAt x BL)
    let r := pullbackColourMap hm (localSystemsMap X (D.ofLevi ≫ m))
    let q := pullbackColourMap hm (localSystemsMap X (D.ofLevi ≫ D.toWhole))
    let S := StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c ⋙ CoarseFunctor.toColours hm _
    ∃ (Q : ℕ → ColoursQCoh hm (localSystems X BG)) (κ : ∀ n, Q n ⟶ Q (n + 1) ⊗ v.obj (𝒱 1))
      (π : ∀ n, 𝒱 1 ⊗ 𝒱 n ⟶ 𝒱 (n + 1))
      -- the restrictions to the Levi subgroup
      (ε : ∀ n, q.obj (Q n) ⟶ r.obj (v'.obj (χ n)))
      (φ : ∀ n, (pullbackColourMap hm (D.ofLevi ≫ m)).obj (χ n) ⊗
        (pullbackColourMap hm (D.ofLevi ≫ D.toWhole)).obj (𝒱 n) ⟶ 𝟙_ _),
      (∀ n, π n ≠ 0) ∧ (∀ n, φ n ≠ 0) ∧
      (∀ n, exteriorMul _ _ (p n).hom (π n) ≫ φ (n + 1) = (φ 1 ⊗ₘ φ n) ≫ (λ_ _).hom) ∧
      -- crystals without maps to deep ones
      (∀ a b : ℤ, ∀ᶠ n in atTop, ∀ T, (halfTwistedTStructure hG L).le b T →
        (vanishingHalfTwisted L (U n)).leftOrthogonal T → ∀ f : (𝟙_ _)⟦a⟧ ⟶ Q n ⊗ S.obj T, f = 0) ∧
      -- deep crystals
      (∀ (w : ℕ) (a : ℤ) {Y : ColoursQCoh hm (localSystems X BG)}
        (_ : v.obj (𝒱 w) ⊗ (𝟙_ _)⟦a⟧ ≅ Y) {B : ℕ → ColoursQCoh hm (localSystems X BG)}
        (β : ∀ n, v.obj (𝒱 n) ⊗ Y ≅ B n) {s : ∀ n, v.obj (𝒱 1) ⊗ B n ⟶ B (n + 1)},
        (∀ n, _ ◁ (β n).hom ≫ s n =
          (α_ _ _ _).inv ≫ (μ v _ _ ≫ v.map (π n)) ▷ Y ≫ (β (n + 1)).hom) →
        ∃ q : ∀ n, (𝟙_ _)⟦a⟧ ⟶ Q (w + n) ⊗ B n,
          (∀ n, q n ≫ κ (w + n) ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ s n = q (n + 1)) ∧
          ∀ b : ℤ, ∀ᶠ n in atTop, ∀ T, (halfTwistedTStructure hG L).le b T →
            vanishingHalfTwisted L (U (w + n)) T →
              Function.Bijective fun f : B n ⟶ S.obj T => q n ≫ Q (w + n) ◁ f) ∧
      -- direct images as telescopes
      ∀ (w₀ w : ℕ) {Y : ColoursQCoh hm (localSystems X BG)}
        {N : ColoursQCoh hm (localSystems X BM)} (f : r.obj (v'.obj (χ (w₀ + w))) ⊗ q.obj Y ⟶ N),
        D.weightsLE x ζ 0 ((CoarseFunctor.toColours hm _).inv.obj ((pullbackColourMap hm
          (fibreProduct.fst _ _ ≫ localSystemsMap X m : reducedSystems x D.ofLevi ⟶
            localSystems X BL)).obj (v'.obj (χ (w₀ + w))) ⊗
              (pullbackColourMap hm (D.toWholeSystems X x)).obj Y)) →
        (ObjectProperty.localizingClosure.{u} fun E : StableHomotopy (isStableCategory_qcoh
          (localSystems X BM)) => ∃ d < 0, IsWeightColour X ηM ζ d E).trW
            ((CoarseFunctor.toColours hm _).inv.map f) →
        ∀ {B : ℕ → ColoursQCoh hm (localSystems X BG)} (β : ∀ n, v.obj (𝒱 n) ⊗ Y ≅ B n)
          {s : ∀ n, v.obj (𝒱 1) ⊗ B n ⟶ B (n + 1)}, (∀ n, _ ◁ (β n).hom ≫ s n =
            (α_ _ _ _).inv ≫ (μ v _ _ ≫ v.map (π n)) ▷ Y ≫ (β (n + 1)).hom) →
        ∃ (Z : _) (y : _ ⟶ Z) (δ' : _) (ψ : Z ⟶ R.obj N),
          Triangle.mk (telescopeMap.{u} (fun n => Q (w₀ + (w + n)) ⊗ B n) fun n =>
            κ (w₀ + (w + n)) ▷ B n ≫ (α_ _ _ _).hom ≫ _ ◁ s n) y δ' ∈
              distTriang (ColoursQCoh hm (localSystems X BG)) ∧
          (∀ n : ℕ, Sigma.ι (fun n : ULift.{u} ℕ => Q (w₀ + (w + n.down)) ⊗ B n.down) ⟨n⟩ ≫ y ≫ ψ =
            productArrow aR (ε (w₀ + (w + n))) (_ ◁ q.map (β n).inv ≫ contraction r q
              (chainIso v' p i (K := fun n => v'.obj (χ (w₀ + (w + n)))) (fun n =>
                Functor.Monoidal.μIso v' _ _ ≪≫ v'.mapIso (p (w₀ + (w + n)))) n).hom
                  (valueForm x _ _ (φ n)) Y ≫ f)) ∧
          ∀ a : ℤ, Function.Bijective fun v : (𝟙_ _)⟦a⟧ ⟶ Z ⊗ A => v ≫ ψ ▷ A := by
  intro v v' r q S'
  have : Algebra.Smooth k (AddMonoidAlgebra k ℤ) := (isReductive_addMonoidAlgebra k ℤ).1
  have : Algebra.FiniteType k (Hd ⊗[k] AddMonoidAlgebra k ℤ) :=
    .trans (S := Hd) inferInstance inferInstance
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := geometricallyConnected_of_isAlgClosed X.hom
  have hηB := isClassifyingStack_productClassifyingMap hη hηL
  -- the cone
  obtain ⟨Z, f, ζ', hf⟩ := exists_isAffineQuotient hηB (invariantCoaction (graphHom
    (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction Pd.torus) l)) g))
  have hf' := hasPerfectFibres_of_isAffineMorphism (isAffineMorphism_localSystemsMap (X := X)
    hf.leftFibrations_points (hf.isAffineMorphism hηB))
  have := isLeftAdjoint_pullbackColourMap_of_inverseImage (hm := hm)
    (isLeftAdjoint_of_hasPerfectFibres hf')
  let aF := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hm (localSystemsMap X f))
  let 𝓜 := (pullbackColourMap hm (localSystemsMap X f)).rightAdjoint.obj (𝟙_ _)
  have hα (N) : Function.Bijective fun φ : N ⟶ 𝓜 =>
      (pullbackColourMap hm (localSystemsMap X f)).map φ ≫ aF.counit.app (𝟙_ _) :=
    (aF.homEquiv N (𝟙_ _)).symm.bijective
  have hP' := hasPerfectFibres_localSystemsMap_fst (X := X) (V := BG)
    (isPerfectArtinStack_localSystems (isReductive_addMonoidAlgebra k ℤ) hηL)
  have := isLeftAdjoint_pullbackColourMap_of_inverseImage (hm := hm)
    (isLeftAdjoint_of_hasPerfectFibres hP')
  let aΓ := CategoryTheory.Adjunction.ofIsLeftAdjoint
    (pullbackColourMap hm (localSystemsMap X (prod.fst BG BL)))
  let Γ := (pullbackColourMap hm (localSystemsMap X (prod.fst BG BL))).rightAdjoint
  have hΓ := preservesCoproducts_directImage hP' aΓ
  have hΓ' (M N) := isIso_projectionMapRight_of_hasPerfectFibres hP' aΓ M N
  obtain ⟨Q₀, ⟨a₀⟩, -⟩ := exists_push_toWholeSystems hGd hD hη hηM D x
  have := isLeftAdjoint_pullbackColourMap_of_inverseImage (hm := hm) a₀.isLeftAdjoint
  let aQ := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hm (D.toWholeSystems X x))
  -- the vectors on the cone
  obtain ⟨κ₀, hκ₀⟩ := hf.exists_section_of_graphHom hη hηL (hv 1) (hvg 1)
    (isRepresentationClass_tensorObj hη hηL (h𝒱 1) (hχ 1))
  obtain ⟨κ, π, h₁, h₂, h₃, h₄⟩ := exists_exteriorVectors hGd hη hηL hl hf hv hvg h𝒱 hχ p hκ₀
  obtain ⟨u, hu⟩ := (bijective_functionsMap hf' hα _ _).2
    (aF.counit.app (𝟙_ _) ≫ valueVector x (κ 1))
  have hπ (n : ℕ) : π n ≠ 0 := fun h => h₃ n (by rw [h, exteriorMul_zero])
  obtain ⟨ε, φ, hφ, hφ', H⟩ := exists_leviTelescope x hGd hη hηL hηM hl hl₀ hD D hd hdω hlω hm' hf
    hv hvg h𝒱 hπ hχ p i (h₂ 1) hα hu aΓ hΓ aQ aR
  let G := pullbackColourMap hm (localSystemsMap X (prod.snd BG BL))
  refine ⟨fun n => Γ.obj (𝓜 ⊗ G.obj (v'.obj (χ n))), fun n => imageStep G
    (u ≫ _ ◁ (exteriorIso (evaluationIso x (prod.fst BG BL)) (evaluationIso x (prod.snd BG BL))
      (χ 1) (𝒱 1)).hom) (μ v' _ _ ≫ v'.map (p n).hom) aΓ, π, fun n => ε.app (v'.obj (χ n)), φ, hπ,
    hφ, hφ', eventually_section_eq_zero hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' x hl hl₀ hd hdω
      hlω hηL ht hχ i hf hα aΓ hU₁, fun w a Y y B β s hs => ?_,
    fun w₀ w Y N f' hY hf'' B β s hs => ?_⟩
  · obtain ⟨b, z, hz, hz'⟩ := exists_imageVector_pairs hf' hα p i π h₄ hu aΓ w
    obtain ⟨q, hq, hq'⟩ := exists_vectors_of_products hz y β hs
    exact ⟨q, hq, fun b' => (eventually_bijective_pairs hθ hθω hG hGd hdual hη hL hS hcoeff hc hc'
      adj x hl hl₀ hd hdω hlω hηL ht hv hvg h𝒱 hχ hf hα aΓ hU hU₂ hU₃ h₂ b hz' a b').mono
        fun n h T hT hT' => hq' n (h T hT hT')⟩
  · obtain ⟨y, b, hy, H'⟩ := H (K := fun n => v'.obj (χ (w₀ + (w + n))))
      (fun n => Functor.Monoidal.μIso v' _ _ ≪≫ v'.mapIso (p (w₀ + (w + n)))) Y
    obtain ⟨y', b', h₅, h₆⟩ := exists_telescope_products aR hy (H' f') β fun n =>
      (hs n).trans (Category.assoc _ _ _).symm
    refine ⟨_, y', b', _, h₅, h₆, bijective_directImageArrow hGd hη hηM hD D x
      (isCocomplete_halfTwisted L) hc adj hE ν hY ?_ _ aQ aR⟩
    have h₇ {E : _} (j : E ≅ _) : ObjectProperty.trW (ObjectProperty.localizingClosure.{u}
        fun E : StableHomotopy (isStableCategory_qcoh (localSystems X BM)) =>
          ∃ d < 0, IsWeightColour X ηM ζ d E)
            ((CoarseFunctor.toColours hm _).inv.map (j.hom ≫ f')) := by
      rw [Functor.map_comp]
      exact (MorphismProperty.cancel_left_of_respectsIso _ _ _).2 hf''
    exact h₇ _

end SatakeTheory.MainEquivalence
