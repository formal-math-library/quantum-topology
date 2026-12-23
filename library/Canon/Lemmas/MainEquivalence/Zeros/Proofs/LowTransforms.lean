import Canon.Lemmas.MainEquivalence.Zeros.Proofs.CharacterProducts
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.DegreeBounds
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.TransformCoefficients

/-!
# Transforms of half-twisted crystals without constant terms

Let `T` be a half-twisted crystal on the stack of `G`-bundles on a curve.  Its transform on the
stack of lines is the direct image of the functions on the cone of highest weight vectors of the
dual group, times the value of the Langlands functor at `T` and the Poincaré kernel.  If `T` has no
constant terms at the bundles of a Levi subgroup of a large degree, the transform is bounded above
near the lines of this degree.

See more: Frenkel, Gaitsgory and Vilonen, *On the geometric Langlands conjecture*, Section 5.

## Main results

* `SatakeTheory.MainEquivalence.exists_kernel_isLENearDegree`: this bound.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry
open DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne
open ClassicalLanglands HopfAlgebra SatakeTheory.DerivedFoundations SatakeTheory.Parabolic
open SatakeTheory.CoarseFunctor _root_.MainEquivalence
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

section Classes

variable {k : Type u} [Field k] [CharZero k]

/-- **Direct images of products** with an invertible class from the base. -/
theorem IsImageClass.mul_pullbackClass {P S : Prestack k} {p : P ⟶ S} {f : SheafClasses P}
    {e : SheafClasses S} (h : IsImageClass p f e) {u : SheafClasses S} (hu : IsUnit u) :
    IsImageClass p (f * pullbackClass p u) (e * u) := by
  obtain ⟨F, E, ε, hε, rfl, rfl⟩ := h
  obtain ⟨K, rfl⟩ : ∃ K : sheafColours S, toSkeleton K = u := Quotient.exists_rep u
  obtain ⟨K', ⟨i⟩⟩ := exists_tensorIso_of_isUnit hu
  obtain ⟨_, -⟩ := ExactPairing.exists_of_tensorIso i.symm (β_ _ _ ≪≫ i)
  exact ⟨_, _, _, (colourPullback p).bijective_map_comp_whiskerRight hε K' K,
    (Skeleton.toSkeleton_tensorObj _ _).trans
      (congrArg (toSkeleton F * ·) (Tori.toSkeleton_colourPullback p K)),
    Skeleton.toSkeleton_tensorObj _ _⟩

/-- Values of a class at points, multiplied with those of a class on the curve. -/
theorem valuesClass_mul_pullbackClass {X : Over (Spec (CommRingCat.of k))} {T B : Prestack k}
    {ι : Type u} [Fintype ι] (σ : prod T (schemeDeRham X) ⟶ B) (a : SheafClasses B)
    (m : SheafClasses (schemeDeRham X)) :
    valuesClass (ι := ι) σ (fun _ => a) * pullbackClass (prod.snd T (tuplesDeRham X ι))
        (∏ i, pullbackClass (Tori.entryPoint X i) m) =
      valuesClass (𝟙 _) fun _ => pullbackClass σ a * pullbackClass (prod.snd _ _) m := by
  rw [valuesClass, valuesClass, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_mul, pullbackClass_pullbackClass, pullbackClass_pullbackClass,
    pullbackClass_pullbackClass, Category.comp_id, Prestack.prod.map_snd]

open Joint in
/-- Bounds near the lines of a degree respect isomorphisms. -/
theorem _root_.MainEquivalence.IsLENearDegree.of_iso
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {X : Over (Spec (CommRingCat.of k))}
    {P P' : StableHomotopy (isStableCategory_qcoh (bunStack X (lineUnits k)).deRham)} {n d : ℤ}
    (h : IsLENearDegree P n d) (i : P ≅ P') : IsLENearDegree P' n d :=
  fun ℓ _ hℓ _ q hq => (h ℓ hℓ q hq).imp fun _ hf => ⟨hf.1, fun ℓ' _ g hℓ' hg =>
    (DerivedCategory.isLE_iff _ _).2 fun j hj => ((DerivedCategory.isLE_iff _ _).1
      (hf.2 ℓ' g hℓ' hg) j hj).of_iso ((DerivedCategory.homologyFunctor _ j).mapIso
        ((chartComplex ℓ').mapIso i.symm))⟩

/-- Pullbacks of inverse classes are inverse. -/
theorem pullbackClass_inv_mul {Y Y' : Prestack k} (φ : Y' ⟶ Y) (u : (SheafClasses Y)ˣ) :
    pullbackClass φ (u⁻¹).val * pullbackClass φ u.val = 1 := by
  rw [← map_mul, u.inv_mul, map_one]

end Classes

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H Λ Hd : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {BG BL Z : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  (hG : IsReductive k H) {P : Pinning k H Λ} (hGd : IsReductive k Hd)
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  (hL : IsDetLine L) (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {l : Module.Dual ℤ Λ →+ ℤ} {μ : Module.Dual ℤ Λ} {d : Hd}
  {g : GroupLike k (ParabolicFunctions Pd.torus l)} (hl : Pd.toBorelTorus.IsDominant l)
  (hl₀ : ∃ α ∈ Pd.toBorelTorus.roots, l α ≠ 0) (hd : IsCellFunction Pd.torus l d g)
  (hdμ : Pd.torus d = AddMonoidAlgebra.single μ 1)
  (hlμ : ∀ α ∈ Pd.toBorelTorus.positiveRoots, ∀ c, Pd.toBorelTorus.IsCoroot α c →
    (l α = 0 ↔ c μ = 0))
  {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj} (hηL : IsClassifyingStack k _ ηL)
  {ζ' : (ClassicalPrestack.quotient (affineAction (invariantCoaction (graphHom
    (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction Pd.torus) l))
      g)))).animatedPoints ⟶ Z.obj} {f : Z ⟶ prod BG BL}
  (hf : IsAffineQuotient (productClassifyingMap η ηL) _ ζ' f)
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {𝓜 : ColoursQCoh hm (localSystems X (prod BG BL))}
  {α : (pullbackColourMap hm (localSystemsMap X f)).obj 𝓜 ⟶ 𝟙_ _}
  (hα : ∀ N, Function.Bijective fun φ : N ⟶ 𝓜 =>
    (pullbackColourMap hm (localSystemsMap X f)).map φ ≫ α) {t : ℤ}
  (ht : Scheme.Modules.HasLineDegree X.hom θ t) {χ : ColoursQCoh hm BL}
  (hχ : IsRepresentationClass ηL (degreeZero (characterComodule (AddMonoidAlgebra.single 1 (1 : k))
    (AddMonoidAlgebra.isGroupLikeElem_single_one _))) (toSkeleton χ))

include hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' hl hl₀ hd hdμ hlμ hηL hf hα ht hχ

/-- **Half-twisted crystals without constant terms** at the bundles of degree `n` have transforms
that are bounded above near the lines of degree `n`, for large `n`, by any given bound. -/
theorem exists_kernel_isLENearDegree :
    ∃ (ℓ : (SheafClasses (schemeDeRham X))ˣ)
      (K : SheafClasses (prod (localSystems X BL) (bunStack X (lineUnits k)).deRham)),
      (∀ y : point k ⟶ schemeDeRham X, pullbackClass y (ℓ : SheafClasses (schemeDeRham X)) = 1) ∧
      (∀ (κ : Type u) [Fintype κ], pullbackClass (Prestack.prod.map (𝟙 _) (divisorOfTuple X κ)) K =
        valuesClass (𝟙 _) fun _ => pullbackClass (Tori.universalMap X BL) (toSkeleton χ) *
          pullbackClass (prod.snd _ _) ℓ) ∧
      ∀ a b : ℤ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ T : StableHomotopy (isStableCategory_halfTwisted L),
        (halfTwistedTStructure hG L).le a T →
        (∀ (M : BunPoint X (leviGroup (innerAction P.torus) μ.toAddMonoidHom))
          [Algebra.Smooth k M.algebra], HasBorelDegree (leviBorelTorus hG P.toBorelTorus _) M
            (t • ∑ᶠ β ∈ P.toBorelTorus.positiveCoroots, (β : Λ →+ ℤ) - n • μ.toAddMonoidHom) →
              HasNoConstantTerm P.torus _ T M) →
        ∀ A : (QCoh (bunStack X (lineUnits k)).deRham : SSet.{u + 1}) _⦋0⦌,
          IsImageClass (prod.snd (localSystems X (prod BG BL)) (bunStack X (lineUnits k)).deRham)
            (pullbackClass (prod.fst _ _) (toSkeleton 𝓜 * pullbackClass
              (localSystemsMap X (prod.fst BG BL)) (sheafClass (c.app _ T.as.as))) *
                pullbackClass (Prestack.prod.map (localSystemsMap X (prod.snd BG BL)) (𝟙 _)) K)
            (sheafClass A) → IsLENearDegree (hoObj A) n b := by
  obtain ⟨M, K, r, c₁, c₂, rt, i, F₀, ψ₀, q₀, hM, hK, hr, hc₂, hc₁, hcμ, hF₀, hψ₀, h⟩ :=
    exists_isZerosCoefficient_tuples hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' hl hl₀ hd hdμ hlμ
      hηL hf hα hχ
  have hμ : P.toBorelTorus.IsDominant μ.toAddMonoidHom := by
    obtain ⟨V, _, -, -, -, hV⟩ := hd.exists_simple_isHighestWeight hGd Pd.toBorelTorus hl hdμ 1
    exact isDominant_of_isHighestWeight hG hGd hdual (one_nsmul μ ▸ hV)
  obtain ⟨N₀, hN₀⟩ := exists_forall_isLENearDegree i hG hr hc₂ hc₁ hμ hcμ hF₀ ht hψ₀
  obtain ⟨ν, c₃, hν, hc₃, hcν, h⟩ := h N₀
  obtain ⟨E, hE, hE'⟩ := exists_divisorCharacter hηL hM
  obtain ⟨e, he⟩ := RK1.isUnit_sheafClass hE
  obtain ⟨l, hl⟩ := RK1.isUnit_sheafClass hM
  have hdiv (κ : Type u) [Fintype κ] : pullbackClass (divisorOfTuple X κ) (e⁻¹).val =
      ∏ i, pullbackClass (Tori.entryPoint X i) (l⁻¹).val := by
    have h₁ : pullbackClass (divisorOfTuple X κ) e.val =
        ∏ i, pullbackClass (Tori.entryPoint X i) l.val := by
      rw [he, hl, hE']
    have h₂ := pullbackClass_inv_mul (divisorOfTuple X κ) e
    have h₃ : (∏ i : κ, pullbackClass (Tori.entryPoint X i) (l⁻¹).val) *
        ∏ i : κ, pullbackClass (Tori.entryPoint X i) l.val = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => pullbackClass_inv_mul _ l
    rw [h₁] at h₂
    exact (left_inv_eq_right_inv h₂ ((mul_comm _ _).trans h₃))
  refine ⟨l⁻¹, K * pullbackClass (prod.snd _ _) (e⁻¹).val, fun y => ?_, fun κ _ => ?_,
    fun a b => ?_⟩
  · have h₁ := pullbackClass_inv_mul y l
    rwa [hl, RK1.pullbackClass_point_eq_one hM, mul_one] at h₁
  · rw [map_mul, hK, pullbackClass_pullbackClass, Prestack.prod.map_snd,
      ← pullbackClass_pullbackClass, hdiv, valuesClass_mul_pullbackClass]
  refine ⟨(2 * curveGenus X + 1) + (a + N₀ + curveGenus X - q₀ - b).toNat,
    fun n hn T hT hM A hA => ?_⟩
  obtain ⟨A₀, hA₀⟩ := exists_sheafClass_eq (Prestack.sheafClass A * e.val)
  have hA' : IsImageClass (prod.snd (localSystems X (prod BG BL)) (bunStack X (lineUnits k)).deRham)
      (pullbackClass (prod.fst _ _) (toSkeleton 𝓜 * pullbackClass
        (localSystemsMap X (prod.fst BG BL)) (sheafClass (c.app _ T.as.as))) *
          pullbackClass (Prestack.prod.map (localSystemsMap X (prod.snd BG BL)) (𝟙 _)) K)
      (sheafClass A₀) := by
    have h₁ : pullbackClass (Prestack.prod.map (localSystemsMap X (prod.snd BG BL)) (𝟙 _))
        (K * pullbackClass (prod.snd _ _) (e⁻¹).val) * pullbackClass
          (prod.snd (localSystems X (prod BG BL)) (bunStack X (lineUnits k)).deRham) e.val =
        pullbackClass (Prestack.prod.map (localSystemsMap X (prod.snd BG BL)) (𝟙 _)) K := by
      rw [map_mul, pullbackClass_pullbackClass, Prestack.prod.map_snd, Category.comp_id, mul_assoc,
        pullbackClass_inv_mul, mul_one]
    have h₂ := hA.mul_pullbackClass e.isUnit
    rwa [← hA₀, mul_assoc, h₁] at h₂
  obtain ⟨N, τ, hτ, hN⟩ := h T A₀ hA'
  have hcard (m : ℕ) : Fintype.card (ULift.{u} (Fin m)) = m := by simp
  have key := hN₀ hν hc₃ hcν hT hτ (Iso.refl _) (j := n) (fun j' hj => by simpa using hj)
    (by rw [hcard]; omega) (hN n (by omega)) (E := e) (by rw [he]; exact hE' _)
    (fun M _ hd' => hM M (by rwa [hcard] at hd'))
  rw [hcard] at key
  have i₁ : Nonempty ((hoTensor (e⁻¹).val).obj (hoObj A₀) ≅ hoObj A) := by
    refine sheafClass_eq_iff.1 ((sheafClass_hoTensor (e⁻¹).val (hoObj A₀)).trans ?_)
    change Prestack.sheafClass A₀ * _ = _
    rw [hA₀, mul_assoc, e.mul_inv, mul_one]
  obtain ⟨i₁⟩ := i₁
  refine (key.of_iso i₁).mono ?_
  have : a + (μ P.toBorelTorus.twoRho - 1) * n + N₀ + curveGenus X -
      (μ P.toBorelTorus.twoRho * n + q₀) = a - n + N₀ + curveGenus X - q₀ := by ring
  exact this.trans_le (by omega)

end SatakeTheory.MainEquivalence

end
