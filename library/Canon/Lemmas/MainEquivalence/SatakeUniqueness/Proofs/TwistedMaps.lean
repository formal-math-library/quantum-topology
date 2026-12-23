import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.ValueComparison
import Canon.Lemmas.SatakeTheory.Centre.Action
import Canon.Lemmas.SatakeTheory.Tori.Scalars.FullTransports
import Canon.Lemmas.SatakeTheory.Unique.Final.Proofs.LineFactors
import Canon.Lemmas.SatakeTheory.Unique.Proofs.InverseTwist

/-!
# Satake functors differ by a twist

The values of a Satake functor on irreducible representations differ from those of a constructed
Satake functor by line bundles on the curve.  After twists by local systems of the centre two Satake
functors have the values of the constructed one, so they are naturally equivalent.  As twists are
invertible, the two Satake functors differ by a twist.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main results

* `SatakeTheory.MainEquivalence.ConstructedSatake.areNaturallyEquivalentOver_of_valueClass`: maps with
  the same classes of values.
* `SatakeTheory.MainEquivalence.ConstructedSatake.exists_twist`: Satake functors differ by a twist.
-/

universe w u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  FactorisationOperad SatakeTheory.OneLabel SatakeTheory.LocalHecke
open ClassicalLanglands hiding schemePrestack
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Maps that agree after an equivalence over the base are naturally equivalent. -/
theorem areNaturallyEquivalentOver_of_precomp {X Y Z S : SSet.{u}} [Quasicategory Z] {p : X ⟶ S}
    {q : Y ⟶ S} {r : Z ⟶ S} {e : X ⟶ Y} (he : IsEquivalenceOver p q e) {F G : Y ⟶ Z}
    (hF : F ≫ r = q) (hG : G ≫ r = q) (h : AreNaturallyEquivalentOver r (e ≫ F) (e ≫ G)) :
    AreNaturallyEquivalentOver r F G := by
  have := h.innerFibration
  obtain ⟨-, g, -, -, hg⟩ := he
  have key {F : Y ⟶ Z} (hF : F ≫ r = q) : AreNaturallyEquivalentOver r (g ≫ e ≫ F) F :=
    Category.assoc g e F ▸ Category.id_comp F ▸
      CatTransfer.areNaturallyEquivalentOver_comp_right F hF hg
  exact areNaturallyEquivalentOver_trans (areNaturallyEquivalentOver_symm (key hF))
    (areNaturallyEquivalentOver_trans (CatTransfer.areNaturallyEquivalentOver_comp_left g h)
      (key hG))

/-- Values of representations over one step lie over it. -/
theorem twistedIndex_app_eq {k H A : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [CommRing A] [HopfAlgebra k A]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {W : Prestack k}
    {R : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (representationFamily.proj X W))}
    {Φ : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hΦ : Φ ≫ automorphicFamily.proj k H X = representationFamily.proj X W)
    {V : FDComod.{u, u} k A} {v} (hv : R.toFunctor.obj V = HomotopyCategory.mk v) :
    (twistedIndex k H X).obj (HomotopyCategory.mk (Φ.app _ v)) = steps 1 :=
  have hT : mapHo Φ ⋙ twistedIndex k H X = indexFunctor (representationFamily.proj X W) :=
    (mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor hΦ)
  (congrArg (fun T => T.obj (HomotopyCategory.mk v)) hT).trans (hv ▸ R.obj_toFunctor V)

namespace ConstructedSatake

attribute [local instance] CrystalPoint.smooth_of_fullSubcategory
  CrystalPoint.isSeparated_of_fullSubcategory

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A] [HopfAlgebra k A]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hH : HopfAlgebra.IsReductive k H} {𝒜 : HalfFormAtlas X} {F₀ : AdjointForm k H}
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (CrystalPoint.schemePrestack Y.obj)}
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k A (Module.Dual ℤ Λ)}
  {W : Prestack k} {η : classifyingPoints k A ⟶ W.obj}
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  (T : ConstructedSatake hH 𝒜 F₀ hL E P Pd η) [Algebra.FiniteType k A]
  [ConnectedSpace (PrimeSpectrum A)] (hA : HopfAlgebra.IsReductive k A)
  (hη : IsClassifyingStack k A η) [InnerFibration (automorphicFamily.proj k H X)]
  [Quasicategory (automorphicFamily k H X : SSet.{u + 1})]
  (hA₀ : IsCoCartesianFibration (automorphicFamily.proj k H X))
  (hQ : HasTuples (indexFunctor (automorphicFamily.proj k H X)))

include hA hη

section Values

variable {R : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (representationFamily.proj X W))}
  (hRe : R.IsExchanged) [PreservesFiniteCoproducts R.toFiber]
  (hRl : ∀ V (c : k), R.toFunctor.map (c • 𝟙 V) = scalarMap _ fun _ => c)
  (hR : ∀ V, ∃ v, R.toFunctor.obj V = HomotopyCategory.mk v ∧
    IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v)

include hRe hRl hR

/-- **Maps to the half-twisted sheaves are known from the classes of their values** on irreducible
representations. -/
theorem areNaturallyEquivalentOver_of_valueClass
    {Φ Ψ : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hΦ : PreservesValuesAndColimits (representationFamily.proj X W)
      (automorphicFamily.proj k H X) Φ) (hΦt : IsIdentityOnTuples Φ)
    (hΨ : PreservesValuesAndColimits (representationFamily.proj X W)
      (automorphicFamily.proj k H X) Ψ) (hΨt : IsIdentityOnTuples Ψ)
    (hc : ∀ Ξ ∈ [Φ, Ψ], ∀ V : FDComod.{u, u} k A, Simple V → ∀ v,
      R.toFunctor.obj V = HomotopyCategory.mk v →
        IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v → ∀ hy,
          crystalClass hL (y := HomotopyCategory.mk (Ξ.app _ v)) hy (alone _) =
            (imageFunctor hA₀ hQ R T.isSatakeMap.1).valueClass hL V) :
    AreNaturallyEquivalentOver (automorphicFamily.proj k H X) Φ Ψ := by
  let G := imageFunctor hA₀ hQ R T.isSatakeMap.1
  have hι := preservesValuesAndColimits_automorphicInclusion (X := X) hH
  obtain ⟨e, he⟩ := T.exists_iso_comp hA hRe hRl hR
  have key {Ξ : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
      (hΞ : Ξ ∈ [Φ, Ψ]) (hp : Ξ ≫ automorphicFamily.proj k H X = representationFamily.proj X W)
      (V : FDComod.{u, u} k A) (hV : Simple V) : ∃ v : (representationFamily X W) _⦋0⦌,
        IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v ∧
          ∃ i : T.functor.toFunctor.obj V ≅
              (mapHo (Ξ ≫ (automorphicFamily k H X).ι)).obj (HomotopyCategory.mk v),
            (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
              (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom := by
    obtain ⟨v, hv, hv'⟩ := hR V
    obtain ⟨j, hj⟩ := exists_iso_of_crystalClass_eq hL (fun _ => Subsingleton.elim (α := Fin 1) _ _)
      (G.obj_eq V) (twistedIndex_app_eq hp hv) (hc Ξ hΞ V hV v hv hv' _).symm
    have hT : mapHo (automorphicFamily k H X).ι ⋙ indexFunctor (sheafFamily.proj
        (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)) =
          twistedIndex k H X :=
      (mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor hι.choose)
    let i : (R.toFunctor ⋙ mapHo T.map ⋙ mapHo (automorphicFamily k H X).ι).obj V ≅
      (mapHo (Ξ ≫ (automorphicFamily k H X).ι)).obj (HomotopyCategory.mk v) :=
        (mapHo (automorphicFamily k H X).ι).mapIso j
    have : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom :=
        Hecke.isHomLift_map hT hj
    have := he V
    exact ⟨v, hv', e.app V ≪≫ i, IsHomLift.comp_of_lift_id _ _ (e.hom.app V) i.hom⟩
  exact areNaturallyEquivalentOver_fullSubfamily (T.areNaturallyEquivalentOver_of_values
    (preservesValuesAndColimits_comp hΦ hι) (preservesValuesAndColimits_comp hΨ hι) hA hη hΦt hΨt
    (List.forall_mem_cons.2 ⟨key (by simp) hΦ.choose,
      List.forall_mem_singleton.2 (key (by simp) hΨ.choose)⟩))

end Values

variable [Algebra.FinitePresentation k H]
  (hE₀ : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, Nonempty
    ((E Y).obj ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
      hoObj (Prestack.structureSheaf (CrystalPoint.schemePrestack Y.obj).deRham)))
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((SmoothCrystals.qcQuasiIso Y.obj).inverseImage (SmoothCrystals.fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (SmoothCrystals.fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (Prestack.underlyingPullback
          ((Prestack.schemeDeRham k).map f.hom))).toFunctor))
  (hext : TakesExternalFunctors E)
  {S S' : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P Pd η S) (hS' : IsSatakeMap P Pd η S')

include T hA₀ hQ hE₀ hE hloc hpull hext hS hS'

/-- **Satake functors differ by a twist** by a local system of the centre. -/
theorem exists_twist :
    ∃ (Hz : Type u) (_ : CommRing Hz) (_ : HopfAlgebra k Hz) (i : A →ₐc[k] Hz)
      (hi : IsCentreInclusion i) (BZ : Prestack k) (ηZ : classifyingPoints k Hz ⟶ BZ.obj)
      (_ : IsClassifyingStack k Hz ηZ)
      (m : Over.mk (pullback.fst W.proj BZ.proj ≫ W.proj) ⟶ W.obj)
      (_ : IsCentralAction η ηZ hi m) (τ : LanglandsStatement.schemeDeRham X ⟶ BZ),
      AreNaturallyEquivalentOver (automorphicFamily.proj k H X) S'
        (representationFamily.twist X m τ ≫ S) := by
  obtain ⟨Hz, _, _, i, hi, BZ, ηZ, hηZ, m, hm⟩ := exists_centre_classifyingStack_action hη
  obtain ⟨R, hRe, _, hRl, hR⟩ := exists_representationLabels X hη
  let G := imageFunctor hA₀ hQ R T.isSatakeMap.1
  obtain ⟨l, hl, hl₁⟩ :=
    T.hasLineFactors hA hRe hRl hR hE₀ hE hloc hpull hext hη hS hA₀ hQ
  obtain ⟨l', hl', hl₁'⟩ :=
    T.hasLineFactors hA hRe hRl hR hE₀ hE hloc hpull hext hη hS' hA₀ hQ
  obtain ⟨σ, hσ⟩ := exists_crystalClass_twist hL hH hA₀ hA hη hηZ hm (fun V => l' V * (l V)⁻¹)
    fun U V W hU hV hW f hf => by
      rw [hl U V W hU hV hW f hf, hl' U V W hU hV hW f hf, mul_inv, mul_mul_mul_comm]
  obtain ⟨τ, hτ⟩ := exists_crystalClass_twist hL hH hA₀ hA hη hηZ hm (fun V => (l' V)⁻¹)
    fun U V W hU hV hW f hf => by rw [hl' U V W hU hV hW f hf, mul_inv]
  have h (ρ) := preservesValuesAndColimits_centralTwist (X := X) hη hηZ hm ρ
  have h₀ := preservesValuesAndColimits_comp (h σ) hS.1
  have t₀ := isIdentityOnTuples_twist_comp m σ hS.2.1
  have hmul {a b c : (Tori.connectiveClasses (LanglandsStatement.schemeDeRham X))ˣ} (h : a * b = c)
      (g : KindClasses hL true) : pullbackClass (kindCurve hL true) a.val.1 *
        (pullbackClass (kindCurve hL true) b.val.1 * g) =
          pullbackClass (kindCurve hL true) c.val.1 * g :=
    h ▸ (mul_assoc _ _ _).symm.trans (congrArg (· * g) (map_mul _ _ _).symm)
  have hone (V : FDComod.{u, u} k A) : pullbackClass (kindCurve hL true) (l' V)⁻¹.val.1 *
      (pullbackClass (kindCurve hL true) (l' V).val.1 * G.valueClass hL V) = G.valueClass hL V :=
    (hmul (inv_mul_cancel _) _).trans ((congrArg (· * _) (map_one _)).trans (one_mul _))
  refine ⟨Hz, _, _, i, hi, BZ, ηZ, hηZ, m, hm, σ, areNaturallyEquivalentOver_of_precomp
    (isEquivalenceOver_centralTwist hη hηZ hm τ) hS'.1.choose h₀.choose
      (T.areNaturallyEquivalentOver_of_valueClass hA hη hA₀ hQ hRe hRl hR
        (preservesValuesAndColimits_comp (h τ) hS'.1) (isIdentityOnTuples_twist_comp m τ hS'.2.1)
        (preservesValuesAndColimits_comp (h τ) h₀) (isIdentityOnTuples_twist_comp m τ t₀)
        (List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩))⟩
  · exact fun V hV v hv hv' hy => (hτ hS'.1 hS'.2.1 V hV v hv' (twistedIndex_app_eq hS'.1.choose hv)
      hy).trans ((congrArg (_ * ·) (hl₁' V hV v hv _)).trans (hone V))
  · exact fun V hV v hv hv' hy => (hτ h₀ t₀ V hV v hv' (twistedIndex_app_eq h₀.choose hv) hy).trans
      ((congrArg (_ * ·) ((hσ hS.1 hS.2.1 V hV v hv' (twistedIndex_app_eq hS.1.choose hv) _).trans
        ((congrArg (_ * ·) (hl₁ V hV v hv _)).trans (hmul (inv_mul_cancel_right _ _) _)))).trans
          (hone V))

end ConstructedSatake

end SatakeTheory.MainEquivalence

end
