import Canon.Lemmas.SatakeTheory.Centre.Action
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.FibreColimits
import Canon.Lemmas.SatakeTheory.Tori.Scalars.FullTransports
import Canon.Lemmas.SatakeTheory.Unique.Final.Proofs.HeckeComparison
import Canon.Lemmas.SatakeTheory.Unique.Final.Proofs.LineFactors
import Canon.Lemmas.SatakeTheory.Unique.Proofs.InverseTwist
import Canon.Lemmas.SatakeTheory.Unique.Twist

/-!
# Satake functors are unique up to a twist by the centre

Let the values of two Satake functors on irreducible representations differ by line bundles on the
curve from those of one rigid commutative functor.  After twists by local systems of the centre both
have the values of this functor, so they are naturally equivalent.  As twists are invertible, the
two Satake functors differ by a twist.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main results

* `SatakeTheory.areNaturallyEquivalentOver_of_valueClass`: maps with the same classes of values.
* `SatakeTheory.exists_twist_of_hasLineFactors`: uniqueness up to a twist.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  FactorisationOperad
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace InfinityCat

/-- Maps that agree after an equivalence over the base are naturally equivalent. -/
theorem areNaturallyEquivalentOver_of_comp {X Y Z S : SSet.{u}} [Quasicategory Z] {p : X ⟶ S}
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

end InfinityCat

namespace SatakeTheory

open LocalHecke

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **The inclusion of half-twisted sheaves** preserves values and colimits. -/
theorem preservesValuesAndColimits_automorphicFamily_ι (hH : HopfAlgebra.IsReductive k H) :
    PreservesValuesAndColimits (automorphicFamily.proj k H X) (localProjection k H X)
      (automorphicFamily k H X).ι := by
  have hq : IsCoCartesianFibration (localProjection k H X) :=
    isCoCartesianFibration_localHeckeSheaves hH
  have hc := isPushforwardClosed_isHalfTwisted (X := X) hH
  exact ⟨rfl, fun e he => (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hq _).1
    (isCoCartesianEdge_of_fullSubfamily hq hc ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge
      (isCoCartesianFibration_fullSubfamily hq hc) _).2 he)),
    preservesSmallColimits_automorphicFamily_ι hH⟩

variable (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  (hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))) {W : Prestack k} {η : classifyingPoints k A ⟶ W.obj}
  {F : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))}
  {R : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (representationFamily.proj X W))}
  {G : OneLabelFunctor (FDComod.{u, u} k A) (twistedIndex k H X)}
  (hA : HopfAlgebra.IsReductive k A) (hη : IsClassifyingStack k A η)
  (hFf : F.IsFullyFaithful) (hFe : F.IsExchanged) (hFR : F.IsRigid)
  [PreservesFiniteCoproducts F.toFiber]
  (hFl : ∀ V (c : k), F.toFunctor.map (c • 𝟙 V) = scalarMap _ fun _ => c)
  (h𝒬 : ∀ V, halfTwisted k H X (F.toFunctor.obj V))
  (hFJ : OneLabelFunctor.HasRigidJoins.{u} F (localStrata hL hH hq).realisation
    (halfTwisted k H X))
  (hR : ∀ V : FDComod.{u, u} k A, ∃ v : (representationFamily X W) _⦋0⦌,
    R.toFunctor.obj V = HomotopyCategory.mk v ∧
      IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v)
  (hG : ∀ V : FDComod.{u, u} k A, Simple V → ∃ i : F.toFunctor.obj V ≅
    (mapHo (automorphicFamily k H X).ι).obj (G.toFunctor.obj V),
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom)

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k A]
  [ConnectedSpace (PrimeSpectrum A)] [InnerFibration (automorphicFamily.proj k H X)]
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))] in
/-- Values of representations over one step lie over it. -/
theorem twistedIndex_app_eq
    {Φ : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hΦ : Φ ≫ automorphicFamily.proj k H X = representationFamily.proj X W)
    {V : FDComod.{u, u} k A} {v} (hv : R.toFunctor.obj V = HomotopyCategory.mk v) :
    (twistedIndex k H X).obj (HomotopyCategory.mk (Φ.app _ v)) = steps 1 :=
  have hT : mapHo Φ ⋙ twistedIndex k H X = indexFunctor (representationFamily.proj X W) :=
    (mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor hΦ)
  (congrArg (fun T => T.obj (HomotopyCategory.mk v)) hT).trans (hv ▸ R.obj_toFunctor V)

include hH hq hA hη hFf hFe hFR hFl h𝒬 hFJ hR hG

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
          crystalClass hL (y := HomotopyCategory.mk (Ξ.app _ v)) hy (alone _) = G.valueClass hL V) :
    AreNaturallyEquivalentOver (automorphicFamily.proj k H X) Φ Ψ := by
  have hι := preservesValuesAndColimits_automorphicFamily_ι (X := X) hH
  have key {Ξ : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
      (hΞ : Ξ ∈ [Φ, Ψ]) (hp : Ξ ≫ automorphicFamily.proj k H X = representationFamily.proj X W)
      (V : FDComod.{u, u} k A) (hV : Simple V) : ∃ v : (representationFamily X W) _⦋0⦌,
        IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v ∧
          ∃ i : F.toFunctor.obj V ≅
              (mapHo (Ξ ≫ (automorphicFamily k H X).ι)).obj (HomotopyCategory.mk v),
            (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
              (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom := by
    obtain ⟨v, hv, hv'⟩ := hR V
    obtain ⟨i, hi⟩ := hG V hV
    obtain ⟨j, hj⟩ := exists_iso_of_crystalClass_eq hL (fun _ => Subsingleton.elim (α := Fin 1) _ _)
      (G.obj_eq V) (twistedIndex_app_eq hp hv) (hc Ξ hΞ V hV v hv hv' _).symm
    have hT : mapHo (automorphicFamily k H X).ι ⋙ indexFunctor (sheafFamily.proj
        (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)) =
          twistedIndex k H X :=
      (mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor hι.choose)
    have := Hecke.isHomLift_map hT hj
    exact ⟨v, hv', i ≪≫ (mapHo (automorphicFamily k H X).ι).mapIso j,
      IsHomLift.comp_of_lift_id _ _ i.hom ((mapHo (automorphicFamily k H X).ι).map j.hom)⟩
  exact areNaturallyEquivalentOver_fullSubfamily (areNaturallyEquivalentOver_of_values hL hH hq
    (preservesValuesAndColimits_comp hΦ hι) (preservesValuesAndColimits_comp hΨ hι) hA hη hFf hFe
    hFR hFl h𝒬 hFJ hΦt hΨt (List.forall_mem_cons.2 ⟨key (by simp) hΦ.choose,
      List.forall_mem_singleton.2 (key (by simp) hΨ.choose)⟩))

/-- **Satake functors are unique up to a twist** by a local system of the centre, if their values on
irreducible representations differ by line bundles on the curve from those of one functor. -/
theorem exists_twist_of_hasLineFactors
    {S S' : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : PreservesValuesAndColimits (representationFamily.proj X W)
      (automorphicFamily.proj k H X) S) (hSt : IsIdentityOnTuples S)
    (hS' : PreservesValuesAndColimits (representationFamily.proj X W)
      (automorphicFamily.proj k H X) S') (hSt' : IsIdentityOnTuples S')
    (hl : HasLineFactors hL R G S) (hl' : HasLineFactors hL R G S') :
    ∃ (Hz : Type u) (_ : CommRing Hz) (_ : HopfAlgebra k Hz) (i : A →ₐc[k] Hz)
      (hi : IsCentreInclusion i) (BZ : Prestack k) (ηZ : classifyingPoints k Hz ⟶ BZ.obj)
      (_ : IsClassifyingStack k Hz ηZ)
      (m : Over.mk (pullback.fst W.proj BZ.proj ≫ W.proj) ⟶ W.obj)
      (_ : IsCentralAction η ηZ hi m) (τ : LanglandsStatement.schemeDeRham X ⟶ BZ),
      AreNaturallyEquivalentOver (automorphicFamily.proj k H X) S'
        (representationFamily.twist X m τ ≫ S) := by
  obtain ⟨Hz, _, _, i, hi, BZ, ηZ, hηZ, m, hm⟩ := exists_centre_classifyingStack_action hη
  have hA₀ : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily hq (isPushforwardClosed_isHalfTwisted hH)
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  obtain ⟨l, hl, hl₁⟩ := hl
  obtain ⟨l', hl', hl₁'⟩ := hl'
  obtain ⟨σ, hσ⟩ := exists_crystalClass_twist hL hH hA₀ hA hη hηZ hm (fun V => l' V * (l V)⁻¹)
    fun U V W hU hV hW f hf => by
      rw [hl U V W hU hV hW f hf, hl' U V W hU hV hW f hf, mul_inv, mul_mul_mul_comm]
  obtain ⟨τ, hτ⟩ := exists_crystalClass_twist hL hH hA₀ hA hη hηZ hm (fun V => (l' V)⁻¹)
    fun U V W hU hV hW f hf => by rw [hl' U V W hU hV hW f hf, mul_inv]
  have h (ρ) := preservesValuesAndColimits_centralTwist (X := X) hη hηZ hm ρ
  have h₀ := preservesValuesAndColimits_comp (h σ) hS
  have t₀ := isIdentityOnTuples_twist_comp m σ hSt
  have hmul {a b c : (Tori.connectiveClasses (LanglandsStatement.schemeDeRham X))ˣ} (h : a * b = c)
      (g : KindClasses hL true) : pullbackClass (kindCurve hL true) a.val.1 *
        (pullbackClass (kindCurve hL true) b.val.1 * g) =
          pullbackClass (kindCurve hL true) c.val.1 * g :=
    h ▸ (mul_assoc _ _ _).symm.trans (congrArg (· * g) (map_mul _ _ _).symm)
  have hone (V : FDComod.{u, u} k A) : pullbackClass (kindCurve hL true) (l' V)⁻¹.val.1 *
      (pullbackClass (kindCurve hL true) (l' V).val.1 * G.valueClass hL V) = G.valueClass hL V :=
    (hmul (inv_mul_cancel _) _).trans ((congrArg (· * _) (map_one _)).trans (one_mul _))
  refine ⟨Hz, _, _, i, hi, BZ, ηZ, hηZ, m, hm, σ, areNaturallyEquivalentOver_of_comp
    (isEquivalenceOver_centralTwist hη hηZ hm τ) hS'.choose h₀.choose
      (areNaturallyEquivalentOver_of_valueClass hL hH hq hA hη hFf hFe hFR hFl h𝒬 hFJ hR hG
        (preservesValuesAndColimits_comp (h τ) hS') (isIdentityOnTuples_twist_comp m τ hSt')
        (preservesValuesAndColimits_comp (h τ) h₀) (isIdentityOnTuples_twist_comp m τ t₀)
        (List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩))⟩
  · exact fun V hV v hv hv' hy => (hτ hS' hSt' V hV v hv' (twistedIndex_app_eq hS'.choose hv)
      hy).trans ((congrArg (_ * ·) (hl₁' V hV v hv _)).trans (hone V))
  · exact fun V hV v hv hv' hy => (hτ h₀ t₀ V hV v hv' (twistedIndex_app_eq h₀.choose hv) hy).trans
      ((congrArg (_ * ·) ((hσ hS hSt V hV v hv' (twistedIndex_app_eq hS.choose hv) _).trans
        ((congrArg (_ * ·) (hl₁ V hV v hv _)).trans (hmul (inv_mul_cancel_right _ _) _)))).trans
          (hone V))

end SatakeTheory

end
