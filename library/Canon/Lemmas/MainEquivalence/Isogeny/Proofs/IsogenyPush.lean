import Canon.Lemmas.MainEquivalence.Centre.PointCharacters
import Canon.Lemmas.MainEquivalence.Isogeny.BundleCovering
import Canon.Lemmas.MainEquivalence.Isogeny.GerbeCovering
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CentralPush
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.GerbeSplitCharts
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.HalfTwistedArrows
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ContractedElements

/-!
# Direct images along isogenies

Let `f` be the map of stacks of bundles on a curve that an isogeny of connected reductive groups
with kernel `F` gives.  The inverse image of the direct image of a half-twisted crystal `M` is the
sum of the translates of `M` by the `F`-torsors on the curve, made invariant under `F`.

## Main results

* `SatakeTheory.MainEquivalence.exists_bijective_sum_translation`: maps into the inverse image of the
  direct image.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands DerivedGeometry
  DerivedGeometry.ClassicalPrestack HopfAlgebra LanglandsTheory.BunPicard LanglandsStatement Opposite
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor (hoPull)
open _root_.MainEquivalence (IsIsogeny)
open scoped MonObj

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

section Identity

variable {W V : ClassicalPrestack k}

/-- The inverse image along the identity. -/
theorem hoPull_id (W : ClassicalPrestack k) :
    hoPull (deRhamMap (BasedFunctor.id W.toBasedCategory)) = 𝟭 _ :=
  (congrArg (StableHomotopy.map _ _) ((congrArg Prestack.underlyingPullback (deRhamMap_id W)).trans
    (Prestack.underlyingPullback_id _))).trans
      (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _))

/-- If `T` takes a transformation from the identity to `t` to `θ`, then the inverse image along `t`
is the identity, and so is the comparison of inverse images that `θ` gives. -/
theorem exists_iso_id {T : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {t : W.toBasedCategory ⥤ᵇ W.toBasedCategory} (θ : T ⟶ t.comp T)
    (σ : BasedFunctor.id W.toBasedCategory ⟶ t)
    (hσ : ∀ a, T.map (σ.toNatTrans.app a) = θ.toNatTrans.app a)
    (ν : hoPull (deRhamMap T) ⋙ hoPull (deRhamMap t) ≅ hoPull (deRhamMap T))
    (hν : ∀ N, (crystalTransformation θ).app N ≫
        eqToHom (Functor.congr_obj (hoPull_deRham t T) N).symm ≫ ν.hom.app N = 𝟙 _) :
    ∃ τ : 𝟭 _ ≅ hoPull (deRhamMap t), ∀ N, τ.hom.app _ ≫ ν.hom.app N = 𝟙 _ := by
  have := isIso_crystalTransformation σ
  refine ⟨eqToIso (hoPull_id W).symm ≪≫ asIso (crystalTransformation σ), fun N => ?_⟩
  obtain rfl : BasedCategory.whiskerRight σ T = θ :=
    BasedNatTrans.ext _ _ (NatTrans.ext (funext hσ))
  have h := crystalTransformation_app_hoPull σ T N
  simp only [Iso.trans_hom, eqToIso.hom, asIso_hom, NatTrans.comp_app, eqToHom_app, h]
  refine Eq.trans ?_ (hν N)
  simp only [Category.assoc]
  rw [eqToHom_trans_assoc]
  exact Category.id_comp _

end Identity

section Isogenies

variable [IsAlgClosed k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁]
  [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁}
  [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

omit [IsAlgClosed k] [CharZero k] in
/-- A finite diagonalisable group has finitely many points. -/
theorem finite_points (A : Type u) [AddCommGroup A] [Finite A] :
    Finite (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ hopfGroup k (AddMonoidAlgebra k A)) :=
  have : Module.Finite k (AddMonoidAlgebra k A) :=
    Module.Finite.equiv (AddMonoidAlgebra.coeffLinearEquiv k).symm
  Finite.of_injective (fun z => algHomEquivSpec.symm
    (toUnit ((Spec (.of k)).asOver (Spec (CommRingCat.of k))) ≫ z)) fun _ _ h =>
      (cancel_epi _).1 (algHomEquivSpec.symm.injective h)

/-- **Pullback of a direct image along an isogeny** is the sum of the translates by the torsors of
the kernel, of which the points of the kernel see the invariant parts. -/
theorem exists_bijective_sum_translation (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
    (h : IsIsogeny P₁ P₂ φ f) (hj : SchemeTorsor.IsCentralPoint (kernelInclusion P₁ f)) {n : ℕ}
    (ξ : Fin n → SchemeTorsor (hopfGroup k (AddMonoidAlgebra k (Λ₁ ⧸ f.range))) X)
    (hξ : ∀ E : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k (Λ₁ ⧸ f.range))) X,
      ∃! i, Nonempty (E.Hom (ξ i))) {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
    {L₁ : StackLine (bunStack X (hopfGroup k H₁))}
    (e : StackLine.Iso L₁ (L₂.pullback (bunStackMap X (isogenyHom φ)))) :
    haveI := isMonHom_centralMul hj
    ∃ (hL : ∀ z, bunCentre hj z ∈ lineStabiliser L₁)
      (e' : ∀ i, StackLine.Iso L₁
        (L₁.pullback (bunTwist (centralMul (kernelInclusion P₁ f)) (ξ i))))
      (ν : ∀ i, pullHalfTwisted (bunStackMap X (isogenyHom φ)) e ⋙ translation hj (ξ i) (e' i) ≅
        pullHalfTwisted (bunStackMap X (isogenyHom φ)) e),
      (∀ i (s : X ⟶ (ξ i).tot), s ≫ (ξ i).proj = 𝟙 X →
        ∃ τ : 𝟭 _ ≅ translation hj (ξ i) (e' i), ∀ N, τ.hom.app _ ≫ (ν i).hom.app N = 𝟙 _) ∧
      ∀ {M : StableHomotopy (isStableCategory_halfTwisted L₁)}
        {N : StableHomotopy (isStableCategory_halfTwisted L₂)}
        (v : M ⟶ (pullHalfTwisted (bunStackMap X (isogenyHom φ)) e).obj N),
        (pullHalfTwisted (bunStackMap X (isogenyHom φ)) e).IsUniversalArrowTo v → ∀ A,
          Function.Bijective fun g : ∀ i, {g : A ⟶ (translation hj (ξ i) (e' i)).obj M //
              ∀ z, g ≫ (centralAction hj hL z).app _ = g} =>
            ∑ i, (g i).1 ≫ (translation hj (ξ i) (e' i)).map v ≫ (ν i).hom.app N := by
  have := isMonHom_centralMul hj
  obtain ⟨θ, hT, hσ⟩ := exists_isCentralCovering (X := X) h₁ h₂ h hj ξ hξ
  obtain ⟨hL, e', θ', hT', hσ'⟩ := hT.exists_gerbe e
  obtain ⟨J, c, hc, hcov⟩ := exists_splitCharts h₁ h₂ h hT'
  have := h.finite_quotient
  have := finite_points (k := k) (Λ₁ ⧸ f.range)
  obtain ⟨ν, hθν, hν⟩ := hT'.exists_iso_bijective_sum hc fun x _ p => by
    obtain ⟨y, m, hm, hp, i, hi⟩ := hcov x p
    exact ⟨i, y, m, hi, hm, hp⟩
  let α := eqToIso (pullHalfTwisted_comp_ofHalfTwisted (bunStackMap X (isogenyHom φ)) e)
  let β (i : Fin n) := eqToIso (pullHalfTwisted_comp_ofHalfTwisted
    (bunTwist (centralMul (kernelInclusion P₁ f)) (ξ i)) (e' i))
  refine ⟨hL, e', fun i => restrictedIso α (β i) (ν i), fun i s hs => ?_, fun v hv A => ?_⟩
  · obtain ⟨σ, h₁⟩ := hσ i s hs
    obtain ⟨σ', h₂⟩ := hσ' i σ h₁
    obtain ⟨τ, hτ⟩ := exists_iso_id (θ' i) σ' h₂ (ν i) (hθν i)
    exact exists_comp_restrictedIso_eq_id α (β i) (ν i) τ hτ
  · exact bijective_sum_of_fullyFaithful α β ν
      (ρ := fun z => (crystalAction _ (((rootCentre L₁).comp
        ((bunCentre hj).codRestrict _ hL)) z)).app)
      (ρ' := fun z => (centralAction hj hL z).app) (fun z B => map_crystalCentre_app _ B)
      (fun z {_ _} f => (crystalAction _ _).naturality f)
      (hν _ (isUniversalArrowTo_ofHalfTwisted _ e hv) _)

end Isogenies

end SatakeTheory.MainEquivalence

end
