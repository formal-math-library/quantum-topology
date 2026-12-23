import Canon.Lemmas.MainEquivalence.Isogeny.FiniteTorsors
import Canon.Lemmas.MainEquivalence.Isogeny.InvariantRetraction
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.IsogenyPush
import Canon.Lemmas.MainEquivalence.Uniformisation.TransitionLoop

/-!
# Direct images along isogenies as invariant parts

Let `f` be the map of stacks of bundles on a curve that an isogeny of connected reductive groups
gives, and let half-twisted crystals `E` have direct images `Z`, naturally.  The inverse image of
`Z` is the sum of the invariant parts of the translates of `E` by the torsors of the kernel.  The
part of the trivial torsor gives a map back to `E`, which with the unit is the average over the
kernel, and on which the unit is surjective if the other translates do not contribute.

## Main results

* `SatakeTheory.MainEquivalence.exists_retraction_of_isUniversalArrowTo`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra
  LanglandsTheory.BunPicard LanglandsStatement MonoidalCategory AlgebraicGeometry.SchemeTorsor
open _root_.MainEquivalence (IsIsogeny)
open scoped MonObj

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₁)]
  [ConnectedSpace (PrimeSpectrum H₂)]
  {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂}

/-- **The map back from a direct image along an isogeny.** -/
theorem exists_retraction_of_isUniversalArrowTo (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
    {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁} (h : IsIsogeny P₁ P₂ φ f)
    (hj : SchemeTorsor.IsCentralPoint (kernelInclusion P₁ f))
    {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
    (e : StackLine.Iso L₁ (L₂.pullback (bunStackMap X (isogenyHom φ))))
    (hL : ∀ z, bunCentre hj z ∈ lineStabiliser L₁) {S S' : Type*} [Category* S] [Category* S']
    {E : S ⥤ StableHomotopy (isStableCategory_halfTwisted L₁)} {F : S ⥤ S'}
    {Z : S' ⥤ StableHomotopy (isStableCategory_halfTwisted L₂)}
    (v : E ⟶ F ⋙ Z ⋙ pullHalfTwisted (bunStackMap X (isogenyHom φ)) e)
    (hv : ∀ s, (pullHalfTwisted (bunStackMap X (isogenyHom φ)) e).IsUniversalArrowTo (v.app s)) :
    ∃ t : F ⋙ Z ⋙ pullHalfTwisted (bunStackMap X (isogenyHom φ)) e ⟶ E,
      (∀ s, v.app s ≫ t.app s = (centreAverage k (centralAction hj hL)).app (E.obj s)) ∧
      ∀ s A, (∀ ξ : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k (Λ₁ ⧸ f.range))) X,
        (∀ x : X ⟶ ξ.tot, x ≫ ξ.proj ≠ 𝟙 X) → ∀ e' (g : A ⟶ (translation hj ξ e').obj (E.obj s)),
          (∀ z, g ≫ (centralAction hj hL z).app _ = g) → g = 0) →
        ∀ w : A ⟶ (pullHalfTwisted (bunStackMap X (isogenyHom φ)) e).obj (Z.obj (F.obj s)),
          w ≫ t.app s ≫ v.app s = w := by
  have := isMonHom_centralMul hj
  have := h.finite_quotient
  have := finite_points (k := k) (Λ₁ ⧸ f.range)
  obtain ⟨n, ξ, hξ⟩ := exists_finite_torsors (k := k) (X := X) (Λ₁ ⧸ f.range)
  obtain ⟨hL, e', ν, hν, hsum⟩ := exists_bijective_sum_translation h₁ h₂ h hj ξ hξ e
  obtain ⟨i₀, ⟨s₀⟩, hi₀⟩ := hξ (SchemeTorsor.trivial _ X)
  obtain ⟨τ, hτ⟩ := hν i₀ (CartesianMonoidalCategory.lift (𝟙 X) 1 ≫ s₀.hom)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) s₀.hom_proj).trans
      (CartesianMonoidalCategory.lift_fst _ _)))
  obtain ⟨t, ht, ht'⟩ := exists_natTrans_of_bijective_sum_comp (k := k) (centralAction hj hL)
    (fun i => (ν i).hom) (fun s A => hsum (v.app s) (hv s) A) τ hτ
  refine ⟨t, ht, fun s A hA w => ht' s A (fun i hi g hg => ?_) w⟩
  refine hA (ξ i) (fun x hx => hi (hi₀ i ⟨?_⟩)) (e' i) g hg
  let m := (ξ i).ofPoint x hx
  exact ⟨m.hom, m.isPullback.w.trans (Category.comp_id _), m.act_hom⟩

end SatakeTheory.MainEquivalence

end
