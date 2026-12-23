import Canon.Lemmas.MainEquivalence.Kernels.Proofs.InvariantImages

/-!
# Universal invariant arrows on charts

Let `U` be a prestack with compact units and a perfect cover, such as the de Rham prestack of an
affine space.  A sheaf `M` is the direct image along `U` of a product of a sheaf `N` with a sheaf
from `U`, and a finite group acts on both.  Then a universal invariant arrow from `N` to an inverse
image gives one from `M` to the inverse image of the direct image.

## Main results

* `SatakeTheory.MainEquivalence.exists_isUniversalInvariant_chart`: universal invariant arrows.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
open SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {U T₁ Z₁ C₁ C₂ S₁ Z₂ Y : Prestack k} {x : C₁ ⟶ Z₁} {e : C₁ ⟶ T₁} {ρ : C₁ ⟶ C₂} {p₂ : C₂ ⟶ U}
  {q : T₁ ⟶ S₁} {Q : Z₁ ⟶ Z₂} {x₂ : C₂ ⟶ Z₂} {b : C₂ ⟶ S₁} {c : Y ⟶ U} (hc : IsPerfectCover c)
  (hU : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k)) (dgPoints.algebra U))
  (hq : IsUniversallyLeftAdjointable q) (hQ : IsUniversallyLeftAdjointable Q)
  (hC₂ : IsPullback (Hom.points p₂) (Hom.points b) U.proj S₁.proj)
  (hb : IsPullback (Hom.points ρ) (Hom.points e) (Hom.points b) (Hom.points q))
  (hx₂ : IsPullback (Hom.points x) (Hom.points ρ) (Hom.points Q) (Hom.points x₂))
  (hlQ : SSet.leftFibrations (Hom.points Q)) {H : Type*} [Group H] [Finite H] {s₁ : H → (T₁ ⟶ T₁)}
  {hs₁ : ∀ σ τ, s₁ σ ≫ s₁ τ = s₁ (σ * τ)} {v₁ : H → (Z₁ ⟶ Z₁)}
  {hv₁ : ∀ σ τ, v₁ σ ≫ v₁ τ = v₁ (σ * τ)} {r : H → (C₁ ⟶ C₁)}
  (hr : ∀ σ τ, r σ ≫ r τ = r (σ * τ)) (hrx : ∀ σ, r σ ≫ x = x ≫ v₁ σ)
  (hre : ∀ σ, r σ ≫ e = e ≫ s₁ σ) (hρ : ∀ σ, r σ ≫ ρ = ρ) (hsq : ∀ σ, s₁ σ ≫ q = q)
  (hvQ : ∀ σ, v₁ σ ≫ Q = Q)

include hc hU hq hQ hC₂ hb hx₂ hlQ

/-- **Coefficients of universal invariant arrows.** -/
theorem exists_isUniversalInvariant_chart {E' : sheafColours U} (M : ActedSheaf hs₁)
    (N : ActedSheaf hv₁) {β : (M.pullback hr e hre).obj ⟶ ((ActedSheaf.ofBase hρ
        ((colourPullback p₂).obj E')).tensor (N.pullback hr x hrx)).obj} (hβ : IsDirectImage e β)
    (hβ' : ∀ σ, ((M.pullback hr e hre).move σ).hom ≫ (colourPullback (r σ)).map β =
      β ≫ (((ActedSheaf.ofBase hρ ((colourPullback p₂).obj E')).tensor
        (N.pullback hr x hrx)).move σ).hom) {Φ : sheafColours Z₂}
    {ν : N.obj ⟶ (colourPullback Q).obj Φ}
    (hν : IsUniversalInvariant (fun _ : Unit => N.toBase hvQ) fun _ => ν) {K : sheafColours S₁}
    {γ : (colourPullback b).obj K ⟶ (colourPullback p₂).obj E' ⊗ (colourPullback x₂).obj Φ}
    (hγ : IsDirectImage b γ) :
    ∃ μ : M.obj ⟶ (colourPullback q).obj K,
      IsUniversalInvariant (fun _ : Unit => M.toBase hsq) fun _ => μ := by
  have hl : SSet.leftFibrations (Hom.points b) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hC₂ U.property
  have hρ' : IsUniversallyLeftAdjointable ρ :=
    isUniversallyLeftAdjointable_of_isPullback hl hb.flip hq
  have w : x ≫ Q = ρ ≫ x₂ := ObjectProperty.hom_ext _ (Over.OverMorphism.ext hx₂.w)
  have w' : colourPullback Q ⋙ colourPullback x = colourPullback x₂ ⋙ colourPullback ρ :=
    (colourPullback_of_comp w).trans (colourPullback_comp rfl)
  have h := (hν.pullback hvQ hQ w' (fun {M N η} hη => ?_) hr hrx hρ).whiskerLeft hρ hρ'
    ((colourPullback p₂).obj E')
  · obtain ⟨μ, hμ, -⟩ := IsUniversalInvariant.exists_directImage hc hU hq hC₂ hb hsq hρ hre
      (ObjectProperty.hom_ext _ (Over.OverMorphism.ext hb.w)) M _ hβ hβ' h hγ
    exact ⟨μ, hμ⟩
  · have := (isCoCartesianFamily_moduleFamilyProj k).1.1
    have := quasicategory_moduleFamily k
    obtain ⟨i, -, hi⟩ := exists_colourPullback_square w
    have := isUniversalArrowTo_colourPullback_push w (fun ζ hζ =>
      (hQ.isLeftAdjointableAt_field (𝟙 Z₂)).isKeptUniversal_of_isPullback hlQ hx₂ w hζ) hη hi
    rwa [hi] at this

end SatakeTheory.MainEquivalence

end
