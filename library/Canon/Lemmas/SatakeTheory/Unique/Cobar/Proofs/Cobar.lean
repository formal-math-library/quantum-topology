import Canon.Lemmas.LanglandsTheory.Rigidity.Proofs.DiscreteHeart
import Canon.Lemmas.SatakeTheory.Unique.Cobar.LimitComparison
import Canon.Lemmas.SatakeTheory.Unique.Cobar.Proofs.Comparison
import Canon.Lemmas.SatakeTheory.Unique.Cobar.RetractFillers

/-!
# Objects recovered from their values under a functor

Let `V : Z ⟶ S` and `L : S ⟶ Z` be functors of quasicategories with a transformation from the
identity of `Z` to `V` followed by `L`.  Two objects that are limits of their cobar diagrams, the
powers of this composite, are equivalent as soon as their images under `V` are, compatibly with
the coaction in the homotopy category, if the mapping spaces between the images of the powers are
discrete.

## Main result

* `SatakeTheory.exists_isInvertibleEdge_of_cobar`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

namespace SatakeTheory

open Words

variable {Z S E : SSet.{u}} [Quasicategory Z] [Quasicategory S] [Quasicategory E]

/-- **Comparison by the cobar diagram.** -/
theorem exists_isInvertibleEdge_of_cobar (V : Z ⟶ S) (L : S ⟶ Z) (u : Z ⊗ Δ[1] ⟶ Z)
    (u₀ : ι₀ ≫ u = 𝟙 Z) (u₁ : ι₁ ≫ u = V ≫ L) (P : Set (Z _⦋0⦌))
    (hP : ∀ z ∈ P, L.app _ (V.app _ z) ∈ P)
    (hτ : ∀ z ∈ P, ∃ τ : Δ[2] ⟶ Z, SSet.stdSimplex.δ 2 ≫ τ = lift (SSet.const z) (𝟙 Δ[1]) ≫ u ∧
      SSet.stdSimplex.δ 1 ≫ τ = SSet.const z)
    (hfill : ∀ z ∈ P, ∀ w ∈ P, ∀ (n : ℕ)
      (β : (∂Δ[n + 2] : SSet.{u}) ⟶ S.mapSpace (V.app _ z) (V.app _ w)),
      ∃ σ : Δ[n + 2] ⟶ S.mapSpace (V.app _ z) (V.app _ w), ∂Δ[n + 2].ι ≫ σ = β)
    {x y : Z _⦋0⦌} (hx : L.app _ (V.app _ x) ∈ P) (hy : L.app _ (V.app _ y) ∈ P) (e : S _⦋1⦌)
    (e₁ : S.δ 1 e = V.app _ x) (e₀ : S.δ 0 e = V.app _ y) (he : S.IsInvertibleEdge e)
    (hsq : IsSquare e (V.app _ (u.app _ (Z.σ 0 y, letter))) (V.app _ (u.app _ (Z.σ 0 x, letter)))
      (V.app _ (L.app _ e))) (J : Z ⟶ E)
    (hJx : IsFinalCone (powerCone u u₀ x ≫ J) (J.app _ x))
    (hJy : IsFinalCone (powerCone u u₀ y ≫ J) (J.app _ y)) :
    ∃ a : Edge (J.app _ x) (J.app _ y), InfinityCat.IsInvertibleEdge a := by
  have hT : ∀ (d : SimplexCategoryᵒᵖ) (z : Z.obj d),
      u.app d (z, endSimplex d 1) = L.app d (V.app d z) := fun d z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app u₁ d) z
  have hT' : ∀ z ∈ P, u.app _ (z, endSimplex (op ⦋0⦌) 1) ∈ P := fun z hz => by
    rw [hT]
    exact hP z hz
  have key : AreNaturallyEquivalent (positivePowers u u₀ x) (positivePowers u u₀ y) := by
    refine areNaturallyEquivalent_positivePowers (e := L.app _ e) u₀ P
      (LanglandsTheory.exists_filler_mapSpace_fullSubcomplex P fun a ha b hb n β => ?_)
      (positivePowers_mem u₀ hT' (by rwa [hT])) (positivePowers_mem u₀ hT' (by rwa [hT]))
      (by rw [← SSet.δ_naturality_apply, e₁, hT]) (by rw [← SSet.δ_naturality_apply, e₀, hT]) ?_ ?_
    · obtain ⟨τ, τ₂, τ₁⟩ := hτ b hb
      obtain ⟨σ, hσ⟩ := hfill a ha b hb n (β ≫ mapSpaceMap V a b)
      exact exists_extension_of_retraction V L u u₀ u₁ a b τ τ₂ τ₁ _ β σ hσ
    · obtain ⟨I⟩ := he
      exact ⟨(I.map L).ofEq rfl⟩
    · rw [hT, hT, hT]
      exact hsq.map L
  obtain ⟨W, W₀, W₁, hW⟩ := key
  have hW' : IsInvertibleTransformation (W ≫ J) := fun k => by
    refine isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map J) ?_ ((hW k).map J)
    exact (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans (SSet.yonedaEquiv_comp _ _)
  exact exists_isInvertibleEdge_of_isFinalCone
    ⟨W ≫ J, by rw [← Category.assoc, W₀], by rw [← Category.assoc, W₁], hW'⟩
    (by rw [← Category.assoc, ι₀_powerCone, const_comp])
    (by rw [← Category.assoc, ι₁_powerCone])
    (by rw [← Category.assoc, ι₀_powerCone, const_comp])
    (by rw [← Category.assoc, ι₁_powerCone]) hJx hJy

end SatakeTheory
