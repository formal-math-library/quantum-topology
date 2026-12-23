import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Affine neighbourhoods and closed subschemes

A point of a smooth scheme has a smooth affine neighbourhood whose intersection with a closed
subscheme lies in a given open set.

## Main results

* `SatakeTheory.Transforms.exists_affine_neighbourhood`
-/

open CategoryTheory Limits AlgebraicGeometry Opposite

universe u

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] {S T : Over (Spec (.of k))}

/-- **Affine neighbourhoods** adapted to a closed subscheme. -/
theorem exists_affine_neighbourhood (i : S ⟶ T) [IsClosedImmersion i.left] [Smooth T.hom]
    (W : S.left.Opens) (τ : T.left) (hτ : ∀ σ, i.left σ = τ → σ ∈ W) :
    ∃ (R : CommAlgCat.{u} k) (r : (algSpec (.of k)).obj (op R) ⟶ T) (I : Ideal R)
      (r' : (algSpec (.of k)).obj (op (.of k (R ⧸ I))) ⟶ S), Algebra.Smooth k R ∧
        IsOpenImmersion r.left ∧ τ ∈ Set.range r.left ∧ Set.range r'.left ⊆ W ∧
          IsPullback r' ((algSpec (.of k)).map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)).op)
            i r := by
  have hc : IsClosed (i.left '' (W : Set S.left)ᶜ) :=
    i.left.isClosedEmbedding.isClosedMap _ W.isOpen.isClosed_compl
  obtain ⟨U, hU, hτU, hUW⟩ := exists_isAffineOpen_mem_and_subset (X := T.left) (x := τ)
    (U := ⟨_, hc.isOpen_compl⟩) (by
      rintro ⟨σ, hσ, rfl⟩
      exact hσ (hτ σ rfl))
  have hUa : IsAffine U := hU
  obtain ⟨R, ⟨e⟩⟩ := (essImage_algSpec (G := Over.mk (U.ι ≫ T.hom))).2 hUa
  let r : (algSpec (.of k)).obj R ⟶ T := e.hom ≫ Over.homMk U.ι
  have he : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have hr : IsOpenImmersion r.left := inferInstanceAs (IsOpenImmersion (e.hom.left ≫ U.ι))
  have hrU : Set.range r.left = U :=
    (e.hom.left.homeomorph.surjective.range_comp U.ι).trans U.range_ι
  have hp : IsPullback (pullback.fst i r).left (pullback.snd i r).left i.left r.left :=
    (IsPullback.of_hasPullback i r).map (Over.forget _)
  have hi : IsClosedImmersion (pullback.snd i r).left :=
    MorphismProperty.of_isPullback hp inferInstance
  obtain ⟨I, e', he'⟩ := IsClosedImmersion.Spec_iff (R := .of R.unop).1 hi
  let e₂ : (algSpec (.of k)).obj (op (.of k (R.unop ⧸ I))) ≅ pullback i r :=
    Over.isoMk e'.symm (by
      refine Eq.trans ?_ (Over.w ((algSpec (.of k)).map
        (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)).op))
      rw [← Over.w (pullback.snd i r), ← Category.assoc]
      exact congrArg (· ≫ _) (e'.inv_comp_eq.2 he'))
  have h1 : e₂.hom ≫ pullback.snd i r =
      (algSpec (.of k)).map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)).op :=
    Over.OverMorphism.ext (e'.inv_comp_eq.2 he')
  have h2 : IsPullback (e₂.hom ≫ pullback.fst i r)
      ((algSpec (.of k)).map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)).op) i r :=
    .of_iso_pullback ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, h1]⟩ e₂ rfl h1
  refine ⟨R.unop, r, I, e₂.hom ≫ pullback.fst i r, ?_, hr, hrU ▸ hτU, ?_, h2⟩
  · have h3 : Smooth (r.left ≫ T.hom) := inferInstance
    rw [Over.w] at h3
    exact RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 h3)
  · rintro _ ⟨x, rfl⟩
    by_contra hx
    have h3 : i.left ((e₂.hom ≫ pullback.fst i r).left x) ∈ Set.range r.left :=
      ⟨_, (congrArg (fun f => f.left x) h2.w).symm⟩
    exact hUW (hrU.subset h3) ⟨_, hx, rfl⟩

end SatakeTheory.Transforms
