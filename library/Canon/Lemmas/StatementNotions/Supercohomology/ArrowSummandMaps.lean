import Canon.HigherFusion.FusionTwo.Classification.WittContext
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Multifusion
import Canon.Lemmas.StatementNotions.Supercohomology.ArrowSummands

/-!
# Dense embeddings and summands of 1-morphisms

A dense embedding of linear Gray categories is a weak equivalence of the linear Gray categories of
summands of 1-morphisms.

## Main results

* `IsDenseEmbedding.arrowSummands_map`: it is a dense embedding of these.
* `IsDenseEmbedding.isWeakEquivalence_arrowSummands_map`: it is a weak equivalence of these.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open GrayCategories (Summand)

variable {k : Type w} [Field k] {ι : Type}

section

variable {B C : LinearTwoCat.{w, u} k} {f : B → C} (Φ : LinearTwoFun B C f) {P Q : Summand B}

theorem faithful_imageFunctor [(Φ.map P.obj Q.obj).Faithful] :
    (Summand.imageFunctor Φ P Q).Faithful :=
  ⟨fun h => Subtype.ext ((Φ.map P.obj Q.obj).map_injective (congrArg Subtype.val h))⟩

theorem full_imageFunctor [(Φ.map P.obj Q.obj).Faithful] [(Φ.map P.obj Q.obj).Full] :
    (Summand.imageFunctor Φ P Q).Full :=
  ⟨fun {F F'} κ => by
    obtain ⟨θ, hθ⟩ := (Φ.map P.obj Q.obj).map_surjective κ.1
    refine ⟨⟨θ, (Φ.map P.obj Q.obj).map_injective ?_, (Φ.map P.obj Q.obj).map_injective ?_⟩,
      Subtype.ext hθ⟩
    · rw [CategoryTheory.Functor.map_comp, hθ]
      exact κ.2.1
    · rw [CategoryTheory.Functor.map_comp, hθ]
      exact κ.2.2⟩

/-- A summand of a retract of a 1-morphism is a retract of it. -/
def summandRetract {F G : Summand.Hom P Q} (t : Retract F.obj G.obj) (hG : G.idem = 𝟙 _) :
    Retract F G where
  i := ⟨F.idem ≫ t.i, by rw [← Category.assoc, F.idem_comp], by rw [hG, Category.comp_id]⟩
  r := ⟨t.r ≫ F.idem, by rw [hG, Category.id_comp], by rw [Category.assoc, F.idem_comp]⟩
  retract := Subtype.ext (by
    change (_ ≫ _) ≫ _ ≫ _ = F.idem
    rw [Category.assoc, t.retract_assoc, F.idem_comp])

end

variable {D D' : LinearGrayCat.{w, u} k ι}

theorem arrowInclusion_surjective (i j : ι) :
    Function.Surjective ((arrowInclusion.app D).obj i j) := fun P => by
  obtain ⟨x, hx⟩ := P.2.down.down
  exact ⟨x, (Sigma.ext hx (IsWhole.heq hx _ _)).symm⟩

/-- Dense embeddings are dense embeddings of the summands of 1-morphisms. -/
theorem IsDenseEmbedding.arrowFunctor_map {Φ : D ⟶ D'} (hΦ : IsDenseEmbedding Φ) :
    IsDenseEmbedding (arrowFunctor.map Φ) where
  faithful {i j} x y := by
    have := hΦ.faithful x.1.obj y.1.obj
    exact faithful_imageFunctor (Φ.fn i j) (P := x.1) (Q := y.1)
  full {i j} x y := by
    have := hΦ.faithful x.1.obj y.1.obj
    have := hΦ.full x.1.obj y.1.obj
    exact full_imageFunctor (Φ.fn i j) (P := x.1) (Q := y.1)
  exists_retract {i j x y} h := by
    obtain ⟨x, rfl⟩ := arrowInclusion_surjective i j x
    obtain ⟨y, rfl⟩ := arrowInclusion_surjective i j y
    let F : Summand.Hom (Summand.image (Φ.fn i j) (.whole x))
      (Summand.image (Φ.fn i j) (.whole y)) := h
    obtain ⟨f, ⟨t⟩⟩ := hΦ.exists_retract F.obj
    exact ⟨Summand.Hom.whole f, ⟨summandRetract (G := (Summand.Hom.whole f).image (Φ.fn i j)) t
      (CategoryTheory.Functor.map_id _ _)⟩⟩
  exists_retract_id {i j} y := by
    obtain ⟨y, rfl⟩ := arrowInclusion_surjective i j y
    obtain ⟨x, l, r, ⟨t⟩⟩ := hΦ.exists_retract_id y
    obtain ⟨t'⟩ := LinearTwoFun.nonempty_retract_id ((arrowInclusion.app D').fn i j) t
    refine ⟨(arrowInclusion.app D).obj i j x, ?_⟩
    have h := congrArg (fun F : D ⟶ arrowFunctor.obj D' => F.obj i j x)
      (arrowInclusion.naturality Φ)
    exact h ▸ ⟨_, _, ⟨t'⟩⟩

section

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {X Y : CentralCat.{w, u} k ι E} {Φ : X ⟶ Y}
  (hΦ : IsDenseEmbedding Φ.functor)

include hΦ

theorem IsDenseEmbedding.arrowSummands_map : IsDenseEmbedding (arrowSummands.map Φ).functor :=
  hΦ.arrowFunctor_map

/-- **A dense embedding is a weak equivalence of the summands of 1-morphisms.** -/
theorem IsDenseEmbedding.isWeakEquivalence_arrowSummands_map :
    LinearGrayCat.Functor.IsWeakEquivalence (arrowSummands.map Φ).functor :=
  hΦ.arrowSummands_map.isWeakEquivalence fun _ _ => isIdempotentComplete_arrowFunctor

theorem IsDenseEmbedding.weakEquivalences_arrowSummands_map :
    CentralCat.weakEquivalences (arrowSummands.map Φ) :=
  isEquivalence_endMap hΦ.isWeakEquivalence_arrowSummands_map

end

end FurtherProofs.MultifusionClassification
