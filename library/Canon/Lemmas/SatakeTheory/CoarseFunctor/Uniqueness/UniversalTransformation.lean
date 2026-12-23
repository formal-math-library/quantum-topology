import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.RightAdjointMate
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.UniversalColours
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.ValueComparison

/-!
# Universal transformations of orbits

Let two families be embedded in the sections of colours, let `Φ` be a map between them and let `θ`
be a transformation from the values of colours in the second family to the images of those in the
first one.  At a colour it may be universal for the arrows to a module `x` of the first family: each
arrow from the value of the colour to the image of `x` is `θ` followed by the image of exactly one
arrow.  At `x` the mate of `θ` is invertible if `θ` is universal at all colours.

See more: Lurie, *Higher algebra*, Section 4.7.4.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.IsUniversalAt`: transformations that are universal at a colour.
* `SatakeTheory.CoarseFunctor.exists_mate_isUniversalAt`: they are tested by the mate.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement
open InfinityCat.SegalFibration (mapHo homotopyHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open LabelledOperator ColourEmbedding

attribute [local instance] quasicategory_fibre

/-- A transformation over the base that ends at a composite, on a fibre. -/
theorem ι₁_fibreTransformation_comp {K M X B : SSet.{w}} {q : X ⟶ B} {n : M ⟶ B} {t : K ⟶ B}
    {T : K ⊗ Δ[1] ⟶ X} (hT : T ≫ q = fst _ _ ≫ t) (s : B _⦋0⦌) {f : K ⟶ M} (hf : f ≫ n = t)
    {g : M ⟶ X} (hg : g ≫ q = n) (h : ι₁ ≫ T = f ≫ g) :
    ι₁ ≫ fibreTransformation T hT s = fibreMap f hf s ≫ fibreMap g hg s := by
  rw [ι₁_fibreTransformation hT s (f := f ≫ g) (by rw [Category.assoc, hg, hf]) h,
    ← cancel_mono (fibre q s).ι]
  simp only [fibreMap, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]

variable {E₁ E₂ R : SSet.{w}} {q₁ : E₁ ⟶ nerve PlainOperator.{w}}
  {q₂ : E₂ ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}} {col₁ : E₁ ⟶ R}
  {col₂ : E₂ ⟶ R} {Y₁ : ColourEmbedding q₁ r col₁} {Y₂ : ColourEmbedding q₂ r col₂} {Φ : E₁ ⟶ E₂}
  (hΦ : Φ ≫ q₂ = q₁)

section Mate

variable {T : relabelled q₁ ⊗ Δ[1] ⟶ newColours r} (T₀ : ι₀ ≫ T = Y₁.adjoint)
  (T₁ : ι₁ ≫ T = relabelledMap Φ hΦ ≫ Y₂.adjoint)
  (hT : T ≫ pullback.snd _ _ = fst _ _ ≫ pullback.snd _ _)
  [InnerFibration (pullback.snd r (nerveMap colours))]

/-- A transformation of universal colours at a module. -/
abbrev mateAt {S : LabelledOperator.{w}}
    (x : (fibre (pullback.snd q₁ (nerveMap relabel)) (nerveEquiv.symm S) : SSet.{w}) _⦋0⦌) :=
  (homotopyHo (f := fibreMap Y₁.adjoint Y₁.isOver.2.1 _)
    (g := fibreMap (relabelledMap Φ hΦ) (relabelledMap_snd hΦ) _ ≫
      fibreMap Y₂.adjoint Y₂.isOver.2.1 _) (fibreTransformation T hT _)
    (ι₀_fibreTransformation hT _ Y₁.isOver.2.1 T₀)
    (ι₁_fibreTransformation_comp hT _ (relabelledMap_snd hΦ) Y₂.isOver.2.1 T₁)).app
      (HomotopyCategory.mk x)

end Mate

variable {θ : newColours r ⊗ Δ[1] ⟶ relabelled q₂} (θ₀ : ι₀ ≫ θ = Y₂.orbit)
  (θ₁ : ι₁ ≫ θ = Y₁.orbit ≫ relabelledMap Φ hΦ)
  (hθ : θ ≫ pullback.snd _ _ = fst _ _ ≫ pullback.snd _ _)
  [InnerFibration (pullback.snd q₂ (nerveMap relabel))]

/-- The transformation `θ` of orbits, followed by `Φ`, is **universal** at the colour `v` for the
arrows to the module `x`. -/
def IsUniversalAt {S : LabelledOperator.{w}}
    (v : (fibre (pullback.snd r (nerveMap colours)) (nerveEquiv.symm S) : SSet.{w}) _⦋0⦌)
    (x : (fibre (pullback.snd q₁ (nerveMap relabel)) (nerveEquiv.symm S) : SSet.{w}) _⦋0⦌) : Prop :=
  Function.Bijective fun g : (mapHo (fibreMap Y₁.orbit Y₁.orbit_comp _)).obj
      (HomotopyCategory.mk v) ⟶ HomotopyCategory.mk x =>
    (homotopyHo (f := fibreMap Y₂.orbit Y₂.orbit_comp _) (g := fibreMap Y₁.orbit Y₁.orbit_comp _ ≫
        fibreMap (relabelledMap Φ hΦ) (relabelledMap_snd hΦ) _) (fibreTransformation θ hθ _)
      (ι₀_fibreTransformation hθ _ _ θ₀)
      (ι₁_fibreTransformation_comp hθ _ _ (relabelledMap_snd hΦ) θ₁)).app (HomotopyCategory.mk v) ≫
      (mapHo (fibreMap (relabelledMap Φ hΦ) (relabelledMap_snd hΦ) _)).map g

variable [InnerFibration (pullback.snd r (nerveMap colours))]
  [InnerFibration (pullback.snd q₁ (nerveMap relabel))]

/-- **The mate of a transformation of orbits** that keeps the colours keeps them as well, and tests
where the transformation is universal. -/
theorem exists_mate_isUniversalAt [Quasicategory R]
    (hε₁ : IsInvertibleTransformation (Y₁.adjunction.counit ≫ pullback.fst _ _ ≫ col₁))
    (hε₂ : IsInvertibleTransformation (Y₂.adjunction.counit ≫ pullback.fst _ _ ≫ col₂))
    (hΦc : AreNaturallyEquivalent (Φ ≫ col₂) col₁)
    (hθc : IsInvertibleTransformation (θ ≫ pullback.fst _ _ ≫ col₂)) :
    ∃ (T : relabelled q₁ ⊗ Δ[1] ⟶ newColours r) (T₀ : ι₀ ≫ T = Y₁.adjoint)
      (T₁ : ι₁ ≫ T = relabelledMap Φ hΦ ≫ Y₂.adjoint)
      (hT : T ≫ pullback.snd _ _ = fst _ _ ≫ pullback.snd _ _),
      IsInvertibleTransformation (T ≫ Y₂.kept) ∧
      ∀ {S : LabelledOperator.{w}} (v) (x : (fibre (pullback.snd q₁ (nerveMap relabel))
          (nerveEquiv.symm S) : SSet.{w}) _⦋0⦌),
        IsUniversalAt hΦ θ₀ θ₁ hθ v x ↔
          Function.Bijective fun f : HomotopyCategory.mk v ⟶ _ => f ≫ mateAt hΦ T₀ T₁ hT x := by
  have := Y₁.quasicategory_newColours
  have := Y₁.quasicategory_relabelled
  have := Y₂.quasicategory_relabelled
  have hiff {X Y : SSet.{w}} [Quasicategory X] [Quasicategory Y] {f g : X ⟶ Y}
      (h : AreNaturallyEquivalent f g) {x y : ((truncation 2).obj X).HomotopyCategory} (e : x ⟶ y) :
      IsIso ((mapHo f).map e) ↔ IsIso ((mapHo g).map e) := by
    obtain ⟨α⟩ := h.nonempty_iso_hoFunctor
    exact NatIso.isIso_map_iff α e
  obtain ⟨T, T₀, T₁, hT, e, h⟩ :=
    exists_mate_over Y₁.isOver Y₂.isOver (relabelledMap_snd hΦ) θ₀ θ₁ hθ
  refine ⟨T, T₀, T₁, hT, (isInvertibleTransformation_comp_iff T₀ T₁ _).2 fun z =>
    (hiff Y₂.orbit_kept.areNaturallyEquivalent _).1 ?_, fun v x => (h _ v x _ _ _ _).symm⟩
  let γ := mapHo (pullback.fst q₂ (nerveMap relabel) ≫ col₂)
  have i₁ : IsIso (γ.map ((mapHo (relabelledMap Φ hΦ)).map
      (Y₁.adjunction.homotopyCategoryAdjunction.counit.app (HomotopyCategory.mk z)))) :=
    (hiff (f := relabelledMap Φ hΦ ≫ pullback.fst _ _ ≫ col₂) (g := pullback.fst _ _ ≫ col₁) (by
      rw [relabelledMap, pullback.lift_fst_assoc, Category.assoc]
      exact hΦc.comp_left _) _).2
      ((isInvertibleTransformation_comp_iff Y₁.adjunction.ι₀_counit Y₁.adjunction.ι₁_counit _).1
        hε₁ _)
  exact isIso_map_of_comp_eq (F := γ) (i := 𝟙 _)
    ((e z).trans (congrArg (_ ≫ ·) (Category.comp_id _).symm))
    ((isInvertibleTransformation_comp_iff Y₂.adjunction.ι₀_counit Y₂.adjunction.ι₁_counit _).1
      hε₂ _) ((isInvertibleTransformation_comp_iff θ₀ θ₁ _).1 hθc _) i₁ inferInstance

end SatakeTheory.CoarseFunctor

end
