import Canon.Lemmas.LanglandsTheory.Family.FullPositionFibres

/-!
# The fibre of a family on correspondences as a product of colours and one value

In a family on correspondences that is a coCartesian fibration let an operator retract onto its
start.  Then the fibre over the start is, by kept colours and transport, the product of the fibre of
the kept colours and the fibre over the end.

See more: Lurie, *Higher algebra*, 2.1.1.

## Main results

* `SatakeTheory.isEquivalence_lift_keep_transport`
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair LanglandsTheory
open LanglandsSpectral (constantChain operationPoints vertexBase tupleFibre toFibre)

noncomputable section

namespace SatakeTheory

variable {O O₁ : Type w} [Category.{0} O] [Category.{0} O₁] {π : O ⥤ FinPtd.{w}}
  {π₁ : O₁ ⥤ FinPtd.{w}} {B E W W₁ : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} {Φ₁ : O ⥤ O₁} {ι₁ : PositionEmbedding Φ₁ π π₁}
  {ω₁ : W₁ ⟶ nerve (Operation π₁)} {β₁ : W₁ ⟶ B}
  {α₁ : pullback (nerveMap (KeptOperation.toKept ι₁)) ω₁ ⟶ W}
  {hω₁ : α₁ ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι₁)}
  {hβ₁ : α₁ ≫ β = pullback.snd _ _ ≫ β₁}

/-- **The fibre of a family on correspondences over the start of an operator is, by kept colours
and transport, the product of the kept colours and the end.** -/
theorem isEquivalence_lift_keep_transport {σ : ComposableArrows O 1}
    (hp : IsCoCartesianFibration p) [Quasicategory (B ⊗ NFin.{w})]
    (hq : IsCoCartesianFibration (correspondenceFamily.proj ω β p))
    [Quasicategory (tupleFibre ω β p (levelTuple σ 0))]
    [Quasicategory (tupleFibre ω β p (levelTuple σ 1))]
    [Quasicategory (tupleFibre ω₁ β₁ p (levelTuple σ 0 ⋙ Φ₁))]
    {ret : partPoints ω σ ⟶ partPoints ω (constantChain (levelTuple σ 0) 0)}
    (hret : ret ≫ vertexBase ω β (levelTuple σ 0) = partPoints.base ω β σ)
    (hsect : levelPoints ω σ 0 ≫ ret = 𝟙 _)
    (hcc : ∀ e : (correspondenceFamily ω β p) _⦋1⦌, e.1 = σ →
      (∀ x, IsCoCartesianEdge p (e.2.1.app (op ⦋1⦌) x)) →
        IsCoCartesianEdge (correspondenceFamily.proj ω β p) e)
    {r₀ : Fin (π.obj ((levelTuple σ 0).obj 0)).card}
    (he : Function.Bijective (Sum.elim (keptPosition ι₁ (levelTuple σ 0))
      fun _ : PUnit.{1} => r₀))
    (h₀ : ∃ g : partPoints ω (constantChain (levelTuple σ 1) 0) ⟶
        (positionRegion ω (levelTuple σ 0) (fun _ : PUnit.{1} => r₀) : SSet.{w}),
      g ≫ (positionRegion ω (levelTuple σ 0) (fun _ : PUnit.{1} => r₀)).ι =
          levelPoints ω σ 1 ≫ ret ∧
        MarkedPair.Descends p ((positionRegion ω (levelTuple σ 0) (fun _ : PUnit.{1} => r₀)).ι ≫
          vertexBase ω β (levelTuple σ 0)) g)
    (hκ₁ : ∀ a, IsEquivalenceOver (operationPoints.base ω₁ β₁ _) (operationPoints.base ω β _)
      (keptPointsAt ι₁ α₁ hω₁ (keptOperationAt ι₁ (levelTuple σ 0) a)))
    {f : Edge (X := nerve O) (levelTuple σ 0) (levelTuple σ 1)} (hf : f.edge = σ)
    {T : tupleFibre ω β p (levelTuple σ 0) ⟶ tupleFibre ω β p (levelTuple σ 1)}
    (hT : IsAssociatedFunctor (correspondenceFamily.proj ω β p) f T)
    {a : tupleFibre ω β p (levelTuple σ 0) ⟶ tupleFibre ω₁ β₁ p (levelTuple σ 0 ⋙ Φ₁)}
    (ha : a ≫ (fibre (correspondenceFamily.proj ω₁ β₁ p) _).ι =
      (fibre (correspondenceFamily.proj ω β p) _).ι ≫ correspondenceFamily.keep ι₁ p α₁ hω₁ hβ₁) :
    IsEquivalence (lift a T) := by
  obtain ⟨g₀, hg₀, hd₀⟩ := h₀
  have hu₀ : (levelPoints ω σ 1 ≫ ret) ≫ vertexBase ω β (levelTuple σ 0) =
      vertexBase ω β (levelTuple σ 1) := by
    rw [Category.assoc, hret]
    exact partPoints.restrict_base ω β σ _
  have hu₁ : partPoints.keep ι₁ α₁ hω₁ (constantChain (levelTuple σ 0) 0) ≫
      vertexBase ω β (levelTuple σ 0) = vertexBase ω₁ β₁ (levelTuple σ 0 ⋙ Φ₁) :=
    partPoints.keep_base ι₁ α₁ hω₁ hβ₁ _
  have hKG := isEquivalence_lift_restriction_keep (ι₁ := ι₁) (α₁ := α₁) (hω₁ := hω₁) (hβ₁ := hβ₁)
    (σ₀ := levelTuple σ 0) (r₀ := r₀) hp.1 he hκ₁ hd₀ hg₀ hu₀ hu₁
  have hnat := areNaturallyEquivalent_toFibre_transport ω β p ret hret hq hsect hcc
    (restriction_family (q := p) (levelPoints ω σ 1 ≫ ret) hu₀) hf hT
  have hk₁ : toFibre ω β p (levelTuple σ 0) ≫ a =
      restriction p _ hu₁ ≫ toFibre ω₁ β₁ p (levelTuple σ 0 ⋙ Φ₁) := by
    refine (cancel_mono (fibre (correspondenceFamily.proj ω₁ β₁ p) _).ι).1 ?_
    refine ((Category.assoc _ _ _).trans (_ ≫= ha)).trans (Eq.trans ?_
      ((Category.assoc _ _ _).trans (_ ≫= Subcomplex.lift_ι _ _)).symm)
    exact (Subcomplex.lift_ι_assoc _ _ _).trans
      (toFamily_keep ι₁ p α₁ hω₁ hβ₁ _ (restriction_family _ hu₁))
  have hcomp := hKG.comp (isEquivalence_tensorHom
    (LevelFibre.isEquivalence_toFibre ω₁ β₁ p (levelTuple σ 0 ⋙ Φ₁) hp)
    (LevelFibre.isEquivalence_toFibre ω β p (levelTuple σ 1) hp))
  replace hcomp : IsEquivalence (lift (toFibre ω β p (levelTuple σ 0) ≫ a)
      (restriction p (levelPoints ω σ 1 ≫ ret) hu₀ ≫ toFibre ω β p (levelTuple σ 1))) := by
    refine (congrArg IsEquivalence ?_).mp hcomp
    exact (lift_map _ _ _ _).trans (congrArg (lift · _) hk₁.symm)
  obtain ⟨_, _, -⟩ := id hcomp
  refine IsEquivalence.of_comp_left (LevelFibre.isEquivalence_toFibre ω β p (levelTuple σ 0) hp) ?_
  have hlast := hcomp.of_areNaturallyEquivalent
    (hnat.lift (toFibre ω β p (levelTuple σ 0) ≫ a)).symm
  exact (congrArg IsEquivalence (comp_lift (toFibre ω β p (levelTuple σ 0)) a T)).mpr hlast

end SatakeTheory

end
