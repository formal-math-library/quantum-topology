import Canon.Lemmas.DerivedGeometry.PerfectStacks.FibreProduct.Stack
import Canon.Lemmas.FurtherTheory.RelativeMapping.ClassifyingLoops
import Canon.Lemmas.InfinityCat.PathFibreProduct.LoopsOfPoint
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.ClassifyingPairs
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.LinearlyReductive

/-!
# Pairs of points with a path between their images

Let `φ : W ⟶ S` be a left fibration that models a map `q : Q ⟶ S` of derived stacks.  When pairs of
points of `W` with one image in `S` receive a universal map, so do the pairs of points of `Q` with a
path between their images, with prescribed projections.

## Main result

* `SatakeTheory.MainEquivalence.exists_isEquivalence_pathFibreProduct`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftLocalization DerivedGeometry LanglandsTheory

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {T U Q S W : Over (animatedAlgebras k : SSet.{u + 1})}
  {q : Q ⟶ S} {φ : W ⟶ S} {e : Q ⟶ W}

/-- **Pairs of points with a path between their images**, from the pairs with one image in a
model. -/
theorem exists_isEquivalence_pathFibreProduct (hQ : leftFibrations Q.hom) (hS : IsDerivedStack S)
    (hW : IsDerivedStack W) (hφ : leftFibrations φ.left)
    (he : IsEquivalenceOver Q.hom W.hom e.left) (heφ : e ≫ φ = q) {η : T ⟶ U}
    (hη : IsUniversalMapTo IsDerivedStack η) {θ : T ⟶ pathFibreProduct.strict φ φ}
    (hθ : IsUniversalMapTo IsDerivedStack θ) {a p : U ⟶ Q}
    (ha : AreNaturallyEquivalentOver W.hom (η ≫ a ≫ e).left (θ.left ≫ pullback.fst φ.left φ.left))
    (hp : AreNaturallyEquivalentOver W.hom (η ≫ p ≫ e).left
      (θ.left ≫ pullback.snd φ.left φ.left)) :
    ∃ t : U ⟶ pathFibreProduct q q, t ≫ pathFibreProduct.fst q q = a ∧
      t ≫ pathFibreProduct.snd q q = p ∧ InfinityCat.IsEquivalence t.left := by
  have := animatedAlgebras.quasicategory k
  -- the pairs of points with one image
  let P := pathFibreProduct φ φ
  have hP : IsDerivedStack P := isDerivedStack_pathFibreProduct φ φ hW hW hS
  let s := pathFibreProduct.ofStrict φ φ
  have hθ' : IsUniversalMapTo IsDerivedStack (θ ≫ s) :=
    ⟨hP.1, hP, fun V hV hPV => (hθ.2.2 V hV hPV).comp (isLocalAlong_of_isEquivalence _
      (pathFibreProduct.isEquivalence_ofStrict φ φ hW.1 hW.1 hS.1 hφ hφ) hV)⟩
  let π : P ⟶ baseProd W W := Over.homMk (pullback.fst (imagesOfPair φ φ) _)
    (congrArg (pullback.fst (imagesOfPair φ φ) _ ≫ ·) pullback.condition.symm)
  have hπ : leftFibrations π.left :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _ hS.1.leftFibrations_ends
  obtain ⟨s₁, s₂, -⟩ := pathFibreProduct.lift_projections (f := φ) (g := φ)
    (Over.homMk (pullback.fst φ.left φ.left) rfl : pathFibreProduct.strict φ φ ⟶ W)
    (Over.homMk (pullback.snd φ.left φ.left) (by
      change _ ≫ W.hom = pullback.fst φ.left φ.left ≫ W.hom
      rw [← Over.w φ, pullback.condition_assoc])) (Over.OverMorphism.ext pullback.condition)
  let f : U ⟶ baseProd W W := baseProd.lift (a ≫ e) (p ≫ e)
  have h₁ : AreNaturallyEquivalentOver W.hom ((η ≫ f).left ≫ pullback.fst W.hom W.hom)
      (((θ ≫ s) ≫ π).left ≫ pullback.fst W.hom W.hom) := by
    have e₁ : (η ≫ f).left ≫ pullback.fst W.hom W.hom = (η ≫ a ≫ e).left :=
      congrArg (η.left ≫ ·) (pullback.lift_fst _ _ _)
    have e₂ : ((θ ≫ s) ≫ π).left ≫ pullback.fst W.hom W.hom =
        θ.left ≫ pullback.fst φ.left φ.left := congrArg (θ.left ≫ ·) s₁
    rw [e₁, e₂]
    exact ha
  have h₂ : AreNaturallyEquivalentOver W.hom ((η ≫ f).left ≫ pullback.snd W.hom W.hom)
      (((θ ≫ s) ≫ π).left ≫ pullback.snd W.hom W.hom) := by
    have e₁ : (η ≫ f).left ≫ pullback.snd W.hom W.hom = (η ≫ p ≫ e).left :=
      congrArg (η.left ≫ ·) (pullback.lift_snd _ _ _)
    have e₂ : ((θ ≫ s) ≫ π).left ≫ pullback.snd W.hom W.hom =
        θ.left ≫ pullback.snd φ.left φ.left := congrArg (θ.left ≫ ·) s₂
    rw [e₁, e₂]
    exact hp
  obtain ⟨t, ht, htπ⟩ := hη.exists_isEquivalence_comp_eq hθ' (baseProd.leftFibrations_hom hW.1 hW.1)
    (isDerivedStack_baseProd hW hW) hπ (areNaturallyEquivalentOver_pairs hW.1 hW.1 h₁ h₂)
  have t₁ : t ≫ pathFibreProduct.fst φ φ = a ≫ e := Over.OverMorphism.ext
    ((Category.assoc _ _ _).symm.trans ((congrArg (fun x => x.left ≫ pullback.fst W.hom W.hom)
      htπ).trans (pullback.lift_fst _ _ _)))
  have t₂ : t ≫ pathFibreProduct.snd φ φ = p ≫ e := Over.OverMorphism.ext
    ((Category.assoc _ _ _).symm.trans ((congrArg (fun x => x.left ≫ pullback.snd W.hom W.hom)
      htπ).trans (pullback.lift_snd _ _ _)))
  -- their paths are paths of pairs of `Q`
  let t' : U ⟶ pathFibreProduct q q := pathFibreProduct.ofPath a p
    ((t.left ▷ Δ[1]) ≫ pathFibreProduct.homotopy φ φ)
    (by rw [Category.assoc, pathFibreProduct.homotopy_hom, whiskerRight_fst_assoc, Over.w t])
    (by
      have h : t.left ≫ (pathFibreProduct.fst φ φ).left ≫ φ.left = a.left ≫ q.left := by
        rw [← heφ]
        exact congrArg (fun x => (x ≫ φ).left) t₁
      exact (congrArg (t.left ≫ ·) (pathFibreProduct.ι₀_homotopy φ φ)).trans h)
    (by
      have h : t.left ≫ (pathFibreProduct.snd φ φ).left ≫ φ.left = p.left ≫ q.left := by
        rw [← heφ]
        exact congrArg (fun x => (x ≫ φ).left) t₂
      exact (congrArg (t.left ≫ ·) (pathFibreProduct.ι₁_homotopy φ φ)).trans h)
  let M : pathFibreProduct q q ⟶ P := pathFibreProduct.mapTerms e e (𝟙 S)
    ((Category.comp_id q).trans heφ.symm) ((Category.comp_id q).trans heφ.symm)
  have k₁ : t' ≫ pathFibreProduct.fst q q = a := pathFibreProduct.ofPath_fst ..
  have k₂ : t' ≫ pathFibreProduct.snd q q = p := pathFibreProduct.ofPath_snd ..
  have hM : t' ≫ M = t := by
    have m₁ : (t' ≫ M) ≫ pathFibreProduct.fst φ φ = t ≫ pathFibreProduct.fst φ φ := by
      rw [Category.assoc, pathFibreProduct.mapTerms_fst, ← Category.assoc, k₁, t₁]
    have m₂ : (t' ≫ M) ≫ pathFibreProduct.snd φ φ = t ≫ pathFibreProduct.snd φ φ := by
      rw [Category.assoc, pathFibreProduct.mapTerms_snd, ← Category.assoc, k₂, t₂]
    refine Over.OverMorphism.ext (pathFibreProduct.hom_ext (f := φ) (g := φ)
      (congrArg CommaMorphism.left m₁) (congrArg CommaMorphism.left m₂) ?_)
    rw [Over.comp_left, comp_whiskerRight, Category.assoc, pathFibreProduct.mapTerms_homotopy,
      Over.id_left, Category.comp_id]
    exact pathFibreProduct.ofPath_homotopy ..
  have hMe : InfinityCat.IsEquivalence M.left := by
    have hPQ : leftFibrations (pathFibreProduct q q).hom :=
      pathFibreProduct.leftFibrations_hom q q hQ hQ hS.1
    have := quasicategory_of_leftFibrations hPQ
    have := quasicategory_of_leftFibrations hP.1
    have := hS.1.innerFibration
    have hid : IsEquivalenceOver S.hom S.hom (𝟙 S : S ⟶ S).left :=
      CatTransfer.isEquivalenceOver_refl S.hom
    exact (isEquivalenceOver_of_isWeakEquivalence_fibres hPQ hP.1 M fun b =>
      FurtherTheory.RelativeMapping.isWeakEquivalence_mapTerms hQ hQ hS.1 hW.1 hW.1 hS.1 e e (𝟙 S)
        _ _ b (FurtherTheory.RelativeMapping.isWeakEquivalence_fibreMapAt hW.1 e he b)
        (FurtherTheory.RelativeMapping.isWeakEquivalence_fibreMapAt hW.1 e he b)
        (FurtherTheory.RelativeMapping.isWeakEquivalence_fibreMapAt hS.1 _ hid b)).isEquivalence
  exact ⟨t', k₁, k₂,
    hMe.of_comp_right (hM ▸ ht : InfinityCat.IsEquivalence (t' ≫ M).left)⟩

end SatakeTheory.MainEquivalence
