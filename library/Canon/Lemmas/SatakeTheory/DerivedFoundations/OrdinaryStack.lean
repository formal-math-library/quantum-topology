import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.ElementsDescent
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscretePartStack
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.UniversalMapUnique
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Stacks on ordinary algebras keep their points

A left fibration over commutative algebras that takes finite products to products and satisfies
étale descent is a stack on ordinary algebras.  Read on the algebra of components it is a derived
stack, and a universal map from it to a derived stack does not change its points over ordinary
algebras.

## Main definitions and results

* `SatakeTheory.DerivedFoundations.HasClassicalProductDescent E`: the points over finite products.
* `SatakeTheory.DerivedFoundations.isDerivedStack_of_isPullback`.
* `SatakeTheory.DerivedFoundations.isEquivalence_of_isUniversalMapTo`.

## See more

* D. Gaitsgory, N. Rozenblyum, *A study in derived algebraic geometry*, volume 1, chapter 2.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat DerivedGeometry SatakeTheory.AnimatedEquivalence

noncomputable section

namespace SatakeTheory.DerivedFoundations

variable {k : Type u} [CommRing k]

/-- The points of `E` over a finite product of commutative algebras are the families of points
over the factors. -/
def HasClassicalProductDescent (E : Over (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) : Prop :=
  ∀ (n : ℕ) (F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ nerve (CommAlgCat.{u} k)),
    (Function.Bijective fun
      (a : (nerveEquiv (F.app (op ⦋0⦌)
        (nerveEquiv.symm (op (WithTerminal.star : ProductShape.{u} n)))) : CommAlgCat.{u} k))
      (i : Fin n) ↦ (nerve.homEquiv (productLeg F ⟨i⟩)).hom a) →
    IsLocalOver E (nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin n)))).op) F

variable {E : Over (nerve (CommAlgCat.{u} k) : SSet.{u + 1})}

/-- **A stack on ordinary algebras, read on the algebra of components, is a derived stack.** -/
theorem isDerivedStack_of_isPullback (hE : leftFibrations E.hom)
    (hp : HasClassicalProductDescent E) (hd : HasClassicalEtaleDescent E)
    {r : animatedAlgebras k ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1})}
    (hr : AreNaturallyEquivalent r (animatedAlgebras.piZero k)) {V : Over (animatedAlgebras k)}
    {t : V.left ⟶ E.left} (sq : IsPullback t V.hom E.hom r) : IsDerivedStack V := by
  refine ⟨MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq hE,
    fun n F hF ↦ ?_, fun A B f he hf X hX ↦ ?_⟩
  · refine (IsLocalOver.iff_of_isPullback sq _ F).2
      ((IsLocalOver.iff_of_areNaturallyEquivalent hE _ (hr.comp_left F)).2
        (hp n _ (animatedAlgebras.bijective_piZero_productLeg hF)))
  · obtain ⟨G, hG, hG'⟩ := exists_isEtaleConerve_comp hr he hf hX
    refine (IsLocalOver.iff_of_isPullback sq _ X).2 ?_
    rw [← hG]
    exact hd G hG'

open animatedAlgebras in
/-- A left fibration over algebras is equivalent to its base change to the discrete animated
algebras. -/
theorem exists_toDiscretePart (hE : leftFibrations E.hom) :
    ∃ u : Over.mk (E.hom ≫ ofAlgebraToDiscrete k) ⟶
        Over.mk (pullback.snd E.hom (discreteToAlgebras k)), InfinityCat.IsEquivalence u.left := by
  have hD := quasicategory_discretePart k
  have h := ofAlgebraToDiscrete_discreteToAlgebras k
  obtain ⟨-, j, hj, hj'⟩ :=
    (leftFibrations.isCoCartesianFibration hE).exists_isEquivalence_lift_of_isPullback
      (IsPullback.of_hasPullback E.hom (discreteToAlgebras k))
      ⟨hD, inferInstance, ofAlgebraToDiscrete k, (discreteToAlgebras_ofAlgebraToDiscrete k).symm, h⟩
      h.symm
  exact ⟨Over.homMk j hj, hj'⟩

open animatedAlgebras in
/-- **A universal map from a stack on ordinary algebras to a derived stack keeps its points**: it
is an equivalence to the points of the derived stack over ordinary algebras. -/
theorem isEquivalence_of_isUniversalMapTo [Algebra ℚ k]
    (hE : leftFibrations E.hom) (hp : HasClassicalProductDescent E)
    (hd : HasClassicalEtaleDescent E) {W : Over (animatedAlgebras k)}
    (η : (Over.map (ofAlgebraFunctor k)).obj E ⟶ W) (hη : IsUniversalMapTo IsDerivedStack η)
    {M : SSet.{u + 1}} {a : M ⟶ W.left} {b : M ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1})}
    (sq : IsPullback a b W.hom (ofAlgebraFunctor k)) (f : E.left ⟶ M) (ha : f ≫ a = η.left) :
    InfinityCat.IsEquivalence f := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_discretePart k
  let A : (animatedAlgebras k).Subcomplex := discretePart k
  let P : Over (A : SSet.{u + 1}) := Over.mk (E.hom ≫ ofAlgebraToDiscrete k)
  let η' : (Over.map A.ι).obj P ⟶ W := Over.homMk η.left (Over.w η)
  have hle : SSet.Subcomplex.range η.left ≤ A.preimage W.hom := by
    rintro d _ ⟨x, rfl⟩
    change W.hom.app d (η.left.app d x) ∈ A.obj d
    rw [← NatTrans.comp_app_apply, Over.w η]
    exact range_ofAlgebraFunctor_le k d ⟨E.hom.app d x, rfl⟩
  let V : Over (A : SSet.{u + 1}) := Over.mk (A.fromPreimage W.hom)
  let η₀ : P ⟶ V := Over.homMk (SSet.Subcomplex.lift η.left hle)
    ((cancel_mono A.ι).1 (Over.w η))
  obtain ⟨u, hu⟩ := exists_toDiscretePart hE
  let G₀ : Over (A : SSet.{u + 1}) := Over.mk (pullback.snd E.hom (discreteToAlgebras k))
  have hV : leftFibrations V.hom := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (LeftLocalization.isPullback_fromPreimage W.hom A) hη.1
  have hG : leftFibrations G₀.hom := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback E.hom (discreteToAlgebras k)) hE
  have hloc : ∀ G : Over (A : SSet.{u + 1}), leftFibrations G.hom →
      IsDerivedStack ((Over.pullback (reflection k)).obj G) → IsLocalAlong η₀ G :=
    fun G hG hG' => IsLocalAlong.preimage A (reflection k) (reflectionHomotopy k)
      lift_zero_reflectionHomotopy lift_one_reflectionHomotopy whiskerLeft_ι_reflectionHomotopy
      isInvertibleEdge_reflection_track hη.1 (η := η') η₀ (SSet.Subcomplex.lift_ι η.left hle) hG
      (hη.2.2 _ hG'.1 hG')
  let Q : ObjectProperty (Over (A : SSet.{u + 1})) := fun G => IsLocalAlong η₀ G
  have hG' : IsDerivedStack ((Over.pullback (reflection k)).obj G₀) :=
    isDerivedStack_of_isPullback hE hp hd (areNaturallyEquivalent_reflectedAlgebra k)
      ((IsPullback.of_hasPullback G₀.hom (reflection k)).flip.paste_vert
        (IsPullback.of_hasPullback E.hom (discreteToAlgebras k)).flip).flip
  obtain ⟨e, he, he'⟩ := IsUniversalMapTo.exists_isEquivalenceOver (P := Q) (η := η₀) (η' := u)
    ⟨hV, hloc V hV (isDerivedStack_pullback_discretePart (isEquivalence_toAnimated k) hη.2.1),
      fun _ _ h => h⟩
    ⟨hG, hloc _ hG hG', fun _ hG' _ => isLocalAlong_of_isEquivalence u hu hG'⟩
  have := hV.innerFibration
  have := hG.innerFibration
  have hVq : Quasicategory V.left := quasicategory_of_innerFibration V.hom
  have hGq : Quasicategory G₀.left := quasicategory_of_innerFibration G₀.hom
  have h₀ : InfinityCat.IsEquivalence η₀.left :=
    IsEquivalence.of_comp_right he.isEquivalence
      (hu.of_areNaturallyEquivalent he'.areNaturallyEquivalent.symm)
  have hB := LeftLocalization.isPullback_fromPreimage W.hom A
  let m := hB.lift a (b ≫ ofAlgebraToDiscrete k) (sq.w.trans ((congrArg (b ≫ ·)
    (SSet.Subcomplex.lift_ι (ofAlgebraFunctor k) (range_ofAlgebraFunctor_le k)).symm).trans
      (Category.assoc _ _ _).symm))
  have sqm : IsPullback m b V.hom (ofAlgebraToDiscrete k) := by
    refine IsPullback.of_right ?_ (hB.lift_snd _ _ _) hB
    rw [hB.lift_fst, ofAlgebraToDiscrete, SSet.Subcomplex.lift_ι]
    exact sq
  have ho := isEquivalence_ofAlgebraToDiscrete k
  obtain ⟨-, -, g, -, hg⟩ := id ho
  have hm : InfinityCat.IsEquivalence m :=
    ((leftFibrations.isCoCartesianFibration hV).exists_isEquivalence_lift_of_isPullback sqm ho
      hg.symm).1
  have hcomp : f ≫ m = η₀.left := by
    refine (cancel_mono (A.preimage W.hom).ι).1 ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (SSet.Subcomplex.lift_ι η.left hle).symm)
    exact (congrArg (f ≫ ·) (hB.lift_fst _ _ _)).trans ha
  exact IsEquivalence.of_comp_right hm (hcomp.symm ▸ h₀)

end SatakeTheory.DerivedFoundations
