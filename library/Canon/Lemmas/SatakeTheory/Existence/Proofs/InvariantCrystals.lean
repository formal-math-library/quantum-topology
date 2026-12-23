import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.EquivalenceOnto
import Canon.Lemmas.SatakeTheory.Existence.Proofs.QuotientCrystals
import Canon.Lemmas.SatakeTheory.Existence.Proofs.SingleCrystals

/-!
# Crystals of invariant D-modules descend to quotients by groups

Let a functor of groups act on a smooth scheme `W`, and let `P` be a class of D-modules on `W` whose
inverse images under the action and under the projection are isomorphic and on which the inverse
image to the powers of the group over `W` is fully faithful.  Then pullback to `W` is an equivalence
between the crystals on the quotient whose pullback is the crystal of a module of `P` in one degree
and these crystals.

## Main results

* `SatakeTheory.isEquivalenceOnto_of_invariant`.
-/

universe w u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.CrystalPoint
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)

noncomputable section

namespace SatakeTheory

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
  (hE : ∀ X, IsCrystalComparison X (E X))
  (hloc : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
  (hpull : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
        (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {A : ActedFunctor G}
  {W : (smoothSeparatedFiniteType k).FullSubcategory}
  (θ : A.space ≅ (Scheme.schemePoints (CommRingCat.of k)).obj W.obj)
  {Y : ℕ → (smoothSeparatedFiniteType k).FullSubcategory}
  (ψ : ∀ m, actedPowers A m ≅ (Scheme.schemePoints (CommRingCat.of k)).obj (Y m).obj)
  (p : ∀ m, Y m ⟶ W) (a : Y 1 ⟶ W)
  (hp : ∀ m (R : CommAlgCat.{u} k) (x : A.space.obj R) (g : Fin m → G.obj R),
    ((Scheme.schemePoints (CommRingCat.of k)).map (p m).hom).app R ((ψ m).hom.app R (x, g)) =
      θ.hom.app R x)
  (ha : ∀ (R : CommAlgCat.{u} k) (x : A.space.obj R) (g : Fin 1 → G.obj R),
    ((Scheme.schemePoints (CommRingCat.of k)).map a.hom).app R ((ψ 1).hom.app R (x, g)) =
      θ.hom.app R (A.act R (g 0) x))
  [∀ m, Smooth (p m).hom.left] [Smooth a.hom.left] {P : ObjectProperty (DModule W.obj)}
  (hinv : ∀ M, P M → Nonempty ((transferDModule (p 1).hom).obj M ≅ (transferDModule a.hom).obj M))
  (hff : ∀ m {M M' : DModule W.obj}, P M → P M' →
    Function.Bijective ((transferDModule (p m).hom).map : (M ⟶ M') → _)) (d : ℤ)

include hE hloc hpull hp ha hinv hff

/-- **Crystals of invariant D-modules in one degree descend to the quotient by the group.** -/
theorem isEquivalenceOnto_of_invariant :
    OneLabel.IsEquivalenceOnto (sheafPullback (atlasDeRham θ))
      ((P.map (DerivedCategory.singleFunctor (DModule W.obj) d ⋙ E W)).inverseImage
        (sheafPullback (atlasDeRham θ)))
      (P.map (DerivedCategory.singleFunctor (DModule W.obj) d ⋙ E W)) := by
  have := quasicategory_qcoh (ClassicalPrestack.quotient A).deRham
  have := quasicategory_qcoh (LanglandsStatement.schemeDeRham W.obj)
  have (m : ℕ) := quasicategory_qcoh (LanglandsStatement.schemeDeRham (Y m).obj)
  let Q : Set ((QCoh (LanglandsStatement.schemeDeRham W.obj) : SSet.{u + 1}) _⦋0⦌) :=
    {F | P.map (DerivedCategory.singleFunctor (DModule W.obj) d ⋙ E W) (hoObj F)}
  have := InfinityCat.quasicategory_fullSubcomplex Q
  refine OneLabel.isEquivalenceOnto_of_isEquivalenceBetween
    (isEquivalenceBetween_underlyingPullback_atlasDeRham θ ψ (fun m => (p m).hom) a.hom hp ha
      (Q := Q) (fun {x y} e he => ?_) (fun F => ?_)
      fun m => isFullyFaithful_iff.2 fun x y => ?_)
  · rintro ⟨M, hM, ⟨i⟩⟩
    exact ⟨M, hM, ⟨i ≪≫ @asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class e).1 he)⟩⟩
  · rintro ⟨M, hM, ⟨i⟩⟩
    exact exists_isInvertibleEdge_pullback_single (p 1) (hloc _) (hpull (p 1)).some a
      (hpull a).some (hinv M hM) i.symm
  · obtain ⟨M, hM, ⟨i⟩⟩ := (vertex_mem_fullSubcomplex_iff _).1 x.2
    obtain ⟨M', hM', ⟨i'⟩⟩ := (vertex_mem_fullSubcomplex_iff _).1 y.2
    have h := isHomotopyEquivalence_mapSpaceMap_singleCrystal (p m) (hloc _) (hpull (p m)).some
      (hE _) (hE _) (hff m hM hM') i.symm i'.symm
    rw [mapSpaceMap_comp]
    exact MapSpace.isHomotopyEquivalence_of_isWeakEquivalence
      ((IsHomotopyEquivalence.isWeakEquivalence
        (isFullyFaithful_iff.1 (isFullyFaithful_fullSubcomplex_ι Q) x y)).comp
        (IsHomotopyEquivalence.isWeakEquivalence h))

end SatakeTheory

end
