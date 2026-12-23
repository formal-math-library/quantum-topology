import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.ClassicalPointsEquivalence
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.InfinityCat.FibreRetraction
import Canon.Lemmas.InfinityCat.NerveFibreComponents
import Canon.Lemmas.InfinityCat.RelativeFibreMaps
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence

/-!
# The points over an algebra of the stack of a scheme

A universal map from the points of a scheme to a derived stack identifies the points over an
ordinary algebra with maps out of its spectrum: they have points as loops.

## Main results

* `LanglandsSpectral.mapπ₀_fibrePushforward_eq`
* `LanglandsSpectral.isWeakEquivalence_fibrePushforward_schemePoints`
* `LanglandsSpectral.isWeakEquivalence_toUnit_loops_schemePoints`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat
  InfinityCat.mapOver
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {A B : SSet.{u}} {w : A ⟶ B} {P P' : Over A} {F F' : Over B} {a : A _⦋0⦌} {b : B _⦋0⦌}
  (hb : w.app _ a = b)

/-- Pushforwards of fibres followed by maps over the base are pushforwards. -/
theorem fibrePushforward_comp_overFibreMap (f : P.left ⟶ F.left) (hf : f ≫ F.hom = P.hom ≫ w)
    (g : F ⟶ F') :
    fibrePushforward f hf hb ≫ overFibreMap g b =
      fibrePushforward (f ≫ g.left) ((Category.assoc _ _ _).trans
        ((congrArg (f ≫ ·) (Over.w g)).trans hf)) hb := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
    ((pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      (pullback.lift_fst _ _ _).symm)))

/-- Maps of fibres followed by pushforwards are pushforwards. -/
theorem overFibreMap_comp_fibrePushforward (n : P' ⟶ P) (f : P.left ⟶ F.left)
    (hf : f ≫ F.hom = P.hom ≫ w) :
    overFibreMap n a ≫ fibrePushforward f hf hb =
      fibrePushforward (n.left ≫ f) ((Category.assoc _ _ _).trans ((congrArg (n.left ≫ ·) hf).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ w) (Over.w n))))) hb := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
    ((pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      (pullback.lift_fst _ _ _).symm)))

/-- Equivalent maps over the base push classes of fibres to the same ones. -/
theorem mapπ₀_fibrePushforward_eq (f g : Over.mk (P.hom ≫ w) ⟶ F)
    (h : AreNaturallyEquivalentOver F.hom f.left g.left) :
    SSet.mapπ₀ (fibrePushforward (P := P) f.left (Over.w f) hb) =
      SSet.mapπ₀ (fibrePushforward (P := P) g.left (Over.w g) hb) := by
  let l := fibrePushforward (P := P) (F := Over.mk (P.hom ≫ w)) (𝟙 P.left) (Category.id_comp _) hb
  have e : ∀ m : Over.mk (P.hom ≫ w) ⟶ F,
      fibrePushforward (P := P) m.left (Over.w m) hb = l ≫ overFibreMap m b := fun m => by
    rw [fibrePushforward_comp_overFibreMap]
    congr 1
  funext x
  rw [e f, e g, SSet.mapπ₀_comp_apply, SSet.mapπ₀_comp_apply, mapπ₀_overFibreMap_eq h]

end SatakeTheory.RankOne.LanglandsSpectral

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {k : Type u} [CommRing k] {S : Over (Spec (CommRingCat.of k))}
  {Q : Over (animatedAlgebras k : SSet.{u + 1})} {ι : (schemeOrdinaryPoints k).obj S ⟶ Q}

/-- **The points over an algebra of the stack of a scheme are maps out of its spectrum.** -/
theorem isWeakEquivalence_fibrePushforward_schemePoints [Algebra ℚ k]
    (hι : SSet.IsUniversalMapTo IsDerivedStack ι) (R : CommAlgCat.{u} k) :
    HigherCat.IsWeakEquivalence (fibrePushforward
      (P := Over.mk (nerveMap (CategoryOfElements.π
        ((Scheme.schemePoints (CommRingCat.of k)).obj S))))
      ι.left (Over.w ι)
      (rfl : (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm R) = _)) := by
  let fp := fibreProduct Q.hom (animatedAlgebras.ofAlgebraFunctor k)
  have sq : IsPullback (fp.ι ≫ fst _ _) (fp.ι ≫ snd _ _) Q.hom _ :=
    isPullback_fibreProduct Q.hom (animatedAlgebras.ofAlgebraFunctor k)
  have hp : leftFibrations (nerveMap (CategoryOfElements.π
      ((Scheme.schemePoints (CommRingCat.of k)).obj S))) :=
    (ClassicalPrestack.ofFunctor
      ((Scheme.schemePoints (CommRingCat.of k)).obj S)).leftFibrations_pointsProjection
  have hq : leftFibrations (fp.ι ≫ snd _ _) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq hι.1
  have := hp.innerFibration
  have := hq.innerFibration
  have he : IsEquivalenceOver _ (fp.ι ≫ snd _ _) (schemeOnClassicalPoints ι) :=
    (isEquivalence_schemeOnClassicalPoints (isEquivalence_toAnimated k) ι hι).isEquivalenceOver
      hp.isCoCartesianFibration hq.isCoCartesianFibration
      (show schemeOnClassicalPoints ι ≫ fp.ι ≫ snd _ _ = _ from rfl)
  let c : (Δ[0] : SSet.{u + 1}) ⟶ nerve (CommAlgCat.{u} k) := SSet.const (nerveEquiv.symm R)
  let v := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm R)
  let l : pullback Q.hom (SSet.const (X := Δ[0]) v) ⟶ (fp : SSet.{u + 1}) :=
    sq.lift (pullback.fst _ _) (pullback.snd _ _ ≫ c)
      (pullback.condition.trans ((congrArg (pullback.snd _ _ ≫ ·) (SSet.const_comp _ _).symm).trans
        (Category.assoc _ _ _).symm))
  have hl : l ≫ fp.ι ≫ fst _ _ = pullback.fst _ _ := sq.lift_fst _ _ _
  have hY : IsPullback l (pullback.snd _ _) (fp.ι ≫ snd _ _) c := by
    refine IsPullback.of_right ?_ (sq.lift_snd _ _ _) sq
    exact (congrArg₂ (fun a b => IsPullback a (pullback.snd Q.hom (SSet.const (X := Δ[0]) v))
      Q.hom b) hl (SSet.const_comp _ _)).mpr (IsPullback.of_hasPullback _ _)
  have : SSet.Quasicategory (Δ[0] : SSet.{u + 1}) := HomInitial.quasicategory_point
  refine InfinityCat.IsEquivalence.isWeakEquivalence (he.isEquivalence_baseChange
    (IsPullback.of_hasPullback _ c) hY ?_
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _)))
  refine sq.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hl).trans ?_)
    exact (pullback.lift_fst _ _ _).trans (((congrArg (pullback.fst _ _ ≫ ·)
      (show schemeOnClassicalPoints ι ≫ fp.ι ≫ fst _ _ = ι.left from rfl)).symm).trans
        (Category.assoc _ _ _).symm)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sq.lift_snd _ _ _)).trans ?_)
    refine Eq.trans ?_ (pullback.condition.symm.trans (((congrArg (pullback.fst _ c ≫ ·)
      (show schemeOnClassicalPoints ι ≫ fp.ι ≫ snd _ _ = _ from rfl)).symm).trans
        (Category.assoc _ _ _).symm))
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ c) ((pullback.lift_snd _ _ _).trans (Category.comp_id _)))

/-- **Points of a scheme over an algebra have points as loops.** -/
theorem isWeakEquivalence_toUnit_loops_schemePoints
    (R : CommAlgCat.{u} k)
    (z : Δ[0] ⟶ pullback
      (nerveMap (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj S)))
      (SSet.const (X := Δ[0]) (nerveEquiv.symm R))) :
    HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z)) := by
  let π := CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj S)
  have hmap : ∀ {a b : π.Fiber R} (f : a ⟶ b), π.map f.1 = eqToHom (a.2.trans b.2.symm) :=
    fun f => by
      have := f.2
      exact (IsHomLift.fac' π (𝟙 R) f.1).trans (by simp)
  have : Quiver.IsThin (π.Fiber R) := fun _ _ =>
    ⟨fun f g => Functor.Fiber.hom_ext (Subtype.ext ((hmap f).trans (hmap g).symm))⟩
  exact HigherCat.isWeakEquivalence_toUnit_loops_of_isIso (inv (nerveFiberToPullback π R))
    InfinityCat.isWeakEquivalence_toUnit_loops_nerve z

end SatakeTheory.RankOne.LanglandsSpectral
