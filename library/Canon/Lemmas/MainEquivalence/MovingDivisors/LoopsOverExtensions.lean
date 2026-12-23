import Canon.Lemmas.MainEquivalence.Hecke.SeveralPoints
import Canon.Lemmas.MainEquivalence.MovingDivisors.OffArrows
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.ClassLoops

/-!
# Loops over an extension

Two bundles that agree on a part of a curve have loops at framed points. Over an extension of the
algebra of the second bundle its inverse image has the inverse images of these loops.

## Main results

* `MainEquivalence.PartialBundle.IsOffMap.comp_restrictionMap`: the maps off the points.
* `MainEquivalence.PartialBundle.HasLoops.comp_restrictionMap`: the loops over an extension.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsStatement SatakeTheory.MainEquivalence SatakeTheory.OneLabel

namespace MainEquivalence.PartialBundle

/-- Over an extension, a map over one that comes from an arrow comes from the composite arrow. -/
theorem IsOffMap.comp_restrictionMap {k : CommRingCat.{u}} {S : CommAlgCat.{u} k}
    {U X G : Over (Spec k)} [GrpObj G] {p : U ⟶ (algSpec k).obj (op S)} {v : U ⟶ X}
    {P Q R : BunPoint X G} {f : S ⟶ P.algebra} {g : S ⟶ Q.algebra} {h : S ⟶ R.algebra}
    {β : restriction (p := p) v P f ⟶ restriction v Q g} {W W' : Over (Spec k)}
    {w : W ⟶ X ⊗ (algSpec k).obj (op Q.algebra)} {w₀ : W ⟶ X ⊗ (algSpec k).obj (op P.algebra)}
    {w' : W' ⟶ X ⊗ (algSpec k).obj (op R.algebra)} {w₀' : W' ⟶ X ⊗ (algSpec k).obj (op P.algebra)}
    {o : MapOver w (P.torsor.pullback w₀) Q.torsor} (ho : IsOffMap β o) (n : Q ⟶ R)
    (hn : g ≫ n.map = h) {o' : MapOver w' (P.torsor.pullback w₀') R.torsor}
    {m : (P.torsor.pullback w₀').tot ⟶ (P.torsor.pullback w₀).tot}
    (hm : m ≫ P.torsor.pullbackFst w₀ = P.torsor.pullbackFst w₀')
    (e : o'.hom ≫ n.torsor.hom = m ≫ o.hom) : IsOffMap (β ≫ restrictionMap v n hn) o' := by
  intro T x z hz
  refine Eq.trans ?_ ((ho (x ≫ m) (z ≫ (restrictionMap v n hn).torsor.hom) ?_).trans
    ((Category.assoc _ _ _).trans (x ≫= hm)))
  · exact (congrArg (z ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
  · exact (Category.assoc _ _ _).trans ((z ≫= restrictionMap_hom_fst v n hn).trans
      ((Category.assoc _ _ _).symm.trans ((hz =≫ n.torsor.hom).trans
        ((Category.assoc _ _ _).trans ((x ≫= e).trans (Category.assoc _ _ _).symm)))))

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {S : CommAlgCat.{u} k} {U : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X} {P Q : BunPoint X (hopfGroup k H)}
  {f : S ⟶ P.algebra} {g : S ⟶ Q.algebra} {β : restriction (p := p) v P f ⟶ restriction v Q g}
  {J : Type u} [Fintype J] {F : J → FramedPoint P} {l : J → LoopGroup k H Q.algebra}

/-- **The loops over an extension** are the inverse images of the loops. -/
theorem HasLoops.comp_restrictionMap (hl : HasLoops β F l) {W : BunPoint X (hopfGroup k H)}
    (n : Q ⟶ W) {h : S ⟶ W.algebra} (hn : g ≫ n.map = h) :
    HasLoops (β ≫ restrictionMap v n hn) F
      (fun j => (DiscChange.ofUnit n.map 1).loops H (l j)) := by
  obtain ⟨o, ho, hl⟩ := hl
  let y j := (F j).point
  have hg : n.map.hom.comp β.map.hom = (β.map ≫ n.map).hom := rfl
  let o' : MapOver (graphsComplementι (paramTuple y (β.map ≫ n.map).hom))
      (P.torsor.pullback (offToBase y (β.map ≫ n.map).hom)) W.torsor :=
    n.torsor.lift ((offMap y P.torsor hg).compOver o (complementMap_ι y hg)) _ rfl
  have e : o'.hom ≫ n.torsor.hom = (offMap y P.torsor hg).hom ≫ o.hom :=
    MapOver.lift_hom_fst _ _ _ rfl
  refine ⟨o', ho.comp_restrictionMap n hn (offMap_hom_fst hg) e, fun j => ?_⟩
  refine (congrArg ((F j).HasClass _) ?_).mp ((hl j).map_of_map (M' := ⟨_, _, o'⟩) hg n.torsor e)
  exact (SatakeTheory.OneLabel.map_loopTorsorClass n.map (l j)).trans
    (congrArg _ (DiscChange.loops_ofUnit_one n.map (l j)).symm)

end MainEquivalence.PartialBundle

end
