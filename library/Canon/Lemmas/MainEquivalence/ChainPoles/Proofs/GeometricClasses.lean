import Canon.Lemmas.MainEquivalence.Hecke.SeveralPoints
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.LiftedChainMaps
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.DistinctPoints
import Canon.Lemmas.SatakeTheory.PointWindow.LoopCover

/-!
# Modifications over algebraically closed fields

Over an algebraically closed field every bundle on a curve has a frame on the disc at each point,
and each modification of it has the class of a loop there.

## Main results

* `SatakeTheory.MainEquivalence.exists_framedPoint`: the frames.
* `SatakeTheory.MainEquivalence.FramedPoint.exists_hasClass_of_isAlgClosed`: the loops.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral SatakeTheory.OpenWindow
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open MainEquivalence (exists_section_of_isAlgClosed)
open SatakeTheory.PointFibre (puncture)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K] {H : Type u}
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {P : BunPoint X (hopfGroup k H)}

/-- **Bundles over algebraically closed fields have frames** on the disc at each point. -/
theorem exists_framedPoint (e : P.algebra ≅ CommAlgCat.of k K) (x : testScheme P.algebra ⟶ X) :
    ∃ F : FramedPoint P, F.point = x := by
  have hA : IsField P.algebra := (CommAlgCat.algEquivOfIso e).toMulEquiv.isField (Field.toIsField K)
  have := hA.nontrivial
  have : Subsingleton (PrimeSpectrum P.algebra) := by
    let := hA.toField
    infer_instance
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum P.algebra) := inferInstance
  obtain ⟨V, hx, hV, s, hs⟩ := exists_isCoordinate X.hom (x.left p)
  obtain ⟨b, hb⟩ := exists_isDiscToCurve (pointDisc x)
  obtain ⟨t, ht⟩ := exists_section_of_isAlgClosed (D := pointDisc x) rfl e (P.torsor.pullback b)
  have h : (t ≫ P.torsor.pullbackFst b) ≫ P.torsor.proj = b := by
    rw [Category.assoc, (P.torsor.isPullback_pullbackFst b).w, ← Category.assoc, ht,
      Category.id_comp]
  exact ⟨⟨x, ⟨t ≫ P.torsor.pullbackFst b, h.symm ▸ hb⟩, V, hV, s, hs,
    fun (q : PrimeSpectrum P.algebra) _ => Subsingleton.elim p q ▸ hx⟩, rfl⟩

variable [Algebra.FinitePresentation k H]

omit [CharZero k] [Algebra.FiniteType k H] in
/-- Trivialised torsors on the disc at a point with a section have the class of a loop. -/
theorem exists_seriesClass_eq {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
    (hs : IsCoordinate X.hom s) {D : PuncturedDiscData X} (hD : IsDiscIn V D)
    (a : TrivialisedTorsor (hopfGroup k H) (functionsTestHom X (puncture D)))
    {t : testScheme (functionsFunctor.obj D) ⟶ a.torsor.tot} (ht : t ≫ a.torsor.proj = 𝟙 _) :
    ∃ l, loopTorsorClass k H D.algebra l = seriesClass hV hs hD a.toClass := by
  let b := a.pullback (seriesOn hV hs hD) (seriesOff hV hs hD) (seriesOff_comp hV hs hD)
  refine OneLabel.exists_loopTorsorClass_of_section b
    ((a.torsor.isPullback_pullbackFst _).lift (seriesOn hV hs hD ≫ t) (𝟙 _) ?_)
    ((a.torsor.isPullback_pullbackFst _).lift_snd _ _ _)
  rw [Category.assoc, ht, Category.comp_id, Category.id_comp]

variable {A : CommAlgCat.{u} k}

/-- **Every modification over an algebraically closed field** has the class of a loop. -/
theorem FramedPoint.exists_hasClass_of_isAlgClosed (F : FramedPoint P)
    (e : A ≅ CommAlgCat.of k K) {I : Type u} [Fintype I] {y : I → (testScheme P.algebra ⟶ X)}
    (M : Modification A y P.torsor) : ∃ l, F.HasClass M (loopTorsorClass k H A l) := by
  have hA : IsField A := (CommAlgCat.algEquivOfIso e).toMulEquiv.isField (Field.toIsField K)
  obtain ⟨q, hq⟩ := exists_lift_of_eq_or_liesOffGraphs (x := movedPoint F.point M.map)
    (y := paramTuple y M.map) fun j => or_iff_not_imp_left.2 fun h =>
      liesOffGraphs_of_ne hA (Ne.symm h)
  obtain ⟨t, ht, ht'⟩ := (P.torsor.isPullback_pullbackFst
    (offToBase y M.map)).exists_lift (F.band M.map) q
    ((F.band_proj M.map).trans ((congrArg (· ≫ X ◁ testHom _) hq.symm).trans
      (Category.assoc _ _ _)))
  have h : (t ≫ M.off.hom) ≫ M.source.proj =
      functionsTestHom X (puncture (pointDisc (movedPoint F.point M.map))) ≫
        pointDiscι (movedPoint F.point M.map) := by
    rw [Category.assoc, M.off.isPullback.w, ← Category.assoc, ht']
    exact hq
  obtain ⟨s, hs⟩ := exists_section_of_isAlgClosed (D := pointDisc (movedPoint F.point M.map)) rfl e
    (TrivialisedTorsor.ofPart M.source (pointDiscι (movedPoint F.point M.map)) _ _ h).torsor
  obtain ⟨l, hl⟩ := exists_seriesClass_eq F.isAffineOpen F.isCoordinate (F.isDiscIn M.map) _ hs
  exact ⟨l, (F.hasClass_iff_of_eq ht h).2 hl.symm⟩

end SatakeTheory.MainEquivalence

end
