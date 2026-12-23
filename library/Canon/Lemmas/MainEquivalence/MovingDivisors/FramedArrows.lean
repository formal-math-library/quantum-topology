import Canon.Lemmas.MainEquivalence.Hecke.RelativeClasses
import Canon.Lemmas.MainEquivalence.MovingDivisors.OffArrows
import Canon.Lemmas.MainEquivalence.MovingDivisors.PartOffZeros
import Canon.Lemmas.MainEquivalence.Push.PartPoints

/-!
# Loops of arrows at framed points

Let two bundles agree on the part where a section of a line has no zeros. If both have frames on the
discs at the zeros, then the second bundle comes from the first one by loops at these points.

## Main results

* `SatakeTheory.MainEquivalence.FramedPoint.exists_hasClass_loopTorsorClass`: the loop of a
  modification at a point where it has a frame.
* `MainEquivalence.PartialBundle.exists_hasLoops`: the loops of an arrow.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral HopfAlgebra
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.MainEquivalence SatakeTheory.OpenWindow
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.PointFibre (puncture allPunctured)
open scoped MonObj

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- Points of the group on a punctured disc are loops. -/
theorem exists_discLoop_eq {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
    (hs : IsCoordinate X.hom s) {D : PuncturedDiscData X} (hD : IsDiscIn V D)
    (u : testScheme (functionsFunctor.obj (allPunctured D)) ⟶ hopfGroup k H) :
    ∃ g, discLoop hV hs hD g = u :=
  ⟨Points.ofAlgHom k H (algHomEquivSpec.symm (seriesOff hV hs hD ≫ u)),
    (IsIso.inv_comp_eq _).2 (algHomEquivSpec.apply_symm_apply _)⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **A modification has the class of a loop** at a point if it has a frame on the disc there. -/
theorem FramedPoint.exists_hasClass_loopTorsorClass [Algebra.FinitePresentation k H]
    {P : BunPoint X (hopfGroup k H)} (F : FramedPoint P) {I : Type u} [Fintype I]
    {y : I → (testScheme P.algebra ⟶ X)} {A : CommAlgCat.{u} k} (M : Modification A y P.torsor)
    {q : testScheme (functionsFunctor.obj (allPunctured (pointDisc (movedPoint F.point M.map)))) ⟶
      graphsComplement (paramTuple y M.map)}
    (hq : q ≫ graphsComplementι _ = functionsTestHom X (puncture (pointDisc _)) ≫ pointDiscι _)
    (τ : PointSection (⟨A, M.source⟩ : BunPoint X (hopfGroup k H)) (movedPoint F.point M.map)) :
    ∃ g, F.HasClass M (loopTorsorClass k H A g) := by
  obtain ⟨t, ht, ht'⟩ := (P.torsor.isPullback_pullbackFst (offToBase y M.map)).exists_lift
    (F.band M.map) q ((F.band_proj M.map).trans ((congrArg (· ≫ X ◁ testHom _) hq.symm).trans
      (Category.assoc _ _ _)))
  have hτ : τ.hom ≫ M.source.proj = pointDiscι (movedPoint F.point M.map) :=
    discToCurve_eq τ.isDiscToCurve (isDiscToCurve_pointDiscι _)
  obtain ⟨u, hu, -⟩ := M.source.existsUnique_translation (t ≫ M.off.hom)
    (functionsTestHom X (puncture (pointDisc (movedPoint F.point M.map))) ≫ τ.hom) (by
      rw [Category.assoc, Category.assoc, hτ, M.off.isPullback.w, ← Category.assoc, ht', hq])
  obtain ⟨g, rfl⟩ := exists_discLoop_eq F.isAffineOpen F.isCoordinate (F.isDiscIn M.map) u
  exact ⟨g, FramedPoint.hasClass_loopTorsorClass_iff_isMoved.2 ⟨τ, t, ht, hu.symm⟩⟩

end SatakeTheory.MainEquivalence

namespace MainEquivalence

/-- **Points off the zeros of a section** lie on the part where it has no zeros. -/
theorem SectionOfLine.HasZeros.exists_comp_partMap {k : Type u} [CommRing k]
    {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] {S : CommAlgCat.{u} k}
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
    {A : CommAlgCat.{u} k} {f : S ⟶ A}
    {L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op A))} {s' : SectionOfLine L}
    {I : Type*} [Fintype I] {x : I → ((algSpec (.of k)).obj (op A) ⟶ X)} (h : s'.HasZeros x)
    (m : MapOver (X ◁ (algSpec (.of k)).map f.op) L ℓ) (hm : m.hom ≫ s.toFun = s'.toFun) :
    ∃ c : graphsComplement x ⟶ familyPullback s.partToBase f,
      c ≫ s.partMap f = graphsComplementι x := by
  obtain ⟨e, he⟩ := h.exists_iso_part
  obtain ⟨a, ha⟩ := exists_partMap_eq m hm
    ((comp_part_toFun (𝟙 s'.part)).trans (one_comp_lineUnitsInclusion _).symm)
  refine ⟨e.hom ≫ a, ?_⟩
  rw [Category.assoc, ha, ← he]
  congr 1
  ext1 <;> simp

namespace PartialBundle

section Off

variable {k : CommRingCat.{u}} {S : CommAlgCat.{u} k} {U X : Over (Spec k)}
  {p : U ⟶ (algSpec k).obj (op S)} {v : U ⟶ X}

/-- If the family is a part of the product of the curve and the base, then so are its inverse
images. -/
theorem mono_familyPullbackToCurve [Mono (lift v p)] {A : CommAlgCat.{u} k} (f : S ⟶ A) :
    Mono (familyPullbackToCurve (p := p) v f) := by
  refine ⟨fun {T} a b h => familyPullback_hom_ext ((cancel_mono (lift v p)).1 ?_) ?_⟩
  · ext1
    · simpa [familyPullbackToCurve] using congrArg (· ≫ fst _ _) h
    · simpa [familyPullbackToCurve, Limits.pullback.condition] using
        congrArg (· ≫ snd _ _ ≫ (algSpec k).map f.op) h
  · simpa [familyPullbackToCurve] using congrArg (· ≫ snd _ _) h

/-- **An arrow between restrictions to a part has an inverse** on every scheme over the part. -/
theorem exists_isOffMap [Mono (lift v p)] {G : Over (Spec k)} [GrpObj G] {P Q : BunPoint X G}
    {f : S ⟶ P.algebra} {g : S ⟶ Q.algebra}
    (β : restriction (p := p) v P f ⟶ restriction v Q g) {W : Over (Spec k)}
    {c : W ⟶ familyPullback p g} {w : W ⟶ X ⊗ (algSpec k).obj (op Q.algebra)}
    (hw : c ≫ familyPullbackToCurve v g = w) {w₀ : W ⟶ X ⊗ (algSpec k).obj (op P.algebra)}
    (hw₀ : w ≫ X ◁ (algSpec k).map β.map.op = w₀) :
    ∃ o : MapOver w (P.torsor.pullback w₀) Q.torsor, IsOffMap β o := by
  have h : (c ≫ familyPullbackMap p β.map β.base_map) ≫ familyPullbackToCurve v f = w₀ :=
    (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (familyPullbackMap_toCurve v β.map
      β.base_map)).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hw).trans hw₀)))
  let m := (MapOver.ofPullback P.torsor (familyPullbackToCurve v f)).lift
    (.ofPullback P.torsor w₀) _ h
  let b := β.torsor.lift m c rfl
  have hm : m.hom ≫ P.torsor.pullbackFst _ = P.torsor.pullbackFst w₀ := MapOver.lift_hom_fst ..
  have hb : b.hom ≫ β.torsor.hom = m.hom := MapOver.lift_hom_fst ..
  have := mono_familyPullbackToCurve (p := p) (v := v) g
  have := (Q.torsor.isPullback_pullbackFst (familyPullbackToCurve (p := p) v g)).mono_fst_of_mono
  refine ⟨b.compOver (.ofPullback Q.torsor _) hw, fun {T} x y hxy => ?_⟩
  obtain rfl : y = x ≫ b.hom := (cancel_mono (Q.torsor.pullbackFst _)).1
    (hxy.trans (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).trans (congrArg (x ≫ ·) ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hb).trans hm)

end Off

/-- **The loops of an arrow** between bundles on the part where a section has no zeros, if both
bundles have frames at the zeros. -/
theorem exists_hasLoops {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {S : CommAlgCat.{u} k}
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
    {P Q : BunPoint X (hopfGroup k H)} {f : S ⟶ P.algebra} {g : S ⟶ Q.algebra}
    (β : restriction (p := s.partToBase) s.partToCurve P f ⟶ restriction s.partToCurve Q g)
    {J : Type u} [Fintype J] (F : J → FramedPoint P) (hF : AreApart fun j => (F j).point)
    {n : J → ℕ} (hz : (s.pullback (X ◁ (algSpec (.of k)).map f.op)).HasZeros
      (fun i : Σ j, Fin (n j) => (F i.1).point))
    (τ : ∀ j, PointSection Q (testHom β.map ≫ (F j).point)) : ∃ l, HasLoops β F l := by
  have hβ (φ : P.algebra ⟶ Q.algebra) (h : f ≫ φ = g) : X ◁ (algSpec (.of k)).map φ.op ≫
      X ◁ (algSpec (.of k)).map f.op = X ◁ (algSpec (.of k)).map g.op := by
    rw [whiskerLeft_algSpec_comp, h]
  obtain ⟨c, hc⟩ := (hz.pullback ((algSpec (.of k)).map β.map.op)).exists_comp_partMap (s := s)
    ((MapOver.ofPullback _ _).compOver (.ofPullback ℓ _) (hβ _ β.base_map)) (Category.assoc _ _ _)
  have := SectionOfLine.mono_lift_part s
  let y : J → (testScheme Q.algebra ⟶ X) := paramTuple (fun j => (F j).point) β.map.hom
  obtain ⟨o, ho⟩ := exists_isOffMap β (c := graphsComplementRelabel Sigma.fst y ≫ c)
    ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hc).trans (graphsComplementRelabel_ι Sigma.fst y))) rfl
  choose q hq using fun j => (hF.map β.map).exists_lift j
  choose l hl using fun j => (F j).exists_hasClass_loopTorsorClass ⟨_, _, o⟩ (hq j) (τ j)
  exact ⟨l, o, ho, hl⟩

end PartialBundle

end MainEquivalence

end
