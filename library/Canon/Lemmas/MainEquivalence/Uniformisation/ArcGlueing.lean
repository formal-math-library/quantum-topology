import Canon.Lemmas.MainEquivalence.Uniformisation.Glueing

/-!
# Bundles that differ by an arc

Two bundles with sections on the disc may be the same up to the sections, which differ by an arc.
Then a loop that carries the arc to an arc makes the same bundle of both.

## Main results

* `ClassicalLanglands.OffPoint.exists_hom_move_move`: the restrictions off the point.
* `ClassicalLanglands.Glueing.exists_hom_of_arc`: the bundles.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open scoped MonObj

namespace ClassicalLanglands.OffPoint

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {C : DiscCover X} {P Q : OffPoint G C}

/-- Points that differ by a loop also do so when another loop moves both. -/
theorem exists_hom_move_move {A B : CommAlgCat.{u} k} {i : Q.algebra ⟶ A} {j : P.algebra ⟶ A}
    (a : A ⟶ B) {c : C.meet.obj (op A) ⟶ G} {e : (Q.push i).move c ⟶ P.push j} (he : e.map = 𝟙 A)
    (h : C.meet.obj (op B) ⟶ G) :
    ∃ r : ((P.push j).push a).move h ⟶
      (((Q.push i).push a).move h).move (h⁻¹ * (C.meet.map a.op ≫ c) * h), r.map = 𝟙 B := by
  let e' : ((Q.push i).push a).move (C.meet.map a.op ≫ c) ⟶ (P.push j).push a :=
    factor (moveHom (toPush (Q.push i) a) (g := c) rfl) (e ≫ toPush (P.push j) a) (𝟙 B)
      ((congrArg (· ≫ a) he).trans ((Category.id_comp a).trans (Category.comp_id a).symm))
  let q : (((Q.push i).push a).move (C.meet.map a.op ≫ c)).move h ⟶ ((P.push j).push a).move h :=
    moveHom e' ((congrArg (· ≫ h) (C.meet.map_id _)).trans (Category.id_comp h))
  exact ⟨factor q (((Q.push i).push a).moveConj _ h) (𝟙 B) (Category.comp_id _).symm, rfl⟩

end ClassicalLanglands.OffPoint

namespace ClassicalLanglands.Glueing

open LanglandsStatement (hopfGroup)
open OffPoint

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {C : DiscCover X} {H : Type u}
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {P Q : OffPoint (hopfGroup k H) C}

/-- A morphism to a point moved by an arc gives one of the bundles. -/
theorem exists_hom_of_move (E : Glueing P) (F : Glueing Q)
    {d : C.disc.obj (op Q.algebra) ⟶ hopfGroup k H} {g : C.meet.obj (op Q.algebra) ⟶ hopfGroup k H}
    (hg : C.toDisc.app (op Q.algebra) ≫ d = g) (r : P ⟶ Q.move g) :
    ∃ m : E.toBun ⟶ F.toBun, m.map = r.map :=
  ⟨E.hom (F.reframe d hg) r, rfl⟩

variable [QuasiCompact X.hom] {A B S T : CommAlgCat.{u} k} {i : Q.algebra ⟶ A}
  {j : P.algebra ⟶ A} {f : Q.algebra ⟶ S} {f' : P.algebra ⟶ T} {a : A ⟶ B} {s : S ⟶ B} {t : T ⟶ B}

/-- **Loops that carry an arc to an arc** make one bundle of two that differ by the arc. -/
theorem exists_hom_of_arc (hs : f ≫ s = i ≫ a) (ht : f' ≫ t = j ≫ a)
    {g : C.meet.obj (op S) ⟶ hopfGroup k H} {g' : C.meet.obj (op T) ⟶ hopfGroup k H}
    {h : C.meet.obj (op B) ⟶ hopfGroup k H} (hg : C.meet.map s.op ≫ g = h)
    (hg' : C.meet.map t.op ≫ g' = h) {c : C.meet.obj (op A) ⟶ hopfGroup k H}
    {e : (Q.push i).move c ⟶ P.push j} (he : e.map = 𝟙 A)
    {d : C.disc.obj (op B) ⟶ hopfGroup k H}
    (hd : C.toDisc.app (op B) ≫ d = h⁻¹ * (C.meet.map a.op ≫ c) * h)
    (E : Glueing ((Q.push f).move g)) (F : Glueing ((P.push f').move g')) :
    ∃ (D : Glueing (((Q.push i).push a).move h)) (m : E.toBun ⟶ D.toBun) (n : F.toBun ⟶ D.toBun),
      m.map = s ∧ n.map = t := by
  obtain ⟨r, hr⟩ := exists_hom_move_move a he h
  obtain ⟨D⟩ := Glueing.nonempty (((Q.push i).push a).move h)
  let m : Q.push f ⟶ (Q.push i).push a :=
    factor (toPush Q f) (toPush Q i ≫ toPush (Q.push i) a) s hs.symm
  let n : P.push f' ⟶ (P.push j).push a :=
    factor (toPush P f') (toPush P j ≫ toPush (P.push j) a) t ht.symm
  obtain ⟨n', hn'⟩ := exists_hom_of_move F D hd (moveHom n hg' ≫ r)
  exact ⟨D, E.hom D (moveHom m hg), n', rfl,
    hn'.trans ((congrArg (t ≫ ·) hr).trans (Category.comp_id t))⟩

end ClassicalLanglands.Glueing
