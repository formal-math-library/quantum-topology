import Canon.MainEquivalence.InducedGlueing

/-!
# Induced bundles of changed bundles

A loop changes a bundle with a section on a disc. A homomorphism `π` of groups sends it to the
induced bundle changed by the image of the loop. So the bundle that this image makes of an induced
bundle maps to the induced bundles of all bundles that the loop makes.

## Main results

* `ClassicalLanglands.OffPoint.exists_hom_induce`: the maps off the disc.
* `ClassicalLanglands.Glueing.exists_hom_inducedFunctor`: the maps of the bundles.
-/

noncomputable section

universe u v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor LanglandsTheory.BunPicard LanglandsStatement
open scoped MonObj

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

namespace OffPoint

variable {J : Type v} [Category.{w} J] {Φ : J ⥤ CommAlgCat.{u} k} {C : DiscFamily Φ X}
  {G G' : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj G']

/-- A move of the points does not change the map of algebras. -/
theorem exists_moveHom {P Q : OffPoint G C} (m : P ⟶ Q) {g : C.meet.obj (op P.algebra) ⟶ G}
    {h : C.meet.obj (op Q.algebra) ⟶ G} (w : C.meet.map m.map.op ≫ g = h) :
    ∃ n : P.move g ⟶ Q.move h, n.map = m.map :=
  ⟨moveHom m w, rfl⟩

/-- Moving twice is moving by the product. -/
theorem exists_moveMul (P : OffPoint G C) (g h : C.meet.obj (op P.algebra) ⟶ G) :
    ∃ n : (P.move g).move h ⟶ P.move (g * h), n.map = 𝟙 P.algebra := by
  refine ⟨⟨𝟙 P.algebra, .idMap P.torsor (by simp), ?_⟩, rfl⟩
  show (lift P.point (g * h) ≫ P.torsor.act) ≫ 𝟙 _ =
    C.meet.map (𝟙 P.algebra).op ≫ lift (lift P.point g ≫ P.torsor.act) h ≫ P.torsor.act
  rw [op_id, C.meet.map_id, Category.id_comp, Category.comp_id]
  exact P.torsor.action.act_mul _ _ _

/-- A morphism factors through one over a factor of the map of algebras. -/
theorem exists_factor {P Q R : OffPoint G C} (m : P ⟶ Q) (n : P ⟶ R) {f : Q.algebra ⟶ R.algebra}
    (h : n.map = m.map ≫ f) : ∃ p : Q ⟶ R, p.map = f :=
  ⟨factor m n f h, rfl⟩

variable (π : G ⟶ G') [IsMonHom π] [IsAffineHom G'.hom] [Flat G'.hom]
  [LocallyOfFinitePresentation G'.hom]

/-- The map of the induced torsors after moves of the points. -/
theorem exists_induce_move {P Q : OffPoint G C} (m : P ⟶ Q) (g : C.meet.obj (op P.algebra) ⟶ G) :
    ∃ n : (P.induce π).move (g ≫ π) ⟶ (Q.move (C.meet.map m.map.op ≫ g)).induce π,
      n.map = m.map := by
  refine ⟨⟨m.map, inducedMapOver π m.torsor, ?_⟩, rfl⟩
  show ((lift Q.point (C.meet.map m.map.op ≫ g) ≫ Q.torsor.act) ≫ toInducedAlong π Q.torsor) ≫
    (inducedMapOver π m.torsor).hom = C.meet.map m.map.op ≫
      lift (P.point ≫ toInducedAlong π P.torsor) (g ≫ π) ≫ (inducedAlong π P.torsor).act
  rw [Category.assoc, toInducedAlong_inducedMapOver, Category.assoc, reassoc_of% m.torsor.act_hom,
    comp_lift_assoc, lift_fst_assoc, lift_snd, m.point, act_toInducedAlong, comp_lift_assoc,
    comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc, Category.assoc]

/-- **The change of an induced torsor by the image of a loop**, up to a loop on the disc, maps to
the induced torsor of the change by the loop. -/
theorem exists_hom_induce {P Q : OffPoint G C} {W V : OffPoint G' C} (n : W ⟶ P.induce π)
    {g₀ : C.meet.obj (op W.algebra) ⟶ G'} (m : W.move g₀ ⟶ V)
    {d : C.disc.obj (op W.algebra) ⟶ G'} {g : C.meet.obj (op P.algebra) ⟶ G}
    (hg : C.meet.map n.map.op ≫ (g₀ * (C.toDisc.app (op W.algebra) ≫ d)) = g ≫ π)
    (q : P ⟶ Q) {f : V.algebra ⟶ Q.algebra} (hf : n.map ≫ q.map = m.map ≫ f) :
    ∃ p : V.move (C.toDisc.app (op V.algebra) ≫ C.disc.map m.map.op ≫ d) ⟶
      (Q.move (C.meet.map q.map.op ≫ g)).induce π, p.map = f := by
  obtain ⟨n₁, h₁⟩ := exists_moveHom m (C.toDisc.naturality_assoc m.map.op d)
  obtain ⟨n₂, h₂⟩ := exists_moveHom n hg
  obtain ⟨n₃, h₃⟩ := exists_induce_move π q g
  obtain ⟨n₀, h₀⟩ := W.exists_moveMul g₀ (C.toDisc.app (op W.algebra) ≫ d)
  refine exists_factor n₁ (n₀ ≫ n₂ ≫ n₃) ?_
  rw [comp_map, comp_map, h₀, h₁, h₂, h₃]
  exact (Category.id_comp _).trans hf

end OffPoint

namespace Glueing

variable {C : DiscCover X} {H L : Type u} [CommRing H] [HopfAlgebra k H] [CommRing L]
  [HopfAlgebra k L]

/-- The restriction of a glued bundle. -/
theorem exists_ofFrame_hom {P : OffPoint (hopfGroup k H) C} (F : Glueing P) :
    ∃ n : OffPoint.ofFrame F.toBun F.frame F.frame_proj ⟶ P, n.map = 𝟙 _ :=
  ⟨(Glueing.ofFrame F.toBun F.frame F.frame_proj).restrictHom F (𝟙 _)
    ((Category.comp_id _).trans ((congrArg (· ≫ F.frame) (C.disc.map_id _)).trans
      (Category.id_comp _)).symm), rfl⟩

/-- A map of torsors with points, the first one after a change of the section, is one of the
bundles. -/
theorem exists_hom_map [Algebra.FiniteType k L] {Q V : OffPoint (hopfGroup k L) C} (F : Glueing V)
    (E : Glueing Q) {d : C.disc.obj (op V.algebra) ⟶ hopfGroup k L} {f : V.algebra ⟶ Q.algebra}
    (h : ∃ p : V.move (C.toDisc.app (op V.algebra) ≫ d) ⟶ Q, p.map = f) :
    ∃ t : F.toBun ⟶ E.toBun, t.map = f := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨(F.reframe d rfl).hom E p, rfl⟩

/-- **The bundle that the image of a loop makes of an induced bundle** maps to the induced bundles
of those that the loop makes. -/
theorem exists_hom_inducedFunctor [Algebra.FiniteType k L] (π : hopfGroup k H ⟶ hopfGroup k L)
    [IsMonHom π] [IsAffineHom (hopfGroup k L).hom] [Flat (hopfGroup k L).hom]
    [LocallyOfFinitePresentation (hopfGroup k L).hom] {P : OffPoint (hopfGroup k H) C}
    (F : Glueing (P.induce π)) {g₀ : C.meet.obj (op P.algebra) ⟶ hopfGroup k L}
    {V : OffPoint (hopfGroup k L) C} (D : Glueing V) {i : P.algebra ⟶ V.algebra}
    (h : ∃ m : (OffPoint.ofFrame F.toBun F.frame F.frame_proj).move g₀ ⟶ V, m.map = i)
    {d : C.disc.obj (op P.algebra) ⟶ hopfGroup k L} {g : C.meet.obj (op P.algebra) ⟶ hopfGroup k H}
    (hg : g₀ * (C.toDisc.app (op P.algebra) ≫ d) = g ≫ π) {B : CommAlgCat.{u} k}
    {f : P.algebra ⟶ B} {f' : V.algebra ⟶ B} (hf : i ≫ f' = f)
    {g' : C.meet.obj (op B) ⟶ hopfGroup k H} (hg' : C.meet.map f.op ≫ g = g')
    (E : Glueing ((P.push f).move g')) :
    ∃ t : D.toBun ⟶ (inducedFunctor X π).obj E.toBun, t.map = f' := by
  subst hg'
  obtain ⟨m, rfl⟩ := h
  obtain ⟨n, hn⟩ := F.exists_ofFrame_hom
  refine D.exists_hom_map (E.induce π) (OffPoint.exists_hom_induce π n m (d := d) (g := g) ?_
    (P.toPush f) ?_)
  · rw [hn]
    exact ((congrArg (· ≫ _) (C.meet.map_id _)).trans (Category.id_comp _)).trans hg
  · rw [hn]
    exact (Category.id_comp _).trans hf.symm

end Glueing

end ClassicalLanglands

end
