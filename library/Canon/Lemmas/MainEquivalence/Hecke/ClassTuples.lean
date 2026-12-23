import Canon.Lemmas.MainEquivalence.Hecke.NearPoints
import Canon.Lemmas.MainEquivalence.Hecke.SeveralPoints

/-!
# Modifications at several points are tuples of classes

A modification of a bundle at several framed points whose graphs do not meet has a class in the
affine Grassmannian at each of them.  These classes determine the modification, and every tuple of
classes occurs.  Modifications with the same classes at some of the points are isomorphic off the
others.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main results

* `SatakeTheory.MainEquivalence.exists_mapOver_of_hasClass`: isomorphisms off some of the points.
* `SatakeTheory.MainEquivalence.isPush_iff_hasClass`: inverse images.
* `SatakeTheory.MainEquivalence.exists_hasClass`: every tuple of classes occurs.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral SatakeTheory.OpenWindow
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace SatakeTheory.MainEquivalence

/-- A point over a part of the base that a map of torsors moves to a trivialisation. -/
theorem comp_proj_comp {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y U D E : Over B} {i : U ⟶ Y}
    {d : D ⟶ Y} {j : E ⟶ D} {Q : SchemeTorsor G U} {S : SchemeTorsor G Y} (a : MapOver i Q S)
    {q : TrivialisedTorsor G j} (s : MapOver d q.torsor S) {t : E ⟶ Q.tot}
    (h : q.triv ≫ s.hom = t ≫ a.hom) : (t ≫ Q.proj) ≫ i = j ≫ d := by
  rw [Category.assoc, ← a.isPullback.w, ← Category.assoc, ← h, Category.assoc, s.isPullback.w,
    ← Category.assoc, q.triv_proj]

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H]
  {P : BunPoint X (hopfGroup k H)} {I : Type u} [Fintype I] {A B : CommAlgCat.{u} k}
  {F : I → FramedPoint P} (hF : AreApart fun i => (F i).point)

include hF

/-- **Modifications with the same classes at some of the points** are isomorphic off the others. -/
theorem exists_mapOver_of_hasClass {φ : P.algebra →ₐ[k] A}
    {S S' : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A)}
    (a : MapOver (graphsComplementι (paramTuple (fun i => (F i).point) φ))
      (P.torsor.pullback (offToBase _ φ)) S)
    (a' : MapOver (graphsComplementι (paramTuple (fun i => (F i).point) φ))
      (P.torsor.pullback (offToBase _ φ)) S') {J : Type u} [Fintype J] (j : J → I)
    (h : ∀ i ∉ Set.range j, ∀ c, (F i).HasClass ⟨φ, S, a⟩ c → (F i).HasClass ⟨φ, S', a'⟩ c) :
    let y (l : J) := movedPoint (F (j l)).point φ
    ∃ m : MapOver (graphsComplementι y) (S.pullback (graphsComplementι y)) S',
      ∀ {T : Over (Spec (CommRingCat.of k))} (p : T ⟶ (P.torsor.pullback (offToBase _ φ)).tot)
        (q : T ⟶ (S.pullback (graphsComplementι y)).tot),
        q ≫ S.pullbackFst (graphsComplementι y) = p ≫ a.hom → q ≫ m.hom = p ≫ a'.hom := by
  refine exists_mapOver_of_discs (hF.map (CommAlgCat.ofHom φ)) a a' j fun i hi => ?_
  obtain ⟨c, hc, -⟩ := existsUnique_hasClass F hF ⟨φ, S, a⟩ i
  obtain ⟨t', q', s', ht', hs', hq'⟩ := h i hi c hc
  obtain ⟨t, q, s, ht, hs, hq⟩ := hc
  have htt : t = t' := (P.torsor.isPullback_pullbackFst (offToBase _ φ)).hom_ext
    (ht.trans ht'.symm) (graphsComplement.hom_ext
      ((comp_proj_comp a s hs).trans (comp_proj_comp a' s' hs').symm))
  obtain ⟨e, he⟩ := TrivialisedTorsor.toClass_eq_iff.1
    ((bijective_seriesClass (F i).isAffineOpen (F i).isCoordinate ((F i).isDiscIn φ)).1
      (hq.trans hq'.symm))
  refine ⟨q, s, (MapOver.ofIso e).compOver s' (Category.id_comp _), t, hs, ?_⟩
  rw [htt]
  refine Eq.trans ?_ hs'
  rw [← he, Category.assoc]
  rfl

/-- Modifications with the same parameters and classes are isomorphic. -/
theorem isPush_id_of_hasClass {M M' : Modification A (fun i => (F i).point) P.torsor}
    (h : M.map = M'.map) (hc : ∀ i c, (F i).HasClass M' c → (F i).HasClass M c) :
    M.IsPush (AlgHom.id k A) M' := by
  obtain ⟨φ, S, a⟩ := M
  obtain ⟨φ', S', a'⟩ := M'
  obtain rfl : φ = φ' := h
  let j : PEmpty.{u + 1} → I := PEmpty.elim
  obtain ⟨m, hm⟩ := exists_mapOver_of_hasClass hF a' a j fun i _ => hc i
  let y (l : PEmpty.{u + 1}) : testScheme A ⟶ X := movedPoint (F (j l)).point φ
  have := isIso_graphsComplementι y
  let l := (MapOver.ofPullback S' (graphsComplementι y)).lift (.idMap S' rfl)
    (inv (graphsComplementι y)) (IsIso.inv_hom_id _)
  have hl : l.hom ≫ S'.pullbackFst (graphsComplementι y) = 𝟙 _ := MapOver.lift_hom_fst _ _ _ _
  have e : (offMap (fun i => (F i).point) P.torsor (AlgHom.id_comp φ)).hom = 𝟙 _ :=
    Modification.offMap_id _
  refine ⟨AlgHom.id_comp _, l.compOver m ?_, ?_⟩
  · rw [Modification.whiskerLeft_algHomEquivSpec_id]
    exact IsIso.inv_hom_id _
  · refine ((Category.assoc _ _ _).symm.trans (hm (𝟙 _) (a'.hom ≫ l.hom) ?_)).trans
      (congrArg (· ≫ a.hom) e.symm)
    rw [Category.assoc, Category.id_comp]
    exact (congrArg (a'.hom ≫ ·) hl).trans (Category.comp_id _)

/-- **One modification is the inverse image of another** exactly when the parameters and all classes
correspond. -/
theorem isPush_iff_hasClass (f : A ⟶ B) (M : Modification A (fun i => (F i).point) P.torsor)
    (M' : Modification B (fun i => (F i).point) P.torsor) : M.IsPush f.hom M' ↔
    f.hom.comp M.map = M'.map ∧ ∀ i c, (F i).HasClass M c →
      (F i).HasClass M' ((torsorGrassmannian (hopfGroup k H)).map f c) := by
  refine ⟨fun h => ⟨h.1, fun i c hc => hc.map h⟩, fun ⟨h, hc⟩ => ?_⟩
  have h₁ : M.IsPush f.hom (M.push f.hom) := M.isPush_push f.hom
  refine h₁.comp (isPush_id_of_hasClass hF (M := M.push f.hom) h fun i c' hc' => ?_)
  obtain ⟨c, hi, -⟩ := existsUnique_hasClass F hF M i
  rw [(existsUnique_hasClass F hF M' i).unique hc' (hc i c hi)]
  exact hi.map h₁

/-- **Every family of classes occurs.** -/
theorem exists_hasClass (φ : P.algebra →ₐ[k] A)
    (c : I → (torsorGrassmannian (hopfGroup k H)).obj A) :
    ∃ M : Modification A (fun i => (F i).point) P.torsor,
      M.map = φ ∧ ∀ i, (F i).HasClass M (c i) := by
  classical
  suffices key : ∀ T : Finset I, ∃ (S : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A))
      (a : MapOver (graphsComplementι (paramTuple (fun i => (F i).point) φ))
        (P.torsor.pullback (offToBase _ φ)) S),
      ∀ i ∈ T, (F i).HasClass ⟨φ, S, a⟩ (c i) by
    obtain ⟨S, a, h⟩ := key Finset.univ
    exact ⟨⟨φ, S, a⟩, rfl, fun i => h i (Finset.mem_univ i)⟩
  intro T
  induction T using Finset.induction with
  | empty =>
    exact ⟨P.torsor.pullback (X ◁ algHomEquivSpec φ), (MapOver.ofPullback P.torsor _).lift
      (.ofPullback P.torsor _) _ rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert i T hi ih =>
    obtain ⟨S, a, h⟩ := ih
    obtain ⟨-, ⟨t, q, s, ht, hs, -⟩, -⟩ := existsUnique_hasClass F hF ⟨φ, S, a⟩ i
    obtain ⟨c', hc'⟩ := (bijective_seriesClass (F i).isAffineOpen (F i).isCoordinate
      ((F i).isDiscIn φ)).2 (c i)
    obtain ⟨S', a', ⟨q', s', hs', rfl⟩, h'⟩ := exists_changed_at (hF.map (CommAlgCat.ofHom φ)) a i
      (comp_proj_comp a s hs) c'
    refine ⟨S', a', fun l hl => ?_⟩
    by_cases e : l = i
    · subst e
      exact ⟨t, q', s', ht, hs', hc'⟩
    · obtain ⟨t₁, q₁, s₁, ht₁, hs₁, hq₁⟩ := h l ((Finset.mem_insert.1 hl).resolve_left e)
      obtain ⟨s₂, hs₂⟩ := h' l e q₁ s₁ t₁ hs₁
      exact ⟨t₁, q₁, s₂, ht₁, hs₂, hq₁⟩

end SatakeTheory.MainEquivalence

end
