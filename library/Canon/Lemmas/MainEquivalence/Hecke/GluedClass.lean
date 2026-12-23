import Canon.ClassicalLanglands.AffineGrassmannian
import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.LanglandsStatement.Hecke.PartialGlue
import Canon.Lemmas.MainEquivalence.Uniformisation.TorsorPoints

/-!
# Torsors glued from an open part and a class on a disc

Let a scheme be covered by an open part and a disc.  A torsor on the whole whose restriction to the
open part has a point over the common part gives a torsor on the disc with a trivialisation there.
Together with the restriction to the open part its class determines the torsor, and every class
occurs.

## Main definitions and results

* `AlgebraicGeometry.TrivialisedTorsor.ofPart`: the restriction of a torsor with a point.
* `AlgebraicGeometry.TrivialisedTorsor.exists_section_of_toClass_eq`: classes with a section.
* `AlgebraicGeometry.TrivialisedTorsor.exists_mapOver_of_toClass_eq`: the class determines it.
* `AlgebraicGeometry.TrivialisedTorsor.exists_toClass_ofPart_eq`: every class occurs.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open BeilinsonDrinfeldGrassmannian LanglandsStatement
open scoped MonObj

namespace AlgebraicGeometry.TrivialisedTorsor

open SchemeTorsor (MapOver)

section Part

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' D D' U U' : Over B}

/-- The restriction of a torsor with a point over a part of the smaller base. -/
abbrev ofPart (S : SchemeTorsor G Y) (i : D ⟶ Y) (j : U ⟶ D) (t : U ⟶ S.tot)
    (ht : t ≫ S.proj = j ≫ i) : TrivialisedTorsor G j where
  torsor := S.pullback i
  triv := (S.isPullback_pullbackFst i).lift t j ht
  triv_proj := IsPullback.lift_snd _ _ _ _

/-- Restrictions with points are natural in the torsor. -/
theorem toClass_ofPart {S : SchemeTorsor G Y} {S' : SchemeTorsor G Y'} {f : Y' ⟶ Y}
    (m : MapOver f S' S) {i : D ⟶ Y} {i' : D' ⟶ Y'} {j : U ⟶ D} {j' : U' ⟶ D'} {d : D' ⟶ D}
    {v : U' ⟶ U} (w : d ≫ i = i' ≫ f) (wv : v ≫ j = j' ≫ d) {t : U ⟶ S.tot} {t' : U' ⟶ S'.tot}
    (ht : t ≫ S.proj = j ≫ i) (ht' : t' ≫ S'.proj = j' ≫ i') (h : t' ≫ m.hom = v ≫ t) :
    (ofPart S' i' j' t' ht').toClass = (ofPart S i j t ht).toClass.pullback d v wv := by
  let r := m.restrict d w
  have hr : r.hom ≫ S.pullbackFst i = S'.pullbackFst i' ≫ m.hom := MapOver.restrict_hom_fst _ _ _
  refine toClass_eq_pullback _ r.hom r.isPullback r.act_hom
    ((S.isPullback_pullbackFst i).hom_ext ?_ ?_)
  · rw [Category.assoc, hr, Category.assoc]
    refine ((S'.isPullback_pullbackFst i').lift_fst_assoc _ _ _ _).trans (h.trans ?_)
    exact congrArg (v ≫ ·) ((S.isPullback_pullbackFst i).lift_fst _ _ _).symm
  · rw [Category.assoc, r.isPullback.w, Category.assoc]
    refine ((S'.isPullback_pullbackFst i').lift_snd_assoc _ _ _ _).trans (wv.symm.trans ?_)
    exact congrArg (v ≫ ·) ((S.isPullback_pullbackFst i).lift_snd _ _ _).symm

/-- A torsor with the class of a point of the group has a section that the point moves to the
trivialisation. -/
theorem exists_section_of_toClass_eq [Flat G.hom] [LocallyOfFinitePresentation G.hom] {j : U ⟶ Y}
    {a : TrivialisedTorsor G j} {c : U ⟶ G} (h : a.toClass = (ofSection j c).toClass) :
    ∃ s : Y ⟶ a.torsor.tot, s ≫ a.torsor.proj = 𝟙 Y ∧ lift (j ≫ s) c ≫ a.torsor.act = a.triv := by
  obtain ⟨e, he⟩ := toClass_eq_iff.1 h.symm
  let q : MapOver (𝟙 Y) (SchemeTorsor.trivial G Y) a.torsor := .ofIso e
  let s : Y ⟶ a.torsor.tot := lift (𝟙 Y) 1 ≫ q.hom
  have hs : s ≫ a.torsor.proj = 𝟙 Y := (Category.assoc _ _ _).trans
    ((congrArg (lift (𝟙 Y) 1 ≫ ·) q.isPullback.w).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ 𝟙 Y) (lift_fst _ _)).trans (Category.id_comp _))))
  have hq : q.hom = lift (fst Y G ≫ s) (snd Y G) ≫ a.torsor.act :=
    a.torsor.eq_of_unit_comp_eq (m := q) (m' := a.torsor.ofPoint s hs)
      (a.torsor.unit_ofPoint s hs).symm
  refine ⟨s, hs, Eq.trans ?_ ((congrArg (lift j c ≫ ·) hq.symm).trans he)⟩
  have h' : lift j c ≫ lift (fst Y G ≫ s) (snd Y G) ≫ a.torsor.act =
      lift (j ≫ s) c ≫ a.torsor.act := by
    rw [comp_lift_assoc, lift_fst_assoc, lift_snd]
  exact h'.symm

end Part

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H]
  {Y U D E : Over (Spec (CommRingCat.of k))} {j : U ⟶ Y} {i : D ⟶ Y} {u : E ⟶ U} {w : E ⟶ D}
  (h : HasGlueCharts j i) (hE : IsPullback u w j i) {P : SchemeTorsor (hopfGroup k H) U}
  {t : E ⟶ P.tot} (ht : t ≫ P.proj = u)

omit [Algebra.FinitePresentation k H] in
/-- A point over the common part, moved to a torsor on the whole, lies over the disc. -/
theorem comp_hom_proj (hE : u ≫ j = w ≫ i) (ht : t ≫ P.proj = u)
    {S : SchemeTorsor (hopfGroup k H) Y} (a : MapOver j P S) : (t ≫ a.hom) ≫ S.proj = w ≫ i := by
  rw [Category.assoc, a.isPullback.w, ← hE, ← ht, Category.assoc]

/-- The map of the trivial torsor given by a point, followed by a map of torsors. -/
theorem unit_comp_ofPoint {Y' Z Z' : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ Z} {g : Z ⟶ Z'}
    {Q : SchemeTorsor (hopfGroup k H) Z} {S : SchemeTorsor (hopfGroup k H) Z'} {r : Y' ⟶ Q.tot}
    (hr : r ≫ Q.proj = f) (m : MapOver g Q S) :
    lift (𝟙 Y') 1 ≫ ((Q.ofPoint r hr).comp m).hom = r ≫ m.hom :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m.hom) (Q.unit_ofPoint r hr))

include h in
/-- **Torsors with one restriction to the open part and one class on the disc agree.** -/
theorem exists_mapOver_of_toClass_eq {S S' : SchemeTorsor (hopfGroup k H) Y} (a : MapOver j P S)
    (a' : MapOver j P S')
    (hc : (ofPart S i w (t ≫ a.hom) (comp_hom_proj hE.w ht a)).toClass =
      (ofPart S' i w (t ≫ a'.hom) (comp_hom_proj hE.w ht a')).toClass) :
    ∃ m : MapOver (𝟙 Y) S' S, a'.hom ≫ m.hom = a.hom := by
  obtain ⟨e, he⟩ := toClass_eq_iff.1 hc
  let q := ofPart S i w (t ≫ a.hom) (comp_hom_proj hE.w ht a)
  let q' := ofPart S' i w (t ≫ a'.hom) (comp_hom_proj hE.w ht a')
  have hq : q.triv ≫ S.pullbackFst i = t ≫ a.hom := IsPullback.lift_fst _ _ _ _
  have hq' : q'.triv ≫ S'.pullbackFst i = t ≫ a'.hom := IsPullback.lift_fst _ _ _ _
  have he' : q'.triv ≫ e.inv.hom = q.triv := by
    rw [← he, Category.assoc, ← SchemeTorsor.comp_hom, e.hom_inv_id, SchemeTorsor.id_hom,
      Category.comp_id]
  obtain ⟨m, hm, -⟩ := h.exists_mapOver hE (P.ofPoint t ht)
    ((S'.pullback i).ofPoint q'.triv q'.triv_proj) a' (.ofPullback S' i)
    (S'.eq_of_unit_comp_eq (m := (P.ofPoint t ht).comp a')
      (m' := ((S'.pullback i).ofPoint q'.triv q'.triv_proj).comp (.ofPullback S' i))
      ((unit_comp_ofPoint ht a').trans
        (hq'.symm.trans (unit_comp_ofPoint q'.triv_proj (.ofPullback S' i)).symm)))
    (f := 𝟙 Y) (Category.comp_id _) (Category.comp_id _) a
    ((MapOver.ofIso e.symm).compOver (.ofPullback S i) (Category.id_comp _))
    (S.eq_of_unit_comp_eq (m := (P.ofPoint t ht).comp a)
      (m' := ((S'.pullback i).ofPoint q'.triv q'.triv_proj).comp ((MapOver.ofIso e.symm).compOver
        (.ofPullback S i) (Category.id_comp _))) ((unit_comp_ofPoint ht a).trans
          (hq.symm.trans (Eq.trans (by rw [← he', Category.assoc]; rfl)
            (unit_comp_ofPoint q'.triv_proj ((MapOver.ofIso e.symm).compOver
              (.ofPullback S i) (Category.id_comp _))).symm))))
  exact ⟨m, hm⟩

include h in
/-- **Every class on the disc occurs.** -/
theorem exists_toClass_ofPart_eq [CompactSpace Y.left]
    (c : TrivialisedTorsor.Class (hopfGroup k H) w) :
    ∃ (S : SchemeTorsor (hopfGroup k H) Y) (a : MapOver j P S),
      (ofPart S i w (t ≫ a.hom) (comp_hom_proj hE.w ht a)).toClass = c := by
  obtain ⟨q, rfl⟩ := exists_toClass_eq c
  obtain ⟨N, a, b, hab⟩ := h.canGlue (H := H) hE (P.ofPoint t ht)
    (q.torsor.ofPoint q.triv q.triv_proj)
  let l := (MapOver.ofPullback N i).lift b (𝟙 D) (Category.id_comp _)
  have hl : l.hom ≫ N.pullbackFst i = b.hom := MapOver.lift_hom_fst _ _ _ _
  have hb : t ≫ a.hom = q.triv ≫ b.hom := (unit_comp_ofPoint ht a).symm.trans
    ((congrArg (lift (𝟙 E) 1 ≫ ·) hab).trans (unit_comp_ofPoint q.triv_proj b))
  refine ⟨N, a, (toClass_eq_iff.2 ⟨l.toIso rfl, (N.isPullback_pullbackFst i).hom_ext ?_ ?_⟩).symm⟩
  · rw [MapOver.toIso_hom_hom, Category.assoc, hl, ← hb]
    exact (IsPullback.lift_fst _ _ _ _).symm
  · rw [MapOver.toIso_hom_hom, Category.assoc, l.isPullback.w, Category.comp_id, q.triv_proj]
    exact (IsPullback.lift_snd _ _ _ _).symm

end AlgebraicGeometry.TrivialisedTorsor

end
