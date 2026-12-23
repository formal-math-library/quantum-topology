import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.LanglandsSpectral.HK.Segal.Density
import Canon.Lemmas.MainEquivalence.Uniformisation.OffPoint
import Canon.Lemmas.MainEquivalence.Uniformisation.TorsorPoints

/-!
# Bundles glued from an open part and a disc

A torsor on the open part of a covering with a point over the intersection with the disc extends to
a bundle with a section on the disc. Maps of the torsors off the point are the same as maps of the
bundles that respect the sections. So a loop changes a bundle with a section on the disc into
another one: it is glued from the same torsor with the moved point.

## Main definitions and results

* `ClassicalLanglands.Glueing`: the bundles with a section glued from a torsor with a point.
* `ClassicalLanglands.Glueing.nonempty`: they exist.
* `ClassicalLanglands.Glueing.hom`: the maps of the bundles.
* `ClassicalLanglands.Glueing.restrictHom`: all maps that respect the sections come so.
* `ClassicalLanglands.Glueing.reframe`, `ClassicalLanglands.Glueing.exists_reframe`: the change of
  the section.
-/

noncomputable section

universe u v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor BeilinsonDrinfeldGrassmannian
open scoped MonObj

namespace ClassicalLanglands

variable {k : Type u} [Field k] {J : Type v} [Category.{w} J] {Φ : J ⥤ CommAlgCat.{u} k}
  {X : Over (Spec (CommRingCat.of k))} {C : DiscFamily Φ X}
  {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A bundle with a section on the disc whose restriction off the point is a given torsor. -/
structure Glueing (P : OffPoint (LanglandsStatement.hopfGroup k H) C) where
  /-- The bundle. -/
  torsor : SchemeTorsor (LanglandsStatement.hopfGroup k H)
    (X ⊗ (algSpec (.of k)).obj (op (Φ.obj P.algebra)))
  /-- The identification off the point. -/
  off : MapOver (C.offMap.app (op P.algebra)) P.torsor torsor
  /-- The section on the disc. -/
  frame : C.disc.obj (op P.algebra) ⟶ torsor.tot
  frame_proj : frame ≫ torsor.proj = C.discMap.app (op P.algebra)
  comm : P.point ≫ off.hom = C.toDisc.app (op P.algebra) ≫ frame

/-- The trivial torsor on the intersection maps to that on the disc. -/
def meetToDisc (G : Over (Spec (CommRingCat.of k))) [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] (C : DiscFamily Φ X) (B : Jᵒᵖ) :
    MapOver (C.toDisc.app B) (SchemeTorsor.trivial G (C.meet.obj B))
      (SchemeTorsor.trivial G (C.disc.obj B)) :=
  (SchemeTorsor.trivial G (C.disc.obj B)).ofPoint (C.toDisc.app B ≫ lift (𝟙 _) 1)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans (Category.comp_id _)))

/-- The pieces of a bundle with a section on the disc agree. -/
theorem comm_ofPoint {B : Jᵒᵖ} {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    [Flat G.hom] [LocallyOfFinitePresentation G.hom] {Y : Over (Spec (CommRingCat.of k))}
    {T : SchemeTorsor G (C.off.obj B)} {r : C.meet.obj B ⟶ T.tot}
    (hr : r ≫ T.proj = C.toOff.app B) {N : SchemeTorsor G Y} {a : C.off.obj B ⟶ Y}
    (b : MapOver a T N) {s : C.disc.obj B ⟶ N.tot} {d : C.disc.obj B ⟶ Y} (hs : s ≫ N.proj = d)
    (h : r ≫ b.hom = C.toDisc.app B ≫ s) :
    (T.ofPoint r hr).hom ≫ b.hom = (meetToDisc G C B).hom ≫ (N.ofPoint s hs).hom := by
  refine N.eq_of_unit_comp_eq (m := (T.ofPoint r hr).comp b)
    (m' := (meetToDisc G C B).comp (N.ofPoint s hs)) ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ b.hom) (T.unit_ofPoint r hr))).trans
    (h.trans (Eq.symm ?_))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (N.ofPoint s hs).hom)
    (SchemeTorsor.unit_ofPoint _ _ _)).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (N.unit_ofPoint s hs))

namespace Glueing

variable {P Q R : OffPoint (LanglandsStatement.hopfGroup k H) C}

instance : Flat (LanglandsStatement.hopfGroup k H).hom :=
  (HasRingHomProperty.Spec_iff (P := @Flat)).2 (RingHom.flat_algebraMap_iff.2 Module.Flat.of_free)

instance [Algebra.FiniteType k H] :
    LocallyOfFinitePresentation (LanglandsStatement.hopfGroup k H).hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
    (RingHom.finitePresentation_algebraMap.2 (Algebra.FinitePresentation.of_finiteType.1 ‹_›))

/-- The point of the stack of bundles. -/
abbrev toBun (E : Glueing P) : BunPoint X (LanglandsStatement.hopfGroup k H) :=
  ⟨Φ.obj P.algebra, E.torsor⟩

variable [Algebra.FiniteType k H]

/-- **Every torsor off the point with a point near it extends to a bundle with a section.** -/
theorem nonempty [QuasiCompact X.hom] (P : OffPoint (LanglandsStatement.hopfGroup k H) C) :
    Nonempty (Glueing P) := by
  let B := op P.algebra
  have : CompactSpace ((Φ.op ⋙ algSpec (.of k) ⋙ tensorLeft X).obj B).left := by
    have : CompactSpace ((algSpec (.of k)).obj (op (Φ.obj P.algebra))).left :=
      inferInstanceAs (CompactSpace (Spec (.of (Φ.obj P.algebra))))
    exact QuasiCompact.compactSpace_of_compactSpace
      (pullback.snd X.hom ((algSpec (.of k)).obj (op (Φ.obj P.algebra))).hom)
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 ‹_›
  obtain ⟨N, a, b, hab⟩ := (C.hasGlueCharts B).canGlue (H := H) (C.isPullback B)
    (P.torsor.ofPoint P.point P.point_proj) (meetToDisc _ C B)
  refine ⟨⟨N, a, lift (𝟙 _) 1 ≫ b.hom, ?_, ?_⟩⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (lift (𝟙 _) 1 ≫ ·) b.isPullback.w).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ C.discMap.app B)
      (lift_fst _ _)).trans (Category.id_comp _))
  · refine (congrArg (· ≫ a.hom) (P.torsor.unit_ofPoint P.point P.point_proj)).symm.trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (lift (𝟙 _) 1 ≫ ·) hab).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ b.hom) (SchemeTorsor.unit_ofPoint _ _ _)).trans (Category.assoc _ _ _)

variable (E : Glueing P) (F : Glueing Q) (D : Glueing R) (m : P ⟶ Q) (n : Q ⟶ R)

/-- A map off the point extends to the bundles. -/
theorem exists_mapOver :
    ∃ T : MapOver (X ◁ (algSpec (.of k)).map (Φ.map m.map).op) F.torsor E.torsor,
      F.off.hom ≫ T.hom = m.torsor.hom ≫ E.off.hom ∧
        F.frame ≫ T.hom = C.disc.map m.map.op ≫ E.frame := by
  let B := op Q.algebra
  have hU := C.offMap.naturality m.map.op
  have hD := C.discMap.naturality m.map.op
  obtain ⟨T, hT, hT'⟩ := (C.hasGlueCharts B).exists_mapOver (C.isPullback B)
    (Q.torsor.ofPoint Q.point Q.point_proj) (meetToDisc _ C B) F.off
    (F.torsor.ofPoint F.frame F.frame_proj) (comm_ofPoint Q.point_proj F.off F.frame_proj F.comm)
    (f := X ◁ (algSpec (.of k)).map (Φ.map m.map).op) hU.symm hD.symm
    (m.torsor.comp E.off) (E.torsor.ofPoint (C.disc.map m.map.op ≫ E.frame)
      (by rw [Category.assoc, E.frame_proj])) (comm_ofPoint Q.point_proj (m.torsor.comp E.off) _ (by
        show Q.point ≫ m.torsor.hom ≫ E.off.hom = _
        rw [reassoc_of% m.point, E.comm, reassoc_of% C.toDisc.naturality m.map.op]))
  refine ⟨T, hT, ?_⟩
  refine (congrArg (· ≫ T.hom) (F.torsor.unit_ofPoint F.frame F.frame_proj)).symm.trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (lift (𝟙 _) 1 ≫ ·) hT').trans ?_)
  exact SchemeTorsor.unit_ofPoint _ _ _

/-- The map of the bundles. -/
def hom : E.toBun ⟶ F.toBun :=
  BunPoint.Hom.mk (Φ.map m.map) (E.exists_mapOver F m).choose

theorem off_hom : F.off.hom ≫ (E.hom F m).torsor.hom = m.torsor.hom ≫ E.off.hom :=
  (E.exists_mapOver F m).choose_spec.1

theorem frame_hom : F.frame ≫ (E.hom F m).torsor.hom = C.disc.map m.map.op ≫ E.frame :=
  (E.exists_mapOver F m).choose_spec.2

variable {E F m} in
/-- A map of the bundles is determined off the point. -/
theorem eq_hom {t : E.toBun ⟶ F.toBun} (h : t.map = Φ.map m.map)
    (h' : F.off.hom ≫ t.torsor.hom = m.torsor.hom ≫ E.off.hom) : t = E.hom F m := by
  obtain ⟨f, t⟩ := t
  obtain rfl : f = Φ.map m.map := h
  exact BunPoint.Hom.ext rfl (congrArg MapOver.hom (LanglandsSpectral.mapOver_eq_of_hasGlueCharts
    (C.hasGlueCharts (op Q.algebra)) F.off (h'.trans (E.off_hom F m).symm)))

theorem hom_comp : E.hom F m ≫ F.hom D n = E.hom D (m ≫ n) := by
  refine eq_hom (Φ.map_comp _ _).symm ?_
  show D.off.hom ≫ (F.hom D n).torsor.hom ≫ (E.hom F m).torsor.hom =
    (n.torsor.hom ≫ m.torsor.hom) ≫ E.off.hom
  rw [reassoc_of% F.off_hom D n, E.off_hom F m, Category.assoc]

theorem hom_id : E.hom E (𝟙 P) = 𝟙 E.toBun :=
  (eq_hom (Φ.map_id _).symm ((Category.comp_id _).trans (Category.id_comp _).symm)).symm

variable {m} in
/-- Maps off the point are determined by those of the bundles. -/
theorem hom_injective [Φ.Faithful] {m' : P ⟶ Q} (h : E.hom F m = E.hom F m') : m = m' := by
  have h0 : m.map = m'.map := Φ.map_injective (congrArg BunPoint.Hom.map h)
  refine OffPoint.Hom.ext h0 (E.off.isPullback.hom_ext ?_ ?_)
  · rw [← E.off_hom F m, h, E.off_hom F m']
  · rw [m.torsor.isPullback.w, m'.torsor.isPullback.w, h0]

/-- The bundle with another section on the disc. -/
@[simps]
def reframe (d : C.disc.obj (op P.algebra) ⟶ LanglandsStatement.hopfGroup k H)
    {g : C.meet.obj (op P.algebra) ⟶ LanglandsStatement.hopfGroup k H}
    (hg : C.toDisc.app (op P.algebra) ≫ d = g) : Glueing (P.move g) where
  torsor := E.torsor
  off := E.off
  frame := lift E.frame d ≫ E.torsor.act
  frame_proj := by rw [Category.assoc, E.torsor.act_proj, lift_fst_assoc, E.frame_proj]
  comm := by
    show (lift P.point g ≫ P.torsor.act) ≫ E.off.hom = _
    rw [← hg, Category.assoc, E.off.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, E.comm,
      comp_lift_assoc]

end Glueing

namespace Glueing

variable {C : DiscCover X}
  {P Q : OffPoint (LanglandsStatement.hopfGroup k H) C} (E : Glueing P) (F : Glueing Q)
  [Algebra.FiniteType k H]

section Restrict

variable (t : E.toBun ⟶ F.toBun) (h : F.frame ≫ t.torsor.hom = C.disc.map t.map.op ≫ E.frame)

/-- The restriction of a map of the bundles, as a map of torsors. -/
def restrictMap : MapOver (C.off.map t.map.op) Q.torsor P.torsor :=
  E.off.lift (F.off.comp t.torsor) (C.off.map t.map.op) (C.offMap.naturality t.map.op)

omit [Algebra.FiniteType k H] in
theorem restrictMap_hom : (E.restrictMap F t).hom ≫ E.off.hom = F.off.hom ≫ t.torsor.hom :=
  MapOver.lift_hom_fst _ _ _ _

/-- A map of the bundles that respects the sections comes from one off the point. -/
def restrictHom : P ⟶ Q where
  map := t.map
  torsor := E.restrictMap F t
  point := by
    refine E.off.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, restrictMap_hom, reassoc_of% F.comm, h, Category.assoc, E.comm,
        reassoc_of% C.toDisc.naturality t.map.op]
    · rw [Category.assoc, (E.restrictMap F t).isPullback.w, reassoc_of% Q.point_proj,
        Category.assoc, P.point_proj]
      exact (C.toOff.naturality t.map.op).symm

@[simp]
theorem hom_restrictHom : E.hom F (E.restrictHom F t h) = t :=
  (eq_hom rfl (E.restrictMap_hom F t).symm).symm

end Restrict

section Reframe

variable {Q' : OffPoint (LanglandsStatement.hopfGroup k H) C} (F : Glueing Q) (F' : Glueing Q')
  (E : Glueing P)

open OffPoint

/-- Two bundles with sections on the disc that map to a third one respecting the sections differ,
along a map of the bundles, by a loop on the disc that is trivial there. -/
theorem exists_reframe {t : F.toBun ⟶ F'.toBun} {n : Q ⟶ P} {n' : Q' ⟶ P}
    (h : t ≫ F'.hom E n' = F.hom E n) :
    ∃ (d : C.disc.obj (op Q'.algebra) ⟶ LanglandsStatement.hopfGroup k H)
      (w : C.disc.map n'.map.op ≫ d = 1)
      (m : Q ⟶ Q'.move (C.toDisc.app (op Q'.algebra) ≫ d)), m.map = t.map ∧
        m ≫ moveTo n' (by
          rw [reassoc_of% C.toDisc.naturality n'.map.op, w, MonObj.comp_one]) = n := by
  have hs : (C.disc.map t.map.op ≫ F.frame) ≫ F.torsor.proj =
      C.discMap.app (op Q'.algebra) ≫ X ◁ (algSpec (.of k)).map t.map.op := by
    rw [Category.assoc, F.frame_proj]
    exact C.discMap.naturality t.map.op
  let s := t.torsor.isPullback.lift _ _ hs
  have hst : s ≫ t.torsor.hom = C.disc.map t.map.op ≫ F.frame := IsPullback.lift_fst _ _ _ _
  have hsp : s ≫ F'.torsor.proj = C.discMap.app (op Q'.algebra) := IsPullback.lift_snd _ _ _ _
  obtain ⟨d, hd⟩ := F'.torsor.exists_lift_comp_act_eq (F'.frame_proj.trans hsp.symm)
  have hsn : C.disc.map n'.map.op ≫ s = E.frame ≫ (F'.hom E n').torsor.hom := by
    refine t.torsor.isPullback.hom_ext ?_ ?_
    · have h1 : (F'.hom E n').torsor.hom ≫ t.torsor.hom = (F.hom E n).torsor.hom :=
        congrArg (fun z => z.torsor.hom) h
      have h2 : t.map ≫ n'.map = n.map := congrArg BunPoint.Hom.map h
      rw [Category.assoc, Category.assoc, hst, h1, F.frame_hom E n, ← h2, op_comp, Functor.map_comp,
        Category.assoc]
    · rw [Category.assoc, hsp, Category.assoc, (F'.hom E n').torsor.isPullback.w,
        reassoc_of% E.frame_proj]
      exact C.discMap.naturality n'.map.op
  have hw : C.disc.map n'.map.op ≫ d = 1 := by
    refine F'.torsor.eq_of_lift_comp_act_eq (r := C.disc.map n'.map.op ≫ F'.frame) ?_
    rw [← comp_lift_assoc, hd, hsn, F'.torsor.action.act_one_point, F'.frame_hom E n']
  have hn : C.meet.map n'.map.op ≫ C.toDisc.app (op Q'.algebra) ≫ d = 1 := by
    rw [reassoc_of% C.toDisc.naturality n'.map.op, hw, MonObj.comp_one]
  let m := F.restrictHom (F'.reframe d rfl) t ((congrArg (· ≫ t.torsor.hom) hd).trans hst)
  refine ⟨d, hw, m, rfl, F.hom_injective E ?_⟩
  rw [← F.hom_comp (F'.reframe d rfl) E]
  refine Eq.trans ?_ h
  exact congrArg₂ (· ≫ ·) (F.hom_restrictHom (F'.reframe d rfl) t _)
    (eq_hom (E := F'.reframe d rfl) (m := moveTo n' hn) rfl (F'.off_hom E n')).symm

end Reframe

end Glueing

section Frame

variable {C : DiscCover X}
  (b : BunPoint X (LanglandsStatement.hopfGroup k H))
  (s : C.disc.obj (op b.algebra) ⟶ b.torsor.tot)
  (hs : s ≫ b.torsor.proj = C.discMap.app (op b.algebra))

/-- The restriction of a bundle with a section on the disc. -/
abbrev OffPoint.ofFrame : OffPoint (LanglandsStatement.hopfGroup k H) C where
  algebra := b.algebra
  torsor := b.torsor.pullback (C.offMap.app (op b.algebra))
  point := (b.torsor.isPullback_pullbackFst (C.offMap.app (op b.algebra))).lift
    (C.toDisc.app (op b.algebra) ≫ s) (C.toOff.app (op b.algebra)) (by
      rw [Category.assoc, hs]
      exact (C.isPullback (op b.algebra)).w.symm)
  point_proj := IsPullback.lift_snd _ _ _ _

/-- A bundle with a section on the disc is glued from its restriction. -/
def Glueing.ofFrame : Glueing (OffPoint.ofFrame b s hs) where
  torsor := b.torsor
  off := .ofPullback _ _
  frame := s
  frame_proj := hs
  comm := IsPullback.lift_fst _ _ _ _

end Frame

end ClassicalLanglands

end
