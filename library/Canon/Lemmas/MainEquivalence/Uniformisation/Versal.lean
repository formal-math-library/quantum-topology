import Canon.Lemmas.MainEquivalence.Uniformisation.Glueing

/-!
# Regluing versal families

Let a family of bundles with sections on the disc be versal for bundles with a section up to a set
`K` of changes on the disc.  If a loop carries `K` to changes on the disc, then the family changed
by this loop is versal for bundles.

## Main definitions and results

* `ClassicalLanglands.OffPoint.IsVersal`: versal families.
* `ClassicalLanglands.Glueing.exists_lift_of_isVersal`: the family changed by a loop.
-/

noncomputable section

universe u v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor BeilinsonDrinfeldGrassmannian
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' : Over B} {P : SchemeTorsor G Y}
  {Q : SchemeTorsor G Y'} {f : Y' ⟶ Y}

/-- Maps of torsors commute with the action on points. -/
theorem lift_act_comp_hom (m : MapOver f Q P) {T : Over B} (r : T ⟶ Q.tot) (g : T ⟶ G) :
    (lift r g ≫ Q.act) ≫ m.hom = lift (r ≫ m.hom) g ≫ P.act := by
  rw [Category.assoc, m.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd]

end AlgebraicGeometry.SchemeTorsor

namespace ClassicalLanglands

variable {k : Type u} [Field k] {J : Type v} [Category.{w} J] {Φ : J ⥤ CommAlgCat.{u} k}
  {X : Over (Spec (CommRingCat.of k))}

namespace OffPoint

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {C : DiscFamily Φ X}

/-- **Versal families** for a class of thickenings, up to a set of changes of the section on the
disc. -/
def IsVersal (S : MorphismProperty J) (K : ∀ A : J, Set (C.disc.obj (op A) ⟶ G))
    (P : OffPoint G C) : Prop :=
  ∀ ⦃Q Q₀ : OffPoint G C⦄ (q : Q ⟶ Q₀), S q.map → ∀ n₀ : P ⟶ Q₀,
    ∃ h ∈ K Q.algebra, ∃ n : P ⟶ Q.move (C.toDisc.app _ ≫ h),
      n.map ≫ q.map = n₀.map ∧ q.torsor.hom ≫ n.torsor.hom = n₀.torsor.hom

section Frame

variable {A : J} (E : SchemeTorsor G (X ⊗ (algSpec (.of k)).obj (op (Φ.obj A))))
  (s : C.disc.obj (op A) ⟶ E.tot) (hs : s ≫ E.proj = C.discMap.app (op A))

/-- The section of a bundle on the disc, over the intersection with the open part. -/
def framePoint : C.meet.obj (op A) ⟶ (E.pullback (C.offMap.app (op A))).tot :=
  (E.isPullback_pullbackFst (C.offMap.app (op A))).lift (C.toDisc.app (op A) ≫ s)
    (C.toOff.app (op A)) (by rw [Category.assoc, hs, (C.isPullback _).w])

theorem framePoint_fst :
    framePoint E s hs ≫ E.pullbackFst (C.offMap.app (op A)) = C.toDisc.app (op A) ≫ s :=
  IsPullback.lift_fst _ _ _ _

theorem framePoint_proj :
    framePoint E s hs ≫ (E.pullback (C.offMap.app (op A))).proj = C.toOff.app (op A) :=
  IsPullback.lift_snd _ _ _ _

/-- The restriction of a bundle with a section on the disc. -/
abbrev ofTorsor : OffPoint G C where
  algebra := A
  torsor := E.pullback (C.offMap.app (op A))
  point := framePoint E s hs
  point_proj := framePoint_proj E s hs

variable {E s} {A' : J} {E' : SchemeTorsor G (X ⊗ (algSpec (.of k)).obj (op (Φ.obj A')))}
  {s' : C.disc.obj (op A') ⟶ E'.tot} (hs' : s' ≫ E'.proj = C.discMap.app (op A')) (f : A ⟶ A')
  (q : MapOver (X ◁ (algSpec (.of k)).map (Φ.map f).op) E' E)
  (hq : s' ≫ q.hom = C.disc.map f.op ≫ s)

include hq in
/-- A map of bundles that respects the sections respects them off the point. -/
theorem framePoint_restrict :
    framePoint E' s' hs' ≫ (q.restrict (C.off.map f.op) (C.offMap.naturality f.op)).hom =
      C.meet.map f.op ≫ framePoint E s hs := by
  refine (E.isPullback_pullbackFst (C.offMap.app (op A))).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, MapOver.restrict_hom_fst, framePoint_fst, ← Category.assoc,
      framePoint_fst, Category.assoc, hq, ← Category.assoc, ← Category.assoc, C.toDisc.naturality]
  · rw [Category.assoc, (q.restrict (C.off.map f.op) (C.offMap.naturality f.op)).isPullback.w,
      ← Category.assoc, framePoint_proj, Category.assoc, framePoint_proj, C.toOff.naturality]

end Frame

end OffPoint

namespace Glueing

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {C : DiscFamily Φ X}
  {R : OffPoint (LanglandsStatement.hopfGroup k H) C} (M : Glueing R) {A₀ : J}
  (w₀ : R.algebra ⟶ A₀) {N₀ : SchemeTorsor (LanglandsStatement.hopfGroup k H)
    (X ⊗ (algSpec (.of k)).obj (op (Φ.obj A₀)))}
  (t₀ : MapOver (X ◁ (algSpec (.of k)).map (Φ.map w₀).op) N₀ M.torsor)

/-- The section on the disc of a base change of a glued bundle. -/
theorem exists_frame : ∃ s₀ : C.disc.obj (op A₀) ⟶ N₀.tot,
    s₀ ≫ N₀.proj = C.discMap.app (op A₀) ∧ s₀ ≫ t₀.hom = C.disc.map w₀.op ≫ M.frame :=
  ⟨t₀.isPullback.lift (C.disc.map w₀.op ≫ M.frame) (C.discMap.app (op A₀)) (by
      rw [Category.assoc, M.frame_proj]
      exact C.discMap.naturality w₀.op), t₀.isPullback.lift_snd _ _ _, t₀.isPullback.lift_fst _ _ _⟩

/-- The map off the point under one to a glued bundle. -/
def offPart : MapOver (C.off.map w₀.op) (N₀.pullback (C.offMap.app (op A₀))) R.torsor :=
  M.off.lift ((MapOver.ofPullback N₀ (C.offMap.app (op A₀))).compOver t₀ rfl) (C.off.map w₀.op)
    (C.offMap.naturality w₀.op)

theorem offPart_hom : (M.offPart w₀ t₀).hom ≫ M.off.hom =
    N₀.pullbackFst (C.offMap.app (op A₀)) ≫ t₀.hom :=
  MapOver.lift_hom_fst M.off ((MapOver.ofPullback N₀ (C.offMap.app (op A₀))).compOver t₀ rfl)
    (C.off.map w₀.op) (C.offMap.naturality w₀.op)

/-- It respects the sections. -/
theorem framePoint_offPart {s₀ : C.disc.obj (op A₀) ⟶ N₀.tot}
    (hs : s₀ ≫ N₀.proj = C.discMap.app (op A₀)) (hs' : s₀ ≫ t₀.hom = C.disc.map w₀.op ≫ M.frame) :
    OffPoint.framePoint N₀ s₀ hs ≫ (M.offPart w₀ t₀).hom = C.meet.map w₀.op ≫ R.point := by
  refine M.off.isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, offPart_hom, ← Category.assoc, OffPoint.framePoint_fst, Category.assoc, hs',
      Category.assoc, M.comm, ← Category.assoc, ← Category.assoc, C.toDisc.naturality]
  · rw [Category.assoc, (M.offPart w₀ t₀).isPullback.w, ← Category.assoc,
      OffPoint.framePoint_proj, Category.assoc, R.point_proj, C.toOff.naturality]

variable {P : OffPoint (LanglandsStatement.hopfGroup k H) C} {S : MorphismProperty J}
  {K : ∀ A : J, Set (C.disc.obj (op A) ⟶ LanglandsStatement.hopfGroup k H)}
  (hP : P.IsVersal S K) {δ : C.meet.obj (op R.algebra) ⟶ LanglandsStatement.hopfGroup k H}
  (e : P ⟶ R.move δ) {A : J} (f : A ⟶ A₀) (hf : S f)
  (hs : ∀ (T : SchemeTorsor (LanglandsStatement.hopfGroup k H) (C.disc.obj (op A)))
    (s₀ : C.disc.obj (op A₀) ⟶ T.tot), s₀ ≫ T.proj = C.disc.map f.op →
      ∃ s : C.disc.obj (op A) ⟶ T.tot, s ≫ T.proj = 𝟙 _ ∧ C.disc.map f.op ≫ s = s₀)
  {N : SchemeTorsor (LanglandsStatement.hopfGroup k H)
    (X ⊗ (algSpec (.of k)).obj (op (Φ.obj A)))}
  (q : MapOver (X ◁ (algSpec (.of k)).map (Φ.map f).op) N₀ N)

include hs in
/-- The section of a base change of a glued bundle lifts to a thickening. -/
theorem exists_frame_lift {s₀ : C.disc.obj (op A₀) ⟶ N₀.tot}
    (hs₀ : s₀ ≫ N₀.proj = C.discMap.app (op A₀)) : ∃ s : C.disc.obj (op A) ⟶ N.tot,
      s ≫ N.proj = C.discMap.app (op A) ∧ s₀ ≫ q.hom = C.disc.map f.op ≫ s := by
  obtain ⟨s, hs, hs'⟩ := hs (N.pullback (C.discMap.app (op A)))
    ((N.isPullback_pullbackFst (C.discMap.app (op A))).lift (s₀ ≫ q.hom) (C.disc.map f.op) (by
      rw [Category.assoc, q.isPullback.w, ← Category.assoc, hs₀]
      exact (C.discMap.naturality f.op).symm)) (IsPullback.lift_snd _ _ _ _)
  refine ⟨s ≫ N.pullbackFst _, ?_, ?_⟩
  · rw [Category.assoc, N.pullbackFst_proj, ← Category.assoc, hs, Category.id_comp]
  · rw [← Category.assoc, hs']
    exact (IsPullback.lift_fst _ _ _ _).symm

variable [Algebra.FiniteType k H] (g : C.meet.obj (op A) ⟶ LanglandsStatement.hopfGroup k H)
  (hg : C.meet.map f.op ≫ g = C.meet.map w₀.op ≫ δ)
  (hK : ∀ h ∈ K A, ∃ h' : C.disc.obj (op A) ⟶ LanglandsStatement.hopfGroup k H,
    C.toDisc.app (op A) ≫ h' = g * (C.toDisc.app (op A) ≫ h) * g⁻¹)

include hP e hf hs hg hK in
/-- **A versal family changed by a loop** is versal for bundles when the loop carries the changes of
sections to changes on the disc. -/
theorem exists_lift_of_isVersal : ∃ z : P.algebra ⟶ A, z ≫ f = e.map ≫ w₀ ∧
    ∀ w : R.algebra ⟶ A, e.map ≫ w = z → w ≫ f = w₀ → C.meet.map w.op ≫ δ = g →
      ∃ t : MapOver (X ◁ (algSpec (.of k)).map (Φ.map w).op) N M.torsor,
        q.hom ≫ t.hom = t₀.hom := by
  obtain ⟨s₀, hs₀, hs₀'⟩ := M.exists_frame w₀ t₀
  obtain ⟨s, hsN, hsf⟩ := exists_frame_lift f hs q hs₀
  let r := OffPoint.framePoint N s hsN
  let r₀ := OffPoint.framePoint N₀ s₀ hs₀
  let qo := q.restrict (C.off.map f.op) (C.offMap.naturality f.op)
  have hqo : r₀ ≫ qo.hom = C.meet.map f.op ≫ r := OffPoint.framePoint_restrict hsN hs₀ f q hsf
  let o := M.offPart w₀ t₀
  have ho : r₀ ≫ o.hom = C.meet.map w₀.op ≫ R.point := M.framePoint_offPart w₀ t₀ hs₀ hs₀'
  let q' : (OffPoint.ofTorsor N s hsN).move g ⟶
      (OffPoint.ofTorsor N₀ s₀ hs₀).move (C.meet.map f.op ≫ g) := {
    map := f
    torsor := qo
    point := by
      rw [lift_act_comp_hom, hqo, comp_lift_assoc] }
  let n₀ : P ⟶ (OffPoint.ofTorsor N₀ s₀ hs₀).move (C.meet.map f.op ≫ g) := {
    map := e.map ≫ w₀
    torsor := o.compOver e.torsor (by rw [← Functor.map_comp, ← op_comp])
    point := by
      show (lift r₀ _ ≫ _) ≫ o.hom ≫ e.torsor.hom = _
      rw [← Category.assoc, lift_act_comp_hom, ho, hg, ← comp_lift_assoc, Category.assoc, e.point,
        ← Category.assoc, ← Functor.map_comp, ← op_comp] }
  obtain ⟨h, hh, n, hn, hn'⟩ := hP q' hf n₀
  refine ⟨n.map, hn, fun w hw hwf hwδ => ?_⟩
  obtain ⟨h', hh'⟩ := hK h hh
  let n' : MapOver (C.off.map w.op) (N.pullback (C.offMap.app (op A))) R.torsor :=
    e.torsor.lift n.torsor (C.off.map w.op) (by rw [← Functor.map_comp, ← op_comp, hw])
  have hne : n'.hom ≫ e.torsor.hom = n.torsor.hom := MapOver.lift_hom_fst ..
  let a := C.toDisc.app (op A) ≫ h
  let r₁ := lift (lift r g ≫ (N.pullback (C.offMap.app (op A))).act) a ≫
    (N.pullback (C.offMap.app (op A))).act
  have hr₁ : r₁ ≫ n'.hom = C.meet.map w.op ≫ lift R.point δ ≫ R.torsor.act := by
    refine e.torsor.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, hne,
        n.point.trans (congrArg (fun m => C.meet.map m.op ≫ P.point) hw.symm),
        Category.assoc, e.point, op_comp, Functor.map_comp, Category.assoc]
    · have h₁ : r₁ ≫ (N.pullback (C.offMap.app (op A))).proj = C.toOff.app (op A) :=
        (((OffPoint.ofTorsor N s hsN).move g).move a).point_proj
      have h₂ : (lift R.point δ ≫ R.torsor.act) ≫ R.torsor.proj = C.toOff.app _ :=
        (R.move δ).point_proj
      rw [Category.assoc, n'.isPullback.w, ← Category.assoc, h₁, Category.assoc, h₂,
        C.toOff.naturality]
  have hr' : (lift r (C.toDisc.app (op A) ≫ h') ≫ (N.pullback (C.offMap.app (op A))).act) ≫ n'.hom =
      C.meet.map w.op ≫ R.point := by
    rw [hh', (N.pullback (C.offMap.app (op A))).action.act_mul,
      (N.pullback (C.offMap.app (op A))).action.act_mul, lift_act_comp_hom, hr₁, comp_lift_assoc,
      hwδ, ← R.torsor.action.act_mul, mul_inv_cancel, R.torsor.action.act_one_point]
  let F : Glueing ((OffPoint.ofTorsor N s hsN).move (C.toDisc.app (op A) ≫ h')) := {
    torsor := N
    off := .ofPullback N _
    frame := lift s h' ≫ N.act
    frame_proj := by rw [Category.assoc, N.act_proj, lift_fst_assoc, hsN]
    comm := by
      refine (lift_act_comp_hom (MapOver.ofPullback N (C.offMap.app (op A))) r _).trans ?_
      rw [comp_lift_assoc]
      exact congrArg (fun z => lift z _ ≫ N.act) (OffPoint.framePoint_fst N s hsN) }
  obtain ⟨T, hT, -⟩ := M.exists_mapOver F ⟨w, n', hr'⟩
  have hqn : qo.hom ≫ n'.hom = o.hom := by
    refine e.torsor.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, hne, hn']
      rfl
    · rw [Category.assoc, n'.isPullback.w, ← Category.assoc, qo.isPullback.w, o.isPullback.w,
        Category.assoc, ← Functor.map_comp, ← op_comp, hwf]
  refine ⟨T, congrArg MapOver.hom (LanglandsSpectral.mapOver_eq_of_hasGlueCharts
    (C.hasGlueCharts (op A₀)) (.ofPullback N₀ _) (m := q.compOver T ?_) (m' := t₀) ?_)⟩
  · rw [← MonoidalCategory.whiskerLeft_comp, ← Functor.map_comp, ← op_comp, ← Functor.map_comp, hwf]
  · show N₀.pullbackFst _ ≫ q.hom ≫ T.hom = N₀.pullbackFst _ ≫ t₀.hom
    rw [← M.offPart_hom w₀ t₀, ← Category.assoc, ← MapOver.restrict_hom_fst q (C.off.map f.op)
      (C.offMap.naturality f.op), ← hqn, Category.assoc, Category.assoc]
    exact congrArg (qo.hom ≫ ·) hT

end Glueing

end ClassicalLanglands
