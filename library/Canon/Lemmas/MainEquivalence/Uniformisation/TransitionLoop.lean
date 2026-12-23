import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.BaseChange
import Canon.Lemmas.MainEquivalence.Uniformisation.Glueing

/-!
# Transition functions and loops

Let the open part of a covering by an open part and a disc be covered by two pieces. A bundle with
sections over the pieces has a transition function `c`. If the section over the second piece
comes from the disc, the bundle with transition function `c * m`, where `m` is defined on the second
piece, is the first one changed by the loop that `m` gives near the disc.

## Main definitions and results

* `ClassicalLanglands.Glueing.ofHom`: bundles glued after a change of the algebra.
* `AlgebraicGeometry.SchemeTorsor.exists_mapOver_of_sections`: bundles with the same transition
  function.
* `ClassicalLanglands.OffPoint.exists_mapOver_move`: the change by a loop.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor BeilinsonDrinfeldGrassmannian
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {Y Y' W₀ W₁ D T : Over B}

/-- The map of the trivial torsor to a torsor with a point, on points. -/
theorem lift_ofPoint (P : SchemeTorsor G Y) {f : Y' ⟶ Y} (r : Y' ⟶ P.tot) (hr : r ≫ P.proj = f)
    (x : T ⟶ Y') (g : T ⟶ G) : lift x g ≫ (P.ofPoint r hr).hom = lift (x ≫ r) g ≫ P.act := by
  have h : lift x g ≫ lift (fst Y' G ≫ r) (snd Y' G) ≫ P.act = lift (x ≫ r) g ≫ P.act := by
    rw [comp_lift_assoc, lift_fst_assoc, lift_snd]
  exact h

/-- The map of a trivial torsor to a torsor with a point, restricted along a map that moves the
section. -/
theorem ofPoint_comp_ofPoint (P : SchemeTorsor G Y) {f : Y' ⟶ Y} (r : Y' ⟶ P.tot)
    (hr : r ≫ P.proj = f) (i : D ⟶ Y') (c : D ⟶ G) {r' : D ⟶ P.tot} {f' : D ⟶ Y}
    (hr' : r' ≫ P.proj = f') (h : lift (i ≫ r) c ≫ P.act = r') :
    (ofPoint (trivial G Y') (f := i) (lift i c) (lift_fst _ _)).hom ≫ (P.ofPoint r hr).hom =
      (P.ofPoint r' hr').hom := by
  refine P.eq_of_unit_comp_eq (m := (ofPoint (trivial G Y') (f := i) (lift i c)
    (lift_fst _ _)).comp (P.ofPoint r hr)) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (P.ofPoint r hr).hom)
    (unit_ofPoint _ _ _)).trans ?_)
  exact (P.lift_ofPoint r hr i c).trans (h.trans (P.unit_ofPoint r' hr').symm)

/-- Two torsors with sections over two open pieces that have the same transition function. -/
theorem exists_mapOver_of_sections {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'} {f : Y ⟶ Y'}
    {j₀ : W₀ ⟶ Y} {j₁ : W₁ ⟶ Y} (hj : IsOpenPair j₀ j₁) {i₀ : D ⟶ W₀} {i₁ : D ⟶ W₁}
    (hi : IsPullback i₀ i₁ j₀ j₁) {p₀ : W₀ ⟶ P.tot} {p₁ : W₁ ⟶ P.tot} {r₀ : W₀ ⟶ Q.tot}
    {r₁ : W₁ ⟶ Q.tot} (hp₀ : p₀ ≫ P.proj = j₀) (hp₁ : p₁ ≫ P.proj = j₁)
    (hr₀ : r₀ ≫ Q.proj = j₀ ≫ f) (hr₁ : r₁ ≫ Q.proj = j₁ ≫ f) {c : D ⟶ G}
    (hp : lift (i₀ ≫ p₀) c ≫ P.act = i₁ ≫ p₁) (hr : lift (i₀ ≫ r₀) c ≫ Q.act = i₁ ≫ r₁) :
    ∃ o : MapOver f P Q, p₀ ≫ o.hom = r₀ ∧ p₁ ≫ o.hom = r₁ := by
  let b₀ := ofPoint (trivial G W₀) (f := i₀) (lift i₀ c) (lift_fst _ _)
  let b₁ := ofPoint (trivial G W₁) (f := i₁) (lift i₁ 1) (lift_fst _ _)
  obtain ⟨u, ⟨hu, h₀, h₁⟩, -⟩ := IsBaseChange.existsUnique_desc (P := P) (Q := Q) (g := f)
    ⟨(P.ofPoint p₀ hp₀).isPullback, (P.ofPoint p₀ hp₀).act_hom⟩
    ⟨(P.ofPoint p₁ hp₁).isPullback, (P.ofPoint p₁ hp₁).act_hom⟩ ⟨b₀.isPullback, b₀.act_hom⟩
    ⟨b₁.isPullback, b₁.act_hom⟩ hi
    ((P.ofPoint_comp_ofPoint p₀ hp₀ i₀ c rfl hp).trans
      (P.ofPoint_comp_ofPoint p₁ hp₁ i₁ 1 rfl (P.action.act_one_point _)).symm) hj
    ⟨(Q.ofPoint r₀ hr₀).isPullback, (Q.ofPoint r₀ hr₀).act_hom⟩
    ⟨(Q.ofPoint r₁ hr₁).isPullback, (Q.ofPoint r₁ hr₁).act_hom⟩
    ((Q.ofPoint_comp_ofPoint r₀ hr₀ i₀ c rfl hr).trans
      (Q.ofPoint_comp_ofPoint r₁ hr₁ i₁ 1 rfl (Q.action.act_one_point _)).symm)
  refine ⟨⟨u, hu.isPullback, hu.act⟩, ?_, ?_⟩
  · have := congrArg (lift (𝟙 W₀) 1 ≫ ·) h₀
    refine Eq.trans ?_ (this.trans (Q.unit_ofPoint r₀ hr₀))
    exact (congrArg (· ≫ u) (P.unit_ofPoint p₀ hp₀).symm).trans (Category.assoc _ _ _)
  · have := congrArg (lift (𝟙 W₁) 1 ≫ ·) h₁
    refine Eq.trans ?_ (this.trans (Q.unit_ofPoint r₁ hr₁))
    exact (congrArg (· ≫ u) (P.unit_ofPoint p₁ hp₁).symm).trans (Category.assoc _ _ _)

end AlgebraicGeometry.SchemeTorsor

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {C : DiscCover X}
  {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A bundle glued after a change of the algebra, for the inverse image. -/
def Glueing.ofHom {P Q : OffPoint (LanglandsStatement.hopfGroup k H) C} (n : P ⟶ Q)
    {g : C.meet.obj (op Q.algebra) ⟶ LanglandsStatement.hopfGroup k H} (D : Glueing (Q.move g)) :
    Glueing ((P.push n.map).move g) where
  torsor := D.torsor
  off := (n.torsor.lift (.ofPullback P.torsor _) (𝟙 _) (Category.id_comp _)).compOver D.off
    (Category.id_comp _)
  frame := D.frame
  frame_proj := D.frame_proj
  comm := by
    let t := n.torsor.lift (.ofPullback P.torsor (C.off.map n.map.op)) (𝟙 _) (Category.id_comp _)
    have ht : (P.push n.map).point ≫ t.hom = Q.point := by
      refine n.torsor.isPullback.hom_ext ?_ ?_
      · rw [Category.assoc, MapOver.lift_hom_fst, n.point]
        exact IsPullback.lift_fst _ _ _ _
      · rw [Category.assoc, t.isPullback.w, Category.comp_id, Q.point_proj]
        exact IsPullback.lift_snd _ _ _ _
    refine Eq.trans ?_ D.comm
    show (lift (P.push n.map).point g ≫ (P.push n.map).torsor.act) ≫ t.hom ≫ D.off.hom =
      (lift Q.point g ≫ Q.torsor.act) ≫ D.off.hom
    rw [← ht, Category.assoc, reassoc_of% t.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd,
      Category.assoc]

variable [Algebra.FinitePresentation k H]

/-- **Transition functions and loops.** If the transition functions of two bundles are `c` and
`c * m`, with `m` defined on the second piece, the second bundle is the first one changed by the
loop of `m`. -/
theorem OffPoint.exists_mapOver_move {A : CommAlgCat.{u} k}
    {W₀ W₁ D : Over (Spec (CommRingCat.of k))} {j₀ : W₀ ⟶ C.off.obj (op A)}
    {j₁ : W₁ ⟶ C.off.obj (op A)} (hj : IsOpenPair j₀ j₁) {i₀ : D ⟶ W₀} {i₁ : D ⟶ W₁}
    (hi : IsPullback i₀ i₁ j₀ j₁)
    {E E' : SchemeTorsor (LanglandsStatement.hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op A))}
    {e₀ : W₀ ⟶ E.tot} {e₁ : W₁ ⟶ E.tot} {e₀' : W₀ ⟶ E'.tot} {e₁' : W₁ ⟶ E'.tot}
    (h₀ : e₀ ≫ E.proj = j₀ ≫ C.offMap.app (op A)) (h₁ : e₁ ≫ E.proj = j₁ ≫ C.offMap.app (op A))
    (h₀' : e₀' ≫ E'.proj = j₀ ≫ C.offMap.app (op A))
    (h₁' : e₁' ≫ E'.proj = j₁ ≫ C.offMap.app (op A))
    {c : D ⟶ LanglandsStatement.hopfGroup k H} {m : W₁ ⟶ LanglandsStatement.hopfGroup k H}
    (hc : lift (i₀ ≫ e₀) c ≫ E.act = i₁ ≫ e₁)
    (hc' : lift (i₀ ≫ e₀') (c * (i₁ ≫ m)) ≫ E'.act = i₁ ≫ e₁')
    {l : C.meet.obj (op A) ⟶ W₁} (hl : l ≫ j₁ = C.toOff.app (op A))
    {s : C.disc.obj (op A) ⟶ E.tot} (hs : s ≫ E.proj = C.discMap.app (op A))
    (hse : C.toDisc.app (op A) ≫ s = l ≫ e₁) :
    ∃ o : MapOver (C.offMap.app (op A)) (E.pullback (C.offMap.app (op A))) E',
      ((ofFrame ⟨A, E⟩ s hs).move (l ≫ m)).point ≫ o.hom = l ≫ e₁' := by
  have hP := E.isPullback_pullbackFst (C.offMap.app (op A))
  have hfst {Z : Over (Spec (CommRingCat.of k))} (x : Z ⟶ (E.pullback (C.offMap.app (op A))).tot)
      (g : Z ⟶ LanglandsStatement.hopfGroup k H) :
      (lift x g ≫ (E.pullback (C.offMap.app (op A))).act) ≫ E.pullbackFst _ =
        lift (x ≫ E.pullbackFst _) g ≫ E.act := by
    rw [Category.assoc, E.act_pullbackFst, comp_lift_assoc, lift_fst_assoc, lift_snd]
  have hmul {Z : Over (Spec (CommRingCat.of k))} (x : Z ⟶ E'.tot)
      (g h : Z ⟶ LanglandsStatement.hopfGroup k H) :
      lift (lift x g ≫ E'.act) h ≫ E'.act = lift x (g * h) ≫ E'.act :=
    (E'.action.act_mul _ _ _).symm
  obtain ⟨o, -, ho⟩ := exists_mapOver_of_sections (P := E.pullback (C.offMap.app (op A)))
    (Q := E') (f := C.offMap.app (op A)) hj hi (p₀ := hP.lift e₀ j₀ h₀) (p₁ := hP.lift e₁ j₁ h₁)
    (r₀ := e₀') (r₁ := lift e₁' m⁻¹ ≫ E'.act) (hP.lift_snd _ _ _) (hP.lift_snd _ _ _) h₀'
    (by rw [Category.assoc, E'.act_proj, lift_fst_assoc, h₁']) (c := c)
    (hP.hom_ext (by rw [hfst, Category.assoc, hP.lift_fst, Category.assoc, hP.lift_fst, hc])
      (by
        rw [Category.assoc, act_proj, lift_fst_assoc, Category.assoc, hP.lift_snd, Category.assoc,
          hP.lift_snd, hi.w]))
    (by rw [comp_lift_assoc, ← hc', hmul, GrpObj.comp_inv, mul_inv_cancel_right])
  refine ⟨o, ?_⟩
  have hpt : (ofFrame ⟨A, E⟩ s hs).point = l ≫ hP.lift e₁ j₁ h₁ :=
    hP.hom_ext ((hP.lift_fst _ _ _).trans (by rw [Category.assoc, hP.lift_fst, ← hse]))
      ((hP.lift_snd _ _ _).trans (by rw [Category.assoc, hP.lift_snd, hl]))
  show (lift (ofFrame ⟨A, E⟩ s hs).point (l ≫ m) ≫ (E.pullback (C.offMap.app (op A))).act) ≫
    o.hom = l ≫ e₁'
  rw [hpt, Category.assoc, o.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc, ho,
    ← comp_lift_assoc, hmul, inv_mul_cancel, E'.action.act_one_point]

end ClassicalLanglands

end
