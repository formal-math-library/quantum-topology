import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.BaseChange
import Canon.Lemmas.MainEquivalence.Uniformisation.Glueing

/-!
# A bundle changed by a loop is constant off the disc

Let a bundle over an algebra `A` be changed by a loop over an algebra `D` over `A`. Off the disc the
new bundle is the constant one, so a point of the old bundle gives a point of the new one.

## Main definitions and results

* `ClassicalLanglands.Glueing.IsConstantPoint`: the constant points of the new bundle.
* `ClassicalLanglands.Glueing.isConstantPoint_frame`: the section on the disc.
* `ClassicalLanglands.Glueing.exists_isConstantPoint`: the constant points over a part of the curve
  off the disc.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open BeilinsonDrinfeldGrassmannian
open scoped MonObj

namespace ClassicalLanglands.Glueing

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {C : DiscCover X}
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {P : OffPoint (LanglandsStatement.hopfGroup k H) C} {D : CommAlgCat.{u} k} {δ : P.algebra ⟶ D}
  {g : C.meet.obj (op D) ⟶ LanglandsStatement.hopfGroup k H}
  (E : Glueing P) (F : Glueing ((P.push δ).move g))

/-- The point `f` of the bundle changed by a loop is the point `e` of the old bundle, off the
disc. -/
def IsConstantPoint {Z : Over (Spec (CommRingCat.of k))} (e : Z ⟶ E.torsor.tot)
    (f : Z ⟶ F.torsor.tot) : Prop :=
  ∃ z : Z ⟶ (P.push δ).torsor.tot,
    z ≫ (P.toPush δ).torsor.hom ≫ E.off.hom = e ∧ z ≫ F.off.hom = f

variable {E F} {Z Z' : Over (Spec (CommRingCat.of k))} {e : Z ⟶ E.torsor.tot}
  {f f' : Z ⟶ F.torsor.tot}

/-- Constant points on another scheme. -/
theorem IsConstantPoint.precomp (h : E.IsConstantPoint F e f) (i : Z' ⟶ Z) :
    E.IsConstantPoint F (i ≫ e) (i ≫ f) := by
  obtain ⟨z, rfl, rfl⟩ := h
  exact ⟨i ≫ z, by simp, by simp⟩

/-- The group acts on the constant points. -/
theorem IsConstantPoint.act (h : E.IsConstantPoint F e f)
    (a : Z ⟶ LanglandsStatement.hopfGroup k H) :
    E.IsConstantPoint F (lift e a ≫ E.torsor.act) (lift f a ≫ F.torsor.act) := by
  obtain ⟨z, rfl, rfl⟩ := h
  refine ⟨lift z a ≫ (P.push δ).torsor.act, ?_, ?_⟩
  · rw [Category.assoc, reassoc_of% (P.toPush δ).torsor.act_hom, E.off.act_hom, comp_lift_assoc,
      comp_lift_assoc]
    simp
  · have := F.off.act_hom
    rw [Category.assoc]
    refine (congrArg (lift z a ≫ ·) F.off.act_hom).trans ?_
    rw [comp_lift_assoc]
    simp

/-- **The section on the disc**, corrected by the loop, is constant off the disc. -/
theorem isConstantPoint_frame : E.IsConstantPoint F
    (C.meet.map δ.op ≫ C.toDisc.app (op P.algebra) ≫ E.frame)
    (lift (C.toDisc.app (op D) ≫ F.frame) g⁻¹ ≫ F.torsor.act) := by
  refine ⟨(P.push δ).point, ?_, ?_⟩
  · rw [reassoc_of% (P.toPush δ).point, E.comm]
    rfl
  · rw [← F.comm]
    refine Eq.symm (Eq.trans ?_ (congrArg (· ≫ F.off.hom) ((P.push δ).torsor.action.act_one_point
      (P.push δ).point)))
    have h : lift (lift (P.push δ).point g ≫ (P.push δ).torsor.act) g⁻¹ ≫ (P.push δ).torsor.act =
        lift (P.push δ).point 1 ≫ (P.push δ).torsor.act := by
      rw [← mul_inv_cancel g]
      exact ((P.push δ).torsor.action.act_mul _ _ _).symm
    refine Eq.trans ?_ (congrArg (· ≫ F.off.hom) h)
    rw [Category.assoc]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) F.off.act_hom).symm
    rw [comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc]

/-- Constant points are determined by those of the old bundle. -/
theorem IsConstantPoint.eq [Mono (C.offMap.app (op D))] (h : E.IsConstantPoint F e f)
    (h' : E.IsConstantPoint F e f') (hf : f ≫ F.torsor.proj = f' ≫ F.torsor.proj) : f = f' := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨z', rfl, rfl⟩ := h'
  have hw : F.off.hom ≫ F.torsor.proj = (P.push δ).torsor.proj ≫ C.offMap.app (op D) :=
    F.off.isPullback.w
  have hp : z ≫ (P.push δ).torsor.proj = z' ≫ (P.push δ).torsor.proj := by
    rw [← cancel_mono (C.offMap.app (op D)), Category.assoc, Category.assoc, ← hw, ← Category.assoc,
      ← Category.assoc, hf]
  refine congrArg (· ≫ F.off.hom) ((P.toPush δ).torsor.isPullback.hom_ext
    (E.off.isPullback.hom_ext ?_ ?_) hp)
  · rw [Category.assoc, hz, Category.assoc]
  · rw [Category.assoc, Category.assoc, (P.toPush δ).torsor.isPullback.w, reassoc_of% hp]

/-- Constant points over a part of the curve are determined by those of the old bundle. -/
theorem IsConstantPoint.eq_of_isBaseChange [Mono (C.offMap.app (op D))]
    {Y : Over (Spec (CommRingCat.of k))} {N : SchemeTorsor (LanglandsStatement.hopfGroup k H) Y}
    {j q} (hq : IsBaseChange N F.torsor j q) {x x' : Z ⟶ N.tot}
    (h : E.IsConstantPoint F e (x ≫ q)) (h' : E.IsConstantPoint F e (x' ≫ q))
    (hx : x ≫ N.proj = x' ≫ N.proj) : x = x' :=
  hq.isPullback.hom_ext (h.eq h' (by
    rw [Category.assoc, Category.assoc, hq.isPullback.w, reassoc_of% hx])) hx

variable (E F) in
/-- **Constant points over a part of the curve off the disc.** -/
theorem exists_isConstantPoint {Y : Over (Spec (CommRingCat.of k))}
    {N : SchemeTorsor (LanglandsStatement.hopfGroup k H) Y} {c : Y ⟶ C.off.obj (op D)}
    {e : N.tot ⟶ E.torsor.tot}
    (he : IsBaseChange N E.torsor (c ≫ C.off.map δ.op ≫ C.offMap.app (op P.algebra)) e) :
    ∃ f, IsBaseChange N F.torsor (c ≫ C.offMap.app (op D)) f ∧ E.IsConstantPoint F e f := by
  have h : IsBaseChange (P.push δ).torsor E.torsor (C.off.map δ.op ≫ C.offMap.app (op P.algebra))
      ((P.toPush δ).torsor.hom ≫ E.off.hom) :=
    BeilinsonDrinfeldGrassmannian.IsBaseChange.comp
      ⟨(P.toPush δ).torsor.isPullback, (P.toPush δ).torsor.act_hom⟩
      ⟨E.off.isPullback, E.off.act_hom⟩
  obtain ⟨z, hz, rfl⟩ := h.exists_lift he c rfl
  exact ⟨z ≫ F.off.hom, hz.comp ⟨F.off.isPullback, F.off.act_hom⟩, z, rfl, rfl⟩

section Reduction

variable [Algebra.FinitePresentation k H] {n : P.push δ ⟶ P} (hn : P.toPush δ ≫ n = 𝟙 P)
  (w : C.meet.map n.map.op ≫ g = 1)

include hn in
/-- Points of the old bundle off the disc are constant points of the new one, along the map of the
bundles. -/
theorem isConstantPoint_comp_hom {z : Z ⟶ C.off.obj (op P.algebra)}
    (he : e ≫ E.torsor.proj = z ≫ C.offMap.app (op P.algebra)) :
    E.IsConstantPoint F e (e ≫ (F.hom E (OffPoint.moveTo n w)).torsor.hom) := by
  let e' := E.off.isPullback.lift e z he
  have he' : e' ≫ E.off.hom = e := IsPullback.lift_fst _ _ _ _
  have h₁ : n.torsor.hom ≫ (P.toPush δ).torsor.hom = 𝟙 _ := congrArg (fun t => t.torsor.hom) hn
  have h₂ : E.off.hom ≫ (F.hom E (OffPoint.moveTo n w)).torsor.hom = n.torsor.hom ≫ F.off.hom :=
    F.off_hom E (OffPoint.moveTo n w)
  refine ⟨e' ≫ n.torsor.hom, ?_, ?_⟩
  · rw [Category.assoc, reassoc_of% h₁, he']
  · rw [Category.assoc, ← h₂, reassoc_of% he']

end Reduction

end ClassicalLanglands.Glueing

end
