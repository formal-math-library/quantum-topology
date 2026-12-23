import Canon.Lemmas.MainEquivalence.Uniformisation.Transport

/-!
# Covectors are determined by their values on loops

When torsors on the open part do not deform, every deformation of a bundle that is glued from a
torsor on the open part and a disc comes from a loop. So a covector of the bundle is determined by
its values on loops.

## Main definitions and results

* `ClassicalLanglands.DiscCover.IsRigid`: torsors on the open part do not deform.
* `ClassicalLanglands.Glueing.exists_toFun_eq_loopValue`: all values are values on loops.
* `ClassicalLanglands.Glueing.eq_of_loopValue_eq`: covectors with the same values on loops.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open scoped MonObj

namespace ClassicalLanglands

/-- Torsors on the open part do not deform: over a split square-zero extension every torsor is
the inverse image of its restriction. -/
def DiscCover.IsRigid {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    (C : DiscCover X) (G : Over (Spec (CommRingCat.of k))) [GrpObj G] : Prop :=
  ∀ ⦃A K : CommAlgCat.{u} k⦄ (p : A ⟶ K) (i : K ⟶ A), IsSplitThickening p.hom i.hom →
    ∀ (T : SchemeTorsor G (C.off.obj (op A))) (T₀ : SchemeTorsor G (C.off.obj (op K)))
      (m : SchemeTorsor.MapOver (C.off.map p.op) T₀ T),
        ∃ r : SchemeTorsor.MapOver (C.off.map i.op) T T₀, m.hom ≫ r.hom = 𝟙 _

namespace OffPoint

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G] {C : DiscCover X}

/-- A deformation with a map of torsors back to the point is the constant deformation moved by a
loop. -/
theorem exists_move_hom {P Q : OffPoint G C} (m : Q ⟶ P) (i : P.algebra ⟶ Q.algebra)
    (hi : i ≫ m.map = 𝟙 _) (r : SchemeTorsor.MapOver (C.off.map i.op) Q.torsor P.torsor)
    (hr : m.torsor.hom ≫ r.hom = 𝟙 _) :
    ∃ (g : C.meet.obj (op Q.algebra) ⟶ G) (w : C.meet.map m.map.op ≫ g = 1)
      (u : (P.push i).move g ⟶ Q), u.map = 𝟙 Q.algebra ∧
        u ≫ m = moveTo (factor (P.toPush i) (𝟙 P) m.map hi.symm) w := by
  let c : P.push i ⟶ P := factor (P.toPush i) (𝟙 P) m.map hi.symm
  have hc : P.toPush i ≫ c = 𝟙 P := comp_factor _ _ _ _
  let a : SchemeTorsor.MapOver (C.off.map (𝟙 Q.algebra).op) Q.torsor (P.push i).torsor :=
    (SchemeTorsor.MapOver.ofPullback P.torsor (C.off.map i.op)).lift r _ (by simp)
  have ha : a.hom ≫ P.torsor.pullbackFst (C.off.map i.op) = r.hom :=
    SchemeTorsor.MapOver.lift_hom_fst _ _ _ _
  have key : m.torsor.hom ≫ a.hom = c.torsor.hom := by
    refine (P.torsor.isPullback_pullbackFst (C.off.map i.op)).hom_ext ?_ ?_
    · rw [Category.assoc, ha, hr]
      exact (congrArg (fun t => t.torsor.hom) hc).symm
    · refine Eq.trans ?_ c.torsor.isPullback.w.symm
      rw [Category.assoc]
      refine (congrArg (_ ≫ ·) a.isPullback.w).trans ?_
      rw [op_id, C.off.map_id, Category.comp_id]
      exact m.torsor.isPullback.w
  obtain ⟨g, hg⟩ := (P.push i).torsor.exists_lift_comp_act_eq (r := (P.push i).point)
    (s := Q.point ≫ a.hom) (by
      rw [(P.push i).point_proj, Category.assoc, a.isPullback.w, reassoc_of% Q.point_proj]
      simp)
  have w : C.meet.map m.map.op ≫ g = 1 := by
    refine (P.push i).torsor.eq_of_lift_comp_act_eq (r := C.meet.map m.map.op ≫ (P.push i).point) ?_
    rw [← comp_lift_assoc, hg, (P.push i).torsor.action.act_one_point, ← reassoc_of% m.point, key]
    exact c.point
  exact ⟨g, w, ⟨𝟙 _, a, hg.symm.trans ((Category.id_comp _).symm.trans
    (congrArg (· ≫ _) (C.meet.map_id _).symm))⟩, rfl, OffPoint.Hom.ext (Category.id_comp _) key⟩

end OffPoint

namespace Glueing

open OffPoint

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {C : DiscCover X}
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [QuasiCompact X.hom] {P Q : OffPoint (LanglandsStatement.hopfGroup k H) C}

/-- The value on a deformation is that on a loop, which does not depend on the covector. -/
theorem exists_value_eq_loopValue (hR : C.IsRigid (LanglandsStatement.hopfGroup k H))
    (E : Glueing P) (m : Q ⟶ P) {i : P.algebra ⟶ Q.algebra}
    (hi : IsSplitThickening m.map.hom i.hom) {D : tangentVectors m.map.hom}
    (hD : ∀ a, (D : Q.algebra →ₗ[k] P.algebra) (i.hom a) = 0) :
    ∃ (g : C.meet.obj (op (dualNumbers P.algebra)) ⟶ LanglandsStatement.hopfGroup k H)
      (w : C.meet.map (ofDualNumbers P.algebra).op ≫ g = 1),
      ∀ φ : Covector (X := bunStack X (LanglandsStatement.hopfGroup k H)) E.toBun,
        value φ m D = loopValue φ g w := by
  have hi' : i ≫ m.map = 𝟙 _ := CommAlgCat.hom_ext (AlgHom.ext fun a => hi.section_apply a)
  obtain ⟨r, hr⟩ := hR m.map i hi Q.torsor P.torsor m.torsor
  obtain ⟨g, w, u, hu₁, hu⟩ := exists_move_hom m i hi' r hr
  let c : P.push i ⟶ P := factor (P.toPush i) (𝟙 P) m.map hi'.symm
  have hδ : CommAlgCat.ofHom (expansionAlong m.map.hom D) ≫ ofDualNumbers P.algebra = m.map :=
    CommAlgCat.hom_ext (AlgHom.ext fun a => fst_expansionAlong m.map.hom D a)
  have w' : C.meet.map (ofDualNumbers P.algebra).op ≫
      C.meet.map (CommAlgCat.ofHom (expansionAlong m.map.hom D)).op ≫ g = 1 := by
    rw [← Category.assoc, ← Functor.map_comp, ← op_comp, hδ, w]
  refine ⟨_, w', fun φ => ?_⟩
  have h1 : value φ (moveTo c w) D = value φ m D := value_eq φ hu fun a =>
    congrArg (fun f => (D : Q.algebra →ₗ[k] P.algebra) (f.hom a)) hu₁.symm
  have h2 : value φ c D = 0 := (value_eq φ (comp_factor (P.toPush i) (𝟙 P) m.map hi'.symm)
    (D := 0) fun a => (hD a).symm).symm.trans (map_zero _)
  exact h1.symm.trans ((value_moveTo φ c w D w').trans
    ((congrArg (· + _) h2).trans (zero_add _)))

/-- **Every value of a covector is one on a loop**, which does not depend on the covector. -/
theorem exists_toFun_eq_loopValue (hC : C.LiftsFrames (LanglandsStatement.hopfGroup k H))
    (hR : C.IsRigid (LanglandsStatement.hopfGroup k H)) (E : Glueing P)
    {b : BunPoint X (LanglandsStatement.hopfGroup k H)} (p : b ⟶ E.toBun)
    (D : tangentVectors p.map.hom) :
    ∃ (g : C.meet.obj (op (dualNumbers P.algebra)) ⟶ LanglandsStatement.hopfGroup k H)
      (w : C.meet.map (ofDualNumbers P.algebra).op ≫ g = 1),
      ∀ φ : Covector (X := bunStack X (LanglandsStatement.hopfGroup k H)) E.toBun,
        φ.toFun p D = loopValue φ g w := by
  obtain ⟨d, m, q, i, L, hmq, hi, hL⟩ := exists_expansion
    (X := bunStack X (LanglandsStatement.hopfGroup k H)) p
  obtain ⟨s, hs, hsq⟩ := hC q.map (fun a => ⟨i a, hi.section_apply a⟩) hi.mul_eq_zero d.torsor
    (E.frame ≫ q.torsor.hom) (by
      rw [Category.assoc, q.torsor.isPullback.w, reassoc_of% E.frame_proj]
      exact (C.discMap.naturality q.map.op).symm)
  let F := Glueing.ofFrame d s hs
  obtain ⟨g, w, h⟩ := exists_value_eq_loopValue hR E (F.restrictHom E q hsq.symm)
    (i := CommAlgCat.ofHom i) hi (hL D).1
  refine ⟨g, w, fun φ => (φ.toFun_eq hmq fun a => ((hL D).2 a).symm).trans (Eq.trans ?_ (h φ))⟩
  refine Eq.trans ?_ (toFun_hom φ F (F.restrictHom E q hsq.symm) (L D))
  exact φ.toFun_eq (m := 𝟙 d) ((Category.id_comp _).trans (F.hom_restrictHom E q hsq.symm))
    fun a => rfl

/-- **A covector is determined by its values on loops.** -/
theorem eq_of_loopValue_eq (hC : C.LiftsFrames (LanglandsStatement.hopfGroup k H))
    (hR : C.IsRigid (LanglandsStatement.hopfGroup k H)) {E : Glueing P}
    {φ φ' : Covector (X := bunStack X (LanglandsStatement.hopfGroup k H)) E.toBun}
    (h : ∀ g w, loopValue φ g w = loopValue φ' g w) : φ = φ' :=
  Covector.ext_apply fun b p D => by
    obtain ⟨g, w, hg⟩ := exists_toFun_eq_loopValue hC hR E p D
    rw [hg, hg, h]

end Glueing

end ClassicalLanglands

end
