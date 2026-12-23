import Canon.Lemmas.LanglandsTheory.Spherical.SectionMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.ResidueFormMaps

/-!
# Residue forms and functions on the open

The residue form of a covector of the stack of bundles vanishes on the tangent vectors of the group
over the functions on the open, conjugated by the transition between a frame on the open and one on
the disc: they come from automorphisms of the constant deformation on the open.

## Main result

* `SatakeTheory.CoarseFunctor.DiscCover.residueForm_off`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open DerivedGeometry.ClassicalPrestack
open scoped MonObj

namespace SatakeTheory.CoarseFunctor.DiscCover

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k} {C : DiscCover (X ⊗ testScheme R)}
  {Q Q₀ : CommAlgCat.{u} k} (r : R ⟶ Q) (u : C.punctured ⟶ testScheme Q)
  (hu : u ≫ testHom r = C.puncι ≫ snd X (testScheme R)) (r₀ : R ⟶ Q₀)
  [Algebra.FinitePresentation k H] [QuasiCompact X.hom]
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C.off} {τ : C.punctured ⟶ P.tot}
  (T₀ : C.Glued P τ) (hτ : τ ≫ P.proj = C.toOff)
  (ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R T₀.torsor))
  {u₀ : C.off ⟶ testScheme Q₀} (hu₀ : u₀ ≫ testHom r₀ = C.offι ≫ snd X (testScheme R)) (q : Q₀ ⟶ Q)
  (hr : r₀ ≫ q = r) (hq : u ≫ testHom q = C.toOff ≫ u₀)

include hu₀ hr hq in
/-- **The residue form vanishes on tangent vectors that come from the open**, conjugated by the
transition `g` between a section on the open and the frame. -/
theorem residueForm_off {t : C.off ⟶ P.tot} (ht : t ≫ P.proj = 𝟙 _) (g : Points k H Q)
    (hg : τ = lift (C.toOff ≫ t) (u ≫ groupPoint g) ≫ P.act) (v : tangentSpace k H Q₀) :
    residueForm r u hu T₀ hτ ξ (tangentAdjoint g⁻¹ (tangentBaseChange q.hom v)) = 0 := by
  have := flat_hopfGroup (k := k) (H := H)
  have := locallyOfFinitePresentation_hopfGroup (k := k) (H := H)
  have h₀ : (C.thickFst.off ≫ u₀) ≫ testHom r₀ =
      (C.thick.offι ≫ snd X (testScheme (dual R))) ≫ testHom (dualι R) := by
    rw [Category.assoc, hu₀, ← Category.assoc, Hom.off_comp, Category.assoc, whiskerLeft_snd,
      Category.assoc]
  let L : C.thick.off ⟶ (Spec (.of H)).asOver (Spec (.of k)) :=
    tangentLoop r₀ (C.thickFst.off ≫ u₀) (C.thick.offι ≫ snd X (testScheme (dual R))) h₀ v
  have hL : C.closed.off ≫ L = 1 := by
    refine (comp_tangentLoop _ _ _ _ _ _ rfl rfl).trans
      (tangentLoop_eq_one _ _ _ _ (e₀ := C.offι ≫ snd X (testScheme R)) ?_ _)
    rw [← Category.assoc, Hom.off_comp, Category.assoc, whiskerLeft_snd, Category.assoc]
  have hLv : loop r u hu (tangentBaseChange q.hom v) = C.thick.toOff ≫ L :=
    loop_baseChange r u hu r₀ q hr C.thick.toOff h₀
      (by rw [hq, ← Category.assoc, C.thickFst.punctured_comp_toOff, Category.assoc])
      (Category.assoc _ _ _).symm v
  -- the section of the constant deformation
  let t' : C.thick.off ⟶ (P.pullback C.thickFst.off).tot :=
    (P.isPullback_pullbackFst C.thickFst.off).lift (C.thickFst.off ≫ t) (𝟙 _)
      (by rw [Category.assoc, ht, Category.comp_id, Category.id_comp])
  have ht' : t' ≫ (P.pullback C.thickFst.off).proj = 𝟙 _ := IsPullback.lift_snd _ _ _ _
  have ht₁ : t' ≫ P.pullbackFst C.thickFst.off = C.thickFst.off ≫ t := IsPullback.lift_fst _ _ _ _
  obtain ⟨m, hm⟩ := LanglandsTheory.exists_mapOver_of_section (P := P) t' ht'
    (lift (C.thickFst.off ≫ t) L⁻¹ ≫ P.act)
    (by rw [act_lift_proj, Category.assoc, ht, Category.comp_id])
  refine loopValue_eq_zero T₀ hτ ξ (closed_loop r u hu _) m ?_ 1 ?_
  · have h₁ : t ≫ (constantMap P).hom = C.closed.off ≫ t' := by
      refine (P.isPullback_pullbackFst C.thickFst.off).hom_ext ?_ ?_
      · rw [Category.assoc, constantMap_fst, Category.assoc, ht₁, ← Category.assoc,
          closed_comp_thickFst.1, Category.comp_id, Category.id_comp]
      · rw [Category.assoc, (constantMap P).isPullback.w, ← Category.assoc, ht, Category.assoc, ht',
          Category.comp_id, Category.id_comp]
    refine congrArg MapOver.hom (LanglandsTheory.mapOver_ext_of_section (m := (constantMap P).comp m)
      (m' := MapOver.idMap P closed_comp_thickFst.1) t ht ?_)
    change t ≫ (constantMap P).hom ≫ m.hom = t ≫ 𝟙 _
    rw [reassoc_of% h₁, hm, comp_lift_assoc, ← Category.assoc, closed_comp_thickFst.1,
      GrpObj.comp_inv, hL, inv_one, P.action.act_one_point, Category.comp_id, Category.id_comp]
  · have h₁ : constantFrame hτ = lift (C.thick.toOff ≫ t')
        ((C.thickFst.punctured ≫ u) ≫ groupPoint g) ≫ (P.pullback C.thickFst.off).act := by
      refine (P.isPullback_pullbackFst C.thickFst.off).hom_ext ?_ ?_
      · refine (constantFrame_fst hτ).trans (Eq.trans ?_
          (act_lift_mapOver (MapOver.ofPullback P C.thickFst.off) _ _).symm)
        have h₂ : (C.thick.toOff ≫ t') ≫ (MapOver.ofPullback P C.thickFst.off).hom =
            C.thickFst.punctured ≫ C.toOff ≫ t := by
          refine (Category.assoc _ _ _).trans ((congrArg (C.thick.toOff ≫ ·) ht₁).trans ?_)
          rw [← Category.assoc, ← C.thickFst.punctured_comp_toOff, Category.assoc]
        rw [hg, comp_lift_assoc, h₂, Category.assoc]
      · rw [constantFrame_proj, act_lift_proj, Category.assoc, ht', Category.comp_id]
    have h₂ : (C.thickFst.punctured ≫ u) ≫ groupPoint g⁻¹ =
        ((C.thickFst.punctured ≫ u) ≫ groupPoint g)⁻¹ := by
      refine (inv_eq_of_mul_eq_one_right ?_).symm
      rw [← MonObj.comp_mul, ← groupPoint_mul, mul_inv_cancel, groupPoint_one, MonObj.comp_one]
    have h₃ : loop r u hu (tangentAdjoint g⁻¹ (tangentBaseChange q.hom v)) =
        ((C.thickFst.punctured ≫ u) ≫ groupPoint g)⁻¹ * (C.thick.toOff ≫ L) *
          ((C.thickFst.punctured ≫ u) ≫ groupPoint g) := by
      rw [loop, tangentLoop_tangentAdjoint, h₂, inv_inv]
      exact congrArg (_ * · * _) hLv
    rw [h₁, act_lift_mapOver, Category.assoc C.thick.toOff, hm, h₃, comp_lift_assoc,
      ← P.action.act_mul, ← P.action.act_mul, MonObj.comp_one, P.action.act_one_point, hg,
      comp_lift_assoc, GrpObj.comp_inv, ← Category.assoc C.thick.toOff C.thickFst.off,
      ← C.thickFst.punctured_comp_toOff, Category.assoc, Category.assoc]
    refine congrArg (lift _ · ≫ P.act) ?_
    group

end SatakeTheory.CoarseFunctor.DiscCover

end
