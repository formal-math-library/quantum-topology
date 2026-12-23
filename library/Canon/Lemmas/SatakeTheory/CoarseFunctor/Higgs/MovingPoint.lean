import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.ResidueForm

/-!
# Deformations that are constant off a moving point

A bundle on a curve may be deformed together with a point, such that the deformation is constant off
the point.  The value of a covector on it is given by the residue form at the point.

## Main results

* `SatakeTheory.CoarseFunctor.DiscCover.deformationValue_eq_loopValue`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open scoped MonObj

namespace SatakeTheory.CoarseFunctor.DiscCover

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))} [QuasiCompact X.hom]
  {R : CommAlgCat.{u} k} {C : DiscCover (X ⊗ testScheme R)}
  {C' : DiscCover (X ⊗ testScheme (dual R))} (φ : Hom (X ◁ testHom (dualι R)) C' C)

/-- A cover over the dual numbers that is constant off a point, as a change of the constant one. -/
abbrev Hom.toThick : Hom (X ◁ testHom (𝟙 (dual R))) C' C.thick :=
  φ.lift _ (by rw [whiskerLeft_testHom_comp, Category.comp_id])

variable {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C.off} {τ : C.punctured ⟶ P.tot}
  (T₀ : C.Glued P τ) (hτ : τ ≫ P.proj = C.toOff)
  (ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R T₀.torsor))
  {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C'.off} {κ : C'.punctured ⟶ Q.tot}
  (T : C'.Glued Q κ)

/-- **The value of a covector on a deformation that is constant off a moving point** is that on the
loop by which the frames on the discs differ. -/
theorem deformationValue_eq_loopValue (hκ : κ ≫ Q.proj = C'.toOff) (m : MapOver φ.off Q P)
    {γ : C.thick.punctured ⟶ (Spec (.of H)).asOver (Spec (.of k))}
    (hγ : C.closed.punctured ≫ γ = 1)
    (hm : κ ≫ m.hom = lift (φ.punctured ≫ τ) (φ.toThick.punctured ≫ γ) ≫ P.act)
    (n : MapOver (X ◁ testHom (dualπ R)) T₀.torsor T.torsor) {o : C.off ⟶ C'.off}
    (ho : o ≫ C'.offι = C.offι ≫ X ◁ testHom (dualπ R)) (m₀ : MapOver o P Q)
    (hm₀ : m₀.hom ≫ m.hom = 𝟙 _) (hn : T₀.off.hom ≫ n.hom = m₀.hom ≫ T.off.hom) :
    deformationValue ξ n = loopValue T₀ hτ ξ hγ := by
  have := C.hasGlueCharts.1
  have : Mono C.offι := Over.mono_of_mono_left _
  have e : X ◁ testHom (𝟙 (dual R)) = 𝟙 _ := by simp [testHom]
  have e' : X ◁ testHom (dualπ R) ≫ X ◁ testHom (dualι R) = 𝟙 _ := by
    rw [whiskerLeft_testHom_comp, dualι_dualπ]
    simp [testHom]
  let T' := (exists_reglued_constant T₀ hτ hγ).choose
  have hn' := (exists_reglued_constant T₀ hτ hγ).choose_spec.choose_spec
  let m' : MapOver φ.toThick.off Q (P.pullback C.thickFst.off) :=
    (MapOver.ofPullback P C.thickFst.off).lift m φ.toThick.off (Hom.lift_off_fst _ _ _)
  have hm' : m'.hom ≫ P.pullbackFst C.thickFst.off = m.hom := MapOver.lift_hom_fst _ _ _ _
  refine deformationValue_eq_of_glued T₀ ξ T' T (n' :=
    (exists_reglued_constant T₀ hτ hγ).choose_spec.choose) (𝟙 _) (Category.id_comp _)
      φ.toThick m' 1 ?_ hκ hn' hn ?_
  · rw [MonObj.comp_one, (P.pullback C.thickFst.off).action.act_one_point]
    refine (P.isPullback_pullbackFst C.thickFst.off).hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans (((congrArg (κ ≫ ·) hm').trans hm).trans ?_)
      refine Eq.trans ?_ ((congrArg (φ.toThick.punctured ≫ ·)
        (act_lift_mapOver (MapOver.ofPullback P _) _ _)).trans (Category.assoc _ _ _).symm).symm
      rw [comp_lift]
      refine congrArg (fun a => lift a _ ≫ P.act) ?_
      refine Eq.trans ?_ (congrArg (φ.toThick.punctured ≫ ·) (constantFrame_fst hτ)).symm
      rw [← Category.assoc, Hom.lift_punctured_fst]
    · rw [Category.assoc, m'.isPullback.w, ← Category.assoc, hκ, Category.assoc, act_lift_proj,
        constantFrame_proj, φ.toThick.punctured_comp_toOff]
  · refine (P.isPullback_pullbackFst C.thickFst.off).hom_ext ?_ ?_
    · rw [Category.assoc, hm', constantMap_fst, hm₀]
    · rw [Category.assoc, m'.isPullback.w, ← Category.assoc, m₀.isPullback.w,
        (constantMap P).isPullback.w, Category.assoc]
      refine congrArg (P.proj ≫ ·) (off_hom_ext ?_ ?_)
      · rw [Category.assoc, Hom.lift_off_fst, closed_comp_thickFst.1, ← cancel_mono C.offι,
          Category.assoc, φ.off_comp, reassoc_of% ho, e', Category.comp_id, Category.id_comp]
      · rw [Category.assoc, Hom.off_comp, Hom.off_comp, ← ho, e, Category.comp_id]

end SatakeTheory.CoarseFunctor.DiscCover

end
