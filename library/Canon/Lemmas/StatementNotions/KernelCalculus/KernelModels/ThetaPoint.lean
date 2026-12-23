/-
The dots at the transforms of the point by a cap, with short kernel checks.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.ObstructionShift
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.Vanishing
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.Theta
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Deformation.FlatSections
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Deformation.ProjectiveReduction
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.BubbleBasics
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.CapPoint

/-!
# The dots at the transforms of the point by a cap

A sheaf on the line of a cap has no flat lift in a direction with `c 0 ≠ c 1`, and twists of such
sheaves are of the same kind.  The dots commute with shifts, so the dot of such a direction is not
zero at the transform by a cap of any shift and twist of the structure sheaf of the point.

## Main results

* `KernelCalculus.KhovanovStudies.KernelModels.deformedTheta_capTransform_pointObject_ne_zero`
-/

noncomputable section

open DualNumber TrivSqZeroExt AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram CategoryTheory Limits

open CategoryTheory.Linear CategoryTheory.Linear.RightModule

open CautisKamnitzer KernelCalculus.CautisKamnitzer

namespace KernelCalculus.KhovanovStudies.KernelModels

open KernelCalculus

attribute [local instance] wordOrder

/-- A natural transformation vanishes at isomorphic objects together. -/
theorem natTrans_app_eq_zero_of_iso {C D : Type*} [Category C] [Category D] [HasZeroMorphisms D]
    {F G : C ⥤ D} (α : F ⟶ G) {X Y : C} (e : X ≅ Y) (h : α.app X = 0) : α.app Y = 0 := by
  rw [← cancel_epi (F.map e.hom), α.naturality, h, zero_comp, comp_zero]

section Thickening

universe v v' u u' wd

/-- A vanishing obstruction at an object in degree zero gives a flat lift, read on the derived
category.  The statement is for any thickening, so that the kernel compares nothing concrete. -/
theorem hasFlatLift_of_obstruction_single_eq_zero {B : Type u} [Category.{v} B] [Abelian B]
    [HasDerivedCategory.{wd} B] {B' : Type u'} [Category.{v'} B'] [Abelian B']
    {𝔗 : SquareZeroThickening B B'} (𝔠 : 𝔗.Cover) (Td : DerivedCategory B ⥤ DerivedCategory B)
    (e : DerivedCategory.Q ⋙ Td ≅ (𝔗.mapComplexes (ComplexShape.up ℤ)).T ⋙ DerivedCategory.Q)
    (N : B) [Projective (𝔗.red.obj (𝔠.F.obj (𝔗.i.obj N)))]
    (h : ((𝔠.mapComplexes (ComplexShape.up ℤ)).obstruction Td e).app
      ((DerivedCategory.singleFunctor B 0).obj N) = 0) :
    𝔗.HasFlatLift N := by
  let P := (𝔠.mapComplexes (ComplexShape.up ℤ)).presentation
    ((CochainComplex.singleFunctor B 0).obj N)
  have hQ : ((𝔠.mapComplexes (ComplexShape.up ℤ)).obstruction Td e).app
      (DerivedCategory.Q.obj ((CochainComplex.singleFunctor B 0).obj N)) = 0 :=
    natTrans_app_eq_zero_of_iso _ ((DerivedCategory.singleFunctorIsoCompQ B 0).app N) h
  rw [SquareZeroThickening.Cover.obstruction_app _ Td e P,
    Preadditive.IsIso.comp_right_eq_zero] at hQ
  exact 𝔠.hasFlatLift_of_classNatTrans_eq_zero N hQ

end Thickening

section ShiftTwist

/-- A transformation that detects shifts and is not zero at a twisted object is not zero at the
value of a transform at a shift and twist.  The functors come with equations, so that the kernel
compares the spellings of the arguments only. -/
theorem app_obj_shiftTwist_ne_zero {K₀ DX DY B : Type*} [Category K₀] [Category DX] [Category DY]
    [Category B] [HasShift DX ℤ] [HasShift DY ℤ] [HasZeroMorphisms DY] {FM₂ FM : K₀ ⥤ DX ⥤ DY}
    (hFM : FM₂ = FM) {K : K₀} (F : DX ⥤ DY) (hF : F = FM.obj K) [F.CommShift ℤ]
    {TX : DX ⥤ DX} {TY : DY ⥤ DY} [TY.CommShift ℤ]
    (α : FM₂ ⋙ (Functor.whiskeringLeft _ _ _).obj TX ≅
      FM₂ ⋙ (Functor.whiskeringRight _ _ _).obj TY)
    {s : ℤ} (Sh : DX ⥤ DX) (hSh : Sh = shiftFunctor DX s ⋙ TX) {O O' : DX} (hO : O' = O) {P : DX}
    (hP : P = Sh.obj O') {A : DY} (hA : A = F.obj P)
    {S : B ⥤ DY} {T₀ : B ⥤ B} {M : B} (f : (FM₂.obj K).obj O ≅ S.obj M)
    (β : S ⋙ TY ≅ T₀ ⋙ S) {G G' : DY ⥤ DY} (θ : G ⟶ G')
    (hs : ∀ A, θ.app (A⟦s⟧) = 0 → θ.app A = 0) (hne : θ.app (S.obj (T₀.obj M)) ≠ 0) :
    θ.app A ≠ 0 := by
  subst hFM hSh hA hP hO
  intro h
  let a : F.obj ((shiftFunctor DX s ⋙ TX).obj O') ≅ TY.obj (F.obj (O'⟦s⟧)) :=
    (eqToIso hF).app _ ≪≫ (α.app K).app (O'⟦s⟧) ≪≫ TY.mapIso ((eqToIso hF.symm).app _)
  let g := a ≪≫ TY.mapIso ((F.commShiftIso s).app O' ≪≫
      (shiftFunctor _ s).mapIso ((eqToIso hF).app O' ≪≫ f)) ≪≫
    (TY.commShiftIso s).app _ ≪≫ (shiftFunctor _ s).mapIso (β.app M)
  exact hne (hs _ (natTrans_app_eq_zero_of_iso θ g h))

end ShiftTwist

variable {N : ℕ} {hn : 2 < N} {c : Fin 2 → ℂ} {d : ℤ} {w : Fin 2 → ℤ}
  {M : (chartDiagram hn.le d w).Modules} {a b : Fin 2}

/-- **A sheaf on the line of a cap has no flat lift.** -/
theorem not_hasFlatLift (hc : c 0 ≠ c 1) (hM : IsCapLineSheaf hn M a b) (hab : a ≠ b) :
    ¬(deformedThickening hn c d w).HasFlatLift M := by
  rintro ⟨X, π, h, hπ, hex, hX⟩
  let hη := isPrincipalThickening_chartDeformation hn c d w
  have hsurj : ∀ U, Function.Surjective (totMap U π) := fun U =>
    (ModuleCat.epi_iff_surjective ((totFunctor U).map π)).1 inferInstance
  refine hc (hM.eq_of_lift (c := c) (Mt := X) π hsurj
    (fun U x hx => ?_) hab fun U x hx => ?_)
  · obtain ⟨z, hz⟩ := hη.exists_smul_eq_of_exact π h hex U x hx
    exact ⟨z, hz.symm⟩
  · obtain ⟨z, hz⟩ := hη.exists_smul_eq_of_isFlat hX U x hx
    exact ⟨z, hz.symm⟩

/-- The dot does not vanish at such a sheaf. -/
theorem deformedTheta_single_ne_zero (hc : c 0 ≠ c 1) (hM : IsCapLineSheaf hn M a b)
    (hab : a ≠ b) :
    (deformedTheta hn c d w).app ((DerivedCategory.singleFunctor _ 0).obj M) ≠ 0 := fun h =>
  have : Projective ((deformedThickening hn c d w).red.obj
      ((deformedFreeCover hn c d w).F.obj ((deformedThickening hn c d w).i.obj M))) :=
    (isPrincipalThickening_chartDeformation hn c d w).projective_redFunctor_freeCover _
  not_hasFlatLift hc hM hab (hasFlatLift_of_obstruction_single_eq_zero (deformedFreeCover hn c d w)
    ((chartDiagram hn.le d w).derivedTwist (-d)) (deformedTwistFactors hn c d w) M h)

/-- **A twist of a sheaf on the line of a cap is one.** -/
theorem isCapLineSheaf_twist (hM : IsCapLineSheaf hn M a b) (t : ℤ) :
    IsCapLineSheaf hn (((chartDiagram hn.le d w).twist t).obj M) a b := by
  let e (U : ChartSet 2) := LinearEquiv.ofBijective (shiftTot t M U) (bijective_shiftTot t M U)
  have he (U : ChartSet 2) (r : (chartDiagram hn.le d w).ring U) x :
      e U (r • x) = r • e U x := shiftTot_act t M U r x
  have hres {U V : ChartSet 2} (h : U ≤ V) (g : Tot M U) :
      e V (totRes _ h ((e U).symm g)) = totRes M h g :=
    (shiftTot_totRes t M h _).trans (congrArg (totRes M h) ((e U).apply_symm_apply g))
  obtain ⟨ga, gb, hya, hyb, hga, hgb, ⟨u, hu⟩, hgen, hann⟩ := hM
  refine ⟨(e _).symm ga, (e _).symm gb, ?_, ?_, fun m => ?_, fun m => ?_, ⟨u, ?_⟩, fun m => ?_,
    fun r hr => hann r ?_⟩
  · exact (e _).injective (by rw [he, LinearEquiv.apply_symm_apply, hya, map_zero])
  · exact (e _).injective (by rw [he, LinearEquiv.apply_symm_apply, hyb, map_zero])
  · obtain ⟨r, hr⟩ := hga (e _ m)
    exact ⟨r, (e _).injective (by rw [he, LinearEquiv.apply_symm_apply, hr])⟩
  · obtain ⟨r, hr⟩ := hgb (e _ m)
    exact ⟨r, (e _).injective (by rw [he, LinearEquiv.apply_symm_apply, hr])⟩
  · exact (e _).injective (by rw [he, hres, hres, hu])
  · obtain ⟨r, hr⟩ := hgen (e _ m)
    exact ⟨r, (e _).injective (by rw [he, hres, hr])⟩
  · rw [← hres, ← he, hr, map_zero]

variable (hn) (d w)

/-- A dot that vanishes at a shift vanishes at the object. -/
theorem deformedTheta_app_eq_zero_of_shift (k : ℤ)
    {A : DerivedCategory (chartDiagram hn.le d w).Modules}
    (h : (deformedTheta hn c d w).app (A⟦k⟧) = 0) : (deformedTheta hn c d w).app A = 0 := by
  let T := (deformedThickening hn c d w).T
  let θ := ((deformedFreeCover hn c d w).mapComplexes (ComplexShape.up ℤ)).obstruction
    T.mapDerivedCategory T.mapDerivedCategoryFactors
  have hs : θ.app (A⟦k⟧) = (θ.app A)⟦k⟧' ≫
      (shiftFunctorComm _ (2 : ℤ) k).hom.app (T.mapDerivedCategory.obj A) ≫
        (shiftFunctor _ (2 : ℤ)).map ((T.mapDerivedCategory.commShiftIso k).inv.app A) :=
    SquareZeroThickening.Cover.obstruction_shift (deformedThickening hn c d w) _
      T.mapDerivedCategoryFactors k A
  have h0 : (shiftFunctor _ k).map (θ.app A) = 0 :=
    Preadditive.IsIso.comp_right_eq_zero _ _ |>.1 (hs.symm.trans h)
  exact (shiftFunctor _ k).map_injective (h0.trans ((shiftFunctor _ k).map_zero _ _).symm)

variable (hc : c 0 ≠ c 1) (s t : ℤ)

include hc

/-- **The dot of a direction with `c 0 ≠ c 1` is not zero at the transform by a cap of a shift and
a twist of the point.** -/
theorem deformedTheta_capTransform_pointObject_ne_zero :
    (deformedTheta hn c 2 w).app
      ((capTransform w (Nat.zero_le N) (show 0 + 2 ≤ N from hn.le) 0).obj
        (pointObject w N s t)) ≠ 0 := by
  obtain ⟨f⟩ := nonempty_capKernel_point_iso hn w ⟨Finset.univ, Finset.univ_nonempty⟩
  exact app_obj_shiftTwist_ne_zero (FM := fourierMukai (chartDiagram (Nat.zero_le N) 2 w)
      (chartDiagram (show 0 + 2 ≤ N from hn.le) 2 w))
    (FM₂ := fourierMukai (chartDiagram (Nat.zero_le N) 2 w) (chartDiagram hn.le 2 w))
    (K := capKernel w (Nat.zero_le N) (show 0 + 2 ≤ N from hn.le) (0 : Fin 1)) rfl
    (capTransform w (Nat.zero_le N) (show 0 + 2 ≤ N from hn.le) 0) rfl
    (fourierMukaiObjectTwistIso t (chartDiagram (Nat.zero_le N) 2 w) (chartDiagram hn.le 2 w))
    ((chartDiagram (Nat.zero_le N) 2 w).shiftTwist s t) rfl
    (O := (DerivedCategory.singleFunctor (chartDiagram (Nat.zero_le N) 2 w).Modules 0).obj
      (unitSheaf (chartDiagram (Nat.zero_le N) 2 w)))
    (O' := unitObject (chartDiagram (Nat.zero_le N) 2 w)) rfl (P := pointObject w N s t) rfl
    (A := (capTransform w (Nat.zero_le N) (show 0 + 2 ≤ N from hn.le) 0).obj
      (pointObject w N s t)) rfl f
    (derivedTwistSingleIso (chartDiagram hn.le 2 w) t 0) (deformedTheta hn c 2 w)
    (fun _ => deformedTheta_app_eq_zero_of_shift hn 2 w s)
    (deformedTheta_single_ne_zero hc
      (isCapLineSheaf_twist (isCapLineSheaf_capSheaf hn (show (0 : Fin 2) ≠ 1 by decide)) t)
      (by decide))

end KernelCalculus.KhovanovStudies.KernelModels

end
