import Canon.Lemmas.LanglandsSpectral.RK1.Rigidity.Proofs.SchemeClasses
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.CurveClass

/-!
# Classes of degree two on a smooth proper scheme are nilpotent

On the de Rham prestack of a smooth proper scheme of dimension `d` the classes above twice the
dimension vanish.  So the power `d + 1` of a class of degree two is zero, and so is that of its
pullbacks.  Vanishing powers are the same for a class and its composites with isomorphisms.

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Stacks Project, Tag 0FGS, axiom (A)(c).

## Main results

* `SatakeTheory.Tori.classPower_colourClass_pullback_eq_zero`.
* `SatakeTheory.Tori.classPower_colourClass_eq_zero_of_comp_iso`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations CommDGAlgCat DerivedGeometry DerivedGeometry.Prestack
open AlgebraicGeometry LanglandsSpectral LanglandsSpectral.RankOne ClassicalLanglands
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.Tori

/-- A power of a class vanishes if that of its composite with isomorphisms does. -/
theorem classPower_eq_zero_of_comp_iso {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] {T T' : C} (a : 𝟙_ C ≅ 𝟙_ C) (x : 𝟙_ C ⟶ T) (b : T ≅ T') {n : ℕ}
    (h : classPower (a.hom ≫ x ≫ b.hom) n = 0) : classPower x n = 0 := by
  let σ : (𝟭 C).obj T ≅ T' := b ≪≫ (λ_ T').symm ≪≫ whiskerRightIso a T' ≪≫ λ_ T'
  have hσ : a.hom ≫ x ≫ b.hom = ε (𝟭 C) ≫ (𝟭 C).map x ≫ σ.hom :=
    (comp_eq_comp_unitAction a (x ≫ b.hom)).trans (by simp [σ])
  rw [hσ, classPower_map] at h
  rw [← cancel_mono (mapRightPower (𝟭 C) σ n).hom, zero_comp]
  simpa using h

section Vanishing

attribute [local instance] DivisionRing.toRatAlgebra RK1.quasicategory_hoSheaves
  RK1.preadditive_hoSheaves RK1.hasShift_hoSheaves

variable {k : Type u} [Field k] [CharZero k]
  (W : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) [IsProper W.hom] (d : ℕ)
  [SmoothOfRelativeDimension d W.hom]

/-- Classes above twice the dimension vanish on the de Rham prestack of a smooth proper scheme. -/
theorem eq_zero_of_pointClass_gt {n : ℤ} (hn : 2 * d < n)
    (e : unitSheaf (ClassicalPrestack.deRham (k := k) (schemePrestack W)) ⟶
      (hoPullback (toPoint (ClassicalPrestack.deRham (k := k) (schemePrestack W)))).obj
        ((unitSheaf (Prestack.point k))⟦n⟧)) : e = 0 := by
  lift n to ℕ using by omega
  let Y := ClassicalPrestack.deRham (k := k) (schemePrestack W)
  have : Smooth W.hom := SmoothOfRelativeDimension.smooth (n := d) _
  have := isIso_proj_deRham_point k
  let p := Prestack.point k
  let b : p ⟶ deRham p := ObjectProperty.homMk (Over.homMk (p.proj ≫ inv (deRham p).proj)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans
      (Category.comp_id _))))
  obtain ⟨i⟩ := RK1.nonempty_iso_hoPullback_shift b n
  let j := (hoPullback (toPoint Y)).mapIso i.symm ≪≫
    eqToIso (Functor.congr_obj (hoPullback_comp (toPoint Y) b) _).symm
  exact (cancel_mono j.hom).1
    ((class_eq_zero_of_lt W (toPoint Y ≫ b) d (by omega) (e ≫ j.hom)).trans zero_comp.symm)

end Vanishing

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))
  {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}

/-- **Classes of degree two on a smooth proper scheme are nilpotent.** -/
theorem classPower_colourClass_eq_zero (W : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    [IsProper W.hom] (d : ℕ) [SmoothOfRelativeDimension d W.hom]
    (i : letI := RK1.hasShift_hoSheaves (Prestack.point k);
      L ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
    (σ : unitSheaf (ClassicalPrestack.deRham (k := k) (schemePrestack W)) ⟶
      (hoPullback (toPoint (ClassicalPrestack.deRham (k := k) (schemePrestack W)))).obj L) :
    classPower (colourClass hm σ) (d + 1) = 0 := by
  let Y := ClassicalPrestack.deRham (k := k) (schemePrestack W)
  let := RK1.hasShift_hoSheaves (Prestack.point k)
  obtain ⟨iY⟩ := nonempty_colourFromPoint_iso_shift hm i Y
  obtain ⟨j⟩ := nonempty_colourFromPoint_iso_shift hm
    (Iso.refl ((unitSheaf (Prestack.point k))⟦(2 * (d + 1 : ℕ) : ℤ)⟧)) Y
  let r := rightPowerShift iY (d + 1) ≪≫ j.symm
  obtain ⟨e, he⟩ := (colourClass_bijective hm).2 (classPower (colourClass hm σ) (d + 1) ≫ r.hom)
  rw [eq_zero_of_pointClass_gt W d (by omega) e, (colourClass_eq_zero_iff hm).2 rfl] at he
  exact (cancel_mono r.hom).1 (he.symm.trans zero_comp.symm)

/-- Pullbacks of nilpotent classes are nilpotent. -/
theorem classPower_colourClass_pullback_eq_zero {V Y : Prestack k} (f : V ⟶ Y)
    {σ : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L} {n : ℕ}
    (h : classPower (colourClass hm σ) n = 0) :
    classPower (colourClass hm (RK1.pointClassPullback f σ)) n = 0 := by
  rw [colourClass_pullback]
  refine (classPower_map (pullbackColourMap hm f) (colourClass hm σ)
    ((pullbackColourMapOfEq hm (toPoint_ext (f ≫ toPoint Y) (toPoint V))).symm.app _) n).trans ?_
  rw [h, Functor.map_zero, zero_comp, comp_zero]

/-- Classes are nilpotent if their composites with isomorphisms are. -/
theorem classPower_colourClass_eq_zero_of_comp_iso {Y : Prestack k} (a : unitSheaf Y ≅ unitSheaf Y)
    (e : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L)
    (b : (hoPullback (toPoint Y)).obj L ≅ (hoPullback (toPoint Y)).obj L) {n : ℕ}
    (h : classPower (colourClass hm (a.hom ≫ e ≫ b.hom)) n = 0) :
    classPower (colourClass hm e) n = 0 := by
  let i := colourUnit hm Y
  let j := eqToIso (hoToColours_obj_hoPullback hm (toPoint Y) L)
  refine classPower_eq_zero_of_comp_iso (i ≪≫ (hoToColours hm Y).mapIso a ≪≫ i.symm) _
    (j ≪≫ (hoToColours hm Y).mapIso b ≪≫ j.symm) ?_
  convert h using 2
  simp [colourClass, i, j]

end SatakeTheory.Tori

end
