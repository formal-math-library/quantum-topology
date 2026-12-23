import Canon.LanglandsStatement.RankOne.Poincare.Laws
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.LineBundleInvariance
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ZeroSheafPoint

/-!
# Restrictions of a Poincaré bundle are eigen line bundles

The restriction of a Poincaré bundle to a point `σ` of the stack of local systems is a line
bundle on `Pic_dR`, and along the Abel–Jacobi map it restricts to the local system of `σ`.

## Main results

* `LanglandsStatement.HasPoincareLaws.nonempty_iso_bundleOfPoint`: so is every sheaf isomorphic
  to it.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {W X X' Y : Prestack k}

omit [Algebra ℚ k] in
/-- The inclusion of a slice of a product commutes with a map of the second factors. -/
theorem prod.slice_comm (σ : point k ⟶ X) (α : W ⟶ Y) :
    α ≫ prod.lift (toPoint Y ≫ σ) (𝟙 Y) =
      prod.lift (toPoint W ≫ σ) (𝟙 W) ≫ prod.map (𝟙 X) α := by
  have hpt : ∀ {V : Prestack k} (g : V ⟶ point k), g = toPoint V := fun g => by
    ext1
    ext1
    exact (Category.comp_id _).symm.trans (Hom.points_proj g)
  have hfst : ∀ {V A B : Prestack k} (f : V ⟶ A) (g : V ⟶ B),
      prod.lift f g ≫ prod.fst A B = f := fun _ _ =>
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.lift_fst _ _ _))
  have hsnd : ∀ {V A B : Prestack k} (f : V ⟶ A) (g : V ⟶ B),
      prod.lift f g ≫ prod.snd A B = g := fun _ _ =>
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.lift_snd _ _ _))
  have hext : ∀ {V A B : Prestack k} (f g : V ⟶ Prestack.prod A B),
      f ≫ prod.fst A B = g ≫ prod.fst A B → f ≫ prod.snd A B = g ≫ prod.snd A B → f = g :=
    fun {_ A B} f g h₁ h₂ => ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      (Limits.pullback.hom_ext (congrArg (fun m : _ ⟶ A => Hom.points m) h₁)
        (congrArg (fun m : _ ⟶ B => Hom.points m) h₂)))
  refine hext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, hfst, prod.map, hfst, Category.comp_id, hfst,
      ← Category.assoc, hpt (α ≫ toPoint Y)]
  · rw [Category.assoc, Category.assoc, hsnd, prod.map, hsnd, Category.comp_id, ← Category.assoc,
      hsnd, Category.id_comp]

/-- Two pullbacks in a row are the pullback along the composite. -/
theorem underlyingPullback_underlyingPullback (a : W ⟶ X) (l : X ⟶ Y)
    (P : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    (underlyingPullback a).app (op ⦋0⦌) ((underlyingPullback l).app (op ⦋0⦌) P) =
      (underlyingPullback (a ≫ l)).app (op ⦋0⦌) P := by
  rw [← NatTrans.comp_app_apply, underlyingPullback_comp a l]

/-- Isomorphisms of sheaves are carried along a commutative square of pullbacks. -/
theorem nonempty_iso_pullback_of_square {a : W ⟶ X} {l : X ⟶ X'} {l' : W ⟶ Y} {m : Y ⟶ X'}
    (h : a ≫ l = l' ≫ m) {P : (QCoh X' : SSet.{u + 1}) _⦋0⦌}
    {d : (QCoh X : SSet.{u + 1}) _⦋0⦌} {M : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (e : hoObj d ≅ hoObj ((underlyingPullback l).app (op ⦋0⦌) P))
    (i : hoObj ((underlyingPullback m).app (op ⦋0⦌) P) ≅ hoObj M) :
    Nonempty (hoObj ((underlyingPullback a).app (op ⦋0⦌) d) ≅
      hoObj ((underlyingPullback l').app (op ⦋0⦌) M)) := by
  have hcomp := (underlyingPullback_underlyingPullback a l P).trans
    ((congrArg (fun t => (underlyingPullback t).app (op ⦋0⦌) P) h).trans
      (underlyingPullback_underlyingPullback l' m P).symm)
  obtain ⟨e'⟩ := ZeroOnPoint.map_iso (underlyingPullback a) ⟨e⟩
  obtain ⟨i'⟩ := ZeroOnPoint.map_iso (underlyingPullback l') ⟨i⟩
  rw [hcomp] at e'
  exact ⟨e' ≪≫ i'⟩

/-- Restrictions to a slice of a product are carried along a map of the second factors. -/
theorem nonempty_iso_slice (σ : point k ⟶ X) (α : W ⟶ Y)
    {P : (QCoh (Prestack.prod X Y) : SSet.{u + 1}) _⦋0⦌} {d : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {M : (QCoh (Prestack.prod X W) : SSet.{u + 1}) _⦋0⦌}
    (e : hoObj d ≅ hoObj ((underlyingPullback
      (prod.lift (toPoint Y ≫ σ) (𝟙 Y))).app (op ⦋0⦌) P))
    (i : hoObj ((underlyingPullback (prod.map (𝟙 X) α)).app (op ⦋0⦌) P) ≅ hoObj M) :
    Nonempty (hoObj ((underlyingPullback α).app (op ⦋0⦌) d) ≅
      hoObj ((underlyingPullback (prod.lift (toPoint W ≫ σ) (𝟙 W))).app (op ⦋0⦌) M)) :=
  nonempty_iso_pullback_of_square (prod.slice_comm σ α) e i

end SatakeTheory.RankOne.DerivedGeometry.Prestack

namespace SatakeTheory.RankOne.LanglandsStatement

open _root_.LanglandsStatement
open ClassicalLanglands

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : Over (Spec (CommRingCat.of k))}
  {Z : Prestack k} {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {P : (Prestack.QCoh (Prestack.prod (LanglandsStatement.localSystems X Z)
     (picardPrestack X).deRham) :
    SSet.{u + 1}) _⦋0⦌}

/-- A sheaf on `Pic_dR` isomorphic to the restriction of a Poincaré bundle at `σ` is a line bundle,
and its pullback along the Abel–Jacobi map is the local system of `σ`. -/
theorem HasPoincareLaws.nonempty_iso_bundleOfPoint (hP : HasPoincareLaws L a m P)
    (σ : Prestack.point k ⟶ LanglandsStatement.localSystems X Z)
    {d : (Prestack.QCoh (picardPrestack X).deRham : SSet.{u + 1}) _⦋0⦌}
    (e : hoObj d ≅ hoObj ((Prestack.underlyingPullback (Prestack.prod.lift
      (Prestack.toPoint (picardPrestack X).deRham ≫ σ) (𝟙 (picardPrestack X).deRham))).app _ P)) :
    Prestack.IsLineBundle _ d ∧ Nonempty (hoObj ((Prestack.underlyingPullback
      (ClassicalPrestack.deRhamMap a : schemeDeRham X ⟶ _)).app _ d) ≅
        hoObj (bundleOfPoint L σ)) := by
  obtain ⟨i⟩ := hP.2.1
  exact ⟨(hP.1.pullback _).of_iso e, Prestack.nonempty_iso_slice σ _ e i⟩

end SatakeTheory.RankOne.LanglandsStatement
