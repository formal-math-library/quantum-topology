import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToFunctor
import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.JointRoots
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.SchemeWindow

/-!
# Windows at all images of a point

Let a prestack in groupoids map to several others, which have windows in smooth schemes.  A smooth
scheme over these schemes is a window for families when points of the prestack with a root at each
image have a point of it, and when families of points of the windows over one of its points come
from points of the prestack.

## Main definitions

* `SatakeTheory.windowPoint`: the points of the schemes of the windows.
* `SatakeTheory.IsGluedWindow`: windows for families.
* `SatakeTheory.IsGluedWindow.toScheme`: the map to the scheme.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsTheory
  LanglandsTheory.CrystalPoint
open DerivedGeometry.ClassicalPrestack (toFunctor valueAt valueAt_naturality)

noncomputable section

namespace SatakeTheory

section Point

variable {k : Type u} [Field k] {S S' : ClassicalPrestack k} {X : Over (Spec (.of k))}
  (F : S.toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory)

/-- The point of a scheme of a morphism to its prestack. -/
def schemePoint (b : S.obj) : testScheme (S.p.obj b) ⟶ X :=
  valueAt (F := (Scheme.schemePoints (.of k)).obj X) F b

theorem testHom_comp_schemePoint {b b' : S.obj} (f : b ⟶ b') :
    testHom (S.p.map f) ≫ schemePoint F b = schemePoint F b' :=
  valueAt_naturality (F := (Scheme.schemePoints (.of k)).obj X) F f

theorem schemePoint_comp (G : S'.toBasedCategory ⥤ᵇ S.toBasedCategory) (b : S'.obj) :
    schemePoint (G.comp F) b = testHom (eqToHom (G.w_obj b)) ≫ schemePoint F (G.obj b) :=
  ClassicalPrestack.valueAt_comp (F := (Scheme.schemePoints (.of k)).obj X) G F b

/-- Equalities of algebras cancel. -/
theorem testHom_eqToHom_comp {R R' R'' : CommAlgCat.{u} k} (φ : R ⟶ R') (e : R' = R'')
    (x : testScheme R ⟶ X) :
    testHom (eqToHom e.symm) ≫ testHom (φ ≫ eqToHom e) ≫ x = testHom φ ≫ x := by
  subst e
  rw [eqToHom_refl, PuncturedDiscData.testHom_id, Category.id_comp, Category.comp_id]

/-- The point of the image of a point. -/
theorem testHom_comp_schemePoint_symm (b : S.obj) :
    testHom (eqToHom (F.w_obj b).symm) ≫ schemePoint F b = (F.obj b).2 :=
  (Functor.map_comp_apply ((Scheme.schemePoints (.of k)).obj X) _ _ _).symm.trans
    ((congrArg (fun f => ((Scheme.schemePoints (.of k)).obj X).map f (F.obj b).2)
      (eqToHom_trans _ _)).trans (Functor.map_id_apply _ _ _))

/-- Maps of points of a scheme keep their images. -/
theorem testHom_comp_snd_comp {a a' : (schemePrestack X).obj} (m : a ⟶ a')
    {Z : Over (Spec (.of k))} (f : X ⟶ Z) :
    testHom m.1 ≫ (show testScheme a.1 ⟶ X from a.2) ≫ f = a'.2 ≫ f :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) m.2)

theorem range_comp_left_subset {Y Z X : Over (Spec (CommRingCat.of k))} (f : Y ⟶ Z)
    {w : Z ⟶ X} {U : Set X.left} (h : Set.range w.left ⊆ U) : Set.range (f ≫ w).left ⊆ U :=
  fun _ ⟨q, e⟩ => e ▸ h ⟨f.left q, rfl⟩

theorem range_schemePoint_subset {b : S.obj} {U : Set X.left}
    (h : Set.range (F.obj b).2.left ⊆ U) : Set.range (schemePoint F b).left ⊆ U :=
  range_comp_left_subset (testHom (eqToHom (F.w_obj b))) h

end Point

variable {k : Type u} [Field k] {ι : Type} {Q : ClassicalPrestack k} {P : ι → ClassicalPrestack k}
  {β : ∀ i, (P i).baseCenter} (V : ∀ i, SchemeWindow (P i) (β i))
  (T : ∀ i, Q.toBasedCategory ⥤ᵇ (P i).toBasedCategory)

/-- The points with a root at each image. -/
@[reducible] def windowSource : ClassicalPrestack k :=
  jointSource T fun i => (V i).roots

/-- The image with its root. -/
@[reducible]
def toWindow (i : ι) : (windowSource V T).toBasedCategory ⥤ᵇ (V i).source.toBasedCategory :=
  toSource T (fun i => (V i).roots) i

variable {V T} in
/-- The point of the scheme of one window. -/
@[reducible] def windowPoint (i : ι) (b : (windowSource V T).obj) :
    testScheme ((windowSource V T).p.obj b) ⟶ (V i).scheme.obj :=
  schemePoint ((toWindow V T i).comp (V i).toScheme) b

/-- **Windows for families**: a scheme over those of the windows whose points are the families of
points of the windows that come from the prestack. -/
structure IsGluedWindow {W : Over (Spec (CommRingCat.of k))} (pr : ∀ i, W ⟶ (V i).scheme.obj) :
    Prop where
  /-- Points are given by their images. -/
  hom_ext {Z : Over (Spec (CommRingCat.of k))} {f g : Z ⟶ W} :
    (∀ i, f ≫ pr i = g ≫ pr i) → f = g
  /-- Points of the prestack with roots have a point. -/
  exists_point (b : (windowSource V T).obj) :
    ∃ w : testScheme ((windowSource V T).p.obj b) ⟶ W, ∀ i, w ≫ pr i = windowPoint i b
  /-- Points of the windows over one point come from a point of the prestack. -/
  exists_glue {R : CommAlgCat.{u} k} (w : testScheme R ⟶ W) (b : ∀ i, (V i).source.obj)
    (φ : ∀ i, (V i).source.p.obj (b i) ⟶ R)
    (h : ∀ i, testHom (φ i) ≫ schemePoint (V i).toScheme (b i) = w ≫ pr i) :
    ∃ (q : Q.obj) (e : R = Q.p.obj q) (g : ∀ i, (V i).toPoints.obj (b i) ⟶ (T i).obj q),
      ∀ i, (P i).p.map (g i) = φ i ≫ eqToHom (e.trans ((T i).w_obj q).symm)

namespace IsGluedWindow

variable {V T} {W : Over (Spec (CommRingCat.of k))} {pr : ∀ i, W ⟶ (V i).scheme.obj}
  (h : IsGluedWindow V T pr)

/-- The points of the scheme are natural. -/
theorem testHom_comp_choose {b b' : (windowSource V T).obj} (f : b ⟶ b') :
    testHom ((windowSource V T).p.map f) ≫ (h.exists_point b).choose =
      (h.exists_point b').choose :=
  h.hom_ext fun i => (Category.assoc _ _ _).trans ((congrArg _
    ((h.exists_point b).choose_spec i)).trans ((testHom_comp_schemePoint _ f).trans
      ((h.exists_point b').choose_spec i).symm))

/-- The map to the scheme. -/
def toScheme : (windowSource V T).toBasedCategory ⥤ᵇ (schemePrestack W).toBasedCategory :=
  toFunctor (F := (Scheme.schemePoints (.of k)).obj W) (fun b => (h.exists_point b).choose)
    h.testHom_comp_choose

/-- The point of the scheme lies over those of the windows. -/
theorem toScheme_comp (b : (windowSource V T).obj) (i : ι) :
    (show testScheme ((windowSource V T).p.obj b) ⟶ W from (h.toScheme.obj b).2) ≫ pr i =
      windowPoint i b :=
  (h.exists_point b).choose_spec i

end IsGluedWindow

end SatakeTheory

end
