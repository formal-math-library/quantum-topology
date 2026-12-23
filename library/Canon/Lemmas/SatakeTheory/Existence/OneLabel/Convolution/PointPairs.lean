import Canon.DerivedGeometry.SchemePoints

/-!
# Points of products of schemes

## Main definitions

* `SatakeTheory.liftPoints`: pairs of natural points.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace SatakeTheory

variable {k : Type u} [CommRing k] {F : CommAlgCat.{u} k ⥤ Type u}
  {Y Z W : Over (Spec (CommRingCat.of k))}

/-- Pairs of natural points of two schemes. -/
def liftPoints (a : F ⟶ (Scheme.schemePoints (.of k)).obj Y)
    (b : F ⟶ (Scheme.schemePoints (.of k)).obj Z) :
    F ⟶ (Scheme.schemePoints (.of k)).obj (Y ⨯ Z) where
  app R := ↾fun x => prod.lift (a.app R x : _ ⟶ Y) (b.app R x : _ ⟶ Z)
  naturality R S f := ConcreteCategory.hom_ext _ _ fun x => by
    have h := ConcreteCategory.congr_hom (a.naturality f) x
    have h' := ConcreteCategory.congr_hom (b.naturality f) x
    exact (congrArg₂ prod.lift h h').trans (prod.comp_lift _ _ _).symm

/-- The first of a pair of points. -/
theorem liftPoints_fst (a : F ⟶ (Scheme.schemePoints (.of k)).obj Y)
    (b : F ⟶ (Scheme.schemePoints (.of k)).obj Z) :
    liftPoints a b ≫ (Scheme.schemePoints (.of k)).map prod.fst = a :=
  NatTrans.ext (funext fun R => ConcreteCategory.hom_ext _ _ fun x =>
    prod.lift_fst (a.app R x : (algSpec (.of k)).obj (op R) ⟶ Y) (b.app R x))

/-- The second of a pair of points. -/
theorem liftPoints_snd (a : F ⟶ (Scheme.schemePoints (.of k)).obj Y)
    (b : F ⟶ (Scheme.schemePoints (.of k)).obj Z) :
    liftPoints a b ≫ (Scheme.schemePoints (.of k)).map prod.snd = b :=
  NatTrans.ext (funext fun R => ConcreteCategory.hom_ext _ _ fun x =>
    prod.lift_snd (a.app R x : (algSpec (.of k)).obj (op R) ⟶ Y) (b.app R x))

/-- The pair of two images of points. -/
theorem map_lift_eq_liftPoints {N : F ⟶ (Scheme.schemePoints (.of k)).obj W} {q : W ⟶ Y}
    {q' : W ⟶ Z} {a : F ⟶ (Scheme.schemePoints (.of k)).obj Y}
    {b : F ⟶ (Scheme.schemePoints (.of k)).obj Z}
    (h : N ≫ (Scheme.schemePoints (.of k)).map q = a)
    (h' : N ≫ (Scheme.schemePoints (.of k)).map q' = b) :
    N ≫ (Scheme.schemePoints (.of k)).map (prod.lift q q') = liftPoints a b := by
  subst h h'
  exact NatTrans.ext (funext fun R => ConcreteCategory.hom_ext _ _ fun x =>
    prod.comp_lift (N.app R x : (algSpec (.of k)).obj (op R) ⟶ W) q q')

/-- The image of points under a composite. -/
theorem comp_map_comp {N : F ⟶ (Scheme.schemePoints (.of k)).obj W} {q : W ⟶ Y} {q' : Y ⟶ Z}
    {a : F ⟶ (Scheme.schemePoints (.of k)).obj Y} {b : F ⟶ (Scheme.schemePoints (.of k)).obj Z}
    (h : N ≫ (Scheme.schemePoints (.of k)).map q = a)
    (h' : a ≫ (Scheme.schemePoints (.of k)).map q' = b) :
    N ≫ (Scheme.schemePoints (.of k)).map (q ≫ q') = b := by
  rw [Functor.map_comp, reassoc_of% h, h']

section Triple

variable {a : F ⟶ (Scheme.schemePoints (.of k)).obj Y} {b : F ⟶ (Scheme.schemePoints (.of k)).obj Z}
  {c : F ⟶ (Scheme.schemePoints (.of k)).obj W}
  {N : F ⟶ (Scheme.schemePoints (.of k)).obj ((Y ⨯ Z) ⨯ W)}

/-- The first of three points. -/
theorem comp_map_fst_fst (h : N = liftPoints (liftPoints a b) c) :
    N ≫ (Scheme.schemePoints (.of k)).map (prod.fst ≫ prod.fst) = a := by
  subst h
  exact comp_map_comp (liftPoints_fst _ _) (liftPoints_fst _ _)

/-- The second of three points. -/
theorem comp_map_fst_snd (h : N = liftPoints (liftPoints a b) c) :
    N ≫ (Scheme.schemePoints (.of k)).map (prod.fst ≫ prod.snd) = b := by
  subst h
  exact comp_map_comp (liftPoints_fst _ _) (liftPoints_snd _ _)

/-- The third of three points. -/
theorem comp_map_snd (h : N = liftPoints (liftPoints a b) c) :
    N ≫ (Scheme.schemePoints (.of k)).map prod.snd = c := by
  subst h
  exact liftPoints_snd _ _

end Triple

end SatakeTheory

end
