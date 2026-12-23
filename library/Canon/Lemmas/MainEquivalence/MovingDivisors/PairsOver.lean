import Canon.DerivedGeometry.ClassicalStack

/-!
# Pairs of points over an affine scheme

Let `T₁` and `T₂` be prestacks over `B`, for instance bundles that are restricted to a part of a
curve, and let `b` be a point of `B` over an affine scheme `S`. The points of `T₁` and of `T₂` whose
images agree with `b` are pairs of points with the same image in `B`.

## Main definitions

* `SatakeTheory.MainEquivalence.affineBase`: an affine scheme as a prestack in groupoids.
* `SatakeTheory.MainEquivalence.fromBase`: algebras of points over it.
* `SatakeTheory.MainEquivalence.pairsOver`: the pairs.
-/

noncomputable section

universe u

open CategoryTheory Opposite
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {S : CommAlgCat.{u} k}

/-- The affine scheme of an algebra, as a prestack in groupoids. -/
abbrev affineBase (S : CommAlgCat.{u} k) : ClassicalPrestack k :=
  ofFunctor (coyoneda.obj (op S))

/-- The universal point of an affine scheme. -/
abbrev basePoint (S : CommAlgCat.{u} k) : (affineBase S).obj :=
  ⟨S, 𝟙 S⟩

/-- The algebra of a point of a prestack over an affine scheme is an algebra over its functions. -/
def fromBase (q : X.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory) (z : X.obj) :
    S ⟶ X.p.obj z :=
  (q.obj z).2 ≫ eqToHom (q.w_obj z)

/-- Isomorphisms over the identity of an algebra compose. -/
theorem isHomLift_trans_symm {B : ClassicalPrestack k} {R R' : CommAlgCat.{u} k} {a b c d : B.obj}
    (i : a ≅ b) (j : b ≅ c) (l : d ≅ c) (hi : B.p.IsHomLift (𝟙 R) i.hom)
    (hj : B.p.IsHomLift (𝟙 R) j.hom) (hl : B.p.IsHomLift (𝟙 R') l.hom) (e : R' = R) :
    B.p.IsHomLift (𝟙 R) (i ≪≫ j ≪≫ l.symm).hom := by
  subst e
  have := IsHomLift.lift_id_inv B.p R' l
  have : B.p.IsHomLift (𝟙 R') (j.hom ≫ l.inv) :=
    IsHomLift.comp_lift_id_left' B.p R' j.hom (𝟙 R') l.inv
  exact IsHomLift.comp_lift_id_left' B.p R' i.hom (𝟙 R') (j.hom ≫ l.inv)

/-- Maps over algebras go to such maps. -/
theorem isHomLift_map {V B : ClassicalPrestack k} (b : V.toBasedCategory ⥤ᵇ B.toBasedCategory)
    {R R' : CommAlgCat.{u} k} {v w : V.obj} {f : R ⟶ R'} {m : v ⟶ w} (h : V.p.IsHomLift f m) :
    B.p.IsHomLift f (b.map m) :=
  b.preserves_isHomLift f m

/-- Maps of pairs of isomorphisms to one object. -/
theorem square_trans_symm {C : Type*} [Category* C] {a b c d a' b' c' d' : C} {i : a ≅ b}
    {j : b ≅ c} {l : d ≅ c} {i' : a' ≅ b'} {j' : b' ≅ c'} {l' : d' ≅ c'} {f : a ⟶ a'} {g : b ⟶ b'}
    {h : c ⟶ c'} {m : d ⟶ d'} (hi : f ≫ i'.hom = i.hom ≫ g) (hj : g ≫ j'.hom = j.hom ≫ h)
    (hl : m ≫ l'.hom = l.hom ≫ h) :
    f ≫ (i' ≪≫ j' ≪≫ l'.symm).hom = (i ≪≫ j ≪≫ l.symm).hom ≫ m := by
  simp [reassoc_of% hi, reassoc_of% hj, (Iso.eq_comp_inv _).2 hl]

variable {T₁ T₂ B V : ClassicalPrestack k} (τ₁ : T₁.toBasedCategory ⥤ᵇ B.toBasedCategory)
  (τ₂ : T₂.toBasedCategory ⥤ᵇ B.toBasedCategory) (b : V.toBasedCategory ⥤ᵇ B.toBasedCategory)

/-- Points of two prestacks whose images in a third one agree with the same point are pairs of
points whose images agree. -/
def pairsOver : (fiberProduct (fiberProductSnd τ₁ b) (fiberProductSnd τ₂ b)).toBasedCategory ⥤ᵇ
    (fiberProduct τ₁ τ₂).toBasedCategory where
  obj y :=
    { fst := y.fst.fst
      snd := y.snd.fst
      iso := y.fst.iso ≪≫ b.mapIso y.iso ≪≫ y.snd.iso.symm
      isHomLift := isHomLift_trans_symm _ _ _ y.fst.isHomLift
        (isHomLift_map b y.isHomLift) y.snd.isHomLift y.base_eq }
  map m :=
    { fst := m.fst.fst
      snd := m.snd.fst
      w := square_trans_symm m.fst.w ((Functor.map_comp b.toFunctor _ _).symm.trans
        ((congrArg b.map m.w).trans (Functor.map_comp b.toFunctor _ _))) m.snd.w }
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

end SatakeTheory.MainEquivalence

end
