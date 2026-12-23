/-
Cells of a trifunctor over a string of arrows.
-/
import Canon.Lemmas.Bicategory.TriangleCancel
import Canon.Lemmas.StatementNotions.AlgebraicTrifunctor.Basic
import Canon.Lemmas.StatementNotions.SegalTricategory.UnitTriangles

/-!
# Cells of a trifunctor over a string of arrows

Let a string of arrows in the source of a trifunctor be given, and one in the target, with
2-morphisms from the images of the arrows of the first string to those of the second one. If an
arrow `A` lies over the first string, then its image lies over the second one. So do the comparisons
of the trifunctor.

* `StatementNotions.AlgebraicTrifunctor.χTri`,
  `StatementNotions.AlgebraicTrifunctor.χNat_triangleComm`: the comparison of composites.
* `StatementNotions.AlgebraicTrifunctor.ιNat_triangleComm`: the comparison of identities.
-/

universe w v u x w' v' u' x' w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

noncomputable section

open CategoryTheory AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]

/-- The image of the image of a triangle. -/
theorem mapTri_mapTri (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) {a b o : A} {x : a ⟶ o} {y : b ⟶ o} {u : a ⟶ b}
    (n : u ≫ y ≅ x) {o' : B} (k : F.obj o ⟶ o') {z : C} (p : G.obj o' ⟶ z) :
    G.mapTri (F.mapTri n k) p =
      conjTri ((F.comp G).mapTri n (G.map k ≫ p)) (G.mapTri (Iso.refl _) p)
        (G.mapTri (Iso.refl _) p) := by
  refine .trans (.trans (congrArg (G.mapTri · p) ?_) (G.mapTri_whisker _ (Iso.refl _)
    (Iso.refl _) p)) (congrArg (conjTri · _ _) (mapTri_comp F G n _).symm)
  ext
  simp [mapTri]

end CategoryTheory.Pseudofunctor

namespace StatementNotions.AlgebraicTrifunctor

open SegalTricategory

variable {S : AlgebraicTricategory.{w, v, u, x}} {T : AlgebraicTricategory.{w', v', u', x'}}
  {obj : S.Obj → T.Obj} {F : ∀ a b, S.Hom a b ⥤ᵖ T.Hom (obj a) (obj b)}

section Composites

variable (χ : CompComparison F) {a b c : S.Obj} {f : S.Hom a b} {g : S.Hom b c} {h : S.Hom a c}
  {f' : T.Hom (obj a) (obj b)} {g' : T.Hom (obj b) (obj c)} {h' : T.Hom (obj a) (obj c)}
  {i : compObj S.comp f g ⟶ h} {j : compObj T.comp f' g' ⟶ h'} {p : (F a b).obj f ⟶ f'}
  {q : (F b c).obj g ⟶ g'} {r : (F a c).obj h ⟶ h'}
  (m : χApp χ f g ≫ (F a c).map i ≫ r ≅ compHom T.comp p q ≫ j) {A A' : S.Hom a b}
  {B B' : S.Hom b c} {x : A ⟶ f} {x' : A' ⟶ f} {y : B ⟶ g} {y' : B' ⟶ g} {u : A ⟶ A'} {v : B ⟶ B'}

variable (x y) in
/-- The triangle of the comparison of composites. -/
def χTri : χApp χ A B ≫ (F a c).map (compHom S.comp x y ≫ i) ≫ r ≅
    compHom T.comp ((F a b).map x ≫ p) ((F b c).map y ≫ q) ≫ j :=
  conjTri ((χ a b c).appTri (o := (f, g)) m (x ×ₘ y)) (tensorTri j (Iso.refl _) (Iso.refl _))
    ((F a c).mapTri (Iso.refl _) r)

/-- The naturality cells of the comparison of composites lie over a string. -/
theorem χNat_triangleComm (n : u ≫ x' ≅ x) (k : v ≫ y' ≅ y) :
    TriangleComm
      (compTri (tensorTri j ((F a b).mapTri n p) ((F b c).mapTri k q)) (χTri χ m x' y'))
      (compTri (χTri χ m x y) ((F a c).mapTri (tensorTri i n k) r)) (χNat χ u v).hom := by
  have h₁ : tensorTri j ((F a b).mapTri n p) ((F b c).mapTri k q) = _ :=
    Pseudofunctor.mapTri_mapTri (prodMap (F a b) (F b c)) (T.comp _ _ _) (a := (A, B))
      (b := (A', B')) (o := (f, g)) (x := x ×ₘ y) (y := x' ×ₘ y') (u := u ×ₘ v) (Iso.prod n k)
      (o' := (f', g')) (p ×ₘ q) j
  have h₂ : (F a c).mapTri (tensorTri i n k) r = _ :=
    Pseudofunctor.mapTri_mapTri (S.comp a b c) (F a c) (a := (A, B))
      (b := (A', B')) (o := (f, g)) (x := x ×ₘ y) (y := x' ×ₘ y') (u := u ×ₘ v) (Iso.prod n k) i r
  rw [h₁, h₂]
  exact ((χ a b c).naturality_triangleComm (o := (f, g)) m (x := x ×ₘ y) (y := x' ×ₘ y')
    (u := u ×ₘ v) (Iso.prod n k)).comp_conjTri _ _ _ _

end Composites

section Identities

variable (ι : UnitComparison F) {a : S.Obj} {f : S.Hom a a} {f' : T.Hom (obj a) (obj a)}
  {i : idObj S.id a ⟶ f} {j : idObj T.id (obj a) ⟶ f'} {p : (F a a).obj f ⟶ f'}
  (m : ιApp ι a ≫ (F a a).map i ≫ p ≅ j)

/-- The naturality cells of the comparison of identities lie over a string. -/
theorem ιNat_triangleComm :
    TriangleComm (compTri (unitTri j) m) (compTri m ((F a a).mapTri (unitTri i) p))
      (ιNat ι a).hom := by
  have h₁ : TriangleComm (unitTri i) (λ_ i) ((S.id a).mapId pt).hom := rfl
  have h₂ : TriangleComm (unitTri j) (λ_ j) ((T.id (obj a)).mapId pt).hom := rfl
  have h : (ιNat ι a).hom ≫ ιApp ι a ◁ ((F a a).map₂ ((S.id a).mapId pt).hom ≫
      ((F a a).mapId (idObj S.id a)).hom) =
        ((T.id (obj a)).mapId pt).hom ▷ ιApp ι a ≫ (λ_ _).hom ≫ (ρ_ _).inv :=
    (ι a).naturality_id pt
  refine TriangleComm.of_comp (n'' := compTri m (λ_ _)) (h ▸ ?_) (.whiskerLeft _
    (((F a a).map₂_triangleComm p h₁).comp ((F a a).mapId_triangleComm p i)))
  exact (h₂.whiskerRight m).comp ((TriangleComm.leftUnitor_hom m).comp (.rightUnitor_inv m))

end Identities

section RightUnitor

variable (S) {a b : S.Obj} {f : S.Hom a b} {i : S.Hom b b} {ι : idObj S.id b ⟶ i}
  {χ : compObj S.comp f i ⟶ f} (δ : compHom S.comp (𝟙 f) ι ≫ χ ≅ rApp S.rightUnitor f)
  {A : S.Hom a b} (x : A ⟶ f)

/-- The triangle of the inverse of the right unitor. -/
def rInvTri : rInvApp S A ≫ compHom S.comp x ι ≫ χ ≅ x :=
  whiskerLeftIso _ (rightTri S.rightUnitor δ x).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (rCounitIso S A) x ≪≫ λ_ x

/-- The counit of the right unitor lies over a string. -/
theorem rCounitIso_triangleComm :
    TriangleComm (compTri (rInvTri S δ x) (rightTri S.rightUnitor δ x)) (λ_ x)
      (rCounitIso S A).hom := by
  simp [TriangleComm, compTri, rInvTri]

/-- The unit of the right unitor lies over a string. -/
theorem rUnitIso_triangleComm :
    TriangleComm (compTri (rightTri S.rightUnitor δ x) (rInvTri S δ x))
      (λ_ (compHom S.comp x ι ≫ χ)) (rUnitIso S A).hom := by
  have h : (rUnitIso S A).inv ▷ rApp S.rightUnitor A ⊗≫
      rApp S.rightUnitor A ◁ (rCounitIso S A).hom =
        (λ_ (rApp S.rightUnitor A)).hom ≫ (ρ_ (rApp S.rightUnitor A)).inv :=
    (Equivalence.appAdjunction (S.rightUnitor a b) A).left_triangle
  simp only [TriangleComm, compTri, rInvTri, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    whiskerRightIso_hom]
  rw [← cancel_epi ((rUnitIso S A).inv ▷ (compHom S.comp x ι ≫ χ)), inv_hom_whiskerRight_assoc]
  symm
  calc
    _ = 𝟙 _ ⊗≫ ((rUnitIso S A).inv ▷ (compHom S.comp x ι ≫ χ) ≫
          (rApp S.rightUnitor A ≫ rInvApp S A) ◁ (rightTri S.rightUnitor δ x).inv) ⊗≫
          rApp S.rightUnitor A ◁ (rCounitIso S A).hom ▷ x ⊗≫
          (rightTri S.rightUnitor δ x).hom := by bicategory
    _ = 𝟙 _ ⊗≫ (rightTri S.rightUnitor δ x).inv ⊗≫ ((rUnitIso S A).inv ▷ rApp S.rightUnitor A ⊗≫
          rApp S.rightUnitor A ◁ (rCounitIso S A).hom) ▷ x ⊗≫
          (rightTri S.rightUnitor δ x).hom := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((rightTri S.rightUnitor δ x).inv ≫ (rightTri S.rightUnitor δ x).hom) := by
      rw [h]; bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]; bicategory

end RightUnitor

end StatementNotions.AlgebraicTrifunctor
