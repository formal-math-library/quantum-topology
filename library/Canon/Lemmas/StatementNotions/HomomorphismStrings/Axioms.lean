/-
The axioms of a monoidal homomorphism over strings of objects.
-/
import Canon.Lemmas.StatementNotions.HomomorphismStrings.Triangles

/-!
# The axioms of a monoidal homomorphism over strings of objects

The axioms of a monoidal homomorphism say that diagrams of 2-cells commute. If all the cells lie
over a string of objects and their images, then so do both sides of an axiom, and they are equal.

* `StatementNotions.HomomorphismStrings.over`: a pasting lies over a string if its cells do so.
* `StatementNotions.HomomorphismStrings.ImageString.assoc_naturality`,
  `StatementNotions.HomomorphismStrings.ImageString.left_naturality`,
  `StatementNotions.HomomorphismStrings.ImageString.right_naturality`: the cells are modifications.
* `StatementNotions.HomomorphismStrings.ImageString.hta1Left_over`,
  `StatementNotions.HomomorphismStrings.ImageString.hta1Right_over`: the sides of (HTA1).
* `StatementNotions.HomomorphismStrings.ImageString.hta2Left_over`,
  `StatementNotions.HomomorphismStrings.ImageString.hta2Right_over`: the sides of (HTA2).
-/

universe w₁ v₁ u₁ w v u

noncomputable section

open CategoryTheory Bicategory TensorComparison
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.HomomorphismStrings

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u} [Bicategory.{w, v} B]
  {S : TensorAssociator A} {M : TensorAssociator B} {F : A ⥤ᵖ B}
  {χ : (F.prod F).comp M.tensor ⟶ S.tensor.comp F} {U : TensorUnit S} {V : TensorUnit M}
  {ι : V.unit ⟶ F.obj U.unit}

/-- A pasting lies over a string if its cells do so. Here this is shown for the constraints of the
two monoidal bicategories, of the pseudofunctor and of the string, and looked up among the
hypotheses for other cells. -/
theorem over {a b z : B} {x : a ⟶ z} {y : b ⟶ z} {u u' : a ⟶ b} (n : u ≫ y ≅ x) (n' : u' ≫ y ≅ x)
    (t : u ⟶ u') (h : TriangleComm n n' t := by
        try simp only [bicategoricalComp, BicategoricalCoherence.iso,
          TensorAssociator.tensorIso3, TensorAssociator.tensorIso33, TensorAssociator.tensorIso13,
          TensorAssociator.tensorHomIso, TensorAssociator.tensorNat, pasteNat, idNat,
          Pseudofunctor.mapSquare, Pseudofunctor.mapComp₃, Iso.trans_hom, Iso.trans_inv,
          Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, Iso.prod_hom, Iso.prod_inv,
          whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
          PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv]
        with_reducible_and_instances repeat' first
          | apply TriangleComm.comp
          | exact TriangleComm.associator_hom _ _ _
          | exact TriangleComm.associator_inv _ _ _
          | exact TriangleComm.leftUnitor_hom _
          | exact TriangleComm.leftUnitor_inv _
          | exact TriangleComm.rightUnitor_hom _
          | exact TriangleComm.rightUnitor_inv _
          | exact TriangleComm.refl _
          | exact TensorAssociator.assocTri_assocNat _ _ _ _ _
          | exact TensorUnit.lTri_lNat _ _ _
          | exact TensorUnit.rTri_rNat _ _ _
          | exact TensorUnit.rInvTri_rCounitIso _ _ _
          | exact TensorUnit.rTri_rUnitIso _ _ _
          | exact StatementNotions.HomomorphismStrings.χNat_triangleComm _ _ _ _
          | exact TensorAssociator.tri_tensorator _ _ _ _ _ _
          | exact TensorAssociator.tri_tensorIdIso _ _ _ _
          | exact Pseudofunctor.tri_mapComp _ _ _
          | exact Pseudofunctor.tri_mapId _ _
          | apply TriangleComm.whiskerLeft
          | apply TriangleComm.whiskerRight
          | apply TensorAssociator.tri_map₂
          | apply Pseudofunctor.tri_map₂
          | apply_assumption -exfalso -symm
          | apply TriangleComm.inv) : TriangleComm n n' t :=
  h

/-- The image of an equivalence is an equivalence. -/
theorem isEquivalence_map (F : A ⥤ᵖ B) {a b : A} {f : a ⟶ b} (h : Bicategory.IsEquivalence f) :
    Bicategory.IsEquivalence (F.map f) :=
  SymBicatGeneral.isEquivalence_pseudofunctor_map F h

namespace ImageString

variable {n : ℕ} (σ : ImageString χ U V ι n) {i j k l m : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k)
  (kl : k ≤ l) (lm : l ≤ m)

/-- The end of a product of equivalences is an equivalence. -/
theorem isEquivalence_fold {X Y : A} {x : X ⟶ σ.obj i j ij} {y : Y ⟶ σ.obj j k jk}
    (hx : Bicategory.IsEquivalence x) (hy : Bicategory.IsEquivalence y) :
    Bicategory.IsEquivalence (S.tensorHom x y ≫ σ.s ij jk) := by
  obtain ⟨x', ⟨u⟩, ⟨c⟩⟩ := hx
  obtain ⟨y', ⟨u'⟩, ⟨c'⟩⟩ := hy
  exact (SymBicatGeneral.isEquivalence_pseudofunctor_map S.tensor (f := x ×ₘ y)
    ⟨x' ×ₘ y', ⟨.prod u u'⟩, ⟨.prod c c'⟩⟩).comp (σ.isEquivalence_s ij jk)

section Naturality

variable {X X' Y Y' Z Z' : A} {x : X' ⟶ σ.obj i j ij} {y : Y' ⟶ σ.obj j k jk}
  {z : Z' ⟶ σ.obj k l kl} (hx : Bicategory.IsEquivalence x) (hy : Bicategory.IsEquivalence y)
  (hz : Bicategory.IsEquivalence z)

include hx hy hz in
/-- The associativity cells form a modification. -/
theorem assoc_naturality {ω : ∀ X Y Z, AssocCell χ X Y Z} (hω : σ.AssocOver ω) (f : X ⟶ X')
    (g : Y ⟶ Y') (h : Z ⟶ Z') :
    M.tensorHom (M.tensorHom (F.map f) (F.map g)) (F.map h) ◁ (ωFig χ ω X' Y' Z').inv ≫
        (pasteNat (M.assocNat (F.map f) (F.map g) (F.map h))
          (pasteNat (M.tensorNat (idNat (F.map f)) (χNat χ g h))
            (χNat χ f (S.tensorHom g h)))).hom =
      (pasteNat (M.tensorNat (χNat χ f g) (idNat (F.map h)))
          (pasteNat (χNat χ (S.tensorHom f g) h) (F.mapSquare (S.assocNat f g h)))).hom ≫
        (ωFig χ ω X Y Z).inv ▷ F.map (S.tensorHom f (S.tensorHom g h)) := by
  unfold AssocOver at hω
  refine TriangleComm.unique (n := compTri (M.tri (σ.m (ij.trans jk) kl) (M.tri (σ.m ij jk)
      (F.tri (Iso.refl (f ≫ x))) (F.tri (Iso.refl (g ≫ y)))) (F.tri (Iso.refl (h ≫ z))))
        (compTri (M.tri (σ.m (ij.trans jk) kl) (χTri χ (σ.χ ij jk) x y) (λ_ (F.map z)))
          (compTri (χTri χ (σ.χ (ij.trans jk) kl) (S.tensorHom x y ≫ σ.s ij jk) z)
            (F.tri (S.assocTri (σ.ωS ij jk kl) x y z)))))
    (n' := compTri (compTri (M.assocTri (σ.ωM ij jk kl) (F.map (f ≫ x)) (F.map (g ≫ y))
        (F.map (h ≫ z))) (compTri (M.tri (σ.m ij (jk.trans kl)) (λ_ (F.map (f ≫ x)))
          (χTri χ (σ.χ jk kl) (g ≫ y) (h ≫ z))) (χTri χ (σ.χ ij (jk.trans kl)) (f ≫ x)
            (S.tensorHom (g ≫ y) (h ≫ z) ≫ σ.s jk kl)))) (F.tri (S.tri (σ.s ij (jk.trans kl))
              (Iso.refl (f ≫ x)) (S.tri (σ.s jk kl) (Iso.refl (g ≫ y)) (Iso.refl (h ≫ z))))))
    (isEquivalence_map F (σ.isEquivalence_fold _ _ hx (σ.isEquivalence_fold _ _ hy hz)))
    (over _ _ _) (over _ _ _)

include hx in
/-- The left unit cells form a modification. -/
theorem left_naturality {γ : ∀ X, LeftUnitCell χ ι X} (hγ : σ.LeftOver γ) (f : X ⟶ X') :
    M.tensorHom (𝟙 V.unit) (F.map f) ◁ (γFig χ ι γ X').inv ≫
        (pasteNat (M.tensorNat (λ_ ι ≪≫ (ρ_ ι).symm ≪≫ whiskerLeftIso ι (F.mapId U.unit).symm)
          (idNat (F.map f))) (pasteNat (χNat χ (𝟙 U.unit) f) (F.mapSquare (U.lNat f)))).hom =
      (V.lNat (F.map f)).hom ≫ (γFig χ ι γ X).inv ▷ F.map f := by
  unfold LeftOver at hγ
  exact TriangleComm.unique (n := compTri (M.tri (σ.m le_rfl ij) (λ_ (σ.u i))
      (F.tri (Iso.refl (f ≫ x)))) (V.lTri (σ.γM ij) (F.map x)))
    (n' := compTri (compTri (M.tri (σ.m le_rfl ij) (σ.ι i) (λ_ (F.map (f ≫ x))))
      (compTri (χTri χ (σ.χ le_rfl ij) (σ.e i) (f ≫ x)) (F.tri (U.lTri (σ.γS ij) (f ≫ x)))))
        (F.tri (Iso.refl (f ≫ x))))
    (isEquivalence_map F hx) (over _ _ _) (over _ _ _)

include hx in
/-- The right unit cells form a modification. -/
theorem right_naturality {δ : ∀ X, RightUnitCell χ ι X} (hδ : σ.RightOver δ) (f : X ⟶ X') :
    M.tensorHom (F.map f) (𝟙 V.unit) ◁ (rightFig δ X').hom ≫ (V.rNat (F.map f)).hom =
      (pasteNat (M.tensorNat (idNat (F.map f)) (λ_ ι ≪≫ (ρ_ ι).symm ≪≫
            whiskerLeftIso ι (F.mapId U.unit).symm))
          (pasteNat (χNat χ f (𝟙 U.unit)) (F.mapSquare (U.rNat f)))).hom ≫
        (rightFig δ X).hom ▷ F.map f := by
  unfold RightOver at hδ
  exact TriangleComm.unique (n := compTri (M.tri (σ.m ij le_rfl) (F.tri (Iso.refl (f ≫ x)))
      (λ_ (σ.u j))) (compTri (M.tri (σ.m ij le_rfl) (λ_ (F.map x)) (σ.ι j))
        (compTri (χTri χ (σ.χ ij le_rfl) x (σ.e j)) (F.tri (U.rTri (σ.δS ij) x)))))
    (n' := compTri (V.rTri (σ.δM ij) (F.map (f ≫ x))) (F.tri (Iso.refl (f ≫ x))))
    (isEquivalence_map F hx) (over _ _ _) (over _ _ _)

end Naturality

section Axioms

variable {X Y Z W : A} (x : X ⟶ σ.obj i j ij) (y : Y ⟶ σ.obj j k jk) (z : Z ⟶ σ.obj k l kl)
  (w : W ⟶ σ.obj l m lm) {ω : ∀ X Y Z, AssocCell χ X Y Z} (hω : σ.AssocOver ω)

/-- The triangle of the path at which the sides of (HTA1) start. -/
abbrev startTri :=
  compTri (M.tri (σ.m (ij.trans (jk.trans kl)) lm) (M.tri (σ.m (ij.trans jk) kl)
      (χTri χ (σ.χ ij jk) x y) (λ_ (F.map z))) (λ_ (F.map w)))
    (compTri (M.tri (σ.m (ij.trans (jk.trans kl)) lm)
      (χTri χ (σ.χ (ij.trans jk) kl) (S.tensorHom x y ≫ σ.s ij jk) z) (λ_ (F.map w)))
    (compTri (χTri χ (σ.χ (ij.trans (jk.trans kl)) lm)
      (S.tensorHom (S.tensorHom x y ≫ σ.s ij jk) z ≫ σ.s (ij.trans jk) kl) w)
    (compTri (F.tri (S.tri (σ.s (ij.trans (jk.trans kl)) lm) (S.assocTri (σ.ωS ij jk kl) x y z)
      (λ_ w)))
    (compTri (F.tri (S.assocTri (σ.ωS ij (jk.trans kl) lm) x (S.tensorHom y z ≫ σ.s jk kl) w))
      (F.tri (S.tri (σ.s ij (jk.trans (kl.trans lm))) (λ_ x)
        (S.assocTri (σ.ωS jk kl lm) y z w)))))))

/-- The triangle of the path at which the sides of (HTA1) end. -/
abbrev endTri :=
  compTri (M.assocTri (σ.ωM (ij.trans jk) kl lm)
      (M.tensorHom (F.map x) (F.map y) ≫ σ.m ij jk) (F.map z) (F.map w))
    (compTri (M.assocTri (σ.ωM ij jk (kl.trans lm)) (F.map x) (F.map y)
      (M.tensorHom (F.map z) (F.map w) ≫ σ.m kl lm))
    (compTri (M.tri (σ.m ij (jk.trans (kl.trans lm))) (λ_ (F.map x))
      (M.tri (σ.m jk (kl.trans lm)) (λ_ (F.map y)) (χTri χ (σ.χ kl lm) z w)))
    (compTri (M.tri (σ.m ij (jk.trans (kl.trans lm))) (λ_ (F.map x))
      (χTri χ (σ.χ jk (kl.trans lm)) y (S.tensorHom z w ≫ σ.s kl lm)))
      (χTri χ (σ.χ ij (jk.trans (kl.trans lm))) x
        (S.tensorHom y (S.tensorHom z w ≫ σ.s kl lm) ≫ σ.s jk (kl.trans lm))))))

include hω in
/-- One side of (HTA1) lies over a string. -/
theorem hta1Left_over {π : Pentagonator M} (hπ : σ.ImagePentagonOver π) :
    TriangleComm (σ.startTri ij jk kl lm x y z w) (σ.endTri ij jk kl lm x y z w)
      (hta1Left χ ω π X Y Z W) := by
  unfold AssocOver at hω
  unfold ImagePentagonOver at hπ
  unfold hta1Left
  exact over _ _ _

include hω in
/-- The other side of (HTA1) lies over a string. -/
theorem hta1Right_over {π : Pentagonator S} (hπ : σ.PentagonOver π) :
    TriangleComm (σ.startTri ij jk kl lm x y z w) (σ.endTri ij jk kl lm x y z w)
      (hta1Right χ ω π X Y Z W) := by
  unfold AssocOver at hω
  unfold PentagonOver at hπ
  unfold hta1Right
  exact over _ _ _

/-- The triangle of the path at which the sides of (HTA2) start. -/
abbrev unitStartTri :=
  compTri (χTri χ (σ.χ ij jk) x y)
    (compTri (F.tri (S.tri (σ.s ij jk) (U.rInvTri (σ.δS ij) x) (λ_ y)))
      (compTri (F.tri (S.assocTri (σ.ωS ij le_rfl jk) x (σ.e j) y))
        (F.tri (S.tri (σ.s ij jk) (λ_ x) (U.lTri (σ.γS jk) y)))))

/-- The mate of the right unit cell lies over a string. -/
theorem δFig_over {δ : ∀ X, RightUnitCell χ ι X} (hδ : σ.RightOver δ) :
    TriangleComm (F.tri (U.rInvTri (σ.δS ij) x)) (compTri (V.rInvTri (σ.δM ij) (F.map x))
      (compTri (M.tri (σ.m ij le_rfl) (λ_ (F.map x)) (σ.ι j)) (χTri χ (σ.χ ij le_rfl) x (σ.e j))))
      (δFig χ ι δ X).hom := by
  unfold RightOver at hδ
  refine (TriangleComm.leftUnitor_inv _).comp ((TriangleComm.whiskerRight (TriangleComm.inv
    (V.rInvTri_rCounitIso (σ.δM ij) (F.map x))) _).comp
      ((TriangleComm.associator_hom _ _ _).comp (TriangleComm.whiskerLeft _ ?_)))
  change TriangleComm _ _ (whiskerRightIso (rightFig δ X).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ ((F.mapComp _ _).symm ≪≫
        F.map₂Iso (U.rUnitIso X) ≪≫ F.mapId _) ≪≫ ρ_ _)).hom
  exact over _ _ _

include hω in
/-- One side of (HTA2) lies over a string. -/
theorem hta2Left_over {γ : ∀ X, LeftUnitCell χ ι X} (hγ : σ.LeftOver γ)
    {δ : ∀ X, RightUnitCell χ ι X} (hδ : σ.RightOver δ) {ν : TwoUnitors V}
    (hν : σ.ImageMiddleOver ν) :
    TriangleComm (σ.unitStartTri ij jk x y) (χTri χ (σ.χ ij jk) x y)
      (hta2Left χ ι ω γ δ ν X Y) := by
  unfold AssocOver at hω
  unfold LeftOver at hγ
  have hδ' := fun {i j : Fin (n + 1)} (ij : i ≤ j) {X : A} (x : X ⟶ σ.obj i j ij) =>
    σ.δFig_over ij x hδ
  unfold ImageMiddleOver at hν
  unfold hta2Left TwoUnitors.μFig
  exact over _ _ _

/-- The other side of (HTA2) lies over a string. -/
theorem hta2Right_over {ν : TwoUnitors U} (hν : σ.MiddleOver ν) :
    TriangleComm (σ.unitStartTri ij jk x y) (χTri χ (σ.χ ij jk) x y) (hta2Right χ ν X Y) := by
  unfold MiddleOver at hν
  unfold hta2Right TwoUnitors.μFig
  exact over _ _ _

end Axioms

end ImageString

end StatementNotions.HomomorphismStrings
