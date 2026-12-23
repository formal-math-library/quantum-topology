/-
The constraint cells of the target of a monoidal homomorphism over the image of a string.
-/
import Canon.Lemmas.StatementNotions.HomomorphismStrings.Axioms
import Canon.Lemmas.StatementNotions.SegalTricategory.TrifunctorStrings

/-!
# The constraint cells of the target over the image of a string

Let a string of objects and its image be given. If the cells of a monoidal homomorphism lie over the
string at some ends, then they do so at all ends. If the cells of the source lie over it as well,
then so do those of the target, by the axioms (HTA1) and (HTA2).

* `StatementNotions.HomomorphismStrings.ImageString.assoc_of_ends`,
  `StatementNotions.HomomorphismStrings.ImageString.left_of_ends`,
  `StatementNotions.HomomorphismStrings.ImageString.right_of_ends`: the choice of the ends.
* `StatementNotions.HomomorphismStrings.ImageString.imagePentagonOver`,
  `StatementNotions.HomomorphismStrings.ImageString.imageMiddleOver`: the cells of the target.
-/

universe w₁ v₁ u₁ w v u

noncomputable section

open CategoryTheory Bicategory TensorComparison
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

/-- A 1-cell followed by the image of an identity. -/
def _root_.CategoryTheory.Pseudofunctor.compMapId {A : Type u₁} [Bicategory.{w₁, v₁} A]
    {B : Type u} [Bicategory.{w, v} B] (F : A ⥤ᵖ B) {a : A} {b : B} (t : b ⟶ F.obj a) :
    t ≫ F.map (𝟙 a) ≅ t :=
  whiskerLeftIso t (F.mapId a) ≪≫ ρ_ t

end CategoryTheory.Bicategory

namespace StatementNotions.HomomorphismStrings.ImageString

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u} [Bicategory.{w, v} B]
  {S : TensorAssociator A} {M : TensorAssociator B} {F : A ⥤ᵖ B}
  {χ : (F.prod F).comp M.tensor ⟶ S.tensor.comp F} {U : TensorUnit S} {V : TensorUnit M}
  {ι : V.unit ⟶ F.obj U.unit} {n : ℕ} (σ : ImageString χ U V ι n)

section Ends

variable {i j k l : Fin (n + 1)} {ij : i ≤ j} {jk : j ≤ k} {kl : k ≤ l} {X Y Z X' Y' Z' : A}
  {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'} {p : X' ⟶ σ.obj i j ij} {q : Y' ⟶ σ.obj j k jk}
  {r : Z' ⟶ σ.obj k l kl} {x : X ⟶ σ.obj i j ij} {y : Y ⟶ σ.obj j k jk} {z : Z ⟶ σ.obj k l kl}

/-- The associativity cells lie over a string at all ends if they do so at one. -/
theorem assoc_of_ends {ω : ∀ X Y Z, AssocCell χ X Y Z} (hω : AssocCellNatural χ ω)
    (n₁ : f ≫ p ≅ x) (n₂ : g ≫ q ≅ y) (n₃ : h ≫ r ≅ z) (H : TriangleComm
      (compTri (M.assocTri (σ.ωM ij jk kl) (F.map p) (F.map q) (F.map r))
        (compTri (M.tri (σ.m ij (jk.trans kl)) (λ_ (F.map p)) (χTri χ (σ.χ jk kl) q r))
          (χTri χ (σ.χ ij (jk.trans kl)) p (S.tensorHom q r ≫ σ.s jk kl))))
      (compTri (M.tri (σ.m (ij.trans jk) kl) (χTri χ (σ.χ ij jk) p q) (λ_ (F.map r)))
        (compTri (χTri χ (σ.χ (ij.trans jk) kl) (S.tensorHom p q ≫ σ.s ij jk) r)
          (F.tri (S.assocTri (σ.ωS ij jk kl) p q r)))) (ωFig χ ω X' Y' Z').hom) :
    TriangleComm
      (compTri (M.assocTri (σ.ωM ij jk kl) (F.map x) (F.map y) (F.map z))
        (compTri (M.tri (σ.m ij (jk.trans kl)) (λ_ (F.map x)) (χTri χ (σ.χ jk kl) y z))
          (χTri χ (σ.χ ij (jk.trans kl)) x (S.tensorHom y z ≫ σ.s jk kl))))
      (compTri (M.tri (σ.m (ij.trans jk) kl) (χTri χ (σ.χ ij jk) x y) (λ_ (F.map z)))
        (compTri (χTri χ (σ.χ (ij.trans jk) kl) (S.tensorHom x y ≫ σ.s ij jk) z)
          (F.tri (S.assocTri (σ.ωS ij jk kl) x y z)))) (ωFig χ ω X Y Z).hom := by
  have h₀ : M.tensorHom (M.tensorHom (F.map f) (F.map g)) (F.map h) ◁ (ωFig χ ω X' Y' Z').inv ≫
        (pasteNat (M.assocNat (F.map f) (F.map g) (F.map h)) (pasteNat
          (M.tensorNat (idNat (F.map f)) (χNat χ g h)) (χNat χ f (S.tensorHom g h)))).hom =
      (pasteNat (M.tensorNat (χNat χ f g) (idNat (F.map h))) (pasteNat
          (χNat χ (S.tensorHom f g) h) (F.mapSquare (S.assocNat f g h)))).hom ≫
        (ωFig χ ω X Y Z).inv ▷ F.map (S.tensorHom f (S.tensorHom g h)) :=
    hω f g h
  have h₁ := (congrArg (TriangleComm (compTri (M.tri (σ.m (ij.trans jk) kl) (M.tri (σ.m ij jk)
      (F.tri n₁) (F.tri n₂)) (F.tri n₃)) _) (compTri _ (F.tri (S.tri (σ.s ij (jk.trans kl)) n₁
        (S.tri (σ.s jk kl) n₂ n₃))))) h₀).mp (over _ _ _)
  exact TriangleComm.inv (t := (ωFig χ ω X Y Z).symm)
    (TriangleComm.of_whiskerRight (TriangleComm.of_comp_left h₁ (over _ _ _)))

/-- The left unit cells lie over a string at all ends if they do so at one. -/
theorem left_of_ends {γ : ∀ X, LeftUnitCell χ ι X} (hγ : LeftUnitCellNatural χ ι γ)
    (n₁ : f ≫ p ≅ x) (H : TriangleComm
      (compTri (M.tri (σ.m le_rfl ij) (σ.ι i) (λ_ (F.map p)))
        (compTri (χTri χ (σ.χ le_rfl ij) (σ.e i) p) (F.tri (U.lTri (σ.γS ij) p))))
      (V.lTri (σ.γM ij) (F.map p)) (γFig χ ι γ X').hom) :
    TriangleComm
      (compTri (M.tri (σ.m le_rfl ij) (σ.ι i) (λ_ (F.map x)))
        (compTri (χTri χ (σ.χ le_rfl ij) (σ.e i) x) (F.tri (U.lTri (σ.γS ij) x))))
      (V.lTri (σ.γM ij) (F.map x)) (γFig χ ι γ X).hom := by
  have h₀ : M.tensorHom (𝟙 V.unit) (F.map f) ◁ (γFig χ ι γ X').inv ≫
        (pasteNat (M.tensorNat (λ_ ι ≪≫ (ρ_ ι).symm ≪≫ whiskerLeftIso ι (F.mapId U.unit).symm)
          (idNat (F.map f))) (pasteNat (χNat χ (𝟙 U.unit) f) (F.mapSquare (U.lNat f)))).hom =
      (V.lNat (F.map f)).hom ≫ (γFig χ ι γ X).inv ▷ F.map f :=
    hγ f
  have h₁ := (congrArg (TriangleComm (compTri (M.tri (σ.m le_rfl ij) (λ_ (σ.u i)) (F.tri n₁)) _)
    (compTri _ (F.tri n₁))) h₀).mp (over _ _ _)
  exact TriangleComm.inv (t := (γFig χ ι γ X).symm)
    (TriangleComm.of_whiskerRight (TriangleComm.of_comp_left h₁ (over _ _ _)))

/-- The right unit cells lie over a string at all ends if they do so at one. -/
theorem right_of_ends {δ : ∀ X, RightUnitCell χ ι X} (hδ : RightUnitCellNatural χ ι δ)
    (n₁ : f ≫ p ≅ x) (H : TriangleComm
      (compTri (M.tri (σ.m ij le_rfl) (λ_ (F.map p)) (σ.ι j))
        (compTri (χTri χ (σ.χ ij le_rfl) p (σ.e j)) (F.tri (U.rTri (σ.δS ij) p))))
      (V.rTri (σ.δM ij) (F.map p)) (rightFig δ X').hom) :
    TriangleComm
      (compTri (M.tri (σ.m ij le_rfl) (λ_ (F.map x)) (σ.ι j))
        (compTri (χTri χ (σ.χ ij le_rfl) x (σ.e j)) (F.tri (U.rTri (σ.δS ij) x))))
      (V.rTri (σ.δM ij) (F.map x)) (rightFig δ X).hom := by
  have h₀ : M.tensorHom (F.map f) (𝟙 V.unit) ◁ (rightFig δ X').hom ≫ (V.rNat (F.map f)).hom =
      (pasteNat (M.tensorNat (idNat (F.map f)) (λ_ ι ≪≫ (ρ_ ι).symm ≪≫
            whiskerLeftIso ι (F.mapId U.unit).symm))
          (pasteNat (χNat χ f (𝟙 U.unit)) (F.mapSquare (U.rNat f)))).hom ≫
        (rightFig δ X).hom ▷ F.map f :=
    hδ f
  have h₁ := (congrArg (TriangleComm (compTri (M.tri (σ.m ij le_rfl) (F.tri n₁) (λ_ (σ.u j))) _)
    (compTri _ (F.tri n₁))) h₀).mp (over _ _ _)
  exact TriangleComm.of_whiskerRight (TriangleComm.of_comp_left h₁ (over _ _ _))

end Ends

variable {i j k l m : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) (lm : l ≤ m)
  {X Y Z W : A} (x : X ⟶ σ.obj i j ij) (y : Y ⟶ σ.obj j k jk) (z : Z ⟶ σ.obj k l kl)
  (w : W ⟶ σ.obj l m lm) {ω : ∀ X Y Z, AssocCell χ X Y Z} (hω : σ.AssocOver ω)

include hω in
/-- If (HTA1) holds, the pentagonator of the target lies over the images of strings. -/
theorem pentagon_over {π : Pentagonator S} {π' : Pentagonator M} (hπ : σ.PentagonOver π)
    (h : hta1Left χ ω π' X Y Z W = hta1Right χ ω π X Y Z W) :
    TriangleComm
      (compTri (M.tri (σ.m (ij.trans (jk.trans kl)) lm)
          (M.assocTri (σ.ωM ij jk kl) (F.map x) (F.map y) (F.map z)) (λ_ (F.map w)))
        (compTri (M.assocTri (σ.ωM ij (jk.trans kl) lm) (F.map x)
            (M.tensorHom (F.map y) (F.map z) ≫ σ.m jk kl) (F.map w))
          (M.tri (σ.m ij (jk.trans (kl.trans lm))) (λ_ (F.map x))
            (M.assocTri (σ.ωM jk kl lm) (F.map y) (F.map z) (F.map w)))))
      (compTri (M.assocTri (σ.ωM (ij.trans jk) kl lm)
          (M.tensorHom (F.map x) (F.map y) ≫ σ.m ij jk) (F.map z) (F.map w))
        (M.assocTri (σ.ωM ij jk (kl.trans lm)) (F.map x) (F.map y)
          (M.tensorHom (F.map z) (F.map w) ≫ σ.m kl lm)))
      (π'.app (F.obj X) (F.obj Y) (F.obj Z) (F.obj W)).hom := by
  have h₁ := σ.hta1Right_over ij jk kl lm x y z w hω hπ
  rw [← h, hta1Left] at h₁
  simp only [bicategoricalComp, BicategoricalCoherence.iso, ← Category.assoc,
    Category.comp_id] at h₁
  unfold AssocOver at hω
  exact TriangleComm.of_whiskerRight (m := compTri
      (M.tri (σ.m ij (jk.trans (kl.trans lm))) (λ_ (F.map x))
        (M.tri (σ.m jk (kl.trans lm)) (λ_ (F.map y)) (χTri χ (σ.χ kl lm) z w)))
      (compTri (M.tri (σ.m ij (jk.trans (kl.trans lm))) (λ_ (F.map x))
          (χTri χ (σ.χ jk (kl.trans lm)) y (S.tensorHom z w ≫ σ.s kl lm)))
        (χTri χ (σ.χ ij (jk.trans (kl.trans lm))) x
          (S.tensorHom y (S.tensorHom z w ≫ σ.s kl lm) ≫ σ.s jk (kl.trans lm)))))
    (TriangleComm.of_comp_left (TriangleComm.of_comp h₁ (over _ _ _)) (over _ _ _))

include hω in
/-- If (HTA2) holds, the middle unit cells of the target lie over the images of strings. -/
theorem middle_over {γ : ∀ X, LeftUnitCell χ ι X} (hγ : σ.LeftOver γ)
    {δ : ∀ X, RightUnitCell χ ι X} (hδ : σ.RightOver δ) {ν : TwoUnitors U} {ν' : TwoUnitors V}
    (hν : σ.MiddleOver ν) (h : hta2Left χ ι ω γ δ ν' X Y = hta2Right χ ν X Y) :
    TriangleComm
      (compTri (M.assocTri (σ.ωM ij le_rfl jk) (F.map x) (σ.u j) (F.map y))
        (M.tri (σ.m ij jk) (λ_ (F.map x)) (V.lTri (σ.γM jk) (F.map y))))
      (M.tri (σ.m ij jk) (V.rTri (σ.δM ij) (F.map x)) (λ_ (F.map y)))
      (ν'.middleApp (F.obj X) (F.obj Y)).hom := by
  have h₁ := σ.hta2Right_over ij jk x y hν
  rw [← h, hta2Left, TwoUnitors.μFig] at h₁
  simp only [bicategoricalComp, BicategoricalCoherence.iso, ← Category.assoc,
    Category.comp_id] at h₁
  have hδ' := fun {i j : Fin (n + 1)} (ij : i ≤ j) {X : A} (x : X ⟶ σ.obj i j ij) =>
    σ.δFig_over ij x hδ
  unfold AssocOver at hω
  unfold LeftOver at hγ
  have h₂ := TriangleComm.of_whiskerRight
    (n := compTri (M.tri (σ.m ij jk) (V.rInvTri (σ.δM ij) (F.map x)) (λ_ (F.map y)))
      (compTri (M.assocTri (σ.ωM ij le_rfl jk) (F.map x) (σ.u j) (F.map y))
        (M.tri (σ.m ij jk) (λ_ (F.map x)) (V.lTri (σ.γM jk) (F.map y)))))
    (n' := λ_ _) (m := χTri χ (σ.χ ij jk) x y)
    (TriangleComm.of_comp_left (TriangleComm.of_comp h₁ (over _ _ _)) (over _ _ _))
  exact TriangleComm.of_whiskerLeft (SymBicatGeneral.isEquivalence_pseudofunctor_map M.tensor
      (f := V.rInvApp (F.obj X) ×ₘ 𝟙 (F.obj Y)) ⟨V.rApp (F.obj X) ×ₘ 𝟙 (F.obj Y),
        ⟨.prod (V.rCounitIso _).symm (λ_ _).symm⟩, ⟨.prod (V.rUnitIso _) (λ_ _)⟩⟩)
    (TriangleComm.of_comp (n' := compTri _ (M.tri (σ.m ij jk) (V.rTri (σ.δM ij) (F.map x))
      (λ_ (F.map y)))) h₂ (over _ _ _))

include hω in
/-- The pentagonator of the target lies over the images of strings. -/
theorem imagePentagonOver {π : Pentagonator S} {π' : Pentagonator M} (hπ : σ.PentagonOver π)
    (h : HTA1 χ ω π π') : σ.ImagePentagonOver π' := by
  intro i j k l m ij jk kl lm X Y Z W x y z w
  have h₀ := σ.pentagon_over ij jk kl lm (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) hω hπ (h _ _ _ _)
  have h₁ := (congrArg (TriangleComm (compTri (M.tri (σ.m (ij.trans (jk.trans kl)) lm)
      (M.tri (σ.m (ij.trans jk) kl) (M.tri (σ.m ij jk) (F.compMapId x) (F.compMapId y))
        (F.compMapId z)) (F.compMapId w)) _) (compTri _ (M.tri (σ.m ij (jk.trans (kl.trans lm)))
      (F.compMapId x) (M.tri (σ.m jk (kl.trans lm)) (F.compMapId y)
        (M.tri (σ.m kl lm) (F.compMapId z) (F.compMapId w)))))) (π'.naturality x y z w)).mp (by
    unfold TensorAssociator.pentagonTargetNat
    exact over _ _ _)
  refine TriangleComm.of_whiskerRight (TriangleComm.of_comp_left h₁ ?_)
  unfold TensorAssociator.pentagonSourceNat
  exact over _ _ _

include hω in
/-- The middle unit cells of the target lie over the images of strings. -/
theorem imageMiddleOver {γ : ∀ X, LeftUnitCell χ ι X} (hγ : σ.LeftOver γ)
    {δ : ∀ X, RightUnitCell χ ι X} (hδ : σ.RightOver δ) {ν : TwoUnitors U} {ν' : TwoUnitors V}
    (hν : σ.MiddleOver ν) (h : HTA2 χ ι ω γ δ ν ν') : σ.ImageMiddleOver ν' := by
  intro i j k ij jk X Y x y
  have h₀ := σ.middle_over ij jk (𝟙 _) (𝟙 _) hω hγ hδ hν (h _ _)
  have h₁ := (congrArg (TriangleComm (compTri (M.tri (σ.m ij jk) (M.tri (σ.m ij le_rfl)
      (F.compMapId x) (λ_ (σ.u j))) (F.compMapId y)) _) (compTri _ (M.tri (σ.m ij jk)
      (F.compMapId x) (F.compMapId y)))) (ν'.middle_naturality x y)).mp (over _ _ _)
  exact TriangleComm.of_whiskerRight (TriangleComm.of_comp_left h₁ (over _ _ _))

end StatementNotions.HomomorphismStrings.ImageString
