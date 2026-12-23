import Canon.Lemmas.StatementNotions.WebsterWilliamson.SchemePoints
import Canon.StatementNotions.WebsterWilliamson.AlgebraicQuotient
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Algebraic quotient stacks are quotients by algebraic actions

The group and the space of an algebraic quotient stack are the functors of points of an affine
algebraic group and of a variety. The multiplication of the group and its action on the space are
then morphisms of schemes.

## Main results

* `WebsterWilliamson.exists_grpObj`, `WebsterWilliamson.exists_modObj`: the multiplication and the
  action.
* `WebsterWilliamson.QuotientStack.isAlgebraic_iff_exists_modObj`: algebraic quotient stacks.
-/

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

open scoped MonObj

noncomputable section

namespace WebsterWilliamson

variable {R : CommRingCat.{0}} {X Y Z : Over (Spec R)}

/-- A natural operation on points with values in algebras is given by a morphism of schemes. -/
theorem exists_comp_eq_operation
    (m : ∀ A : CommAlgCat R, ((algSpec R).obj (op A) ⟶ X) → ((algSpec R).obj (op A) ⟶ Y) →
      ((algSpec R).obj (op A) ⟶ Z))
    (hm : ∀ {A B : CommAlgCat R} (f : A ⟶ B) x y, (algSpec R).map f.op ≫ m A x y =
      m B ((algSpec R).map f.op ≫ x) ((algSpec R).map f.op ≫ y)) :
    ∃ g : X ⊗ Y ⟶ Z, ∀ (A : CommAlgCat R) (t : (algSpec R).obj (op A) ⟶ X ⊗ Y),
      t ≫ g = m A (t ≫ fst X Y) (t ≫ snd X Y) :=
  exists_over_hom (X := X ⊗ Y) (Y := Z)
    { app A := ↾fun t : (algSpec R).obj (op A) ⟶ X ⊗ Y => m A (t ≫ fst X Y) (t ≫ snd X Y)
      naturality A B f := by
        ext t
        exact (congrArg₂ (m B) (Category.assoc _ _ _) (Category.assoc _ _ _)).trans
          (hm f _ _).symm }

variable {F : CommAlgCat R ⥤ GrpCat.{0}} {G : Over (Spec R)}

/-- The group structure of a scheme whose functor of points has one. -/
theorem exists_grpObj (e : F ⋙ forget GrpCat ≅ (algSpec R).rightOp ⋙ yoneda.obj G) :
    ∃ (_ : GrpObj G) (j : ∀ A : CommAlgCat R, F.obj A ≃* ((algSpec R).obj (op A) ⟶ G)),
      ∀ A g, j A g = e.hom.app A g := by
  let i (A : CommAlgCat R) : F.obj A ≃ ((algSpec R).obj (op A) ⟶ G) := (e.app A).toEquiv
  have hi {A B : CommAlgCat R} (f : A ⟶ B) (g : F.obj A) :
      (algSpec R).map f.op ≫ i A g = i B (F.map f g) := congr($(e.hom.naturality f) g).symm
  have hi' {A B : CommAlgCat R} (f : A ⟶ B) (x : (algSpec R).obj (op A) ⟶ G) :
      (i B).symm ((algSpec R).map f.op ≫ x) = F.map f ((i A).symm x) := by
    rw [Equiv.symm_apply_eq, ← hi, Equiv.apply_symm_apply]
  obtain ⟨mul, hmul⟩ := exists_comp_eq_operation (X := G) (Y := G) (Z := G)
    (fun A x y => i A ((i A).symm x * (i A).symm y)) fun f x y => by
      rw [hi, map_mul, hi', hi']
  obtain ⟨one, hone⟩ := exists_over_hom (X := 𝟙_ (Over (Spec R))) (Y := G)
    { app A := ↾fun _ => i A 1
      naturality A B f := by
        ext t
        exact ((hi f 1).trans (congrArg (i B) (map_one _))).symm }
  obtain ⟨inv, hinv⟩ := exists_over_hom (X := G) (Y := G)
    { app A := ↾fun x => i A ((i A).symm x)⁻¹
      naturality A B f := by
        ext x
        exact ((hi f _).trans (congrArg (i B) ((map_inv _ _).trans
          (congrArg _ (hi' f x).symm)))).symm }
  have h1 {A : CommAlgCat R} {W : Over (Spec R)} (t : (algSpec R).obj (op A) ⟶ W)
      (f : W ⟶ 𝟙_ _) : t ≫ f ≫ one = i A 1 :=
    (Category.assoc _ _ _).symm.trans (hone A (t ≫ f))
  have h2 {A : CommAlgCat R} {W : Over (Spec R)} (t : (algSpec R).obj (op A) ⟶ W)
      (f : W ⟶ G ⊗ G) : t ≫ f ≫ mul = i A ((i A).symm (t ≫ f ≫ fst G G) *
        (i A).symm (t ≫ f ≫ snd G G)) := by
    rw [← Category.assoc, hmul, Category.assoc, Category.assoc]
  have h3 {A : CommAlgCat R} (t : (algSpec R).obj (op A) ⟶ G) :
      t ≫ inv = i A ((i A).symm t)⁻¹ := hinv A t
  let _ : GrpObj G :=
    { one := one
      mul := mul
      inv := inv
      one_mul := over_hom_ext fun A t => by simp [h1, h2, leftUnitor_hom]
      mul_one := over_hom_ext fun A t => by simp [h1, h2, rightUnitor_hom]
      mul_assoc := over_hom_ext fun A t => by
        rw [← Category.assoc (α_ G G G).hom, h2, h2]
        simp only [Category.assoc, whiskerLeft_snd]
        rw [← Category.assoc (α_ G G G).hom (snd _ _) mul, h2]
        simp [h2, mul_assoc]
      left_inv := over_hom_ext fun A t => by simp [h1, h2, h3]
      right_inv := over_hom_ext fun A t => by simp [h1, h2, h3] }
  refine ⟨inferInstance, fun A => { i A with map_mul' := fun g h => ?_ }, fun A g => rfl⟩
  have h := hmul A (lift (i A g) (i A h))
  rw [lift_fst, lift_snd, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  exact h.symm

variable [GrpObj G] {P : CommAlgCat R ⥤ Type} {X : Over (Spec R)}

/-- The action on a scheme whose functor of points has one. -/
theorem exists_modObj (j : ∀ A : CommAlgCat R, F.obj A ≃* ((algSpec R).obj (op A) ⟶ G))
    (hj : ∀ {A B : CommAlgCat R} (f : A ⟶ B) (g : F.obj A),
      j B (F.map f g) = (algSpec R).map f.op ≫ j A g)
    (e : P ≅ (algSpec R).rightOp ⋙ yoneda.obj X) [∀ A, MulAction (F.obj A) (P.obj A)]
    (hP : ∀ {A B : CommAlgCat R} (f : A ⟶ B) (g : F.obj A) (x : P.obj A),
      P.map f (g • x) = F.map f g • P.map f x) :
    ∃ (_ : ModObj G X) (i : ∀ A : CommAlgCat R, P.obj A ≃ ((algSpec R).obj (op A) ⟶ X)),
      (∀ A x, i A x = e.hom.app A x) ∧ ∀ A g x, i A (g • x) = j A g • i A x := by
  let i (A : CommAlgCat R) : P.obj A ≃ ((algSpec R).obj (op A) ⟶ X) := (e.app A).toEquiv
  have hi {A B : CommAlgCat R} (f : A ⟶ B) (x : P.obj A) :
      (algSpec R).map f.op ≫ i A x = i B (P.map f x) := congr($(e.hom.naturality f) x).symm
  have hi' {A B : CommAlgCat R} (f : A ⟶ B) (x : (algSpec R).obj (op A) ⟶ X) :
      (i B).symm ((algSpec R).map f.op ≫ x) = P.map f ((i A).symm x) := by
    rw [Equiv.symm_apply_eq, ← hi, Equiv.apply_symm_apply]
  have hj' {A B : CommAlgCat R} (f : A ⟶ B) (g : (algSpec R).obj (op A) ⟶ G) :
      (j B).symm ((algSpec R).map f.op ≫ g) = F.map f ((j A).symm g) := by
    rw [MulEquiv.symm_apply_eq, hj, MulEquiv.apply_symm_apply]
  obtain ⟨act, hact⟩ := exists_comp_eq_operation (X := G) (Y := X) (Z := X)
    (fun A g x => i A ((j A).symm g • (i A).symm x)) fun f g x => by
      rw [hi, hP, hi', hj']
  have h2 {A : CommAlgCat R} {W : Over (Spec R)} (t : (algSpec R).obj (op A) ⟶ W)
      (f : W ⟶ G ⊗ X) : t ≫ f ≫ act = i A ((j A).symm (t ≫ f ≫ fst G X) •
        (i A).symm (t ≫ f ≫ snd G X)) := by
    rw [← Category.assoc, hact, Category.assoc, Category.assoc]
  have h₁ : η[G] ▷ X ≫ act = (λ_ X).hom := over_hom_ext fun A t => by
    have h : t ≫ η[G] ▷ X ≫ fst G X = 1 := by
      rw [whiskerRight_fst, Hom.one_def, ← Category.assoc]
      exact congrArg (· ≫ η[G]) (toUnit_unique _ _)
    rw [h2, h, map_one, one_smul, Equiv.apply_symm_apply, whiskerRight_snd, leftUnitor_hom]
  have h₂ : μ[G] ▷ X ≫ act = (α_ G G X).hom ≫ G ◁ act ≫ act := over_hom_ext fun A t => by
    have h : t ≫ μ[G] ▷ X ≫ fst G X =
        (t ≫ fst (G ⊗ G) X ≫ fst G G) * (t ≫ fst (G ⊗ G) X ≫ snd G G) := by
      rw [whiskerRight_fst, Hom.mul_def, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ μ[G]) (by ext1 <;> simp)
    rw [h2, h, map_mul, mul_smul, ← Category.assoc (α_ G G X).hom, h2]
    simp only [Category.assoc, whiskerLeft_snd]
    rw [← Category.assoc (α_ G G X).hom (snd _ _) act, h2]
    simp
  let _ : ModObj G X := ⟨act, h₁, h₂⟩
  refine ⟨inferInstance, i, fun A x => rfl, fun A g x => ?_⟩
  have h := hact A (lift (j A g) (i A x))
  rw [lift_fst, lift_snd, Equiv.symm_apply_apply, MulEquiv.symm_apply_apply] at h
  exact h.symm

namespace QuotientStack

variable {k : Type} [Field k]

/-- **Algebraic quotient stacks are the quotients of varieties by affine algebraic groups.** A
quotient stack `S` is algebraic if and only if a smooth affine group scheme `G` acts on a separated
scheme `X` of finite type such that the points of `G` and `X` are the group and the space of `S`,
with the action. -/
theorem isAlgebraic_iff_exists_modObj (S : QuotientStack k) :
    S.IsAlgebraic ↔ ∃ (G X : Over (Spec (.of k))) (_ : GrpObj G) (_ : ModObj G X)
      (j : ∀ (A : Type) [CommRing A] [Algebra k A],
        S.Group A ≃* ((algSpec (.of k)).obj (op (.of k A)) ⟶ G))
      (i : ∀ (A : Type) [CommRing A] [Algebra k A],
        S.Points A ≃ ((algSpec (.of k)).obj (op (.of k A)) ⟶ X)),
      (IsAffine G.left ∧ Smooth G.hom) ∧
      (LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom ∧ IsSeparated X.hom) ∧
      (∀ {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (f : A →ₐ[k] B)
        (g : S.Group A), j B (mapGroup f g) =
          (algSpec (.of k)).map (CommAlgCat.ofHom f).op ≫ j A g) ∧
      (∀ {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (f : A →ₐ[k] B)
        (x : S.Points A), i B (mapPoint f x) =
          (algSpec (.of k)).map (CommAlgCat.ofHom f).op ≫ i A x) ∧
      ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A) (x : S.Points A),
        i A (g • x) = j A g • i A x := by
  constructor
  · rintro ⟨⟨G, hG, hG', ⟨e⟩⟩, X, hX, hX', hX'', ⟨e'⟩⟩
    obtain ⟨_, j, hj⟩ := exists_grpObj (R := .of k) (F := S.group) e
    have hj' {A B : CommAlgCat k} (f : A ⟶ B) (g : S.group.obj A) :
        j B (S.group.map f g) = (algSpec (.of k)).map f.op ≫ j A g := by
      rw [hj, hj]
      exact congr($(e.hom.naturality f) g)
    let _ := S.2.2.2.1
    obtain ⟨_, i, hi, hij⟩ := exists_modObj (R := .of k) (F := S.group) (P := S.space) j hj' e'
      S.space_map_smul
    have hi' {A B : CommAlgCat k} (f : A ⟶ B) (x : S.space.obj A) :
        i B (S.space.map f x) = (algSpec (.of k)).map f.op ≫ i A x := by
      rw [hi, hi]
      exact congr($(e'.hom.naturality f) x)
    exact ⟨G, X, inferInstance, inferInstance, fun A => j (.of k A), fun A => i (.of k A),
      ⟨hG, hG'⟩, ⟨hX, hX', hX''⟩, fun f => hj' (CommAlgCat.ofHom f),
      fun f => hi' (CommAlgCat.ofHom f), fun A => hij (.of k A)⟩
  · rintro ⟨G, X, _, _, j, i, ⟨hG, hG'⟩, ⟨hX, hX', hX''⟩, hj, hi, -⟩
    refine ⟨⟨G, hG, hG', ⟨NatIso.ofComponents (fun A => (j A).toEquiv.toIso) fun f => ?_⟩⟩,
      X, hX, hX', hX'', ⟨NatIso.ofComponents (fun A => (i A).toIso) fun f => ?_⟩⟩
    · ext g
      exact hj f.hom g
    · ext x
      exact hi f.hom x

end QuotientStack

end WebsterWilliamson
