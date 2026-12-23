/-
Cells of a tricategory over a string of arrows.
-/
import Canon.CategoryTheory.Tricategory.Algebraic
import Canon.Lemmas.Bicategory.TriangleComm

/-!
# Cells of a tricategory over a string of arrows

A string in a tricategory consists of arrows `f i j`, of 2-morphisms `χ i j k` from the composite of
`f i j` and `f j k` to `f i k`, and of 3-morphisms `ω i j k l` that compare their composites with
the associator. An arrow with a 2-morphism to `f i j` lies over the string. The composites of arrows
over a string lie over it, and so do the constraints of the composition and of the associator.

* `StatementNotions.SegalTricategory.tensorTri`, `StatementNotions.SegalTricategory.assocTri`: the
  triangles of a composite and of the associator.
* `StatementNotions.SegalTricategory.assocNat_triangleComm`: the naturality cells of the associator.
-/

universe w v u u₀

noncomputable section

open CategoryTheory Bicategory AlgebraicTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.SegalTricategory

variable {Obj : Type u₀} {Hom : Obj → Obj → Type u} [∀ a b, Bicategory.{w, v} (Hom a b)]
  {comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c}

section Composition

variable {a b c : Obj} {f : Hom a b} {g : Hom b c} {h : Hom a c} (χ : compObj comp f g ⟶ h)

/-- The triangle of a composite of two 2-morphisms. -/
def tensorTri {A A' : Hom a b} {B B' : Hom b c} {x : A ⟶ f} {x' : A' ⟶ f} {y : B ⟶ g}
    {y' : B' ⟶ g} {u : A ⟶ A'} {v : B ⟶ B'} (n : u ≫ x' ≅ x) (m : v ≫ y' ≅ y) :
    compHom comp u v ≫ compHom comp x' y' ≫ χ ≅ compHom comp x y ≫ χ :=
  (comp a b c).mapTri (o := (f, g)) (x := (x ×ₘ y)) (y := (x' ×ₘ y')) (u := (u ×ₘ v))
    (Iso.prod n m) χ

variable {A A' A'' : Hom a b} {B B' B'' : Hom b c} {x : A ⟶ f} {x' : A' ⟶ f} {x'' : A'' ⟶ f}
  {y : B ⟶ g} {y' : B' ⟶ g} {y'' : B'' ⟶ g}

/-- Composites of 3-morphisms over a string lie over it. -/
theorem map₂_triangleComm {u u₂ : A ⟶ A'} {v v₂ : B ⟶ B'} {n : u ≫ x' ≅ x} {n₂ : u₂ ≫ x' ≅ x}
    {m : v ≫ y' ≅ y} {m₂ : v₂ ≫ y' ≅ y} {t : u ⟶ u₂} {s : v ⟶ v₂} (ht : TriangleComm n n₂ t)
    (hs : TriangleComm m m₂ s) :
    TriangleComm (tensorTri χ n m) (tensorTri χ n₂ m₂) ((comp a b c).map₂ (t ×ₘ s)) :=
  (comp a b c).map₂_triangleComm (o := (f, g)) χ (x := (x ×ₘ y)) (y := (x' ×ₘ y'))
    (u := (u ×ₘ v)) (u' := (u₂ ×ₘ v₂)) (n := Iso.prod n m) (n' := Iso.prod n₂ m₂)
    (t := (t ×ₘ s)) (Prod.ext ht hs)

/-- The interchange lies over a string. -/
theorem compTensorator_triangleComm {u : A ⟶ A'} {u' : A' ⟶ A''} {v : B ⟶ B'} {v' : B' ⟶ B''}
    (n : u ≫ x' ≅ x) (n' : u' ≫ x'' ≅ x') (m : v ≫ y' ≅ y) (m' : v' ≫ y'' ≅ y') :
    TriangleComm (compTri (tensorTri χ n m) (tensorTri χ n' m'))
      (tensorTri χ (compTri n n') (compTri m m')) (compTensorator comp u u' v v').hom :=
  TriangleComm.inv (t := (comp a b c).mapComp (u ×ₘ v) (u' ×ₘ v'))
    ((comp a b c).mapComp_triangleComm (o := (f, g)) χ (x := (x ×ₘ y)) (y := (x' ×ₘ y'))
      (w := (x'' ×ₘ y'')) (u := (u ×ₘ v)) (v := (u' ×ₘ v')) (Iso.prod n m) (Iso.prod n' m'))

/-- The comparison of identities lies over a string. -/
theorem compIdIso_triangleComm (x : A ⟶ f) (y : B ⟶ g) :
    TriangleComm (tensorTri χ (λ_ x) (λ_ y)) (λ_ (compHom comp x y ≫ χ))
      (compIdIso comp A B).hom :=
  (comp a b c).mapId_triangleComm (o := (f, g)) χ (x ×ₘ y)

end Composition

section Associator

variable (associator : ∀ a b c d : Obj,
    Bicategory.Equivalence (assocSource comp a b c d) (assocTarget comp a b c d))
  {a b c d : Obj} {f₀₁ : Hom a b} {f₁₂ : Hom b c} {f₂₃ : Hom c d} {f₀₂ : Hom a c} {f₁₃ : Hom b d}
  {f₀₃ : Hom a d} {χ₀₁₂ : compObj comp f₀₁ f₁₂ ⟶ f₀₂} {χ₀₂₃ : compObj comp f₀₂ f₂₃ ⟶ f₀₃}
  {χ₁₂₃ : compObj comp f₁₂ f₂₃ ⟶ f₁₃} {χ₀₁₃ : compObj comp f₀₁ f₁₃ ⟶ f₀₃}
  (ω : assocApp associator f₀₁ f₁₂ f₂₃ ≫ compHom comp (𝟙 f₀₁) χ₁₂₃ ≫ χ₀₁₃ ≅
    compHom comp χ₀₁₂ (𝟙 f₂₃) ≫ χ₀₂₃)

/-- The triangle of the associator. -/
def assocTri {A : Hom a b} {B : Hom b c} {C : Hom c d} (x : A ⟶ f₀₁) (y : B ⟶ f₁₂) (z : C ⟶ f₂₃) :
    assocApp associator A B C ≫ compHom comp x (compHom comp y z ≫ χ₁₂₃) ≫ χ₀₁₃ ≅
      compHom comp (compHom comp x y ≫ χ₀₁₂) z ≫ χ₀₂₃ :=
  conjTri ((associator a b c d).hom.appTri (o := ((f₀₁, f₁₂), f₂₃)) ω (a := ((A, B), C))
      ((x ×ₘ y) ×ₘ z))
    (tensorTri χ₀₂₃ (Iso.refl (compHom comp x y ≫ χ₀₁₂)) (ρ_ z))
    (tensorTri χ₀₁₃ (ρ_ x) (Iso.refl (compHom comp y z ≫ χ₁₂₃)))

variable {A A' : Hom a b} {B B' : Hom b c} {C C' : Hom c d} {x : A ⟶ f₀₁} {x' : A' ⟶ f₀₁}
  {y : B ⟶ f₁₂} {y' : B' ⟶ f₁₂} {z : C ⟶ f₂₃} {z' : C' ⟶ f₂₃} {u : A ⟶ A'} {v : B ⟶ B'}
  {w : C ⟶ C'}

variable (χ₀₁₂ χ₀₂₃) in
theorem tensorTri_left (n : u ≫ x' ≅ x) (m : v ≫ y' ≅ y) (l : w ≫ z' ≅ z) :
    tensorTri χ₀₂₃ (tensorTri χ₀₁₂ n m) l =
      conjTri ((assocSource comp a b c d).mapTri (a := ((A, B), C)) (b := ((A', B'), C'))
          (o := ((f₀₁, f₁₂), f₂₃)) (x := (x ×ₘ y) ×ₘ z) (y := (x' ×ₘ y') ×ₘ z')
          (u := (u ×ₘ v) ×ₘ w) (Iso.prod (Iso.prod n m) l) (compHom comp χ₀₁₂ (𝟙 f₂₃) ≫ χ₀₂₃))
        (tensorTri χ₀₂₃ (Iso.refl (compHom comp x y ≫ χ₀₁₂)) (ρ_ z))
        (tensorTri χ₀₂₃ (Iso.refl (compHom comp x' y' ≫ χ₀₁₂)) (ρ_ z')) := by
  refine Eq.trans ?_ (congrArg (fun i => conjTri i _ _) (Pseudofunctor.mapTri_comp
    (prodMap (comp a b c) (Pseudofunctor.id (Hom c d))) (comp a c d) (a := ((A, B), C))
    (b := ((A', B'), C')) (o := ((f₀₁, f₁₂), f₂₃)) (x := (x ×ₘ y) ×ₘ z) (y := (x' ×ₘ y') ×ₘ z')
    (u := (u ×ₘ v) ×ₘ w) (Iso.prod (Iso.prod n m) l) _).symm)
  refine Eq.trans ?_ ((comp a c d).mapTri_whisker (a := (compObj comp A B, C))
    (b := (compObj comp A' B', C')) (o := (compObj comp f₀₁ f₁₂, f₂₃)) (o' := (f₀₂, f₂₃))
    (x := compHom comp x y ×ₘ z) (y := compHom comp x' y' ×ₘ z') (u := compHom comp u v ×ₘ w)
    (k := (χ₀₁₂ ×ₘ 𝟙 f₂₃)) _
    (Iso.prod (Iso.refl (compHom comp x y ≫ χ₀₁₂)) (ρ_ z))
    (Iso.prod (Iso.refl (compHom comp x' y' ≫ χ₀₁₂)) (ρ_ z')) χ₀₂₃)
  refine congrArg (fun i => (comp a c d).mapTri i χ₀₂₃) (Iso.ext (Prod.ext ?_ ?_))
  · change (α_ _ _ _).inv ≫ ((compTensorator comp u x' v y').hom ≫ (compHomIso comp n m).hom) ▷
        χ₀₁₂ = compHom comp u v ◁ 𝟙 _ ≫ (α_ _ _ _).inv ≫ ((compTensorator comp u x' v y').hom ≫
          (compHomIso comp n m).hom) ▷ χ₀₁₂ ≫ 𝟙 _
    simp
  · change l.hom = w ◁ (ρ_ z').inv ≫ (α_ w z' (𝟙 _)).inv ≫ (𝟙 _ ≫ l.hom) ▷ 𝟙 _ ≫ (ρ_ z).hom
    simp

variable (χ₁₂₃ χ₀₁₃) in
theorem tensorTri_right (n : u ≫ x' ≅ x) (m : v ≫ y' ≅ y) (l : w ≫ z' ≅ z) :
    tensorTri χ₀₁₃ n (tensorTri χ₁₂₃ m l) =
      conjTri ((assocTarget comp a b c d).mapTri (a := ((A, B), C)) (b := ((A', B'), C'))
          (o := ((f₀₁, f₁₂), f₂₃)) (x := (x ×ₘ y) ×ₘ z) (y := (x' ×ₘ y') ×ₘ z')
          (u := (u ×ₘ v) ×ₘ w) (Iso.prod (Iso.prod n m) l) (compHom comp (𝟙 f₀₁) χ₁₂₃ ≫ χ₀₁₃))
        (tensorTri χ₀₁₃ (ρ_ x) (Iso.refl (compHom comp y z ≫ χ₁₂₃)))
        (tensorTri χ₀₁₃ (ρ_ x') (Iso.refl (compHom comp y' z' ≫ χ₁₂₃))) := by
  refine Eq.trans ?_ (congrArg (fun i => conjTri i _ _)
    ((Pseudofunctor.mapTri_comp (prodAssoc (Hom a b) (Hom b c) (Hom c d))
      ((prodMap (Pseudofunctor.id (Hom a b)) (comp b c d)).comp (comp a b d)) (a := ((A, B), C))
      (b := ((A', B'), C')) (o := ((f₀₁, f₁₂), f₂₃)) (x := (x ×ₘ y) ×ₘ z)
      (y := (x' ×ₘ y') ×ₘ z') (u := (u ×ₘ v) ×ₘ w) (Iso.prod (Iso.prod n m) l) _).trans
    (Pseudofunctor.mapTri_comp (prodMap (Pseudofunctor.id (Hom a b)) (comp b c d)) (comp a b d)
      (a := (A, (B, C))) (b := (A', (B', C'))) (o := (f₀₁, (f₁₂, f₂₃))) (x := x ×ₘ (y ×ₘ z))
      (y := x' ×ₘ (y' ×ₘ z')) (u := u ×ₘ (v ×ₘ w)) _ _)).symm)
  refine Eq.trans ?_ ((comp a b d).mapTri_whisker (a := (A, compObj comp B C))
    (b := (A', compObj comp B' C')) (o := (f₀₁, compObj comp f₁₂ f₂₃)) (o' := (f₀₁, f₁₃))
    (x := x ×ₘ compHom comp y z) (y := x' ×ₘ compHom comp y' z') (u := u ×ₘ compHom comp v w)
    (k := (𝟙 f₀₁ ×ₘ χ₁₂₃)) _
    (Iso.prod (ρ_ x) (Iso.refl (compHom comp y z ≫ χ₁₂₃)))
    (Iso.prod (ρ_ x') (Iso.refl (compHom comp y' z' ≫ χ₁₂₃))) χ₀₁₃)
  refine congrArg (fun i => (comp a b d).mapTri i χ₀₁₃) (Iso.ext (Prod.ext ?_ ?_))
  · change n.hom = u ◁ (ρ_ x').inv ≫ (α_ u x' (𝟙 _)).inv ≫ (𝟙 _ ≫ 𝟙 _ ≫ n.hom) ▷ 𝟙 _ ≫ (ρ_ x).hom
    simp
  · change (α_ _ _ _).inv ≫ ((compTensorator comp v y' w z').hom ≫ (compHomIso comp m l).hom) ▷
        χ₁₂₃ = compHom comp v w ◁ 𝟙 _ ≫ (α_ _ _ _).inv ≫ ((compTensorator comp v y' w z').hom ≫
          (compHomIso comp (Iso.refl _ ≪≫ m) (Iso.refl _ ≪≫ l)).hom) ▷ χ₁₂₃ ≫ 𝟙 _
    simp

/-- The naturality cells of the associator lie over a string. -/
theorem assocNat_triangleComm (n : u ≫ x' ≅ x) (m : v ≫ y' ≅ y) (l : w ≫ z' ≅ z) :
    TriangleComm (compTri (tensorTri χ₀₂₃ (tensorTri χ₀₁₂ n m) l) (assocTri associator ω x' y' z'))
      (compTri (assocTri associator ω x y z) (tensorTri χ₀₁₃ n (tensorTri χ₁₂₃ m l)))
      (assocNat associator u v w).hom := by
  rw [tensorTri_left, tensorTri_right]
  exact ((associator a b c d).hom.naturality_triangleComm (o := ((f₀₁, f₁₂), f₂₃)) ω
    (x := (x ×ₘ y) ×ₘ z) (y := (x' ×ₘ y') ×ₘ z') (u := (u ×ₘ v) ×ₘ w)
    (Iso.prod (Iso.prod n m) l)).comp_conjTri _ _ _ _

end Associator

end StatementNotions.SegalTricategory
