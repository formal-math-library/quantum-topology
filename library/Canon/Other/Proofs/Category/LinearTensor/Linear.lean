import Canon.Other.Proofs.Category.LinearTensor

/-!
# The linear structure of the tensor product of linear categories

The tensor product is a linear category. It comes with the canonical bilinear bifunctor into it,
the linear functor out of it given by a bilinear bifunctor, and natural transformations checked on
pure morphisms.
-/

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace Canon

open CategoryTheory
open scoped TensorProduct

namespace LinearTensor

/-- The pair of two objects, as an object of the tensor product. -/
abbrev mk {k : Type w} {C : Type u₁} {D : Type u₂} (X : C) (Y : D) : LinearTensor k C D :=
  (X, Y)

variable {k : Type w} [CommRing k]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]

/-- The morphism of pairs given by a morphism in each category. -/
noncomputable def homMk {X Y : LinearTensor k C D} (f : X.fst ⟶ Y.fst) (g : X.snd ⟶ Y.snd) :
    X ⟶ Y :=
  f ⊗ₜ[k] g

/-- The spaces of morphisms of the tensor product are abelian groups and composition is
biadditive. -/
noncomputable instance preadditive : Preadditive (LinearTensor k C D) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.fst ⟶ Y.fst) ⊗[k] (X.snd ⟶ Y.snd)))
  add_comp X Y Z f f' g := LinearMap.map_add₂ (compBilin X Y Z) f f' g
  comp_add X Y Z f g g' := (compBilin X Y Z f).map_add g g'

/-- The tensor product of linear categories is linear. -/
noncomputable instance linear : Linear k (LinearTensor k C D) where
  homModule X Y := inferInstanceAs (Module k ((X.fst ⟶ Y.fst) ⊗[k] (X.snd ⟶ Y.snd)))
  smul_comp X Y Z r f g := LinearMap.map_smul₂ (compBilin X Y Z) r f g
  comp_smul X Y Z f r g := (compBilin X Y Z f).map_smul r g

@[simp]
lemma add_homMk {X Y : LinearTensor k C D} (f f' : X.fst ⟶ Y.fst) (g : X.snd ⟶ Y.snd) :
    homMk (k := k) (f + f') g = homMk f g + homMk f' g :=
  TensorProduct.add_tmul f f' g

@[simp]
lemma homMk_add {X Y : LinearTensor k C D} (f : X.fst ⟶ Y.fst) (g g' : X.snd ⟶ Y.snd) :
    homMk (k := k) f (g + g') = homMk f g + homMk f g' :=
  TensorProduct.tmul_add f g g'

/-- To prove a property of all morphisms of pairs it is enough to prove it for the pairs of
morphisms, for zero and for sums. -/
theorem hom_induction {X Y : LinearTensor k C D} {p : (X ⟶ Y) → Prop} (f : X ⟶ Y) (zero : p 0)
    (homMk : ∀ a b, p (homMk a b)) (add : ∀ a b, p a → p b → p (a + b)) : p f :=
  TensorProduct.induction_on f zero homMk add

lemma id_eq (X : LinearTensor k C D) : 𝟙 X = homMk (k := k) (𝟙 X.fst) (𝟙 X.snd) :=
  rfl

@[simp]
lemma homMk_comp_homMk {X Y Z : LinearTensor k C D} (f : X.fst ⟶ Y.fst) (g : X.snd ⟶ Y.snd)
    (f' : Y.fst ⟶ Z.fst) (g' : Y.snd ⟶ Z.snd) :
    homMk (k := k) f g ≫ homMk f' g' = homMk (f ≫ f') (g ≫ g') :=
  rfl

section Embed

variable (k C D)

/-- The canonical bilinear bifunctor into the tensor product: it sends a pair of objects to itself
and a pair of morphisms `f`, `g` to `f ⊗ g`. -/
noncomputable def pair : C ⥤ D ⥤ LinearTensor k C D where
  obj X :=
    { obj Y := ⟨X, Y⟩
      map g := homMk (k := k) (𝟙 X) g
      map_id _ := rfl
      map_comp g h := by simp }
  map f :=
    { app Y := homMk (k := k) f (𝟙 Y)
      naturality Y Y' g := by simp }
  map_id X := by ext; rfl
  map_comp f g := by ext; simp

end Embed

section Lift

variable {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E]
variable (F : C ⥤ D ⥤ E) [∀ X, (F.obj X).Additive] [∀ X, (F.obj X).Linear k]
  [∀ Y, (F.flip.obj Y).Additive] [∀ Y, (F.flip.obj Y).Linear k]

/-- The value of a bilinear bifunctor on a morphism of pairs, as a linear map. -/
noncomputable def liftMap (X Y : LinearTensor k C D) :
    (X.fst ⟶ Y.fst) ⊗[k] (X.snd ⟶ Y.snd) →ₗ[k]
      ((F.obj X.fst).obj X.snd ⟶ (F.obj Y.fst).obj Y.snd) :=
  TensorProduct.lift
    ((Linear.comp _ ((F.obj Y.fst).obj X.snd) _).compl₂ ((F.obj Y.fst).mapLinearMap k) ∘ₗ
      (F.flip.obj X.snd).mapLinearMap k)

/-- The linear functor out of the tensor product given by a bilinear bifunctor. -/
noncomputable def lift : LinearTensor k C D ⥤ E where
  obj X := (F.obj X.fst).obj X.snd
  map {X Y} f := liftMap F X Y f
  map_id X := by simp [id_eq, homMk, liftMap]
  map_comp {X Y Z} f g := by
    induction f using hom_induction with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | homMk a b =>
      induction g using hom_induction with
      | zero => simp
      | add c d hc hd => simp [hc, hd]
      | homMk c d =>
        rw [homMk_comp_homMk]
        simp [homMk, liftMap]

@[simp]
lemma lift_obj (X : LinearTensor k C D) : (lift (k := k) F).obj X = (F.obj X.fst).obj X.snd :=
  rfl

@[simp]
lemma lift_map_homMk {X Y : LinearTensor k C D} (f : X.fst ⟶ Y.fst) (g : X.snd ⟶ Y.snd) :
    (lift (k := k) F).map (homMk f g) = (F.map f).app X.snd ≫ (F.obj Y.fst).map g := by
  simp [lift, liftMap, homMk]

instance : (lift (k := k) F).Additive where
  map_add {X Y f g} := (liftMap F X Y).map_add f g

instance : (lift (k := k) F).Linear k where
  map_smul {X Y} f r := (liftMap F X Y).map_smul r f

end Lift

/-- A natural transformation of linear functors out of the tensor product: it is enough to be
natural in each variable separately. -/
noncomputable def natTransMk {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E]
    {G H : LinearTensor k C D ⥤ E} [G.Additive] [H.Additive] (app : ∀ X, G.obj X ⟶ H.obj X)
    (naturality : ∀ (X Y : LinearTensor k C D) (f : X.fst ⟶ Y.fst) (g : X.snd ⟶ Y.snd),
      G.map (homMk f g) ≫ app Y = app X ≫ H.map (homMk f g)) : G ⟶ H where
  app := app
  naturality X Y f := by
    induction f using hom_induction with
    | zero => simp
    | homMk a b => exact naturality X Y a b
    | add a b ha hb => simp [ha, hb]

end LinearTensor

end Canon
