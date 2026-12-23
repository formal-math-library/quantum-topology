import Canon.Lemmas.Tangle.FramedFlip
import Canon.Lemmas.Tangle.Ribbon.ClassCategory

/-!
# The alternating tensor product of classes of framed tangles

The mirror image in the plane of the drawing acts on classes of framed tangles
(`TangleB.FramedHom.mirrorClass`); it keeps composites, tensor products and vertical strands, and
it exchanges the two crossings and the two directions of the turns of the framing. In the
alternating tensor product the second factor is reflected once for each letter of the bottom word
of the first factor before it is placed to the right of the first. The words of one class have
lengths of one parity, so this is a monoidal structure on the classes
(`TangleB.FramedHom.alternatingMonoidal`), which differs from `TangleB.FramedHom.monoidal` in
nothing but the crossings and the framing of the moved factor.
-/

open CategoryTheory MonoidalCategory

namespace FramedTangleB

variable {a₁ c₁ a₂ c₂ a c : ℕ}

/-- The mirror image has the same words on the bottom and on the top line. -/
theorem HasEnds.mirror {T : FramedTangleB a c} {v w : List Bool} (h : T.HasEnds v w) :
    T.mirror.HasEnds v w :=
  h

/-- The framing of the mirror image is the reflected framing, with the vectors reversed. -/
theorem framing_mirror (T : FramedTangleB a c) :
    T.mirror.framing = (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      (TangleB.mirrorPoint q.1, mirrorVec q.2)) '' T.framing := by
  ext q
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · exact ⟨_, Or.inl ⟨i, t, ht, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨j, t, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩, rfl⟩
    · exact Or.inl ⟨i, t, ht, rfl⟩
    · exact Or.inr ⟨j, t, rfl⟩

/-- Reflecting a translate, along the plane `y = 0`, of a set of framing vectors. -/
theorem image_mirror_image_translate (S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) (x z : ℝ) :
    (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (TangleB.mirrorPoint q.1, mirrorVec q.2)) ''
        ((fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (x, 0, z), q.2)) '' S) =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (x, 0, z), q.2)) ''
        ((fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (TangleB.mirrorPoint q.1, mirrorVec q.2)) '' S) := by
  rw [Set.image_image, Set.image_image]
  refine Set.image_congr fun q _ => ?_
  exact Prod.ext (TangleB.mirrorPoint_add _ _ _) rfl

/-- The mirror image of a tensor product of framed tangles is a tensor product of the mirror
images. -/
theorem IsTensor.mirror {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
    {T : FramedTangleB a c} (h : T₁.IsTensor T₂ T) : T₁.mirror.IsTensor T₂.mirror T.mirror := by
  refine ⟨h.1.mirror, ?_⟩
  rw [framing_mirror, framing_mirror, framing_mirror, h.2, Set.image_union,
    image_mirror_image_translate]
  rfl

/-- The mirror image of a product of framed tangles is a product of the mirror images. -/
theorem IsProduct.mirror {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
    {T : FramedTangleB a c} (h : T₁.IsProduct T₂ T) : T₁.mirror.IsProduct T₂.mirror T.mirror := by
  refine ⟨h.1.mirror, ?_⟩
  rw [framing_mirror, framing_mirror, framing_mirror, h.2, Set.image_union,
    image_mirror_image_translate]
  rfl

/-- The vertical strands are their own mirror image. -/
theorem mirror_strands (v : List Bool) :
    (FramedTangleB.strands v).mirror = FramedTangleB.strands v :=
  ext_of (TangleB.mirror_strands v) (fun i t => by
    show mirrorVec ((0, -1, 0) : ℝ × ℝ × ℝ) = (0, -1, 0)
    simp [mirrorVec]) fun j => j.elim0

end FramedTangleB

namespace TangleB

namespace FramedHom

variable {u v w z : List Bool}

/-- The mirror image of a class of framed tangles: the class of the mirror images of its
members. -/
def mirrorClass (f : FramedHom v w) : FramedHom v w :=
  Quot.lift (fun S => mk S.1.2.2.mirror S.2.mirror)
    (by
      rintro ⟨⟨_, _, _⟩, h⟩ ⟨⟨_, _, _⟩, h'⟩ ⟨a, c, T, T', e, e', hT⟩
      obtain ⟨rfl, e⟩ := Sigma.mk.inj e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj (eq_of_heq e)
      obtain rfl := eq_of_heq e
      obtain ⟨rfl, e'⟩ := Sigma.mk.inj e'
      obtain ⟨rfl, e'⟩ := Sigma.mk.inj (eq_of_heq e')
      obtain rfl := eq_of_heq e'
      exact mk_eq_mk_of_freeEndIsotopic h.mirror h'.mirror hT.mirror) f

/-- The mirror image of the class of a framed tangle is the class of its mirror image. -/
theorem mirrorClass_mk {a c : ℕ} {T : FramedTangleB a c} (h : T.HasEnds v w) :
    mirrorClass (mk T h) = mk T.mirror h.mirror :=
  rfl

/-- Taking the mirror image of a class twice gives the class back. -/
theorem mirrorClass_mirrorClass (f : FramedHom v w) : mirrorClass (mirrorClass f) = f := by
  obtain ⟨a, c, T, hT, rfl⟩ := exists_isClassOf f
  rw [mirrorClass_mk, mirrorClass_mk]
  have e := T.mirror_mirror
  congr 1

/-- The mirror image fixes the classes of vertical strands. -/
theorem mirrorClass_strands (v : List Bool) : mirrorClass (strands v) = strands v := by
  show mk (FramedTangleB.strands v).mirror _ = mk (FramedTangleB.strands v) _
  congr 1
  exact FramedTangleB.mirror_strands v

/-- The mirror image of a tensor product of classes is the tensor product of the mirror
images. -/
theorem mirrorClass_tensor (f : FramedHom u v) (g : FramedHom w z) :
    mirrorClass (tensor f g) = tensor (mirrorClass f) (mirrorClass g) := by
  obtain ⟨_, _, _, _, _, _, S, T, U, ⟨hS, rfl⟩, ⟨hT, rfl⟩, ⟨hU, e⟩, hP⟩ := isTensor_tensor f g
  rw [e, mirrorClass_mk, mirrorClass_mk, mirrorClass_mk]
  exact (tensor_mk hS.mirror hT.mirror hP.mirror hU.mirror).symm

/-- The mirror image of a composite of classes is the composite of the mirror images. -/
theorem mirrorClass_comp (f : FramedHom u v) (g : FramedHom v w) :
    mirrorClass (comp f g) = comp (mirrorClass f) (mirrorClass g) := by
  obtain ⟨_, _, _, _, _, _, S, T, U, ⟨hS, rfl⟩, ⟨hT, rfl⟩, ⟨hU, e⟩, hP⟩ := isComp_comp f g
  rw [e, mirrorClass_mk, mirrorClass_mk, mirrorClass_mk]
  exact (comp_mk hS.mirror hT.mirror hP.mirror hU.mirror).symm

/-! ### The mirror image applied once for each letter of a word -/

/-- The class `f` reflected once for each letter of the word `x`: its mirror image if `x` has an
odd number of letters, and `f` itself if not. -/
def mirrorBy : List Bool → FramedHom v w → FramedHom v w
  | [], f => f
  | _ :: x, f => mirrorClass (mirrorBy x f)

/-- Reflecting once for each letter of a concatenated word is reflecting for each part. -/
theorem mirrorBy_append : ∀ (x y : List Bool) (f : FramedHom v w),
    mirrorBy (x ++ y) f = mirrorBy x (mirrorBy y f)
  | [], _, _ => rfl
  | _ :: x, y, f => congrArg mirrorClass (mirrorBy_append x y f)

/-- Reflecting once for each letter depends only on the parity of the number of letters. -/
theorem mirrorBy_eq_ite : ∀ (x : List Bool) (f : FramedHom v w),
    mirrorBy x f = if Even x.length then f else mirrorClass f
  | [], _ => (if_pos Even.zero).symm
  | b :: x, f => by
    show mirrorClass (mirrorBy x f) = _
    rw [mirrorBy_eq_ite x f, List.length_cons]
    by_cases h : Even x.length
    · rw [if_pos h, if_neg (fun h' => Nat.even_add_one.1 h' h)]
    · rw [if_neg h, if_pos (Nat.even_add_one.2 h), mirrorClass_mirrorClass]

/-- The two words of a class give the same reflection of other classes. -/
theorem mirrorBy_congr {x y : List Bool} (f : FramedHom x y) (g : FramedHom v w) :
    mirrorBy x g = mirrorBy y g := by
  obtain ⟨a, c, T, ⟨rfl, rfl⟩, -⟩ := exists_isClassOf f
  have h := T.length_topWord_add_length_botWord
  rw [mirrorBy_eq_ite, mirrorBy_eq_ite]
  have e : Even T.botWord.length ↔ Even T.topWord.length := by
    simp only [Nat.even_iff]
    omega
  simp only [e]

/-- The reflections for the letters of a word fix the classes of vertical strands. -/
theorem mirrorBy_strands : ∀ x v : List Bool, mirrorBy x (strands v) = strands v
  | [], _ => rfl
  | _ :: x, v => (congrArg mirrorClass (mirrorBy_strands x v)).trans (mirrorClass_strands v)

/-- The reflections for the letters of a word keep tensor products. -/
theorem mirrorBy_tensor : ∀ (x : List Bool) (f : FramedHom u v) (g : FramedHom w z),
    mirrorBy x (tensor f g) = tensor (mirrorBy x f) (mirrorBy x g)
  | [], _, _ => rfl
  | _ :: x, f, g => (congrArg mirrorClass (mirrorBy_tensor x f g)).trans (mirrorClass_tensor _ _)

/-- The reflections for the letters of a word keep composites. -/
theorem mirrorBy_comp : ∀ (x : List Bool) (f : FramedHom u v) (g : FramedHom v w),
    mirrorBy x (comp f g) = comp (mirrorBy x f) (mirrorBy x g)
  | [], _, _ => rfl
  | _ :: x, f, g => (congrArg mirrorClass (mirrorBy_comp x f g)).trans (mirrorClass_comp _ _)

/-! ### The alternating tensor product -/

/-- The alternating tensor product of two classes: the second is reflected once for each letter
of the bottom word of the first and then placed to the right of it. -/
noncomputable def alternatingTensor (f : FramedHom u v) (g : FramedHom w z) :
    FramedHom (u ++ w) (v ++ z) :=
  tensor f (mirrorBy u g)

/-- The alternating tensor product is associative. -/
theorem alternatingTensor_assoc {x y : List Bool} (f : FramedHom u v) (g : FramedHom w z)
    (h : FramedHom x y) : HEq (alternatingTensor (alternatingTensor f g) h)
      (alternatingTensor f (alternatingTensor g h)) := by
  unfold alternatingTensor
  rw [mirrorBy_append, mirrorBy_tensor]
  exact tensor_assoc f _ _

/-- The interchange law for the alternating tensor product. -/
theorem alternatingTensor_comp {x y y' : List Bool} (f : FramedHom u v) (f' : FramedHom v w)
    (g : FramedHom x y) (g' : FramedHom y y') :
    alternatingTensor (comp f f') (comp g g') =
      comp (alternatingTensor f g) (alternatingTensor f' g') := by
  unfold alternatingTensor
  rw [mirrorBy_comp, tensor_comp, mirrorBy_congr f g']

attribute [local instance] category

/-- The alternating tensor product of the category of classes of framed tangles: concatenation
of words and the alternating tensor product of classes. -/
@[reducible] noncomputable def alternatingMonoidalStruct : MonoidalCategoryStruct (List Bool) where
  tensorObj v w := v ++ w
  tensorHom f g := alternatingTensor f g
  whiskerLeft v _ _ f := alternatingTensor (strands v) f
  whiskerRight f w := tensor f (strands w)
  tensorUnit := []
  associator u v w := eqToIso (List.append_assoc u v w)
  leftUnitor v := Iso.refl v
  rightUnitor v := eqToIso (List.append_nil v)

attribute [local instance] alternatingMonoidalStruct

/-- The classes of framed tangles form a monoidal category with the alternating tensor
product. -/
@[reducible] noncomputable def alternatingMonoidal : MonoidalCategory (List Bool) :=
  MonoidalCategory.ofTensorHom (C := List Bool)
    (id_tensorHom_id := fun X Y => by
      show tensor (strands X) (mirrorBy X (strands Y)) = strands (X ++ Y)
      rw [mirrorBy_strands, tensor_strands])
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun f Y => congrArg (tensor f) (mirrorBy_strands _ Y))
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => (alternatingTensor_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := fun f₁ f₂ f₃ =>
      comp_eqToHom_of_heq (alternatingTensor_assoc f₁ f₂ f₃) (List.append_assoc _ _ _)
        (List.append_assoc _ _ _))
    (leftUnitor_naturality := fun f =>
      (Category.comp_id _).trans ((strands_nil_tensor f).trans (Category.id_comp _).symm))
    (rightUnitor_naturality := fun f =>
      comp_eqToHom_of_heq ((heq_of_eq (congrArg (tensor f) (mirrorBy_strands _ []))).trans
        (tensor_strands_nil f)) (List.append_nil _) (List.append_nil _))
    (pentagon := fun W X Y Z => by
      show tensor (eqToHom (List.append_assoc W X Y))
          (mirrorBy (W ++ X ++ Y) (strands Z)) ≫
          eqToHom (List.append_assoc W (X ++ Y) Z) ≫
            tensor (strands W) (mirrorBy W (eqToHom (List.append_assoc X Y Z))) =
        eqToHom (List.append_assoc (W ++ X) Y Z) ≫ eqToHom (List.append_assoc W X (Y ++ Z))
      have key : ∀ {x y : List Bool} (h : x = y),
          mirrorBy W (eqToHom h : x ⟶ y) = eqToHom h := by
        intro x y h
        subst h
        exact mirrorBy_strands W x
      rw [key, mirrorBy_strands, tensor_eqToHom_strands, tensor_strands_eqToHom, eqToHom_trans, eqToHom_trans,
        eqToHom_trans])
    (triangle := fun X Y => by
      show eqToHom (List.append_assoc X [] Y) ≫
          (tensor (strands X) (mirrorBy X (strands Y)) : X ++ Y ⟶ X ++ Y) =
        tensor (eqToHom (List.append_nil X)) (mirrorBy (X ++ []) (strands Y))
      have hX : ∀ x : List Bool, mirrorBy x (strands Y) = strands Y := fun x =>
        mirrorBy_strands x Y
      simp only [hX]
      rw [tensor_eqToHom_strands]
      exact (congrArg (eqToHom (List.append_assoc X [] Y) ≫ ·) (tensor_strands X Y)).trans
        (Category.comp_id _))

end FramedHom

end TangleB
