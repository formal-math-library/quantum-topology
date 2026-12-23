import Canon.TemperleyLieb.Category
import Canon.Lemmas.TemperleyLieb.TensorLaws
import Canon.Lemmas.TemperleyLieb.TensorUnit
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The monoidal structure of the Temperley–Lieb category

Juxtaposition of diagrams makes the Temperley–Lieb category a monoidal `k`-linear category: the
tensor product of the objects `a` and `b` is `a + b`, the tensor product of morphisms is
juxtaposition (`tensorLin`), the unit object is `0`, and the associator and the unitors are the
identifications of equal natural numbers.

* `Diagram.tensor_assoc_heq`, `tensorLin_assoc_heq`: juxtaposition is associative up to the
  identification of `m + m' + m''` with `m + (m' + m'')`;
* `TLCat.monoidalCategory`, `TLCat.monoidalPreadditiveB`, `TLCat.monoidalLinear`: the instances;
* `TLCat.tensorObj_obj`, `TLCat.tensorHom_eq_tensorLin`: the tensor product in terms of `+` and
  `tensorLin`.
-/

namespace TemperleyLiebB

open CategoryTheory MonoidalCategory

universe u

variable {m n m' n' m'' n'' : ℕ}

namespace Diagram

/-- Juxtaposition of diagrams is associative, up to the identification of `m + m' + m''` with
`m + (m' + m'')`. -/
theorem tensor_assoc_heq (D : Diagram m n) (E : Diagram m' n') (F : Diagram m'' n'') :
    HEq ((D.tensor E).tensor F) (D.tensor (E.tensor F)) := by
  refine heq_of_cast (Nat.add_assoc m m' m'') (Nat.add_assoc n n' n'') _ _ fun v => ?_
  have key := assocCast_tensorPartner D.1 E.1 F.1
    (Sum.map (Fin.cast (Nat.add_assoc m m' m'').symm) (Fin.cast (Nat.add_assoc n n' n'').symm) v)
  have hc : ∀ w : Fin (m + (m' + m'')) ⊕ Fin (n + (n' + n'')),
      assocCast m n m' n' m'' n''
        (Sum.map (Fin.cast (Nat.add_assoc m m' m'').symm)
          (Fin.cast (Nat.add_assoc n n' n'').symm) w) = w := by
    rintro (i | j) <;> rfl
  have hc' : ∀ w : Fin (m + m' + m'') ⊕ Fin (n + n' + n''),
      Sum.map (Fin.cast (Nat.add_assoc m m' m'').symm) (Fin.cast (Nat.add_assoc n n' n'').symm)
        (assocCast m n m' n' m'' n'' w) = w := by
    rintro (i | j) <;> rfl
  rw [hc] at key
  exact (hc' _).symm.trans (congrArg _ key)

end Diagram

variable {k : Type u} [CommRing k] {δ : k}

/-- Juxtaposition of combinations of diagrams is associative, up to the identification of
`m + m' + m''` with `m + (m' + m'')`. -/
theorem tensorLin_assoc_heq (x : Diagram m n →₀ k) (y : Diagram m' n' →₀ k)
    (z : Diagram m'' n'' →₀ k) :
    HEq (tensorLin (tensorLin x y) z) (tensorLin x (tensorLin y z)) := by
  let φ : Diagram (m + (m' + m'')) (n + (n' + n'')) → Diagram (m + m' + m'') (n + n' + n'') :=
    fun D => cast (by rw [Nat.add_assoc m m' m'', Nat.add_assoc n n' n'']) D
  have hφ : ∀ D, HEq (φ D) D := fun D => cast_heq _ D
  have h : tensorLin (tensorLin x y) z = Finsupp.mapDomain φ (tensorLin x (tensorLin y z)) := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp only [LinearMap.map_add₂, h₁, h₂, Finsupp.mapDomain_add]
    | single D r =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y₁ y₂ h₁ h₂ =>
        simp only [map_add, LinearMap.add_apply, h₁, h₂, Finsupp.mapDomain_add]
      | single E r' =>
        induction z using Finsupp.induction_linear with
        | zero => simp
        | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂, Finsupp.mapDomain_add]
        | single F r'' =>
          rw [tensorLin_single_single, tensorLin_single_single, tensorLin_single_single,
            tensorLin_single_single, Finsupp.mapDomain_single, mul_assoc]
          congr 1
          exact (eq_of_heq ((hφ _).trans (Diagram.tensor_assoc_heq D E F).symm)).symm
  rw [h]
  exact mapDomain_heq (Nat.add_assoc m m' m'') (Nat.add_assoc n n' n'') φ hφ _

/-- Two morphisms that are equal up to identifications of their sources and of their targets are
intertwined by the corresponding `eqToHom`s. -/
theorem comp_eqToHom_of_heq {C : Type*} [Category C] {X X' Y Y' : C} (e₁ : X = X')
    (e₂ : Y = Y') (a : X ⟶ Y) (b : X' ⟶ Y') (h : HEq a b) :
    a ≫ eqToHom e₂ = eqToHom e₁ ≫ b := by
  subst e₁ e₂
  simpa using eq_of_heq h

/-- The data of the monoidal structure of the Temperley–Lieb category: the tensor product of
objects is the sum of natural numbers, the tensor product of morphisms is juxtaposition, the
unit is `0`, and the associator and the unitors are the identifications of equal natural
numbers. -/
noncomputable instance TLCat.monoidalCategoryStruct : MonoidalCategoryStruct (TLCat k δ) where
  tensorObj a b := TLCat.obj k δ (Nat.add a b)
  whiskerLeft a {_ _} f := tensorLin (𝟙 (TLCat.obj k δ a)) f
  whiskerRight f c := tensorLin f (𝟙 (TLCat.obj k δ c))
  tensorHom f g := tensorLin f g
  tensorUnit := TLCat.obj k δ 0
  associator a b c := eqToIso (congrArg (TLCat.obj k δ) (Nat.add_assoc a b c))
  leftUnitor a := eqToIso (congrArg (TLCat.obj k δ) (Nat.zero_add a))
  rightUnitor a := eqToIso (congrArg (TLCat.obj k δ) (Nat.add_zero a))

/-- The tensor product of objects of the Temperley–Lieb category is the sum of natural numbers. -/
theorem TLCat.tensorObj_obj (a b : ℕ) :
    TLCat.obj k δ a ⊗ TLCat.obj k δ b = TLCat.obj k δ (a + b) :=
  rfl

/-- The tensor product of morphisms of the Temperley–Lieb category is juxtaposition. -/
theorem TLCat.tensorHom_eq_tensorLin {a b c d : ℕ} (f : TLCat.obj k δ a ⟶ TLCat.obj k δ b)
    (g : TLCat.obj k δ c ⟶ TLCat.obj k δ d) : f ⊗ₘ g = tensorLin f g :=
  rfl

/-- The tensor product of two identities is an identity. -/
theorem TLCat.id_tensorHom_id (a b : ℕ) :
    𝟙 (TLCat.obj k δ a) ⊗ₘ 𝟙 (TLCat.obj k δ b) = 𝟙 (TLCat.obj k δ (a + b)) :=
  tensorLin_id_id a b

/-- Tensoring an identification of objects with an identity on its right gives an
identification of objects. -/
theorem TLCat.eqToHom_tensorHom_id {a b : ℕ} (h : a = b) (c : ℕ) :
    eqToHom (congrArg (TLCat.obj k δ) h) ⊗ₘ 𝟙 (TLCat.obj k δ c) =
      eqToHom (congrArg (fun a => TLCat.obj k δ (a + c)) h) := by
  subst h
  exact TLCat.id_tensorHom_id a c

/-- Tensoring an identification of objects with an identity on its left gives an
identification of objects. -/
theorem TLCat.id_tensorHom_eqToHom (c : ℕ) {a b : ℕ} (h : a = b) :
    𝟙 (TLCat.obj k δ c) ⊗ₘ eqToHom (congrArg (TLCat.obj k δ) h) =
      eqToHom (congrArg (fun a => TLCat.obj k δ (c + a)) h) := by
  subst h
  exact TLCat.id_tensorHom_id c a

/-- The pentagon identity for the identifications `a + b + c = a + (b + c)`. -/
theorem TLCat.pentagon_aux (a b c d : ℕ) :
    (eqToHom (congrArg (TLCat.obj k δ) (Nat.add_assoc a b c)) ⊗ₘ 𝟙 (TLCat.obj k δ d)) ≫
        eqToHom (congrArg (TLCat.obj k δ) (Nat.add_assoc a (b + c) d)) ≫
          (𝟙 (TLCat.obj k δ a) ⊗ₘ eqToHom (congrArg (TLCat.obj k δ) (Nat.add_assoc b c d))) =
      eqToHom (congrArg (TLCat.obj k δ) (Nat.add_assoc (a + b) c d)) ≫
        eqToHom (congrArg (TLCat.obj k δ) (Nat.add_assoc a b (c + d))) :=
  (congrArg₂ (· ≫ ·) (TLCat.eqToHom_tensorHom_id (Nat.add_assoc a b c) d)
    (congrArg₂ (· ≫ ·) rfl (TLCat.id_tensorHom_eqToHom a (Nat.add_assoc b c d)))).trans
    ((congrArg₂ (· ≫ ·) rfl (eqToHom_trans _ _)).trans
      ((eqToHom_trans _ _).trans (eqToHom_trans _ _).symm))

/-- The triangle identity for the identifications `a + 0 = a` and `0 + b = b`. -/
theorem TLCat.triangle_aux (a b : ℕ) :
    eqToHom (congrArg (TLCat.obj k δ) (Nat.add_assoc a 0 b)) ≫
        (𝟙 (TLCat.obj k δ a) ⊗ₘ eqToHom (congrArg (TLCat.obj k δ) (Nat.zero_add b))) =
      eqToHom (congrArg (TLCat.obj k δ) (Nat.add_zero a)) ⊗ₘ 𝟙 (TLCat.obj k δ b) :=
  ((congrArg₂ (· ≫ ·) rfl (TLCat.id_tensorHom_eqToHom a (Nat.zero_add b))).trans
    (eqToHom_trans _ _)).trans (TLCat.eqToHom_tensorHom_id (Nat.add_zero a) b).symm

/-- The Temperley–Lieb category is monoidal under juxtaposition. -/
noncomputable instance TLCat.monoidalCategory : MonoidalCategory (TLCat k δ) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun a b => TLCat.id_tensorHom_id a b)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => compose_tensorLin δ f₁ g₁ f₂ g₂)
    (associator_naturality := fun {a b c a' b' c'} f₁ f₂ f₃ =>
      comp_eqToHom_of_heq (congrArg (TLCat.obj k δ) (Nat.add_assoc a b c))
        (congrArg (TLCat.obj k δ) (Nat.add_assoc a' b' c')) _ _ (tensorLin_assoc_heq f₁ f₂ f₃))
    (leftUnitor_naturality := fun {a b} f =>
      comp_eqToHom_of_heq (congrArg (TLCat.obj k δ) (Nat.zero_add a))
        (congrArg (TLCat.obj k δ) (Nat.zero_add b)) _ _ (tensorLin_id_zero_left_heq f))
    (rightUnitor_naturality := fun {a b} f =>
      comp_eqToHom_of_heq (congrArg (TLCat.obj k δ) (Nat.add_zero a))
        (congrArg (TLCat.obj k δ) (Nat.add_zero b)) _ _ (heq_of_eq (tensorLin_id_zero f)))
    (pentagon := fun a b c d => TLCat.pentagon_aux a b c d)
    (triangle := fun a b => TLCat.triangle_aux a b)

instance TLCat.monoidalPreadditiveB : MonoidalPreadditive (TLCat k δ) where
  whiskerLeft_zero := map_zero (tensorLin _)
  zero_whiskerRight := LinearMap.map_zero₂ tensorLin _
  whiskerLeft_add f g := map_add (tensorLin _) f g
  add_whiskerRight f g := LinearMap.map_add₂ tensorLin f g _

instance TLCat.monoidalLinear : MonoidalLinear k (TLCat k δ) where
  whiskerLeft_smul _ _ _ r f := map_smul (tensorLin _) r f
  smul_whiskerRight r _ _ f _ := LinearMap.map_smul₂ tensorLin r f _

end TemperleyLiebB
