/-
An algebra whose right modules form a semisimple category and whose left modules do not.
-/
import Canon.Lemmas.TensorCat.Dual.SeparableMop
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.TensorCat.RightModule
import Mathlib.CategoryTheory.Monoidal.Opposite.Mon

/-!
# An algebra that is semisimple on one side only

The monoid with the elements `1`, `a`, `b` and the products `x a = a`, `x b = b` is ordered by
`1 ≤ a` and `b ≤ a`.  The rational multiples of its relations `x ≤ y` are the morphisms of a
monoidal category with three objects.  There `a` is an algebra.  Its only right module is `a`
itself, which is simple.  Its left modules are `a` and `b`, and `b` is a proper subobject of `a`,
which has no complement.

* `FurtherNotions.OneSidedSemisimple.isSemisimple_rightMod`: the right modules are semisimple.
* `FurtherNotions.OneSidedSemisimple.not_isSemisimple_leftMod`: the left modules are not.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat

namespace FurtherNotions.OneSidedSemisimple

/-- The elements `1`, `a` and `b` of the monoid. -/
inductive Element
  | one
  | a
  | b
  deriving DecidableEq

namespace Element

instance : Fintype Element := ⟨{one, a, b}, by rintro (_ | _ | _) <;> decide⟩

/-- The product: `x 1 = x`, `x a = a` and `x b = b`. -/
def mul : Element → Element → Element
  | x, one => x
  | _, y => y

/-- The order: `1 ≤ a` and `b ≤ a`. -/
def Le (x y : Element) : Prop := x = y ∨ y = a

instance : DecidableRel Le := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem Le.trans : ∀ {x y z : Element}, x.Le y → y.Le z → x.Le z := by decide

theorem Le.mul : ∀ {x y x' y' : Element}, x.Le x' → y.Le y' → (x.mul y).Le (x'.mul y') := by
  decide

theorem mul_assoc : ∀ x y z : Element, (x.mul y).mul z = x.mul (y.mul z) := by decide

theorem one_mul : ∀ x : Element, one.mul x = x := by decide

/-- The multiples of the relation `x ≤ y`: the rational numbers if it holds, and `0` if not. -/
def multiples (x y : Element) : AddSubgroup ℚ where
  carrier := {r | r ≠ 0 → x.Le y}
  zero_mem' h := absurd rfl h
  add_mem' hr hs h := by_contra fun hn =>
    h (by rw [not_ne_iff.1 (mt hr hn), not_ne_iff.1 (mt hs hn), add_zero])
  neg_mem' hr h := hr (neg_ne_zero.1 h)

/-- The multiple `1` of a relation. -/
def rel {x y : Element} (h : x.Le y) : multiples x y := ⟨1, fun _ => h⟩

instance : Category Element where
  Hom x y := multiples x y
  id _ := rel (.inl rfl)
  comp f g := ⟨f.1 * g.1, fun h =>
    (f.2 (left_ne_zero_of_mul h)).trans (g.2 (right_ne_zero_of_mul h))⟩
  id_comp _ := Subtype.ext (_root_.one_mul _)
  comp_id _ := Subtype.ext (mul_one _)
  assoc _ _ _ := Subtype.ext (_root_.mul_assoc _ _ _)

instance : Preadditive Element where
  homGroup x y := inferInstanceAs (AddCommGroup (multiples x y))
  add_comp _ _ _ _ _ _ := Subtype.ext (add_mul _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (mul_add _ _ _)

/-- Equal elements are isomorphic. -/
def isoOfEq {x y : Element} (h : x = y) : x ≅ y where
  hom := rel (.inl h)
  inv := rel (.inl h.symm)
  hom_inv_id := Subtype.ext (mul_one _)
  inv_hom_id := Subtype.ext (mul_one _)

instance : MonoidalCategory Element where
  tensorObj x y := x.mul y
  tensorUnit := one
  tensorHom f g := ⟨f.1 * g.1, fun h =>
    (f.2 (left_ne_zero_of_mul h)).mul (g.2 (right_ne_zero_of_mul h))⟩
  whiskerLeft x _ _ f := ⟨f.1, fun h => Le.mul (.inl rfl) (f.2 h)⟩
  whiskerRight f x := ⟨f.1, fun h => (f.2 h).mul (.inl rfl)⟩
  associator x y z := isoOfEq (mul_assoc x y z)
  leftUnitor x := isoOfEq (one_mul x)
  rightUnitor x := isoOfEq rfl
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := Subtype.ext (mul_one _)
  tensorHom_comp_tensorHom _ _ _ _ := Subtype.ext (mul_mul_mul_comm _ _ _ _)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f g h := Subtype.ext <| by
    change f.1 * g.1 * h.1 * 1 = 1 * (f.1 * (g.1 * h.1)); ring
  leftUnitor_naturality f := Subtype.ext (mul_comm f.1 1)
  rightUnitor_naturality f := Subtype.ext (mul_comm f.1 1)
  pentagon _ _ _ _ := Subtype.ext (by change (1 : ℚ) * (1 * 1) = 1 * 1; norm_num)
  triangle _ _ := Subtype.ext (mul_one _)

instance : MonoidalPreadditive Element where
  whiskerLeft_zero := rfl
  zero_whiskerRight := rfl
  whiskerLeft_add _ _ := rfl
  add_whiskerRight _ _ := rfl

/-- The element `a` is an algebra, as `1 ≤ a` and `a a = a`. -/
instance : MonObj a where
  one := rel (.inr rfl)
  mul := rel (.inl rfl)
  one_mul := Subtype.ext (mul_one _)
  mul_one := Subtype.ext (mul_one _)
  mul_assoc := Subtype.ext (by change (1 : ℚ) * 1 = 1 * (1 * 1); norm_num)

end Element

open Element

/-- The algebra acts on no element but itself, and by the multiple `1`. -/
theorem rightMod_eq (M : RightMod a) : M.X = a ∧ M.act.1 = 1 := by
  have h : M.act.1 = 1 := (_root_.one_mul _).symm.trans (congrArg Subtype.val M.act_one)
  refine ⟨?_, h⟩
  have : ∀ x : Element, (x.mul a).Le x → x = a := by decide
  exact this _ (M.act.2 (by rw [h]; exact one_ne_zero))

/-- Every right module is simple. -/
instance simple_rightMod (M : RightMod a) : Simple M where
  mono_isIso_iff_nonzero {N} f _ := by
    obtain ⟨hM, hM'⟩ := rightMod_eq M
    obtain ⟨hN, hN'⟩ := rightMod_eq N
    refine ⟨?_, fun hf => ?_⟩
    · rintro ⟨g, -, hg⟩ rfl
      have h : g.1.1 * 0 = 1 := congrArg (fun h => h.1.1) hg
      simp at h
    · have h : f.1.1 ≠ 0 := fun h => hf (Subtype.ext (Subtype.ext h))
      let g : M ⟶ N := ⟨⟨f.1.1⁻¹, fun _ => .inl (hM.trans hN.symm)⟩,
        Subtype.ext (by
          change M.act.1 * f.1.1⁻¹ = f.1.1⁻¹ * N.act.1
          rw [hM', hN', mul_comm])⟩
      exact ⟨g, Subtype.ext (Subtype.ext (mul_inv_cancel₀ h)),
        Subtype.ext (Subtype.ext (inv_mul_cancel₀ h))⟩

/-- **The right modules form a semisimple category.** -/
theorem isSemisimple_rightMod : IsSemisimple (RightMod a) :=
  ⟨fun M => .of_simple M⟩

attribute [local instance] mopPreadditiveStructure unmopFunctor_additive

local instance : MonoidalPreadditive Elementᴹᵒᵖ := monoidalPreadditive_mop

/-- The element `x` with `a x ≤ x` as a left module, that is, a right module for the other order of
products. -/
def leftModule (x : Element) (h : (a.mul x).Le x) : RightMod (mop a) where
  X := mop x
  act := Quiver.Hom.mop (show a ⊗ x ⟶ x from rel h)
  act_one := MonoidalOpposite.hom_ext (Subtype.ext (mul_one _))
  act_mul := MonoidalOpposite.hom_ext (Subtype.ext (by
    change (1 : ℚ) * 1 = 1 * (1 * 1); norm_num))

/-- A multiple of a relation is a morphism of left modules. -/
def leftHom {x y : Element} (hx : (a.mul x).Le x) (hy : (a.mul y).Le y) (f : x ⟶ y) :
    leftModule x hx ⟶ leftModule y hy :=
  ⟨f.mop, MonoidalOpposite.hom_ext (Subtype.ext (mul_comm _ _))⟩

/-- **The left modules form no semisimple category.** -/
theorem not_isSemisimple_leftMod : ¬ IsSemisimple (RightMod (mop a)) := by
  intro h
  let A := leftModule a (.inl rfl)
  let B := leftModule b (.inl rfl)
  have ext {M N : RightMod (mop a)} {f g : M ⟶ N} (h : f.1.unmop.1 = g.1.unmop.1) : f = g :=
    Subtype.ext (MonoidalOpposite.hom_ext (Subtype.ext h))
  have zero (M N : RightMod (mop a)) : (0 : M ⟶ N).1.unmop.1 = 0 :=
    congrArg Subtype.val ((unmopFunctor Element).map_zero M.X N.X)
  have hne {M N : RightMod (mop a)} {f : M ⟶ N} (h : f.1.unmop.1 = 1) : f ≠ 0 := fun h0 => by
    rw [h0, zero] at h
    exact zero_ne_one h
  have hA : Simple A := by
    refine simple_of_isSemisimpleObject_of_idempotents (h.isSemisimpleObject A)
      (hne rfl) fun e he => ?_
    have he : e.1.unmop.1 * e.1.unmop.1 = e.1.unmop.1 := congrArg (fun f => f.1.unmop.1) he
    exact (IsIdempotentElem.iff_eq_zero_or_one.1 he).imp (fun h => ext (h.trans (zero A A).symm))
      fun h => ext h
  let f : B ⟶ A := leftHom _ _ (rel (.inr rfl))
  have hf : Mono f := ⟨fun g h hgh => ext (by
    have : g.1.unmop.1 * 1 = h.1.unmop.1 * 1 := congrArg (fun f => f.1.unmop.1) hgh
    simpa using this)⟩
  obtain ⟨g, -, hg⟩ := (hA.mono_isIso_iff_nonzero f).2 (hne rfl)
  have hg : g.1.unmop.1 * 1 = 1 := congrArg (fun f => f.1.unmop.1) hg
  have : ¬ a.Le b := by decide
  exact this (g.1.unmop.2 (by rw [← mul_one g.1.unmop.1, hg]; exact one_ne_zero))

end FurtherNotions.OneSidedSemisimple
