/-
Balanced functors on the skeletal pointed category of a group: twisted lineators of the tensor
product, and the tensor product followed by the inversion of the labels.
-/
import Canon.Lemmas.TensorCat.PointedSkelBimodule
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.TensorCat.BimoduleBalancedAction
import Canon.TensorCat.RelativeDeligne

/-!
# Balanced functors on the pointed category of a group

In the skeletal pointed category of a group `G` over a field `k` every equation between morphisms is
an equation between scalars.  The category acts on itself from both sides, and its tensor product is
a balanced functor whose balancing has the scalar `1`.

## Main definitions

* `Published3.PointedBalanced.tensor k G`: the tensor product as a balanced functor.
* `Published3.PointedBalanced.ratioLeftLinear f`: the left lineators of the functors `- ⊗ n` with
  the scalars `f (a m) / f m`.
* `Published3.PointedBalanced.inverseTensor k G`: the tensor product followed by the functor that
  inverts the labels, a balanced functor that need not commute with the left action.
-/

namespace Published3.PointedBalanced

open CategoryTheory MonoidalCategory TensorCat TensorCat.PointedSkel

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe w u

variable (k : Type w) [Field k] (G : Type u) [Group G]

/-- The tensor product of the pointed category of a group, as a balanced functor. -/
noncomputable abbrev tensor : BalancedFunctor k (PointedSkel k G) (PointedSkel k G)
    (PointedSkel k G) (PointedSkel k G) :=
  BalancedFunctor.ofLeftAction k (PointedSkel k G) (PointedSkel k G)
    (isRightExactBilinear_leftAction k G)

variable {k G}

/-- For a function `f` on the group with invertible values, the functor `m ↦ m ⊗ n` commutes with
the left action by the isomorphisms `(a ⊗ m) ⊗ n ≅ a ⊗ (m ⊗ n)` of scalar `f (a m) / f m`. -/
@[reducible]
noncomputable def ratioLeftLinear (f : G → kˣ) (n : PointedSkel k G) :
    ((tensor k G).functor.flip.obj n).LeftLinear (PointedSkel k G) :=
  leftLinearOfLineator ((tensor k G).functor.flip.obj n)
    (fun a m => scalarIso (mul_assoc a.as m.as n.as) (f (a.as * m.as) / f m.as))
    (fun {a a'} g m => hom_ext (by
      change g.1 * ((f (a'.as * m.as) / f m.as : kˣ) : k) =
        ((f (a.as * m.as) / f m.as : kˣ) : k) * g.1
      by_cases h : a.as = a'.as
      · rw [h, mul_comm]
      · rw [val_eq_zero g h, zero_mul, mul_zero]))
    (fun a {m m'} g => hom_ext (by
      change g.1 * ((f (a.as * m'.as) / f m'.as : kˣ) : k) =
        ((f (a.as * m.as) / f m.as : kˣ) : k) * g.1
      by_cases h : m.as = m'.as
      · rw [h, mul_comm]
      · rw [val_eq_zero g h, zero_mul, mul_zero]))
    (fun a a' m => hom_ext (by
      change ((f (a.as * a'.as * m.as) / f m.as : kˣ) : k) * 1 =
        1 * (((f (a.as * (a'.as * m.as)) / f (a'.as * m.as) : kˣ) : k) *
          ((f (a'.as * m.as) / f m.as : kˣ) : k))
      rw [mul_one, one_mul, ← Units.val_mul, div_mul_div_cancel, mul_assoc]))
    (fun m => hom_ext (by
      change ((f (1 * m.as) / f m.as : kˣ) : k) * 1 = 1
      rw [one_mul, div_self', Units.val_one, mul_one]))

theorem δₗ_ratioLeftLinear_val (f : G → kˣ) (a m n : PointedSkel k G) :
    (letI := ratioLeftLinear f n; δₗ ((tensor k G).functor.flip.obj n) a m).1 =
      ((f (a.as * m.as) / f m.as : kˣ) : k) :=
  rfl

variable (k G)

/-- The equivalence of the pointed category with itself that inverts the labels. -/
noncomputable def inversion : PointedSkel k G ≌ PointedSkel k G :=
  CategoryTheory.Equivalence.mk (mapFunctor k fun g => g⁻¹) (mapFunctor k fun g => g⁻¹)
    (natIsoOfScalars (fun X => (inv_inv X.as).symm) (fun _ => 1) fun f => by
      change f.1 * ((1 : kˣ) : k) = ((1 : kˣ) : k) * f.1
      rw [mul_comm])
    (natIsoOfScalars (fun X => inv_inv X.as) (fun _ => 1) fun f => by
      change f.1 * ((1 : kˣ) : k) = ((1 : kˣ) : k) * f.1
      rw [mul_comm])

theorem isRightExactLinear_inversion : IsRightExactLinear k (inversion k G).functor :=
  ⟨inferInstanceAs (mapFunctor k fun g : G => g⁻¹).Additive,
    inferInstanceAs ((mapFunctor k fun g : G => g⁻¹).Linear k), inferInstance⟩

/-- The tensor product followed by the inversion of the labels: the balanced functor with the values
`(m n)⁻¹`. -/
noncomputable def inverseTensor : BalancedFunctor k (PointedSkel k G) (PointedSkel k G)
    (PointedSkel k G) (PointedSkel k G) :=
  (tensor k G).postcomp (inversion k G).functor (isRightExactLinear_inversion k G)

theorem inverseTensor_obj_obj_as (m n : PointedSkel k G) :
    (((inverseTensor k G).functor.obj m).obj n).as = (m.as * n.as)⁻¹ :=
  rfl

end Published3.PointedBalanced
