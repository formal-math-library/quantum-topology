import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# The monoidal category of the unbounded monotone maps of the integers

The monotone maps `ℤ → ℤ` that are unbounded in both directions are the objects of a category
in which there is a morphism `f ⟶ g` exactly when `f n ≤ g n` for all `n`, and then only one.
Composition of maps makes it a strict monoidal category: `f ⊗ g` is `f` followed by `g`.  Every
object `f` has a right dual, its right adjoint `m ↦ max {n | f n ≤ m}`.  This is Lambek's
pregroup of unbounded monotone maps of the integers.

Its use as a test object: it has right duals, but the double dual is not the identity.  The
double dual of `f` is the map `n ↦ f (n + 1) - 1`; for the map `n ↦ 2 * n` this is
`n ↦ 2 * n + 1`, which is not isomorphic to `n ↦ 2 * n`.

## Main definitions

* `MonotoneMapCat`: the unbounded monotone maps of the integers as objects.
* `MonotoneMapCat.rightAdjoint`: the right adjoint of such a map.
* `MonotoneMapCat.translate c`: the map `n ↦ n + c`, and `MonotoneMapCat.double`: the map
  `n ↦ 2 * n`.
* Instances: the category, its monoidal structure and its right duals.
-/

open CategoryTheory MonoidalCategory

noncomputable section

/-- The monotone maps of the integers that are unbounded in both directions, as the objects of
the category in which there is one morphism `f ⟶ g` when `f n ≤ g n` for all `n` and none
otherwise. -/
structure MonotoneMapCat where
  /-- The map. -/
  toFun : ℤ → ℤ
  /-- The map is monotone. -/
  monotone : Monotone toFun
  /-- The map is unbounded below. -/
  exists_le : ∀ m : ℤ, ∃ n : ℤ, toFun n ≤ m
  /-- The map is unbounded above. -/
  exists_ge : ∀ m : ℤ, ∃ n : ℤ, m ≤ toFun n

namespace MonotoneMapCat

/-- Two unbounded monotone maps with the same values are equal. -/
theorem ext {f g : MonotoneMapCat} (h : ∀ n : ℤ, f.toFun n = g.toFun n) : f = g := by
  obtain ⟨f, _, _, _⟩ := f
  obtain ⟨g, _, _, _⟩ := g
  have hfg : f = g := funext h
  subst hfg
  rfl

instance : Category.{0} MonotoneMapCat where
  Hom f g := PLift (∀ n : ℤ, f.toFun n ≤ g.toFun n)
  id f := ⟨fun n => le_refl (f.toFun n)⟩
  comp u v := ⟨fun n => le_trans (u.down n) (v.down n)⟩

instance (f g : MonotoneMapCat) : Subsingleton (f ⟶ g) :=
  inferInstanceAs (Subsingleton (PLift (∀ n : ℤ, f.toFun n ≤ g.toFun n)))

/-- A morphism of the category of unbounded monotone maps from a pointwise inequality. -/
def homOfLE {f g : MonotoneMapCat} (h : ∀ n : ℤ, f.toFun n ≤ g.toFun n) : f ⟶ g :=
  ⟨h⟩

/-- There is a morphism `f ⟶ g` only when `f n ≤ g n` for all `n`. -/
theorem le_of_hom {f g : MonotoneMapCat} (u : f ⟶ g) (n : ℤ) : f.toFun n ≤ g.toFun n :=
  u.down n

/-- Two unbounded monotone maps with the same values are isomorphic. -/
def isoOfEq {f g : MonotoneMapCat} (h : ∀ n : ℤ, f.toFun n = g.toFun n) : f ≅ g where
  hom := homOfLE fun n => (h n).le
  inv := homOfLE fun n => (h n).ge
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

/-- Isomorphic unbounded monotone maps have the same values. -/
theorem toFun_eq_of_iso {f g : MonotoneMapCat} (e : f ≅ g) (n : ℤ) : f.toFun n = g.toFun n :=
  le_antisymm (le_of_hom e.hom n) (le_of_hom e.inv n)

instance : MonoidalCategory MonotoneMapCat where
  tensorObj f g :=
    { toFun := fun n => g.toFun (f.toFun n)
      monotone := fun _ _ h => g.monotone (f.monotone h)
      exists_le := fun m => by
        obtain ⟨a, ha⟩ := g.exists_le m
        obtain ⟨b, hb⟩ := f.exists_le a
        exact ⟨b, le_trans (g.monotone hb) ha⟩
      exists_ge := fun m => by
        obtain ⟨a, ha⟩ := g.exists_ge m
        obtain ⟨b, hb⟩ := f.exists_ge a
        exact ⟨b, le_trans ha (g.monotone hb)⟩ }
  tensorUnit :=
    { toFun := fun n => n
      monotone := fun _ _ h => h
      exists_le := fun m => ⟨m, le_refl m⟩
      exists_ge := fun m => ⟨m, le_refl m⟩ }
  whiskerLeft f _ _ u := homOfLE fun n => le_of_hom u (f.toFun n)
  whiskerRight u g := homOfLE fun n => g.monotone (le_of_hom u n)
  tensorHom {_ _ _ g'} u v :=
    homOfLE fun n => le_trans (le_of_hom v _) (g'.monotone (le_of_hom u n))
  associator f g h :=
    { hom := homOfLE fun n => le_refl (h.toFun (g.toFun (f.toFun n)))
      inv := homOfLE fun n => le_refl (h.toFun (g.toFun (f.toFun n)))
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ }
  leftUnitor f :=
    { hom := homOfLE fun n => le_refl (f.toFun n)
      inv := homOfLE fun n => le_refl (f.toFun n)
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ }
  rightUnitor f :=
    { hom := homOfLE fun n => le_refl (f.toFun n)
      inv := homOfLE fun n => le_refl (f.toFun n)
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ }
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- The tensor product of two unbounded monotone maps is the first followed by the second. -/
theorem tensorObj_toFun (f g : MonotoneMapCat) (n : ℤ) :
    (f ⊗ g).toFun n = g.toFun (f.toFun n) :=
  rfl

/-- The unit object of the category of unbounded monotone maps is the identity map. -/
theorem tensorUnit_toFun (n : ℤ) : (𝟙_ MonotoneMapCat).toFun n = n :=
  rfl

/-- The integers `n` with `f n ≤ m`, for an unbounded monotone map `f`, are bounded above. -/
theorem bddAbove_setOf_toFun_le (f : MonotoneMapCat) (m : ℤ) :
    BddAbove {n : ℤ | f.toFun n ≤ m} := by
  obtain ⟨b, hb⟩ := f.exists_ge (m + 1)
  refine ⟨b, fun n hn => ?_⟩
  by_contra hnb
  have h := f.monotone (le_of_not_ge hnb)
  have hn' : f.toFun n ≤ m := hn
  omega

/-- The greatest integer `n` with `f n ≤ m` is characterised by `n ≤ max ↔ f n ≤ m`. -/
theorem le_sSup_setOf_toFun_le_iff (f : MonotoneMapCat) (n m : ℤ) :
    n ≤ sSup {n : ℤ | f.toFun n ≤ m} ↔ f.toFun n ≤ m :=
  ⟨fun h => le_trans (f.monotone h)
      (Int.csSup_mem (f.exists_le m) (f.bddAbove_setOf_toFun_le m)),
    fun h => le_csSup (f.bddAbove_setOf_toFun_le m) h⟩

/-- The right adjoint of an unbounded monotone map `f`: it sends `m` to the greatest `n` with
`f n ≤ m`. -/
def rightAdjoint (f : MonotoneMapCat) : MonotoneMapCat where
  toFun m := sSup {n : ℤ | f.toFun n ≤ m}
  monotone m m' h := (f.le_sSup_setOf_toFun_le_iff _ m').mpr
    (le_trans ((f.le_sSup_setOf_toFun_le_iff _ m).mp (le_refl _)) h)
  exists_le n := ⟨f.toFun (n + 1) - 1, by
    by_contra hc
    have h := (f.le_sSup_setOf_toFun_le_iff (n + 1) (f.toFun (n + 1) - 1)).mp (by omega)
    omega⟩
  exists_ge n := ⟨f.toFun n, (f.le_sSup_setOf_toFun_le_iff n (f.toFun n)).mpr (le_refl _)⟩

/-- The right adjoint `g` of an unbounded monotone map `f` is characterised by
`n ≤ g m ↔ f n ≤ m`. -/
theorem le_rightAdjoint_toFun_iff (f : MonotoneMapCat) (n m : ℤ) :
    n ≤ f.rightAdjoint.toFun m ↔ f.toFun n ≤ m :=
  f.le_sSup_setOf_toFun_le_iff n m

instance : RightRigidCategory MonotoneMapCat where
  rightDual f :=
    { rightDual := f.rightAdjoint
      exact :=
        { coevaluation' := homOfLE fun n =>
            (f.le_rightAdjoint_toFun_iff n (f.toFun n)).mpr (le_refl _)
          evaluation' := homOfLE fun m =>
            (f.le_rightAdjoint_toFun_iff (f.rightAdjoint.toFun m) m).mp (le_refl _)
          coevaluation_evaluation' := Subsingleton.elim _ _
          evaluation_coevaluation' := Subsingleton.elim _ _ } }

/-- The right dual of an unbounded monotone map is its right adjoint. -/
theorem rightDual_eq (f : MonotoneMapCat) : (fᘁ : MonotoneMapCat) = f.rightAdjoint :=
  rfl

/-- The double dual of an unbounded monotone map `f` is the map `n ↦ f (n + 1) - 1`. -/
theorem rightDual_rightDual_toFun (f : MonotoneMapCat) (n : ℤ) :
    ((fᘁ : MonotoneMapCat)ᘁ : MonotoneMapCat).toFun n = f.toFun (n + 1) - 1 := by
  rw [rightDual_eq, rightDual_eq]
  have key : ∀ m : ℤ, m ≤ f.rightAdjoint.rightAdjoint.toFun n ↔ m ≤ f.toFun (n + 1) - 1 := by
    intro m
    rw [le_rightAdjoint_toFun_iff]
    have h := f.le_rightAdjoint_toFun_iff (n + 1) m
    omega
  exact le_antisymm ((key _).mp (le_refl _)) ((key _).mpr (le_refl _))

/-- The map `n ↦ n + c` of the integers. -/
def translate (c : ℤ) : MonotoneMapCat where
  toFun n := n + c
  monotone a b h := show a + c ≤ b + c by omega
  exists_le m := ⟨m - c, show m - c + c ≤ m by omega⟩
  exists_ge m := ⟨m - c, show m ≤ m - c + c by omega⟩

/-- The values of the map `n ↦ n + c`. -/
theorem translate_toFun (c n : ℤ) : (translate c).toFun n = n + c :=
  rfl

/-- The map `n ↦ 2 * n` of the integers. -/
def double : MonotoneMapCat where
  toFun n := 2 * n
  monotone a b h := show 2 * a ≤ 2 * b by omega
  exists_le m := ⟨min m 0, show 2 * min m 0 ≤ m by omega⟩
  exists_ge m := ⟨max m 0, show m ≤ 2 * max m 0 by omega⟩

/-- The values of the map `n ↦ 2 * n`. -/
theorem double_toFun (n : ℤ) : double.toFun n = 2 * n :=
  rfl

end MonotoneMapCat

end
