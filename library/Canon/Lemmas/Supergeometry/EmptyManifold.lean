import Canon.Lemmas.Supergeometry.LineLocalIsometry

/-!
# Supermanifolds without points

## Main definitions

* `Supermanifold.emptyManifold p q`: the supermanifold without points, of dimension `p|q`.

## Main results

* There is one morphism from a supermanifold without points to any other one, and one germ along the
  empty set.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

variable {L M N S' S : Supermanifold.{u}}

instance [IsEmpty M.space] (U : Opens M.space) : Subsingleton (M.functions U) := by
  obtain rfl : iSup (PEmpty.elim : PEmpty.{u + 1} → Opens M.space) = U :=
    Opens.ext (Subsingleton.elim _ _)
  exact ⟨fun a b => (M.glue _ (fun i => i.elim) fun i => i.elim).unique (fun i => i.elim)
    fun i => i.elim⟩

/-- There is one morphism from a supermanifold without points to any other one. -/
instance [IsEmpty L.space] : Unique (Hom L N) where
  default :=
    { toContinuousMap := ⟨isEmptyElim, continuous_of_discreteTopology⟩
      pullback := fun _ =>
        { toFun := fun _ => 0
          map_one' := Subsingleton.elim _ _
          map_mul' := fun _ _ => Subsingleton.elim _ _
          map_zero' := rfl
          map_add' := fun _ _ => Subsingleton.elim _ _
          commutes' := fun _ => Subsingleton.elim _ _
          map_parity := fun _ => Subsingleton.elim _ _ }
      pullback_restrict := fun _ _ => Subsingleton.elim _ _ }
  uniq _ := Hom.ext_of_pullback (Subsingleton.elim _ _) fun _ _ => Subsingleton.elim _ _

instance : IsEmpty (M.sub ⊥).space := ⟨fun x => x.2⟩

instance [IsEmpty L.space] (f : Hom L N) : IsEmpty (range f) :=
  isEmpty_coe_sort.2 (range_eq_empty _)

/-- The morphism that is defined nowhere. -/
instance : Inhabited (LocalHom M N) :=
  ⟨⊥, default⟩

instance : IsEmpty (M.sub (default : LocalHom M N).domain).space :=
  inferInstanceAs (IsEmpty (M.sub ⊥).space)

theorem LocalHom.image_default (A : Set M.space) : (default : LocalHom M N).image A = ∅ :=
  image_eq_empty.2 (eq_empty_of_isEmpty _)

/-- There is one germ along the empty set. -/
instance {A : Set M.space} {B : Set N.space} [IsEmpty A] : Unique (Germ A B) where
  default := Quot.mk _ ⟨default, fun x hx => isEmptyElim (⟨x, hx⟩ : A), by
    rintro _ ⟨x, -, -⟩
    exact isEmptyElim x⟩
  uniq φ := by
    obtain ⟨φ, rfl⟩ := Quot.exists_rep φ
    exact Quot.sound ⟨⊥, bot_le, bot_le, fun x hx => isEmptyElim (⟨x, hx⟩ : A),
      Subsingleton.elim _ _⟩

/-- Every germ with values in the empty set is fibrewise invertible. -/
theorem Germ.isFibrewise_of_isEmpty {P Q : Supermanifold.{u}} (p : Hom M P) (q : Hom N Q)
    (f : Hom P Q) {A : Set M.space} {B : Set N.space} [IsEmpty B] (φ : Germ A B) :
    φ.IsFibrewise p q f := fun _ =>
  ⟨fun x => isEmptyElim (φ.toFun x), fun x => isEmptyElim (φ.toFun x), fun y => isEmptyElim y⟩

/-- The superalgebra with one element. -/
def zeroSuperalgebra : SuperCommAlgebra.{u} where
  carrier := PUnit
  parity := .refl
  parity_parity _ := rfl
  even_comm _ _ _ := rfl
  odd_comm _ _ _ := rfl

/-- The supermanifold without points. -/
def emptyManifold (p q : ℕ) : Supermanifold.{u} where
  space := PEmpty
  functions _ := zeroSuperalgebra
  constants := Algebra.ofId ℝ _
  restrict _ := .id _
  restrict_refl _ _ := rfl
  restrict_restrict _ _ _ := rfl
  glue _ _ _ := ⟨PUnit.unit, fun _ => rfl, fun _ _ => rfl⟩
  evenDim := p
  oddDim := q
  locallyTrivial := PEmpty.rec

instance (p q : ℕ) : IsEmpty (emptyManifold.{u} p q).space := inferInstanceAs (IsEmpty PEmpty)

theorem LineFamily.isIsometry_default (f : Hom S' S) (Y' : LineFamily S')
    (Y : LineFamily S) : LineFamily.IsIsometry f Y' Y default :=
  ⟨Subsingleton.elim _ _, fun _ _ _ _ y => isEmptyElim y⟩

end Supermanifold

end
