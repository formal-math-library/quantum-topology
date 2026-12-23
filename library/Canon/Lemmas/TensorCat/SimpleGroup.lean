import Canon.TensorCat.SimpleGroup
import Canon.TensorCat.Simples
import Canon.TensorCat.Invertible
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.VecG.Braided
import Canon.Lemmas.TensorCat.VecG.Simples
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.KleinFour

/-!
# Groups of simple objects: first properties

Consequences of `TensorCat.IsGroupOfSimples x` for a family `x : G → C`:

* members of the family are isomorphic only when their indices agree;
* the unit object, when simple, is `x 1`, and `x g⁻¹` is a two-sided inverse of `x g` for
  the tensor product;
* the tensor product of two simple objects is simple;
* `G` is in bijection with the isomorphism classes of simple objects, so that the rank of
  `C` is the cardinality of `G`;
* the group is determined by the category: two families for the same category are related by
  an isomorphism of groups;
* the unit object is simple (`TensorCat.IsGroupOfSimples.simple_unit`) and `G` is isomorphic to the group
  of units of Mathlib's monoid `Skeleton C` of isomorphism classes of objects;
* a monoidal equivalence carries a group of simple objects to a group of simple objects
  (`TensorCat.IsGroupOfSimples.map_of_isEquivalence`);
* in a braided category the group is commutative;
* a listing of the simple objects by a finite group, multiplicative up to isomorphism, is a
  group of simple objects when the unit object is simple
  (`TensorCat.IsGroupOfSimples.of_simple_unit`);
* conversely a pointed category with simple unit object and finitely many classes of simple
  objects has a group of simple objects,
  indexed by the units of `Skeleton C` (`TensorCat.IsPointed.exists_isGroupOfSimples`);
* a pointed category of rank four with a simple object `ψ` of square one other than the unit
  has the group `ℤ/2 × ℤ/2` when all simple objects have square one and `ℤ/4` otherwise, with
  `ψ` at an element of order two
  (`TensorCat.IsPointed.exists_isGroupOfSimples_of_rank_eq_four`).

The example of graded vector spaces: the one-dimensional objects `δ_g` of
`TensorCat.VecG k ω` over a field identify a finite `G` with the group of simple objects
(`TensorCat.VecG.isGroupOfSimples_single`); for the braiding of an abelian 3-cocycle `(ω, c)`
the braiding of `δ_g` with itself is the scalar `c g g` and the double braiding of `δ_g` and
`δ_h` is `c g h * c h g`.
-/

universe w w' v u u₁ v₁

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace IsGroupOfSimples

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]
  {G : Type w} [Group G] {x : G → C}

/-- Each member of a group of simple objects is simple. -/
theorem simple (hx : IsGroupOfSimples x) (g : G) : Simple (x g) :=
  hx.1 g

/-- Two members of a group of simple objects are isomorphic only if their indices agree. -/
theorem eq_of_iso (hx : IsGroupOfSimples x) {g h : G} (e : x g ≅ x h) : g = h := by
  obtain ⟨k, -, hk⟩ := hx.2.1 (x g) (hx.1 g)
  rw [hk g ⟨Iso.refl _⟩, hk h ⟨e⟩]

/-- Two members of a group of simple objects are isomorphic exactly when their indices
agree. -/
theorem nonempty_iso_iff (hx : IsGroupOfSimples x) {g h : G} :
    Nonempty (x g ≅ x h) ↔ g = h :=
  ⟨fun ⟨e⟩ => hx.eq_of_iso e, fun e => e ▸ ⟨Iso.refl _⟩⟩

/-- Every simple object is isomorphic to a member of a group of simple objects. -/
theorem exists_iso (hx : IsGroupOfSimples x) (X : C) (hX : Simple X) :
    ∃ g : G, Nonempty (X ≅ x g) :=
  (hx.2.1 X hX).exists

/-- The tensor product of two members is the member of the product of the indices. -/
theorem tensor_iso (hx : IsGroupOfSimples x) (g h : G) : Nonempty (x g ⊗ x h ≅ x (g * h)) :=
  hx.2.2.1 g h

/-- A category with a group of simple objects is pointed: every simple object is invertible. -/
theorem isPointed (hx : IsGroupOfSimples x) : IsPointed C :=
  hx.2.2.2.1

/-- A group of simple objects is finite. -/
theorem finite (hx : IsGroupOfSimples x) : Finite G :=
  hx.2.2.2.2

/-- In a category with a group of simple objects the unit object is simple: it is isomorphic to
the invertible idempotent member of index `1`. -/
theorem simple_unit (hx : IsGroupOfSimples x) : Simple (𝟙_ C) := by
  have hs := hx.simple 1
  obtain ⟨m⟩ := hx.tensor_iso 1 1
  obtain ⟨Y, ⟨a⟩, ⟨b⟩⟩ := (exists_exactPairing_isIso_iff (x 1)).1 (hx.isPointed (x 1) hs)
  exact Simple.of_iso (show 𝟙_ C ≅ x 1 from a.symm ≪≫ whiskerRightIso
    ((eqToIso (by rw [mul_one]) : x 1 ≅ x (1 * 1)) ≪≫ m.symm) Y ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ a ≪≫ ρ_ _)

/-- The unit object, when simple, is the member of index `1`. -/
theorem unit_iso (hx : IsGroupOfSimples x) (h1 : Simple (𝟙_ C)) : Nonempty (x 1 ≅ 𝟙_ C) := by
  obtain ⟨e, ⟨i⟩⟩ := hx.exists_iso (𝟙_ C) h1
  obtain ⟨j⟩ := hx.tensor_iso e e
  have he : e * e = e :=
    hx.eq_of_iso (j.symm ≪≫ whiskerRightIso i.symm (x e) ≪≫ λ_ (x e))
  have : e = 1 := by simpa using he
  exact ⟨(this ▸ i).symm⟩

/-- The member of index `g⁻¹` is a right inverse of the member of index `g` for the tensor
product, when the unit object is simple. -/
theorem tensor_inv_iso (hx : IsGroupOfSimples x) (h1 : Simple (𝟙_ C)) (g : G) :
    Nonempty (x g ⊗ x g⁻¹ ≅ 𝟙_ C) := by
  obtain ⟨j⟩ := hx.tensor_iso g g⁻¹
  obtain ⟨i⟩ := hx.unit_iso h1
  exact ⟨j ≪≫ eqToIso (by rw [mul_inv_cancel]) ≪≫ i⟩

/-- The member of index `g⁻¹` is a left inverse of the member of index `g` for the tensor
product, when the unit object is simple. -/
theorem inv_tensor_iso (hx : IsGroupOfSimples x) (h1 : Simple (𝟙_ C)) (g : G) :
    Nonempty (x g⁻¹ ⊗ x g ≅ 𝟙_ C) := by
  obtain ⟨j⟩ := hx.tensor_iso g⁻¹ g
  obtain ⟨i⟩ := hx.unit_iso h1
  exact ⟨j ≪≫ eqToIso (by rw [inv_mul_cancel]) ≪≫ i⟩

/-- In a category with a group of simple objects the tensor product of two simple objects is
simple. -/
theorem simple_tensor (hx : IsGroupOfSimples x) {X Y : C} (hX : Simple X) (hY : Simple Y) :
    Simple (X ⊗ Y) := by
  obtain ⟨g, ⟨i⟩⟩ := hx.exists_iso X hX
  obtain ⟨h, ⟨j⟩⟩ := hx.exists_iso Y hY
  obtain ⟨m⟩ := hx.tensor_iso g h
  have := hx.simple (g * h)
  exact Simple.of_iso (tensorIso i j ≪≫ m)

/-- The class in `O(C)` of the member of index `g`. -/
noncomputable def toSimpleClass (hx : IsGroupOfSimples x) (g : G) : SimpleClass C :=
  @SimpleClass.mk C _ _ (x g) (hx.simple g)

/-- A group of simple objects is in bijection with the isomorphism classes of simple
objects. -/
theorem toSimpleClass_bijective (hx : IsGroupOfSimples x) :
    Function.Bijective hx.toSimpleClass := by
  constructor
  · intro g h e
    have := hx.simple g
    have := hx.simple h
    exact hx.eq_of_iso ((SimpleClass.mk_eq_mk_iff (x g) (x h)).mp e).some
  · intro a
    obtain ⟨g, ⟨i⟩⟩ := hx.exists_iso a.out inferInstance
    refine ⟨g, ?_⟩
    have := hx.simple g
    rw [← SimpleClass.mk_out a]
    exact (SimpleClass.mk_eq_mk_iff (x g) a.out).mpr ⟨i.symm⟩

/-- The rank of a category with a group `G` of simple objects is the cardinality of `G`. -/
theorem rank_eq_card (hx : IsGroupOfSimples x) : rank C = Nat.card G :=
  (Nat.card_congr (Equiv.ofBijective _ hx.toSimpleClass_bijective)).symm

/-- The group of simple objects is determined by the category: two families of objects of
the same category, indexed by groups `G` and `H`, are related by an isomorphism of groups. -/
theorem exists_mulEquiv (hx : IsGroupOfSimples x) {H : Type w'} [Group H] {y : H → C}
    (hy : IsGroupOfSimples y) : ∃ e : G ≃* H, ∀ g : G, Nonempty (x g ≅ y (e g)) := by
  choose f hf using fun g => hy.exists_iso (x g) (hx.simple g)
  choose f' hf' using fun h => hx.exists_iso (y h) (hy.simple h)
  have hl : ∀ g, f' (f g) = g := fun g =>
    (hx.eq_of_iso ((hf g).some ≪≫ (hf' (f g)).some)).symm
  have hr : ∀ h, f (f' h) = h := fun h =>
    (hy.eq_of_iso ((hf' h).some ≪≫ (hf (f' h)).some)).symm
  refine ⟨{ toFun := f, invFun := f', left_inv := hl, right_inv := hr, map_mul' := ?_ }, hf⟩
  intro g g'
  obtain ⟨m⟩ := hx.tensor_iso g g'
  obtain ⟨n⟩ := hy.tensor_iso (f g) (f g')
  exact hy.eq_of_iso ((hf (g * g')).some.symm ≪≫ m.symm ≪≫
    tensorIso (hf g).some (hf g').some ≪≫ n)

/-- A finite group whose members list the simple objects once each and turn products into
tensor products is a group of simple objects when the unit object is simple: the simple objects
are then invertible, the member of index `g⁻¹` being inverse to that of index `g`. -/
theorem of_simple_unit [Finite G] (h1 : Simple (𝟙_ C)) (hs : ∀ g : G, Simple (x g))
    (hu : ∀ X : C, Simple X → ∃! g : G, Nonempty (X ≅ x g))
    (ht : ∀ g h : G, Nonempty (x g ⊗ x h ≅ x (g * h))) : IsGroupOfSimples x := by
  refine ⟨hs, hu, ht, fun X hX => ?_, ‹_›⟩
  have huniq : ∀ {a b : G}, (x a ≅ x b) → a = b := fun {a b} e => by
    obtain ⟨c, -, hc⟩ := hu (x a) (hs a)
    rw [hc a ⟨Iso.refl _⟩, hc b ⟨e⟩]
  obtain ⟨e, ⟨i⟩, -⟩ := hu (𝟙_ C) h1
  obtain ⟨j⟩ := ht e e
  have he : e = 1 := mul_eq_right.1
    (huniq (j.symm ≪≫ whiskerRightIso i.symm (x e) ≪≫ λ_ (x e)))
  subst he
  obtain ⟨g, ⟨l⟩, -⟩ := hu X hX
  obtain ⟨a⟩ := ht g g⁻¹
  obtain ⟨b⟩ := ht g⁻¹ g
  exact (exists_exactPairing_isIso_iff X).2
    ⟨x g⁻¹, ⟨whiskerRightIso l _ ≪≫ a ≪≫ eqToIso (by rw [mul_inv_cancel]) ≪≫ i.symm⟩,
      ⟨whiskerLeftIso _ l ≪≫ b ≪≫ eqToIso (by rw [inv_mul_cancel]) ≪≫ i.symm⟩⟩

/-- The homomorphism from a group of simple objects to the group of units of the monoid
`Skeleton C` of isomorphism classes of objects, sending `g` to the class of `x g`. -/
noncomputable def toUnitsSkeleton (hx : IsGroupOfSimples x) (h1 : Simple (𝟙_ C)) :
    G →* (Skeleton C)ˣ where
  toFun g :=
    { val := toSkeleton (x g)
      inv := toSkeleton (x g⁻¹)
      val_inv := by
        rw [← Skeleton.toSkeleton_tensorObj]
        exact Quotient.sound (hx.tensor_inv_iso h1 g)
      inv_val := by
        rw [← Skeleton.toSkeleton_tensorObj]
        exact Quotient.sound (hx.inv_tensor_iso h1 g) }
  map_one' := Units.ext (Quotient.sound (hx.unit_iso h1))
  map_mul' g h := Units.ext (by
    change toSkeleton (x (g * h)) = toSkeleton (x g) * toSkeleton (x h)
    rw [← Skeleton.toSkeleton_tensorObj]
    exact Quotient.sound ⟨(hx.tensor_iso g h).some.symm⟩)

/-- The class of `x g` is the value of the homomorphism to the units of `Skeleton C`. -/
theorem coe_toUnitsSkeleton (hx : IsGroupOfSimples x) (h1 : Simple (𝟙_ C)) (g : G) :
    (hx.toUnitsSkeleton h1 g : Skeleton C) = toSkeleton (x g) :=
  rfl

/-- A group of simple objects of a category with simple unit object is isomorphic to the
group of units of the monoid of isomorphism classes of objects, that is, to the group of
isomorphism classes of invertible objects. -/
theorem toUnitsSkeleton_bijective (hx : IsGroupOfSimples x) (h1 : Simple (𝟙_ C)) :
    Function.Bijective (hx.toUnitsSkeleton h1) := by
  constructor
  · intro g h e
    have e' : toSkeleton (x g) = toSkeleton (x h) := congrArg Units.val e
    exact hx.eq_of_iso (Quotient.exact e').some
  · intro u
    obtain ⟨X, hX⟩ := Quotient.exists_rep (u : Skeleton C)
    change toSkeleton X = (u : Skeleton C) at hX
    have hu : IsUnit (toSkeleton X) := by
      rw [hX]
      exact u.isUnit
    obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := (isUnit_toSkeleton_iff X).1 hu
    have hs : Simple X := simple_of_tensorIso_unit e₁ e₂
    obtain ⟨g, ⟨i⟩⟩ := hx.exists_iso X hs
    refine ⟨g, Units.ext ?_⟩
    rw [coe_toUnitsSkeleton, ← hX]
    exact Quotient.sound ⟨i.symm⟩

/-- In a braided category a group of simple objects is commutative. -/
theorem mul_comm [BraidedCategory C] (hx : IsGroupOfSimples x) (g h : G) : g * h = h * g := by
  obtain ⟨i⟩ := hx.tensor_iso g h
  obtain ⟨j⟩ := hx.tensor_iso h g
  exact hx.eq_of_iso (i.symm ≪≫ β_ (x g) (x h) ≪≫ j)

/-- A pointed monoidal category with simple unit object and finitely many classes of simple
objects has a group of simple objects:
chosen representatives of the units of the monoid `Skeleton C` of isomorphism classes of
objects. -/
theorem _root_.TensorCat.IsPointed.exists_isGroupOfSimples (hC : IsPointed C)
    (h1 : Simple (𝟙_ C)) [Finite (SimpleClass C)] :
    ∃ x : (Skeleton C)ˣ → C, IsGroupOfSimples x := by
  have hsimple : ∀ a : (Skeleton C)ˣ, Simple ((fromSkeleton C).obj a.1) := fun a => by
    have hu : IsUnit (toSkeleton ((fromSkeleton C).obj a.1)) := by
      rw [toSkeleton_fromSkeleton_obj]
      exact a.isUnit
    obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := (isUnit_toSkeleton_iff _).1 hu
    exact simple_of_tensorIso_unit e₁ e₂
  have hfin : Finite (Skeleton C)ˣ :=
    Finite.of_injective (fun a => @SimpleClass.mk C _ _ _ (hsimple a)) fun a b h => by
      obtain ⟨i⟩ := (@SimpleClass.mk_eq_mk_iff C _ _ _ _ (hsimple a) (hsimple b)).1 h
      have h' := congr_toSkeleton_of_iso i
      rw [toSkeleton_fromSkeleton_obj, toSkeleton_fromSkeleton_obj] at h'
      exact Units.ext h'
  refine ⟨fun a => (fromSkeleton C).obj a.1, fun a => ?_, fun X hX => ?_, fun a b => ?_, hC,
    hfin⟩
  · have hu : IsUnit (toSkeleton ((fromSkeleton C).obj a.1)) := by
      rw [toSkeleton_fromSkeleton_obj]
      exact a.isUnit
    obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := (isUnit_toSkeleton_iff _).1 hu
    exact simple_of_tensorIso_unit e₁ e₂
  · obtain ⟨Y, _, _, _⟩ := hC X hX
    have hu : IsUnit (toSkeleton X) :=
      (isUnit_toSkeleton_iff X).2 ⟨Y, ⟨(asIso (η_ X Y)).symm⟩, ⟨asIso (ε_ X Y)⟩⟩
    refine ⟨hu.unit, ⟨(fromSkeletonToSkeletonIso X).symm⟩, fun b ⟨i⟩ => Units.ext ?_⟩
    have h := congr_toSkeleton_of_iso i
    rw [toSkeleton_fromSkeleton_obj] at h
    rw [IsUnit.unit_spec, h]
  · exact toSkeleton_eq_iff.mp (by
      rw [Skeleton.toSkeleton_tensorObj]
      simp only [toSkeleton_fromSkeleton_obj, Units.val_mul])

/-- A group of simple objects may be reindexed along an isomorphism of groups. -/
theorem comp_mulEquiv (hx : IsGroupOfSimples x) {H : Type w'} [Group H] (e : H ≃* G) :
    IsGroupOfSimples (fun h => x (e h)) := by
  refine ⟨fun h => hx.1 (e h), fun X hX => ?_, fun h h' => ?_, hx.isPointed,
    @Finite.of_equiv H G hx.finite e.toEquiv.symm⟩
  · obtain ⟨g, hg, huniq⟩ := hx.2.1 X hX
    refine ⟨e.symm g, by simpa using hg, fun h hh => ?_⟩
    rw [← huniq (e h) hh, MulEquiv.symm_apply_apply]
  · simpa using hx.2.2.1 (e h) (e h')

/-- The member of index `g` of a group of simple objects is its own inverse for the tensor
product exactly when `g * g = 1`, when the unit object is simple. -/
theorem mul_self_eq_one_iff (hx : IsGroupOfSimples x) (h1 : Simple (𝟙_ C)) (g : G) :
    g * g = 1 ↔ Nonempty (x g ⊗ x g ≅ 𝟙_ C) := by
  obtain ⟨i⟩ := hx.tensor_iso g g
  obtain ⟨j⟩ := hx.unit_iso h1
  constructor
  · intro h
    exact ⟨i ≪≫ eqToIso (by rw [h]) ≪≫ j⟩
  · rintro ⟨e⟩
    exact hx.eq_of_iso (i.symm ≪≫ e ≪≫ j.symm)

/-- A monoidal equivalence carries a group of simple objects to a group of simple objects. -/
theorem map_of_isEquivalence {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
    [HasZeroMorphisms D] (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] (hx : IsGroupOfSimples x) :
    IsGroupOfSimples (fun g => F.obj (x g)) := by
  have : Finite G := hx.finite
  have hx1 := hx.simple_unit
  have hFunit : Simple (F.obj (𝟙_ C)) := simple_obj F (𝟙_ C)
  refine IsGroupOfSimples.of_simple_unit
    (Simple.of_iso (Functor.Monoidal.εIso F)) (fun g => ?_) (fun Y hY => ?_) (fun g h => ?_)
  · have := hx.1 g
    exact simple_obj F _
  · have hs : Simple (F.inv.obj Y) := simple_obj F.inv Y
    obtain ⟨g, ⟨i⟩, huniq⟩ := hx.2.1 (F.inv.obj Y) hs
    refine ⟨g, ⟨(F.asEquivalence.counitIso.app Y).symm ≪≫ F.mapIso i⟩, fun g' ⟨i'⟩ => ?_⟩
    exact huniq g' ⟨i ≪≫ F.preimageIso (F.mapIso i.symm ≪≫
      F.asEquivalence.counitIso.app Y ≪≫ i')⟩
  · obtain ⟨i⟩ := hx.2.2.1 g h
    exact ⟨Functor.Monoidal.μIso F (x g) (x h) ≪≫ F.mapIso i⟩

end IsGroupOfSimples

section RankFour

/-- A group with four elements, all of square one, is isomorphic to the Klein four-group
`ℤ/2 × ℤ/2`. -/
theorem nonempty_mulEquiv_klein_of_card_eq_four {G : Type w} [Group G] (hc : Nat.card G = 4)
    (h : ∀ g : G, g * g = 1) : Nonempty (Multiplicative (ZMod 2 × ZMod 2) ≃* G) := by
  have hfin : Finite G := Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
  have hnt : Nontrivial G := by
    rw [← Finite.one_lt_card_iff_nontrivial, hc]
    norm_num
  have hdvd : Monoid.exponent G ∣ 2 :=
    Monoid.exponent_dvd_of_forall_pow_eq_one fun g => by rw [pow_two, h g]
  have hne : Monoid.exponent G ≠ 1 := by
    intro h1
    exact not_subsingleton G (Monoid.exp_eq_one_iff.1 h1)
  have hexp : Monoid.exponent G = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h' | h'
    · exact absurd h' hne
    · exact h'
  have : IsKleinFour G := ⟨hc, hexp⟩
  exact IsKleinFour.nonempty_mulEquiv

/-- A group with four elements, one of which has a square other than one, is cyclic. -/
theorem nonempty_mulEquiv_zmod_four_of_card_eq_four {G : Type w} [Group G]
    (hc : Nat.card G = 4) {g : G} (hg : g * g ≠ 1) :
    Nonempty (Multiplicative (ZMod 4) ≃* G) := by
  have hfin : Finite G := Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
  have hdvd : orderOf g ∣ 4 := hc ▸ orderOf_dvd_natCard g
  have ho : orderOf g = 4 := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4, Nat.dvd_prime_pow Nat.prime_two] at hdvd
    obtain ⟨k, hk, hk'⟩ := hdvd
    interval_cases k
    · have h1 : g = 1 := orderOf_eq_one_iff.1 (by simpa using hk')
      exact absurd (show g * g = 1 by rw [h1, one_mul]) hg
    · have h2 : orderOf g = 2 := by simpa using hk'
      exact absurd (show g * g = 1 by rw [← pow_two, ← h2, pow_orderOf_eq_one]) hg
    · simpa using hk'
  have hcyc : IsCyclic G := isCyclic_of_orderOf_eq_card g (ho.trans hc.symm)
  exact ⟨hc ▸ zmodCyclicMulEquiv hcyc⟩

/-- The group `ℤ/4` has exactly one element of order two. -/
theorem zmod_four_eq_of_orderOf_eq_two (h : Multiplicative (ZMod 4)) (hh : orderOf h = 2) :
    h = Multiplicative.ofAdd (2 : ZMod 4) := by
  have h2 : h ^ 2 = 1 := hh ▸ pow_orderOf_eq_one h
  have h1 : h ≠ 1 := fun h1 => by
    rw [h1, orderOf_one] at hh
    norm_num at hh
  clear hh
  revert h
  decide

/-- **The group of simple objects of a pointed category of rank four** that contains a
simple object `ψ` of square one other than the unit object: it is `ℤ/2 × ℤ/2` when every
simple object has square one, and `ℤ/4` otherwise; in both cases `ψ` sits at an element of
order two, which in `ℤ/4` is the only one. -/
theorem IsPointed.exists_isGroupOfSimples_of_rank_eq_four {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [HasZeroMorphisms C] (hC : IsPointed C) (h1 : Simple (𝟙_ C))
    (hr : rank C = 4) {ψ : C} (hψ : Simple ψ) (hψ1 : IsEmpty (ψ ≅ 𝟙_ C))
    (hψψ : Nonempty (ψ ⊗ ψ ≅ 𝟙_ C)) :
    ((∀ Y : C, Simple Y → Nonempty (Y ⊗ Y ≅ 𝟙_ C)) →
      ∃ x : Multiplicative (ZMod 2 × ZMod 2) → C, IsGroupOfSimples x ∧
        ∃ g, orderOf g = 2 ∧ Nonempty (x g ≅ ψ)) ∧
    ((∃ Y : C, Simple Y ∧ IsEmpty (Y ⊗ Y ≅ 𝟙_ C)) →
      ∃ x : Multiplicative (ZMod 4) → C, IsGroupOfSimples x ∧
        ∃ g, orderOf g = 2 ∧ Nonempty (x g ≅ ψ) ∧ ∀ h, orderOf h = 2 → h = g) := by
  have : Finite (SimpleClass C) :=
    Nat.finite_of_card_ne_zero (by rw [show Nat.card (SimpleClass C) = 4 from hr]; norm_num)
  obtain ⟨y, hy⟩ := hC.exists_isGroupOfSimples h1
  have hcard : Nat.card (Skeleton C)ˣ = 4 := by rw [← hy.rank_eq_card, hr]
  have key : ∀ {H : Type} [Group H] (e : H ≃* (Skeleton C)ˣ),
      ∃ g : H, orderOf g = 2 ∧ Nonempty (y (e g) ≅ ψ) := by
    intro H _ e
    obtain ⟨a, ⟨i⟩⟩ := hy.exists_iso ψ hψ
    have ha1 : a ≠ 1 := by
      rintro rfl
      obtain ⟨j⟩ := hy.unit_iso h1
      exact hψ1.false (i ≪≫ j)
    have haa : a * a = 1 := by
      rw [hy.mul_self_eq_one_iff h1]
      obtain ⟨t⟩ := hψψ
      exact ⟨tensorIso i.symm i.symm ≪≫ t⟩
    refine ⟨e.symm a, ?_, ⟨by simpa using i.symm⟩⟩
    rw [MulEquiv.orderOf_eq]
    exact orderOf_eq_prime (by rw [pow_two, haa]) ha1
  constructor
  · intro hall
    have hsq : ∀ g : (Skeleton C)ˣ, g * g = 1 := fun g =>
      (hy.mul_self_eq_one_iff h1 g).2 (hall _ (hy.1 g))
    obtain ⟨e⟩ := nonempty_mulEquiv_klein_of_card_eq_four hcard hsq
    obtain ⟨g, hg, hgψ⟩ := key e
    exact ⟨fun h => y (e h), hy.comp_mulEquiv e, g, hg, hgψ⟩
  · rintro ⟨Y, hY, hYY⟩
    obtain ⟨b, ⟨j⟩⟩ := hy.exists_iso Y hY
    have hb : b * b ≠ 1 := fun hbb => by
      obtain ⟨t⟩ := (hy.mul_self_eq_one_iff h1 b).1 hbb
      exact hYY.false (tensorIso j j ≪≫ t)
    obtain ⟨e⟩ := nonempty_mulEquiv_zmod_four_of_card_eq_four hcard hb
    obtain ⟨g, hg, hgψ⟩ := key e
    exact ⟨fun h => y (e h), hy.comp_mulEquiv e, g, hg, hgψ, fun h hh => by
      rw [zmod_four_eq_of_orderOf_eq_two h hh, zmod_four_eq_of_orderOf_eq_two g hg]⟩

end RankFour

namespace VecG

open groupCohomology

section Single

variable (k : Type u₁) [Field k] {G : Type v₁} [Group G] (ω : mulCocycles₃ G kˣ)

/-- The one-dimensional objects `δ_g` of the category of `G`-graded vector spaces over a
field, `G` finite, identify `G` with the group of isomorphism classes of simple objects. -/
theorem isGroupOfSimples_single [Finite G] :
    IsGroupOfSimples (fun g : G => single k ω g) := by
  refine IsGroupOfSimples.of_simple_unit (single_simple 1) (fun g => single_simple g)
    (fun X hX => ?_) (fun g h => nonempty_single_tensor_single_iso g h)
  obtain ⟨i, hi⟩ := exists_iso_single_of_simple X
  exact ⟨X.deg i, ⟨(asIso (incl X i)).symm⟩,
    fun g ⟨e⟩ => (single_iso_iff.1 ⟨asIso (incl X i) ≪≫ e⟩).symm⟩

end Single

section Braided

variable {k : Type u₁} [Field k] {G : Type v₁} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- The braiding of the one-dimensional object `δ_g` with itself is the scalar `c g g`. -/
theorem braiding_single_self (g : G) :
    (β_ (single k (mulAbelianCocycles₃.toCocycle ζ) g)
      (single k (mulAbelianCocycles₃.toCocycle ζ) g)).hom =
      (ζ.1.2 g g : k) • 𝟙 _ := by
  apply hom_ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  rw [mat_braiding_hom, if_pos rfl, mat_smul_apply, mat_id_apply_self, mul_one]

/-- The double braiding of the one-dimensional objects `δ_g` and `δ_h` is the scalar
`c g h * c h g`. -/
theorem braiding_single_comp_braiding_single (g h : G) :
    (β_ (single k (mulAbelianCocycles₃.toCocycle ζ) g)
        (single k (mulAbelianCocycles₃.toCocycle ζ) h)).hom ≫
      (β_ (single k (mulAbelianCocycles₃.toCocycle ζ) h)
        (single k (mulAbelianCocycles₃.toCocycle ζ) g)).hom =
      ((ζ.1.2 g h * ζ.1.2 h g : kˣ) : k) • 𝟙 _ := by
  rw [double_braiding_eq]
  apply hom_ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  rw [mat_mono_apply, mat_smul_apply, mat_id_apply_self, mul_one]
  exact if_pos rfl

/-- The braiding with itself of an object isomorphic to the one-dimensional object `δ_g` is
the scalar `c g g`. -/
theorem braiding_self_of_iso_single {X : VecG k (mulAbelianCocycles₃.toCocycle ζ)} {g : G}
    (e : X ≅ single k (mulAbelianCocycles₃.toCocycle ζ) g) :
    (β_ X X).hom = (ζ.1.2 g g : k) • 𝟙 (X ⊗ X) := by
  have h := BraidedCategory.braiding_naturality e.hom e.hom
  have h2 : (β_ X X).hom = (e.hom ⊗ₘ e.hom) ≫ (β_ _ _).hom ≫ (e.inv ⊗ₘ e.inv) := by
    rw [reassoc_of% h, tensorHom_comp_tensorHom, e.hom_inv_id, id_tensorHom_id,
      Category.comp_id]
  rw [h2, braiding_single_self, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    tensorHom_comp_tensorHom, e.hom_inv_id, id_tensorHom_id]

end Braided

end VecG

end TensorCat
