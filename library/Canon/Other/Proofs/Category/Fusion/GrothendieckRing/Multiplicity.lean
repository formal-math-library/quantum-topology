import Canon.Other.Proofs.Category.CompositionFactors
import Canon.Other.Proofs.Category.Fusion.GrothendieckRing.Basic
import Canon.Other.Proofs.Lemmas.Category.HomFinrank
import Canon.Other.Proofs.Lemmas.Category.Semisimple.Biproduct
import Canon.Other.Proofs.Lemmas.Category.Semisimple.FiniteLength

/-!
# Multiplicities of simple objects and classes of objects

In an abelian category whose objects have finite length, the multiplicity of a simple object in
an object is the number of times it occurs among the successive quotients of a Jordan–Hölder
series, and the class of an object in the Grothendieck group records these multiplicities. The
class is additive along short exact sequences.

When the category is semisimple, objects with the same class are isomorphic, and over an
algebraically closed field with finite-dimensional Hom spaces the multiplicity of a simple object
is the dimension of the space of morphisms from it.

## Main definitions

* `Canon.multiplicity k X s`
* `Canon.GrothendieckRing.classOf k X`
-/

open CategoryTheory CategoryTheory.Limits

universe w v u

noncomputable section

namespace Canon

variable (k : Type w) {C : Type u} [Category.{v} C] [Abelian C]

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

section FiniteLength

variable [∀ X : C, IsArtinianObject X] [∀ X : C, IsNoetherianObject X]

open scoped Classical in
/-- The multiplicity `[X : s]` of the simple object of class `s` in `X`: the number of successive
quotients of a Jordan–Hölder series of `X` which belong to `s`. It does not depend on the series
(`HasCompositionFactors.perm`).


-/
def multiplicity (_k : Type w) (X : C) (s : SimpleClass C) : ℕ :=
  (compositionFactors X).count s

/-- Isomorphic objects have the same multiplicities. -/
theorem multiplicity_congr {X Y : C} (e : X ≅ Y) : multiplicity k X = multiplicity k Y :=
  funext fun _ => by rw [multiplicity, multiplicity, compositionFactors_congr e]

/-- All multiplicities in a zero object vanish. -/
theorem multiplicity_of_isZero {X : C} (h : IsZero X) (s : SimpleClass C) :
    multiplicity k X s = 0 := by
  classical rw [multiplicity, compositionFactors_of_isZero h, Multiset.count_zero]

/-- Multiplicities add up along an epimorphism and its kernel. -/
theorem multiplicity_of_epi {X Y : C} (p : X ⟶ Y) [Epi p] (s : SimpleClass C) :
    multiplicity k X s = multiplicity k Y s + multiplicity k (kernel p) s := by
  classical simp [multiplicity, compositionFactors_of_epi p]

/-- Multiplicities add up along short exact sequences. -/
theorem multiplicity_shortExact {S : ShortComplex C} (hS : S.ShortExact) (s : SimpleClass C) :
    multiplicity k S.X₂ s = multiplicity k S.X₁ s + multiplicity k S.X₃ s := by
  classical simp [multiplicity, compositionFactors_shortExact hS]

open scoped Classical in
/-- A simple object occurs once in itself, and no other occurs in it. -/
theorem multiplicity_simple (X : C) [Simple X] (s : SimpleClass C) :
    multiplicity k X s = if SimpleClass.mk X = s then 1 else 0 := by
  rw [multiplicity, compositionFactors_simple, Multiset.count_singleton]
  exact if_congr eq_comm rfl rfl

/-- Multiplicities add up along finite direct sums. -/
theorem multiplicity_biproduct {J : Type} [Fintype J] (f : J → C) (s : SimpleClass C) :
    multiplicity k (⨁ f) s = ∑ j, multiplicity k (f j) s := by
  classical simp [multiplicity, compositionFactors_biproduct, Multiset.count_sum']

open scoped Classical in
/-- In a sum of simple objects the multiplicity is the number of summands of that class. -/
theorem multiplicity_eq_card {X : C} {J : Type} [Fintype J] {f : J → C} [∀ j, Simple (f j)]
    (e : X ≅ ⨁ f) (s : SimpleClass C) :
    multiplicity k X s = (Finset.univ.filter fun j => SimpleClass.mk (f j) = s).card := by
  rw [multiplicity_congr k e, multiplicity_biproduct, Finset.card_filter]
  exact Finset.sum_congr rfl fun j _ => multiplicity_simple k (f j) s

/-- Only finitely many simple objects occur in an object. -/
theorem finite_multiplicity_ne_zero (X : C) :
    {s : SimpleClass C | multiplicity k X s ≠ 0}.Finite := by
  classical
  refine (compositionFactors X).toFinset.finite_toSet.subset fun s hs => ?_
  simpa [multiplicity] using hs

end FiniteLength

section Semisimple

variable [IsSemisimpleCategory C]

/-- An object of a semisimple category is a finite sum of simple objects. -/
theorem exists_iso_biproduct (X : C) :
    ∃ (n : ℕ) (f : Fin n → C), (∀ i, Simple (f i)) ∧ Nonempty (X ≅ ⨁ f) :=
  isSemisimpleObject_iff.mp (IsSemisimpleCategory.isSemisimpleObject X)

/-- In a semisimple category over an algebraically closed field, the multiplicity of a simple
object is the dimension of the space of morphisms from it. -/
theorem multiplicity_eq_finrank_hom [Field k] [IsAlgClosed k] [Linear k C]
    [∀ X Y : C, Module.Finite k (X ⟶ Y)] (X : C) (s : SimpleClass C) :
    multiplicity k X s = Module.finrank k (s.rep ⟶ X) := by
  classical
  obtain ⟨n, f, hf, ⟨e⟩⟩ := exists_iso_biproduct X
  rw [multiplicity_eq_card k e, HomFinrank.finrank_hom_congr (Iso.refl _) e,
    HomFinrank.finrank_hom_biproduct_simple]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  conv_lhs => rw [← SimpleClass.mk_rep s, SimpleClass.mk_eq_mk_iff]
  exact ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩

end Semisimple

namespace GrothendieckRing

section ClassOf

variable [∀ X : C, IsArtinianObject X] [∀ X : C, IsNoetherianObject X]

/-- The class `[X]` of an object in the Grothendieck ring: its coefficient at a simple class is
the multiplicity of that simple object in a Jordan–Hölder series of `X`.


-/
def classOf (X : C) : GrothendieckRing k C :=
  (basis k C).repr.symm
    (Finsupp.ofSupportFinite (fun s => (multiplicity k X s : ℤ))
      ((finite_multiplicity_ne_zero k X).subset fun _ hs h0 => hs (by simp [h0])))

/-- The coordinates of the class are the multiplicities. -/
@[simp]
theorem repr_classOf (X : C) (s : SimpleClass C) :
    (basis k C).repr (classOf k X) s = (multiplicity k X s : ℤ) := by
  rw [classOf, LinearEquiv.apply_symm_apply]
  rfl

/-- Isomorphic objects have the same class. -/
theorem classOf_congr {X Y : C} (e : X ≅ Y) : classOf k X = classOf k Y :=
  (basis k C).ext_elem fun s => by simp [multiplicity_congr k e]

/-- A zero object has class zero. -/
theorem classOf_of_isZero {X : C} (h : IsZero X) : classOf k X = 0 :=
  (basis k C).ext_elem fun s => by simp [multiplicity_of_isZero k h]

/-- The class adds up along an epimorphism and its kernel. -/
theorem classOf_of_epi {X Y : C} (p : X ⟶ Y) [Epi p] :
    classOf k X = classOf k Y + classOf k (kernel p) :=
  (basis k C).ext_elem fun s => by simp [multiplicity_of_epi k p]

/-- The class is additive along short exact sequences. -/
theorem classOf_shortExact {S : ShortComplex C} (hS : S.ShortExact) :
    classOf k S.X₂ = classOf k S.X₁ + classOf k S.X₃ :=
  (basis k C).ext_elem fun s => by simp [multiplicity_shortExact k hS]

/-- The class adds up along finite direct sums. -/
theorem classOf_biproduct {J : Type} [Fintype J] (f : J → C) :
    classOf k (⨁ f) = ∑ j, classOf k (f j) :=
  (basis k C).ext_elem fun s => by simp [multiplicity_biproduct]

/-- The class of a simple object is its basis vector. -/
theorem classOf_simple (X : C) [Simple X] :
    classOf k X = basis k C (SimpleClass.mk X) :=
  (basis k C).ext_elem fun s => by
    classical simp [multiplicity_simple, Finsupp.single_apply]

/-- The class of a representative is the basis vector of its class. -/
@[simp]
theorem classOf_rep (s : SimpleClass C) : classOf k s.rep = basis k C s := by
  rw [classOf_simple, SimpleClass.mk_rep]

end ClassOf

section Semisimple

variable [IsSemisimpleCategory C]

/-- Two objects of a semisimple category with the same class are isomorphic. -/
theorem nonempty_iso_of_classOf_eq {X Y : C} (h : classOf k X = classOf k Y) :
    Nonempty (X ≅ Y) := by
  classical
  obtain ⟨n, f, hf, ⟨e⟩⟩ := exists_iso_biproduct X
  obtain ⟨m, g, hg, ⟨e'⟩⟩ := exists_iso_biproduct Y
  have hs : ∀ s, (Finset.univ.filter fun i => SimpleClass.mk (f i) = s).card =
      (Finset.univ.filter fun j => SimpleClass.mk (g j) = s).card := by
    intro s
    rw [← multiplicity_eq_card k e, ← multiplicity_eq_card k e']
    exact_mod_cast (repr_classOf k X s).symm.trans (h ▸ repr_classOf k Y s)
  have hc : ∀ s, Fintype.card {i // SimpleClass.mk (f i) = s} =
      Fintype.card {j // SimpleClass.mk (g j) = s} := fun s => by
    rw [Fintype.card_subtype, Fintype.card_subtype, hs]
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin n ≃ Fin m, ∀ i, SimpleClass.mk (g (σ i)) = SimpleClass.mk (f i) :=
    ⟨Equiv.ofFiberEquiv (f := fun i => SimpleClass.mk (f i)) (g := fun j => SimpleClass.mk (g j))
      fun s => Fintype.equivOfCardEq (hc s), fun i =>
      Equiv.ofFiberEquiv_map (f := fun i => SimpleClass.mk (f i))
        (g := fun j => SimpleClass.mk (g j)) _ i⟩
  exact ⟨e ≪≫ biproduct.whiskerEquiv σ (fun i => (SimpleClass.mk_eq_mk_iff.mp (hσ i)).some) ≪≫
    e'.symm⟩

end Semisimple

end GrothendieckRing

end Canon
