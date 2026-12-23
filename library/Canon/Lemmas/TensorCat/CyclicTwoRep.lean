/-
Finite-dimensional representations of the group of order two: enough projectives over any
field, and failure of semisimplicity in characteristic two.
-/
import Canon.Lemmas.TensorCat.Vec
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.Data.ZMod.Basic
import Mathlib.RepresentationTheory.FDRep

/-!
# Representations of the group of order two

For a field `k` and a monoid `G`, Mathlib's category `FDRep k G` of finite-dimensional
representations is abelian, `k`-linear and monoidal with a bilinear tensor product, and it
is rigid when `G` is a group. This file adds, in Mathlib's terms alone:

* for any monoid `G`: the unit object of `FDRep k G` (the trivial representation on `k`) is
  simple, its endomorphisms are the scalars, and a simple representation with a nonzero
  fixed vector is isomorphic to it;
* for the group of order two, `G = Multiplicative (ZMod 2)`, over any field: the regular
  representation `swapPlane k` (the plane `k × k` with the generator swapping the
  coordinates) is projective, and `FDRep k G` has enough projectives;
* over a field of characteristic two: every simple representation of the group of order two
  is trivial, so there is one simple object up to isomorphism, and the regular
  representation is not a finite direct sum of simple objects.

Hence, in characteristic two, `FDRep k (Multiplicative (ZMod 2))` is a finite tensor
category that is not semisimple: the smallest case of the representations of a finite group
whose order is divisible by the characteristic.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

section General

variable {k : Type u} [Field k] {G : Type v} [Monoid G]

/-- An epimorphism of finite-dimensional representations is surjective. -/
theorem fdRep_hom_surjective_of_epi {X Y : FDRep k G} (f : X ⟶ Y) [Epi f] :
    Function.Surjective f.hom.hom.hom :=
  (fgModuleCat_epi_iff_surjective f.hom).mp ((Action.forget (FGModuleCat.{u} k) G).map_epi f)

/-- A morphism of representations commutes with the action of each element. -/
theorem fdRep_hom_comm_apply {X Y : FDRep k G} (f : X ⟶ Y) (g : G) (x : X) :
    f.hom.hom.hom (X.ρ g x) = Y.ρ g (f.hom.hom.hom x) :=
  congrArg (fun l : X.V ⟶ Y.V => l.hom.hom x) (f.comm g)

/-- A representation whose underlying vector space is a simple object is simple. -/
theorem fdRep_simple_of_simple_forget (X : FDRep k G) (h : Simple X.V) : Simple X := by
  refine ⟨fun {Y} f hf => ?_⟩
  have hm : Mono f.hom := (Action.forget (FGModuleCat.{u} k) G).map_mono f
  have key := Simple.mono_isIso_iff_nonzero f.hom
  constructor
  · intro hiso h0
    have : IsIso f.hom := (Action.forget (FGModuleCat.{u} k) G).map_isIso f
    exact key.mp this (by rw [h0]; rfl)
  · intro hne
    have : IsIso f.hom := key.mpr fun h0 => hne (Action.Hom.ext h0)
    exact Action.isIso_of_hom_isIso f

variable (k G)

/-- The trivial representation on `k`, the unit object of `FDRep k G`, is simple. -/
theorem fdRep_simple_unit : Simple (𝟙_ (FDRep k G)) :=
  fdRep_simple_of_simple_forget _
    (fgModuleCat_simple_of_finrank_eq_one (V := 𝟙_ (FGModuleCat.{u} k)) (Module.finrank_self k))

/-- The endomorphisms of the trivial representation on `k` are the scalars. -/
theorem fdRep_unit_end_bijective :
    Function.Bijective (algebraMap k (End (𝟙_ (FDRep k G)))) := by
  have hval : ∀ c : k,
      ((algebraMap k (End (𝟙_ (FDRep k G))) c).hom.hom.hom : k →ₗ[k] k) 1 = c := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    show c • (1 : k) = c
    simp
  constructor
  · intro a b h
    rw [← hval a, ← hval b, h]
  · intro f
    refine ⟨(f.hom.hom.hom : k →ₗ[k] k) (1 : k), ?_⟩
    apply Action.Hom.ext
    apply FGModuleCat.hom_ext
    refine LinearMap.ext_ring ?_
    exact hval _

/-- For a group `H`, the category `FDRep k H` is rigid: Mathlib gives right duals (the
contragredient representation), and the symmetric braiding turns them into left duals. -/
theorem fdRep_nonempty_rigidCategory (H : Type v) [Group H] :
    Nonempty (RigidCategory (FDRep k H)) :=
  ⟨BraidedCategory.rigidCategoryOfRightRigidCategory⟩

variable {k G}

/-- The morphism from the trivial representation to `X` that sends `1` to a vector `x` fixed
by the group. -/
noncomputable def fdRepUnitHom (X : FDRep k G) (x : X) (hx : ∀ g : G, X.ρ g x = x) :
    𝟙_ (FDRep k G) ⟶ X where
  hom := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton k X x))
  comm g := by
    rw [Action.tensorUnit_ρ]
    refine (Category.id_comp _).trans ?_
    apply FGModuleCat.hom_ext
    refine LinearMap.ext_ring ?_
    show LinearMap.toSpanSingleton k X x 1 = X.ρ g (LinearMap.toSpanSingleton k X x 1)
    simp [hx g]

/-- The morphism `fdRepUnitHom X x hx` sends `1` to `x`. -/
theorem fdRepUnitHom_apply_one (X : FDRep k G) (x : X) (hx : ∀ g : G, X.ρ g x = x) :
    (fdRepUnitHom X x hx).hom.hom.hom (1 : k) = x := by
  show LinearMap.toSpanSingleton k X x 1 = x
  simp

/-- A simple representation with a nonzero vector fixed by the group is isomorphic to the
trivial representation on `k`. -/
theorem fdRep_simple_iso_unit (X : FDRep k G) [Simple X] (x : X) (hx0 : x ≠ 0)
    (hx : ∀ g : G, X.ρ g x = x) : Nonempty (X ≅ 𝟙_ (FDRep k G)) := by
  have := fdRep_simple_unit k G
  have hne : fdRepUnitHom X x hx ≠ 0 := by
    intro h0
    apply hx0
    rw [← fdRepUnitHom_apply_one X x hx, h0]
    rfl
  have := isIso_of_hom_simple hne
  exact ⟨(asIso (fdRepUnitHom X x hx)).symm⟩

/-- If an element of the group acts by the identity on `Y`, it acts by the identity on every
representation isomorphic to `Y`. -/
theorem fdRep_ρ_eq_id_of_iso {X Y : FDRep k G} (e : X ≅ Y) (g : G)
    (h : Action.ρ Y g = 𝟙 Y.V) : Action.ρ X g = 𝟙 X.V := by
  have h1 : Action.ρ X g ≫ e.hom.hom = e.hom.hom := by
    rw [e.hom.comm g, h, Category.comp_id]
  have h2 : e.hom.hom ≫ e.inv.hom = 𝟙 X.V := by
    rw [← Action.comp_hom, e.hom_inv_id, Action.id_hom]
  calc Action.ρ X g = Action.ρ X g ≫ e.hom.hom ≫ e.inv.hom := by rw [h2, Category.comp_id]
    _ = 𝟙 X.V := by rw [← Category.assoc, h1, h2]

/-- If an element of the group acts by the identity on each summand of a finite direct sum
of representations, it acts by the identity on the sum. -/
theorem fdRep_ρ_eq_id_of_bicone {n : ℕ} {S : Fin n → FDRep k G} (b : Bicone S)
    (hb : b.IsBilimit) (g : G) (h : ∀ i, Action.ρ (S i) g = 𝟙 (S i).V) :
    Action.ρ b.pt g = 𝟙 b.pt.V := by
  have htot : ∑ i, (b.π i).hom ≫ (b.ι i).hom = 𝟙 b.pt.V := by
    rw [← Action.id_hom, ← IsBilimit.total hb, Action.sum_hom]
    rfl
  calc Action.ρ b.pt g = Action.ρ b.pt g ≫ ∑ i, (b.π i).hom ≫ (b.ι i).hom := by
        rw [htot, Category.comp_id]
    _ = ∑ i, (b.π i).hom ≫ (b.ι i).hom := by
        rw [Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Category.assoc, (b.π i).comm g, h i, Category.comp_id]
    _ = 𝟙 b.pt.V := htot

end General

section Regular

variable (k : Type u) [Field k]

/-- Every element of the group of order two is the identity or the generator. -/
theorem cyclicTwo_eq_one_or (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = Multiplicative.ofAdd 1 := by
  revert g
  decide

variable {k} in
/-- The representation of the group of order two on `V` in which the generator acts by a
given linear involution `T`. -/
def involutionRep {V : Type u} [AddCommGroup V] [Module k V] (T : V →ₗ[k] V)
    (hT : T * T = 1) : Representation k (Multiplicative (ZMod 2)) V where
  toFun g := if g = 1 then 1 else T
  map_one' := by simp
  map_mul' a b := by
    rcases cyclicTwo_eq_one_or a with rfl | rfl <;> rcases cyclicTwo_eq_one_or b with rfl | rfl
    · simp
    · simp
    · simp
    · have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
      have h2 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
      simp [h1, h2, hT]

variable {k} in
/-- In `involutionRep T hT` the generator acts by `T`. -/
theorem involutionRep_generator {V : Type u} [AddCommGroup V] [Module k V] (T : V →ₗ[k] V)
    (hT : T * T = 1) : involutionRep T hT (Multiplicative.ofAdd 1) = T := by
  have h2 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  simp [involutionRep, h2]

/-- The regular representation of the group of order two over `k`: the generator swaps the
two coordinates of `k × k`. -/
def swapRep : Representation k (Multiplicative (ZMod 2)) (k × k) :=
  involutionRep (LinearEquiv.prodComm k k k).toLinearMap (by ext <;> simp)

/-- The generator sends `(a, b)` to `(b, a)`. -/
theorem swapRep_generator (p : k × k) :
    swapRep k (Multiplicative.ofAdd 1) p = (p.2, p.1) := by
  rw [swapRep, involutionRep_generator]
  rfl

/-- The regular representation of the group of order two, as an object of `FDRep`. -/
noncomputable def swapPlane : FDRep k (Multiplicative (ZMod 2)) :=
  FDRep.of (swapRep k)

/-- The generator does not act by the identity on the regular representation. -/
theorem swapPlane_ρ_generator_ne_id :
    Action.ρ (swapPlane k) (Multiplicative.ofAdd 1) ≠ 𝟙 (swapPlane k).V := by
  intro h
  have h1 : swapRep k (Multiplicative.ofAdd 1) ((1, 0) : k × k) = ((1, 0) : k × k) :=
    congrArg (fun l : (swapPlane k).V ⟶ (swapPlane k).V =>
      (l.hom.hom ((1, 0) : k × k) : k × k)) h
  rw [swapRep_generator] at h1
  exact one_ne_zero (congrArg Prod.snd h1)

variable {k}

/-- In a representation of the group of order two the generator acts by an involution. -/
theorem fdRep_generator_generator (X : FDRep k (Multiplicative (ZMod 2))) (x : X) :
    X.ρ (Multiplicative.ofAdd 1) (X.ρ (Multiplicative.ofAdd 1) x) = x := by
  have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
  rw [← Module.End.mul_apply, ← map_mul, h1, map_one, Module.End.one_apply]

/-- The linear map `k × k → X`, `(a, b) ↦ a • x + b • σ x`, where `σ` is the generator. -/
noncomputable def swapOrbitLin (X : FDRep k (Multiplicative (ZMod 2))) (x : X) :
    k × k →ₗ[k] X :=
  (LinearMap.toSpanSingleton k X x).coprod
    (LinearMap.toSpanSingleton k X (X.ρ (Multiplicative.ofAdd 1) x))

/-- The orbit map sends `(a, b)` to `a • x + b • σ x`. -/
theorem swapOrbitLin_apply (X : FDRep k (Multiplicative (ZMod 2))) (x : X) (p : k × k) :
    swapOrbitLin X x p = p.1 • x + p.2 • X.ρ (Multiplicative.ofAdd 1) x := by
  simp [swapOrbitLin]

/-- The orbit map intertwines the swap with the action of the group on `X`. -/
theorem swapOrbitLin_comm (X : FDRep k (Multiplicative (ZMod 2))) (x : X)
    (g : Multiplicative (ZMod 2)) :
    swapOrbitLin X x ∘ₗ swapRep k g = X.ρ g ∘ₗ swapOrbitLin X x := by
  refine LinearMap.ext fun p => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  rcases cyclicTwo_eq_one_or g with rfl | rfl
  · simp
  · rw [swapRep_generator, swapOrbitLin_apply, swapOrbitLin_apply, map_add, map_smul, map_smul,
      fdRep_generator_generator, add_comm]

/-- The morphism from the regular representation to `X` that sends `(1, 0)` to `x`. -/
noncomputable def swapOrbitHom (X : FDRep k (Multiplicative (ZMod 2))) (x : X) :
    swapPlane k ⟶ X where
  hom := ObjectProperty.homMk (ModuleCat.ofHom (swapOrbitLin X x))
  comm g := by
    apply FGModuleCat.hom_ext
    exact swapOrbitLin_comm X x g

/-- The orbit morphism sends `(a, b)` to `a • x + b • σ x`. -/
theorem swapOrbitHom_apply (X : FDRep k (Multiplicative (ZMod 2))) (x : X) (p : k × k) :
    (swapOrbitHom X x).hom.hom.hom p = p.1 • x + p.2 • X.ρ (Multiplicative.ofAdd 1) x :=
  swapOrbitLin_apply X x p

/-- Composing an orbit morphism with a morphism `e` gives the orbit morphism of the image
under `e`. -/
theorem swapOrbitHom_comp {X Y : FDRep k (Multiplicative (ZMod 2))} (x : X) (e : X ⟶ Y) :
    swapOrbitHom X x ≫ e = swapOrbitHom Y (e.hom.hom.hom x) := by
  apply Action.Hom.ext
  apply FGModuleCat.hom_ext
  refine LinearMap.ext fun (p : k × k) => ?_
  show e.hom.hom.hom ((swapOrbitHom X x).hom.hom.hom p) = (swapOrbitHom Y _).hom.hom.hom p
  rw [swapOrbitHom_apply, swapOrbitHom_apply, map_add, map_smul, map_smul, fdRep_hom_comm_apply]

/-- Every morphism out of the regular representation is the orbit morphism of the image of
`(1, 0)`. -/
theorem eq_swapOrbitHom {X : FDRep k (Multiplicative (ZMod 2))} (f : swapPlane k ⟶ X) :
    f = swapOrbitHom X (f.hom.hom.hom ((1, 0) : k × k)) := by
  let F : k × k →ₗ[k] X := f.hom.hom.hom
  have hcomm : ∀ q : k × k, F (swapRep k (Multiplicative.ofAdd 1) q) =
      X.ρ (Multiplicative.ofAdd 1) (F q) := fun q => fdRep_hom_comm_apply f _ q
  apply Action.Hom.ext
  apply FGModuleCat.hom_ext
  refine LinearMap.ext fun (p : k × k) => ?_
  show F p = (swapOrbitHom X (F (1, 0))).hom.hom.hom p
  have hp : p = p.1 • ((1, 0) : k × k) + p.2 • swapRep k (Multiplicative.ofAdd 1) (1, 0) := by
    rw [swapRep_generator]
    ext <;> simp
  rw [swapOrbitHom_apply, ← hcomm, ← map_smul, ← map_smul, ← map_add, ← hp]

end Regular

section Projective

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type u} [Field k]

/-- The regular representation of the group of order two is a projective object: a morphism
out of it is determined by the image of `(1, 0)`, which can be lifted along a surjection. -/
theorem swapPlane_projective : Projective (swapPlane k) where
  factors {E X} f e _ := by
    obtain ⟨x, hx⟩ := fdRep_hom_surjective_of_epi e (f.hom.hom.hom ((1, 0) : k × k))
    exact ⟨swapOrbitHom E x, by rw [swapOrbitHom_comp, hx, ← eq_swapOrbitHom]⟩

/-- The category of finite-dimensional representations of the group of order two has enough
projectives, over any field: a basis of `X` gives an epimorphism onto `X` from a finite direct
sum of copies of the regular representation. -/
theorem fdRep_cyclicTwo_enoughProjectives :
    EnoughProjectives (FDRep k (Multiplicative (ZMod 2))) where
  presentation X := by
    let b := Module.finBasis k X
    let R : Fin (Module.finrank k X) → FDRep k (Multiplicative (ZMod 2)) := fun _ => swapPlane k
    refine ⟨{ p := biproduct R, projective := ?_,
              f := biproduct.desc (f := R) fun i => swapOrbitHom X (b i), epi := ?_ }⟩
    · refine ⟨fun {E Y} f e _ => ?_⟩
      have := swapPlane_projective (k := k)
      refine ⟨biproduct.desc fun i => Projective.factorThru (biproduct.ι R i ≫ f) e, ?_⟩
      apply biproduct.hom_ext'
      intro i
      simp
    · refine ⟨fun {Z} g h w => ?_⟩
      apply Action.Hom.ext
      apply FGModuleCat.hom_ext
      refine b.ext fun i => ?_
      have hi : swapOrbitHom X (b i) ≫ g = swapOrbitHom X (b i) ≫ h := by
        have := congrArg (fun t => biproduct.ι R i ≫ t) w
        simpa using this
      rw [swapOrbitHom_comp, swapOrbitHom_comp] at hi
      have h2 := congrArg (fun t : swapPlane k ⟶ Z => t.hom.hom.hom ((1, 0) : k × k)) hi
      simpa [swapOrbitHom_apply] using h2

end Projective

section CharTwo

variable {k : Type u} [Field k] [CharP k 2]

/-- Over a field of characteristic two, a representation of the group of order two with a
nonzero vector has a nonzero vector fixed by the group: `(σ - 1)² = 0` for the generator
`σ`, so `x` or `σ x + x` will do. -/
theorem fdRep_cyclicTwo_exists_fixed (X : FDRep k (Multiplicative (ZMod 2))) (x : X)
    (hx : x ≠ 0) : ∃ y : X, y ≠ 0 ∧ ∀ g : Multiplicative (ZMod 2), X.ρ g y = y := by
  have hdouble : ∀ z : X, z + z = 0 := fun z => by
    have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
    rw [← two_smul k z, h2, zero_smul]
  have hall : ∀ y : X, X.ρ (Multiplicative.ofAdd 1) y = y →
      ∀ g : Multiplicative (ZMod 2), X.ρ g y = y := by
    intro y hy g
    rcases cyclicTwo_eq_one_or g with rfl | rfl
    · simp
    · exact hy
  by_cases h : X.ρ (Multiplicative.ofAdd 1) x + x = 0
  · exact ⟨x, hx, hall x (add_right_cancel (h.trans (hdouble x).symm))⟩
  · refine ⟨X.ρ (Multiplicative.ofAdd 1) x + x, h, hall _ ?_⟩
    rw [map_add, fdRep_generator_generator, add_comm]

/-- Over a field of characteristic two, every simple representation of the group of order
two is isomorphic to the trivial representation on `k`. -/
theorem fdRep_cyclicTwo_simple_iso_unit (X : FDRep k (Multiplicative (ZMod 2))) [Simple X] :
    Nonempty (X ≅ 𝟙_ (FDRep k (Multiplicative (ZMod 2)))) := by
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
    by_contra! hcon
    apply Simple.not_isZero X
    rw [IsZero.iff_id_eq_zero]
    apply Action.Hom.ext
    apply FGModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    exact (hcon x).trans (hcon _).symm
  obtain ⟨y, hy0, hy⟩ := fdRep_cyclicTwo_exists_fixed X x hx
  exact fdRep_simple_iso_unit X y hy0 hy

variable (k)

/-- Over a field of characteristic two, the group of order two has a single simple
representation up to isomorphism, the trivial one. -/
theorem fdRep_cyclicTwo_finite_simples :
    ∃ (n : ℕ) (S : Fin n → FDRep k (Multiplicative (ZMod 2))),
      (∀ i, Simple (S i)) ∧ ∀ X : FDRep k (Multiplicative (ZMod 2)), Simple X →
        ∃ i, Nonempty (X ≅ S i) :=
  ⟨1, fun _ => 𝟙_ _, fun _ => fdRep_simple_unit k _,
    fun X _ => ⟨0, fdRep_cyclicTwo_simple_iso_unit X⟩⟩

/-- Over a field of characteristic two, the regular representation of the group of order two
is not a finite direct sum of simple representations: every simple representation is
trivial, so the generator would act on such a sum by the identity, but it swaps the two
coordinates. -/
theorem swapPlane_not_exists_bicone_simple :
    ¬ ∃ (n : ℕ) (S : Fin n → FDRep k (Multiplicative (ZMod 2))) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (swapPlane k ≅ b.pt) := by
  rintro ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩
  refine swapPlane_ρ_generator_ne_id k
    (fdRep_ρ_eq_id_of_iso e _ (fdRep_ρ_eq_id_of_bicone b hb _ fun i => ?_))
  have := hS i
  obtain ⟨ei⟩ := fdRep_cyclicTwo_simple_iso_unit (S i)
  exact fdRep_ρ_eq_id_of_iso ei _ Action.tensorUnit_ρ

end CharTwo

end TensorCat
