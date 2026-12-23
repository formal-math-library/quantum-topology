/-
Frobenius–Perron dimensions of projective covers.
-/
import Canon.Lemmas.Grothendieck.PerronValues
import Canon.Lemmas.Semisimple.Projective
import Canon.Lemmas.TensorCat.CyclicTwoAugmentation
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.ProjectiveCover
import Canon.Lemmas.TensorCat.SimpleClassSum

/-!
# Frobenius–Perron dimensions of projective covers

A projective cover of an object `X` is an epimorphism `p : P ⟶ X` from a projective object
that is essential: a morphism `q` to `P` is an epimorphism as soon as `q ≫ p` is one.
Everything is in terms of Mathlib and of `TensorCat.FPdim`; no notion is defined here.

* `TensorCat.nonempty_iso_of_projectiveCover_of_iso`: projective covers of isomorphic
  objects are isomorphic, in a linear category with finite-dimensional morphism spaces.
* `TensorCat.dite_FPdim_choose_eq`: the Frobenius–Perron dimension of a projective cover
  picked by choice is that of any projective cover of any isomorphic object.
* `TensorCat.essential_id`: the identity of an object is essential.
* `TensorCat.dite_FPdim_choose_eq_of_isMultifusion`: in a multifusion category every object
  is its own projective cover.
* `TensorCat.swapAugmentation_essential`: in characteristic two the augmentation of the
  regular representation of the group of order two is essential, so that the regular
  representation is the projective cover of the trivial representation.
* `TensorCat.fdRep_cyclicTwo_FPdim`: in characteristic two the Frobenius–Perron dimension of
  a representation of the group of order two is its dimension.
* `TensorCat.fdRep_cyclicTwo_dite_FPdim_choose_eq`: in characteristic two the projective
  cover of a simple representation of the group of order two has Frobenius–Perron
  dimension `2`.
* `TensorCat.fdRep_cyclicTwo_finsum_simpleClass`: in characteristic two a sum over the
  classes of simple representations of the group of order two has the single term of the
  trivial representation.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

section Covers

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Projective covers of isomorphic objects are isomorphic. -/
theorem nonempty_iso_of_projectiveCover_of_iso (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y))
    {X Y P P' : C} (e : X ≅ Y) (p : P ⟶ X) (p' : P' ⟶ Y) [Projective P] [Projective P']
    [Epi p] [Epi p'] (hp : ∀ (Q : C) (q : Q ⟶ P), Epi (q ≫ p) → Epi q)
    (hp' : ∀ (Q : C) (q : Q ⟶ P'), Epi (q ≫ p') → Epi q) : Nonempty (P ≅ P') := by
  have hess : ∀ (Q : C) (q : Q ⟶ P), Epi (q ≫ p ≫ e.hom) → Epi q := fun Q q hq => by
    refine hp Q q ?_
    have h : q ≫ p = (q ≫ p ≫ e.hom) ≫ e.inv := by simp
    rw [h]
    infer_instance
  obtain ⟨i, -⟩ := exists_iso_of_projectiveCover k hfin (p ≫ e.hom) p'
    (fun Q g _ _ => exists_epi_fac_of_essential (p ≫ e.hom) hess g)
    (fun Q g _ _ => exists_epi_fac_of_essential p' hp' g)
  exact ⟨i⟩

variable [MonoidalCategory C]

open Classical in
/-- The Frobenius–Perron dimension of a projective cover of `X` picked by choice, with the
value `0` if there is none, is the Frobenius–Perron dimension of any projective cover of any
object isomorphic to `X`. -/
theorem dite_FPdim_choose_eq (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) {X Y P : C}
    (e : X ≅ Y) (p : P ⟶ Y) [Projective P] [Epi p]
    (hp : ∀ (Q : C) (q : Q ⟶ P), Epi (q ≫ p) → Epi q) :
    (if h : ∃ (P : C) (p : P ⟶ X), Projective P ∧ Epi p ∧
        ∀ (Q : C) (q : Q ⟶ P), Epi (q ≫ p) → Epi q then FPdim h.choose else 0) = FPdim P := by
  have hex : ∃ (P : C) (p : P ⟶ X), Projective P ∧ Epi p ∧
      ∀ (Q : C) (q : Q ⟶ P), Epi (q ≫ p) → Epi q := by
    refine ⟨P, p ≫ e.inv, inferInstance, inferInstance, fun Q q hq => hp Q q ?_⟩
    have h : q ≫ p = (q ≫ p ≫ e.inv) ≫ e.hom := by simp
    rw [h]
    infer_instance
  rw [dif_pos hex]
  obtain ⟨p₀, hP₀, hp₀, hess₀⟩ := hex.choose_spec
  obtain ⟨i⟩ := nonempty_iso_of_projectiveCover_of_iso k hfin e p₀ p hess₀ hp
  exact FrobeniusPerron.FPdim_eq_of_iso i

end Covers

section Identity

variable {C : Type u} [Category.{v} C]

/-- The identity of an object is essential. -/
theorem essential_id (X Q : C) (q : Q ⟶ X) (h : Epi (q ≫ 𝟙 X)) : Epi q := by
  rwa [Category.comp_id] at h

end Identity

section Semisimple

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultifusion k C]

include k in
open Classical in
/-- In a multifusion category every object is projective, so it is its own projective cover:
the Frobenius–Perron dimension of a projective cover of `X` picked by choice is that of
`X`. -/
theorem dite_FPdim_choose_eq_of_isMultifusion (X : C) :
    (if h : ∃ (P : C) (p : P ⟶ X), Projective P ∧ Epi p ∧
        ∀ (Q : C) (q : Q ⟶ P), Epi (q ≫ p) → Epi q then FPdim h.choose else 0) = FPdim X := by
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom (k := k)
  have hss : ∀ X : C, IsSemisimpleObject X := IsSemisimple.isSemisimpleObject
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have := CategoryTheory.Semisimple.projective_of_isSemisimple hss X
  exact dite_FPdim_choose_eq k hfin (Iso.refl X) (𝟙 X) (essential_id X)

end Semisimple

section CyclicTwo

variable (k : Type u) [Field k]

/-- The regular representation of the group of order two has dimension two. -/
theorem finrank_swapPlane : finrank k (swapPlane k) = 2 :=
  (Module.finrank_prod (R := k) (M := k) (M' := k)).trans (by rw [Module.finrank_self])

variable [CharP k 2]

/-- In characteristic two the augmentation of the regular representation of the group of
order two is essential: a morphism to the regular representation whose composite with the
augmentation is an epimorphism is itself an epimorphism. With a vector `(a, b)` of its image
such that `a + b = 1`, the image contains `(b, a)`, and these two vectors span the plane
because `a² - b² = 1`. -/
theorem swapAugmentation_essential (Q : FDRep k (Multiplicative (ZMod 2)))
    (q : Q ⟶ swapPlane k) (h : Epi (q ≫ swapAugmentation k)) : Epi q := by
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  obtain ⟨x, hx⟩ := fdRep_hom_surjective_of_epi (q ≫ swapAugmentation k) (1 : k)
  set v : k × k := q.hom.hom.hom x with hv
  have hab : v.1 + v.2 = 1 := by
    rw [← swapAugmentation_apply k v]
    exact hx
  have hσ : q.hom.hom.hom (Q.ρ (Multiplicative.ofAdd 1) x) = (v.2, v.1) := by
    rw [fdRep_hom_comm_apply q (Multiplicative.ofAdd 1) x]
    exact swapRep_generator k v
  have hsurj : Function.Surjective q.hom.hom.hom := by
    intro y
    refine ⟨(y.1 * v.1 + y.2 * v.2) • x +
      (y.2 * v.1 + y.1 * v.2) • Q.ρ (Multiplicative.ofAdd 1) x, ?_⟩
    rw [map_add, map_smul, map_smul, hσ, ← hv]
    refine Prod.ext ?_ ?_
    · show (y.1 * v.1 + y.2 * v.2) * v.1 + (y.2 * v.1 + y.1 * v.2) * v.2 = y.1
      linear_combination (y.1 * (v.1 + v.2 + 1)) * hab + (v.1 * v.2 * (y.2 - y.1)) * h2
    · show (y.1 * v.1 + y.2 * v.2) * v.2 + (y.2 * v.1 + y.1 * v.2) * v.1 = y.2
      linear_combination (y.2 * (v.1 + v.2 + 1)) * hab + (v.1 * v.2 * (y.1 - y.2)) * h2
  have : Epi q.hom := (fgModuleCat_epi_iff_surjective q.hom).mpr hsurj
  exact (Action.forget (FGModuleCat.{u} k) (Multiplicative (ZMod 2))).epi_of_epi_map this

/-- In characteristic two the Frobenius–Perron dimension of a representation of the group of
order two is its dimension. -/
theorem fdRep_cyclicTwo_FPdim (V : FDRep k (Multiplicative (ZMod 2))) :
    FPdim V = finrank k V := by
  obtain ⟨n, S, hS, hS'⟩ := fdRep_cyclicTwo_finite_simples k
  exact GrothendieckRing.perronEigenvalue_mk_eq_finrank_obj
    (Action.forget (FGModuleCat k) (Multiplicative (ZMod 2))) S hS hS' V

open Classical in
/-- In characteristic two the Frobenius–Perron dimension of a projective cover, picked by
choice, of a simple representation of the group of order two is `2`: the simple
representation is trivial, and its projective cover is the regular representation. -/
theorem fdRep_cyclicTwo_dite_FPdim_choose_eq (X : FDRep k (Multiplicative (ZMod 2)))
    [Simple X] :
    (if h : ∃ (P : FDRep k (Multiplicative (ZMod 2))) (p : P ⟶ X), Projective P ∧ Epi p ∧
        ∀ (Q : FDRep k (Multiplicative (ZMod 2))) (q : Q ⟶ P), Epi (q ≫ p) → Epi q
      then FPdim h.choose else 0) = 2 := by
  have hfin : ∀ X Y : FDRep k (Multiplicative (ZMod 2)), Module.Finite k (X ⟶ Y) :=
    fun _ _ => inferInstance
  have := swapPlane_projective (k := k)
  have := swapAugmentation_epi k
  obtain ⟨e⟩ := fdRep_cyclicTwo_simple_iso_unit X
  rw [dite_FPdim_choose_eq k hfin e (swapAugmentation k) (swapAugmentation_essential k),
    fdRep_cyclicTwo_FPdim, finrank_swapPlane]
  norm_num

/-- In characteristic two the trivial representation of the group of order two has
Frobenius–Perron dimension `1`. -/
theorem fdRep_cyclicTwo_FPdim_unit : FPdim (𝟙_ (FDRep k (Multiplicative (ZMod 2)))) = 1 := by
  rw [fdRep_cyclicTwo_FPdim]
  exact_mod_cast Module.finrank_self k

/-- In characteristic two a sum over the isomorphism classes of simple representations of the
group of order two, of a function with the same value on every simple representation as on
the trivial one, is the value on the trivial representation. -/
theorem fdRep_cyclicTwo_finsum_simpleClass {M : Type*} [AddCommMonoid M]
    (g : FDRep k (Multiplicative (ZMod 2)) → M)
    (hg : ∀ X : FDRep k (Multiplicative (ZMod 2)), Simple X →
      g X = g (𝟙_ (FDRep k (Multiplicative (ZMod 2))))) :
    ∑ᶠ a : SimpleClass (FDRep k (Multiplicative (ZMod 2))), g a.out =
      g (𝟙_ (FDRep k (Multiplicative (ZMod 2)))) := by
  have := fdRep_simple_unit k (Multiplicative (ZMod 2))
  have h := SimpleClass.finsum_out_eq_sum_of_complete
    (fun _ : Unit => 𝟙_ (FDRep k (Multiplicative (ZMod 2)))) (fun _ _ _ => rfl)
    (fun X hX => ⟨(), fdRep_cyclicTwo_simple_iso_unit X⟩) g
    (fun X Y hX hY _ => (hg X hX).trans (hg Y hY).symm)
  rw [h]
  simp

end CyclicTwo

end TensorCat
