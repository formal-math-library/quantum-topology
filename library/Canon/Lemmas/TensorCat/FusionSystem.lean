import Canon.Lemmas.RingTheory.FusionClosure
import Canon.Lemmas.Semisimple.MorphismFormula
import Canon.Lemmas.Semisimple.TensorClass
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# The fusion rules of a fusion category

Let `C` be a fusion category over a field `k` whose simple objects have scalar endomorphisms
(automatic when `k` is algebraically closed). No braiding is assumed. The fusion multiplicities
`N_{ab}^c = dim Hom(c, a ⊗ b)` of the chosen representatives of the classes of simple objects,
with the unit class and the dual class, satisfy the laws of a based ring:

* `TensorCat.finrank_hom_symm_of_split`: `dim Hom(A, B) = dim Hom(B, A)`;
* `TensorCat.finrank_hom_eq_sum_simpleClass`: the morphism formula
  `dim Hom(A, B) = ∑ a, dim Hom(A, a) * dim Hom(a, B)`;
* `TensorCat.SimpleClass.fusionCoeff_unit_left`, `fusionCoeff_unit_right`: the unit class is a
  unit, `N_{1b}^c = δ_{bc} = N_{b1}^c`;
* `TensorCat.SimpleClass.dual_dual_of_split`: passing to the dual class is an involution;
* `TensorCat.SimpleClass.fusionCoeff_frobenius_of_split`: `N_{a* c}^b = N_{ab}^c`;
* `TensorCat.SimpleClass.fusionCoeff_assoc_of_split`: associativity,
  `∑ u, N_{ab}^u N_{uc}^d = ∑ u, N_{bc}^u N_{au}^d`;
* `TensorCat.SimpleClass.isFusionSystem_of_split`: together they form a
  `FusionClosure.IsFusionSystem`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple Module

universe w v u

namespace TensorCat

section LocallyFinite

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [IsLocallyFinite k C] [IsSemisimple C]

include k in
/-- In a locally finite semisimple linear category whose simple objects have scalar
endomorphisms, the spaces of morphisms between two objects, in the two directions, have the
same dimension. -/
theorem finrank_hom_symm_of_split
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (A B : C) :
    finrank k (A ⟶ B) = finrank k (B ⟶ A) := by
  let := IsLocallyFinite.toAbelian k C
  obtain ⟨D⟩ := nonempty_decomposition_out k A
  obtain ⟨E⟩ := nonempty_decomposition_out k B
  exact D.finrank_hom_symm E SimpleClass.homOrthogonal_out
    (fun a => hsplit a.out inferInstance) SimpleClass.id_out_ne_zero

/-- The morphism formula in a locally finite semisimple linear category whose simple objects
have scalar endomorphisms and fall into finitely many classes: the dimension of `Hom(A, B)` is
the sum over the classes `a` of simple objects of `dim Hom(A, a) * dim Hom(a, B)`. -/
theorem finrank_hom_eq_sum_simpleClass [Fintype (SimpleClass C)]
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (A B : C) :
    finrank k (A ⟶ B)
      = ∑ a : SimpleClass C, finrank k (A ⟶ a.out) * finrank k (a.out ⟶ B) := by
  let := IsLocallyFinite.toAbelian k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨D⟩ := nonempty_decomposition_out k A
  exact D.finrank_hom_eq_sum_mul SimpleClass.homOrthogonal_out
    (fun a => hsplit a.out inferInstance) SimpleClass.id_out_ne_zero B

omit [IsSemisimple C] in
/-- The space of morphisms between the chosen representatives of two classes of simple
objects with scalar endomorphisms has dimension `1` if the classes are equal and `0`
otherwise. -/
theorem SimpleClass.finrank_hom_out [DecidableEq (SimpleClass C)]
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (a b : SimpleClass C) :
    finrank k (a.out ⟶ b.out) = if a = b then 1 else 0 := by
  let := IsLocallyFinite.toAbelian k C
  exact finrank_hom_family SimpleClass.homOrthogonal_out
    (fun a => hsplit a.out inferInstance) SimpleClass.id_out_ne_zero a b

end LocallyFinite

namespace SimpleClass

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

/-- The unit class is a left unit for the fusion multiplicities: `N_{1b}^c = δ_{bc}`. -/
theorem fusionCoeff_unit_left [DecidableEq (SimpleClass C)]
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (b c : SimpleClass C) :
    fusionCoeff k (unit k C).out b.out c.out = if b = c then 1 else 0 := by
  obtain ⟨e⟩ := nonempty_unit_out_iso k (C := C)
  rw [fusionCoeff, (Linear.homCongr k (Iso.refl c.out)
    (whiskerRightIso e b.out ≪≫ λ_ b.out)).finrank_eq, finrank_hom_out k hsplit]
  exact if_congr eq_comm rfl rfl

/-- The unit class is a right unit for the fusion multiplicities: `N_{b1}^c = δ_{bc}`. -/
theorem fusionCoeff_unit_right [DecidableEq (SimpleClass C)]
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (b c : SimpleClass C) :
    fusionCoeff k b.out (unit k C).out c.out = if b = c then 1 else 0 := by
  obtain ⟨e⟩ := nonempty_unit_out_iso k (C := C)
  rw [fusionCoeff, (Linear.homCongr k (Iso.refl c.out)
    (whiskerLeftIso b.out e ≪≫ ρ_ b.out)).finrank_eq, finrank_hom_out k hsplit]
  exact if_congr eq_comm rfl rfl

/-- The unit class occurs in the product of the classes `a` and `b` once if `b` is the dual
class of `a`, and not at all otherwise: `N_{ab}^1 = δ_{b, a*}`. -/
theorem fusionCoeff_unit_of_split [DecidableEq (SimpleClass C)]
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (a b : SimpleClass C) :
    fusionCoeff k a.out b.out (unit k C).out = if b = dual k a then 1 else 0 := by
  let := IsMultitensor.rigidCategory k C
  exact fusionCoeff_one_of_split k hsplit (unit k C) (nonempty_unit_out_iso k) (dual k)
    (fun a : SimpleClass C => ((a.out)ᘁ : C)) (fun a => nonempty_dual_out_iso k a _) a b

/-- In a fusion category whose simple objects have scalar endomorphisms, passing to the dual
class is an involution of the set of classes of simple objects. No braiding is assumed. -/
theorem dual_dual_of_split
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (a : SimpleClass C) :
    dual k (dual k a) = a := by
  classical
  let := IsMultitensor.rigidCategory k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨e⟩ := nonempty_unit_out_iso k (C := C)
  obtain ⟨e'⟩ := nonempty_dual_out_iso k (dual k a) ((dual k a).out)ᘁ
  have h1 := fusionCoeff_unit_of_split k hsplit a (dual k a)
  rw [if_pos rfl, fusionCoeff, finrank_hom_symm_of_split k hsplit,
    (Linear.homCongr k (Iso.refl (a.out ⊗ (dual k a).out)) e).finrank_eq,
    (tensorRightHomLinearEquiv (k := k) a.out (dual k a).out ((dual k a).out)ᘁ (𝟙_ C)).finrank_eq,
    (Linear.homCongr k (Iso.refl a.out) (λ_ (((dual k a).out)ᘁ : C) ≪≫ e'.symm)).finrank_eq,
    finrank_hom_out k hsplit] at h1
  by_contra hne
  rw [if_neg fun h => hne h.symm] at h1
  exact zero_ne_one h1

/-- Frobenius reciprocity for the fusion multiplicities of a fusion category whose simple
objects have scalar endomorphisms: `N_{a* c}^b = N_{ab}^c`. No braiding is assumed. -/
theorem fusionCoeff_frobenius_of_split
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (a b c : SimpleClass C) :
    fusionCoeff k (dual k a).out c.out b.out = fusionCoeff k a.out b.out c.out := by
  let := IsMultitensor.rigidCategory k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨e⟩ := nonempty_dual_out_iso k a (a.out)ᘁ
  rw [fusionCoeff, fusionCoeff,
    ← (tensorLeftHomLinearEquiv (k := k) c.out a.out (a.out)ᘁ b.out).finrank_eq,
    finrank_hom_symm_of_split k hsplit ((a.out)ᘁ ⊗ c.out) b.out]
  exact (Linear.homCongr k (Iso.refl b.out) (whiskerRightIso e c.out)).finrank_eq

/-- Associativity of the fusion multiplicities of a fusion category whose simple objects have
scalar endomorphisms: both sides count the occurrences of `d` in `a ⊗ b ⊗ c`. -/
theorem fusionCoeff_assoc_of_split [Fintype (SimpleClass C)]
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (a b c d : SimpleClass C) :
    ∑ u : SimpleClass C, fusionCoeff k a.out b.out u.out * fusionCoeff k u.out c.out d.out
      = ∑ u : SimpleClass C, fusionCoeff k b.out c.out u.out * fusionCoeff k a.out u.out d.out := by
  classical
  let := IsMultitensor.rigidCategory k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hH := finrank_hom_eq_sum_simpleClass k hsplit (C := C)
  have h1 := finrank_hom_tensor_eq_sum (fun a : SimpleClass C => a.out) hH
    (a.out ⊗ b.out) c.out d
  have h2 := finrank_hom_tensor_eq_sum (fun a : SimpleClass C => a.out) hH
    a.out (b.out ⊗ c.out) d
  have h3 : finrank k (d.out ⟶ (a.out ⊗ b.out) ⊗ c.out)
      = finrank k (d.out ⟶ a.out ⊗ b.out ⊗ c.out) :=
    (Linear.homCongr k (Iso.refl d.out) (α_ a.out b.out c.out)).finrank_eq
  simp only [finrank_hom_out k hsplit, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  simp only [fusionCoeff]
  rw [← h1, h3, h2, Finset.sum_eq_single a]
  · exact Finset.sum_congr rfl fun v _ => by rw [finrank_hom_out k hsplit, if_pos rfl, one_mul]
  · intro u _ hu
    exact Finset.sum_eq_zero fun v _ => by
      rw [finrank_hom_out k hsplit, if_neg hu, zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The fusion multiplicities of a fusion category whose simple objects have scalar
endomorphisms, with the unit class and the dual class, form a fusion system. -/
theorem isFusionSystem_of_split [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) :
    FusionClosure.IsFusionSystem
      (fun a b c : SimpleClass C => fusionCoeff k a.out b.out c.out) (unit k C) (dual k) where
  assoc a b c d := fusionCoeff_assoc_of_split k hsplit a b c d
  one_left b c := fusionCoeff_unit_left k hsplit b c
  one_right b c := fusionCoeff_unit_right k hsplit b c
  dual_one a b := fusionCoeff_unit_of_split k hsplit a b
  dual_dual a := dual_dual_of_split k hsplit a
  frobenius a b c := fusionCoeff_frobenius_of_split k hsplit a b c

end SimpleClass

end TensorCat
