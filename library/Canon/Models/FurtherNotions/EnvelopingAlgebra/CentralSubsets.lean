import Canon.Models.FurtherNotions.EnvelopingAlgebra.OrderedEndofunctors
import Canon.Models.FurtherNotions.InfinityCat.PowerSets.Module
import Mathlib.GroupTheory.Submonoid.Center

/-!
# Central subsets of a monoid

The pairs `(a, b)` of elements of a monoid `M` act on `M` by `x ↦ a * x * b`, and so the sets of
pairs act on the subsets of `M`.  The maps that preserve unions and commute with this action are the
multiplications with the central subsets, those `Z` with `S * Z = Z * S` for all `S`.

## Main definitions

* `FurtherNotions.OrderedEndofunctors.centralOrderIso`, `FurtherNotions.OrderedEndofunctors.centralNerveIso`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat OrderedAction MonoidBar
open scoped Pointwise

noncomputable section

namespace FurtherNotions.OrderedEndofunctors

attribute [local instance] MulAction.prodOfSMulCommClass

variable {M : Type} [Monoid M]

/-- Sets of pairs multiply from the two sides. -/
theorem mem_smul_iff {T : Set (M × Mᵐᵒᵖ)} {S : Set M} {m : M} :
    m ∈ T • S ↔ ∃ t ∈ T, ∃ s ∈ S, t.1 * (s * t.2.unop) = m :=
  Iff.rfl

/-- The multiplication with a central set is linear over the sets of pairs. -/
def mulCentral (Z : {Z : Set M // Z ∈ Submonoid.center (Set M)}) :
    Endomorphism (Set (M × Mᵐᵒᵖ)) (Set M) :=
  ⟨fun S => S * Z.1, fun s a ha => by
    rw [isLUB_iff_sSup_eq] at ha ⊢
    subst ha
    ext m
    simp only [Set.sSup_eq_sUnion, Set.mem_sUnion, Set.mem_image, Set.mem_mul]
    constructor
    · rintro ⟨_, ⟨S, hS, rfl⟩, x, hx, z, hz, rfl⟩
      exact ⟨x, ⟨S, hS, hx⟩, z, hz, rfl⟩
    · rintro ⟨x, ⟨S, hS, hx⟩, z, hz, rfl⟩
      exact ⟨_, ⟨S, hS, rfl⟩, x, hx, z, hz, rfl⟩, fun T S => by
    have h (n : M) : {n} * Z.1 = Z.1 * {n} := Submonoid.mem_center_iff.1 Z.2 {n}
    ext m
    constructor
    · rintro ⟨_, ⟨t, ht, s, hs, rfl⟩, z, hz, rfl⟩
      obtain ⟨z', hz', _, rfl, h'⟩ := (h t.2.unop).le ⟨_, rfl, z, hz, rfl⟩
      refine ⟨t, ht, s * z', ⟨s, hs, z', hz', rfl⟩, ?_⟩
      change t.1 * (s * z' * t.2.unop) = t.1 * (s * t.2.unop) * z
      rw [mul_assoc s, show z' * t.2.unop = t.2.unop * z from h', mul_assoc, mul_assoc]
    · rintro ⟨t, ht, _, ⟨s, hs, z, hz, rfl⟩, rfl⟩
      obtain ⟨_, rfl, z', hz', h'⟩ := (h t.2.unop).ge ⟨z, hz, _, rfl, rfl⟩
      refine ⟨_, ⟨t, ht, s, hs, rfl⟩, z', hz', ?_⟩
      change t.1 * (s * t.2.unop) * z' = t.1 * (s * z * t.2.unop)
      rw [mul_assoc s, show z * t.2.unop = t.2.unop * z' from h'.symm, mul_assoc, mul_assoc]⟩

/-- The linear maps are the multiplications with central sets. -/
theorem apply_eq (f : Endomorphism (Set (M × Mᵐᵒᵖ)) (Set M)) (S : Set M) :
    f.1 S = S * f.1 1 ∧ f.1 S = f.1 1 * S := by
  have h₁ : (S ×ˢ {1} : Set (M × Mᵐᵒᵖ)) • (1 : Set M) = S := by
    ext m
    rw [mem_smul_iff]
    constructor
    · rintro ⟨t, ⟨ht, ht'⟩, _, rfl, rfl⟩
      rw [Set.mem_singleton_iff.1 ht']
      simpa using ht
    · exact fun h => ⟨(m, 1), ⟨h, rfl⟩, 1, rfl, by simp⟩
  have h₂ : ({1} ×ˢ (MulOpposite.unop ⁻¹' S) : Set (M × Mᵐᵒᵖ)) • (1 : Set M) = S := by
    ext m
    rw [mem_smul_iff]
    constructor
    · rintro ⟨t, ⟨ht, ht'⟩, _, rfl, rfl⟩
      rw [Set.mem_singleton_iff.1 ht]
      simpa using ht'
    · exact fun h => ⟨(1, MulOpposite.op m), ⟨rfl, h⟩, 1, rfl, by simp⟩
  constructor
  · refine (congrArg f.1 h₁.symm).trans ((f.2.2 _ _).trans ?_)
    ext m
    rw [mem_smul_iff, Set.mem_mul]
    constructor
    · rintro ⟨t, ⟨ht, ht'⟩, z, hz, rfl⟩
      exact ⟨t.1, ht, z, hz, by rw [Set.mem_singleton_iff.1 ht']; simp⟩
    · rintro ⟨s, hs, z, hz, rfl⟩
      exact ⟨(s, 1), ⟨hs, rfl⟩, z, hz, by simp⟩
  · refine (congrArg f.1 h₂.symm).trans ((f.2.2 _ _).trans ?_)
    ext m
    rw [mem_smul_iff, Set.mem_mul]
    constructor
    · rintro ⟨t, ⟨ht, ht'⟩, z, hz, rfl⟩
      exact ⟨z, hz, t.2.unop, ht', by rw [Set.mem_singleton_iff.1 ht]; simp⟩
    · rintro ⟨z, hz, s, hs, rfl⟩
      exact ⟨(1, MulOpposite.op s), ⟨rfl, hs⟩, z, hz, by simp⟩

variable (M) in
/-- **The linear endomorphisms of the subsets of a monoid** are its central subsets. -/
def centralOrderIso : Endomorphism (Set (M × Mᵐᵒᵖ)) (Set M) ≃o
    {Z : Set M // Z ∈ Submonoid.center (Set M)} where
  toFun f := ⟨f.1 1, Submonoid.mem_center_iff.2 fun S =>
    (apply_eq f S).1.symm.trans (apply_eq f S).2⟩
  invFun := mulCentral
  left_inv f := Subtype.ext (funext fun S => (apply_eq f S).1.symm)
  right_inv Z := Subtype.ext (one_mul Z.1)
  map_rel_iff' {f g} := ⟨fun h S => by
    rw [(apply_eq f S).1, (apply_eq g S).1]
    exact Set.mul_subset_mul_left h, fun h => h 1⟩

variable (M) in
/-- The infinity-category of the linear endomorphisms. -/
def centralNerveIso : nerve (Endomorphism (Set (M × Mᵐᵒᵖ)) (Set M)) ≅
    nerve {Z : Set M // Z ∈ Submonoid.center (Set M)} where
  hom := nerveMap (centralOrderIso M).monotone.functor
  inv := nerveMap (centralOrderIso M).symm.monotone.functor
  hom_inv_id := nerve_hom_ext_of_isThin fun _ =>
    ComposableArrows.ext₀ ((centralOrderIso M).symm_apply_apply _)
  inv_hom_id := nerve_hom_ext_of_isThin fun _ =>
    ComposableArrows.ext₀ ((centralOrderIso M).apply_symm_apply _)

end FurtherNotions.OrderedEndofunctors
