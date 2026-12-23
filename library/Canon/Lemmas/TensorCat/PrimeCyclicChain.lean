/-
Chains of extensions by cyclic groups of prime order.
-/
import Canon.TensorCat.Nilpotent
import Canon.Lemmas.TensorCat.GradingCoarsen
import Canon.Lemmas.TensorCat.GradingTransport
import Canon.Lemmas.TensorCat.NilpotentExtension
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic

/-!
# Cyclic nilpotency with groups of prime order

A cyclically nilpotent category is reached from the vector spaces by a chain of faithful
extensions by cyclic groups. In a fusion category these groups are finite, and they can be
taken of prime order: a faithful grading by a finite cyclic group `G` with a quotient `Q` of
prime order is a faithful grading by `Q` of a category that is faithfully graded by the
kernel, a smaller cyclic group, with the same component of degree `1`. Without finiteness
this fails: the vector spaces graded by an infinite cyclic group are cyclically nilpotent and
are not reached by groups of prime order.

* `TensorCat.IsPrimeCyclicallyNilpotent k C`: `C` is reached from the vector spaces by a
  chain of faithful extensions by groups of prime order.
* `TensorCat.isCyclicallyNilpotent_iff_isPrimeCyclicallyNilpotent`: for a fusion category
  this is the same as being cyclically nilpotent.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe x w v u

/-- A finite cyclic group with more than one element maps onto a group of prime order. -/
theorem exists_surjective_zmod_prime {G : Type*} [Group G] [Finite G] [hG : IsCyclic G]
    (h : Nat.card G ≠ 1) :
    ∃ (p : ℕ) (_ : p.Prime) (π : G →* Multiplicative (ZMod p)), Function.Surjective π := by
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h
  refine ⟨p, hp, (AddMonoidHom.toMultiplicative
    (ZMod.castHom hpn (ZMod p)).toAddMonoidHom).comp (zmodCyclicMulEquiv hG).symm.toMonoidHom,
    ?_⟩
  exact (ZMod.castHom_surjective hpn).comp (zmodCyclicMulEquiv hG).symm.surjective

/-- The kernel of a homomorphism from a finite group with more than one element onto a group
with a prime number of elements is smaller than the group. -/
theorem card_ker_lt_of_surjective {G Q : Type*} [Group G] [Finite G] [Group Q]
    (π : G →* Q) (hπ : Function.Surjective π) (hQ : (Nat.card Q).Prime) :
    Nat.card π.ker < Nat.card G := by
  have h1 : Nat.card π.ker * Nat.card Q = Nat.card G := by
    have h := Subgroup.card_mul_index π.ker
    rwa [Subgroup.index_ker, MonoidHom.range_eq_top.2 hπ, Subgroup.card_top] at h
  have h2 : 0 < Nat.card π.ker := Nat.card_pos
  calc Nat.card π.ker = Nat.card π.ker * 1 := (mul_one _).symm
    _ < Nat.card π.ker * Nat.card Q := Nat.mul_lt_mul_of_pos_left hQ.one_lt h2
    _ = Nat.card G := h1

/-- A `k`-linear monoidal category is reached from the vector spaces by a chain of faithful
extensions by groups of prime order: either it is tensor equivalent to the vector spaces, or
it has a faithful grading by a finite group with a prime number of elements whose component
of degree `1` is tensor equivalent to a category reached in this way. -/
inductive IsPrimeCyclicallyNilpotent (k : Type w) [Field k] :
    ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C], Prop
  | vec (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      (h : IsTensorEquivalent k C (FGModuleCat.{w} k)) : IsPrimeCyclicallyNilpotent k C
  | extension (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
      [MonoidalCategory C]
      (D : Type u) [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
      (G : Type) [Group G] [Finite G] (hG : (Nat.card G).Prime) (γ : Grading G C)
      (hγ : γ.IsFaithful) (hD : IsTensorEquivalent k D (γ.component 1).FullSubcategory)
      (h : IsPrimeCyclicallyNilpotent k D) : IsPrimeCyclicallyNilpotent k C

section

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {C' : Type u} [Category.{v} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']

/-- A chain of extensions by groups of prime order is a chain of extensions by cyclic groups:
a group with a prime number of elements is cyclic. -/
theorem IsPrimeCyclicallyNilpotent.isCyclicallyNilpotent
    (h : IsPrimeCyclicallyNilpotent k C) : IsCyclicallyNilpotent k C := by
  induction h with
  | vec C h => exact IsCyclicallyNilpotent.vec C h
  | extension C D G hG γ hγ hD _ ih =>
    have : Fact (Nat.card G).Prime := ⟨hG⟩
    have : IsCyclic G := isCyclic_of_prime_card (p := Nat.card G) rfl
    exact IsCyclicallyNilpotent.of_grading γ hγ hD ih

/-- Being reached by a chain of extensions by groups of prime order is invariant under tensor
equivalence. -/
theorem IsPrimeCyclicallyNilpotent.of_isTensorEquivalent
    (h : IsPrimeCyclicallyNilpotent k C) (e : IsTensorEquivalent k C C') :
    IsPrimeCyclicallyNilpotent k C' := by
  cases h with
  | vec _ h => exact IsPrimeCyclicallyNilpotent.vec C' (e.symm.trans_vec h)
  | extension _ D G hG γ hγ hD h =>
    obtain ⟨F, hM, hF, hE⟩ := e
    have := hF.additive
    have := hF.linear
    exact IsPrimeCyclicallyNilpotent.extension C' D G hG (γ.map F)
      ((γ.map_isFaithful_iff F).2 hγ)
      (hD.trans_left (γ.isTensorEquivalent_component_one_map F)) h

/-- For a grading by a group with one element, the category is tensor equivalent to the
component of degree `1`. -/
theorem Grading.isTensorEquivalent_component_one_of_subsingleton {G : Type*} [Group G]
    [Subsingleton G] (γ : Grading G C) :
    IsTensorEquivalent k (γ.component 1).FullSubcategory C := by
  refine IsTensorEquivalent.symm ?_
  have hall : ∀ X : C, γ.component 1 X := fun X => by
    obtain ⟨n, g, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
    refine γ.of_iso e.symm (γ.biproduct_mem 1 b hb fun i => ?_)
    rw [Subsingleton.elim 1 (g i)]
    exact hY i
  exact SubcategoryLift.isTensorEquivalent (γ.component 1) (𝟭 C) hall
    (fun Y _ => ⟨Y, ⟨Iso.refl _⟩⟩)

/-- A category with additive tensor product and a faithful grading by a finite cyclic group
whose component of degree `1` is reached from the vector spaces by a chain of extensions by
groups of prime order is itself reached by such a chain: by induction on the number of
elements of the group, through a quotient of prime order and its kernel. -/
theorem isPrimeCyclicallyNilpotent_of_grading_of_card (n : ℕ) :
    ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [MonoidalPreadditive C]
      (D : Type u) [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
      (G : Type x) [Group G] [Finite G] [IsCyclic G] (γ : Grading G C),
      Nat.card G = n → γ.IsFaithful →
      IsTensorEquivalent k D (γ.component 1).FullSubcategory →
      IsPrimeCyclicallyNilpotent k D → IsPrimeCyclicallyNilpotent k C := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro C _ _ _ _ _ D _ _ _ _ G _ _ _ γ hn hγ hD h
    classical
    have := Fintype.ofFinite G
    by_cases h1 : Nat.card G = 1
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 h1).1
      exact (h.of_isTensorEquivalent hD).of_isTensorEquivalent
        γ.isTensorEquivalent_component_one_of_subsingleton
    · obtain ⟨p, hp, π, hπ⟩ := exists_surjective_zmod_prime h1
      have : NeZero p := ⟨hp.ne_zero⟩
      have hQ : (Nat.card (Multiplicative (ZMod p))).Prime := by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
        exact hp
      have hlt : Nat.card π.ker < n := hn ▸ card_ker_lt_of_surjective π hπ hQ
      exact IsPrimeCyclicallyNilpotent.extension C
        ((γ.coarsen π).component 1).FullSubcategory (Multiplicative (ZMod p)) hQ
        (γ.coarsen π) (γ.coarsen_isFaithful π hγ hπ) (IsTensorEquivalent.refl k _)
        (ih (Nat.card π.ker) hlt ((γ.coarsen π).component 1).FullSubcategory D π.ker
          (γ.kernelGrading π) rfl (γ.kernelGrading_isFaithful π hγ)
          (hD.trans_left (γ.isTensorEquivalent_component_one_kernelGrading π)) h)

/-- The induction behind `IsCyclicallyNilpotent.isPrimeCyclicallyNilpotent`: the additivity of
the tensor product and the finiteness of orthogonal families are asked for after the induction,
since they pass from a category to the component of degree `1` of a grading and along tensor
equivalences. The second makes the groups of the chain finite. -/
theorem isPrimeCyclicallyNilpotent_of_isCyclicallyNilpotent_aux
    (h : IsCyclicallyNilpotent k C) :
    ∀ [MonoidalPreadditive C], HasFiniteOrthogonalFamilies C →
      IsPrimeCyclicallyNilpotent k C := by
  induction h with
  | vec C h =>
    intro _ _
    exact IsPrimeCyclicallyNilpotent.vec C h
  | extension C D G γ hγ hD _ ih =>
    intro _ hC
    have : Finite G := γ.finite_of_hasFiniteOrthogonalFamilies hγ hC
    obtain ⟨F, hM, hF, hE⟩ := hD
    have := hF.additive
    have := hF.2.2.1
    have hDadd : MonoidalPreadditive D := monoidalPreadditive_of_faithful F
    exact isPrimeCyclicallyNilpotent_of_grading_of_card (Nat.card G) C D G γ rfl hγ
      ⟨F, hM, hF, hE⟩ (ih (hC.of_fullyFaithful (F ⋙ (γ.component 1).ι)))

/-- In a cyclically nilpotent fusion category the cyclic groups of the chain, which are
finite, can be taken of prime order. -/
theorem IsCyclicallyNilpotent.isPrimeCyclicallyNilpotent [IsFusion k C]
    (h : IsCyclicallyNilpotent k C) : IsPrimeCyclicallyNilpotent k C :=
  haveI : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  isPrimeCyclicallyNilpotent_of_isCyclicallyNilpotent_aux h
    (hasFiniteOrthogonalFamilies_of_isFusion k)

/-- For a fusion category, being cyclically nilpotent is the same as being reached from the
vector spaces by a chain of extensions by groups of prime order. -/
theorem isCyclicallyNilpotent_iff_isPrimeCyclicallyNilpotent [IsFusion k C] :
    IsCyclicallyNilpotent k C ↔ IsPrimeCyclicallyNilpotent k C :=
  ⟨fun h => h.isPrimeCyclicallyNilpotent, fun h => h.isCyclicallyNilpotent⟩

end

end TensorCat
