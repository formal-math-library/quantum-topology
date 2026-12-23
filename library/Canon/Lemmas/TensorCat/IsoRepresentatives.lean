/-
Maximal sets of pairwise non-isomorphic objects, and two isomorphic but distinct vector spaces.
-/
import Canon.Lemmas.TensorCat.FusionCoeffValues
import Mathlib.Algebra.Module.TransferInstance

/-!
# Sets of representatives of isomorphism classes

* `TensorCat.maximal_pairwise_isEmpty_iso_iff`: a set of objects with a property `p` is maximal
  among the sets of such objects no two of which are isomorphic exactly when every object with
  the property `p` is isomorphic to one of its members.
* `TensorCat.twistedUnit k`: a vector space of dimension one over the field `k` that is
  isomorphic to the unit object of the category of finite-dimensional vector spaces and is not
  equal to it (`TensorCat.nonempty_twistedUnit_iso`, `TensorCat.twistedUnit_ne`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u

/-- A set `S` of objects with the property `p`, no two distinct members of which are
isomorphic, is maximal among such sets if and only if every object with the property `p` is
isomorphic to a member of `S`. -/
theorem maximal_pairwise_isEmpty_iso_iff {C : Type u} [Category.{v} C] (p : C → Prop)
    (S : Set C) :
    Maximal (fun S : Set C => (∀ P ∈ S, p P) ∧ S.Pairwise fun P Q => IsEmpty (P ≅ Q)) S ↔
      (∀ P ∈ S, p P) ∧ (∀ P ∈ S, ∀ Q ∈ S, Nonempty (P ≅ Q) → P = Q) ∧
        ∀ X : C, p X → ∃ P ∈ S, Nonempty (X ≅ P) := by
  constructor
  · rintro ⟨⟨hp, hpair⟩, hmax⟩
    refine ⟨hp, fun P hP Q hQ hPQ => ?_, fun X hX => ?_⟩
    · by_contra hne
      exact (hpair hP hQ hne).false hPQ.some
    · by_contra hcon
      have hcon' : ∀ P ∈ S, IsEmpty (X ≅ P) := fun P hP => ⟨fun e => hcon ⟨P, hP, ⟨e⟩⟩⟩
      have hS' : (∀ P ∈ insert X S, p P) ∧
          (insert X S).Pairwise fun P Q => IsEmpty (P ≅ Q) := by
        refine ⟨fun P hP => ?_, ?_⟩
        · rcases hP with rfl | hP
          · exact hX
          · exact hp P hP
        · intro P hP Q hQ hne
          rcases hP with rfl | hP <;> rcases hQ with rfl | hQ
          · exact absurd rfl hne
          · exact hcon' Q hQ
          · exact ⟨fun e => (hcon' P hP).false e.symm⟩
          · exact hpair hP hQ hne
      have hXS : X ∈ S := hmax hS' (Set.subset_insert X S) (Set.mem_insert X S)
      exact (hcon' X hXS).false (Iso.refl X)
  · rintro ⟨hp, hinj, hcov⟩
    refine ⟨⟨hp, fun P hP Q hQ hne => ⟨fun e => hne (hinj P hP Q hQ ⟨e⟩)⟩⟩, ?_⟩
    rintro S' ⟨hp', hpair'⟩ hSS' X hX
    obtain ⟨P, hP, ⟨e⟩⟩ := hcov X (hp' X hX)
    by_cases hXP : X = P
    · exact hXP ▸ hP
    · exact ((hpair' hX (hSS' hP) hXP).false e).elim

section Vec

variable (k : Type u) [Field k]

/-- A copy of the field `k`, to carry the vector space structure transported along the
translation `x ↦ x + 1`. -/
def TwistedField : Type u := k

/-- The additive group structure of the copy `TwistedField k` of `k`, transported along the
translation `x ↦ x + 1`. -/
noncomputable instance : AddCommGroup (TwistedField k) :=
  (Equiv.addRight (1 : k)).addCommGroup

/-- The vector space structure of the copy `TwistedField k` of `k`, transported along the
translation `x ↦ x + 1`. -/
noncomputable instance : Module k (TwistedField k) :=
  (Equiv.addRight (1 : k)).module k

/-- The translation `x ↦ x + 1` as a linear isomorphism from the copy of `k` onto `k`. -/
noncomputable def twistedEquiv : TwistedField k ≃ₗ[k] k :=
  (Equiv.addRight (1 : k)).linearEquiv k

/-- The vector space `TwistedField k` is finite-dimensional over `k`. -/
instance : Module.Finite k (TwistedField k) :=
  Module.Finite.equiv (twistedEquiv k).symm

/-- The field `k` as a vector space over itself with the structure transported along the
translation `x ↦ x + 1`, so that its zero vector is `-1`: a vector space of dimension one
whose underlying set is `k` and whose structure is not that of `k`. -/
noncomputable def twistedUnit : FGModuleCat.{u} k :=
  FGModuleCat.of k (TwistedField k)

/-- The zero vector of `twistedUnit k` is the element `-1` of `k`. -/
theorem twistedUnit_zero : (show k from (0 : twistedUnit k)) = -1 := by
  show (Equiv.addRight (1 : k)).symm 0 = -1
  simp

/-- The vector space `twistedUnit k` is isomorphic to the unit object `k`. -/
theorem nonempty_twistedUnit_iso : Nonempty (twistedUnit k ≅ 𝟙_ (FGModuleCat.{u} k)) :=
  ⟨(twistedEquiv k).toFGModuleCatIso⟩

/-- The vector space `twistedUnit k` is not the unit object `k`: their zero vectors differ. -/
theorem twistedUnit_ne : twistedUnit k ≠ 𝟙_ (FGModuleCat.{u} k) := by
  intro h
  have key : ∀ X : FGModuleCat.{u} k, X = 𝟙_ (FGModuleCat.{u} k) →
      ∀ e : (X : Type u) = k, cast e (0 : X) = (0 : k) := by
    rintro X rfl e
    rfl
  have h0 : (show k from (0 : twistedUnit k)) = 0 := key (twistedUnit k) h rfl
  have h1 : (-1 : k) = 0 := (twistedUnit_zero k).symm.trans h0
  exact one_ne_zero (neg_eq_zero.1 h1)

/-- The vector space `twistedUnit k` is a simple object. -/
theorem simple_twistedUnit : Simple (twistedUnit k) :=
  have := fgModuleCat_simple_unit k
  Simple.of_iso (nonempty_twistedUnit_iso k).some

end Vec

end TensorCat
