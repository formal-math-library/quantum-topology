import Canon.ClassicalLanglands.BunStack
import Mathlib.RingTheory.FiniteType

/-!
# Classes of bundles

Two bundles on `X` are of one class if a chain of families over affine domains joins them. For a
curve over an algebraically closed field these are the connected components of the stack of bundles.

## Main definitions

* `ClassicalLanglands.BunPoint.Joined`: two bundles are members of one family over an affine domain.
* `ClassicalLanglands.BunPoint.SameClass`: two bundles are of one class.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace ClassicalLanglands.BunPoint

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {E E' E'' : BunPoint X G}

/-- Two bundles on `X` are *joined* if they are members of one family over a domain of finite
type. -/
def Joined (E E' : BunPoint X G) : Prop :=
  Function.Bijective (algebraMap k E.algebra) ∧ Function.Bijective (algebraMap k E'.algebra) ∧
    ∃ A : BunPoint X G, IsDomain A.algebra ∧ Algebra.FiniteType k A.algebra ∧
      Nonempty (A ⟶ E) ∧ Nonempty (A ⟶ E')

/-- Two bundles on `X` are *of one class* if they are joined by a chain of families over domains of
finite type. -/
def SameClass : BunPoint X G → BunPoint X G → Prop :=
  Relation.EqvGen Joined

theorem Joined.symm (h : Joined E E') : Joined E' E :=
  let ⟨h₁, h₂, A, h₃, h₄, m, m'⟩ := h
  ⟨h₂, h₁, A, h₃, h₄, m', m⟩

/-- Isomorphic bundles are joined. -/
theorem joined_of_hom (h : Function.Bijective (algebraMap k E.algebra))
    (h' : Function.Bijective (algebraMap k E'.algebra)) (m : E ⟶ E') : Joined E E' :=
  ⟨h, h', E, (MulEquiv.isDomain_iff (RingEquiv.ofBijective _ h).toMulEquiv).1 inferInstance,
    .of_surjective (Algebra.ofId k E.algebra) h.2, ⟨𝟙 E⟩, ⟨m⟩⟩

theorem Joined.sameClass (h : Joined E E') : SameClass E E' :=
  .rel _ _ h

theorem SameClass.refl (E : BunPoint X G) : SameClass E E :=
  Relation.EqvGen.refl E

theorem SameClass.symm (h : SameClass E E') : SameClass E' E :=
  Relation.EqvGen.symm _ _ h

theorem SameClass.trans (h : SameClass E E') (h' : SameClass E' E'') : SameClass E E'' :=
  Relation.EqvGen.trans _ _ _ h h'

/-- A property that passes from each bundle to the bundles joined with it holds for a whole
class. -/
theorem SameClass.imp {P : BunPoint X G → Prop} (hP : ∀ {E E'}, Joined E E' → P E → P E')
    (h : SameClass E E') : P E → P E' := by
  suffices P E ↔ P E' from this.1
  induction h with
  | rel _ _ h => exact ⟨hP h, hP h.symm⟩
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

end ClassicalLanglands.BunPoint
