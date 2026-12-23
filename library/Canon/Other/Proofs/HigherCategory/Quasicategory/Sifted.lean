import Canon.Other.Proofs.HigherCategory.SimplicialSpace.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian

/-!
# Cofinal maps and sifted simplicial sets

A map is a right fibration when it lifts against the horns of positive index. A map `p : S ⟶ T`
is cofinal when restriction along `p` of the sections of every right fibration over `T` is a
homotopy equivalence, and a simplicial set is sifted when it is nonempty with cofinal diagonal.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

universe u

namespace SSet

variable {S S' T X : SSet.{u}}

/-- A right fibration lifts against every horn `Λ[n, i] ⟶ Δ[n]` of positive index `i`, the outer
one `i = n` included.

-/
def IsRightFibration_o (q : X ⟶ T) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 2)), 0 < i → HasLiftingProperty Λ[n + 1, i].ι q

/-- The vertex of the simplicial set of maps given by a map. -/
noncomputable def homVertex_o (p : S ⟶ T) : ((ihom S).obj T) _⦋0⦌ :=
  yonedaEquiv (curry (fst S Δ[0] ≫ p))

lemma pre_app_homVertex (i : S' ⟶ S) (p : S ⟶ T) :
    ((MonoidalClosed.pre i).app T).app _ (homVertex_o p) = homVertex_o (i ≫ p) := by
  rw [homVertex_o, ← yonedaEquiv_comp, curry_pre_app, whiskerRight_fst_assoc]
  rfl

/-- The simplicial set `Map_T(S, X)` of maps over `T`: the fibre of `X^S ⟶ T^S` over `p`.

-/
noncomputable def sectionSpace_o (p : S ⟶ T) (q : X ⟶ T) : ((ihom S).obj X).Subcomplex where
  obj m := {s | ((ihom S).map q).app m s = (const (homVertex_o p)).app m s}
  map a s hs := by
    change _ = _
    rw [NatTrans.naturality_apply, hs, ← NatTrans.naturality_apply]

/-- Restriction of maps over `T` along a map of their sources. -/
noncomputable def sectionSpace_o.restrict (i : S' ⟶ S) (p : S ⟶ T) (q : X ⟶ T) :
    (sectionSpace_o p q : SSet.{u}) ⟶ (sectionSpace_o (i ≫ p) q : SSet.{u}) :=
  Subfunctor.lift ((sectionSpace_o p q).ι ≫ (MonoidalClosed.pre i).app X) (by
    rintro m - ⟨⟨s, hs⟩, rfl⟩
    change ((MonoidalClosed.pre i).app X ≫ (ihom S').map q).app m s = _
    rw [← (MonoidalClosed.pre i).naturality q, NatTrans.comp_app_apply, hs,
      ← NatTrans.comp_app_apply, const_comp, pre_app_homVertex]
    rfl)

/-- A map `p : S ⟶ T` is cofinal if, for every right fibration `X ⟶ T`, restriction along `p`
from sections over `T` to sections over `S` is a homotopy equivalence.


-/
def IsCofinal (p : S ⟶ T) : Prop :=
  ∀ ⦃X : SSet.{u}⦄ (q : X ⟶ T), IsRightFibration_o q →
    Canon.IsWeakEquivalence (sectionSpace_o.restrict p (𝟙 T) q)

/-- A simplicial set is sifted if it is nonempty and its diagonal is cofinal.

-/
def IsSifted_o (K : SSet.{u}) : Prop :=
  Nonempty (K _⦋0⦌) ∧ IsCofinal (lift (𝟙 K) (𝟙 K))

end SSet
