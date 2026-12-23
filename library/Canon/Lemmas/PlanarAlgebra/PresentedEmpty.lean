/-
Algebras given by generators and relations when there is no relation.
-/
import Canon.PlanarAlgebra.Presented

/-!
# Generators without relations

Without relations the quotient maps onto the algebras given by generators and relations are
injective, so that over a ground ring that is not zero none of these algebras is zero.
-/

universe u w

namespace PlanarAlgebraB

namespace Presented

variable {L : ℕ → Type u} (K : Type w) [CommRing K]

/-- Without relations nothing is identified: the quotient map is injective. -/
theorem mk_injective_of_eq_empty {R : Set (Σ j : ℕ, MonoidAlgebra K (TangleB L false j j))}
    (h : R = ∅) (k : ℕ) : Function.Injective (mk K R k) := by
  subst h
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  rw [mk_eq_zero_iff] at hx
  have e : {y | ∃ (j : ℕ) (r : MonoidAlgebra K (TangleB L false j j)) (A : AnnularTangle L j k),
      (⟨j, r⟩ : Σ j : ℕ, MonoidAlgebra K (TangleB L false j j)) ∈
        (∅ : Set (Σ j : ℕ, MonoidAlgebra K (TangleB L false j j))) ∧
        y = MonoidAlgebra.mapDomain A.act r} = ∅ :=
    Set.eq_empty_of_forall_notMem fun y ⟨_, _, _, h, _⟩ => h
  unfold relationSpan at hx
  rw [e, Submodule.span_empty] at hx
  exact hx

/-- Without relations, and over a ground ring that is not zero, no level is the zero algebra. -/
theorem not_subsingleton_of_eq_empty [Nontrivial K]
    {R : Set (Σ j : ℕ, MonoidAlgebra K (TangleB L false j j))} (h : R = ∅) (k : ℕ) :
    ¬ Subsingleton (Presented K R k) := fun hs =>
  one_ne_zero (mk_injective_of_eq_empty K h k
    (hs.elim (mk K R k 1) (mk K R k 0)))

end Presented

end PlanarAlgebraB
