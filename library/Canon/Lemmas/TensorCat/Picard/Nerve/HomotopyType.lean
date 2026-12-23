/-
The nerve of a 2-subgroup of the Brauer–Picard 2-group is a connected homotopy 3-type.
-/
import Canon.Lemmas.TensorCat.Picard.Nerve.Homotopy
import Canon.Lemmas.TensorCat.Picard.Nerve.Kan
import Canon.Lemmas.TensorCat.Picard.PresentationExists

/-!
# The homotopy type of a 2-subgroup of the Brauer–Picard 2-group

Categorical 2-groups are the same as connected homotopy 3-types.  The nerve of a 2-subgroup of the
Brauer–Picard 2-group is its classifying space.

## Main result

* `TensorCat.BimodClass.exists_homotopyGroups`: the nerve and its homotopy groups.
-/

open CategoryTheory MonoidalCategory Simplicial
open scoped Topology

namespace TensorCat.BimodClass

universe w t

/-- **A 2-subgroup of the Brauer–Picard 2-group is a categorical 2-group.**  Its nerve is a
connected Kan complex.  The fundamental group consists of the classes of objects, with the product
of the 2-subgroup, the second homotopy group of the classes of automorphisms of the unit, the third
is that of the units of the field, and the higher ones are trivial. -/
theorem exists_homotopyGroups {k : Type w} [Field k] [IsAlgClosed k]
    {C : FinTensorCat.{w, w, w + 1} k} [Simple (𝟙_ C.carrier)]
    (S : BimodClass.{w, w, w + 1, t} k C) :
    SSet.KanComplex S.sSet ∧
      (∀ v v' : S.sSet _⦋0⦌, ∃ e : S.sSet _⦋1⦌, S.sSet.δ 1 e = v ∧ S.sSet.δ 0 e = v') ∧
      ∃ (P : Type t) (_ : Category.{w + 2} P) (_ : MonoidalCategory P),
        Nonempty (S.GroupPresentation P) ∧
          ∀ v : S.sSet _⦋0⦌, let π n := π_ n (SSet.toTop.obj S.sSet) (SSet.realizationPoint v)
            (∃ φ : Skeleton P ≃ π 1, ∀ a b, φ (a * b) = φ a * φ b) ∧
            Nonempty (π 2 ≃* Aut (𝟙_ P)) ∧ Nonempty (π 3 ≃* kˣ) ∧
            ∀ n, 4 ≤ n → Subsingleton (π n) := by
  obtain ⟨P, _, _, ⟨pres⟩, -⟩ := S.exists_groupPresentation
  have := pres.isCategoricalGroup
  have := kanComplex_sSet pres
  exact ⟨this, exists_δ_eq pres, P, _, _, ⟨pres⟩, fun v => ⟨exists_pi_one_equiv v pres,
    nonempty_pi_two_mulEquiv v pres, nonempty_pi_three_mulEquiv v,
    fun _ => subsingleton_pi_of_four_le v⟩⟩

end TensorCat.BimodClass
