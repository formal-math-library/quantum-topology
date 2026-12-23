/-
The base point of a space that is built from cells is cofibred.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.CellQuotient
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Comparison
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Realization

/-!
# The base point of a space that is built from cells

The base point of a compact Hausdorff space that is built from finitely many compact cells, attached
along cofibred boundaries, is cofibred.

## Main results

* `StatementNotions.KhovanovFlow.IsCellular.cofibred_pt`: the base point is cofibred.
* `StatementNotions.KhovanovFlow.cofibred_pt_realization`: the same for the realisation of a framed
  flow category.
-/

universe v u

open CategoryTheory Set Topology

namespace StatementNotions.KhovanovFlow

/-- The base point of a space that is built from finitely many compact cells, attached along
cofibred boundaries, is cofibred. -/
theorem IsCellular.cofibred_pt {ι : Type*} [Finite ι] {K : ι → Type*} [∀ x, TopologicalSpace (K x)]
    [∀ x, CompactSpace (K x)] [∀ x, T2Space (K x)] {g : ι → ℕ} {B : ∀ x, Set (K x)}
    {X : PointedTopCat.{u}} [T2Space X.right] {q : ∀ x, K x → X.right}
    (hX : IsCellular g B X.pt q) (hB : ∀ x, Cofibred (B x)) : Cofibred ({X.pt} : Set X.right) := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ (s : Finset ι) (S : Set ι) (_ : S = s) (_ : ∀ y ∈ S, ∀ z, g z < g y → z ∈ S),
      Cofibred ({(partSpace X q S).pt} : Set (partSpace X q S).right) := by
    intro s
    induction s using Finset.induction_on_max_value g with
    | empty =>
      intro S hSs _
      obtain rfl : S = ∅ := by rw [hSs, Finset.coe_empty]
      have h2 := subsingleton_partSpace X q
      convert cofibred_univ
      exact eq_univ_of_forall fun y => Subsingleton.elim y _
    | insert x s hx hmax ih =>
      intro S hSs hS
      obtain rfl : S = insert x (s : Set ι) := by rw [hSs, Finset.coe_insert]
      have hs1 : ∀ y ∈ (s : Set ι), ∀ z, g z < g y → z ∈ (s : Set ι) := by
        intro y hy z hz
        rcases hS y (Or.inr hy) z hz with rfl | h3
        · exact absurd (hmax y hy) (not_le.2 hz)
        · exact h3
      have hs2 : ∀ z, g z < g x → z ∈ (s : Set ι) := by
        intro z hz
        rcases hS x (Or.inl rfl) z hz with rfl | h3
        · exact absurd hz (lt_irrefl _)
        · exact h3
      obtain ⟨P, c, _, hc⟩ := exists_isCellQuotient.{_, 0} (hB x).isClosed
      obtain ⟨k, -, -, hk⟩ := hX.exists_isCofibreSequence s.finite_toSet hs1 hx hs2 (hB x) hc
      exact cofibred_pt_of_isCofibreSequence hk (ih s rfl hs1)
  have h1 := (key Finset.univ univ Finset.coe_univ.symm fun _ _ z _ => mem_univ z).image_homeomorph
    ((Homeomorph.setCongr hX.part_univ).trans (Homeomorph.Set.univ _))
  rwa [image_singleton] at h1

/-- The base point of the realisation of a framed flow category is cofibred. -/
theorem cofibred_pt_realization {C : Type u} [Category.{v} C] [∀ x y : C, TopologicalSpace (x ⟶ y)]
    {g : C → ℕ} {N : ℕ} {d : Fin N → ℕ} {J : FlowFraming C g d} (T : J.Thickening) :
    Cofibred ({T.realization.pt} : Set T.realization.right) := by
  have := J.finite
  exact (isCellular_realization T).cofibred_pt (cofibred_cellBoundary T)

end StatementNotions.KhovanovFlow
