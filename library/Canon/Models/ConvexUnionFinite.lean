import Canon.Models.EulerCharUnion
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Geometry.Manifold.Instances.Real

open Set Topology

noncomputable section

namespace EulerCharModels

section Induction

variable {Y : Type} [TopologicalSpace Y]

/-- `HasFiniteHomology` passes along an equality of subsets. -/
theorem HasFiniteHomology.of_set_eq {s t : Set Y} {n : ℕ} (h : s = t)
    (f : HasFiniteHomology s n) : HasFiniteHomology t n := by
  subst h
  exact f

/-- The union of `k + 1` sets is the union of the first `k` sets and the last one. -/
theorem iUnion_fin_succ_eq {α : Type*} {k : ℕ} (U : Fin (k + 1) → Set α) :
    ⋃ i, U i = (⋃ i : Fin k, U i.castSucc) ∪ U (Fin.last k) := by
  ext x
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.lastCases with
    | last => exact Or.inr hi
    | cast j => exact Or.inl ⟨j, hi⟩
  · rintro (⟨j, hj⟩ | h)
    · exact ⟨_, hj⟩
    · exact ⟨_, h⟩

/-- An empty union of subsets is an empty space. -/
theorem isEmpty_iUnion_fin_zero {α : Type*} (U : Fin 0 → Set α) : IsEmpty ↥(⋃ i, U i) :=
  ⟨fun x => (mem_iUnion.1 x.2).choose.elim0⟩

/-- The induction. Let `P` be a class of open subsets of `Y` that is closed under
`∩`, and such that every member has finite rational homology vanishing from degree `1` on.
Then the union of any `k` members of `P` has finite rational homology vanishing from degree `k`
on. -/
theorem hasFiniteHomology_iUnion_of_inter {P : Set Y → Prop}
    (hinter : ∀ U V, P U → P V → P (U ∩ V)) (hopen : ∀ U, P U → IsOpen U)
    (hone : ∀ U, P U → HasFiniteHomology U 1) :
    ∀ (k : ℕ) (U : Fin k → Set Y), (∀ i, P (U i)) → HasFiniteHomology ↥(⋃ i, U i) k := by
  intro k
  induction k with
  | zero =>
    intro U _
    have := isEmpty_iUnion_fin_zero U
    exact hasFiniteHomology_of_isEmpty _
  | succ k ih =>
    intro U hU
    refine HasFiniteHomology.of_set_eq (iUnion_fin_succ_eq U).symm ?_
    have hI := ih (fun i => U i.castSucc ∩ U (Fin.last k))
      fun i => hinter _ _ (hU _) (hU _)
    rw [← iUnion_inter] at hI
    exact hasFiniteHomology_union_of_isOpen (isOpen_iUnion fun i => hopen _ (hU _))
      (hopen _ (hU _)) hI ((ih _ fun i => hU _).mono k.le_succ)
      ((hone _ (hU _)).mono (Nat.succ_le_succ k.zero_le))

end Induction

section Convex

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E]

/-- A convex subset of a real topological vector space has finite rational homology vanishing
from degree `1` on (it is contractible or empty). -/
theorem hasFiniteHomology_of_convex {T : Set E} (hT : Convex ℝ T) : HasFiniteHomology T 1 := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · have : IsEmpty ↥(∅ : Set E) := ⟨fun x => x.2⟩
    exact (hasFiniteHomology_of_isEmpty _).mono zero_le_one
  · have := hT.contractibleSpace hne
    exact hasFiniteHomology_of_contractible _

/-- For `O, S ⊆ E`, the subspace `{x : S | ↑x ∈ O}` of `S` is homeomorphic to `O ∩ S`. -/
def preimageInterHomeo (O S : Set E) : ↥((Subtype.val : S → E) ⁻¹' O) ≃ₜ ↥(O ∩ S) :=
  (Homeomorph.setCongr (s := (Subtype.val : S → E) ⁻¹' O) (t := Subtype.val ⁻¹' (O ∩ S))
    (Set.ext fun x => ⟨fun h => ⟨h, x.2⟩, fun h => h.1⟩)).trans
    (preimageValHomeo inter_subset_right)

/-- Let `S` be a convex subset of a real topological vector space `E`, and `O₁, …, O_k`
open convex subsets of `E`. Then `⋃ᵢ (Oᵢ ∩ S)` has finite rational homology vanishing from
degree `k` on. -/
theorem hasFiniteHomology_iUnion_convex_inter {S : Set E} (hS : Convex ℝ S) {k : ℕ}
    {O : Fin k → Set E} (hO : ∀ i, IsOpen (O i)) (hc : ∀ i, Convex ℝ (O i)) :
    HasFiniteHomology ↥(⋃ i, O i ∩ S) k := by
  let P : Set S → Prop := fun U =>
    ∃ O : Set E, IsOpen O ∧ Convex ℝ O ∧ U = (Subtype.val : S → E) ⁻¹' O
  have hP : HasFiniteHomology ↥(⋃ i, (Subtype.val : S → E) ⁻¹' O i) k := by
    refine hasFiniteHomology_iUnion_of_inter (P := P) ?_ ?_ ?_ k _
      fun i => ⟨O i, hO i, hc i, rfl⟩
    · rintro _ _ ⟨O, hO, hc, rfl⟩ ⟨O', hO', hc', rfl⟩
      exact ⟨O ∩ O', hO.inter hO', hc.inter hc', rfl⟩
    · rintro _ ⟨O, hO, -, rfl⟩
      exact hO.preimage continuous_subtype_val
    · rintro _ ⟨O, -, hc, rfl⟩
      exact (hasFiniteHomology_of_convex (hc.inter hS)).of_homeomorph
        (preimageInterHomeo O S).symm
  have hpre : (Subtype.val : S → E) ⁻¹' (⋃ i, O i ∩ S) = ⋃ i, Subtype.val ⁻¹' O i := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, x.2, and_true]
  exact (hP.of_set_eq hpre.symm).of_homeomorph
    (preimageValHomeo (iUnion_subset fun _ => inter_subset_right))

/-- Finite index type. For `S` convex and a family `O : ι → Set E` of open convex sets
indexed by a finite type, `⋃ᵢ (Oᵢ ∩ S)` has finite rational homology vanishing from degree
`card ι` on. -/
theorem hasFiniteHomology_iUnion_convex_inter_fintype {S : Set E} (hS : Convex ℝ S)
    {ι : Type*} [Fintype ι] {O : ι → Set E} (hO : ∀ i, IsOpen (O i))
    (hc : ∀ i, Convex ℝ (O i)) : HasFiniteHomology ↥(⋃ i, O i ∩ S) (Fintype.card ι) := by
  let e := Fintype.equivFin ι
  exact (hasFiniteHomology_iUnion_convex_inter hS (O := fun j => O (e.symm j))
    (fun j => hO _) fun j => hc _).of_set_eq
      (e.symm.surjective.iUnion_comp fun i => O i ∩ S)

/-- Finset form. For `S` convex, a finset `t` and open convex sets `O i`,
`⋃_{i ∈ t} (O i ∩ S)` has finite rational homology vanishing from degree `t.card` on. -/
theorem hasFiniteHomology_biUnion_convex_inter {S : Set E} (hS : Convex ℝ S) {ι : Type*}
    (t : Finset ι) {O : ι → Set E} (hO : ∀ i ∈ t, IsOpen (O i))
    (hc : ∀ i ∈ t, Convex ℝ (O i)) : HasFiniteHomology ↥(⋃ i ∈ t, O i ∩ S) t.card := by
  have h := hasFiniteHomology_iUnion_convex_inter_fintype hS (ι := ↥t)
    (O := fun i => O i) (fun i => hO i i.2) fun i => hc i i.2
  rw [Fintype.card_coe] at h
  exact h.of_set_eq (iUnion_subtype (· ∈ t) fun i => O i ∩ S)

end Convex

section Forms

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For charts. For a model with corners `I` on `E` and finitely many open balls
`B(c i, r i)`, `i ∈ t`, the union `⋃_{i ∈ t} (B(c i, r i) ∩ range I)` has finite rational
homology vanishing from degree `t.card` on. -/
theorem hasFiniteHomology_biUnion_ball_inter_range {H : Type} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {ι : Type*} (t : Finset ι) (c : ι → E) (r : ι → ℝ) :
    HasFiniteHomology ↥(⋃ i ∈ t, Metric.ball (c i) (r i) ∩ range I) t.card :=
  hasFiniteHomology_biUnion_convex_inter I.convex_range t (fun _ _ => Metric.isOpen_ball)
    fun i _ => convex_ball (c i) (r i)

/-- For a closed half space. For a continuous linear functional `f` on `E` and finitely
many open balls `B(c i, r i)`, `i ∈ t`, the union `⋃_{i ∈ t} (B(c i, r i) ∩ {x | 0 ≤ f x})`
has finite rational homology vanishing from degree `t.card` on. -/
theorem hasFiniteHomology_biUnion_ball_inter_halfSpace (f : E →L[ℝ] ℝ) {ι : Type*}
    (t : Finset ι) (c : ι → E) (r : ι → ℝ) :
    HasFiniteHomology ↥(⋃ i ∈ t, Metric.ball (c i) (r i) ∩ {x | 0 ≤ f x}) t.card :=
  hasFiniteHomology_biUnion_convex_inter (convex_halfSpace_ge f.toLinearMap.isLinear 0) t
    (fun _ _ => Metric.isOpen_ball) fun i _ => convex_ball (c i) (r i)

end Forms

section Tests

/-- The union of one copy of `univ ∩ S` is `S`. -/
theorem iUnion_fin_one_univ_inter {α : Type} (S : Set α) : ⋃ _ : Fin 1, univ ∩ S = S := by
  rw [iUnion_const, univ_inter]

/-- **Test, closed disc.** The closed unit disc in the Euclidean plane has finite rational
homology vanishing from degree `1` on. -/
theorem hasFiniteHomology_closedDisc :
    HasFiniteHomology ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 :=
  (hasFiniteHomology_iUnion_convex_inter (convex_closedBall 0 1) (O := fun _ : Fin 1 => univ)
    (fun _ => isOpen_univ) fun _ => convex_univ).of_set_eq (iUnion_fin_one_univ_inter _)

/-- **Test, unit interval.** `[0, 1]` has finite rational homology vanishing from degree `1`
on. -/
theorem hasFiniteHomology_unitInterval : HasFiniteHomology unitInterval 1 :=
  (hasFiniteHomology_iUnion_convex_inter (convex_Icc (0 : ℝ) 1) (O := fun _ : Fin 1 => univ)
    (fun _ => isOpen_univ) fun _ => convex_univ).of_set_eq (iUnion_fin_one_univ_inter _)

/-- The open rectangle `(a, b) × (c, d)` in `ℝ × ℝ`. -/
def openRect (a b c d : ℝ) : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d

/-- The four sides of a square frame around `[-1, 1]²`: open rectangles for the top, the
bottom, the left and the right side, each pair of neighbours overlapping in a corner square. -/
def squareFrame (i : Fin 4) : Set (ℝ × ℝ) :=
  openRect (![-2, -2, -2, 1] i) (![2, 2, -1, 2] i) (![1, -2, -2, -2] i) (![2, -1, 2, 2] i)

/-- **Test, an annulus-like union of four convex pieces.** The square frame `⋃ᵢ squareFrame i`
has finite rational homology vanishing from degree `4` on. -/
theorem hasFiniteHomology_squareFrame : HasFiniteHomology ↥(⋃ i, squareFrame i) 4 :=
  (hasFiniteHomology_iUnion_convex_inter convex_univ (O := squareFrame)
    (fun _ => isOpen_Ioo.prod isOpen_Ioo) fun _ => (convex_Ioo _ _).prod
      (convex_Ioo _ _)).of_set_eq (iUnion_congr fun _ => inter_univ _)

open scoped Manifold in
/-- **Test, a half disc.** The open unit ball of `ℝ²` met with the closed half plane
`range (𝓡∂ 2) = {x | 0 ≤ x 0}` has finite rational homology vanishing from degree `1` on. -/
theorem hasFiniteHomology_halfDisc :
    HasFiniteHomology ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ range (𝓡∂ 2)) 1 := by
  have h := hasFiniteHomology_biUnion_ball_inter_range (𝓡∂ 2) {()} (fun _ => 0) fun _ => 1
  rw [Finset.card_singleton, Finset.set_biUnion_singleton] at h
  exact h

end Tests

end EulerCharModels
