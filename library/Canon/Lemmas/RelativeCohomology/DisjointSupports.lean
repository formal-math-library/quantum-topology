/-
Relative cocycles with disjoint supports.
-/
import Canon.Lemmas.RelativeCohomology.Excision
import Canon.Lemmas.RelativeCohomology.TripleExact

/-!
# Relative cocycles with disjoint supports

A cocycle of a space that vanishes off finitely many disjoint closed subsets is the sum of cocycles
that vanish off one of them.

## Main results

* `AlgebraicTopology.exists_add_eq_of_union_eq_univ`: two subsets.
* `AlgebraicTopology.exists_sum_eq_of_disjoint`: finitely many subsets.
-/

universe u v w

open Set

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]
  {A : Type v} [AddCommGroup A] [Module R A] {n : ℕ}

/-- If the open sets `U` and `V` cover the space, a class relative to their intersection is the sum
of a class relative to `U` and one relative to `V`. -/
theorem relativeCohomology.exists_map_add_map_eq {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (h : U ∪ V = univ) (hTU : MapsTo (ContinuousMap.id X) (U ∩ V) U)
    (hTV : MapsTo (ContinuousMap.id X) (U ∩ V) V) (c : relativeCohomology R X A (U ∩ V) n) :
    ∃ a b, map R A n (ContinuousMap.id X) hTU a + map R A n (ContinuousMap.id X) hTV b = c := by
  let ι : C(U, X) := (ContinuousMap.id X).restrict U
  have hι : MapsTo ι (Subtype.val ⁻¹' (U ∩ V)) (U ∩ V) := fun _ hx => hx
  have hιV : MapsTo ι (Subtype.val ⁻¹' (U ∩ V)) V := fun _ hx => hx.2
  have key : ∀ (S : Set U) (hS : MapsTo ι S V), S = ι ⁻¹' V →
      Function.Surjective (map R A n ι hS) := by
    rintro _ hS rfl
    refine (bijective_map_excision (R := R) (A := A) ι Topology.IsEmbedding.subtypeVal V ?_ n hS).2
    rw [hV.interior_eq, show range ι = U from Subtype.range_coe, hU.interior_eq, h]
  obtain ⟨b, hb⟩ := key _ hιV (ext fun x => and_iff_right x.2) (map R A n ι hι c)
  obtain ⟨a, ha⟩ := exists_map_id_eq_of_map_restrict_eq_zero R A n hTU hι
    (c - map R A n (ContinuousMap.id X) hTV b) (by
      rw [map_sub, map_map R A n (ContinuousMap.id X) ι hTV hι b hιV]
      exact sub_eq_zero.2 hb.symm)
  exact ⟨a, b, ha ▸ sub_add_cancel _ _⟩

/-- A cochain that vanishes on the simplices in `U ∩ V` is the sum of one that vanishes on those in
`U` and one that vanishes on those in `V`. -/
theorem exists_add_eq_of_mem_relativeCochains {U V : Set X} {η : singularCochain X A n}
    (hη : η ∈ relativeCochains R X A (U ∩ V) n) :
    ∃ η₁ ∈ relativeCochains R X A U n, ∃ η₂ ∈ relativeCochains R X A V n, η₁ + η₂ = η := by
  let ι : C(U, X) := (ContinuousMap.id X).restrict U
  have h : (Subtype.val ⁻¹' (U ∩ V) : Set U) = Subtype.val ⁻¹' V := ext fun x => and_iff_right x.2
  refine ⟨η - singularCochainExtend R A n ι (singularCochainMap R A n ι η), ?_,
    singularCochainExtend R A n ι (singularCochainMap R A n ι η),
    extend_mem_relativeCochains (h ▸ restrict_mem_relativeCochains hη), sub_add_cancel _ _⟩
  rw [mem_relativeCochains_iff_restrict_eq_zero, map_sub, sub_eq_zero]
  exact (singularCochainMap_singularCochainExtend n ι (restrict_id_injective U) _).symm

/-- **Two disjoint supports.**  If the open sets `U` and `V` cover the space, a cocycle that
vanishes on the simplices in `U ∩ V` is the sum of one that vanishes on those in `U` and one that
vanishes on those in `V`. -/
theorem exists_add_eq_of_union_eq_univ {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (h : U ∪ V = univ) {z : singularCochain X A n} (hz : z ∈ relativeCocycles R X A (U ∩ V) n) :
    ∃ y₁ ∈ relativeCocycles R X A U n, ∃ y₂ ∈ relativeCocycles R X A V n, y₁ + y₂ = z := by
  obtain ⟨a, b, hab⟩ := relativeCohomology.exists_map_add_map_eq hU hV h (fun _ hx => hx.1)
    (fun _ hx => hx.2) (Submodule.Quotient.mk ⟨z, hz⟩ : relativeCohomology R X A (U ∩ V) n)
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have hd : z - (singularCochainMap R A n (ContinuousMap.id X) φ.1 +
      singularCochainMap R A n (ContinuousMap.id X) ψ.1) ∈ relativeCoboundaries R X A (U ∩ V) n :=
    (relativeCohomology.mk_eq_mk_iff _ _).1 hab.symm
  rw [singularCochainMap_id, LinearMap.id_apply, LinearMap.id_apply] at hd
  cases n with
  | zero =>
    exact ⟨φ, φ.2, ψ, ψ.2, (sub_eq_zero.1 (mem_relativeCoboundaries_zero_iff.1 hd)).symm⟩
  | succ n =>
    obtain ⟨η, hη, hηz⟩ := mem_relativeCoboundaries_succ_iff.1 hd
    obtain ⟨η₁, h₁, η₂, h₂, rfl⟩ := exists_add_eq_of_mem_relativeCochains hη
    have key {S : Set X} {ζ : singularCochain X A n} (hζ : ζ ∈ relativeCochains R X A S n) :
        singularCoboundary R X A n ζ ∈ relativeCocycles R X A S (n + 1) :=
      mem_relativeCocycles_iff.2 ⟨by
        rw [mem_relativeCochains_iff_restrict_eq_zero] at hζ ⊢
        rw [singularCochainMap_singularCoboundary, hζ, map_zero],
        singularCoboundary_sq_apply R X A n ζ⟩
    refine ⟨φ + singularCoboundary R X A n η₁, add_mem φ.2 (key h₁),
      ψ + singularCoboundary R X A n η₂, add_mem ψ.2 (key h₂), ?_⟩
    rw [map_add] at hηz
    rw [add_add_add_comm, hηz, add_sub_cancel]

/-- **Finitely many disjoint supports.**  A cocycle that vanishes off finitely many disjoint closed
subsets is the sum of cocycles that vanish off one of them. -/
theorem exists_sum_eq_of_disjoint {ι : Type*} (s : Finset ι) {Z : ι → Set X}
    (hZ : ∀ i ∈ s, IsClosed (Z i)) (h : (s : Set ι).PairwiseDisjoint Z) {z : singularCochain X A n}
    (hz : z ∈ relativeCocycles R X A (⋃ i ∈ s, Z i)ᶜ n) :
    ∃ y : ι → singularCochain X A n, (∀ i ∈ s, y i ∈ relativeCocycles R X A (Z i)ᶜ n) ∧
      ∑ i ∈ s, y i = z := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty =>
    refine ⟨0, by simp, funext fun σ => ?_⟩
    exact (mem_relativeCochains_iff_forall.1 (mem_relativeCocycles_iff.1 hz).1 σ (by simp)).symm
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    have hd : Disjoint (Z i) (⋃ j ∈ s, Z j) := disjoint_iUnion₂_right.2 fun j hj =>
      h (Finset.mem_insert_self i s) (hs j hj) (ne_of_mem_of_not_mem hj hi).symm
    obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := exists_add_eq_of_union_eq_univ
      (hZ i (Finset.mem_insert_self i s)).isOpen_compl
      (isClosed_biUnion_finset fun j hj => hZ j (hs j hj)).isOpen_compl
      (by rw [← compl_inter, hd.inter_eq, compl_empty])
      (by rwa [← compl_union, ← Finset.set_biUnion_insert])
    obtain ⟨y, hy, rfl⟩ := ih (fun j hj => hZ j (hs j hj)) (h.subset fun j hj => hs j hj) h₂
    refine ⟨Function.update y i y₁, fun j hj => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
        exact hy j hj
    · rw [Finset.sum_insert hi, Function.update_self]
      exact congrArg _ (Finset.sum_congr rfl fun j hj =>
        Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _)

end AlgebraicTopology
