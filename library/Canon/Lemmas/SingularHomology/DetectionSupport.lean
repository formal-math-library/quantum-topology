import Canon.Lemmas.SingularHomology.DetectionBasic
import Canon.Lemmas.SingularHomology.PairBoundary

/-!
# Compact supports in the homology along a subset

A singular chain is a finite combination of singular simplices, so it is carried by a compact
set.  Consequently a class of `H_i(Y | A; R) = H_i(Y, Y ∖ A; R)` of a Hausdorff space `Y` is
represented by a chain whose boundary lies in the complement of a neighbourhood of `A`: the class
extends to a class along every set between `A` and some open set containing `A`.

## Main results

* `AlgebraicTopology.exists_isCompact_forall_mem_range_inclusionChainMap`: a chain of a subset
  `B` is a chain of every subset that contains a suitable compact subset of `B`.
* `AlgebraicTopology.homologyAlong.exists_isOpen_forall_exists_restrict_eq`: extension of a class
  of `H_i(Y | A; R)` to `H_i(Y | K; R)` for `A ⊆ K ⊆ O`, with `O` open.
-/

open CategoryTheory Limits Set

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {Y : Type u} [TopologicalSpace Y]

/-- **Singular chains have compact support.**  For subsets `B ⊆ A` of a space and a singular
chain `b` of `B`, there is a compact subset `C` of `B` such that the image of `b` among the
chains of `A` is a chain of every subset `B'` of `A` which contains `C`. -/
theorem exists_isCompact_forall_mem_range_inclusionChainMap (A B : Set Y) (h : B ⊆ A) (k : ℕ)
    (b : (singularChainComplexB R B).X k) :
    ∃ C : Set Y, IsCompact C ∧ C ⊆ B ∧ ∀ (B' : Set Y) (h' : B' ⊆ A), C ⊆ B' →
      ((inclusionChainMap R A B h).f k).hom b ∈
        LinearMap.range ((inclusionChainMap R A B' h').f k).hom := by
  -- the chains with this property form a submodule
  let N : Submodule R ((singularChainComplexB R B).X k) :=
    { carrier := {b | ∃ C : Set Y, IsCompact C ∧ C ⊆ B ∧ ∀ (B' : Set Y) (h' : B' ⊆ A), C ⊆ B' →
        ((inclusionChainMap R A B h).f k).hom b ∈
          LinearMap.range ((inclusionChainMap R A B' h').f k).hom}
      zero_mem' := ⟨∅, isCompact_empty, empty_subset _, fun B' h' _ => by
        rw [map_zero]
        exact Submodule.zero_mem _⟩
      add_mem' := by
        rintro b₁ b₂ ⟨C₁, hC₁, hC₁B, h₁⟩ ⟨C₂, hC₂, hC₂B, h₂⟩
        refine ⟨C₁ ∪ C₂, hC₁.union hC₂, union_subset hC₁B hC₂B, fun B' h' hC => ?_⟩
        rw [map_add]
        exact Submodule.add_mem _ (h₁ B' h' (subset_union_left.trans hC))
          (h₂ B' h' (subset_union_right.trans hC))
      smul_mem' := by
        rintro r b ⟨C, hC, hCB, h₁⟩
        refine ⟨C, hC, hCB, fun B' h' hC' => ?_⟩
        rw [map_smul]
        exact Submodule.smul_mem _ r (h₁ B' h' hC') }
  -- it contains the chain of every singular simplex
  have hN : ∀ s : C(stdSimplex ℝ (Fin (k + 1)), B), singularChainComplexB.ofSimplex R k s ∈ N := by
    intro s
    let s' : C(stdSimplex ℝ (Fin (k + 1)), Y) := ⟨fun x => (s x : Y),
      continuous_subtype_val.comp s.continuous⟩
    refine ⟨range s', isCompact_range s'.continuous, ?_, fun B' h' hC => ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact (s x).2
    · have hs' : ∀ x, s' x ∈ B' := fun x => hC (mem_range_self x)
      refine ⟨singularChainComplexB.ofSimplex R k (corestrict s' B' hs'), ?_⟩
      have e1 := inclusionChainMap_ofSimplex R A B' h' k s' hs'
      have e2 := inclusionChainMap_ofSimplex R A B h k s' (fun x => (s x).2)
      have e3 : corestrict s' B (fun x => (s x).2) = s := rfl
      rw [e3] at e2
      rw [e1, e2]
  have hmk : N.mkQ = 0 := by
    refine singularChainComplexB.linearMap_ext R fun s => ?_
    rw [Submodule.mkQ_apply, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    exact hN s
  have hb : b ∈ N := by
    have := congrArg (fun f => f b) hmk
    simpa [Submodule.Quotient.mk_eq_zero] using this
  exact hb

/-- **Compact supports.**  Let `A` be a subset of a Hausdorff space `Y`.  For every class `α` of
`H_i(Y | A; R)` there is an open set `O` containing `A` such that `α` is the restriction of a
class of `H_i(Y | K; R)` for every set `K` with `A ⊆ K ⊆ O`: the boundary of a chain
representing `α` is carried by a compact set disjoint from `A`, and `O` is its complement. -/
theorem homologyAlong.exists_isOpen_forall_exists_restrict_eq [T2Space Y] (A : Set Y) (i : ℕ)
    (α : homologyAlong R A i) :
    ∃ O : Set Y, IsOpen O ∧ A ⊆ O ∧ ∀ (K : Set Y) (hAK : A ⊆ K), K ⊆ O →
      ∃ β : homologyAlong R K i, (homologyAlong.restrict R hAK i).hom β = α := by
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass R i α
  obtain ⟨c, rfl⟩ : ∃ c, ((toRelativeChainComplex R (univ : Set Y) Aᶜ (subset_univ _)).f i).hom c
      = x := (ModuleCat.epi_iff_surjective _).1 inferInstance x
  -- a representing chain `c` of `Y` extends to a class along `K` when it is a cycle modulo `Kᶜ`
  have key : ∀ (K : Set Y) (hAK : A ⊆ K),
      IsCycle R (relativeChainComplex R (univ : Set Y) Kᶜ (subset_univ _)) i
        (((toRelativeChainComplex R (univ : Set Y) Kᶜ (subset_univ _)).f i).hom c) →
      ∃ β : homologyAlong R K i, (homologyAlong.restrict R hAK i).hom β =
        cycleClass R (relativeChainComplex R (univ : Set Y) Aᶜ (subset_univ _)) i
          (((toRelativeChainComplex R (univ : Set Y) Aᶜ (subset_univ _)).f i).hom c) := by
    intro K hAK hcyc
    refine ⟨cycleClass R _ i (((toRelativeChainComplex R (univ : Set Y) Kᶜ
      (subset_univ _)).f i).hom c), ?_⟩
    have hid : singularChainMap R (restrictPair (ContinuousMap.id Y)
        (mapsTo_univ _ _ : Set.MapsTo (ContinuousMap.id Y) univ univ)) = 𝟙 _ :=
      singularChainMap_id R
    have h1 := relativeHomology.map_cycleClass R (subset_univ Kᶜ) i (ContinuousMap.id Y)
      (subset_univ Aᶜ) (mapsTo_univ _ _) (fun _ hy => compl_subset_compl.2 hAK hy) c hcyc
    rw [hid] at h1
    exact h1
  cases i with
  | zero =>
    exact ⟨univ, isOpen_univ, subset_univ _, fun K hAK _ => key K hAK (isCycle_zero R _)⟩
  | succ k =>
    -- the boundary of `c` is a chain of the complement of `A`
    have hd : ((toRelativeChainComplex R (univ : Set Y) Aᶜ (subset_univ _)).f k).hom
        (((singularChainComplexB R (univ : Set Y)).d (k + 1) k).hom c) = 0 := by
      have h1 := (isCycle_succ_iff R k _).1 hx
      have h2 := congrArg (fun f => f.hom c)
        ((toRelativeChainComplex R (univ : Set Y) Aᶜ (subset_univ _)).comm (k + 1) k)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
      rw [← h2]
      exact h1
    obtain ⟨b, hb⟩ : ((singularChainComplexB R (univ : Set Y)).d (k + 1) k).hom c ∈
        LinearMap.range ((inclusionChainMap R (univ : Set Y) Aᶜ (subset_univ _)).f k).hom := by
      rw [range_inclusionChainMap_f]
      exact hd
    obtain ⟨C, hC, hCA, hCK⟩ :=
      exists_isCompact_forall_mem_range_inclusionChainMap R (univ : Set Y) Aᶜ (subset_univ _) k b
    refine ⟨Cᶜ, hC.isClosed.isOpen_compl, fun a ha haC => hCA haC ha, fun K hAK hKO => ?_⟩
    obtain ⟨b', hb'⟩ := hCK Kᶜ (subset_univ _) (fun y hy hyK => hKO hyK hy)
    refine key K hAK ((isCycle_succ_iff R k _).2 ?_)
    have h2 := congrArg (fun f => f.hom c)
      ((toRelativeChainComplex R (univ : Set Y) Kᶜ (subset_univ _)).comm (k + 1) k)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
    rw [h2, ← hb, ← hb']
    exact toRelativeChainComplex_inclusionChainMap_apply R (univ : Set Y) Kᶜ (subset_univ _) k b'

end AlgebraicTopology
