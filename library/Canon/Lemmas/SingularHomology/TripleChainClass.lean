/-
The boundary of a relative class modulo a smaller subset, on chains of continuous maps.
-/
import Canon.Lemmas.SingularHomology.RelativeChainClass

/-!
# The boundary of a relative class modulo a smaller subset

For subsets `W ⊆ V` of a space `Y`, the boundary of a class of `H₂(Y, V)` is a class of `H₁(V)`,
which can be taken modulo `W`.  On chains of continuous maps this is the boundary of a chain, read
modulo boundaries of chains of `V` and chains of `W`.

## Main results

* `SingularSubdivision.exists_ofSubspaceChain`: chains of maps into a subset.
* `SingularSubdivision.pairClass_eq_iff`: classes of `H₁(V, W)` on chains.
* `SingularSubdivision.fromAbsolute_boundary_relativeClass`: the class of the boundary.
-/

universe u

noncomputable section

open AlgebraicTopology CategoryTheory Finsupp Opposite Simplicial Set

namespace SingularSubdivision

variable {Y : Type u} [TopologicalSpace Y] {n : ℕ}

/-- Every chain of maps into a subset comes from a chain of the subset. -/
theorem exists_ofSubspaceChain {A : Set Y} (e : SChain Y n)
    (he : ∀ τ ∈ e.support, range τ ⊆ A) :
    ∃ b : (singularChainComplexB ℤ A).X n, ofSubspaceChain n b = e := by
  suffices h : e ∈ LinearMap.range (ofSubspaceChain n (A := A)) from h
  rw [← e.sum_single, Finsupp.sum]
  refine Submodule.sum_mem _ fun τ hτ => ?_
  rw [← smul_single_one]
  refine zsmul_mem ?_ _
  exact ⟨singularChainComplexB.ofSimplex ℤ n
    (corestrict τ A fun x => he τ hτ (mem_range_self x)), ofSubspaceChain_ofSimplex _⟩

/-- The simplices of a chain of a subset lie in it. -/
theorem range_subset_of_mem_support_ofSubspaceChain {A : Set Y}
    (b : (singularChainComplexB ℤ A).X n) {τ : C(Splx n, Y)}
    (hτ : τ ∈ (ofSubspaceChain n b).support) : range τ ⊆ A := by
  classical
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
  rintro _ ⟨t, rfl⟩
  exact Subtype.property _

/-- A chain of a subset is determined by its chain of maps into the space. -/
theorem ofSubspaceChain_injective {A : Set Y} :
    Function.Injective (ofSubspaceChain n (A := A)) := by
  intro b b' h
  refine (singularChainLinearEquivFinsupp ℤ A n).injective (mapDomain_injective ?_ h)
  intro σ σ' hσ
  refine (TopCat.toSSetObjEquiv (TopCat.of A) (op ⦋n⦌)).injective (ContinuousMap.ext fun t => ?_)
  exact Subtype.ext (congrArg (fun f : C(Splx n, Y) => f t) hσ)

/-- The chain of maps of a chain does not change in a larger subset. -/
theorem ofSubspaceChain_inclusionChainMap {A B : Set Y} (h : B ⊆ A)
    (b : (singularChainComplexB ℤ B).X n) :
    ofSubspaceChain n (((inclusionChainMap ℤ A B h).f n).hom b) = ofSubspaceChain n b := by
  suffices hs : ofSubspaceChain n ∘ₗ ((inclusionChainMap ℤ A B h).f n).hom =
      ofSubspaceChain n from LinearMap.congr_fun hs b
  refine singularChainComplexB.linearMap_ext ℤ fun s => ?_
  rw [LinearMap.comp_apply, ofSubspaceChain_ofSimplex]
  have := inclusionChainMap_ofSimplex ℤ A B h n
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(B, Y)).comp s) fun x => (s x).2
  have hs : corestrict ((⟨Subtype.val, continuous_subtype_val⟩ : C(B, Y)).comp s) B
      (fun x => (s x).2) = s := rfl
  rw [hs] at this
  rw [this, ofSubspaceChain_ofSimplex]
  rfl

/-- A chain of maps into `B` does not change the class modulo `B`. -/
theorem relativeClass_add_of_range_subset {B : Set Y} (z e : SChain Y n)
    (he : ∀ τ ∈ e.support, range τ ⊆ B) : relativeClass B (z + e) = relativeClass B z := by
  obtain ⟨b, hb⟩ := univChain_mem_range e he
  rw [relativeClass, map_add, map_add, ← hb, toRelativeChainComplex_inclusionChainMap_apply,
    add_zero]
  rfl

/-- The class of a chain of a subset `V` modulo a smaller subset `W`. -/
def pairClass {V W : Set Y} (h : W ⊆ V) (b : (singularChainComplexB ℤ V).X n) :
    relativeHomology ℤ V W h n :=
  cycleClass ℤ (relativeChainComplex ℤ V W h) n (((toRelativeChainComplex ℤ V W h).f n).hom b)

/-- A chain of `V` with boundary in `W` is a cycle modulo `W`. -/
theorem isCycle_toRelativeChainComplex {V W : Set Y} (h : W ⊆ V)
    (b : (singularChainComplexB ℤ V).X (n + 1))
    (hb : ∀ τ ∈ (sbdry Y n (ofSubspaceChain (n + 1) b)).support, range τ ⊆ W) :
    IsCycle ℤ (relativeChainComplex ℤ V W h) (n + 1)
      (((toRelativeChainComplex ℤ V W h).f (n + 1)).hom b) := by
  obtain ⟨w, hw⟩ := exists_ofSubspaceChain _ hb
  refine isCycle_map_of_map_eq_d ℤ (S := pairShortComplex ℤ V W h) n _ w ?_
  apply ofSubspaceChain_injective
  exact (ofSubspaceChain_inclusionChainMap h w).trans (hw.trans (ofSubspaceChain_d b).symm)

/-- Two chains of `V` with boundary in `W` have the same class modulo `W` exactly when they differ
by the boundary of a chain of `V` and a chain of `W`. -/
theorem pairClass_eq_iff {V W : Set Y} (h : W ⊆ V) (b b' : (singularChainComplexB ℤ V).X (n + 1))
    (hb : ∀ τ ∈ (sbdry Y n (ofSubspaceChain (n + 1) b)).support, range τ ⊆ W)
    (hb' : ∀ τ ∈ (sbdry Y n (ofSubspaceChain (n + 1) b')).support, range τ ⊆ W) :
    pairClass h b = pairClass h b' ↔ ∃ (w : SChain Y (n + 2)) (s : SChain Y (n + 1)),
      ofSubspaceChain (n + 1) b = ofSubspaceChain (n + 1) b' + sbdry Y (n + 1) w + s ∧
        (∀ τ ∈ w.support, range τ ⊆ V) ∧ ∀ τ ∈ s.support, range τ ⊆ W := by
  have h1 := isCycle_toRelativeChainComplex h b hb
  have h2 := isCycle_toRelativeChainComplex h b' hb'
  constructor
  · intro he
    obtain ⟨d, s, hds⟩ := exists_sub_eq_d_add_inclusionChainMap ℤ (n + 1) V W h b b' h1 h2 he
    refine ⟨ofSubspaceChain (n + 2) d, ofSubspaceChain (n + 1) s, ?_,
      fun τ => range_subset_of_mem_support_ofSubspaceChain d,
      fun τ => range_subset_of_mem_support_ofSubspaceChain s⟩
    have hds' := congrArg (ofSubspaceChain (n + 1)) hds
    rw [map_sub, map_add, sub_eq_iff_eq_add'] at hds'
    rw [hds', add_assoc (ofSubspaceChain (n + 1) b')]
    exact congrArg _ (congrArg₂ _ (ofSubspaceChain_d d) (ofSubspaceChain_inclusionChainMap h s))
  · rintro ⟨w, s, hws, hw, hs⟩
    obtain ⟨w', rfl⟩ := exists_ofSubspaceChain w hw
    obtain ⟨s', rfl⟩ := exists_ofSubspaceChain s hs
    rw [← ofSubspaceChain_d, ← ofSubspaceChain_inclusionChainMap h s', ← map_add, ← map_add] at hws
    obtain rfl := ofSubspaceChain_injective hws
    rw [pairClass, pairClass, map_add, toRelativeChainComplex_inclusionChainMap_apply, add_zero,
      map_add]
    have hd : ((toRelativeChainComplex ℤ V W h).f (n + 1)).hom
        (((singularChainComplexB ℤ V).d (n + 2) (n + 1)).hom w') =
        ((relativeChainComplex ℤ V W h).d (n + 2) (n + 1)).hom
          (((toRelativeChainComplex ℤ V W h).f (n + 2)).hom w') :=
      congrArg (fun f => f.hom w') ((toRelativeChainComplex ℤ V W h).comm (n + 2) (n + 1)).symm
    rw [hd, cycleClass_add ℤ (n + 1) _ _ h2 (isCycle_d ℤ (n + 1) _), cycleClass_d, add_zero]

/-- **The boundary of a relative class modulo a smaller subset**: the boundary in `H₁(V, W)` of the
class of a chain modulo `V` is the class of its boundary. -/
theorem fromAbsolute_boundary_relativeClass {V W : Set Y} (h : W ⊆ V) (c : SChain Y (n + 1))
    (b : (singularChainComplexB ℤ V).X n) (hb : ofSubspaceChain n b = sbdry Y n c) :
    (relativeHomology.fromAbsolute ℤ V W h n).hom
        ((relativeHomology.boundary ℤ univ V (subset_univ V) n).hom (relativeClass V c)) =
      pairClass h b := by
  have hx : ((inclusionChainMap ℤ univ V (subset_univ V)).f n).hom b =
      ((singularChainComplexB ℤ (univ : Set Y)).d (n + 1) n).hom (univChain Y (n + 1) c) := by
    apply ofSubspaceChain_injective
    rw [ofSubspaceChain_inclusionChainMap, hb, ofSubspaceChain_d, ofSubspaceChain_univChain]
  rw [relativeClass, relativeHomology.boundary_cycleClass ℤ univ V (subset_univ V) n _ b hx]
  exact homologyMap_cycleClass ℤ (toRelativeChainComplex ℤ V W h) n b
    (isCycle_of_map_eq_d ℤ (S := pairShortComplex ℤ univ V (subset_univ V))
      (pairShortComplex_shortExact ℤ univ V (subset_univ V)) n _ b hx)

/-- The class modulo `W` is additive on chains with boundary in `W`. -/
theorem pairClass_add {V W : Set Y} (h : W ⊆ V) (b b' : (singularChainComplexB ℤ V).X (n + 1))
    (hb : ∀ τ ∈ (sbdry Y n (ofSubspaceChain (n + 1) b)).support, range τ ⊆ W)
    (hb' : ∀ τ ∈ (sbdry Y n (ofSubspaceChain (n + 1) b')).support, range τ ⊆ W) :
    pairClass h (b + b') = pairClass h b + pairClass h b' := by
  rw [pairClass, map_add, cycleClass_add ℤ (n + 1) _ _ (isCycle_toRelativeChainComplex h b hb)
    (isCycle_toRelativeChainComplex h b' hb')]
  rfl

/-- The class modulo `W` is compatible with differences of chains with boundary in `W`. -/
theorem pairClass_sub {V W : Set Y} (h : W ⊆ V) (b b' : (singularChainComplexB ℤ V).X (n + 1))
    (hb : ∀ τ ∈ (sbdry Y n (ofSubspaceChain (n + 1) b)).support, range τ ⊆ W)
    (hb' : ∀ τ ∈ (sbdry Y n (ofSubspaceChain (n + 1) b')).support, range τ ⊆ W) :
    pairClass h (b - b') = pairClass h b - pairClass h b' := by
  rw [pairClass, map_sub, cycleClass_sub ℤ (n + 1) _ _ (isCycle_toRelativeChainComplex h b hb)
    (isCycle_toRelativeChainComplex h b' hb')]
  rfl

/-- A sum of classes of singular simplices of `V` with boundary in `W` is the class of the sum. -/
theorem exists_pairClass_eq_sum {V W : Set Y} (h : W ⊆ V) {ι : Type*} (F : Finset ι)
    (τ : ι → C(Splx (n + 1), Y)) (hV : ∀ i ∈ F, range (τ i) ⊆ V)
    (hW : ∀ i ∈ F, ∀ σ ∈ (sbdry Y n (single (τ i) 1)).support, range σ ⊆ W) :
    ∃ b : (singularChainComplexB ℤ V).X (n + 1),
      ofSubspaceChain (n + 1) b = ∑ i ∈ F, single (τ i) 1 ∧
        pairClass h b = ∑ i ∈ F, relativeHomology.ofSimplex ℤ V W h (n + 1) (τ i) ∧
        ∀ σ ∈ (sbdry Y n (ofSubspaceChain (n + 1) b)).support, range σ ⊆ W := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨0, by simp, ?_, by simp⟩
    rw [pairClass, map_zero, cycleClass_zero, Finset.sum_empty]
    rfl
  | insert i F hi ih =>
    obtain ⟨b, hb, hbc, hbW⟩ := ih (fun j hj => hV j (Finset.mem_insert_of_mem hj))
      fun j hj => hW j (Finset.mem_insert_of_mem hj)
    have hi' := Finset.mem_insert_self i F
    have hs : ofSubspaceChain (n + 1) (singularChainComplexB.ofSimplex ℤ (n + 1)
        (corestrict (τ i) V fun x => hV i hi' (mem_range_self x))) = single (τ i) 1 :=
      ofSubspaceChain_ofSimplex _
    have hsW : ∀ σ ∈ (sbdry Y n (ofSubspaceChain (n + 1) (singularChainComplexB.ofSimplex ℤ (n + 1)
        (corestrict (τ i) V fun x => hV i hi' (mem_range_self x))))).support, range σ ⊆ W := by
      rw [hs]
      exact hW i hi'
    refine ⟨singularChainComplexB.ofSimplex ℤ (n + 1)
      (corestrict (τ i) V fun x => hV i hi' (mem_range_self x)) + b, ?_, ?_, ?_⟩
    · rw [map_add, hs, hb, Finset.sum_insert hi]
    · rw [pairClass_add h _ _ hsW hbW, hbc, Finset.sum_insert hi,
        relativeHomology.ofSimplex_of_mem ℤ V W h (n + 1) (τ i) fun x => hV i hi' (mem_range_self x)]
      rfl
    · rw [map_add, map_add]
      intro σ hσ
      rcases Finset.mem_union.1 (support_add hσ) with h' | h'
      · exact hsW σ h'
      · exact hbW σ h'

end SingularSubdivision
