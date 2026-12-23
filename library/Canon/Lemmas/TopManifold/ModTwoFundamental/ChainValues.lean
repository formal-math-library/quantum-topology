/-
Maps and values of the classes modulo two of chains of a manifold.
-/
import Canon.Lemmas.SingularCohomology.ModTwoPairing
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Lemmas.SingularHomology.Detection
import Canon.Lemmas.TopManifold.Basic.Basic
import Canon.Lemmas.TopManifold.ModTwoFundamental.LocalClass

/-!
# Chains of a manifold with given local classes modulo two

Two chains of an `n`-manifold that are cycles modulo two away from a compact set `K`, with local
classes different from zero at all points of `K`, take the same values on the relative cocycles
modulo two of degree `n` that vanish away from `K`.

## Main results

* `AlgebraicTopology.map_modTwoClass_push`: the class of the image of a chain.
* `TopManifold.modTwoClass_push_ne_zero`: open embeddings keep local classes different from zero.
* `TopManifold.linearCombination_eq_one_of_modTwoClass_ne_zero`: the value of a local cocycle.
* `TopManifold.linearCombination_eq_of_forall_modTwoClass_ne_zero`: chains with local classes
  different from zero take the same values.
-/

open AlgebraicTopology CategoryTheory Set Topology

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X} {T : Set Y} {n : ℕ}

/-- The image of a cycle modulo two is a cycle modulo two. -/
theorem IsModTwoCycle.push {c : singularChain X (n + 1)} (hc : IsModTwoCycle S c) (f : C(X, Y))
    (h : MapsTo f S T) : IsModTwoCycle T (singularChainPush (n + 1) f c) := by
  obtain ⟨b, s, hs, e⟩ := hc
  refine ⟨singularChainPush n f b, singularChainPush n f s,
    singularChainPush_mem_singularChainsIn n f h hs, ?_⟩
  rw [singularChainBoundary_singularChainPush, e]
  exact (map_add _ _ _).trans (congrArg (· + _) (map_zsmul _ _ _))

/-- The sum of two cycles modulo two is a cycle modulo two. -/
theorem IsModTwoCycle.add {c c' : singularChain X (n + 1)} (hc : IsModTwoCycle S c)
    (hc' : IsModTwoCycle S c') : IsModTwoCycle S (c + c') := by
  obtain ⟨b, s, hs, e⟩ := hc
  obtain ⟨b', s', hs', e'⟩ := hc'
  refine ⟨b + b', s + s', add_mem hs hs', ?_⟩
  rw [map_add, e, e', smul_add]
  abel

/-- The difference of two cycles modulo two is a cycle modulo two. -/
theorem IsModTwoCycle.sub {c c' : singularChain X (n + 1)} (hc : IsModTwoCycle S c)
    (hc' : IsModTwoCycle S c') : IsModTwoCycle S (c - c') := by
  obtain ⟨b, s, hs, e⟩ := hc
  obtain ⟨b', s', hs', e'⟩ := hc'
  refine ⟨b - b', s - s', sub_mem hs hs', ?_⟩
  rw [map_sub, e, e', smul_sub]
  abel

/-- A chain with boundary in the subset is a cycle modulo two. -/
theorem IsModTwoCycle.of_boundary_mem {c : singularChain X (n + 1)}
    (hc : singularChainBoundary X (n + 1) c ∈ singularChainsIn X S n) : IsModTwoCycle S c :=
  ⟨0, singularChainBoundary X (n + 1) c, hc, by rw [smul_zero, zero_add]⟩

/-- A chain in the subset is a cycle modulo two. -/
theorem IsModTwoCycle.of_mem {c : singularChain X (n + 1)} (hc : c ∈ singularChainsIn X S (n + 1)) :
    IsModTwoCycle S c := by
  have h := singularChainBoundary_mem_singularChainsIn hc
  exact .of_boundary_mem h

/-- A sum of cycles modulo two is a cycle modulo two. -/
theorem IsModTwoCycle.sum {ι : Type*} (t : Finset ι) {c : ι → singularChain X (n + 1)}
    (h : ∀ i, IsModTwoCycle S (c i)) : IsModTwoCycle S (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact .of_mem (by rw [Finset.sum_empty]; exact zero_mem _)
  | insert i t hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

/-- The class of a sum is that of a term if the subset carries the other terms. -/
theorem modTwoClass_sum_eq {ι : Type*} [Fintype ι] {c : ι → singularChain X (n + 1)} (i : ι)
    (hi : IsModTwoCycle S (c i)) (h : ∀ j, j ≠ i → c j ∈ singularChainsIn X S (n + 1)) :
    modTwoClass S (n + 1) (∑ j, c j) = modTwoClass S (n + 1) (c i) := by
  classical
  have hs : (∑ j ∈ Finset.univ.erase i, c j) ∈ singularChainsIn X S (n + 1) :=
    Submodule.sum_mem _ fun j hj => h j (Finset.ne_of_mem_erase hj)
  have e : ∑ j, c j - c i = ∑ j ∈ Finset.univ.erase i, c j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
  have hc : IsModTwoCycle S (∑ j, c j) := .sum _ fun j => by
    by_cases hj : j = i
    · exact hj ▸ hi
    · exact .of_mem (h j hj)
  rw [← sub_eq_zero, ← modTwoClass_sub hc hi, e]
  exact modTwoClass_eq_zero_of_mem hs

/-- A continuous map of pairs sends the class modulo two of a chain to the class of its image. -/
theorem map_modTwoClass_push (f : C(X, Y)) (h : MapsTo f S T) {c : singularChain X (n + 1)}
    (hc : IsModTwoCycle S c) :
    (relativeHomology.map (ZMod 2) f (subset_univ S) (subset_univ T) (mapsTo_univ _ _) h
      (n + 1)).hom (modTwoClass S (n + 1) c) =
        modTwoClass T (n + 1) (singularChainPush (n + 1) f c) := by
  have h1 := hc.isCycle
  unfold modTwoClass
  rw [modTwoChain_apply] at h1
  rw [modTwoChain_apply, modTwoChain_apply]
  refine (relativeHomology.map_cycleClass (ZMod 2) (subset_univ S) (n + 1) f
    (subset_univ T) (mapsTo_univ _ _) h _ h1).trans ?_
  congr 2
  rw [← singularChainComplexB.changeCoeff_map, singularChainMap_symm_apply,
    singularChainMap_symm_apply, singularChainMap_symm_apply, ← singularChainPush_comp,
    ← singularChainPush_comp]
  rfl

/-- Every class modulo two is the class of an integral chain. -/
theorem exists_modTwoClass_eq
    (z : relativeHomology (ZMod 2) (univ : Set X) S (subset_univ S) (n + 1)) :
    ∃ c, IsModTwoCycle S c ∧ modTwoClass S (n + 1) c = z := by
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass (ZMod 2) (n + 1) z
  obtain ⟨c, rfl⟩ := modTwoChain_surjective x
  rw [isCycle_succ_iff, ← modTwoChain_singularChainBoundary] at hx
  exact ⟨c, exists_of_modTwoChain_eq_zero hx, rfl⟩

end AlgebraicTopology

namespace TopManifold

variable {W : Type} [TopologicalSpace W] {n : ℕ}

/-- **The value of a local cocycle.**  A local cocycle modulo two that is not exact has the value
one on every chain with a local class different from zero. -/
theorem linearCombination_eq_one_of_modTwoClass_ne_zero (hW : IsTopologicalManifold (n + 1) W)
    {x : W} (hx : x ∉ boundary (n + 1) W) {θ : singularCochain W (ZMod 2) (n + 1)}
    (hθ : θ ∈ relativeCocycles (ZMod 2) W (ZMod 2) {x}ᶜ (n + 1))
    (hn : θ ∉ relativeCoboundaries (ZMod 2) W (ZMod 2) {x}ᶜ (n + 1))
    {c : singularChain W (n + 1)} (hc : IsModTwoCycle ({x}ᶜ : Set W) c)
    (h : modTwoClass ({x}ᶜ : Set W) (n + 1) c ≠ 0) : Finsupp.linearCombination ℤ θ c = 1 := by
  have h2 : ∀ r : ZMod 2, r ≠ 0 → r = 1 := by decide
  refine h2 _ fun h0 => hn ?_
  refine mem_relativeCoboundaries_of_forall_linearCombination_eq_zero fun c' e s hs hc' => ?_
  have hc1 : IsModTwoCycle ({x}ᶜ : Set W) c' := ⟨e, s, hs, hc'⟩
  by_cases h' : modTwoClass ({x}ᶜ : Set W) (n + 1) c' = 0
  · exact linearCombination_eq_zero_of_modTwoClass_eq_zero hc1 h' hθ
  · have h3 := linearCombination_eq_zero_of_modTwoClass_eq_zero (hc1.sub hc)
      (by rw [modTwoClass_sub hc1 hc, eq_of_ne_zero_modTwo hW hx h' h, sub_self]) hθ
    rw [map_sub, h0, sub_zero] at h3
    exact h3

/-- **Chains with given local classes.**  Two chains which are cycles modulo two away from a compact
set, with local classes different from zero at its points, take the same values on the relative
cocycles modulo two of top degree. -/
theorem linearCombination_eq_of_forall_modTwoClass_ne_zero (hW : IsTopologicalManifold (n + 1) W)
    {K : Set W} (hK : IsCompact K) (hKb : ∀ x ∈ K, x ∉ boundary (n + 1) W)
    {θ : singularCochain W (ZMod 2) (n + 1)}
    (hθ : θ ∈ relativeCocycles (ZMod 2) W (ZMod 2) Kᶜ (n + 1))
    {c c' : singularChain W (n + 1)} (hc : IsModTwoCycle Kᶜ c) (hc' : IsModTwoCycle Kᶜ c')
    (h : ∀ x ∈ K, modTwoClass ({x}ᶜ : Set W) (n + 1) c ≠ 0)
    (h' : ∀ x ∈ K, modTwoClass ({x}ᶜ : Set W) (n + 1) c' ≠ 0) :
    Finsupp.linearCombination ℤ θ c = Finsupp.linearCombination ℤ θ c' := by
  have := hW.2.1
  have hs {x : W} (hx : x ∈ K) : Kᶜ ⊆ ({x}ᶜ : Set W) :=
    compl_subset_compl.2 (singleton_subset_iff.2 hx)
  have h0 : modTwoClass Kᶜ (n + 1) (c - c') = 0 := by
    refine (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts (ZMod 2)
      (fun y => ?_) hK).2 _ fun x hx => ?_
    · obtain ⟨Φ, hΦ⟩ := hW.exists_halfSpace_chart y
      exact ⟨Φ.source, fun v => Φ v, Φ.open_source, hΦ, Φ.isOpenEmbedding_restrict⟩
    · refine (map_modTwoClass (hs hx) (hc.sub hc')).trans ?_
      rw [modTwoClass_sub (hc.mono (hs hx)) (hc'.mono (hs hx)),
        eq_of_ne_zero_modTwo hW (hKb x hx) (h x hx) (h' x hx), sub_self]
  have h1 := linearCombination_eq_zero_of_modTwoClass_eq_zero (hc.sub hc') h0 hθ
  rwa [map_sub, sub_eq_zero] at h1

/-- Open embeddings keep local classes different from zero. -/
theorem modTwoClass_push_ne_zero {V : Type} [TopologicalSpace V] [T1Space W] (g : C(V, W))
    (hg : IsOpenEmbedding g) (v : V) {c : singularChain V (n + 1)}
    (hc : IsModTwoCycle ({v}ᶜ : Set V) c) (h : modTwoClass ({v}ᶜ : Set V) (n + 1) c ≠ 0) :
    modTwoClass ({g v}ᶜ : Set W) (n + 1) (singularChainPush (n + 1) g c) ≠ 0 := by
  have hm : MapsTo g ({v}ᶜ : Set V) ({g v}ᶜ : Set W) := fun u hu e => hu (hg.injective e)
  rw [← map_modTwoClass_push g hm hc]
  exact fun h0 => h ((homologyAlong.bijective_map_singleton_of_isOpenEmbedding (ZMod 2) g hg v
    isClosed_singleton hm (n + 1)).1 (h0.trans (map_zero _).symm))

end TopManifold
