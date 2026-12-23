/-
Relative cocycles of top degree modulo two of a compact manifold.
-/
import Canon.Lemmas.SingularCohomology.ModTwoPairing
import Canon.Lemmas.TopManifold.ModTwoFundamental.Detect
import Canon.Lemmas.TopManifold.ModTwoFundamental.LocalClass

/-!
# Relative cocycles of top degree modulo two

A relative cocycle modulo two of top degree of a compact manifold `W` is a relative coboundary if it
has the value zero on the parts of a fundamental chain in the clopen sets of `W`.  Every relative
cycle modulo two is homologous to such a part, as both have the same local classes.

## Main definitions

* `AlgebraicTopology.chainPart`: the part of a chain in a subset.

## Main results

* `TopManifold.mem_relativeCoboundaries_of_forall_isClopen`
* `TopManifold.mem_relativeCoboundaries_of_forall_cup_zero`
-/

open CategoryTheory Simplicial

universe u v

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

section Part

open Classical in
/-- The part of a chain of simplices whose vertices lie in the set `U`. -/
def chainPart (U : Set X) {n : ℕ} (z : singularChain X n) : singularChain X n :=
  z.filter fun σ => ∀ t, SingularSimplex.toMap σ t ∈ U

variable {U : Set X} (hU : IsClopen U) {n : ℕ}

include hU in
/-- A simplex lies in a clopen set or in its complement. -/
theorem forall_toMap_mem_or (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (∀ t, SingularSimplex.toMap σ t ∈ U) ∨ ∀ t, SingularSimplex.toMap σ t ∈ Uᶜ := by
  have hc : IsPreconnected (Set.range (SingularSimplex.toMap σ)) :=
    isPreconnected_range (SingularSimplex.toMap σ).continuous
  by_cases h : ∃ t, SingularSimplex.toMap σ t ∈ U
  · obtain ⟨t, ht⟩ := h
    exact Or.inl fun s => hc.subset_isClopen hU ⟨_, ⟨t, rfl⟩, ht⟩ ⟨s, rfl⟩
  · exact Or.inr fun s hs => h ⟨s, hs⟩

/-- The part of a chain in `U` is carried by `U`. -/
theorem chainPart_mem (z : singularChain X n) : chainPart U z ∈ singularChainsIn X U n := by
  classical
  rw [mem_singularChainsIn_iff]
  intro σ hσ
  rw [chainPart, Finsupp.support_filter, Finset.mem_filter] at hσ
  exact hσ.2

include hU in
/-- The rest of a chain is carried by the complement of a clopen set. -/
theorem sub_chainPart_mem (z : singularChain X n) :
    z - chainPart U z ∈ singularChainsIn X Uᶜ n := by
  classical
  rw [mem_singularChainsIn_iff]
  intro σ hσ
  refine (forall_toMap_mem_or hU σ).resolve_left fun h => Finsupp.mem_support_iff.1 hσ ?_
  rw [Finsupp.sub_apply, chainPart, Finsupp.filter_apply_pos _ _ h, sub_self]

include hU in
/-- The part of a relative cycle in a clopen set is a relative cycle. -/
theorem boundary_chainPart_mem {S : Set X} {z : singularChain X n}
    (hz : singularChainBoundary X n z ∈ singularChainsIn X S (n - 1)) :
    singularChainBoundary X n (chainPart U z) ∈ singularChainsIn X S (n - 1) := by
  have h1 := singularChainBoundary_mem_singularChainsIn (chainPart_mem (U := U) z)
  have h2 := singularChainBoundary_mem_singularChainsIn (sub_chainPart_mem hU z)
  rw [mem_singularChainsIn_iff] at h1 h2 hz ⊢
  intro τ hτ
  refine hz τ (Finsupp.mem_support_iff.2 ?_)
  have h0 : singularChainBoundary X n (z - chainPart U z) τ = 0 := by
    by_contra h
    exact h2 τ (Finsupp.mem_support_iff.2 h) (Classical.arbitrary _) (h1 τ hτ _)
  rw [map_sub, Finsupp.sub_apply, sub_eq_zero] at h0
  rw [h0]
  exact Finsupp.mem_support_iff.1 hτ

variable (R : Type v) [CommRing R]

open Classical in
/-- The cochain of degree zero with value one on the points of `U` and zero elsewhere. -/
def partCochain (U : Set X) : singularCochain X R 0 :=
  fun σ => if ∀ t, SingularSimplex.toMap σ t ∈ U then 1 else 0

include hU in
/-- It is a cocycle for a clopen set. -/
theorem partCochain_mem : partCochain R U ∈ singularCocyclesB R X R 0 := by
  refine LinearMap.mem_ker.2 (funext fun σ => ?_)
  have hface : ∀ i, ∀ t, ∃ s, SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) t =
      SingularSimplex.toMap σ s := fun i t => by
    exact ⟨_, rfl⟩
  rw [singularCoboundary_apply, Fin.sum_univ_two]
  rcases forall_toMap_mem_or hU σ with h | h
  · have h' : ∀ i : Fin 2, partCochain R U ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) = 1 :=
      fun i => if_pos fun t => by obtain ⟨s, hs⟩ := hface i t; rw [hs]; exact h s
    simp [h']
  · have h' : ∀ i : Fin 2, partCochain R U ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) = 0 :=
      fun i => if_neg fun h0 => by
        obtain ⟨s, hs⟩ := hface i (Classical.arbitrary _)
        exact h s (hs ▸ h0 _)
    simp [h']

include hU in
/-- The value of a cochain on the part in `U`. -/
theorem linearCombination_chainPart (β : singularCochain X R n) (z : singularChain X n) :
    Finsupp.linearCombination ℤ β (chainPart U z) = Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul R R) 0 n n (partCochain R U) β) z := by
  classical
  induction z using Finsupp.induction_linear with
  | zero =>
    rw [chainPart, Finsupp.filter_zero, map_zero, map_zero]
  | add z z' hz hz' =>
    rw [map_add, ← hz, ← hz', ← map_add, chainPart, Finsupp.filter_add]
    rfl
  | single σ a =>
    have hback : (TopCat.toSSet.obj (TopCat.of X)).map (backFace n n).op σ = σ := by
      have hid : backFace n n = 𝟙 ⦋n⦌ := simplexHom_ext_val _ _ fun i =>
        Nat.sub_sub_self (Nat.lt_succ_iff.1 i.isLt)
      rw [hid, op_id, CategoryTheory.Functor.map_id]
      rfl
    have hfront : ∀ t, ∃ s, SingularSimplex.toMap
        ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 0 n).op σ) t =
          SingularSimplex.toMap σ s := fun t => ⟨_, rfl⟩
    rw [Finsupp.linearCombination_single, cochainCupAux_apply, hback, LinearMap.mul_apply']
    rcases forall_toMap_mem_or hU σ with h | h
    · have h1 : partCochain R U ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 0 n).op σ) = 1 :=
        if_pos fun t => by obtain ⟨s, hs⟩ := hfront t; rw [hs]; exact h s
      rw [h1, one_mul, chainPart, Finsupp.filter_single_of_pos _ h,
        Finsupp.linearCombination_single]
    · have h1 : partCochain R U ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 0 n).op σ) = 0 :=
        if_neg fun h0 => by
          obtain ⟨s, hs⟩ := hfront (Classical.arbitrary _)
          exact h s (hs ▸ h0 _)
      rw [h1, zero_mul, smul_zero, chainPart, Finsupp.filter_single_of_neg _ fun h0 =>
        h (Classical.arbitrary _) (h0 _), map_zero]

end Part

end AlgebraicTopology

namespace TopManifold

open AlgebraicTopology

/-- A relative cocycle of top degree modulo two is a relative coboundary if it has the value zero on
the parts of a fundamental chain in all clopen sets. -/
theorem mem_relativeCoboundaries_of_forall_isClopen {W : Type} [TopologicalSpace W]
    [CompactSpace W] {n : ℕ} (hW : IsTopologicalManifold (n + 1) W) {z : singularChain W (n + 1)}
    (hz : singularChainBoundary W (n + 1) z ∈ singularChainsIn W (boundary (n + 1) W) n)
    (hz1 : ∀ x ∉ boundary (n + 1) W, ∀ θ ∈ relativeCocycles (ZMod 2) W (ZMod 2) {x}ᶜ (n + 1),
      θ ∉ relativeCoboundaries (ZMod 2) W (ZMod 2) {x}ᶜ (n + 1) →
        Finsupp.linearCombination ℤ θ z = 1)
    {β : singularCochain W (ZMod 2) (n + 1)}
    (hβ : β ∈ relativeCocycles (ZMod 2) W (ZMod 2) (boundary (n + 1) W) (n + 1))
    (h : ∀ U : Set W, IsClopen U → Finsupp.linearCombination ℤ β (chainPart U z) = 0) :
    β ∈ relativeCoboundaries (ZMod 2) W (ZMod 2) (boundary (n + 1) W) (n + 1) := by
  refine mem_relativeCoboundaries_of_forall_linearCombination_eq_zero fun c b s hs hc => ?_
  have hc2 : IsModTwoCycle (boundary (n + 1) W) c := ⟨b, s, hs, hc⟩
  obtain ⟨U, hU, hδ⟩ := exists_isClopen_pairRestriction_eq_zero_iff (ZMod 2) hW
    (modTwoClass (boundary (n + 1) W) (n + 1) c)
  have hzU : singularChainBoundary W (n + 1) (chainPart U z) ∈
      singularChainsIn W (boundary (n + 1) W) n := boundary_chainPart_mem (n := n + 1) hU hz
  have hzU2 : IsModTwoCycle (boundary (n + 1) W) (chainPart U z) :=
    ⟨0, _, hzU, by rw [smul_zero, zero_add]⟩
  have hcU2 : IsModTwoCycle (boundary (n + 1) W) (c - chainPart U z) :=
    ⟨b, _, Submodule.sub_mem _ hs hzU, by rw [map_sub, hc, add_sub_assoc]⟩
  have h0 : modTwoClass (boundary (n + 1) W) (n + 1) (c - chainPart U z) = 0 := by
    refine eq_zero_of_forall_pairRestriction_eq_zero (ZMod 2) hW _ fun x hx => ?_
    have hsx : boundary (n + 1) W ⊆ {x}ᶜ := Set.subset_compl_singleton_iff.2 hx
    rw [modTwoClass_sub hc2 hzU2, map_sub, sub_eq_zero]
    have e2 : (pairRestriction (ZMod 2) (boundary (n + 1) W) x hx).hom
        (modTwoClass (boundary (n + 1) W) (n + 1) (chainPart U z)) =
          modTwoClass {x}ᶜ (n + 1) (chainPart U z) :=
      map_modTwoClass hsx hzU2
    by_cases hxU : x ∈ U
    · refine eq_of_ne_zero_modTwo hW hx (fun h => (hδ x hx).1 h hxU) ?_
      have hzx : singularChainBoundary W (n + 1) z ∈ singularChainsIn W ({x}ᶜ : Set W) n :=
        singularChainsIn_mono hsx n hz
      have h1 := modTwoClass_sub (S := ({x}ᶜ : Set W)) (c := z) (c' := chainPart U z)
        ⟨0, _, hzx, by rw [smul_zero, zero_add]⟩
        ⟨0, _, singularChainsIn_mono hsx n hzU, by rw [smul_zero, zero_add]⟩
      rw [modTwoClass_eq_zero_of_mem (singularChainsIn_mono (Set.subset_compl_singleton_iff.2
        (Set.notMem_compl_iff.2 hxU)) _ (sub_chainPart_mem hU z)), eq_comm, sub_eq_zero] at h1
      rw [e2, ← h1]
      exact modTwoClass_ne_zero hW hx hzx (hz1 x hx)
    · rw [(hδ x hx).2 hxU, e2, modTwoClass_eq_zero_of_mem]
      exact singularChainsIn_mono (Set.subset_compl_singleton_iff.2 hxU) _ (chainPart_mem z)
  have h1 := linearCombination_eq_zero_of_modTwoClass_eq_zero hcU2 h0 hβ
  rwa [map_sub, h U hU, sub_zero] at h1

/-- A relative cocycle of top degree modulo two of a compact `4`-manifold is a relative coboundary
if its products with the cocycles of degree zero have the value zero on a fundamental chain. -/
theorem mem_relativeCoboundaries_of_forall_cup_zero {W : Type} [TopologicalSpace W]
    [CompactSpace W] (hW : IsTopologicalManifold 4 W) {z : singularChain W 4}
    (hz : singularChainBoundary W 4 z ∈ singularChainsIn W (boundary 4 W) 3)
    (hz1 : ∀ x ∉ boundary 4 W, ∀ θ ∈ relativeCocycles (ZMod 2) W (ZMod 2) {x}ᶜ 4,
      θ ∉ relativeCoboundaries (ZMod 2) W (ZMod 2) {x}ᶜ 4 → Finsupp.linearCombination ℤ θ z = 1)
    {β : singularCochain W (ZMod 2) 4}
    (hβ : β ∈ relativeCocycles (ZMod 2) W (ZMod 2) (boundary 4 W) 4)
    (h : ∀ e ∈ singularCocyclesB (ZMod 2) W (ZMod 2) 0, Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 0 4 e β) z = 0) :
    β ∈ relativeCoboundaries (ZMod 2) W (ZMod 2) (boundary 4 W) 4 :=
  mem_relativeCoboundaries_of_forall_isClopen (n := 3) hW hz hz1 hβ fun _ hU =>
    (linearCombination_chainPart hU (ZMod 2) β z).trans (h _ (partCochain_mem hU (ZMod 2)))

end TopManifold
