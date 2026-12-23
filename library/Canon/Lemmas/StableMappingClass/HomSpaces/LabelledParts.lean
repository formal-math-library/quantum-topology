import Canon.Lemmas.StableMappingClass.HomSpaces.SequentialColimit

/-!
# Ladders of simplicial sets made of parts

When a simplicial set is the disjoint union of parts its chains, cycles and boundaries split over
the parts.  For a ladder of such simplicial sets whose maps send different parts to different
parts, the map of unions is an isomorphism in homology as soon as in each degree every part
lands, at some later stage, in parts between which it is one.

## Main definitions

* `StableMappingClass.HomSpaces.IsPartition ι`
* `StableMappingClass.HomSpaces.IsHomologyIsoIn k n f`
* `StableMappingClass.HomSpaces.partChains`

## Main results

* `StableMappingClass.HomSpaces.IsPartition.exists_cycles`
* `StableMappingClass.HomSpaces.isHomologyIso_of_parts`
-/

universe u v v'

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace StableMappingClass.HomSpaces

variable {k : Type u} [CommRing k]

/-- The maps exhibit their target as the disjoint union of their sources. -/
def IsPartition {α : Type v} {Q : α → SSet.{u}} {K : SSet.{u}} (ι : ∀ a, Q a ⟶ K) : Prop :=
  ∀ l, Function.Bijective fun p : Σ a, (Q a).obj l => (ι p.1).app l p.2

/-- A map induces an isomorphism in homology of one degree. -/
def IsHomologyIsoIn (k : Type u) [CommRing k] (n : ℕ) {P P' : SSet.{u}} (f : P ⟶ P') : Prop :=
  (∀ c : Chains k P' n, IsCycle c → ∃ z, IsCycle z ∧ ∃ e,
    c - chainMap f n z = chainBoundary n e) ∧
  ∀ z : Chains k P n, IsCycle z → ∀ e, chainMap f n z = chainBoundary n e →
    ∃ e', z = chainBoundary n e'

variable {α : Type v} {Q : α → SSet.{u}} {K : SSet.{u}} {ι : ∀ a, Q a ⟶ K}

/-- The part of a chain in one of the parts. -/
def partChains (h : IsPartition ι) (a : α) (n : ℕ) : Chains k K n →ₗ[k] Chains k (Q a) n :=
  Finsupp.lcomapDomain ((ι a).app (op ⦋n⦌)) fun q q' e =>
    eq_of_heq (Sigma.mk.inj ((h _).1 (a₁ := ⟨a, q⟩) (a₂ := ⟨a, q'⟩) e)).2

namespace IsPartition

variable (h : IsPartition ι)

/-- The part of a chain of that part is itself. -/
theorem partChains_chainMap (a : α) (n : ℕ) (z : Chains k (Q a) n) :
    partChains h a n (chainMap (ι a) n z) = z :=
  Finsupp.comapDomain_mapDomain _ (fun q q' e =>
    eq_of_heq (Sigma.mk.inj ((h _).1 (a₁ := ⟨a, q⟩) (a₂ := ⟨a, q'⟩) e)).2) z

/-- The part of a chain of another part vanishes. -/
theorem partChains_chainMap_of_ne {a b : α} (hab : b ≠ a) (n : ℕ) (z : Chains k (Q b) n) :
    partChains h a n (chainMap (ι b) n z) = 0 := by
  ext q
  change (Finsupp.mapDomain ((ι b).app (op ⦋n⦌)) z) ((ι a).app (op ⦋n⦌) q) = 0
  refine Finsupp.mapDomain_of_notMem_range z _ ?_
  rintro ⟨q', he⟩
  exact hab (Sigma.mk.inj ((h _).1 (a₁ := ⟨b, q'⟩) (a₂ := ⟨a, q⟩) he)).1

/-- Taking a part commutes with boundaries. -/
theorem partChains_chainBoundary (a : α) (n : ℕ) (c : Chains k K (n + 1)) :
    partChains h a n (chainBoundary n c) = chainBoundary n (partChains h a (n + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single x r =>
    obtain ⟨⟨b, q⟩, rfl⟩ := (h _).2 x
    have e : Finsupp.single ((ι b).app _ q) r =
        chainMap (ι b) (n + 1) (Finsupp.single q r) := Finsupp.mapDomain_single.symm
    rw [e, ← chainMap_chainBoundary]
    by_cases hab : b = a
    · subst hab
      rw [partChains_chainMap, partChains_chainMap]
    · rw [partChains_chainMap_of_ne h hab, partChains_chainMap_of_ne h hab, map_zero]

/-- The parts of a cycle are cycles. -/
theorem isCycle_partChains (a : α) {n : ℕ} {c : Chains k K n} (hc : IsCycle c) :
    IsCycle (partChains h a n c) := by
  cases n with
  | zero => trivial
  | succ n =>
    rw [isCycle_succ_iff] at hc ⊢
    rw [← h.partChains_chainBoundary, hc, map_zero]

/-- A chain is the finite sum of its parts. -/
theorem exists_sum_parts (n : ℕ) (c : Chains k K n) :
    ∃ s : Finset α, c = ∑ a ∈ s, chainMap (ι a) n (partChains h a n c) := by
  classical
  suffices H : ∃ s : Finset α, (∀ a ∉ s, partChains h a n c = 0) ∧
      c = ∑ a ∈ s, chainMap (ι a) n (partChains h a n c) from H.imp fun _ hs => hs.2
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨∅, fun a _ => map_zero _, by simp⟩
  | single x r =>
    obtain ⟨⟨b, q⟩, rfl⟩ := (h _).2 x
    have e : Finsupp.single ((ι b).app _ q) r = chainMap (ι b) n (Finsupp.single q r) :=
      Finsupp.mapDomain_single.symm
    refine ⟨{b}, fun a ha => ?_, ?_⟩
    · rw [e, partChains_chainMap_of_ne h fun hba => ha (Finset.mem_singleton.2 hba.symm)]
    · rw [Finset.sum_singleton, e, partChains_chainMap]
  | add x y hx hy =>
    obtain ⟨s, hs, hx⟩ := hx
    obtain ⟨t, ht, hy⟩ := hy
    refine ⟨s ∪ t, fun a ha => ?_, ?_⟩
    · rw [map_add, hs a fun h' => ha (Finset.mem_union_left _ h'),
        ht a fun h' => ha (Finset.mem_union_right _ h'), add_zero]
    · simp only [map_add, Finset.sum_add_distrib]
      conv_lhs => rw [hx, hy]
      congr 1
      · exact Finset.sum_subset Finset.subset_union_left fun a _ ha => by rw [hs a ha, map_zero]
      · exact Finset.sum_subset Finset.subset_union_right fun a _ ha => by rw [ht a ha, map_zero]

include h in
/-- A cycle is a finite sum of cycles of parts. -/
theorem exists_cycles {n : ℕ} {c : Chains k K n} (hc : IsCycle c) :
    ∃ (s : Finset α) (z : ∀ a, Chains k (Q a) n), (∀ a, IsCycle (z a)) ∧
      c = ∑ a ∈ s, chainMap (ι a) n (z a) := by
  obtain ⟨s, hs⟩ := h.exists_sum_parts n c
  exact ⟨s, _, fun a => h.isCycle_partChains a hc, hs⟩

end IsPartition

variable {X Y : ℕ ⥤ SSet.{u}} {α : ℕ → Type v} {β : ℕ → Type v'}
  {Q : ∀ i, α i → SSet.{u}} {R : ∀ i, β i → SSet.{u}}
  {ι : ∀ i a, Q i a ⟶ X.obj i} {ι' : ∀ i b, R i b ⟶ Y.obj i}

/-- **Ladders made of parts.**  If different parts go to different parts, every cycle of a part of
the target is eventually hit up to boundaries and every cycle of a part of the source with
bounding image eventually bounds, the map of unions is an isomorphism in homology. -/
theorem isHomologyIso_of_parts {c : Cocone X} {d : Cocone Y} (hc : IsExhausting c)
    (hd : IsExhausting d) (τ : X ⟶ Y) (g : c.pt ⟶ d.pt)
    (hg : ∀ i, c.ι.app i ≫ g = τ.app i ≫ d.ι.app i)
    (hQ : ∀ i, IsPartition (ι i)) (hR : ∀ i, IsPartition (ι' i))
    (σ : ∀ i, α i → β i) (hσ : ∀ i, Function.Injective (σ i))
    (τp : ∀ i a, Q i a ⟶ R i (σ i a)) (hτp : ∀ i a, ι i a ≫ τ.app i = τp i a ≫ ι' i (σ i a))
    (hsurj : ∀ n i b (z : Chains k (R i b) n), IsCycle z → ∃ (j : ℕ) (h : i ≤ j),
      ∃ w, IsCycle w ∧ ∃ e,
        chainMap (Y.map (homOfLE h)) n (chainMap (ι' i b) n z) - chainMap (τ.app j) n w =
          chainBoundary n e)
    (hinj : ∀ n i a (w : Chains k (Q i a) n), IsCycle w → ∀ e,
      chainMap (τp i a) n w = chainBoundary n e →
        ∃ (j : ℕ) (h : i ≤ j) (e' : Chains k _ (n + 1)),
          chainMap (X.map (homOfLE h)) n (chainMap (ι i a) n w) = chainBoundary n e') :
    IsHomologyIso k g := by
  classical
  refine isHomologyIso_of_eventually hc hd τ g hg (fun n i z hz => ?_) fun n i w hw e he => ?_
  · obtain ⟨s, zs, hzs, rfl⟩ := (hR i).exists_cycles hz
    clear hz
    induction s using Finset.induction_on with
    | empty => exact ⟨i, le_rfl, 0, isRelCycle_of_mem (Submodule.zero_mem _), 0, by simp⟩
    | insert b s hb ih =>
      obtain ⟨j, h, w, hw, e, he⟩ := ih
      obtain ⟨j', h', w', hw', e', he'⟩ := hsurj n i b (zs b) (hzs b)
      let m := homOfLE (le_max_left j j')
      let m' := homOfLE (le_max_right j j')
      refine ⟨max j j', h.trans (le_max_left j j'),
        chainMap (X.map m) n w + chainMap (X.map m') n w',
        sub_neg_eq_add (chainMap (X.map m) n w) (chainMap (X.map m') n w') ▸
          (isCycle_chainMap _ hw).sub (zero_sub (chainMap (X.map m') n w') ▸
            (isRelCycle_of_mem (Submodule.zero_mem _)).sub (isCycle_chainMap _ hw')),
        chainMap (Y.map m) _ e + chainMap (Y.map m') _ e', ?_⟩
      have hnat : ∀ {a b : ℕ} (q : a ⟶ b) (x : Chains k (X.obj a) n),
          chainMap (τ.app b) n (chainMap (X.map q) n x) =
            chainMap (Y.map q) n (chainMap (τ.app a) n x) := fun q x => by
        rw [← chainMap_comp, τ.naturality, chainMap_comp]
      rw [map_add (chainBoundary n), ← chainMap_chainBoundary, ← chainMap_chainBoundary, ← he,
        ← he', map_sub, map_sub, chainMap_map_map, chainMap_map_map, ← hnat, ← hnat,
        Finset.sum_insert hb, map_add, map_add]
      abel
  · obtain ⟨s, ws, hws, rfl⟩ := (hQ i).exists_cycles hw
    clear hw
    have hpart : ∀ a ∈ s, ∃ e', chainMap (τp i a) n (ws a) = chainBoundary n e' := by
      intro a ha
      have hsum : chainMap (τ.app i) n (∑ a ∈ s, chainMap (ι i a) n (ws a)) =
          ∑ a ∈ s, chainMap (ι' i (σ i a)) n (chainMap (τp i a) n (ws a)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [← chainMap_comp, hτp, chainMap_comp]
      rw [hsum] at he
      have hpc := congrArg (partChains (hR i) (σ i a) n) he
      rw [map_sum, Finset.sum_eq_single_of_mem a ha fun b _ hb =>
        (hR i).partChains_chainMap_of_ne (fun e => hb (hσ i e)) n _,
        (hR i).partChains_chainMap, (hR i).partChains_chainBoundary] at hpc
      exact ⟨_, hpc⟩
    clear he
    induction s using Finset.induction_on with
    | empty => exact ⟨i, le_rfl, 0, by simp⟩
    | insert a s ha ih =>
      obtain ⟨j, h, e₁, he₁⟩ := ih fun b hb => hpart b (Finset.mem_insert_of_mem hb)
      obtain ⟨e₀, he₀⟩ := hpart a (Finset.mem_insert_self a s)
      obtain ⟨j', h', e₂, he₂⟩ := hinj n i a (ws a) (hws a) e₀ he₀
      refine ⟨max j j', h.trans (le_max_left j j'),
        chainMap (X.map (homOfLE (le_max_left j j'))) _ e₁ +
          chainMap (X.map (homOfLE (le_max_right j j'))) _ e₂, ?_⟩
      rw [map_add (chainBoundary n), ← chainMap_chainBoundary, ← chainMap_chainBoundary, ← he₁,
        ← he₂, chainMap_map_map, chainMap_map_map, Finset.sum_insert ha, map_add, add_comm]

end StableMappingClass.HomSpaces
