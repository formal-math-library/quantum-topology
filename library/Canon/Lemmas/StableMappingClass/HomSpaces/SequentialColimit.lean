import Canon.Lemmas.StableMappingClass.GroupCompletion.HomologyIso
import Mathlib.CategoryTheory.Limits.Cones

/-!
# Homology of sequential unions

A cocone on a sequence of simplicial sets is exhausting when every simplex comes from a stage and
two simplices of a stage that agree at the end agree at a later stage, as for colimits.  A map of
sequences that is eventually an isomorphism in homology on cycles induces an isomorphism in
homology between the unions.

## Main definitions

* `StableMappingClass.HomSpaces.IsExhausting c`

## Main results

* `StableMappingClass.HomSpaces.isHomologyIso_of_eventually`
-/

universe u

open CategoryTheory Limits Simplicial Opposite

namespace StableMappingClass.HomSpaces

variable {k : Type u} [CommRing k] {X Y : ℕ ⥤ SSet.{u}}

/-- Every simplex of the point of the cocone comes from a stage, and simplices of a stage that
become equal become equal at a later stage. -/
def IsExhausting (c : Cocone X) : Prop :=
  (∀ l (x : c.pt.obj l), ∃ i y, (c.ι.app i).app l y = x) ∧
    ∀ l i (y y' : (X.obj i).obj l), (c.ι.app i).app l y = (c.ι.app i).app l y' →
      ∃ (j : ℕ) (h : i ≤ j), (X.map (homOfLE h)).app l y = (X.map (homOfLE h)).app l y'

/-- The maps of chains along a sequence compose. -/
theorem chainMap_map_map {i j j' : ℕ} (h : i ≤ j) (h' : j ≤ j') (n : ℕ)
    (y : Chains k (X.obj i) n) :
    chainMap (X.map (homOfLE h')) n (chainMap (X.map (homOfLE h)) n y) =
      chainMap (X.map (homOfLE (h.trans h'))) n y := by
  rw [← chainMap_comp, ← Functor.map_comp, homOfLE_comp]

/-- The maps into the cocone are compatible on chains. -/
theorem chainMap_ι (c : Cocone X) {i j : ℕ} (h : i ≤ j) (n : ℕ) (y : Chains k (X.obj i) n) :
    chainMap (c.ι.app j) n (chainMap (X.map (homOfLE h)) n y) = chainMap (c.ι.app i) n y := by
  rw [← chainMap_comp, c.w]

namespace IsExhausting

variable {c : Cocone X}

/-- Every chain comes from a stage. -/
theorem exists_chain (hc : IsExhausting c) {n : ℕ} (x : Chains k c.pt n) :
    ∃ i y, chainMap (c.ι.app i) n y = x := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, map_zero _⟩
  | single a r =>
    obtain ⟨i, y, rfl⟩ := hc.1 _ a
    exact ⟨i, Finsupp.single y r, Finsupp.mapDomain_single⟩
  | add a b ha hb =>
    obtain ⟨i, y, rfl⟩ := ha
    obtain ⟨j, y', rfl⟩ := hb
    refine ⟨max i j, chainMap (X.map (homOfLE (le_max_left i j))) n y +
      chainMap (X.map (homOfLE (le_max_right i j))) n y', ?_⟩
    rw [map_add, chainMap_ι, chainMap_ι]

/-- A chain that vanishes at the end vanishes at a later stage. -/
theorem exists_map_eq_zero (hc : IsExhausting c) {n i : ℕ} (y : Chains k (X.obj i) n)
    (hy : chainMap (c.ι.app i) n y = 0) :
    ∃ (j : ℕ) (h : i ≤ j), chainMap (X.map (homOfLE h)) n y = 0 := by
  classical
  -- a stage at which all identifications within the support have happened
  have key : ∀ P : Finset ((X.obj i).obj (op ⦋n⦌) × (X.obj i).obj (op ⦋n⦌)),
      ∃ (j : ℕ) (h : i ≤ j), ∀ p ∈ P, (c.ι.app i).app _ p.1 = (c.ι.app i).app _ p.2 →
        (X.map (homOfLE h)).app _ p.1 = (X.map (homOfLE h)).app _ p.2 := by
    intro P
    induction P using Finset.induction_on with
    | empty => exact ⟨i, le_rfl, fun p hp => absurd hp (Finset.notMem_empty p)⟩
    | insert p P _ ih =>
      obtain ⟨j, h, hj⟩ := ih
      by_cases hp : (c.ι.app i).app _ p.1 = (c.ι.app i).app _ p.2
      · obtain ⟨j', h', hj'⟩ := hc.2 _ i _ _ hp
        refine ⟨max j j', h.trans (le_max_left j j'), fun q hq he => ?_⟩
        rcases Finset.mem_insert.1 hq with rfl | hq
        · rw [← homOfLE_comp h' (le_max_right j j'), Functor.map_comp]
          exact congrArg ((X.map (homOfLE (le_max_right j j'))).app _) hj'
        · rw [← homOfLE_comp h (le_max_left j j'), Functor.map_comp]
          exact congrArg ((X.map (homOfLE (le_max_left j j'))).app _) (hj q hq he)
      · refine ⟨j, h, fun q hq he => ?_⟩
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact absurd he hp
        · exact hj q hq he
  obtain ⟨j, h, hj⟩ := key (y.support ×ˢ y.support)
  refine ⟨j, h, ?_⟩
  set S : Set ((X.obj j).obj (op ⦋n⦌)) :=
    (X.map (homOfLE h)).app (op ⦋n⦌) '' (y.support : Set _)
  have hinj : Set.InjOn ((c.ι.app j).app (op ⦋n⦌)) S := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ he
    have hw : ∀ x, (c.ι.app j).app (op ⦋n⦌) ((X.map (homOfLE h)).app _ x) =
        (c.ι.app i).app _ x := fun x =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (c.w (homOfLE h)) (op ⦋n⦌)) x
    rw [hw, hw] at he
    exact hj (a, b) (Finset.mem_product.2 ⟨ha, hb⟩) he
  have hsupp : ↑(chainMap (X.map (homOfLE h)) n y).support ⊆ S := by
    intro x hx
    have := Finsupp.mapDomain_support hx
    simpa [S] using this
  exact Finsupp.mapDomain_injOn S hinj hsupp (by simp)
    ((chainMap_ι c h n y).trans (hy.trans (map_zero (chainMap (k := k) (c.ι.app j) n)).symm))

/-- Every cycle comes from a cycle of a stage. -/
theorem exists_cycle (hc : IsExhausting c) {n : ℕ} (x : Chains k c.pt n) (hx : IsCycle x) :
    ∃ i y, IsCycle y ∧ chainMap (c.ι.app i) n y = x := by
  obtain ⟨i, y, rfl⟩ := hc.exists_chain x
  cases n with
  | zero => exact ⟨i, y, trivial, rfl⟩
  | succ n =>
    rw [isCycle_succ_iff, ← chainMap_chainBoundary] at hx
    obtain ⟨j, h, hj⟩ := hc.exists_map_eq_zero _ hx
    refine ⟨j, chainMap (X.map (homOfLE h)) _ y, ?_, chainMap_ι c h _ y⟩
    rw [isCycle_succ_iff, ← chainMap_chainBoundary, hj]

/-- A boundary at the end is a boundary at a later stage. -/
theorem exists_boundary (hc : IsExhausting c) {n i : ℕ} (y : Chains k (X.obj i) n)
    {e : Chains k c.pt (n + 1)} (he : chainMap (c.ι.app i) n y = chainBoundary n e) :
    ∃ (j : ℕ) (h : i ≤ j) (e' : Chains k (X.obj j) (n + 1)),
      chainMap (X.map (homOfLE h)) n y = chainBoundary n e' := by
  obtain ⟨i', e', rfl⟩ := hc.exists_chain e
  obtain ⟨j, h, hj⟩ := hc.exists_map_eq_zero
    (chainMap (X.map (homOfLE (le_max_left i i'))) n y -
      chainBoundary n (chainMap (X.map (homOfLE (le_max_right i i'))) _ e')) (by
    rw [map_sub, chainMap_chainBoundary, chainMap_ι, chainMap_ι, he, sub_self])
  refine ⟨j, (le_max_left i i').trans h,
    chainMap (X.map (homOfLE ((le_max_right i i').trans h))) _ e', ?_⟩
  rw [map_sub, sub_eq_zero, chainMap_map_map, chainMap_chainBoundary, chainMap_map_map] at hj
  exact hj

end IsExhausting

/-- **A map of sequences that is eventually an isomorphism in homology induces one on the
unions.** -/
theorem isHomologyIso_of_eventually {c : Cocone X} {d : Cocone Y} (hc : IsExhausting c)
    (hd : IsExhausting d) (τ : X ⟶ Y) (g : c.pt ⟶ d.pt)
    (hg : ∀ i, c.ι.app i ≫ g = τ.app i ≫ d.ι.app i)
    (hsurj : ∀ n i (z : Chains k (Y.obj i) n), IsCycle z → ∃ (j : ℕ) (h : i ≤ j),
      ∃ w, IsCycle w ∧ ∃ e, chainMap (Y.map (homOfLE h)) n z - chainMap (τ.app j) n w =
        chainBoundary n e)
    (hinj : ∀ n i (w : Chains k (X.obj i) n), IsCycle w → ∀ e,
      chainMap (τ.app i) n w = chainBoundary n e → ∃ (j : ℕ) (h : i ≤ j) (e' : Chains k _ (n + 1)),
        chainMap (X.map (homOfLE h)) n w = chainBoundary n e') :
    IsHomologyIso k g := by
  have hsq : ∀ i n (w : Chains k (X.obj i) n),
      chainMap g n (chainMap (c.ι.app i) n w) =
        chainMap (d.ι.app i) n (chainMap (τ.app i) n w) := fun i n w => by
    rw [← chainMap_comp, hg, chainMap_comp]
  refine ⟨fun n x hx => ?_, fun n x hx e he => ?_⟩
  · obtain ⟨i, z, hz, rfl⟩ := hd.exists_cycle x hx
    obtain ⟨j, h, w, hw, e, he⟩ := hsurj n i z hz
    refine ⟨chainMap (c.ι.app j) n w, isCycle_chainMap _ hw, chainMap (d.ι.app j) _ e, ?_⟩
    rw [hsq, ← chainMap_ι d h, ← map_sub, he, chainMap_chainBoundary]
  · obtain ⟨i, w, hw, rfl⟩ := hc.exists_cycle x hx
    rw [hsq] at he
    obtain ⟨j, h, e', he'⟩ := hd.exists_boundary _ he
    have hnat : chainMap (Y.map (homOfLE h)) n (chainMap (τ.app i) n w) =
        chainMap (τ.app j) n (chainMap (X.map (homOfLE h)) n w) := by
      rw [← chainMap_comp, ← chainMap_comp, τ.naturality]
    rw [hnat] at he'
    obtain ⟨j', h', e'', he''⟩ := hinj n j _ (isCycle_chainMap _ hw) e' he'
    rw [chainMap_map_map] at he''
    refine ⟨chainMap (c.ι.app j') _ e'', ?_⟩
    rw [← chainMap_chainBoundary, ← he'', chainMap_ι]

end StableMappingClass.HomSpaces
