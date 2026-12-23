/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.RegionEndAt

/-!
# The components over the pieces are linked through the lifts

Every point over the pieces lies in one open connected set bounded over the curves, its
component.  Two components with a common boundary lift and on one side of it are equal, and any
two components are linked by a chain of components in which neighbours share a boundary lift.

## Main statements

* `Teichmuller.exists_component`, `eq_of_inter_nonempty`: the components.
* `Teichmuller.eq_of_subset_side`, `eq_or_eq_or_eq_of_boundary_lift`: at most two at a lift.
* `Teichmuller.iff_of_linked`: **the components are linked**.
-/

open UpperHalfPlane Topology Filter Set
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

variable {S : Type*} [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} {κ : Type*}
  {c : κ → C(Circle, S)}

/-- Two components that meet are equal. -/
theorem eq_of_inter_nonempty {R R' : Set ℍ} (hR : IsOpen R) (hconn : IsPreconnected R)
    (hfree : ∀ z ∈ R, p z ∉ ⋃ i, range (c i))
    (hfr : ∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i)) (hR' : IsOpen R')
    (hconn' : IsPreconnected R') (hfree' : ∀ z ∈ R', p z ∉ ⋃ i, range (c i))
    (hfr' : ∀ z ∈ frontier R', p z ∈ ⋃ i, range (c i)) (h : (R ∩ R').Nonempty) : R = R' :=
  (mem_of_isPreconnected hR' hfr' hconn hfree (by rwa [inter_comm])).antisymm
    (mem_of_isPreconnected hR hfr hconn' hfree' h)

variable [Finite κ] [T2Space S] (hp : IsUniformization Δ p) (hc : IsPantsSystem c)

include hp

omit hc in
/-- **The component of a point over the pieces.** -/
theorem exists_component {z : ℍ} (hz : p z ∉ ⋃ i, range (c i)) :
    ∃ R : Set ℍ, z ∈ R ∧ IsOpen R ∧ IsPreconnected R ∧ (∀ w ∈ R, p w ∉ ⋃ i, range (c i)) ∧
      ∀ w ∈ frontier R, p w ∈ ⋃ i, range (c i) := by
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hp.2.1 hp.2.2.1 hp.2.2.2
  set O := p ⁻¹' (⋃ i, range (c i))ᶜ
  have hO : IsOpen O := (isClosed_iUnion_range c).isOpen_compl.preimage cov.continuous
  have : LocallyConnectedSpace ℍ := UpperHalfPlane.isOpenEmbedding_coe.locallyConnectedSpace
  refine ⟨connectedComponentIn O z, mem_connectedComponentIn hz, hO.connectedComponentIn,
    isPreconnected_connectedComponentIn, fun w hw => connectedComponentIn_subset O z hw,
    fun w hw => ?_⟩
  by_contra hwO
  obtain ⟨u, huw, huz⟩ := mem_closure_iff.1 (frontier_subset_closure hw) _
    hO.connectedComponentIn (mem_connectedComponentIn hwO)
  refine hw.2 ?_
  rw [hO.connectedComponentIn.interior_eq, connectedComponentIn_eq huz,
    ← connectedComponentIn_eq huw]
  exact mem_connectedComponentIn hwO

include hc

/-- Two components on one side of a common boundary lift are equal. -/
theorem eq_of_subset_side {R R' : Set ℍ} (hR : IsOpen R) (hconn : IsPreconnected R)
    (hne : R.Nonempty) (hfree : ∀ z ∈ R, p z ∉ ⋃ i, range (c i))
    (hfr : ∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i)) (hR' : IsOpen R')
    (hconn' : IsPreconnected R') (hfree' : ∀ z ∈ R', p z ∉ ⋃ i, range (c i))
    (hfr' : ∀ z ∈ frontier R', p z ∈ ⋃ i, range (c i)) {i : κ} {l : C(ℝ, ℍ)}
    (hl : ∀ s, p (l s) = turns (c i) s) (hlR : range l ⊆ frontier R)
    (hlR' : range l ⊆ frontier R') {A : Set ℍ} (hA : IsPreconnected A)
    (hAl : Disjoint A (range l)) (hRA : R ⊆ A) (hR'A : R' ⊆ A) : R = R' := by
  obtain ⟨-, V, W, hV, hW, -, -, hd, hVW, -, hRV, -, -, hloc⟩ :=
    exists_side_of_mem_frontier hp hc (fun j m hm => isLine_range_lift hp hc hm) hR hconn hfree
      hfr hl ⟨l 0, mem_range_self 0, hlR (mem_range_self 0)⟩
  have hAV : A ⊆ V := (subset_or_subset_of_sides hV hW hd hVW hA hAl).resolve_right fun h =>
    disjoint_left.1 hd (hRV hne.some_mem) (h (hRA hne.some_mem))
  obtain ⟨B, hB, hBR⟩ := hloc _ (mem_range_self 0)
  obtain ⟨w, hwB, hwR'⟩ :=
    mem_closure_iff_nhds.1 (frontier_subset_closure (hlR' (mem_range_self 0))) B hB
  exact eq_of_inter_nonempty hR hconn hfree hfr hR' hconn' hfree' hfr'
    ⟨w, hBR ⟨hwB, hAV (hR'A hwR')⟩, hwR'⟩

/-- At most two components share a boundary lift. -/
theorem eq_or_eq_or_eq_of_boundary_lift {R : Fin 3 → Set ℍ} (hR : ∀ k, IsOpen (R k))
    (hconn : ∀ k, IsPreconnected (R k)) (hne : ∀ k, (R k).Nonempty)
    (hfree : ∀ k, ∀ z ∈ R k, p z ∉ ⋃ i, range (c i))
    (hfr : ∀ k, ∀ z ∈ frontier (R k), p z ∈ ⋃ i, range (c i)) {i : κ} {l : C(ℝ, ℍ)}
    (hl : ∀ s, p (l s) = turns (c i) s) (hlR : ∀ k, range l ⊆ frontier (R k)) :
    R 0 = R 1 ∨ R 0 = R 2 ∨ R 1 = R 2 := by
  obtain ⟨V, W, hV, hW, hVp, hWp, hd, hVW, -⟩ := (isLine_range_lift hp hc hl).exists_sides
  have hside : ∀ k, R k ⊆ V ∨ R k ⊆ W := fun k =>
    subset_or_subset_of_sides hV hW hd hVW (hconn k) (disjoint_range_of_free (hfree k) hl)
  have hVl : Disjoint V (range l) := subset_compl_iff_disjoint_right.1 (hVW ▸ subset_union_left)
  have hWl : Disjoint W (range l) := subset_compl_iff_disjoint_right.1 (hVW ▸ subset_union_right)
  have key : ∀ a b, (R a ⊆ V ∧ R b ⊆ V) ∨ (R a ⊆ W ∧ R b ⊆ W) → R a = R b := by
    rintro a b (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact eq_of_subset_side hp hc (hR a) (hconn a) (hne a) (hfree a) (hfr a) (hR b) (hconn b)
        (hfree b) (hfr b) hl (hlR a) (hlR b) hVp hVl ha hb
    · exact eq_of_subset_side hp hc (hR a) (hconn a) (hne a) (hfree a) (hfr a) (hR b) (hconn b)
        (hfree b) (hfr b) hl (hlR a) (hlR b) hWp hWl ha hb
  rcases hside 0 with h0 | h0 <;> rcases hside 1 with h1 | h1 <;> rcases hside 2 with h2 | h2
  · exact Or.inl (key 0 1 (Or.inl ⟨h0, h1⟩))
  · exact Or.inl (key 0 1 (Or.inl ⟨h0, h1⟩))
  · exact Or.inr (Or.inl (key 0 2 (Or.inl ⟨h0, h2⟩)))
  · exact Or.inr (Or.inr (key 1 2 (Or.inr ⟨h1, h2⟩)))
  · exact Or.inr (Or.inr (key 1 2 (Or.inl ⟨h1, h2⟩)))
  · exact Or.inr (Or.inl (key 0 2 (Or.inr ⟨h0, h2⟩)))
  · exact Or.inl (key 0 1 (Or.inr ⟨h0, h1⟩))
  · exact Or.inl (key 0 1 (Or.inr ⟨h0, h1⟩))

/-- **The components are linked.**  A property that two components with a common boundary lift
share is shared by all components. -/
theorem iff_of_linked (P : Set ℍ → Prop)
    (hlink : ∀ R R' : Set ℍ, IsOpen R → IsPreconnected R → R.Nonempty →
      (∀ z ∈ R, p z ∉ ⋃ i, range (c i)) → (∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i)) →
      IsOpen R' → IsPreconnected R' → R'.Nonempty → (∀ z ∈ R', p z ∉ ⋃ i, range (c i)) →
      (∀ z ∈ frontier R', p z ∈ ⋃ i, range (c i)) → ∀ (i : κ) (l : C(ℝ, ℍ)),
      (∀ s, p (l s) = turns (c i) s) → range l ⊆ frontier R → range l ⊆ frontier R' →
      (P R ↔ P R'))
    {R R' : Set ℍ} (hR : IsOpen R) (hconn : IsPreconnected R) (hne : R.Nonempty)
    (hfree : ∀ z ∈ R, p z ∉ ⋃ i, range (c i))
    (hfr : ∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i)) (hR' : IsOpen R')
    (hconn' : IsPreconnected R') (hne' : R'.Nonempty)
    (hfree' : ∀ z ∈ R', p z ∉ ⋃ i, range (c i))
    (hfr' : ∀ z ∈ frontier R', p z ∈ ⋃ i, range (c i)) : P R ↔ P R' := by
  -- the value of `P` at a point over the pieces
  let Val : ℍ → Prop := fun w => ∀ R : Set ℍ, w ∈ R → IsOpen R → IsPreconnected R →
    (∀ z ∈ R, p z ∉ ⋃ i, range (c i)) → (∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i)) → P R
  have hval : ∀ {w : ℍ} {R : Set ℍ}, w ∈ R → IsOpen R → IsPreconnected R →
      (∀ z ∈ R, p z ∉ ⋃ i, range (c i)) → (∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i)) →
      (Val w ↔ P R) := fun {w R} hw h1 h2 h3 h4 => ⟨fun h => h R hw h1 h2 h3 h4,
    fun h R₁ hw' h1' h2' h3' h4' =>
      eq_of_inter_nonempty h1 h2 h3 h4 h1' h2' h3' h4' ⟨w, hw, hw'⟩ ▸ h⟩
  have hline := fun (j : κ) (m : C(ℝ, ℍ)) (hm : ∀ s, p (m s) = turns (c j) s) =>
    isLine_range_lift hp hc hm
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hp.2.1 hp.2.2.1 hp.2.2.2
  -- near every point the value is constant and there are points over the pieces
  have hloc : ∀ z : ℍ, (∃ᶠ w in 𝓝 z, p w ∉ ⋃ i, range (c i)) ∧
      ((∀ᶠ w in 𝓝 z, p w ∉ ⋃ i, range (c i) → Val w) ∨
        ∀ᶠ w in 𝓝 z, p w ∉ ⋃ i, range (c i) → ¬ Val w) := by
    intro z
    by_cases hz : p z ∈ ⋃ i, range (c i)
    · obtain ⟨i, l, hl, hzl⟩ := exists_lift_of_mem hp hz
      obtain ⟨V, W, hV, hW, -, -, hd, hVW, hlV, -, -⟩ := (hline i l hl).exists_sides
      obtain ⟨N, hN, hNfree⟩ := exists_nhds_free hp hc hl hzl
      refine ⟨?_, ?_⟩
      · refine (frequently_iff.2 fun {U} hU => ?_)
        obtain ⟨w, hwU, hwV⟩ := mem_closure_iff_nhds.1 (hlV hzl) _ (inter_mem hU hN)
        exact ⟨w, hwU.1, fun hw => (hVW ▸ Or.inl hwV : w ∈ (range l)ᶜ) (hNfree w hwU.2 hw)⟩
      have : LocallyConnectedSpace ℍ := UpperHalfPlane.isOpenEmbedding_coe.locallyConnectedSpace
      obtain ⟨O, hON, hO, hzO, hOc⟩ :=
        locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 this z N hN
      -- a component meeting `O` has the lift in its frontier
      have hbd : ∀ w ∈ O, p w ∉ ⋃ i, range (c i) → ∀ R₁ : Set ℍ, w ∈ R₁ → IsOpen R₁ →
          IsPreconnected R₁ → (∀ u ∈ R₁, p u ∉ ⋃ i, range (c i)) →
          (∀ u ∈ frontier R₁, p u ∈ ⋃ i, range (c i)) → range l ⊆ frontier R₁ := by
        intro w hwO _ R₁ hw₁ h1 h2 h3 h4
        obtain ⟨u, huO, hu⟩ : (O ∩ frontier R₁).Nonempty := by
          by_contra hemp
          rw [not_nonempty_iff_eq_empty] at hemp
          have h := hOc.isPreconnected.subset_left_of_subset_union h1
            isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
            (fun u hu => ?_) ⟨w, hwO, hw₁⟩ hzO
          · exact h3 z h hz
          · by_contra hcon
            rw [mem_union, mem_compl_iff, not_or, not_not] at hcon
            exact (hemp ▸ ⟨hu, hcon.2, by rw [h1.interior_eq]; exact hcon.1⟩ : u ∈ (∅ : Set ℍ))
        exact (exists_side_of_mem_frontier hp hc hline h1 h2 h3 h4 hl
          ⟨u, hNfree u (hON huO) (h4 u hu), hu⟩).1
      by_cases hex : ∃ w ∈ O, p w ∉ ⋃ i, range (c i) ∧ Val w
      · obtain ⟨w₀, hw₀, hf₀, hv₀⟩ := hex
        refine Or.inl ?_
        filter_upwards [hO.mem_nhds hzO] with w hw hf R₁ hw₁ h1 h2 h3 h4
        obtain ⟨R₀, h₀, q1, q2, q3, q4⟩ := exists_component hp hf₀
        exact (hlink R₀ R₁ q1 q2 ⟨w₀, h₀⟩ q3 q4 h1 h2 ⟨w, hw₁⟩ h3 h4 i l hl
          (hbd w₀ hw₀ hf₀ R₀ h₀ q1 q2 q3 q4) (hbd w hw hf R₁ hw₁ h1 h2 h3 h4)).1
          (hv₀ R₀ h₀ q1 q2 q3 q4)
      · push Not at hex
        refine Or.inr ?_
        filter_upwards [hO.mem_nhds hzO] with w hw hf
        exact hex w hw hf
    · obtain ⟨R₀, hz₀, q1, q2, q3, q4⟩ := exists_component hp hz
      refine ⟨((eventually_mem_set.2 (q1.mem_nhds hz₀)).mono fun w hw => q3 w hw).frequently, ?_⟩
      by_cases hv : Val z
      · refine Or.inl ?_
        filter_upwards [q1.mem_nhds hz₀] with w hw _
        exact (hval hw q1 q2 q3 q4).2 ((hval hz₀ q1 q2 q3 q4).1 hv)
      · refine Or.inr ?_
        filter_upwards [q1.mem_nhds hz₀] with w hw _ h
        exact hv ((hval hz₀ q1 q2 q3 q4).2 ((hval hw q1 q2 q3 q4).1 h))
  set A := {z : ℍ | ∀ᶠ w in 𝓝 z, p w ∉ ⋃ i, range (c i) → Val w}
  have hAo : IsOpen A := isOpen_iff_mem_nhds.2 fun z hz => eventually_eventually_nhds.2 hz
  have hAc : IsClosed A := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    filter_upwards [eventually_eventually_nhds.2 ((hloc z).2.resolve_left hz)] with w hw hwA
    exact ((hloc w).1.mp ((hwA.and hw).mono fun u hu hf => hu.2 hf (hu.1 hf))).exists.elim
      fun _ h => h
  have hA : ∀ {w : ℍ} {R : Set ℍ}, w ∈ R → IsOpen R → IsPreconnected R →
      (∀ z ∈ R, p z ∉ ⋃ i, range (c i)) → (∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i)) →
      (w ∈ A ↔ P R) := by
    intro w R hw h1 h2 h3 h4
    constructor
    · intro h
      exact (hval hw h1 h2 h3 h4).1 (mem_of_mem_nhds h (h3 w hw))
    · intro h
      show ∀ᶠ u in 𝓝 w, p u ∉ ⋃ i, range (c i) → Val u
      filter_upwards [h1.mem_nhds hw] with u hu _
      exact (hval hu h1 h2 h3 h4).2 h
  rw [← hA hne.some_mem hR hconn hfree hfr, ← hA hne'.some_mem hR' hconn' hfree' hfr']
  rcases isClopen_iff.1 ⟨hAc, hAo⟩ with h | h <;> simp [h]

end Teichmuller
