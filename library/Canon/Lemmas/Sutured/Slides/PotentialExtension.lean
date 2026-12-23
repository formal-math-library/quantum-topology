/-
Potentials of local cocycles on neighbourhoods of compact sets.
-/
import Canon.Lemmas.FloerAnalysis.MOV.CocycleKilled
import Mathlib.Topology.Separation.Regular

/-!
# Extending potentials

In a regular space a potential of a local cocycle on a compact set extends to a neighbourhood:
from every point of the set the cocycle itself gives a potential nearby, and two of these differ
only on a closed set that misses the compact one.  Changing the cocycle by the extended potential
gives one that is trivial near the set and kills no set that the first does not kill.

## Main results

* `FloerAnalysis.Killed.iUnion`: disjoint closed killed sets, finitely many, form a killed set.
* `FloerAnalysis.Killed.exists_isOpen`: the extension.
* `FloerAnalysis.Killed.exists_gauge`: the changed cocycle.
-/

open Set Filter Topology

noncomputable section

namespace FloerAnalysis

variable {X G : Type*} [TopologicalSpace X] [Group G] {φ : X → X → G}

/-- Finitely many disjoint closed killed sets form a killed set. -/
theorem Killed.iUnion {κ : Type*} [Finite κ] {A : κ → Set X} (hcl : ∀ i, IsClosed (A i))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) (hA : ∀ i, Killed φ (A i)) :
    Killed φ (⋃ i, A i) := by
  classical
  choose u hu using hA
  refine ⟨fun x => if hx : ∃ i, x ∈ A i then u hx.choose x else 1, ?_⟩
  have huniq : ∀ {x i}, x ∈ A i → ∀ hx : ∃ j, x ∈ A j, hx.choose = i := fun {x i} hi hx =>
    by_contra fun hne => disjoint_left.1 (hd hne) hx.choose_spec hi
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  have hother : IsClosed (⋃ j ∈ {j | j ≠ i}, A j) :=
    (toFinite _).isClosed_biUnion fun j _ => hcl j
  have hxo : x ∉ ⋃ j ∈ {j | j ≠ i}, A j := fun h => by
    obtain ⟨j, hji, hj⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (hd hji) hj hi
  have hwithin : 𝓝[⋃ j, A j] x = 𝓝[A i] x := by
    refine nhdsWithin_eq_nhdsWithin (s := (⋃ j ∈ {j | j ≠ i}, A j)ᶜ) hxo hother.isOpen_compl ?_
    ext y
    simp only [mem_inter_iff, mem_iUnion, mem_compl_iff, mem_ofPred_eq, exists_prop, not_exists,
      not_and]
    exact ⟨fun ⟨⟨j, hj⟩, hy⟩ => ⟨by_contra fun hn => hy j (fun e => hn (e ▸ hj)) hj, hy⟩,
      fun ⟨hyi, hy⟩ => ⟨⟨i, hyi⟩, hy⟩⟩
  rw [hwithin]
  filter_upwards [hu i x hi, self_mem_nhdsWithin] with y hy hyi
  simp only [dif_pos (⟨i, hi⟩ : ∃ j, x ∈ A j), dif_pos (⟨i, hyi⟩ : ∃ j, y ∈ A j),
    huniq hi, huniq hyi]
  exact hy

variable [RegularSpace X]

/-- A potential on a compact set gives one on a neighbourhood of the set. -/
theorem Killed.exists_isOpen {K : Set X} (h : Killed φ K) (hφ : IsLocalCocycle φ)
    (hK : IsCompact K) :
    ∃ N, IsOpen N ∧ K ⊆ N ∧ ∃ u : X → G, ∀ x ∈ N, ∀ᶠ y in 𝓝 x, u x = φ x y * u y := by
  classical
  obtain ⟨u, hu⟩ := h
  have hW : ∀ x ∈ K, ∃ W, IsOpen W ∧ x ∈ W ∧
      (∀ y ∈ W, ∀ᶠ z in 𝓝 y, φ x z = φ x y * φ y z) ∧
      ∀ y ∈ W ∩ K, u x = φ x y * u y := fun x hx => by
    obtain ⟨W, hW, hWo, hxW⟩ :=
      eventually_nhds_iff.1 ((hφ.trans x).and (eventually_nhdsWithin_iff.1 (hu x hx)))
    exact ⟨W, hWo, hxW, fun y hy => (hW y hy).1, fun y hy => (hW y hy.1).2 hy.2⟩
  choose! W hWo hxW hWφ hWu using hW
  have hC : ∀ x ∈ K, ∃ C, C ∈ 𝓝 x ∧ IsClosed C ∧ C ⊆ W x := fun x hx =>
    exists_mem_nhds_isClosed_subset ((hWo x hx).mem_nhds (hxW x hx))
  choose! C hCx hCc hCW using hC
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover (fun x => interior (C x))
    fun x hx => interior_mem_nhds.2 (hCx x hx)
  -- the potential given by the point `x`
  set w := fun x y => (φ x y)⁻¹ * u x
  have hw : ∀ x ∈ K, ∀ y ∈ W x, ∀ᶠ z in 𝓝 y, w x y = φ y z * w x z := fun x hx y hy =>
    (hWφ x hx y hy).mono fun z hz => by simp [w, hz, mul_assoc]
  have hwK : ∀ x ∈ K, ∀ y ∈ W x ∩ K, w x y = u y := fun x hx y hy => by
    simp [w, hWu x hx y hy]
  set E := ⋃ x ∈ t, ⋃ x' ∈ t, (C x ∩ C x') ∩ {y | w x y ≠ w x' y}
  have hE : IsClosed E := by
    refine t.finite_toSet.isClosed_biUnion fun x hx => t.finite_toSet.isClosed_biUnion
      fun x' hx' => isClosed_of_closure_subset fun y hy => ?_
    have hyC : y ∈ C x ∩ C x' :=
      closure_minimal inter_subset_left ((hCc x (htK x hx)).inter (hCc x' (htK x' hx'))) hy
    refine ⟨hyC, fun heq => ?_⟩
    have hev : ∀ᶠ z in 𝓝 y, w x z = w x' z := by
      filter_upwards [hw x (htK x hx) y (hCW x (htK x hx) hyC.1),
        hw x' (htK x' hx') y (hCW x' (htK x' hx') hyC.2)] with z h1 h2
      exact mul_left_cancel (h1.symm.trans (heq.trans h2))
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.1 hy _ hev
    exact hz'.2 hz
  refine ⟨(⋃ x ∈ t, interior (C x)) \ E,
    (isOpen_biUnion fun x _ => isOpen_interior).sdiff hE, fun y hy => ⟨hKt hy, fun hyE => ?_⟩,
    fun y => if hy : ∃ x ∈ t, y ∈ interior (C x) then w hy.choose y else 1, fun y hy => ?_⟩
  · simp only [E, mem_iUnion, mem_inter_iff, mem_ofPred_eq] at hyE
    obtain ⟨x, hx, x', hx', ⟨hyx, hyx'⟩, hne⟩ := hyE
    exact hne ((hwK x (htK x hx) y ⟨hCW x (htK x hx) hyx, hy⟩).trans
      (hwK x' (htK x' hx') y ⟨hCW x' (htK x' hx') hyx', hy⟩).symm)
  · obtain ⟨hyU, hyE⟩ := hy
    have hex : ∃ x ∈ t, y ∈ interior (C x) := by simpa using hyU
    obtain ⟨hxt, hyx⟩ := hex.choose_spec
    set x := hex.choose
    filter_upwards [hw x (htK x hxt) y (hCW x (htK x hxt) (interior_subset hyx)),
      isOpen_interior.mem_nhds hyx, hE.isOpen_compl.mem_nhds hyE] with z hz hzx hzE
    have hex' : ∃ x ∈ t, z ∈ interior (C x) := ⟨x, hxt, hzx⟩
    simp only [dif_pos hex, dif_pos hex']
    have heq : w x z = w hex'.choose z := by_contra fun hne => hzE <| by
      simp only [E, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      exact ⟨x, hxt, _, hex'.choose_spec.1,
        ⟨interior_subset hzx, interior_subset hex'.choose_spec.2⟩, hne⟩
    rw [hz, heq]

/-- A cocycle that kills a compact set can be changed by a potential so that it is trivial near
the set; the new one kills no more sets. -/
theorem Killed.exists_gauge {K : Set X} (h : Killed φ K) (hφ : IsLocalCocycle φ)
    (hK : IsCompact K) :
    ∃ φ' : X → X → G, IsLocalCocycle φ' ∧ (∀ S, Killed φ' S → Killed φ S) ∧
      ∃ N, IsOpen N ∧ K ⊆ N ∧ ∀ x ∈ N, ∀ᶠ y in 𝓝 x, φ' x y = 1 := by
  obtain ⟨N, hN, hKN, u, hu⟩ := h.exists_isOpen hφ hK
  refine ⟨fun x y => (u x)⁻¹ * φ x y * u y, ⟨fun x => by simp [hφ.self], fun x => ?_⟩, ?_,
    N, hN, hKN, fun x hx => (hu x hx).mono fun y hy => by simp [mul_assoc, ← hy]⟩
  · exact (hφ.trans x).mono fun y hy => hy.mono fun z hz => by simp [hz, mul_assoc]
  · rintro S ⟨ν, hν⟩
    exact ⟨fun x => u x * ν x, fun x hx => (hν x hx).mono fun y hy => by simp [hy, mul_assoc]⟩

end FloerAnalysis

end
