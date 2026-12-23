import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Acyclic
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.PuncturedSphere
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Surfaces on which every cocycle is a coboundary

An edge function mod 2 is a cocycle when it has an even total on each triangle, and a coboundary
when it is the change of a function of the vertices. A connected surface on which every cocycle is
a coboundary is a disc, or a sphere: closed of Euler characteristic two.

## Main results

* `Canon.TriangleSurface.isAcyclic_of_cocycles`
* `Canon.TriangleSurface.IsSurface.isDisc_or_eulerChar_eq_two`
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)}

/-- Every edge function with an even total on each triangle is the change of a function of the
vertices. -/
def HasTrivialCocycles (T : Finset (Finset α)) : Prop :=
  ∀ c : Finset α → ZMod 2, (∀ t ∈ T, ∑ e ∈ t.powersetCard 2, c e = 0) →
    ∃ ψ : α → ZMod 2, ∀ e ∈ edges T, c e = ∑ x ∈ e, ψ x

/-- The edges of a member are among the edges. -/
theorem powersetCard_two_eq_filter {t : Finset α} (ht : t ∈ T) :
    t.powersetCard 2 = (edges T).filter (· ⊆ t) := by
  ext e
  simp only [mem_powersetCard, mem_filter, mem_edges]
  exact ⟨fun h => ⟨⟨h.2, t, ht, h.1⟩, h.1⟩, fun h => ⟨h.2, h.1.1⟩⟩

/-- If every cocycle is a coboundary, then every cycle bounds. -/
theorem isAcyclic_of_cocycles (hco : HasTrivialCocycles T) : IsAcyclic T := by
  classical
  intro z hz
  let L : (Finset α → ZMod 2) →ₗ[ZMod 2] (edges T → ZMod 2) :=
    { toFun := fun R e => coboundary T R e.1
      map_add' := fun R S => funext fun e => by simp [coboundary, sum_add_distrib]
      map_smul' := fun r R => funext fun e => by simp [coboundary, mul_sum] }
  suffices h : (fun e : edges T => z e.1) ∈ LinearMap.range L by
    obtain ⟨R, hR⟩ := h
    exact ⟨R, fun e he => congrFun hR ⟨e, he⟩⟩
  by_contra hnot
  obtain ⟨f, hfz, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  let c : Finset α → ZMod 2 := fun e =>
    if he : e ∈ edges T then f (Pi.single ⟨e, he⟩ 1) else 0
  have hfc : ∀ y : edges T → ZMod 2, f y = ∑ e : edges T, y e * c e.1 := fun y => by
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [show (Pi.single e (y e) : edges T → ZMod 2) = y e • Pi.single e 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
    simp [c, e.2]
  have hcoc : ∀ t ∈ T, ∑ e ∈ t.powersetCard 2, c e = 0 := by
    intro t ht
    have h0 : f (L (Pi.single t 1)) = 0 := by
      have := Submodule.mem_map_of_mem (f := f) (LinearMap.mem_range_self L (Pi.single t 1))
      rwa [hf, Submodule.mem_bot] at this
    rw [hfc] at h0
    rw [powersetCard_two_eq_filter ht, sum_filter, ← sum_coe_sort (edges T)]
    refine Eq.trans (sum_congr rfl fun e _ => ?_) h0
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, coboundary, Pi.single_apply, sum_ite_eq',
      mem_filter, ht, true_and, ite_mul, one_mul, zero_mul]
  obtain ⟨ψ, hψ⟩ := hco c hcoc
  refine hfz ?_
  rw [hfc, sum_coe_sort (edges T) fun e => z e * c e,
    sum_congr rfl fun e he => by rw [hψ e he, mul_sum]]
  rw [sum_comm' (t' := vertices T) (s' := fun v => (edges T).filter (v ∈ ·))]
  · refine sum_eq_zero fun v _ => ?_
    rw [← sum_mul]
    simp [show ∑ e ∈ (edges T).filter (v ∈ ·), z e = 0 from hz v]
  · intro e v
    simp only [mem_filter]
    exact ⟨fun h => ⟨h, vertices_edges_subset (mem_vertices.2 ⟨e, h.1, h.2⟩)⟩, fun h => h.1⟩

/-- A connected surface on which every cocycle is a coboundary is a disc or is closed of Euler
characteristic two. -/
theorem IsSurface.isDisc_or_eulerChar_eq_two (hS : IsSurface T) (hT : IsConnected T)
    (hco : HasTrivialCocycles T) :
    IsDisc T ∨ (boundary T = ∅ ∧ eulerChar T = 2) := by
  classical
  rcases (boundary T).eq_empty_or_nonempty with hb | hb
  swap
  · exact Or.inl (isDisc_of_eulerChar_eq_one hS.card_eq hS.degree_le hT hb
      ((isAcyclic_iff_eulerChar_eq_one hS.card_eq hS.degree_le hT hb).1
        (isAcyclic_of_cocycles hco)))
  refine Or.inr ⟨hb, ?_⟩
  have hin : ∀ e ∈ edges T, degree T e = 2 := fun e he =>
    degree_eq_two hS.degree_le (mem_sdiff.2 ⟨he, by simp [hb]⟩)
  obtain ⟨t, ht⟩ := hT.1
  set T' := T.erase t
  have hedges : edges T' = edges T := by
    ext e
    refine ⟨fun h => mem_edges.2 ⟨(mem_edges.1 h).1, ?_⟩, fun h => ?_⟩
    · obtain ⟨u, hu, heu⟩ := (mem_edges.1 h).2
      exact ⟨u, mem_of_mem_erase hu, heu⟩
    · obtain ⟨u, hu, hut⟩ := exists_mem_ne (s := T.filter (e ⊆ ·))
        (by have := hin e h; rw [degree] at this; omega) t
      exact mem_edges.2 ⟨(mem_edges.1 h).1, u,
        mem_erase.2 ⟨hut, (mem_filter.1 hu).1⟩, (mem_filter.1 hu).2⟩
  have hverts : vertices T' = vertices T := by
    ext v
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨u, hu, hvu⟩ := mem_vertices.1 h
      exact mem_vertices.2 ⟨u, mem_of_mem_erase hu, hvu⟩
    · obtain ⟨u, hu, hvu⟩ := mem_vertices.1 h
      obtain ⟨w, hw, hwv⟩ := exists_mem_ne (s := u)
        (by rw [hS.card_eq u hu]; norm_num) v
      have he : ({v, w} : Finset α) ∈ edges T' := hedges ▸ mem_edges_of_subset hu
        (card_pair hwv.symm) (by simp [insert_subset_iff, hvu, hw])
      obtain ⟨-, r, hr, her⟩ := mem_edges.1 he
      exact mem_vertices.2 ⟨r, hr, her (mem_insert_self v _)⟩
  obtain ⟨e, hec, het⟩ : ∃ e : Finset α, e.card = 2 ∧ e ⊆ t := by
    obtain ⟨e, het, hec⟩ := exists_subset_card_eq (s := t) (n := 2) (by rw [hS.card_eq t ht]; omega)
    exact ⟨e, hec, het⟩
  have he := mem_edges_of_subset ht hec het
  obtain ⟨s, hs, hst⟩ := exists_mem_ne (s := T.filter (e ⊆ ·))
    (by have := hin e he; rw [degree] at this; omega) t
  have hdeg : ∀ f, degree T' f ≤ degree T f := fun f =>
    card_le_card (filter_subset_filter _ (erase_subset _ _))
  have hb' : (boundary T').Nonempty := by
    refine ⟨e, mem_filter.2 ⟨hedges.symm ▸ he, ?_⟩⟩
    have h2 := hin e he
    rw [degree] at h2
    have : T'.filter (e ⊆ ·) = (T.filter (e ⊆ ·)).erase t := filter_erase _ _ _
    rw [degree, this, card_erase_of_mem (mem_filter.2 ⟨ht, het⟩), h2]
  have hco' : HasTrivialCocycles T' := by
    intro c hc
    obtain ⟨ψ, hψ⟩ := hco c fun u hu => by
      rcases eq_or_ne u t with rfl | hut
      · have htot : ∑ r ∈ T, ∑ f ∈ r.powersetCard 2, c f = 0 := by
          rw [sum_congr rfl fun r hr => by rw [powersetCard_two_eq_filter hr, sum_filter],
            sum_comm]
          refine sum_eq_zero fun f hf => ?_
          rw [← sum_filter, sum_const, show (T.filter (f ⊆ ·)).card = 2 from hin f hf,
            two_nsmul, CharTwo.add_self_eq_zero]
        rwa [← add_sum_erase T _ hu, sum_eq_zero fun r hr => hc r hr, add_zero] at htot
      · exact hc u (mem_erase.2 ⟨hut, hu⟩)
    exact ⟨ψ, fun f hf => hψ f (hedges ▸ hf)⟩
  have h1 := (isAcyclic_iff_eulerChar_eq_one (fun u hu => hS.card_eq u (mem_of_mem_erase hu))
    (fun f hf => (hdeg f).trans (hS.degree_le f (hedges ▸ hf)))
    (hS.isConnected_erase hT hb ht ⟨s, mem_erase.2 ⟨hst, (mem_filter.1 hs).1⟩⟩) hb').1
    (isAcyclic_of_cocycles hco')
  have hTpos : 0 < T.card := card_pos.2 ⟨t, ht⟩
  rw [eulerChar, hedges, hverts, card_erase_of_mem ht, Nat.cast_sub hTpos] at h1
  rw [eulerChar]
  push_cast at h1
  omega

end Canon.TriangleSurface
