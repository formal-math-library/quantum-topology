/-
The Euler characteristic of the space of listed triangles.
-/
import Canon.Lemmas.SimplicialComplex.EulerCharacteristicSpace
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Manifold3.SphereRecognition.Proofs.SpanComplex
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscCode

/-!
# The Euler characteristic of listed triangles

The numbers of labels, edges and triangles of a list of distinct increasing triangles give the
Euler characteristic of its space.

## Main results

* `LowDimensionalTopology.eulerCharacteristic_listed`: the count is the Euler characteristic.
* `LowDimensionalTopology.listedEuler_eq_iff`: the code of the count is equal exactly when it is.
-/

open Geometry AlgebraicTopology
open Manifold3 (tetrahedraSpace)

noncomputable section

namespace LowDimensionalTopology

/-- The labels of a list up to the bound. -/
private def labelSet (n : ℕ) (u : List ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun v : Fin (n + 1) => (v : ℕ) ∈ u

private theorem mem_labelSet {n : ℕ} {u : List ℕ} {v : Fin (n + 1)} :
    v ∈ labelSet n u ↔ (v : ℕ) ∈ u := by
  simp [labelSet]

private theorem card_labelSet {n : ℕ} {u : List ℕ} (hs : u.Pairwise (· < ·))
    (hle : ∀ w ∈ u, w ≤ n) : (labelSet n u).card = u.length := by
  rw [← List.toFinset_card_of_nodup hs.nodup]
  refine Finset.card_bij (fun v _ => (v : ℕ)) (fun v hv => List.mem_toFinset.2 (mem_labelSet.1 hv))
    (fun v _ w _ h => Fin.ext h) fun w hw => ?_
  exact ⟨⟨w, Nat.lt_succ_of_le (hle w (List.mem_toFinset.1 hw))⟩,
    mem_labelSet.2 (List.mem_toFinset.1 hw), rfl⟩

variable {K : ℕ × List (List ℕ)}

private theorem hasLabel_iff {a : ℕ} : hasLabel K.2 a = true ↔ ∃ u ∈ K.2, a ∈ u := by
  simp [hasLabel]

private theorem mem_edgePairs {q : ℕ × ℕ} : q ∈ edgePairs K.1 K.2 ↔
    q.1 < q.2 ∧ q.2 ≤ K.1 ∧ ∃ u ∈ K.2, q.1 ∈ u ∧ q.2 ∈ u := by
  obtain ⟨a, b⟩ := q
  simp only [edgePairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Prod.mk.injEq]
  constructor
  · rintro ⟨x, -, y, ⟨hy, hlt, u, hu, ⟨c, hc, rfl⟩, ⟨d, hd, rfl⟩⟩, rfl, rfl⟩
    exact ⟨hlt, by omega, u, hu, hc, hd⟩
  · rintro ⟨hlt, hb, u, hu, ha', hb'⟩
    exact ⟨a, by omega, b, ⟨by omega, hlt, u, hu, ⟨a, ha', rfl⟩, ⟨b, hb', rfl⟩⟩, rfl, rfl⟩

private theorem nodup_edgePairs : (edgePairs K.1 K.2).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun a _ => (List.nodup_range.filter _).map fun b c h =>
    (Prod.mk.inj h).2, List.nodup_range.imp fun {a b} hab => ?_⟩
  intro q hq hq'
  simp only [List.mem_map] at hq hq'
  obtain ⟨c, -, rfl⟩ := hq
  obtain ⟨d, -, e⟩ := hq'
  exact hab (Prod.mk.inj e).1.symm

open scoped Classical in
/-- **The count of labels, edges and triangles is the Euler characteristic.** -/
theorem eulerCharacteristic_listed
    (hK : ∀ u ∈ K.2, u.Pairwise (· < ·) ∧ u.length = 3 ∧ ∀ w ∈ u, w ≤ K.1) (hnd : K.2.Nodup) :
    eulerCharacteristic (tetrahedraSpace K) =
      ((List.range (K.1 + 1)).filter (hasLabel K.2)).length + K.2.length -
        ((edgePairs K.1 K.2).length : ℤ) := by
  let F : Set (Finset (Fin (K.1 + 1))) := {q | ∃ l ∈ K.2, q = labelSet K.1 l}
  have hsp : (NormalSurfaces.spanComplex F).space = tetrahedraSpace K :=
    NormalSurfaces.space_spanComplex_members
  obtain ⟨-, -, hχ⟩ := SimplicialComplex.exists_isHomologyFinite_and_eulerCharacteristic_space
    (NormalSurfaces.spanComplex F) NormalSurfaces.finite_faces_spanComplex
  rw [← eulerCharacteristic_eq_of_homeomorph (Homeomorph.setCongr hsp), hχ]
  let G : Finset (Finset (Fin (K.1 + 1))) :=
    Finset.univ.filter fun s => s.Nonempty ∧ ∃ t ∈ F, s ⊆ t
  have hG : (NormalSurfaces.finite_faces_spanComplex (F := F)).toFinset =
      G.map ⟨fun s => s.map Canon.unitVertex, Finset.map_injective _⟩ := by
    ext t
    simp only [Set.Finite.mem_toFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨s, hs, e⟩ => ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩, e⟩,
      fun ⟨s, hs, e⟩ => ⟨s, (Finset.mem_filter.1 hs).2, e⟩⟩
  have hmem : ∀ s, s ∈ G ↔ s.Nonempty ∧ ∃ u ∈ K.2, s ⊆ labelSet K.1 u := fun s => by
    simp only [G, F, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact and_congr_right fun _ =>
      ⟨fun ⟨_, ⟨u, hu, rfl⟩, hs⟩ => ⟨u, hu, hs⟩, fun ⟨u, hu, hs⟩ => ⟨_, ⟨u, hu, rfl⟩, hs⟩⟩
  have hcard : ∀ s ∈ G, s.card ∈ ({1, 2, 3} : Finset ℕ) := fun s hs => by
    obtain ⟨hne, u, hu, hsu⟩ := (hmem s).1 hs
    have h1 := Finset.card_le_card hsu
    rw [card_labelSet (hK u hu).1 (hK u hu).2.2, (hK u hu).2.1] at h1
    have := hne.card_pos
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hV : (G.filter fun s => s.card = 1).card =
      ((List.range (K.1 + 1)).filter (hasLabel K.2)).length := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    refine (Finset.card_bij (fun a ha => {(⟨a, List.mem_range.1
      (List.mem_filter.1 (List.mem_toFinset.1 ha)).1⟩ : Fin (K.1 + 1))}) ?_ ?_ ?_).symm
    · intro a ha
      obtain ⟨-, h⟩ := List.mem_filter.1 (List.mem_toFinset.1 ha)
      obtain ⟨u, hu, hau⟩ := hasLabel_iff.1 h
      exact Finset.mem_filter.2 ⟨(hmem _).2 ⟨Finset.singleton_nonempty _, u, hu,
        Finset.singleton_subset_iff.2 (mem_labelSet.2 hau)⟩, Finset.card_singleton _⟩
    · exact fun a _ b _ h => congrArg Fin.val (Finset.singleton_injective h)
    · intro s hs
      obtain ⟨hsG, hs1⟩ := Finset.mem_filter.1 hs
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hs1
      obtain ⟨-, u, hu, hvu⟩ := (hmem _).1 hsG
      exact ⟨v, List.mem_toFinset.2 (List.mem_filter.2 ⟨List.mem_range.2 v.2,
        hasLabel_iff.2 ⟨u, hu, mem_labelSet.1 (Finset.singleton_subset_iff.1 hvu)⟩⟩), rfl⟩
  have hE : (G.filter fun s => s.card = 2).card = (edgePairs K.1 K.2).length := by
    rw [← List.toFinset_card_of_nodup nodup_edgePairs]
    refine (Finset.card_bij (fun q hq => ({(⟨q.1, by
        have := mem_edgePairs.1 (List.mem_toFinset.1 hq); omega⟩ : Fin (K.1 + 1)),
      ⟨q.2, by have := mem_edgePairs.1 (List.mem_toFinset.1 hq); omega⟩} :
        Finset (Fin (K.1 + 1)))) ?_ ?_ ?_).symm
    · intro q hq
      obtain ⟨hlt, -, u, hu, ha, hb⟩ := mem_edgePairs.1 (List.mem_toFinset.1 hq)
      refine Finset.mem_filter.2 ⟨(hmem _).2 ⟨Finset.insert_nonempty _ _, u, hu, ?_⟩,
        Finset.card_pair fun h => hlt.ne (congrArg Fin.val h)⟩
      exact Finset.insert_subset (mem_labelSet.2 ha)
        (Finset.singleton_subset_iff.2 (mem_labelSet.2 hb))
    · intro q hq r hr h
      have hq' := (mem_edgePairs.1 (List.mem_toFinset.1 hq)).1
      have hr' := (mem_edgePairs.1 (List.mem_toFinset.1 hr)).1
      have h' := congrArg (fun s : Finset (Fin (K.1 + 1)) => s.image Fin.val) h
      simp only [Finset.image_insert, Finset.image_singleton] at h'
      have h1 : q.1 ∈ ({r.1, r.2} : Finset ℕ) := h' ▸ Finset.mem_insert_self _ _
      have h2 : q.2 ∈ ({r.1, r.2} : Finset ℕ) := h' ▸ Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      ext <;> omega
    · intro s hs
      obtain ⟨hsG, hs2⟩ := Finset.mem_filter.1 hs
      obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.1 hs2
      obtain ⟨-, u, hu, hsu⟩ := (hmem _).1 hsG
      have hv := mem_labelSet.1 (hsu (Finset.mem_insert_self v {w}))
      have hw := mem_labelSet.1 (hsu (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hvw) with h | h
      · exact ⟨(v.1, w.1), List.mem_toFinset.2 (mem_edgePairs.2
          ⟨h, Nat.lt_succ_iff.1 w.2, u, hu, hv, hw⟩), rfl⟩
      · exact ⟨(w.1, v.1), List.mem_toFinset.2 (mem_edgePairs.2
          ⟨h, Nat.lt_succ_iff.1 v.2, u, hu, hw, hv⟩), Finset.pair_comm _ _⟩
  have hF : (G.filter fun s => s.card = 3).card = K.2.length := by
    rw [← List.toFinset_card_of_nodup hnd]
    refine (Finset.card_bij (fun u _ => labelSet K.1 u) ?_ ?_ ?_).symm
    · intro u hu
      have hu := List.mem_toFinset.1 hu
      have hc := (card_labelSet (hK u hu).1 (hK u hu).2.2).trans (hK u hu).2.1
      exact Finset.mem_filter.2 ⟨(hmem _).2
        ⟨Finset.card_pos.1 (by omega), u, hu, subset_rfl⟩, hc⟩
    · intro u hu w hw h
      obtain ⟨hsu, -, hleu⟩ := hK u (List.mem_toFinset.1 hu)
      obtain ⟨hsw, -, hlew⟩ := hK w (List.mem_toFinset.1 hw)
      refine ((List.perm_ext_iff_of_nodup hsu.nodup hsw.nodup).2 fun a => ?_).eq_of_pairwise'
        hsu hsw
      exact ⟨fun ha => mem_labelSet.1 ((Finset.ext_iff.1 h ⟨a, Nat.lt_succ_of_le (hleu a ha)⟩).1
          (mem_labelSet.2 ha)),
        fun ha => mem_labelSet.1 ((Finset.ext_iff.1 h ⟨a, Nat.lt_succ_of_le (hlew a ha)⟩).2
          (mem_labelSet.2 ha))⟩
    · intro s hs
      obtain ⟨hsG, hs3⟩ := Finset.mem_filter.1 hs
      obtain ⟨-, u, hu, hsu⟩ := (hmem _).1 hsG
      exact ⟨u, List.mem_toFinset.2 hu, (Finset.eq_of_subset_of_card_le hsu
        (by rw [card_labelSet (hK u hu).1 (hK u hu).2.2, (hK u hu).2.1, hs3])).symm⟩
  rw [hG, Finset.sum_map, ← Finset.sum_fiberwise_of_maps_to hcard]
  simp only [Function.Embedding.coeFn_mk, Finset.card_map]
  have hsum : ∀ k, ∑ s ∈ G.filter (fun s => s.card = k), (-1 : ℤ) ^ (s.card + 1) =
      (G.filter fun s => s.card = k).card * (-1) ^ (k + 1) := fun k => by
    rw [Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.1 hs).2], Finset.sum_const,
      nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun k _ => hsum k]
  simp [hV, hE, hF]
  ring

/-- **The coded numbers are equal exactly when the Euler characteristics are.** -/
theorem listedEuler_eq_iff {K L : ℕ × List (List ℕ)}
    (hK : ∀ u ∈ K.2, u.Pairwise (· < ·) ∧ u.length = 3 ∧ ∀ w ∈ u, w ≤ K.1) (hKn : K.2.Nodup)
    (hL : ∀ u ∈ L.2, u.Pairwise (· < ·) ∧ u.length = 3 ∧ ∀ w ∈ u, w ≤ L.1) (hLn : L.2.Nodup) :
    listedEuler K = listedEuler L ↔
      eulerCharacteristic (tetrahedraSpace K) = eulerCharacteristic (tetrahedraSpace L) := by
  rw [eulerCharacteristic_listed hK hKn, eulerCharacteristic_listed hL hLn, listedEuler,
    listedEuler, Nat.pair_eq_pair]
  omega

end LowDimensionalTopology
