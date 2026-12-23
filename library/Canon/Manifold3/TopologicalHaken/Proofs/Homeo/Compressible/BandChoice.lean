/-
Bands on separate lone faces of a list.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.BandedCorners
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.FaceDiscs

/-!
# Bands from separate triangles

Pairs of lone faces with ordered corners, no two with a common label and no tetrahedron meeting
two, give bands that pass the test and have these corners.

## Main results

* `LowDimensionalTopology.DiscDatum.exists_bands`.
-/

open Function
open LowDimensionalTopology.ListedGroup
open Manifold3 (IsTetrahedronList)

noncomputable section

namespace LowDimensionalTopology.DiscDatum

/-- **Separate ordered lone faces are the ends of bands.** -/
theorem exists_bands {P : ℕ × List (List ℕ)} (hP : IsTetrahedronList P) {m : ℕ}
    {T : Fin m × Bool → Finset ℕ} {u : Fin m × Bool → ℕ} (hT : ∀ k, IsLoneFace P (T k) (u k))
    (hdisj : ∀ j k, j ≠ k → Disjoint (T j) (T k))
    (hsep : ∀ M ∈ P.2, ∀ j k, ∀ a ∈ M, a ∈ T j → ∀ b ∈ M, b ∈ T k → j = k)
    {v : Fin m × Bool → Fin 3 → Fin (P.1 + 1)} (hv : ∀ k, Injective (v k))
    (hvT : ∀ k (a : Fin (P.1 + 1)), (a : ℕ) ∈ T k ↔ ∃ j, v k j = a) :
    ∃ (bands : List (List ℕ)) (hlen : bands.length = m), isBands P bands = true ∧
      ∀ (i : Fin bands.length) (b : Bool),
        endCorner P bands (i, b) = v (finCongr hlen i, b) := by
  classical
  let lab : Fin m → Fin 6 → ℕ := fun i =>
    ![(v (i, false) 0 : ℕ), v (i, false) 1, v (i, false) 2,
      v (i, true) 0, v (i, true) 1, v (i, true) 2]
  have hend : ∀ i b j, lab i (endPlace b j) = v (i, b) j := fun i b j => by
    cases b <;> fin_cases j <;> rfl
  have hlabT : ∀ i j', ∃ b, lab i j' ∈ T (i, b) := fun i j' => by
    obtain ⟨b, j, rfl⟩ : ∃ b j, endPlace b j = j' :=
      (by decide : ∀ j : Fin 6, ∃ b j', endPlace b j' = j) j'
    exact ⟨b, by rw [hend]; exact (hvT _ _).2 ⟨j, rfl⟩⟩
  have hlabinj : ∀ i, Injective (lab i) := fun i j' j'' h => by
    obtain ⟨b, j, rfl⟩ : ∃ b j, endPlace b j = j' :=
      (by decide : ∀ j : Fin 6, ∃ b j', endPlace b j' = j) j'
    obtain ⟨b', j₂, rfl⟩ : ∃ b j, endPlace b j = j'' :=
      (by decide : ∀ j : Fin 6, ∃ b j', endPlace b j' = j) j''
    rw [hend, hend] at h
    have hbb : b = b' := by
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj (i, b) (i, b') (by simp [hne]))
        ((hvT _ _).2 ⟨j, rfl⟩) (h ▸ (hvT _ _).2 ⟨j₂, rfl⟩)
    subst hbb
    rw [hv (i, b) (Fin.ext h)]
  let bands : List (List ℕ) := List.ofFn fun i => List.ofFn (lab i)
  have hlen : bands.length = m := List.length_ofFn
  have hget : ∀ (i : Fin bands.length) (j : Fin 6),
      (bands[i]).getD j 0 = lab (finCongr hlen i) j := fun i j => by
    simp only [bands, Fin.getElem_fin, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    rfl
  have hcorner : ∀ (i : Fin bands.length) (b : Bool),
      endCorner P bands (i, b) = v (finCongr hlen i, b) := fun i b => funext fun j => by
    refine Fin.ext ?_
    show min ((bands[i]).getD (endPlace b j) 0) P.1 = _
    rw [hget, hend]
    exact min_eq_left (Nat.le_of_lt_succ (v _ j).isLt)
  have htri : endTriangles bands = (List.finRange m).flatMap fun i =>
      [List.ofFn fun j => (v (i, false) j : ℕ), List.ofFn fun j => (v (i, true) j : ℕ)] := by
    simp only [endTriangles, bands, List.ofFn_eq_map, List.flatMap_map]
    refine List.flatMap_congr fun i _ => ?_
    simp [lab, List.finRange_succ]
  have hmem : ∀ t, t ∈ endTriangles bands ↔
      ∃ k, t = List.ofFn fun j => (v k j : ℕ) := fun t => by
    rw [htri]
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
      or_false, Prod.exists, Bool.exists_bool]
  have hnodup : (endTriangles bands).Nodup := by
    rw [htri, List.nodup_flatMap]
    have hne : ∀ j k, j ≠ k → (List.ofFn fun a => (v j a : ℕ)) ≠ List.ofFn fun a => (v k a : ℕ) :=
      fun j k hjk h => by
        have h0 : (v j 0 : ℕ) = v k 0 := by rw [List.ofFn_inj] at h; exact congrFun h 0
        exact Finset.disjoint_left.1 (hdisj j k hjk) ((hvT _ _).2 ⟨0, rfl⟩)
          (h0 ▸ (hvT _ _).2 ⟨0, rfl⟩)
    refine ⟨fun i _ => ?_, (List.nodup_finRange m).imp fun {i i'} hii t ht ht' => ?_⟩
    · simpa using hne (i, false) (i, true) (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ht'
      rcases ht with rfl | rfl <;> rcases ht' with h | h <;>
        exact hne _ _ (fun e => hii (congrArg Prod.fst e)) h
  refine ⟨bands, hlen, ?_, hcorner⟩
  simp only [isBands, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
  refine ⟨⟨⟨fun q hq => ?_, fun i hi => ?_⟩, fun t ht => ?_⟩, fun M hM n hn n' hn' => ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    simp
  · have hnd : bands.flatten.Nodup := by
      refine List.nodup_flatten.2 ⟨fun q hq => ?_, List.pairwise_ofFn.2 fun i i' hii a ha ha' => ?_⟩
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
        exact List.nodup_ofFn.2 (hlabinj i)
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
        obtain ⟨j', hj'⟩ := List.mem_ofFn.1 ha'
        obtain ⟨b, hb⟩ := hlabT i j
        obtain ⟨b', hb'⟩ := hlabT i' j'
        exact Finset.disjoint_left.1
          (hdisj (i, b) (i', b') fun e => hii.ne (congrArg Prod.fst e)) hb (hj' ▸ hb')
    rw [List.getD_eq_getElem _ _ hi]
    exact hnd.idxOf_getElem i hi
  · obtain ⟨k, rfl⟩ := (hmem t).1 ht
    obtain ⟨s, hs, hse⟩ := (hT k).exists_mem_sideList hP
    refine ⟨s, hs, fun a ha => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
    exact ⟨_, (hse _).2 ((hvT _ _).2 ⟨j, rfl⟩), rfl⟩
  · by_contra h
    simp only [not_or, Bool.not_eq_false] at h
    obtain ⟨hne, h1, h2⟩ := h
    rw [List.getD_eq_getElem _ _ hn] at h1
    rw [List.getD_eq_getElem _ _ hn'] at h2
    obtain ⟨k, hk⟩ := (hmem _).1 (List.getElem_mem hn)
    obtain ⟨k', hk'⟩ := (hmem _).1 (List.getElem_mem hn')
    rw [hk] at h1
    rw [hk'] at h2
    obtain ⟨a, haM, ha⟩ := NormalSurfaces.Haken.sharesLabel_iff.1 h1
    obtain ⟨b, hbM, hb⟩ := NormalSurfaces.Haken.sharesLabel_iff.1 h2
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨j', rfl⟩ := List.mem_ofFn.1 hb
    obtain rfl := hsep M hM k k' _ haM ((hvT _ _).2 ⟨j, rfl⟩) _ hbM ((hvT _ _).2 ⟨j', rfl⟩)
    exact hne (hnodup.getElem_inj_iff.1 (hk.trans hk'.symm))

end LowDimensionalTopology.DiscDatum
