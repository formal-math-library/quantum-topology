/-
The facts on side functions which the linking uses.
-/
import Canon.Lemmas.Surface.FlatCover.Crossing.Linking
import Canon.Lemmas.Surface.FlatCover.Injective
import Canon.Lemmas.Surface.FlatCover.Crossing.Paths
import Canon.Lemmas.Surface.FlatCover.Parity.Compact

/-!
# The facts on side functions

* `Surface.FlatCover.parityFacts`: without invariant leaves a flat cover on a simply connected
  space has the facts on side functions used by the linking.
-/

open Filter Topology Set

namespace Surface.FlatCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}

omit [TopologicalSpace X] in
/-- No piece ends at a point which is neither the beginning nor the end of one. -/
theorem ends_eq_zero_of_forall {ι : Type*} {g : ι → ℝ → X} {a : ι → ℝ} {x : X}
    (h0 : ∀ i, g i 0 ≠ x) (h1 : ∀ i, g i (a i) ≠ x) : ends g a x = 0 := by
  have e0 : {p ∈ passages g a x | p.2 = 0} = ∅ :=
    eq_empty_of_forall_notMem fun p hp => h0 p.1 (by simpa [← hp.2] using hp.1.2)
  have e1 : {p ∈ passages g a x | p.2 = a p.1} = ∅ :=
    eq_empty_of_forall_notMem fun p hp => h1 p.1 (by simpa [← hp.2] using hp.1.2)
  rw [ends, e0, e1, ncard_empty]

/-- **The facts on side functions hold.** -/
theorem parityFacts [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hn : D.NoInvariantLeaf) : D.ParityFacts where
  count g a f l T hP hf hl hT hfin h0 h1 hmT hT' := by
    classical
    have hinj : InjOn l (Icc (-T) T) := (hl.injOn hn ordConnected_univ).mono (subset_univ _)
    have hmeet : {r ∈ Icc (-T) T | l r ∈ pieceSet g a}.Finite := by
      refine Finite.of_finite_image ((hfin.image fun p => g p.1 p.2).subset ?_)
        (hinj.mono fun r hr => hr.1)
      rintro _ ⟨r, ⟨hr, hrL⟩, rfl⟩
      obtain ⟨n, t, ht, hnt⟩ := mem_iUnion.1 hrL
      exact ⟨(n, t), ⟨ht, r, hr, hnt.symm⟩, hnt⟩
    rw [hf.apply_eq_mul hP (by linarith) (Or.inl (hl.mono (subset_univ _)))
      (fun _ _ => mem_univ _) hmeet hmT hT' fun r hr _ => ends_eq_zero_of_forall
        (fun n e => h0 n (e ▸ mem_image_of_mem l hr)) fun n e => h1 n (e ▸ mem_image_of_mem l hr)]
    congr 2
    have himg : Set.MapsTo (fun p : ℤ × ℝ => g p.1 p.2)
        (hfin.toFinset : Set (ℤ × ℝ)) (hmeet.toFinset.image l : Set X) := by
      intro p hp
      obtain ⟨hp, r, hr, hrp⟩ := hfin.mem_toFinset.1 hp
      simp only [Finset.coe_image, mem_image, Finset.mem_coe, Finite.mem_toFinset, mem_ofPred_eq]
      exact ⟨r, ⟨hr, hrp ▸ mem_iUnion.2 ⟨p.1, p.2, hp, rfl⟩⟩, hrp⟩
    rw [ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_card_fiberwise himg,
      Finset.sum_image (fun r hr s hs => hinj (hmeet.mem_toFinset.1 hr).1
        (hmeet.mem_toFinset.1 hs).1)]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [multiplicity, ← ncard_coe_finset]
    congr 1
    ext p
    simp only [passages, Finset.coe_filter, Finite.mem_toFinset, mem_ofPred_eq]
    exact ⟨fun ⟨hp, he⟩ => ⟨⟨hp, r, (hmeet.mem_toFinset.1 hr).1, he.symm⟩, he⟩,
      fun ⟨⟨hp, _⟩, he⟩ => ⟨hp, he⟩⟩
  constant_far _ _ _ _ hP hev hf := hP.exists_compact_const hev hf
  exists_path _ hW hWc _ hy _ hz hyr hzr := by
    have h0 : D.IsPieces (fun i : Empty => (i.elim : ℝ → X)) (fun i => i.elim) :=
      ⟨fun i => i.elim, fun i => i.elim, locallyFinite_of_finite _⟩
    obtain ⟨m, g, a, hg, hg0, hg1, hj, hsub, -⟩ :=
      h0.exists_chain hW hWc hy hz hyr hzr (by simp [pieceSet]) (by simp [pieceSet])
    exact ⟨m, g, a, hg, hg0, hg1, hj, hsub⟩

end Surface.FlatCover
