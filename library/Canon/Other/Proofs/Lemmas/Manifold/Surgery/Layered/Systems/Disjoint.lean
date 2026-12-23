import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CutSystems
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Sides
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.VertexMap

/-!
# A curve of one system off all curves of another

A curve off all curves of a maximal cut system divides their complement into two parts. If it
belongs to a second system, it may replace one of the curves which the second system lacks.

## Main results

* `Canon.exists_preconnected_cover_diff`
* `Canon.CutVertex.exists_isPreconnected_exchange`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- A curve leaves an open connected set in at most two connected pieces. -/
theorem exists_preconnected_cover_diff (o : ManifoldOrientation (𝓡 2) F) {U : Set F}
    (hU : IsOpen U) (hc : IsPreconnected U) {γ : SimpleClosedCurve (𝓡 2) F} (hγ : γ.range ⊆ U) :
    ∃ A B : Set F, IsOpen A ∧ IsOpen B ∧ IsPreconnected A ∧ IsPreconnected B ∧
      U \ γ.range = A ∪ B := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  obtain ⟨e, he, hcore, heU⟩ := γ.exists_band_subset o hU hγ
  set V := U \ γ.range with hV
  have hVo : IsOpen V := hU.sdiff γ.isCompact_range.isClosed
  have hside : ∀ {S : Set ℝ} (s : ℝ), IsConnected S → (0 : ℝ) ∉ S → s ∈ S →
      e '' (univ ×ˢ S) ⊆ connectedComponentIn V (e (0, s)) := fun s hS h0 hs =>
    (he.isConnected_image_prod hS).isPreconnected.subset_connectedComponentIn
      ⟨(0, s), ⟨trivial, hs⟩, rfl⟩ (subset_inter ((image_subset_range _ _).trans heU)
        (he.image_prod_subset_compl hcore h0))
  have hP := hside (1 : ℝ) isConnected_Ioi self_notMem_Ioi (mem_Ioi.2 one_pos)
  have hN := hside (-1 : ℝ) isConnected_Iio self_notMem_Iio (mem_Iio.2 neg_one_lt_zero)
  refine ⟨_, _, hVo.connectedComponentIn (x := e (0, 1)), hVo.connectedComponentIn (x := e (0, -1)),
    isPreconnected_connectedComponentIn, isPreconnected_connectedComponentIn,
    subset_antisymm (fun z hz => ?_)
      (union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _))⟩
  by_contra hne
  rw [mem_union, not_or] at hne
  -- otherwise the component of `z` is separated from the band and all other components
  set R : Set F := {w ∈ V | w ∉ connectedComponentIn V z} with hR
  have hRo : IsOpen R := isOpen_iff_forall_mem_open.2 fun w hw =>
    ⟨connectedComponentIn V w, fun v hv => ⟨connectedComponentIn_subset _ _ hv, fun hvz =>
        hw.2 (connectedComponentIn_eq hvz ▸ connectedComponentIn_eq hv ▸
          mem_connectedComponentIn hw.1)⟩,
      hVo.connectedComponentIn, mem_connectedComponentIn hw.1⟩
  obtain ⟨p, -, hp, hp'⟩ := hc (connectedComponentIn V z) (R ∪ range e)
    hVo.connectedComponentIn (hRo.union he.isOpen_range)
    (fun w hw => by
      by_cases hwγ : w ∈ γ.range
      · obtain ⟨t, rfl⟩ := hwγ
        exact .inr (.inr ⟨(t, 0), hcore t⟩)
      · by_cases hwz : w ∈ connectedComponentIn V z
        · exact .inl hwz
        · exact .inr (.inl ⟨⟨hw, hwγ⟩, hwz⟩))
    ⟨z, hz.1, mem_connectedComponentIn hz⟩ ⟨_, hγ ⟨0, rfl⟩, .inr ⟨(0, 0), hcore 0⟩⟩
  rcases hp' with hp' | hp'
  · exact hp'.2 hp
  rcases IsAnnularBand.range_subset_sides hcore hp' with (h | h) | h
  · refine hne.1 ?_
    rw [connectedComponentIn_eq (hP h), ← connectedComponentIn_eq hp]
    exact mem_connectedComponentIn hz
  · exact (connectedComponentIn_subset _ _ hp).2 h
  · refine hne.2 ?_
    rw [connectedComponentIn_eq (hN h), ← connectedComponentIn_eq hp]
    exact mem_connectedComponentIn hz

namespace CutVertex

variable {n : ℕ}

/-- The complement of the curves of a system other than the `i`-th one. -/
def complExcept (x : CutVertex n F) (i : Fin n) : Set F :=
  (⋃ l ∈ ({i}ᶜ : Set (Fin n)), (x.curve l).range)ᶜ

omit [IsManifold (𝓡 2) ∞ F] in
/-- The complement of the other curves is open. -/
theorem isOpen_complExcept (x : CutVertex n F) (i : Fin n) : IsOpen (x.complExcept i) :=
  ((toFinite _).isClosed_biUnion fun l _ => (x.curve l).isCompact_range.isClosed).isOpen_compl

omit [T2Space F] in
/-- The complement of the other curves is connected. -/
theorem isPreconnected_complExcept (x : CutVertex n F) (i : Fin n) :
    IsPreconnected (x.complExcept i) :=
  x.isCutSystem.isPreconnected_compl _

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A set is in the complement of the other curves when it misses each of them. -/
theorem subset_complExcept_iff {x : CutVertex n F} {i : Fin n} {S : Set F} :
    S ⊆ x.complExcept i ↔ ∀ l, l ≠ i → Disjoint (x.curve l).range S := by
  simp only [complExcept, subset_compl_iff_disjoint_left, disjoint_iUnion₂_left,
    mem_compl_iff, mem_singleton_iff]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The curve left out lies in the complement of the others. -/
theorem range_subset_complExcept (x : CutVertex n F) (i : Fin n) :
    (x.curve i).range ⊆ x.complExcept i :=
  subset_complExcept_iff.2 fun _ hl => x.isCutSystem.1 hl

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Without the curve left out, the complement of the others is the complement of all. -/
theorem complExcept_diff_range (x : CutVertex n F) (i : Fin n) :
    x.complExcept i \ (x.curve i).range = (⋃ l, (x.curve l).range)ᶜ := by
  ext p
  simp only [complExcept, mem_sdiff, mem_compl_iff, mem_iUnion, mem_singleton_iff, not_exists]
  exact ⟨fun ⟨h, hi⟩ l hl => if hli : l = i then hi (hli ▸ hl) else h l hli hl,
    fun h => ⟨fun l _ hl => h l hl, h i⟩⟩

/-- A curve of a second system off all curves of a system can replace one of its curves which
the second system lacks. -/
theorem exists_isPreconnected_exchange (o : ManifoldOrientation (𝓡 2) F) (x y : CutVertex n F)
    (k : Fin n) (hk : ∀ l, Disjoint (x.curve l).range (y.curve k).range) :
    ∃ i, (∀ l, (y.curve l).range ≠ (x.curve i).range) ∧
      IsPreconnected (x.complExcept i \ (y.curve k).range) := by
  set γ := y.curve k with hγ
  set C := (⋃ l, (x.curve l).range)ᶜ \ γ.range with hC
  have hγX : γ.range ⊆ (⋃ l, (x.curve l).range)ᶜ := by
    rw [subset_compl_iff_disjoint_left, disjoint_iUnion_left]
    exact hk
  obtain ⟨A, B, hA, hB, hAc, hBc, hAB⟩ := exists_preconnected_cover_diff o
    (isClosed_iUnion_of_finite fun l => (x.curve l).isCompact_range.isClosed).isOpen_compl
    x.isCutSystem.2.isPreconnected hγX
  have hnot : ¬IsPreconnected C := x.maximal γ hk
  have hAB' : Disjoint A B := disjoint_left.2 fun p hp hp' =>
    hnot (hC ▸ hAB ▸ hAc.union p hp hp' hBc)
  have hne : A.Nonempty ∧ B.Nonempty := by
    constructor <;> (by_contra h; rw [not_nonempty_iff_eq_empty] at h; apply hnot)
    · rw [hC, hAB, h, empty_union]; exact hBc
    · rw [hC, hAB, h, union_empty]; exact hAc
  -- an open set inside the curves is empty
  have hthin : ∀ O : Set F, IsOpen O → O ∩ C = ∅ → O = ∅ := fun O hO h => by
    refine subset_empty_iff.1 ((interior_maximal ?_ hO).trans
      (interior_eq_empty_of_subset_curves (I := 𝓡 2) (by simp)
        (γ := fun j : Option (Fin n) => (j.elim γ x.curve).toFun) (s := fun _ => univ)
        (K := (⋃ l, (x.curve l).range) ∪ γ.range)
        (fun j t _ => ((j.elim γ x.curve).contMDiff_toFun t).of_le (by simp)) ?_).subset)
    · intro p hp
      by_contra hn
      rw [mem_union, not_or] at hn
      exact (eq_empty_iff_forall_notMem.1 h) p ⟨hp, hn⟩
    · simp only [image_univ]
      refine union_subset (iUnion_subset fun l => ?_) ?_
      · exact subset_iUnion (fun j : Option (Fin n) => range (j.elim γ x.curve).toFun) (some l)
      · exact subset_iUnion (fun j : Option (Fin n) => range (j.elim γ x.curve).toFun) none
  by_contra hcon
  push Not at hcon
  set M : Set (Fin n) := {i | ∀ l, (y.curve l).range ≠ (x.curve i).range} with hM
  -- for a curve the second system lacks, the part holding it
  have hsep : ∀ i ∈ M, ∃ u v : Set F, IsOpen u ∧ IsOpen v ∧ (x.curve i).range ⊆ u ∧
      Disjoint u v ∧ ((A ⊆ u ∧ B ⊆ v) ∨ (B ⊆ u ∧ A ⊆ v)) := by
    intro i hi
    set W := x.complExcept i \ γ.range with hW
    have hWo : IsOpen W := (x.isOpen_complExcept i).sdiff γ.isCompact_range.isClosed
    have hxW : (x.curve i).range ⊆ W := subset_sdiff.2 ⟨x.range_subset_complExcept i, hk i⟩
    have hCW : C ⊆ W := fun p hp => ⟨fun hm => hp.1 <| by
      obtain ⟨l, -, hl⟩ := mem_iUnion₂.1 hm
      exact mem_iUnion.2 ⟨l, hl⟩, hp.2⟩
    have hWC : W ⊆ C ∪ (x.curve i).range := fun p hp => by
      by_cases hpi : p ∈ (x.curve i).range
      · exact .inr hpi
      refine .inl ⟨fun hm => ?_, hp.2⟩
      obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      exact hp.1 (mem_biUnion (fun h : l = i => hpi (h ▸ hl)) hl)
    obtain ⟨u, v, hu, hv, hcov, hu', hv', huv⟩ : ∃ u v : Set F, IsOpen u ∧ IsOpen v ∧
        W ⊆ u ∪ v ∧ (W ∩ u).Nonempty ∧ (W ∩ v).Nonempty ∧ W ∩ (u ∩ v) = ∅ := by
      have := hcon i hi
      simp only [IsPreconnected, not_forall, not_nonempty_iff_eq_empty] at this
      obtain ⟨u, v, hu, hv, hcov, hu', hv', h⟩ := this
      exact ⟨u, v, hu, hv, hcov, hu', hv', h⟩
    have hxc : IsPreconnected (x.curve i).range :=
      isPreconnected_range (x.curve i).contMDiff_toFun.continuous
    obtain ⟨u, v, hu, hv, hxu, hcov, hdisj, hvne⟩ : ∃ u v : Set F, IsOpen u ∧ IsOpen v ∧
        (x.curve i).range ⊆ u ∧ W ⊆ u ∪ v ∧ Disjoint u v ∧ v.Nonempty := by
      have hd : Disjoint (W ∩ u) (W ∩ v) := disjoint_left.2 fun p h h' =>
        (eq_empty_iff_forall_notMem.1 huv) p ⟨h.1, h.2, h'.2⟩
      have hcov' : W ⊆ (W ∩ u) ∪ (W ∩ v) := fun p hp => (hcov hp).imp (⟨hp, ·⟩) (⟨hp, ·⟩)
      rcases hxc.subset_or_subset (hWo.inter hu) (hWo.inter hv) hd (hxW.trans hcov') with h | h
      · exact ⟨_, _, hWo.inter hu, hWo.inter hv, h, hcov', hd, hv'⟩
      · exact ⟨_, _, hWo.inter hv, hWo.inter hu, h, hcov'.trans (union_comm _ _).subset, hd.symm,
          hu'⟩
    refine ⟨u, v, hu, hv, hxu, hdisj, ?_⟩
    have hAW : A ⊆ u ∪ v := fun p hp => hcov (hCW (hC ▸ hAB ▸ .inl hp))
    have hBW : B ⊆ u ∪ v := fun p hp => hcov (hCW (hC ▸ hAB ▸ .inr hp))
    rcases hAc.subset_or_subset hu hv hdisj hAW with hA' | hA' <;>
      rcases hBc.subset_or_subset hu hv hdisj hBW with hB' | hB'
    · -- then the other part would lie inside the curves
      refine absurd (hthin v hv (eq_empty_iff_forall_notMem.2 fun p hp => ?_)) hvne.ne_empty
      exact disjoint_left.1 hdisj ((hAB.subset hp.2).elim (@hA' p) (@hB' p)) hp.1
    · exact .inl ⟨hA', hB'⟩
    · exact .inr ⟨hB', hA'⟩
    · refine absurd (hthin u hu (eq_empty_iff_forall_notMem.2 fun p hp => ?_))
        (Nonempty.mono hxu ⟨_, ⟨0, rfl⟩⟩).ne_empty
      exact disjoint_left.1 hdisj hp.1 ((hAB.subset hp.2).elim (@hA' p) (@hB' p))
  choose u v hu hv hxu huv hAB'' using hsep
  set OA := A ∪ ⋃ (i) (hi : i ∈ M) (_ : A ⊆ u i hi), u i hi with hOA
  set OB := B ∪ ⋃ (i) (hi : i ∈ M) (_ : B ⊆ u i hi), u i hi with hOB
  -- the curves of `y` which are among those of `x`, with the given one
  set T : Set (Fin n) := insert k {l | ∃ m, (y.curve l).range = (x.curve m).range} with hT
  obtain ⟨p, hpV, hpA, hpB⟩ := y.isCutSystem.isPreconnected_compl T OA OB
    (hA.union (isOpen_iUnion fun i => isOpen_iUnion fun hi => isOpen_iUnion fun _ => hu i hi))
    (hB.union (isOpen_iUnion fun i => isOpen_iUnion fun hi => isOpen_iUnion fun _ => hu i hi))
    (fun p hp => by
      have hpγ : p ∉ γ.range := fun h => hp (mem_biUnion (mem_insert k _) h)
      by_cases hpX : p ∈ ⋃ l, (x.curve l).range
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hpX
        have hiM : i ∈ M := fun l hl => hp (mem_biUnion (.inr ⟨i, hl⟩ : l ∈ T) (hl ▸ hi))
        rcases hAB'' i hiM with h | h
        · exact .inl (.inr (mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨hiM, h.1, hxu i hiM hi⟩⟩))
        · exact .inr (.inr (mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨hiM, h.1, hxu i hiM hi⟩⟩))
      · exact (hAB.subset ⟨hpX, hpγ⟩).imp (Or.inl ·) (Or.inl ·))
    (by
      obtain ⟨⟨p, hp⟩, -⟩ := hne
      refine ⟨p, fun hm => ?_, .inl hp⟩
      obtain ⟨hpX, hpγ⟩ := hAB.superset (.inl hp)
      obtain ⟨l, hl, hpl⟩ := mem_iUnion₂.1 hm
      rcases hl with rfl | ⟨m, hm'⟩
      · exact hpγ hpl
      · exact hpX (mem_iUnion.2 ⟨m, hm' ▸ hpl⟩))
    (by
      obtain ⟨-, p, hp⟩ := hne
      refine ⟨p, fun hm => ?_, .inl hp⟩
      obtain ⟨hpX, hpγ⟩ := hAB.superset (.inr hp)
      obtain ⟨l, hl, hpl⟩ := mem_iUnion₂.1 hm
      rcases hl with rfl | ⟨m, hm'⟩
      · exact hpγ hpl
      · exact hpX (mem_iUnion.2 ⟨m, hm' ▸ hpl⟩))
  have hsplit : ∀ i hi, (A ⊆ u i hi → B ⊆ v i hi) ∧ (B ⊆ u i hi → A ⊆ v i hi) := fun i hi => by
    rcases hAB'' i hi with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact ⟨fun _ => hb, fun h => absurd (huv i hi) (not_disjoint_iff.2
        ⟨_, h hne.2.some_mem, hb hne.2.some_mem⟩)⟩
    · exact ⟨fun h => absurd (huv i hi) (not_disjoint_iff.2
        ⟨_, h hne.1.some_mem, ha hne.1.some_mem⟩), fun _ => ha⟩
  simp only [hOA, hOB, mem_union, mem_iUnion] at hpA hpB
  rcases hpA with hpA | ⟨i, hi, hiA, hpi⟩ <;> rcases hpB with hpB | ⟨j, hj, hjB, hpj⟩
  · exact disjoint_left.1 hAB' hpA hpB
  · exact disjoint_left.1 (huv j hj) hpj ((hsplit j hj).2 hjB hpA)
  · exact disjoint_left.1 (huv i hi) hpi ((hsplit i hi).1 hiA hpB)
  · refine (eq_empty_iff_forall_notMem.1 (hthin (u i hi ∩ u j hj) ((hu i hi).inter (hu j hj))
      (eq_empty_iff_forall_notMem.2 fun q hq => ?_))) p ⟨hpi, hpj⟩
    rcases hAB.subset hq.2 with hqA | hqB
    · exact disjoint_left.1 (huv j hj) hq.1.2 ((hsplit j hj).2 hjB hqA)
    · exact disjoint_left.1 (huv i hi) hq.1.1 ((hsplit i hi).1 hiA hqB)

end CutVertex

end Canon
