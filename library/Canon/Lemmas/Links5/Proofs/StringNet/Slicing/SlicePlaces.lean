/-
The places of the legs of a slice.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.PLPictures
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.SliceSquare

/-!
# The places of the legs of a slice

The lowest slice of a sliced picture fills the lower half of the square. Stretched to the whole
square it is a slice with evenly spaced legs below and above.

## Main definitions and results

* `Links5.StringNet.strands`: the strands beside the event.
* `Links5.StringNet.isSlice_strands`: the slice.
-/

open CategoryTheory MonoidalCategory Set

namespace Links5.StringNet

open BordismPresentation.StringNet BordismPresentation.StringNets
open Canon.StringNet (SlicedNet)
open Canon.StringNet.SlicedNet (Segment endSegment abscissa middlePoint eventPoint passing)

universe s v u

/-- Halving the height. -/
noncomputable abbrev half : ℂ → ℂ := stretchIm (1 / 2) 0

theorem half_apply (z : ℂ) : half z = ⟨z.re, z.im / 2⟩ := by
  rw [half, stretchIm_apply]
  congr 1
  ring

theorem half_mem {z : ℂ} (hz : z ∈ unitSquare) : half z ∈ unitSquare := by
  rw [half_apply]
  exact ⟨hz.1, by simp only; linarith [hz.2.1], by simp only; linarith [hz.2.2]⟩

theorem half_injective : Function.Injective half := by
  intro z w h
  rw [half_apply, half_apply, Complex.mk.injEq] at h
  exact Complex.ext h.1 (by linarith [h.2])

theorem half_bottomPoint (n i : ℕ) :
    half (SlicedNet.bottomPoint n i) = SlicedNet.bottomPoint n i := by
  rw [half_apply]
  simp [SlicedNet.bottomPoint]

theorem half_topPoint (n i : ℕ) : half ⟨abscissa n i, 1⟩ = middlePoint n i :=
  half_apply _

variable {C : Type u}

/-- The points of a piece halved in height. -/
theorem half_path (p q : ℂ) (a : C × Bool) (t : ℝ) :
    half ((endSegment p q a).path t) = (endSegment (half p) (half q) a).path t := by
  obtain ⟨X, _ | _⟩ := a <;> simp only [half_apply] <;> apply Complex.ext <;>
    simp [endSegment, Segment.path] <;> ring

/-- A piece between points of the square stays in it. -/
theorem endSegment_path_mem {p q : ℂ} (hp : p ∈ unitSquare) (hq : q ∈ unitSquare) (a : C × Bool)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (endSegment p q a).path t ∈ unitSquare := by
  have key := Collar.endSegment_forall (P := (· ∈ unitSquare)) hp hq a
  simpa [Segment.path] using isPiece_unitSquare.convex key.1 key.2 (sub_nonneg.2 ht.2) ht.1
    (sub_add_cancel 1 t)

theorem IsDrawing.mem_unitSquare {𝓛 : List (Leg C × ℂ)} (hD : IsDrawing 𝓛) {x : Leg C × ℂ}
    (hx : x ∈ 𝓛) : x.1.point ∈ unitSquare ∧ x.2 ∈ unitSquare := by
  refine ⟨isPiece_unitSquare.frontier_subset (hD.mem_frontier x hx), ?_⟩
  rcases hD.partner x hx with h | h
  · exact interior_subset (interior_unitSquare ▸ h)
  · exact isPiece_unitSquare.frontier_subset (hD.mem_frontier _ h)

/-- The leg number `i` of `N` below. -/
noncomputable abbrev lowLeg (N i : ℕ) (a : C × Bool) : Leg C :=
  ⟨SlicedNet.bottomPoint N i, a⟩

/-- The leg number `i` of `N` above. -/
noncomputable abbrev highLeg (N i : ℕ) (a : C × Bool) : Leg C :=
  ⟨⟨abscissa N i, 1⟩, opposite a⟩

/-- Strands from the leg number `j` of `M` above and the following ones to the leg number `k` of `N`
below and the following ones. -/
noncomputable def strands (N M k j : ℕ) (L : List (C × Bool)) : List (Leg C × Leg C) :=
  L.mapIdx fun i a => (lowLeg N (k + i) a, highLeg M (j + i) a)

theorem map_fst_strands (N M k j : ℕ) (L : List (C × Bool)) :
    (strands N M k j L).map Prod.fst = L.mapIdx fun i a => lowLeg N (k + i) a :=
  List.ext_getElem (by simp [strands]) (by simp [strands])

theorem map_snd_strands (N M k j : ℕ) (L : List (C × Bool)) :
    (strands N M k j L).map Prod.snd = L.mapIdx fun i a => highLeg M (j + i) a :=
  List.ext_getElem (by simp [strands]) (by simp [strands])

/-- The legs below and the legs above of a slice are evenly spaced. -/
theorem isSideLegs_mapIdx (B T : List (C × Bool)) :
    IsSideLegs (B.mapIdx (lowLeg B.length)) [] (T.mapIdx (highLeg T.length)).reverse [] := by
  have hmono : ∀ {n i j : ℕ}, i < j → abscissa n i < abscissa n j := by
    intro n i j hij
    unfold abscissa
    gcongr
  refine ⟨?_, .nil, ?_, .nil, fun x hx => ?_, by simp, fun x hx => ?_, by simp⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa [SlicedNet.bottomPoint] using hmono hij
  · rw [List.pairwise_reverse, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa using hmono hij
  · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hx
    exact ⟨rfl, Collar.abscissa_mem hi⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 (List.mem_reverse.1 hx)
    exact ⟨rfl, Collar.abscissa_mem hi⟩

theorem mapIdx_append₃ {α β : Type*} (l m r : List α) (f : ℕ → α → β) :
    (l ++ (m ++ r)).mapIdx f = l.mapIdx f ++ (m.mapIdx (fun i => f (l.length + i)) ++
      r.mapIdx fun i => f (l.length + m.length + i)) := by
  simp only [List.mapIdx_append, add_comm, add_left_comm]

/-- **The lowest slice of a picture** with the ends `n` above and `m` below its event. -/
theorem isSlice_strands (l n m r : List (C × Bool)) {p : ℂ} (hp : p ∈ openUnitSquare) :
    IsSlice (strands (l.length + m.length + r.length) (l.length + n.length + r.length) 0 0 l)
      (strands (l.length + m.length + r.length) (l.length + n.length + r.length)
        (l.length + m.length) (l.length + n.length) r)
      (m.mapIdx fun i a => lowLeg (l.length + m.length + r.length) (l.length + i) a)
      (n.mapIdx fun i a => highLeg (l.length + n.length + r.length) (l.length + i) a) p := by
  refine ⟨?_, ?_, hp⟩
  · have := isSideLegs_mapIdx (l ++ (m ++ r)) (l ++ (n ++ r))
    rw [mapIdx_append₃, mapIdx_append₃] at this
    simpa [map_fst_strands, map_snd_strands, add_assoc] using this
  · intro x hx
    simp only [strands, List.mem_append, List.mem_mapIdx] at hx
    rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> rfl

/-- The legs of the lowest slice of a picture with the ends `n` above and `m` below its event,
between the ends `l` and `r`. -/
noncomputable abbrev lowLegs (l n m r : List (C × Bool)) (p : ℂ) : List (Leg C × ℂ) :=
  sliceLegs (strands (l.length + m.length + r.length) (l.length + n.length + r.length) 0 0 l)
    (strands (l.length + m.length + r.length) (l.length + n.length + r.length)
      (l.length + m.length) (l.length + n.length) r)
    (m.mapIdx fun i a => lowLeg (l.length + m.length + r.length) (l.length + i) a)
    (n.mapIdx fun i a => highLeg (l.length + n.length + r.length) (l.length + i) a) p

/-- **The pieces of the lowest slice of a picture.** -/
theorem exists_lowLegs_iff {l n m r : List (C × Bool)} {p : ℂ} {s : Segment C} :
    (∃ x ∈ lowLegs l n m r p, s = endSegment (half x.2) (half x.1.point) x.1.colour) ↔
      s ∈ passing l r n.length m.length ∨
      (∃ (i : ℕ) (h : i < m.length), s = endSegment (half p)
        (SlicedNet.bottomPoint (l.length + m.length + r.length) (l.length + i)) m[i]) ∨
      ∃ (i : ℕ) (h : i < n.length), s = endSegment
        (middlePoint (l.length + n.length + r.length) (l.length + i)) (half p) n[i] := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Collar.mem_passing]
    rcases mem_sliceLegs.1 hx with ⟨y, hy, hxy⟩ | ⟨hx1, hx2⟩
    · have key : ∀ (i j : ℕ) (a : C × Bool), y = (lowLeg (l.length + m.length + r.length) i a,
          highLeg (l.length + n.length + r.length) j a) →
          endSegment (half x.2) (half x.1.point) x.1.colour =
            endSegment (middlePoint (l.length + n.length + r.length) j)
              (SlicedNet.bottomPoint (l.length + m.length + r.length) i) a := by
        rintro i j a rfl
        rcases hxy with rfl | rfl
        · simp only [half_bottomPoint, half_topPoint]
        · simp only [half_bottomPoint, half_topPoint]
          exact endSegment_opposite _ _ _
      simp only [strands, List.mem_append, List.mem_mapIdx] at hy
      refine .inl ?_
      rcases hy with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact .inl ⟨i, hi, (key _ _ _ rfl).trans (by simp only [zero_add])⟩
      · exact .inr ⟨i, hi, key _ _ _ rfl⟩
    · obtain ⟨x, q⟩ := x
      obtain rfl : q = p := hx2
      simp only [List.mem_append, List.mem_mapIdx] at hx1
      rcases hx1 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact .inr (.inl ⟨i, hi, by rw [half_bottomPoint]⟩)
      · refine .inr (.inr ⟨i, hi, ?_⟩)
        rw [half_topPoint]
        exact endSegment_opposite _ _ _
  · intro h
    rw [Collar.mem_passing] at h
    rcases h with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · refine ⟨_, mem_sliceLegs.2 (.inl ⟨_, List.mem_append_left _ (List.mem_mapIdx.2 ⟨i, hi, rfl⟩),
        .inl rfl⟩), ?_⟩
      simp only [half_bottomPoint, half_topPoint, zero_add]
    · refine ⟨_, mem_sliceLegs.2 (.inl ⟨_, List.mem_append_right _ (List.mem_mapIdx.2 ⟨i, hi, rfl⟩),
        .inl rfl⟩), ?_⟩
      simp only [half_bottomPoint, half_topPoint]
    · refine ⟨(_, p), mem_sliceLegs.2 (.inr ⟨List.mem_append_left _
        (List.mem_mapIdx.2 ⟨i, hi, rfl⟩), rfl⟩), ?_⟩
      rw [half_bottomPoint]
    · refine ⟨(_, p), mem_sliceLegs.2 (.inr ⟨List.mem_append_right _
        (List.mem_mapIdx.2 ⟨i, hi, rfl⟩), rfl⟩), ?_⟩
      rw [half_topPoint]
      exact (endSegment_opposite _ _ _).symm

theorem map_fst_lowLegs (l n m r : List (C × Bool)) (p : ℂ) :
    (lowLegs l n m r p).map Prod.fst =
      (l ++ (m ++ r)).mapIdx (lowLeg (l.length + m.length + r.length)) ++
        ((l ++ (n ++ r)).mapIdx (highLeg (l.length + n.length + r.length))).reverse := by
  rw [map_fst_sliceLegs, map_fst_strands, map_fst_strands, map_snd_strands, map_snd_strands,
    mapIdx_append₃, mapIdx_append₃]
  simp

/-- The legs above of the lowest slice of a picture. -/
theorem exists_top_iff {l n m r : List (C × Bool)} {p z : ℂ} :
    ((∃ x ∈ lowLegs l n m r p, x.1.point = z) ∧ z.im = 1) ↔
      ∃ i < (l ++ (n ++ r)).length, z = ⟨abscissa (l ++ (n ++ r)).length i, 1⟩ := by
  have hM : (l ++ (n ++ r)).length = l.length + n.length + r.length := by simp [add_assoc]
  have h : (∃ x ∈ lowLegs l n m r p, x.1.point = z) ↔
      ∃ y ∈ (lowLegs l n m r p).map Prod.fst, y.point = z := by simp
  rw [h, map_fst_lowLegs]
  simp only [List.mem_append, List.mem_reverse, List.mem_mapIdx]
  constructor
  · rintro ⟨⟨_, ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩, rfl⟩, h1⟩
    · exact absurd h1 zero_ne_one
    · exact ⟨i, hi, by rw [hM]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨_, .inr ⟨i, hi, rfl⟩, by rw [hM]⟩, rfl⟩

end Links5.StringNet
