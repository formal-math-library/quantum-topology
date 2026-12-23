import Canon.Other.Proofs.HigherCategory.Bordism.Realisation
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimesAsCoordinates

/-!
# Times read as coordinates, and back

Reading the first `d` of `d + r` times as coordinates of `ℝ^∞` is a linear homeomorphism. A family
of bordisms in `d + r` directions that lies in the gaps of the first `d` becomes one of dimension
`d + r` in the last `r` directions; conversely a family of the latter kind whose first `d`
coordinates avoid the intervals of given further directions becomes one of the former, of which it
is the looping when those coordinates stay inside the given boxes.

## Main definitions

* `Canon.Bordism.BordismFamilyOfDim.unprepend`: the family in all directions.
-/

open CategoryTheory Set Filter Topology

noncomputable section

namespace Canon.Bordism

variable {d r m m' l N : ℕ} {k' : Fin r → ℕ} {K K' : Fin (d + r) → ℕ}
  {M : Set (Point (d + r) l)}

@[simp]
theorem prependTimesEquiv_apply (p : Ambient (d + r)) :
    prependTimesEquiv d r p = prependTimes d p := rfl

@[simp]
theorem prependTimesHomeomorph_apply (p : Point (d + r) l) :
    prependTimesHomeomorph d r l p = (prependTimes d p.1, p.2) := rfl

/-- The first coordinates read off after prepending are the first times. -/
theorem prependTimes_fst_castAdd (p : Ambient (d + r)) (i : Fin d) :
    (prependTimes d p).1 i = p.2 (Fin.castAdd r i) :=
  dif_pos i.isLt

/-! ### The family in all directions -/

namespace BordismFamilyOfDim

variable {a b : SimplexCategory}

/-- The family in all directions of which `v` is the looping: the first `d` coordinates are read as
times and the result is cut to the box of `I`. -/
def unprepend (v : BordismFamilyOfDim (d + r) r m k' l) (I : IntervalGrid K l)
    (hI : v.intervals.IsTailOf I)
    (hgap : ∀ β, ∀ q ∈ v.part β, ∀ (i : Fin d) (j : Fin (K (Fin.castAdd r i) + 1)),
      q.1.1 i ∉ Icc ((I (Fin.castAdd r i)).lo j q.2) ((I (Fin.castAdd r i)).hi j q.2)) :
    BordismFamily (d + r) m K l where
  intervals := I
  part β := {p | timeParam p ∈ I.box ∧ prependTimesHomeomorph d r l p ∈ v.part β}
  isBordismFamily β :=
    have h := (v.isBordismFamily β).preimage_prependTimes hI (hgap β)
    ⟨h.mem_box, h.exists_chart, h.isClosed, h.proper, h.bounded, h.submersive⟩
  disjoint _ _ h := disjoint_left.2 fun _ hp hp' ↦ disjoint_left.1 (v.disjoint h) hp.2 hp'.2

@[simp]
theorem unprepend_intervals {v : BordismFamilyOfDim (d + r) r m k' l} {I : IntervalGrid K l}
    {hI : v.intervals.IsTailOf I} {hgap} : (v.unprepend I hI hgap).intervals = I := rfl

theorem mem_unprepend_part {v : BordismFamilyOfDim (d + r) r m k' l} {I : IntervalGrid K l}
    {hI : v.intervals.IsTailOf I} {hgap} {β : Fin m} {p : Point (d + r) l} :
    p ∈ (v.unprepend I hI hgap).part β ↔
      timeParam p ∈ I.box ∧ prependTimesHomeomorph d r l p ∈ v.part β := Iff.rfl

/-- When the first coordinates stay inside the box of two intervals in each of their directions,
`v` is the looping of the family in all directions. -/
theorem isLoopingOf_unprepend {v : BordismFamilyOfDim (d + r) r m k' l} {I : IntervalGrid K l}
    {hI : v.intervals.IsTailOf I} {hgap} (hK : ∀ i : Fin d, K (Fin.castAdd r i) = 1)
    (hin : ∀ β, ∀ q ∈ v.part β, ∀ i : Fin d, q.1.1 i ∈
      Ioo ((I (Fin.castAdd r i)).lo 0 q.2) ((I (Fin.castAdd r i)).hi (Fin.last _) q.2)) :
    IsLoopingOf v (v.unprepend I hI hgap).toOfDim := by
  refine ⟨hI, fun β p hp i j ↦ ?_, fun β ↦ Set.ext fun q ↦ ⟨fun hq ↦ ?_, ?_⟩, hK⟩
  · simpa [prependTimes_fst_castAdd] using hgap β _ hp.2 i j
  · obtain ⟨p, rfl⟩ := (prependTimesHomeomorph d r l).surjective q
    refine ⟨p, ⟨hI.mem_box_iff.2 ⟨fun i ↦ ?_, (v.isBordismFamily β).mem_box _ hq⟩, hq⟩, rfl⟩
    simpa [prependTimes_fst_castAdd] using hin β _ hq i
  · rintro ⟨p, hp, rfl⟩
    exact hp.2

/-- A family is recovered from its looping. -/
theorem eq_unprepend_of_isLoopingOf {v : BordismFamilyOfDim (d + r) r m k' l}
    {w : BordismFamily (d + r) m K l} (h : IsLoopingOf v w.toOfDim) {hgap} :
    v.unprepend w.intervals h.1 hgap = w := by
  refine BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)
  show timeParam p ∈ w.intervals.box ∧ prependTimesHomeomorph d r l p ∈ v.part β ↔ _
  rw [h.2.2.1 β]
  exact (and_congr_right' (prependTimesHomeomorph d r l).injective.mem_set_image).trans
    (and_iff_right_of_imp ((w.isBordismFamily β).mem_box p))

variable {v : BordismFamilyOfDim (d + r) r m k' b.len} {I : IntervalGrid K b.len}
  {k'' : Fin r → ℕ}

/-- The tail of a reindexed grid is the reindexed tail when the index maps agree. -/
theorem _root_.Canon.Bordism.IntervalGrid.IsTailOf.reindex {J : IntervalGrid k' b.len}
    (hI : J.IsTailOf I) (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1))
    (g' : ∀ i, Fin (k'' i + 1) →o Fin (k' i + 1)) (f : a ⟶ b)
    (hg : ∀ i, ∃ h : k'' i = K' (Fin.natAdd d i),
      ∀ j, (g' i j : ℕ) = g (Fin.natAdd d i) (Fin.cast (by rw [h]) j)) :
    (J.reindex g' f).IsTailOf (I.reindex g f) := fun i ↦ by
  obtain ⟨hk, e⟩ := hI i
  obtain ⟨hk', hg'⟩ := hg i
  refine ⟨hk', fun j s ↦ ?_⟩
  have hj : Fin.cast (by rw [hk]) (g' i j) = g (Fin.natAdd d i) (Fin.cast (by rw [hk']) j) :=
    Fin.ext (hg' j)
  obtain ⟨e₁, e₂⟩ := e (g' i j) (TopologicalSimplex.map f s)
  rw [hj] at e₁ e₂
  exact ⟨e₁, e₂⟩

/-- Reindexed families still avoid the reindexed intervals. -/
theorem notMem_Icc_reindex
    (hgap : ∀ β, ∀ q ∈ v.part β, ∀ (i : Fin d) (j : Fin (K (Fin.castAdd r i) + 1)),
      q.1.1 i ∉ Icc ((I (Fin.castAdd r i)).lo j q.2) ((I (Fin.castAdd r i)).hi j q.2))
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1))
    (g' : ∀ i, Fin (k'' i + 1) →o Fin (k' i + 1)) (f : a ⟶ b) :
    ∀ β, ∀ q ∈ (v.reindex φ g' f).part β, ∀ (i : Fin d) (j : Fin (K' (Fin.castAdd r i) + 1)),
      q.1.1 i ∉ Icc ((I.reindex g f (Fin.castAdd r i)).lo j q.2)
        ((I.reindex g f (Fin.castAdd r i)).hi j q.2) := by
  rintro β q ⟨-, γ, -, hq⟩ i j
  exact hgap γ _ hq i (g _ j)

/-- Unprepending commutes with reindexing. -/
theorem reindex_unprepend {hI : v.intervals.IsTailOf I} {hgap}
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1))
    (g' : ∀ i, Fin (k'' i + 1) →o Fin (k' i + 1)) (f : a ⟶ b)
    (hI' : (v.reindex φ g' f).intervals.IsTailOf (I.reindex g f)) {hgap'} :
    (v.unprepend I hI hgap).reindex φ g f =
      (v.reindex φ g' f).unprepend (I.reindex g f) hI' hgap' := by
  refine BordismFamily.ext rfl (funext fun β' ↦ Set.ext fun p ↦ ?_)
  constructor
  · rintro ⟨hb, β, hβ, -, hp⟩
    exact ⟨hb, (hI'.mem_box_iff.1 hb).2, β, hβ, hp⟩
  · rintro ⟨hb, -, β, hβ, hp⟩
    exact ⟨hb, β, hβ, I.mapsTo_box_reindex g f (x := timeParam p) hb, hp⟩

end BordismFamilyOfDim

end Canon.Bordism
