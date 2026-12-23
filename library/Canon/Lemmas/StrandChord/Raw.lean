/-
Finite sets of chords on strands: end points, ranks and renumbering of heights.
-/
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Prod

/-!
# Raw chord sets

A point is a pair `(strand, height)` in `ι × ℕ`, a chord is an unordered pair of points and a
raw chord set is a finite set of chords.  This file holds the bookkeeping that turns a raw chord
set into one whose heights are `0, 1, 2, …` on every strand, keeping their order.
-/

namespace StrandChord

namespace Raw

variable {ι : Type*} [DecidableEq ι]

/-- The end points of the chords of a raw chord set. -/
def points (T : Finset (Sym2 (ι × ℕ))) : Finset (ι × ℕ) :=
  T.biUnion Sym2.toFinset

/-- A point is an end point of a raw chord set when some chord of the set contains it. -/
theorem mem_points {T : Finset (Sym2 (ι × ℕ))} {x : ι × ℕ} :
    x ∈ points T ↔ ∃ c ∈ T, x ∈ c := by
  simp [points]

/-- A raw chord set is valid when no chord joins a point to itself and different chords have
no common end point. -/
def IsValid (T : Finset (Sym2 (ι × ℕ))) : Prop :=
  (∀ c ∈ T, ¬ c.IsDiag) ∧ ∀ c ∈ T, ∀ c' ∈ T, c ≠ c' → Disjoint c.toFinset c'.toFinset

instance decidableIsValid (T : Finset (Sym2 (ι × ℕ))) : Decidable (IsValid T) := by
  unfold IsValid
  infer_instance

/-- In a valid raw chord set, two chords with a common end point are equal. -/
theorem IsValid.eq_of_mem {T : Finset (Sym2 (ι × ℕ))} (hT : IsValid T) {c c' : Sym2 (ι × ℕ)}
    (hc : c ∈ T) (hc' : c' ∈ T) {x : ι × ℕ} (hx : x ∈ c) (hx' : x ∈ c') : c = c' := by
  by_contra hne
  have h := hT.2 c hc c' hc' hne
  rw [Finset.disjoint_left] at h
  exact h (Sym2.mem_toFinset.mpr hx) (Sym2.mem_toFinset.mpr hx')

/-- The position of a point among the points of `P` on its strand: its height is replaced by the
number of points of `P` that lie below it on the same strand. -/
def rank (P : Finset (ι × ℕ)) (x : ι × ℕ) : ι × ℕ :=
  (x.1, (P.filter (fun y => y.1 = x.1 ∧ y.2 < x.2)).card)

@[simp] theorem rank_fst (P : Finset (ι × ℕ)) (x : ι × ℕ) : (rank P x).1 = x.1 := rfl

/-- On one strand, a lower point of `P` has a smaller rank. -/
theorem rank_lt_rank {P : Finset (ι × ℕ)} {x y : ι × ℕ} (hx : x ∈ P) (h1 : x.1 = y.1)
    (h2 : x.2 < y.2) : (rank P x).2 < (rank P y).2 := by
  unfold rank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨x, ?_, ?_⟩
    · simp [hx, h1, h2]
    · simp
  · intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.1.trans h1, hz.2.2.trans h2⟩

/-- Renumbering the heights of the points of `P` loses no point. -/
theorem rank_injOn (P : Finset (ι × ℕ)) : Set.InjOn (rank P) (P : Set (ι × ℕ)) := by
  intro x hx y hy hxy
  have h1 : x.1 = y.1 := by
    have := congrArg Prod.fst hxy
    simpa using this
  have h2 : (rank P x).2 = (rank P y).2 := congrArg Prod.snd hxy
  rcases lt_trichotomy x.2 y.2 with h | h | h
  · exact absurd h2 (rank_lt_rank hx h1 h).ne
  · exact Prod.ext h1 h
  · exact absurd h2 (rank_lt_rank hy h1.symm h).ne'

/-- Below the rank of a point of `P` every height is the rank of a point of `P` on its strand. -/
theorem exists_rank_eq {P : Finset (ι × ℕ)} (x : ι × ℕ) {h : ℕ} (hh : h < (rank P x).2) :
    ∃ y ∈ P, rank P y = (x.1, h) := by
  set S := P.filter (fun y => y.1 = x.1 ∧ y.2 < x.2) with hS
  have hmaps : ∀ y ∈ S, (rank P y).2 ∈ Finset.range S.card := by
    intro y hy
    have hy' := Finset.mem_filter.mp hy
    exact Finset.mem_range.mpr (rank_lt_rank hy'.1 hy'.2.1 hy'.2.2)
  have hinj : Set.InjOn (fun y => (rank P y).2) (S : Set (ι × ℕ)) := by
    intro y hy z hz hyz
    have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
    have hz' := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
    exact rank_injOn P hy'.1 hz'.1 (Prod.ext (hy'.2.1.trans hz'.2.1.symm) hyz)
  have himg : S.image (fun y => (rank P y).2) = Finset.range S.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
      exact hmaps y hy
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hmem : h ∈ S.image (fun y => (rank P y).2) := by
    rw [himg]
    exact Finset.mem_range.mpr hh
  obtain ⟨y, hy, hyh⟩ := Finset.mem_image.mp hmem
  have hy' := Finset.mem_filter.mp hy
  exact ⟨y, hy'.1, Prod.ext hy'.2.1 hyh⟩

/-- The raw chord set with the same chords, the heights on each strand renumbered `0, 1, 2, …`
in their order. -/
def normalize (T : Finset (Sym2 (ι × ℕ))) : Finset (Sym2 (ι × ℕ)) :=
  T.image (Sym2.map (rank (points T)))

/-- A chord of the renumbered set is the image of a chord of the given set. -/
theorem mem_normalize {T : Finset (Sym2 (ι × ℕ))} {c : Sym2 (ι × ℕ)} :
    c ∈ normalize T ↔ ∃ d ∈ T, Sym2.map (rank (points T)) d = c := by
  simp [normalize]

/-- Renumbering keeps chords from joining a point to itself. -/
theorem normalize_not_isDiag {T : Finset (Sym2 (ι × ℕ))} (hT : IsValid T) :
    ∀ c ∈ normalize T, ¬ c.IsDiag := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := mem_normalize.mp hc
  induction d using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := fun h => hT.1 _ hd (Sym2.mk_isDiag_iff.mpr h)
    have hx : x ∈ points T := mem_points.mpr ⟨_, hd, Sym2.mem_mk_left x y⟩
    have hy : y ∈ points T := mem_points.mpr ⟨_, hd, Sym2.mem_mk_right x y⟩
    simp only [Sym2.map_mk, Sym2.mk_isDiag_iff]
    exact fun h => hxy (rank_injOn _ hx hy h)

/-- Renumbering keeps different chords disjoint. -/
theorem normalize_disjoint {T : Finset (Sym2 (ι × ℕ))} (hT : IsValid T) :
    ∀ c ∈ normalize T, ∀ c' ∈ normalize T, ∀ x, x ∈ c → x ∈ c' → c = c' := by
  intro c hc c' hc' x hx hx'
  obtain ⟨d, hd, rfl⟩ := mem_normalize.mp hc
  obtain ⟨d', hd', rfl⟩ := mem_normalize.mp hc'
  obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx
  obtain ⟨y', hy', hyy'⟩ := Sym2.mem_map.mp hx'
  have h1 : y ∈ points T := mem_points.mpr ⟨d, hd, hy⟩
  have h2 : y' ∈ points T := mem_points.mpr ⟨d', hd', hy'⟩
  have h3 : y' = y := rank_injOn _ h2 h1 hyy'
  subst h3
  rw [hT.eq_of_mem hd hd' hy hy']

/-- After renumbering, the heights used on each strand form an initial segment. -/
theorem normalize_lower (T : Finset (Sym2 (ι × ℕ))) :
    ∀ c ∈ normalize T, ∀ x, x ∈ c → ∀ h, h < x.2 → ∃ c' ∈ normalize T, (x.1, h) ∈ c' := by
  intro c hc x hx h hh
  obtain ⟨d, hd, rfl⟩ := mem_normalize.mp hc
  obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx
  obtain ⟨z, hz, hzr⟩ := exists_rank_eq (P := points T) y hh
  obtain ⟨e, he, hze⟩ := mem_points.mp hz
  refine ⟨Sym2.map (rank (points T)) e, mem_normalize.mpr ⟨e, he, rfl⟩, ?_⟩
  rw [rank_fst, ← hzr]
  exact Sym2.mem_map.mpr ⟨z, hze, rfl⟩

/-- Renumbering keeps different chords disjoint, in terms of their sets of end points. -/
theorem normalize_disjoint_toFinset {T : Finset (Sym2 (ι × ℕ))} (hT : IsValid T) :
    ∀ c ∈ normalize T, ∀ c' ∈ normalize T, c ≠ c' → Disjoint c.toFinset c'.toFinset := by
  intro c hc c' hc' hne
  rw [Finset.disjoint_left]
  intro x hx hx'
  exact hne (normalize_disjoint hT c hc c' hc' x (Sym2.mem_toFinset.mp hx) (Sym2.mem_toFinset.mp hx'))

/-- After renumbering, the heights used on each strand form an initial segment, in terms of the
sets of end points of the chords. -/
theorem normalize_lower_toFinset (T : Finset (Sym2 (ι × ℕ))) :
    ∀ c ∈ normalize T, ∀ x ∈ c.toFinset, ∀ h < x.2, ∃ c' ∈ normalize T, (x.1, h) ∈ c' := by
  intro c hc x hx h hh
  exact normalize_lower T c hc x (Sym2.mem_toFinset.mp hx) h hh

/-- The end points of a union of raw chord sets. -/
theorem points_union (S T : Finset (Sym2 (ι × ℕ))) : points (S ∪ T) = points S ∪ points T := by
  unfold points
  exact Finset.union_biUnion

/-- The end points of the empty raw chord set. -/
@[simp] theorem points_empty : points (∅ : Finset (Sym2 (ι × ℕ))) = ∅ := rfl

/-- Moving all points by a map moves the end points of a raw chord set by that map. -/
theorem points_image {κ : Type*} [DecidableEq κ] (φ : ι × ℕ → κ × ℕ)
    (T : Finset (Sym2 (ι × ℕ))) : points (T.image (Sym2.map φ)) = (points T).image φ := by
  ext x
  simp only [mem_points, Finset.mem_image]
  constructor
  · rintro ⟨c, ⟨d, hd, rfl⟩, hx⟩
    obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx
    exact ⟨y, ⟨d, hd, hy⟩, rfl⟩
  · rintro ⟨y, ⟨d, hd, hy⟩, rfl⟩
    exact ⟨Sym2.map φ d, ⟨d, hd, rfl⟩, Sym2.mem_map.mpr ⟨y, hy, rfl⟩⟩

/-- A set of points is lower when, with a point, it holds every lower point of its strand. -/
def IsLower (P : Finset (ι × ℕ)) : Prop :=
  ∀ x ∈ P, ∀ h < x.2, (x.1, h) ∈ P

/-- In a lower set of points the rank of a point is the point itself. -/
theorem rank_eq_self {P : Finset (ι × ℕ)} (hP : IsLower P) {x : ι × ℕ} (hx : x ∈ P) :
    rank P x = x := by
  have h : P.filter (fun y => y.1 = x.1 ∧ y.2 < x.2) =
      (Finset.range x.2).image (fun h => (x.1, h)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨y.2, h2, Prod.ext h1.symm rfl⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨hP x hx h hh, rfl, hh⟩
  have hinj : Function.Injective (fun h : ℕ => (x.1, h)) := fun a b hab => (Prod.mk.inj hab).2
  unfold rank
  rw [h, Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- In a lower set of points, the heights on the strand `i` are those below the number of
points on that strand. -/
theorem mem_iff_lt_card {P : Finset (ι × ℕ)} (hP : IsLower P) (i : ι) (h : ℕ) :
    (i, h) ∈ P ↔ h < (P.filter (fun x => x.1 = i)).card := by
  have hinj : Function.Injective (fun k : ℕ => (i, k)) := fun a b hab => (Prod.mk.inj hab).2
  constructor
  · intro hx
    have hsub : (Finset.range (h + 1)).image (fun k => (i, k)) ⊆ P.filter (fun x => x.1 = i) := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_range, Nat.lt_succ_iff] at hk
      rcases hk.lt_or_eq with hk | rfl
      · exact Finset.mem_filter.mpr ⟨hP _ hx k hk, rfl⟩
      · exact Finset.mem_filter.mpr ⟨hx, rfl⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at this
    omega
  · intro hlt
    by_contra hx
    have hsub : P.filter (fun x => x.1 = i) ⊆ (Finset.range h).image (fun k => (i, k)) := by
      intro y hy
      obtain ⟨hyP, hyi⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_image.mpr ⟨y.2, Finset.mem_range.mpr ?_, Prod.ext hyi.symm rfl⟩
      by_contra hge
      rw [not_lt] at hge
      rcases hge.lt_or_eq with hgt | heq
      · exact hx (hyi ▸ hP y hyP h hgt)
      · exact hx (by rw [heq, ← hyi]; exact hyP)
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at this
    omega

/-- A raw chord set whose end points form a lower set is not changed by renumbering. -/
theorem normalize_eq_self {T : Finset (Sym2 (ι × ℕ))} (hT : IsLower (points T)) :
    normalize T = T := by
  unfold normalize
  have h : ∀ c ∈ T, Sym2.map (rank (points T)) c = c := by
    intro c hc
    induction c using Sym2.ind with
    | _ x y =>
      rw [Sym2.map_mk, rank_eq_self hT (mem_points.mpr ⟨_, hc, Sym2.mem_mk_left x y⟩),
        rank_eq_self hT (mem_points.mpr ⟨_, hc, Sym2.mem_mk_right x y⟩)]
  rw [Finset.image_congr (g := id) (fun c hc => h c hc), Finset.image_id]

/-- A map of points that is one-to-one on the end points of a raw chord set is one-to-one on its
chords. -/
theorem map_injOn {κ : Type*} {T : Finset (Sym2 (ι × ℕ))} {φ : ι × ℕ → κ × ℕ}
    (hφ : Set.InjOn φ (points T : Set (ι × ℕ))) :
    Set.InjOn (Sym2.map φ) (T : Set (Sym2 (ι × ℕ))) := by
  intro c hc d hd hcd
  induction c using Sym2.ind with
  | _ x y =>
    induction d using Sym2.ind with
    | _ u v =>
      have hx : x ∈ points T := mem_points.mpr ⟨_, hc, Sym2.mem_mk_left x y⟩
      have hy : y ∈ points T := mem_points.mpr ⟨_, hc, Sym2.mem_mk_right x y⟩
      have hu : u ∈ points T := mem_points.mpr ⟨_, hd, Sym2.mem_mk_left u v⟩
      have hv : v ∈ points T := mem_points.mpr ⟨_, hd, Sym2.mem_mk_right u v⟩
      rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hcd
      rw [Sym2.eq_iff]
      rcases hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hφ hx hu h1, hφ hy hv h2⟩
      · exact Or.inr ⟨hφ hx hv h1, hφ hy hu h2⟩

/-- A map of points that is one-to-one on the end points of a valid raw chord set carries it to
a valid raw chord set. -/
theorem IsValid.image {κ : Type*} [DecidableEq κ] {T : Finset (Sym2 (ι × ℕ))} (hT : IsValid T)
    {φ : ι × ℕ → κ × ℕ} (hφ : Set.InjOn φ (points T : Set (ι × ℕ))) :
    IsValid (T.image (Sym2.map φ)) := by
  constructor
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    induction d using Sym2.ind with
    | _ x y =>
      rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
      intro hxy
      exact hT.1 _ hd (Sym2.mk_isDiag_iff.mpr (hφ (mem_points.mpr ⟨_, hd, Sym2.mem_mk_left x y⟩)
        (mem_points.mpr ⟨_, hd, Sym2.mem_mk_right x y⟩) hxy))
  · intro c hc c' hc' hne
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hc'
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hz)
    obtain ⟨x', hx', hxx'⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hz')
    have := hφ (mem_points.mpr ⟨d', hd', hx'⟩) (mem_points.mpr ⟨d, hd, hx⟩) hxx'
    subst this
    exact hne (by rw [hT.eq_of_mem hd hd' hx hx'])

omit [DecidableEq ι] in
/-- A map of points that keeps strands and the order of heights along each strand is one-to-one
on the points in question. -/
theorem injOn_of_strictMono {P : Finset (ι × ℕ)} {φ : ι × ℕ → ι × ℕ}
    (h1 : ∀ x ∈ P, (φ x).1 = x.1)
    (h2 : ∀ x ∈ P, ∀ y ∈ P, x.1 = y.1 → x.2 < y.2 → (φ x).2 < (φ y).2) :
    Set.InjOn φ (P : Set (ι × ℕ)) := by
  intro x hx y hy hxy
  have hs : x.1 = y.1 := by rw [← h1 x hx, ← h1 y hy, hxy]
  rcases lt_trichotomy x.2 y.2 with h | h | h
  · exact absurd (congrArg Prod.snd hxy) (h2 x hx y hy hs h).ne
  · exact Prod.ext hs h
  · exact absurd (congrArg Prod.snd hxy) (h2 y hy x hx hs.symm h).ne'

/-- Ranks are not changed by a map of points that keeps strands and the order of heights along
each strand. -/
theorem rank_image {P : Finset (ι × ℕ)} {φ : ι × ℕ → ι × ℕ}
    (h1 : ∀ x ∈ P, (φ x).1 = x.1)
    (h2 : ∀ x ∈ P, ∀ y ∈ P, x.1 = y.1 → x.2 < y.2 → (φ x).2 < (φ y).2)
    {x : ι × ℕ} (hx : x ∈ P) : rank (P.image φ) (φ x) = rank P x := by
  have hinj := injOn_of_strictMono h1 h2
  have hset : (P.image φ).filter (fun z => z.1 = (φ x).1 ∧ z.2 < (φ x).2) =
      (P.filter (fun y => y.1 = x.1 ∧ y.2 < x.2)).image φ := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hz1, hz2⟩
      have hs : y.1 = x.1 := by rw [← h1 y hy, hz1, h1 x hx]
      refine ⟨y, ⟨hy, hs, ?_⟩, rfl⟩
      by_contra hge
      rw [not_lt] at hge
      rcases hge.lt_or_eq with hgt | heq
      · exact absurd hz2 (h2 x hx y hy hs.symm hgt).not_gt
      · have : x = y := Prod.ext hs.symm heq
        subst this
        exact lt_irrefl _ hz2
    · rintro ⟨y, ⟨hy, hs, hlt⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, by rw [h1 y hy, h1 x hx, hs], h2 y hy x hx hs hlt⟩
  have hcard : ((P.filter (fun y => y.1 = x.1 ∧ y.2 < x.2)).image φ).card =
      (P.filter (fun y => y.1 = x.1 ∧ y.2 < x.2)).card :=
    Finset.card_image_of_injOn (hinj.mono (by
      intro y hy
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1))
  unfold rank
  rw [hset, hcard, h1 x hx]

/-- Renumbering gives the same result before and after a map of points that keeps strands and
the order of heights along each strand. -/
theorem normalize_image {T : Finset (Sym2 (ι × ℕ))} {φ : ι × ℕ → ι × ℕ}
    (h1 : ∀ x ∈ points T, (φ x).1 = x.1)
    (h2 : ∀ x ∈ points T, ∀ y ∈ points T, x.1 = y.1 → x.2 < y.2 → (φ x).2 < (φ y).2) :
    normalize (T.image (Sym2.map φ)) = normalize T := by
  unfold normalize
  rw [points_image, Finset.image_image]
  apply Finset.image_congr
  intro c hc
  induction c using Sym2.ind with
  | _ x y =>
    have hx : x ∈ points T := mem_points.mpr ⟨_, hc, Sym2.mem_mk_left x y⟩
    have hy : y ∈ points T := mem_points.mpr ⟨_, hc, Sym2.mem_mk_right x y⟩
    simp only [Function.comp_apply, Sym2.map_mk]
    rw [rank_image h1 h2 hx, rank_image h1 h2 hy]

/-- Two maps of points that agree on the end points of a raw chord set move it to the same raw
chord set. -/
theorem image_map_congr {κ : Type*} [DecidableEq κ] {T : Finset (Sym2 (ι × ℕ))}
    {φ ψ : ι × ℕ → κ × ℕ} (h : ∀ x ∈ points T, φ x = ψ x) :
    T.image (Sym2.map φ) = T.image (Sym2.map ψ) := by
  apply Finset.image_congr
  intro c hc
  induction c using Sym2.ind with
  | _ x y =>
    rw [Sym2.map_mk, Sym2.map_mk, h x (mem_points.mpr ⟨_, hc, Sym2.mem_mk_left x y⟩),
      h y (mem_points.mpr ⟨_, hc, Sym2.mem_mk_right x y⟩)]

/-- A map of points that fixes the end points of a raw chord set fixes the set. -/
theorem image_map_eq_self {T : Finset (Sym2 (ι × ℕ))} {φ : ι × ℕ → ι × ℕ}
    (h : ∀ x ∈ points T, φ x = x) : T.image (Sym2.map φ) = T := by
  rw [image_map_congr (ψ := id) h, Sym2.map_id, Finset.image_id]

omit [DecidableEq ι] in
/-- Moving a raw chord set by one map of points and then by another. -/
theorem image_image_map {κ μ : Type*} [DecidableEq κ] [DecidableEq μ]
    (T : Finset (Sym2 (ι × ℕ))) (φ : ι × ℕ → κ × ℕ) (ψ : κ × ℕ → μ × ℕ) :
    (T.image (Sym2.map φ)).image (Sym2.map ψ) = T.image (Sym2.map (ψ ∘ φ)) := by
  rw [Finset.image_image, Sym2.map_comp]

/-- The end points of a raw chord set with one more chord. -/
theorem points_insert (c : Sym2 (ι × ℕ)) (T : Finset (Sym2 (ι × ℕ))) :
    points (insert c T) = c.toFinset ∪ points T := by
  unfold points
  exact Finset.biUnion_insert

/-- The end points of a single chord. -/
theorem points_singleton (x y : ι × ℕ) : points {s(x, y)} = {x, y} := by
  ext z
  simp [mem_points]

/-- The union of two valid raw chord sets without common end point is valid. -/
theorem IsValid.union {S T : Finset (Sym2 (ι × ℕ))} (hS : IsValid S) (hT : IsValid T)
    (h : Disjoint (points S) (points T)) : IsValid (S ∪ T) := by
  rw [Finset.disjoint_left] at h
  constructor
  · intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact hS.1 c hc
    · exact hT.1 c hc
  · intro c hc c' hc' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Sym2.mem_toFinset] at hx hx'
    rcases Finset.mem_union.mp hc with hc | hc <;> rcases Finset.mem_union.mp hc' with hc' | hc'
    · exact hne (hS.eq_of_mem hc hc' hx hx')
    · exact h (mem_points.mpr ⟨c, hc, hx⟩) (mem_points.mpr ⟨c', hc', hx'⟩)
    · exact h (mem_points.mpr ⟨c', hc', hx'⟩) (mem_points.mpr ⟨c, hc, hx⟩)
    · exact hne (hT.eq_of_mem hc hc' hx hx')

/-- A single chord between two different points is a valid raw chord set. -/
theorem isValid_singleton {x y : ι × ℕ} (hxy : x ≠ y) : IsValid ({s(x, y)} : Finset _) := by
  constructor
  · intro c hc
    rw [Finset.mem_singleton] at hc
    subst hc
    rwa [Sym2.mk_isDiag_iff]
  · intro c hc c' hc' hne
    rw [Finset.mem_singleton] at hc hc'
    exact absurd (hc.trans hc'.symm) hne

/-- Adding a chord between two different new points keeps a raw chord set valid. -/
theorem IsValid.insert {T : Finset (Sym2 (ι × ℕ))} (hT : IsValid T) {x y : ι × ℕ} (hxy : x ≠ y)
    (hx : x ∉ points T) (hy : y ∉ points T) : IsValid (insert s(x, y) T) := by
  rw [Finset.insert_eq]
  refine (isValid_singleton hxy).union hT ?_
  rw [points_singleton, Finset.disjoint_left]
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact hx
  · rw [Finset.mem_singleton] at hz
    subst hz
    exact hy

/-- The map of points that replaces the height `h` on the strand `j` by `θ j h`. -/
def reheight (θ : ι → ℕ → ℕ) (x : ι × ℕ) : ι × ℕ :=
  (x.1, θ x.1 x.2)

omit [DecidableEq ι] in
/-- A change of heights that is one-to-one on a set of points can be undone on it. -/
theorem exists_leftInverse_reheight {P : Finset (ι × ℕ)} {θ : ι → ℕ → ℕ}
    (hθ : Set.InjOn (reheight θ) (P : Set (ι × ℕ))) :
    ∃ θ' : ι → ℕ → ℕ, ∀ x ∈ P, θ' x.1 (θ x.1 x.2) = x.2 := by
  classical
  refine ⟨fun j k => if h : ∃ h, (j, h) ∈ P ∧ θ j h = k then Classical.choose h else 0, ?_⟩
  intro x hx
  have hex : ∃ h, (x.1, h) ∈ P ∧ θ x.1 h = θ x.1 x.2 := ⟨x.2, hx, rfl⟩
  show (if h : ∃ h, (x.1, h) ∈ P ∧ θ x.1 h = θ x.1 x.2 then Classical.choose h else 0) = x.2
  rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hex
  have h3 : reheight θ (x.1, Classical.choose hex) = reheight θ x := by
    unfold reheight
    rw [h2]
  exact congrArg Prod.snd (hθ (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr hx) h3)

/-- Renumbering the heights is a change of heights. -/
theorem rank_eq_reheight (P : Finset (ι × ℕ)) :
    rank P = reheight (fun j h => (P.filter (fun y => y.1 = j ∧ y.2 < h)).card) :=
  rfl

end Raw

end StrandChord
