import Canon.Lemmas.RingTheory.GradedCompletionSucc
import Canon.Lemmas.StrandChord.RawFourTerm
import Canon.Lemmas.StrandChord.PullComp
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Sum
import Canon.Lemmas.StrandChord.Completed
import Canon.StrandChord.Associator
import Canon.Lemmas.StrandChord.TwistAssociator

section

/-
Cocycles of chord diagrams on three strands are coboundaries.
-/


/-!
# Cocycles of chord diagrams on three strands are coboundaries

A combination `ψ` of diagrams with `k ≥ 1` chords on three strands that satisfies the linearised
pentagon, skew symmetry and hexagon relations and vanishes when a strand is deleted is the
coboundary `1 ⊗ f - Δ₁ f + Δ₂ f - f ⊗ 1` of a symmetric combination `f` of diagrams with `k`
chords on two strands that vanishes when a strand is deleted
(`ChordAlgebra.exists_symmetric_coboundary`).  This is Proposition 3 of Le and Murakami's paper
on the universal Vassiliev–Kontsevich invariant; the proof here does not use Chinese characters.

The file has five parts:

* merging pairs of strands: the linear map `ChordAlgebra.merge`, which commutes with cabling;
* the doubling operation `ChordAlgebra.adams` and the number of layers an element needs
  (`ChordAlgebra.fullPart`, `ChordAlgebra.WeightLE`);
* the homotopy `ChordAlgebra.pairHomotopy` between the doubled cocycle and its two copies;
* the doubling operation lowers the number of layers (`ChordAlgebra.WeightLE.adams_sub`);
* the induction on the number of layers.
-/

section

/-!
## Merging pairs of strands

For diagrams on the strands `ι × Fin 2`, the strand `(i, 1)` is put on top of the strand
`(i, 0)`, for every `i`; the result is a diagram on the strands `ι`.  This respects the four-term
relations and gives a linear map `ChordAlgebra.merge R ι` on the algebras of chord diagrams,
which commutes with the cabling maps.
-/

namespace StrandChord

namespace Diagram

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The point of the strand `i` that comes from a point of the strand `(i, 0)` or `(i, 1)` when
the second strand is put on top of the first, the heights on the second one being raised by
`c i`. -/
def mergePt (c : ι → ℕ) (x : (ι × Fin 2) × ℕ) : ι × ℕ :=
  (x.1.1, if x.1.2 = 0 then x.2 else x.2 + c x.1.1)

/-- The raw chord set on the strands `ι` got from one on the strands `ι × Fin 2` by putting each
strand `(i, 1)` on top of the strand `(i, 0)`, with the heights on `(i, 1)` raised by `c i`. -/
def mergeRaw (c : ι → ℕ) (T : Finset (Sym2 ((ι × Fin 2) × ℕ))) : Finset (Sym2 (ι × ℕ)) :=
  T.image (Sym2.map (mergePt c))

/-- The diagram on the strands `ι` got from a diagram on the strands `ι × Fin 2` by putting each
strand `(i, 1)` on top of the strand `(i, 0)`. -/
def pairMerge (D : Diagram (ι × Fin 2)) : Diagram ι :=
  ofRaw (mergeRaw (fun i => D.count (i, 0)) D.chords)

omit [DecidableEq ι] in
/-- An element of `Fin 2` is `0` or `1`. -/
theorem fin_two_eq (e : Fin 2) : e = 0 ∨ e = 1 := by
  revert e
  decide

/-- Putting the second strands on top of the first ones loses no point, when the heights on the
first strands are below the amounts by which the second ones are raised. -/
theorem mergePt_injOn {T : Finset (Sym2 ((ι × Fin 2) × ℕ))} {c : ι → ℕ}
    (hc : ∀ z ∈ Raw.points T, z.1.2 = 0 → z.2 < c z.1.1) :
    Set.InjOn (mergePt c) (Raw.points T : Set ((ι × Fin 2) × ℕ)) := by
  rintro ⟨⟨i, e⟩, h⟩ hz ⟨⟨i', e'⟩, h'⟩ hz' hzz'
  have h1 : i = i' := (Prod.mk.inj hzz').1
  subst h1
  have h2 := (Prod.mk.inj hzz').2
  simp only at h2
  have b := hc _ hz
  have b' := hc _ hz'
  simp only at b b'
  rcases fin_two_eq e with rfl | rfl <;> rcases fin_two_eq e' with rfl | rfl
  · simp only [if_true] at h2
    rw [h2]
  · simp only [if_true, show ¬ ((1 : Fin 2) = 0) by decide, if_false] at h2
    have := b rfl
    omega
  · simp only [if_true, show ¬ ((1 : Fin 2) = 0) by decide, if_false] at h2
    have := b' rfl
    omega
  · simp only [show ¬ ((1 : Fin 2) = 0) by decide, if_false] at h2
    have : h = h' := by omega
    rw [this]

/-- Putting the second strands on top of the first ones keeps a raw chord set valid. -/
theorem isValid_mergeRaw {T : Finset (Sym2 ((ι × Fin 2) × ℕ))} (hT : Raw.IsValid T) {c : ι → ℕ}
    (hc : ∀ z ∈ Raw.points T, z.1.2 = 0 → z.2 < c z.1.1) : Raw.IsValid (mergeRaw c T) :=
  hT.image (mergePt_injOn hc)

/-- The merged diagram of the diagram of a valid raw chord set is the diagram of the merged raw
chord set, for any amounts `c` that exceed the heights on the first strands. -/
theorem pairMerge_ofRaw {T : Finset (Sym2 ((ι × Fin 2) × ℕ))} (hT : Raw.IsValid T) (c : ι → ℕ)
    (hc : ∀ z ∈ Raw.points T, z.1.2 = 0 → z.2 < c z.1.1) :
    pairMerge (ofRaw T) = ofRaw (mergeRaw c T) := by
  set c₀ : ι → ℕ := fun i => (ofRaw T).count (i, 0) with hc₀
  set θ : ι × ℕ → ι × ℕ := fun w =>
    if w.2 < c w.1 then (w.1, (Raw.rank (Raw.points T) ((w.1, 0), w.2)).2)
    else (w.1, (Raw.rank (Raw.points T) ((w.1, 1), w.2 - c w.1)).2 + c₀ w.1) with hθ
  have hθ0 : ∀ (i : ι) (h : ℕ), ((i, (0 : Fin 2)), h) ∈ (Raw.points T) →
      θ (mergePt c ((i, 0), h)) = (i, (Raw.rank (Raw.points T) ((i, 0), h)).2) := by
    intro i h hz
    have := hc _ hz rfl
    simp only at this
    simp only [hθ, mergePt, if_true]
    rw [if_pos this]
  have hθ1 : ∀ (i : ι) (h : ℕ),
      θ (mergePt c ((i, 1), h)) = (i, (Raw.rank (Raw.points T) ((i, 1), h)).2 + c₀ i) := by
    intro i h
    simp only [hθ, mergePt, show ¬ ((1 : Fin 2) = 0) by decide, if_false]
    rw [if_neg (by omega), Nat.add_sub_cancel]
  have hcomm : ∀ z ∈ (Raw.points T), θ (mergePt c z) = mergePt c₀ (Raw.rank (Raw.points T) z) := by
    rintro ⟨⟨i, e⟩, h⟩ hz
    rcases fin_two_eq e with rfl | rfl
    · rw [hθ0 i h hz]
      simp [mergePt, Raw.rank]
    · rw [hθ1 i h]
      simp [mergePt, Raw.rank]
  have hv : Raw.IsValid (mergeRaw c T) := isValid_mergeRaw hT hc
  have himage : (mergeRaw c T).image (Sym2.map θ) =
      mergeRaw c₀ (ofRaw T).chords := by
    rw [chords_ofRaw_of_isValid hT, Raw.normalize]
    unfold mergeRaw
    rw [Raw.image_image_map, Raw.image_image_map]
    exact Raw.image_map_congr hcomm
  have h1 : ∀ w ∈ Raw.points (mergeRaw c T), (θ w).1 = w.1 := by
    intro w _
    simp only [hθ]
    split_ifs <;> rfl
  have h2 : ∀ w ∈ Raw.points (mergeRaw c T), ∀ w' ∈ Raw.points (mergeRaw c T), w.1 = w'.1 →
      w.2 < w'.2 → (θ w).2 < (θ w').2 := by
    intro w hw w' hw' hww' hlt
    unfold mergeRaw at hw hw'
    rw [Raw.points_image] at hw hw'
    obtain ⟨⟨⟨i, e⟩, h⟩, hz, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨⟨⟨i', e'⟩, h'⟩, hz', rfl⟩ := Finset.mem_image.mp hw'
    have hi : i = i' := hww'
    subst hi
    have b := hc _ hz
    have b' := hc _ hz'
    simp only at b b'
    rcases fin_two_eq e with rfl | rfl <;> rcases fin_two_eq e' with rfl | rfl
    · rw [hθ0 i h hz, hθ0 i h' hz']
      simp only [mergePt, if_true] at hlt
      exact Raw.rank_lt_rank hz rfl hlt
    · rw [hθ0 i h hz, hθ1 i h']
      have := rank_lt_count_ofRaw hT hz
      simp only at this ⊢
      show (Raw.rank (Raw.points T) ((i, 0), h)).2 <
        (Raw.rank (Raw.points T) ((i, 1), h')).2 + (ofRaw T).count (i, 0)
      omega
    · simp only [mergePt, if_true, show ¬ ((1 : Fin 2) = 0) by decide, if_false] at hlt
      have := b' rfl
      omega
    · rw [hθ1 i h, hθ1 i h']
      simp only [mergePt, show ¬ ((1 : Fin 2) = 0) by decide, if_false] at hlt
      have := Raw.rank_lt_rank hz (y := ((i, 1), h')) rfl (by simp only; omega)
      simp only
      omega
  unfold pairMerge
  rw [← himage, ofRaw_image hv h1 h2]

/-- The heights on the first strands of a diagram are below the numbers of their end points. -/
theorem lt_count_of_mem_points (D : Diagram (ι × Fin 2)) :
    ∀ z ∈ Raw.points D.chords, z.1.2 = 0 → z.2 < D.count (z.1.1, 0) := by
  rintro ⟨⟨i, e⟩, h⟩ hz he
  simp only at he
  subst he
  exact (D.mem_points_iff (i, 0) h).mp hz

/-- Merging keeps the number of chords. -/
theorem degree_pairMerge (D : Diagram (ι × Fin 2)) : (pairMerge D).degree = D.degree := by
  unfold pairMerge
  rw [degree_ofRaw (isValid_mergeRaw D.isValid_chords D.lt_count_of_mem_points)]
  exact Finset.card_image_of_injOn (Raw.map_injOn (mergePt_injOn D.lt_count_of_mem_points))

omit [DecidableEq ι] in
/-- Merging the point just below a point. -/
theorem mergePt_pred (c : ι → ℕ) (z : (ι × Fin 2) × ℕ) (hz : 1 ≤ z.2) :
    mergePt c (z.1, z.2 - 1) = ((mergePt c z).1, (mergePt c z).2 - 1) := by
  obtain ⟨⟨i, e⟩, h⟩ := z
  simp only at hz
  rcases fin_two_eq e with rfl | rfl
  · simp [mergePt]
  · simp only [mergePt, show ¬ ((1 : Fin 2) = 0) by decide, if_false, Prod.mk.injEq, true_and]
    omega

omit [DecidableEq ι] in
/-- Merging the point just above a point. -/
theorem mergePt_succ (c : ι → ℕ) (z : (ι × Fin 2) × ℕ) :
    mergePt c (z.1, z.2 + 1) = ((mergePt c z).1, (mergePt c z).2 + 1) := by
  obtain ⟨⟨i, e⟩, h⟩ := z
  rcases fin_two_eq e with rfl | rfl
  · simp [mergePt]
  · simp only [mergePt, show ¬ ((1 : Fin 2) = 0) by decide, if_false, Prod.mk.injEq, true_and]
    omega

/-- Merging the diagrams of a four-term quadruple gives a four-term quadruple. -/
theorem IsFourTermQuad.pairMerge {T : Fin 4 → Diagram (ι × Fin 2)} (hT : IsFourTermQuad T) :
    IsFourTermQuad (fun k => pairMerge (T k)) := by
  obtain ⟨S, P, Q, X, hS, hmod, hPQ, hX, rfl⟩ := hT
  have hP : P ∈ Raw.points S := Raw.mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_left P Q⟩
  have hQ : Q ∈ Raw.points S := Raw.mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_right P Q⟩
  have hPm := hmod P hP
  have hQm := hmod Q hQ
  set N := 4 * ((Raw.points S).sup Prod.snd + X.2 + 2) with hN
  set c : ι → ℕ := fun _ => N with hc
  have hbound : ∀ z ∈ Raw.points S, z.1.2 = 0 → z.2 < c z.1.1 := by
    intro z hz _
    have := snd_le_sup hz
    simp only [hc]
    omega
  have hv' : Raw.IsValid (mergeRaw c S) := isValid_mergeRaw hS hbound
  have hmodPt : ∀ z : (ι × Fin 2) × ℕ, (mergePt c z).2 % 4 = z.2 % 4 := by
    rintro ⟨⟨i, e⟩, h⟩
    rcases fin_two_eq e with rfl | rfl
    · simp [mergePt]
    · simp only [mergePt, show ¬ ((1 : Fin 2) = 0) by decide, if_false, hc]
      omega
  have hmod' : ∀ z ∈ Raw.points (mergeRaw c S), z.2 % 4 = 2 := by
    intro z hz
    unfold mergeRaw at hz
    rw [Raw.points_image] at hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    rw [hmodPt]
    exact hmod y hy
  have key : ∀ Y : (ι × Fin 2) × ℕ, (Y.2 % 4 = 1 ∨ Y.2 % 4 = 3) →
      Y.2 ≤ (Raw.points S).sup Prod.snd + 1 →
      Diagram.pairMerge (ofRaw (insert s(X, Y) S)) =
        ofRaw (insert s(mergePt c X, mergePt c Y) (mergeRaw c S)) := by
    intro Y hY hYle
    rw [pairMerge_ofRaw (isValid_insert_of_mod hS hmod hX hY) c]
    · unfold mergeRaw
      rw [Finset.image_insert, Sym2.map_mk]
    · intro z hz _
      rw [Raw.points_insert, Finset.mem_union, Sym2.mem_toFinset, Sym2.mem_iff] at hz
      simp only [hc]
      rcases hz with (rfl | rfl) | hz
      · omega
      · omega
      · have := snd_le_sup hz
        omega
  have hPle := snd_le_sup hP
  have hQle := snd_le_sup hQ
  refine ⟨mergeRaw c S, mergePt c P, mergePt c Q, mergePt c X, hv', hmod',
    Finset.mem_image.mpr ⟨s(P, Q), hPQ, rfl⟩, (hmodPt X).trans hX, ?_⟩
  funext k
  fin_cases k
  · have := key (P.1, P.2 - 1) (by simp only; omega) (by simp only; omega)
    rw [mergePt_pred c P (by omega)] at this
    exact this
  · have := key (P.1, P.2 + 1) (by simp only; omega) (by simp only; omega)
    rw [mergePt_succ c P] at this
    exact this
  · have := key (Q.1, Q.2 - 1) (by simp only; omega) (by simp only; omega)
    rw [mergePt_pred c Q (by omega)] at this
    exact this
  · have := key (Q.1, Q.2 + 1) (by simp only; omega) (by simp only; omega)
    rw [mergePt_succ c Q] at this
    exact this

section Lifts

variable [Fintype κ]

/-- The map of strands `κ × Fin 2 → Option (ι × Fin 2)` that acts by `f` on each of the two
layers. -/
def pairMap (f : κ → Option ι) (x : κ × Fin 2) : Option (ι × Fin 2) :=
  (f x.1).map (fun i => (i, x.2))

omit [DecidableEq κ] in
/-- The strands of a layer over a strand of that layer are the strands over it. -/
theorem sum_filter_pairMap {M : Type*} [AddCommMonoid M] (f : κ → Option ι) (i : ι) (e : Fin 2)
    (H : κ × Fin 2 → M) :
    ∑ a' ∈ Finset.univ.filter (fun a' => pairMap f a' = some (i, e)), H a' =
      ∑ a ∈ Finset.univ.filter (fun a => f a = some i), H (a, e) := by
  refine Finset.sum_nbij' (fun a' => a'.1) (fun a => (a, e)) ?_ ?_ ?_ ?_ ?_
  · intro a' ha'
    rw [Finset.mem_filter] at ha' ⊢
    obtain ⟨j, hj, hje⟩ := Option.map_eq_some_iff.mp ha'.2
    exact ⟨Finset.mem_univ _, by rw [hj, (Prod.mk.inj hje).1]⟩
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [pairMap]
    rw [ha.2]
    rfl
  · intro a' ha'
    rw [Finset.mem_filter] at ha'
    obtain ⟨j, hj, hje⟩ := Option.map_eq_some_iff.mp ha'.2
    exact Prod.ext rfl (Prod.mk.inj hje).2.symm
  · intro a _
    rfl
  · intro a' ha'
    rw [Finset.mem_filter] at ha'
    obtain ⟨j, hj, hje⟩ := Option.map_eq_some_iff.mp ha'.2
    have : a' = (a'.1, e) := Prod.ext rfl (Prod.mk.inj hje).2
    rw [← this]

/-- The sets of chords lying over a merged chord are the merged chords lying over the chord. -/
theorem sum_rawLifts_mergeRaw_singleton {M : Type*} [AddCommMonoid M] (f : κ → Option ι)
    (c : ι → ℕ) {u v : (ι × Fin 2) × ℕ} (huv : mergePt c u ≠ mergePt c v)
    (G : Finset (Sym2 (κ × ℕ)) → M) :
    ∑ S ∈ rawLifts f (mergeRaw c {s(u, v)}), G S =
      ∑ S' ∈ rawLifts (pairMap f) {s(u, v)}, G (mergeRaw (fun a => (f a).elim 0 c) S') := by
  have huv' : u ≠ v := fun h => huv (by rw [h])
  have hm : mergeRaw c {s(u, v)} = {s(mergePt c u, mergePt c v)} := by
    unfold mergeRaw
    rw [Finset.image_singleton, Sym2.map_mk]
  rw [hm, sum_rawLifts_singleton f huv, sum_rawLifts_singleton (pairMap f) huv']
  obtain ⟨⟨i, e⟩, h⟩ := u
  obtain ⟨⟨j, e'⟩, h'⟩ := v
  rw [sum_filter_pairMap f i e]
  apply Finset.sum_congr rfl
  intro a ha
  rw [sum_filter_pairMap f j e']
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.mem_filter] at ha hb
  congr 1
  unfold mergeRaw
  rw [Finset.image_singleton, Sym2.map_mk]
  simp only [mergePt, ha.2, hb.2, Option.elim]

/-- The sets of chords lying over a merged raw chord set are the merged sets of chords lying
over the raw chord set, along the map of strands that acts on each layer. -/
theorem sum_rawLifts_mergeRaw {M : Type*} [AddCommMonoid M] (f : κ → Option ι) (c : ι → ℕ)
    {T : Finset (Sym2 ((ι × Fin 2) × ℕ))} (hT : ∀ d ∈ T, ¬ d.IsDiag)
    (hinj : Set.InjOn (mergePt c) (Raw.points T : Set ((ι × Fin 2) × ℕ)))
    (F : Finset (Sym2 (κ × ℕ)) → M) :
    ∑ S ∈ rawLifts f (mergeRaw c T), F S =
      ∑ S' ∈ rawLifts (pairMap f) T, F (mergeRaw (fun a => (f a).elim 0 c) S') := by
  induction T using Finset.induction_on generalizing F with
  | empty =>
    have h : mergeRaw c (∅ : Finset (Sym2 ((ι × Fin 2) × ℕ))) = ∅ := rfl
    rw [h, rawLifts_empty, rawLifts_empty, Finset.sum_singleton, Finset.sum_singleton]
    rfl
  | insert d T' hd ih =>
    have hT' : ∀ d' ∈ T', ¬ d'.IsDiag := fun d' hd' => hT d' (Finset.mem_insert_of_mem hd')
    have hsub : (Raw.points T' : Set ((ι × Fin 2) × ℕ)) ⊆ Raw.points (insert d T') := by
      intro z hz
      rw [Finset.mem_coe, Raw.points_insert]
      exact Finset.mem_union_right _ hz
    have hinj' : Set.InjOn (mergePt c) (Raw.points T' : Set ((ι × Fin 2) × ℕ)) :=
      hinj.mono hsub
    have hmapinj := Raw.map_injOn hinj
    have hm : mergeRaw c (insert d T') = {Sym2.map (mergePt c) d} ∪ mergeRaw c T' := by
      unfold mergeRaw
      rw [Finset.image_insert, Finset.insert_eq]
    have hdisj : Disjoint ({Sym2.map (mergePt c) d} : Finset (Sym2 (ι × ℕ))) (mergeRaw c T') := by
      rw [Finset.disjoint_singleton_left]
      intro hmem
      obtain ⟨d', hd', hdd'⟩ := Finset.mem_image.mp hmem
      have := hmapinj (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hd'))
        (Finset.mem_coe.mpr (Finset.mem_insert_self d T')) hdd'
      exact hd (this ▸ hd')
    have hdisj' : Disjoint ({d} : Finset (Sym2 ((ι × Fin 2) × ℕ))) T' :=
      Finset.disjoint_singleton_left.mpr hd
    rw [hm, sum_rawLifts_union f hdisj, Finset.insert_eq, sum_rawLifts_union _ hdisj']
    have step : ∀ S₁ ∈ rawLifts f {Sym2.map (mergePt c) d},
        ∑ S₂ ∈ rawLifts f (mergeRaw c T'), F (S₁ ∪ S₂) =
          ∑ S₂' ∈ rawLifts (pairMap f) T', F (S₁ ∪ mergeRaw (fun a => (f a).elim 0 c) S₂') :=
      fun S₁ _ => ih hT' hinj' (fun S₂ => F (S₁ ∪ S₂))
    rw [Finset.sum_congr rfl step]
    have hdd : ¬ d.IsDiag := hT d (Finset.mem_insert_self d T')
    induction d using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := fun h => hdd (Sym2.mk_isDiag_iff.mpr h)
      have hu : u ∈ Raw.points (insert s(u, v) T') := by
        rw [Raw.points_insert]
        exact Finset.mem_union_left _ (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))
      have hv : v ∈ Raw.points (insert s(u, v) T') := by
        rw [Raw.points_insert]
        exact Finset.mem_union_left _ (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v))
      have huv' : mergePt c u ≠ mergePt c v := fun h => huv (hinj hu hv h)
      have hs : ({Sym2.map (mergePt c) s(u, v)} : Finset (Sym2 (ι × ℕ))) =
          mergeRaw c {s(u, v)} := by
        unfold mergeRaw
        rw [Finset.image_singleton]
      rw [hs, sum_rawLifts_mergeRaw_singleton f c huv']
      apply Finset.sum_congr rfl
      intro S₁' _
      apply Finset.sum_congr rfl
      intro S₂' _
      unfold mergeRaw
      rw [Finset.image_union]

/-- Over a raw chord set, along a map of strands under which every strand has exactly one strand
over it, lies only its copy on those strands. -/
theorem sum_rawLifts_of_section {M : Type*} [AddCommMonoid M] (g : κ → Option ι) (σ : ι → κ)
    (hσ : ∀ a i, g a = some i ↔ a = σ i) {T : Finset (Sym2 (ι × ℕ))}
    (hT : ∀ d ∈ T, ¬ d.IsDiag) (F : Finset (Sym2 (κ × ℕ)) → M) :
    ∑ S ∈ rawLifts g T, F S = F (T.image (Sym2.map (Prod.map σ id))) := by
  have hfilter : ∀ i, Finset.univ.filter (fun a => g a = some i) = {σ i} := by
    intro i
    ext a
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => (hσ a i).mp h.2, fun h => ⟨Finset.mem_univ _, (hσ a i).mpr h⟩⟩
  induction T using Finset.induction_on generalizing F with
  | empty =>
    rw [rawLifts_empty, Finset.sum_singleton, Finset.image_empty]
  | insert d T' hd ih =>
    have hT' : ∀ d' ∈ T', ¬ d'.IsDiag := fun d' hd' => hT d' (Finset.mem_insert_of_mem hd')
    have hdisj : Disjoint ({d} : Finset (Sym2 (ι × ℕ))) T' :=
      Finset.disjoint_singleton_left.mpr hd
    rw [Finset.insert_eq, sum_rawLifts_union g hdisj]
    have step : ∀ S₁ ∈ rawLifts g {d}, ∑ S₂ ∈ rawLifts g T', F (S₁ ∪ S₂) =
        F (S₁ ∪ T'.image (Sym2.map (Prod.map σ id))) :=
      fun S₁ _ => ih hT' (fun S₂ => F (S₁ ∪ S₂))
    rw [Finset.sum_congr rfl step]
    have hdd : ¬ d.IsDiag := hT d (Finset.mem_insert_self d T')
    induction d using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := fun h => hdd (Sym2.mk_isDiag_iff.mpr h)
      rw [sum_rawLifts_singleton g huv, hfilter, hfilter, Finset.sum_singleton,
        Finset.sum_singleton, Finset.image_union, Finset.image_singleton]
      rfl

end Lifts

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] (ι : Type*) [DecidableEq ι]

/-- The classes of the merged diagrams of a four-term quadruple satisfy the four-term
relation. -/
theorem of_pairMerge_isFourTermQuad {T : Fin 4 → Diagram (ι × Fin 2)} (hT : IsFourTermQuad T) :
    of R ι (T 0).pairMerge + of R ι (T 2).pairMerge =
      of R ι (T 1).pairMerge + of R ι (T 3).pairMerge := by
  have h := of_isFourTermQuad R (IsFourTermQuad.pairMerge hT)
  exact h

/-- The linear map between algebras of chord diagrams that puts each strand `(i, 1)` on top of
the strand `(i, 0)`. -/
noncomputable def merge : ChordAlgebra R (ι × Fin 2) →ₗ[R] ChordAlgebra R ι :=
  liftLinear R (fun D => of R ι D.pairMerge) (fun _ hT => of_pairMerge_isFourTermQuad R ι hT)

/-- Merging the class of a diagram. -/
theorem merge_of (D : Diagram (ι × Fin 2)) : merge R ι (of R (ι × Fin 2) D) = of R ι D.pairMerge :=
  liftLinear_of R _ _ D

/-- Merging keeps the degree. -/
theorem merge_mem_degreePart (d : ℕ) (a : ChordAlgebra R (ι × Fin 2))
    (ha : a ∈ degreePart R (ι × Fin 2) d) : merge R ι a ∈ degreePart R ι d := by
  unfold degreePart at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [merge_of]
    exact Submodule.subset_span ⟨D.pairMerge, (degree_pairMerge D).trans hD, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

variable {ι} {κ : Type*} [DecidableEq κ] [Fintype κ]

/-- Merging commutes with cabling: cabling the merged element along `f` is merging the element
cabled along `f` on each of the two layers. -/
theorem pull_merge (f : κ → Option ι) (x : ChordAlgebra R (ι × Fin 2)) :
    pull R f (merge R ι x) = merge R κ (pull R (pairMap f) x) := by
  have h : (pull R f).toLinearMap ∘ₗ merge R ι =
      merge R κ ∘ₗ (pull R (pairMap f)).toLinearMap := by
    apply LinearMap.ext_on (span_range_of R)
    rintro _ ⟨D, rfl⟩
    show pull R f (merge R ι (of R _ D)) = merge R κ (pull R (pairMap f) (of R _ D))
    rw [merge_of, pull_of, pull_of, sum_map_lifts, sum_map_lifts, map_sum]
    unfold pairMerge
    rw [sum_rawLifts_chords_ofRaw f
        (isValid_mergeRaw D.isValid_chords D.lt_count_of_mem_points),
      sum_rawLifts_mergeRaw f _ D.not_isDiag (mergePt_injOn D.lt_count_of_mem_points)]
    apply Finset.sum_congr rfl
    intro S' hS'
    rw [merge_of, pairMerge_ofRaw (isValid_of_mem_rawLifts _ D.isValid_chords hS')
      (fun a => (f a).elim 0 (fun i => D.count (i, 0)))]
    rintro ⟨⟨a, e⟩, h⟩ hz he
    simp only at he
    subst he
    obtain ⟨j, hj, hjz⟩ := exists_of_mem_points_rawLifts (pairMap f) hS' hz
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hj
    simp only at hi hjz ⊢
    rw [hi]
    exact (D.mem_points_iff (i, 0) h).mp hjz
  exact LinearMap.congr_fun h x

/-- The map of strands `ι × Fin 2 → Option ι` that lets the strand `i` be its own copy on the
layer `c i` and leaves the other layer of `i` without end points. -/
def layerMap (c : ι → Fin 2) (x : ι × Fin 2) : Option ι :=
  if x.2 = c x.1 then some x.1 else none

/-- Putting each strand on one of its two layers and merging gives back the element. -/
theorem merge_pull_layerMap [Fintype ι] (c : ι → Fin 2) (x : ChordAlgebra R ι) :
    merge R ι (pull R (layerMap c) x) = x := by
  have h : merge R ι ∘ₗ (pull R (layerMap c)).toLinearMap = LinearMap.id := by
    apply LinearMap.ext_on (span_range_of R)
    rintro _ ⟨D, rfl⟩
    show merge R ι (pull R (layerMap c) (of R _ D)) = of R _ D
    have hσ : ∀ (a : ι × Fin 2) (i : ι), layerMap c a = some i ↔ a = (i, c i) := by
      rintro ⟨j, e⟩ i
      simp only [layerMap]
      constructor
      · intro h
        split_ifs at h with he
        rw [Option.some_injective _ h] at he ⊢
        rw [he]
      · intro h
        rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2, if_pos rfl]
    have hinj : Function.Injective (Prod.map (fun i : ι => (i, c i)) (id : ℕ → ℕ)) := by
      intro x y hxy
      have h1 : x.1 = y.1 := (Prod.mk.inj (Prod.mk.inj hxy).1).1
      have h2 : x.2 = y.2 := (Prod.mk.inj hxy).2
      exact Prod.ext h1 h2
    rw [pull_of, sum_map_lifts, sum_rawLifts_of_section (layerMap c) (fun i => (i, c i)) hσ
      D.not_isDiag (fun S => of R (ι × Fin 2) (ofRaw S)), merge_of,
      pairMerge_ofRaw (D.isValid_chords.image hinj.injOn) (fun i => D.count i)]
    · unfold mergeRaw
      rw [Raw.image_image_map]
      have := ofRaw_image D.isValid_chords
        (φ := mergePt (fun i => D.count i) ∘ Prod.map (fun i : ι => (i, c i)) (id : ℕ → ℕ))
        (fun _ _ => rfl) (by
          rintro ⟨i, h⟩ _ ⟨i', h'⟩ _ hxy hlt
          simp only at hxy hlt
          subst hxy
          show (if c i = 0 then h else h + D.count i) < (if c i = 0 then h' else h' + D.count i)
          split_ifs <;> omega)
      rw [this, ofRaw_chords]
    · intro z hz he
      rw [Raw.points_image] at hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact (D.mem_points_iff y.1 y.2).mp hy
  exact LinearMap.congr_fun h x

end ChordAlgebra

end StrandChord


end

section

/-!
## The doubling operation on chord diagrams and the number of layers an element needs

`adams R x` doubles every strand of `x` and puts the two copies of each strand on top of each
other.  `fullPart R K x` is the part of the cabling of `x` along the layers `K` (each strand is
replaced by one copy for each element of `K`) in which every layer carries an end point.  An
element needs at most `r` layers when these parts vanish for more than `r` layers.  A combination
of diagrams with `k` chords needs at most `2 k` layers, and an element on `n` strands that
vanishes when a strand is emptied and needs fewer than `n` layers is zero.
-/

namespace StrandChord

namespace Diagram

variable {ι : Type*} [DecidableEq ι]

/-- A raw chord set has at most twice as many end points as chords. -/
theorem card_points_le (S : Finset (Sym2 (ι × ℕ))) : (Raw.points S).card ≤ 2 * S.card := by
  unfold Raw.points
  refine Finset.card_biUnion_le.trans ?_
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun c _ => ?_
  induction c using Sym2.ind with
  | _ x y =>
    have h : (s(x, y) : Sym2 (ι × ℕ)).toFinset ⊆ {x, y} := by
      intro z hz
      rw [Sym2.mem_toFinset, Sym2.mem_iff] at hz
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact hz
    exact (Finset.card_le_card h).trans Finset.card_le_two

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι]
  [Fintype κ]

/-- The linear operation on chord diagrams that doubles every strand and puts the second copy
of each strand on top of the first. -/
noncomputable def adams : ChordAlgebra R ι →ₗ[R] ChordAlgebra R ι :=
  merge R ι ∘ₗ (pull R (fun x : ι × Fin 2 => some x.1)).toLinearMap

/-- The doubling operation applied to an element. -/
theorem adams_apply (x : ChordAlgebra R ι) :
    adams R x = merge R ι (pull R (fun x : ι × Fin 2 => some x.1) x) := by
  unfold adams
  exact LinearMap.comp_apply _ _ _

/-- The doubling operation commutes with the cabling maps. -/
theorem pull_adams (f : κ → Option ι) (x : ChordAlgebra R ι) :
    pull R f (adams R x) = adams R (pull R f x) := by
  have h : (fun c : κ × Fin 2 => (pairMap f c).bind (fun x : ι × Fin 2 => some x.1)) =
      (fun c : κ × Fin 2 => (some c.1).bind f) := by
    funext c
    simp only [pairMap, Option.bind_some]
    cases f c.1 <;> rfl
  rw [adams_apply, adams_apply, pull_merge, pull_pull, pull_pull, h]

/-- The doubling operation keeps the number of chords. -/
theorem adams_mem_degreePart (d : ℕ) (x : ChordAlgebra R ι) (hx : x ∈ degreePart R ι d) :
    adams R x ∈ degreePart R ι d := by
  rw [adams_apply]
  exact merge_mem_degreePart R ι d _ (pull_mem_degreePart R _ d x hx)

/-- The map of strands `ι × K → Option ι` for which the strand `(i, c)` is a copy of `i` when
the layer `c` lies in `W`, and a strand without end points otherwise. -/
def copyMap {K : Type*} [DecidableEq K] (W : Finset K) (z : ι × K) : Option ι :=
  if z.2 ∈ W then some z.1 else none

/-- The part of the cabling of `x` along the layers `K` in which every layer carries an end
point: the alternating sum, over the sets `W` of layers, of the cablings of `x` along `W`. -/
noncomputable def fullPart (K : Type*) [DecidableEq K] [Fintype K] (x : ChordAlgebra R ι) :
    ChordAlgebra R (ι × K) :=
  ∑ W : Finset K, ((-1 : ℤ) ^ (Fintype.card K + W.card)) • pull R (copyMap W) x

/-- `x` needs at most `r` layers: the part of its cabling along more than `r` layers in which
every layer carries an end point vanishes. -/
def WeightLE (x : ChordAlgebra R ι) (r : ℕ) : Prop :=
  ∀ m, r < m → fullPart R (Fin m) x = 0

section Layers

variable {K : Type*} [DecidableEq K] [Fintype K]

/-- The part with an end point on every layer is additive. -/
theorem fullPart_add (x y : ChordAlgebra R ι) :
    fullPart R K (x + y) = fullPart R K x + fullPart R K y := by
  unfold fullPart
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun W _ => by rw [map_add, smul_add]

/-- The part with an end point on every layer commutes with multiplication by scalars. -/
theorem fullPart_smul (c : R) (x : ChordAlgebra R ι) :
    fullPart R K (c • x) = c • fullPart R K x := by
  unfold fullPart
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun W _ => by rw [map_smul, smul_comm]

/-- The part with an end point on every layer of a difference. -/
theorem fullPart_sub (x y : ChordAlgebra R ι) :
    fullPart R K (x - y) = fullPart R K x - fullPart R K y := by
  unfold fullPart
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun W _ => by rw [map_sub, smul_sub]

/-- The part with an end point on every layer commutes with the doubling operation. -/
theorem fullPart_adams (x : ChordAlgebra R ι) :
    fullPart R K (adams R x) = adams R (fullPart R K x) := by
  unfold fullPart
  rw [map_sum]
  exact Finset.sum_congr rfl fun W _ => by rw [pull_adams, map_zsmul]

/-- The sets of chords lying over a raw chord set along the layers `W` are those lying over it
along all layers whose end points are on layers of `W`. -/
theorem rawLifts_copyMap (W : Finset K) (T : Finset (Sym2 (ι × ℕ))) :
    rawLifts (copyMap W) T = (rawLifts (copyMap (Finset.univ : Finset K)) T).filter
      (fun S => ∀ z ∈ Raw.points S, z.1.2 ∈ W) := by
  have key : ∀ S : Finset (Sym2 ((ι × K) × ℕ)), (∀ z ∈ Raw.points S, z.1.2 ∈ W) →
      S.image (Sym2.map (Prod.map (copyMap W) id)) =
        S.image (Sym2.map (Prod.map (copyMap (Finset.univ : Finset K)) id)) := by
    intro S hS
    refine Finset.image_congr fun c hc => ?_
    refine Sym2.map_congr fun z hz => ?_
    have hzW : z.1.2 ∈ W := hS z (Raw.mem_points.mpr ⟨c, hc, hz⟩)
    simp only [Prod.map, copyMap, hzW, Finset.mem_univ, if_true]
  ext S
  rw [Finset.mem_filter, mem_rawLifts, mem_rawLifts]
  constructor
  · intro h
    have hS : ∀ z ∈ Raw.points S, z.1.2 ∈ W := by
      intro z hz
      obtain ⟨j, hj, -⟩ := exists_of_mem_points_rawLifts (copyMap W) ((mem_rawLifts _).mpr h) hz
      by_contra hzW
      simp only [copyMap, hzW, if_false] at hj
      exact Option.some_ne_none j hj.symm
    exact ⟨⟨h.1, (key S hS).symm.trans h.2⟩, hS⟩
  · rintro ⟨h, hS⟩
    exact ⟨h.1, (key S hS).trans h.2⟩

omit [Fintype ι] in
/-- An alternating sum over the sets of layers that contain a given proper set of layers
vanishes. -/
theorem sum_neg_one_pow_smul_ite_subset {M : Type*} [AddCommGroup M] (n : ℕ) {A : Finset K}
    (hA : A ≠ Finset.univ) (y : M) :
    ∑ W : Finset K, ((-1 : ℤ) ^ (n + W.card)) • (if A ⊆ W then y else 0) = 0 := by
  obtain ⟨c, hc⟩ : ∃ c, c ∉ A := by
    by_contra h
    exact hA (Finset.eq_univ_iff_forall.mpr fun c => Classical.byContradiction fun hc => h ⟨c, hc⟩)
  rw [← Finset.powerset_univ, ← Finset.insert_erase (Finset.mem_univ c),
    Finset.sum_powerset_insert (Finset.notMem_erase c _), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun W hW => ?_
  have hcW : c ∉ W := fun h => Finset.notMem_erase c _ (Finset.mem_powerset.mp hW h)
  have hsub : A ⊆ insert c W ↔ A ⊆ W := by
    constructor
    · intro h z hz
      rcases Finset.mem_insert.mp (h hz) with rfl | h'
      · exact absurd hz hc
      · exact h'
    · exact fun h => h.trans (Finset.subset_insert c W)
  rw [Finset.card_insert_of_notMem hcW, if_congr hsub rfl rfl, ← add_smul, ← add_assoc,
    pow_succ, mul_neg_one, add_neg_cancel, zero_smul]

/-- The cabling of the class of a diagram along more layers than twice its number of chords has
no part with an end point on every layer. -/
theorem fullPart_of_eq_zero (D : Diagram ι) (h : 2 * D.degree < Fintype.card K) :
    fullPart R K (of R ι D) = 0 := by
  unfold fullPart
  have step : ∀ W : Finset K, pull R (copyMap W) (of R ι D) =
      ∑ S ∈ rawLifts (copyMap (Finset.univ : Finset K)) D.chords,
        if (Raw.points S).image (fun z => z.1.2) ⊆ W then of R (ι × K) (ofRaw S) else 0 := by
    intro W
    rw [pull_of, sum_map_lifts, rawLifts_copyMap, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => if_congr ?_ rfl rfl
    rw [Finset.image_subset_iff]
  simp_rw [step, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun S hS => sum_neg_one_pow_smul_ite_subset _ ?_ _
  intro hA
  have h1 : Fintype.card K ≤ (Raw.points S).card := by
    rw [← Finset.card_univ, ← hA]
    exact Finset.card_image_le
  have h2 := card_points_le S
  have h3 : S.card = D.degree := ((mem_rawLifts _).mp hS).1
  omega

end Layers

/-- A combination of diagrams with `k` chords needs at most `2 k` layers. -/
theorem weightLE_of_mem_degreePart {k : ℕ} {x : ChordAlgebra R ι} (hx : x ∈ degreePart R ι k) :
    WeightLE R x (2 * k) := by
  intro m hm
  unfold degreePart at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    refine fullPart_of_eq_zero R D ?_
    rw [Fintype.card_fin, show D.degree = k from hD]
    exact hm
  | zero =>
    have h := fullPart_smul (K := Fin m) R (0 : R) (0 : ChordAlgebra R ι)
    rwa [zero_smul, zero_smul] at h
  | add x y _ _ hx hy => rw [fullPart_add, hx, hy, add_zero]
  | smul r x _ hx => rw [fullPart_smul, hx, smul_zero]

/-- An element that vanishes when any one strand is emptied and whose cabling along as many
layers as there are strands has no part with an end point on every layer is zero. -/
theorem eq_zero_of_fullPart_eq_zero (x : ChordAlgebra R ι)
    (hx : ∀ i : ι, pull R (fun a : ι => if a = i then none else some a) x = 0)
    (h : fullPart R ι x = 0) : x = 0 := by
  have key : pull R (fun i : ι => some (i, i)) (fullPart R ι x) = x := by
    unfold fullPart
    rw [map_sum, Finset.sum_eq_single Finset.univ]
    · rw [map_zsmul, pull_pull, Finset.card_univ, ← two_mul, pow_mul, neg_one_sq, one_pow,
        one_smul]
      have hf : (fun c : ι => (some (c, c)).bind (copyMap (Finset.univ : Finset ι))) = some := by
        funext c
        simp only [Option.bind_some, copyMap, Finset.mem_univ, if_true]
      rw [hf, pull_some]
      rfl
    · intro W _ hW
      obtain ⟨i, hi⟩ : ∃ i, i ∉ W := by
        by_contra h
        exact hW
          (Finset.eq_univ_iff_forall.mpr fun c => Classical.byContradiction fun hc => h ⟨c, hc⟩)
      rw [map_zsmul, pull_pull]
      have hf : (fun c : ι => (some (c, c)).bind (copyMap W)) =
          fun c : ι => ((fun c : ι => (some (c, c)).bind (copyMap W)) c).bind
            (fun a : ι => if a = i then none else some a) := by
        funext c
        simp only [Option.bind_some, copyMap]
        by_cases hc : c ∈ W
        · have hci : c ≠ i := fun hci => hi (hci ▸ hc)
          simp only [hc, if_true, Option.bind_some, hci, if_false]
        · simp only [hc, if_false, Option.bind_none]
      rw [hf, ← pull_pull, hx i, map_zero, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [← key, h, map_zero]

end ChordAlgebra

end StrandChord


end

section

/-!
## Doubling a cocycle on three strands

Let `ψ` be a combination of chord diagrams on three strands that satisfies the linearised
pentagon, skew symmetry and hexagon relations.  Then the element obtained from `ψ` by doubling
every strand, minus the two copies of `ψ` on the first and on the second copies of the strands,
is the coboundary of an explicit combination `pairHomotopy R ψ` of cablings of `ψ` on two doubled
strands.  Merging the doubled strands shows that `adams R ψ - 2 • ψ` is a coboundary.

The identity on the six strands `Fin 3 × Fin 2` is a combination of twenty instances of the three
relations; the strands are named `x₁, y₁, x₂, y₂, x₃, y₃` in the order
`(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)`.
-/

namespace StrandChord

namespace ChordAlgebra

open Diagram

/-- The function on the six strands `Fin 3 × Fin 2` with the given values at
`(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)`. -/
def sixMap {α : Type*} (a b c d e f : α) (z : Fin 3 × Fin 2) : α :=
  ![![a, b], ![c, d], ![e, f]] z.1 z.2

/-- The function on the four strands `Fin 2 × Fin 2` with the given values at
`(0, 0), (0, 1), (1, 0), (1, 1)`. -/
def fourMap {α : Type*} (a b c d : α) (z : Fin 2 × Fin 2) : α :=
  ![![a, b], ![c, d]] z.1 z.2

variable (R : Type*) [CommRing R]

section Instances

variable {κ : Type*} [DecidableEq κ] [Fintype κ] {ψ : ChordAlgebra R (Fin 3)}

/-- The linearised pentagon relation cabled along a map of strands `G`. -/
theorem pentagon_instance
    (hc : pull R (![none, some 0, some 1, some 2] : Fin 4 → Option (Fin 3)) ψ
      - pull R (![some 0, some 0, some 1, some 2] : Fin 4 → Option (Fin 3)) ψ
      + pull R (![some 0, some 1, some 1, some 2] : Fin 4 → Option (Fin 3)) ψ
      - pull R (![some 0, some 1, some 2, some 2] : Fin 4 → Option (Fin 3)) ψ
      + pull R (![some 0, some 1, some 2, none] : Fin 4 → Option (Fin 3)) ψ = 0)
    (G : κ → Option (Fin 4)) {m₁ m₂ m₃ m₄ m₅ : κ → Option (Fin 3)}
    (h₁ : ∀ z, (G z).bind ![none, some 0, some 1, some 2] = m₁ z)
    (h₂ : ∀ z, (G z).bind ![some 0, some 0, some 1, some 2] = m₂ z)
    (h₃ : ∀ z, (G z).bind ![some 0, some 1, some 1, some 2] = m₃ z)
    (h₄ : ∀ z, (G z).bind ![some 0, some 1, some 2, some 2] = m₄ z)
    (h₅ : ∀ z, (G z).bind ![some 0, some 1, some 2, none] = m₅ z) :
    pull R m₁ ψ - pull R m₂ ψ + pull R m₃ ψ - pull R m₄ ψ + pull R m₅ ψ = 0 := by
  have h := congrArg (pull R G) hc
  rw [map_add, map_sub, map_add, map_sub, pull_pull, pull_pull, pull_pull, pull_pull, pull_pull,
    map_zero, funext h₁, funext h₂, funext h₃, funext h₄, funext h₅] at h
  exact h

/-- The linearised skew symmetry relation cabled along a map of strands `G`. -/
theorem skew_instance
    (hs : ψ + pull R (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) ψ = 0)
    (G : κ → Option (Fin 3)) {m : κ → Option (Fin 3)}
    (h : ∀ z, (G z).bind ![some 2, some 1, some 0] = m z) :
    pull R G ψ + pull R m ψ = 0 := by
  have h' := congrArg (pull R G) hs
  rw [map_add, pull_pull, map_zero, funext h] at h'
  exact h'

/-- The linearised hexagon relation cabled along a map of strands `G`. -/
theorem hexagon_instance
    (hh : pull R (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) ψ + ψ =
      pull R (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) ψ)
    (G : κ → Option (Fin 3)) {m₁ m₂ : κ → Option (Fin 3)}
    (h₁ : ∀ z, (G z).bind ![some 2, some 0, some 1] = m₁ z)
    (h₂ : ∀ z, (G z).bind ![some 1, some 0, some 2] = m₂ z) :
    pull R m₁ ψ + pull R G ψ = pull R m₂ ψ := by
  have h := congrArg (pull R G) hh
  rw [map_add, pull_pull, pull_pull, funext h₁, funext h₂] at h
  exact h

end Instances

/-- The combination of cablings of `ψ` on the four strands `x₁, y₁, x₂, y₂` whose coboundary
compares the doubled `ψ` with its two copies: `-ψ(x₁, y₁, x₂ + y₂) + ψ(y₁, x₂, y₂)`
`+ ψ(x₁, y₁ + x₂, y₂) - ψ(x₁ + x₂, y₁, y₂) + ψ(x₁, x₂, y₁)`. -/
noncomputable def pairHomotopy (ψ : ChordAlgebra R (Fin 3)) : ChordAlgebra R (Fin 2 × Fin 2) :=
  -pull R (fourMap (some 0) (some 1) (some 2) (some 2)) ψ
    + pull R (fourMap none (some 0) (some 1) (some 2)) ψ
    + pull R (fourMap (some 0) (some 1) (some 1) (some 2)) ψ
    - pull R (fourMap (some 0) (some 1) (some 0) (some 2)) ψ
    + pull R (fourMap (some 0) (some 2) (some 1) none) ψ

/-- Cabling a cabling of `ψ` on two doubled strands along a map of the three doubled strands. -/
theorem pull_pairMap_pull (ψ : ChordAlgebra R (Fin 3)) (f : Fin 3 → Option (Fin 2))
    (g : Fin 2 × Fin 2 → Option (Fin 3)) (m : Fin 3 × Fin 2 → Option (Fin 3))
    (h : ∀ z, (pairMap f z).bind g = m z) :
    pull R (pairMap f) (pull R g ψ) = pull R m ψ := by
  rw [pull_pull, funext h]

/-- For `ψ` satisfying the linearised pentagon, skew symmetry and hexagon relations, the doubled
`ψ` minus its copies on the first and on the second copies of the strands is the coboundary of
`pairHomotopy R ψ`, on doubled strands. -/
theorem pull_fst_sub_pull_layerMap (ψ : ChordAlgebra R (Fin 3))
    (hc : pull R (![none, some 0, some 1, some 2] : Fin 4 → Option (Fin 3)) ψ
      - pull R (![some 0, some 0, some 1, some 2] : Fin 4 → Option (Fin 3)) ψ
      + pull R (![some 0, some 1, some 1, some 2] : Fin 4 → Option (Fin 3)) ψ
      - pull R (![some 0, some 1, some 2, some 2] : Fin 4 → Option (Fin 3)) ψ
      + pull R (![some 0, some 1, some 2, none] : Fin 4 → Option (Fin 3)) ψ = 0)
    (hs : ψ + pull R (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) ψ = 0)
    (hh : pull R (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) ψ + ψ =
      pull R (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) ψ) :
    pull R (fun z : Fin 3 × Fin 2 => some z.1) ψ - pull R (layerMap fun _ : Fin 3 => 0) ψ
        - pull R (layerMap fun _ : Fin 3 => 1) ψ =
      pull R (pairMap (![none, some 0, some 1] : Fin 3 → Option (Fin 2))) (pairHomotopy R ψ)
        - pull R (pairMap (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)))
          (pairHomotopy R ψ)
        + pull R (pairMap (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)))
          (pairHomotopy R ψ)
        - pull R (pairMap (![some 0, some 1, none] : Fin 3 → Option (Fin 2)))
          (pairHomotopy R ψ) := by
  have t₁ : (fun z : Fin 3 × Fin 2 => some z.1) =
      sixMap (some 0) (some 0) (some 1) (some 1) (some 2) (some 2) := funext (by decide)
  have t₂ : layerMap (fun _ : Fin 3 => (0 : Fin 2)) =
      sixMap (some 0) none (some 1) none (some 2) none := funext (by decide)
  have t₃ : layerMap (fun _ : Fin 3 => (1 : Fin 2)) =
      sixMap none (some 0) none (some 1) none (some 2) := funext (by decide)
  have e1 :
      pull R (sixMap none none none (some 0) (some 1) (some 2)) ψ
        - pull R (sixMap none none (some 0) (some 0) (some 1) (some 2)) ψ
        + pull R (sixMap none none (some 0) (some 1) (some 1) (some 2)) ψ
        - pull R (sixMap none none (some 0) (some 1) (some 2) (some 2)) ψ
        + pull R (sixMap none none (some 0) (some 1) (some 2) none) ψ = 0 :=
    pentagon_instance R hc (sixMap none none (some 0) (some 1) (some 2) (some 3))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e2 :
      pull R (sixMap none (some 0) (some 1) (some 1) (some 2) none) ψ
        - pull R (sixMap (some 0) (some 0) (some 1) (some 1) (some 2) none) ψ
        + pull R (sixMap (some 0) (some 1) (some 1) (some 1) (some 2) none) ψ
        - pull R (sixMap (some 0) (some 1) (some 2) (some 2) (some 2) none) ψ
        + pull R (sixMap (some 0) (some 1) (some 2) (some 2) none none) ψ = 0 :=
    pentagon_instance R hc (sixMap (some 0) (some 1) (some 2) (some 2) (some 3) none)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e3 :
      pull R (sixMap none none (some 0) (some 1) (some 0) (some 2)) ψ
        - pull R (sixMap none (some 0) (some 0) (some 1) (some 0) (some 2)) ψ
        + pull R (sixMap none (some 0) (some 1) (some 1) (some 1) (some 2)) ψ
        - pull R (sixMap none (some 0) (some 1) (some 2) (some 1) (some 2)) ψ
        + pull R (sixMap none (some 0) (some 1) (some 2) (some 1) none) ψ = 0 :=
    pentagon_instance R hc (sixMap none (some 0) (some 1) (some 2) (some 1) (some 3))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e4 :
      pull R (sixMap none none (some 0) (some 1) (some 2) none) ψ
        - pull R (sixMap none (some 0) (some 0) (some 1) (some 2) none) ψ
        + pull R (sixMap none (some 0) (some 1) (some 1) (some 2) none) ψ
        - pull R (sixMap none (some 0) (some 1) (some 2) (some 2) none) ψ
        + pull R (sixMap none (some 0) (some 1) (some 2) none none) ψ = 0 :=
    pentagon_instance R hc (sixMap none (some 0) (some 1) (some 2) (some 3) none)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e5 :
      pull R (sixMap none none (some 0) (some 2) (some 1) none) ψ
        - pull R (sixMap none (some 0) (some 0) (some 2) (some 1) none) ψ
        + pull R (sixMap none (some 0) (some 1) (some 2) (some 1) none) ψ
        - pull R (sixMap none (some 0) (some 1) (some 2) (some 2) none) ψ
        + pull R (sixMap none (some 0) (some 1) none (some 2) none) ψ = 0 :=
    pentagon_instance R hc (sixMap none (some 0) (some 1) (some 3) (some 2) none)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e6 :
      pull R (sixMap none (some 0) (some 1) (some 1) (some 1) (some 2)) ψ
        - pull R (sixMap (some 0) (some 0) (some 1) (some 1) (some 1) (some 2)) ψ
        + pull R (sixMap (some 0) (some 1) (some 1) (some 1) (some 1) (some 2)) ψ
        - pull R (sixMap (some 0) (some 1) (some 2) (some 2) (some 2) (some 2)) ψ
        + pull R (sixMap (some 0) (some 1) (some 2) (some 2) (some 2) none) ψ = 0 :=
    pentagon_instance R hc (sixMap (some 0) (some 1) (some 2) (some 2) (some 2) (some 3))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e7 :
      pull R (sixMap none (some 0) (some 0) (some 1) (some 0) (some 2)) ψ
        - pull R (sixMap (some 0) (some 0) (some 0) (some 1) (some 0) (some 2)) ψ
        + pull R (sixMap (some 0) (some 1) (some 1) (some 1) (some 1) (some 2)) ψ
        - pull R (sixMap (some 0) (some 1) (some 1) (some 2) (some 1) (some 2)) ψ
        + pull R (sixMap (some 0) (some 1) (some 1) (some 2) (some 1) none) ψ = 0 :=
    pentagon_instance R hc (sixMap (some 0) (some 1) (some 1) (some 2) (some 1) (some 3))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e8 :
      pull R (sixMap none none (some 0) (some 0) (some 1) (some 2)) ψ
        - pull R (sixMap (some 0) (some 0) (some 0) (some 0) (some 1) (some 2)) ψ
        + pull R (sixMap (some 0) (some 0) (some 1) (some 1) (some 1) (some 2)) ψ
        - pull R (sixMap (some 0) (some 0) (some 1) (some 1) (some 2) (some 2)) ψ
        + pull R (sixMap (some 0) (some 0) (some 1) (some 1) (some 2) none) ψ = 0 :=
    pentagon_instance R hc (sixMap (some 0) (some 0) (some 1) (some 1) (some 2) (some 3))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e9 :
      pull R (sixMap none (some 0) none (some 0) (some 1) (some 2)) ψ
        - pull R (sixMap (some 0) (some 0) (some 0) (some 0) (some 1) (some 2)) ψ
        + pull R (sixMap (some 0) (some 1) (some 0) (some 1) (some 1) (some 2)) ψ
        - pull R (sixMap (some 0) (some 1) (some 0) (some 1) (some 2) (some 2)) ψ
        + pull R (sixMap (some 0) (some 1) (some 0) (some 1) (some 2) none) ψ = 0 :=
    pentagon_instance R hc (sixMap (some 0) (some 1) (some 0) (some 1) (some 2) (some 3))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e10 :
      pull R (sixMap none (some 0) none (some 1) none (some 2)) ψ
        - pull R (sixMap (some 0) (some 0) (some 0) (some 1) (some 0) (some 2)) ψ
        + pull R (sixMap (some 0) (some 1) (some 0) (some 1) (some 0) (some 2)) ψ
        - pull R (sixMap (some 0) (some 1) (some 0) (some 2) (some 0) (some 2)) ψ
        + pull R (sixMap (some 0) (some 1) (some 0) (some 2) (some 0) none) ψ = 0 :=
    pentagon_instance R hc (sixMap (some 0) (some 1) (some 0) (some 2) (some 0) (some 3))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e11 :
      pull R (sixMap none (some 1) none (some 2) (some 0) none) ψ
        - pull R (sixMap (some 0) (some 1) (some 0) (some 2) (some 0) none) ψ
        + pull R (sixMap (some 0) (some 1) (some 0) (some 2) (some 1) none) ψ
        - pull R (sixMap (some 0) (some 2) (some 0) (some 2) (some 1) none) ψ
        + pull R (sixMap (some 0) (some 2) (some 0) none (some 1) none) ψ = 0 :=
    pentagon_instance R hc (sixMap (some 0) (some 2) (some 0) (some 3) (some 1) none)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e12 :
      pull R (sixMap none (some 0) none (some 1) (some 2) none) ψ
        - pull R (sixMap (some 0) (some 0) (some 0) (some 1) (some 2) none) ψ
        + pull R (sixMap (some 0) (some 1) (some 0) (some 1) (some 2) none) ψ
        - pull R (sixMap (some 0) (some 1) (some 0) (some 2) (some 2) none) ψ
        + pull R (sixMap (some 0) (some 1) (some 0) (some 2) none none) ψ = 0 :=
    pentagon_instance R hc (sixMap (some 0) (some 1) (some 0) (some 2) (some 3) none)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e13 :
      pull R (sixMap none (some 0) none (some 2) (some 1) none) ψ
        - pull R (sixMap (some 0) (some 0) (some 0) (some 2) (some 1) none) ψ
        + pull R (sixMap (some 0) (some 1) (some 0) (some 2) (some 1) none) ψ
        - pull R (sixMap (some 0) (some 1) (some 0) (some 2) (some 2) none) ψ
        + pull R (sixMap (some 0) (some 1) (some 0) none (some 2) none) ψ = 0 :=
    pentagon_instance R hc (sixMap (some 0) (some 1) (some 0) (some 3) (some 2) none)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e14 :
      pull R (sixMap none (some 0) (some 0) (some 2) (some 1) none) ψ
        - pull R (sixMap (some 0) (some 0) (some 0) (some 2) (some 1) none) ψ
        + pull R (sixMap (some 0) (some 1) (some 1) (some 2) (some 1) none) ψ
        - pull R (sixMap (some 0) (some 1) (some 1) (some 2) (some 2) none) ψ
        + pull R (sixMap (some 0) (some 1) (some 1) none (some 2) none) ψ = 0 :=
    pentagon_instance R hc (sixMap (some 0) (some 1) (some 1) (some 3) (some 2) none)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e15 :
      pull R (sixMap none (some 0) (some 0) (some 1) (some 2) none) ψ
        - pull R (sixMap (some 0) (some 0) (some 0) (some 1) (some 2) none) ψ
        + pull R (sixMap (some 0) (some 1) (some 1) (some 1) (some 2) none) ψ
        - pull R (sixMap (some 0) (some 1) (some 1) (some 2) (some 2) none) ψ
        + pull R (sixMap (some 0) (some 1) (some 1) (some 2) none none) ψ = 0 :=
    pentagon_instance R hc (sixMap (some 0) (some 1) (some 1) (some 2) (some 3) none)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e16 :
      pull R (sixMap none (some 0) none (some 1) (some 2) none) ψ
        + pull R (sixMap none (some 2) none (some 1) (some 0) none) ψ = 0 :=
    skew_instance R hs (sixMap none (some 0) none (some 1) (some 2) none) (by decide)
  have e17 :
      pull R (sixMap none (some 2) (some 0) none (some 1) none) ψ
        + pull R (sixMap none (some 0) (some 1) none (some 2) none) ψ =
      pull R (sixMap none (some 1) (some 0) none (some 2) none) ψ :=
    hexagon_instance R hh (sixMap none (some 0) (some 1) none (some 2) none) (by decide) (by decide)
  have e18 :
      pull R (sixMap none (some 2) (some 0) none (some 1) none) ψ
        - pull R (sixMap (some 0) (some 2) (some 0) none (some 1) none) ψ
        + pull R (sixMap (some 0) (some 2) (some 1) none (some 1) none) ψ
        - pull R (sixMap (some 0) (some 2) (some 1) none (some 2) none) ψ
        + pull R (sixMap (some 0) none (some 1) none (some 2) none) ψ = 0 :=
    pentagon_instance R hc (sixMap (some 0) (some 3) (some 1) none (some 2) none)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e19 :
      pull R (sixMap none (some 1) (some 0) none (some 2) none) ψ
        - pull R (sixMap (some 0) (some 1) (some 0) none (some 2) none) ψ
        + pull R (sixMap (some 0) (some 1) (some 1) none (some 2) none) ψ
        - pull R (sixMap (some 0) (some 2) (some 1) none (some 2) none) ψ
        + pull R (sixMap (some 0) (some 2) (some 1) none none none) ψ = 0 :=
    pentagon_instance R hc (sixMap (some 0) (some 2) (some 1) none (some 3) none)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e20 :
      pull R (sixMap none (some 2) none (some 1) (some 0) none) ψ
        + pull R (sixMap none (some 0) none (some 2) (some 1) none) ψ =
      pull R (sixMap none (some 1) none (some 2) (some 0) none) ψ :=
    hexagon_instance R hh (sixMap none (some 0) none (some 2) (some 1) none) (by decide) (by decide)
  have p1 :
      pull R (pairMap ![none, some 0, some 1])
          (pull R (fourMap (some 0) (some 1) (some 2) (some 2)) ψ) =
        pull R (sixMap none none (some 0) (some 1) (some 2) (some 2)) ψ :=
    pull_pairMap_pull R ψ _ _ _ (by decide)
  have p2 :
      pull R (pairMap ![none, some 0, some 1])
          (pull R (fourMap none (some 0) (some 1) (some 2)) ψ) =
        pull R (sixMap none none none (some 0) (some 1) (some 2)) ψ :=
    pull_pairMap_pull R ψ _ _ _ (by decide)
  have p3 :
      pull R (pairMap ![none, some 0, some 1])
          (pull R (fourMap (some 0) (some 1) (some 1) (some 2)) ψ) =
        pull R (sixMap none none (some 0) (some 1) (some 1) (some 2)) ψ :=
    pull_pairMap_pull R ψ _ _ _ (by decide)
  have p4 :
      pull R (pairMap ![none, some 0, some 1])
          (pull R (fourMap (some 0) (some 1) (some 0) (some 2)) ψ) =
        pull R (sixMap none none (some 0) (some 1) (some 0) (some 2)) ψ :=
    pull_pairMap_pull R ψ _ _ _ (by decide)
  have p5 :
      pull R (pairMap ![none, some 0, some 1])
          (pull R (fourMap (some 0) (some 2) (some 1) none) ψ) =
        pull R (sixMap none none (some 0) (some 2) (some 1) none) ψ :=
    pull_pairMap_pull R ψ _ _ _ (by decide)
  have p6 :
      pull R (pairMap ![some 0, some 0, some 1])
          (pull R (fourMap (some 0) (some 1) (some 2) (some 2)) ψ) =
        pull R (sixMap (some 0) (some 1) (some 0) (some 1) (some 2) (some 2)) ψ :=
    pull_pairMap_pull R ψ _ _ _ (by decide)
  have p7 :
      pull R (pairMap ![some 0, some 0, some 1])
          (pull R (fourMap none (some 0) (some 1) (some 2)) ψ) =
        pull R (sixMap none (some 0) none (some 0) (some 1) (some 2)) ψ :=
    pull_pairMap_pull R ψ _ _ _ (by decide)
  have p8 :
      pull R (pairMap ![some 0, some 0, some 1])
          (pull R (fourMap (some 0) (some 1) (some 1) (some 2)) ψ) =
        pull R (sixMap (some 0) (some 1) (some 0) (some 1) (some 1) (some 2)) ψ :=
    pull_pairMap_pull R ψ _ _ _ (by decide)
  have p9 :
      pull R (pairMap ![some 0, some 0, some 1])
          (pull R (fourMap (some 0) (some 1) (some 0) (some 2)) ψ) =
        pull R (sixMap (some 0) (some 1) (some 0) (some 1) (some 0) (some 2)) ψ :=
    pull_pairMap_pull R ψ _ _ _ (by decide)
  have p10 :
      pull R (pairMap ![some 0, some 0, some 1])
          (pull R (fourMap (some 0) (some 2) (some 1) none) ψ) =
        pull R (sixMap (some 0) (some 2) (some 0) (some 2) (some 1) none) ψ :=
    pull_pairMap_pull R ψ _ _ _ (by decide)
  have p11 :
      pull R (pairMap ![some 0, some 1, some 1])
          (pull R (fourMap (some 0) (some 1) (some 2) (some 2)) ψ) =
        pull R (sixMap (some 0) (some 1) (some 2) (some 2) (some 2) (some 2)) ψ :=
    pull_pairMap_pull R ψ _ _ _ (by decide)
  have p12 :
      pull R (pairMap ![some 0, some 1, some 1])
          (pull R (fourMap none (some 0) (some 1) (some 2)) ψ) =
        pull R (sixMap none (some 0) (some 1) (some 2) (some 1) (some 2)) ψ :=
    pull_pairMap_pull R ψ _ _ _ (by decide)
  have p13 :
      pull R (pairMap ![some 0, some 1, some 1])
          (pull R (fourMap (some 0) (some 1) (some 1) (some 2)) ψ) =
        pull R (sixMap (some 0) (some 1) (some 1) (some 2) (some 1) (some 2)) ψ :=
    pull_pairMap_pull R ψ _ _ _ (by decide)
  have p14 :
      pull R (pairMap ![some 0, some 1, some 1])
          (pull R (fourMap (some 0) (some 1) (some 0) (some 2)) ψ) =
        pull R (sixMap (some 0) (some 1) (some 0) (some 2) (some 0) (some 2)) ψ :=
    pull_pairMap_pull R ψ _ _ _ (by decide)
  have p15 :
      pull R (pairMap ![some 0, some 1, some 1])
          (pull R (fourMap (some 0) (some 2) (some 1) none) ψ) =
        pull R (sixMap (some 0) (some 2) (some 1) none (some 1) none) ψ :=
    pull_pairMap_pull R ψ _ _ _ (by decide)
  have p16 :
      pull R (pairMap ![some 0, some 1, none])
          (pull R (fourMap (some 0) (some 1) (some 2) (some 2)) ψ) =
        pull R (sixMap (some 0) (some 1) (some 2) (some 2) none none) ψ :=
    pull_pairMap_pull R ψ _ _ _ (by decide)
  have p17 :
      pull R (pairMap ![some 0, some 1, none])
          (pull R (fourMap none (some 0) (some 1) (some 2)) ψ) =
        pull R (sixMap none (some 0) (some 1) (some 2) none none) ψ :=
    pull_pairMap_pull R ψ _ _ _ (by decide)
  have p18 :
      pull R (pairMap ![some 0, some 1, none])
          (pull R (fourMap (some 0) (some 1) (some 1) (some 2)) ψ) =
        pull R (sixMap (some 0) (some 1) (some 1) (some 2) none none) ψ :=
    pull_pairMap_pull R ψ _ _ _ (by decide)
  have p19 :
      pull R (pairMap ![some 0, some 1, none])
          (pull R (fourMap (some 0) (some 1) (some 0) (some 2)) ψ) =
        pull R (sixMap (some 0) (some 1) (some 0) (some 2) none none) ψ :=
    pull_pairMap_pull R ψ _ _ _ (by decide)
  have p20 :
      pull R (pairMap ![some 0, some 1, none])
          (pull R (fourMap (some 0) (some 2) (some 1) none) ψ) =
        pull R (sixMap (some 0) (some 2) (some 1) none none none) ψ :=
    pull_pairMap_pull R ψ _ _ _ (by decide)
  unfold pairHomotopy
  simp only [map_add, map_sub, map_neg]
  rw [t₁, t₂, t₃, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17,
    p18, p19, p20]
  linear_combination (norm := abel) - e1 - e2 + e3 + e4 - e5 - e6 + e7 - e8 + e9 - e10 - e11
    - e12 + e13 - e14 + e15 + e16 + e17 - e18 + e19 - e20

end ChordAlgebra

end StrandChord


end

section

/-!
## The doubling operation lowers the number of layers an element needs

If an element `x` of an algebra of chord diagrams needs at most `r + 1` layers, then
`adams R x - 2 ^ (r + 1) • x` needs at most `r` layers.

The proof is a count.  Cable `x` along a set `U` of pairs `(j, e)` of one of `r + 1` layers `j`
and one of two sublayers `e`.  Such a cabling is the sum, over the subsets `T` of `U`, of the
parts in which exactly the sublayers in `T` carry an end point (`sum_powerset_altSum`), and the
parts for sets `T` with more than `r + 1` elements vanish by the hypothesis on `x`.  In the
doubled element every layer carries an end point, so only the sets `T` with one sublayer in each
layer are left: there are `2 ^ (r + 1)` of them, and each gives back the part of the cabling of
`x` along the `r + 1` layers in which every layer carries an end point.
-/

namespace StrandChord

section Moebius

variable {α : Type*} [DecidableEq α]

/-- The signs of the sizes of the sets between `A` and `B` add up to zero, unless `A = B`. -/
theorem sum_Icc_neg_one_pow_card {A B : Finset α} (h : A ⊆ B) :
    ∑ T ∈ Finset.Icc A B, (-1 : ℤ) ^ T.card = if A = B then (-1) ^ A.card else 0 := by
  rw [Finset.Icc_eq_image_powerset h, Finset.sum_image]
  · have key : ∀ S ∈ (B \ A).powerset,
        (-1 : ℤ) ^ (A ∪ S).card = (-1) ^ A.card * (-1) ^ S.card := by
      intro S hS
      rw [Finset.mem_powerset] at hS
      have hd : Disjoint A S := Finset.disjoint_of_subset_right hS Finset.disjoint_sdiff
      rw [Finset.card_union_of_disjoint hd, pow_add]
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, Finset.sum_powerset_neg_one_pow_card]
    by_cases hAB : A = B
    · subst hAB
      simp
    · rw [if_neg hAB, if_neg, mul_zero]
      intro h0
      exact hAB (Finset.Subset.antisymm h (Finset.sdiff_eq_empty_iff_subset.mp h0))
  · intro S hS S' hS' hSS'
    rw [Finset.mem_coe, Finset.mem_powerset] at hS hS'
    have hd : Disjoint A S := Finset.disjoint_of_subset_right hS Finset.disjoint_sdiff
    have hd' : Disjoint A S' := Finset.disjoint_of_subset_right hS' Finset.disjoint_sdiff
    simp only at hSS'
    rw [← Finset.union_sdiff_cancel_left hd, hSS', Finset.union_sdiff_cancel_left hd']

variable {M : Type*} [AddCommGroup M]

/-- The alternating sum of the values of a function of finite sets on the subsets of `T`: the
sign of a subset is the parity of the number of elements of `T` outside it. -/
def altSum (Q : Finset α → M) (T : Finset α) : M :=
  ∑ U ∈ T.powerset, ((-1 : ℤ) ^ (T.card + U.card)) • Q U

/-- A function of finite sets is the sum of its alternating sums over the subsets. -/
theorem sum_powerset_altSum (Q : Finset α → M) (U : Finset α) :
    ∑ T ∈ U.powerset, altSum Q T = Q U := by
  unfold altSum
  rw [Finset.sum_comm' (s' := fun V => Finset.Icc V U) (t' := U.powerset)]
  · have key : ∀ V ∈ U.powerset,
        ∑ T ∈ Finset.Icc V U, ((-1 : ℤ) ^ (T.card + V.card)) • Q V =
          if V = U then Q V else 0 := by
      intro V hV
      rw [Finset.mem_powerset] at hV
      rw [← Finset.sum_smul]
      have hsum : ∑ T ∈ Finset.Icc V U, (-1 : ℤ) ^ (T.card + V.card) =
          if V = U then 1 else 0 := by
        simp_rw [pow_add]
        rw [← Finset.sum_mul, sum_Icc_neg_one_pow_card hV]
        split_ifs
        · rw [← mul_pow]
          simp
        · simp
      rw [hsum]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
    simp
  · intro T V
    simp only [Finset.mem_powerset, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2, h1⟩, h2.trans h1⟩
    · rintro ⟨⟨h1, h2⟩, _⟩
      exact ⟨h2, h1⟩

/-- The alternating sum over the subsets of the image of a finite type under an injective map
is a sum over the sets of elements of that type. -/
theorem altSum_image_univ {K : Type*} [Fintype K] (Q : Finset α → M)
    {g : K → α} (hg : Function.Injective g) :
    altSum Q (Finset.univ.image g) =
      ∑ W : Finset K, ((-1 : ℤ) ^ (Fintype.card K + W.card)) • Q (W.image g) := by
  unfold altSum
  rw [Finset.powerset_image, Finset.powerset_univ,
    Finset.sum_image (fun W _ W' _ h => Finset.image_injective hg h),
    Finset.card_image_of_injective _ hg, Finset.card_univ]
  apply Finset.sum_congr rfl
  intro W _
  rw [Finset.card_image_of_injective _ hg]

end Moebius

section Layers

variable {J : Type*} [Fintype J] [DecidableEq J] {M : Type*} [AddCommGroup M]

/-- A set of pairs that has an element over every `j`, and no more elements than there are
`j`, is the graph of a choice of layers. -/
theorem exists_graph_eq {T : Finset (J × Fin 2)} (hT : T.image Prod.fst = Finset.univ)
    (hcard : T.card ≤ Fintype.card J) :
    ∃ c : J → Fin 2, (Finset.univ.image fun j => (j, c j)) = T := by
  have hex : ∀ j : J, ∃ t ∈ T, t.1 = j := by
    intro j
    have hj : j ∈ T.image Prod.fst := by
      rw [hT]
      exact Finset.mem_univ j
    exact Finset.mem_image.mp hj
  choose t ht htj using hex
  refine ⟨fun j => (t j).2, ?_⟩
  have hfun : (fun j => (j, (t j).2)) = t := by
    funext j
    exact Prod.ext (htj j).symm rfl
  rw [hfun]
  have hinj : Function.Injective t := fun j j' h => by rw [← htj j, ← htj j', h]
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact ht j
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    exact hcard

/-- For a function `Q` of sets of pairs `(j, e)` with `e` one of two layers, whose alternating
sums vanish on the sets with more elements than there are `j`: the alternating sum of the
values of `Q` on the sets `W × {0, 1}` is the sum, over the choices `c` of a layer for each
`j`, of the alternating sums of the values of `Q` on the parts of the graph of `c` over the
sets `W`. -/
theorem sum_neg_one_pow_smul_product_eq (Q : Finset (J × Fin 2) → M)
    (hQ : ∀ T : Finset (J × Fin 2), Fintype.card J < T.card → altSum Q T = 0) :
    ∑ W : Finset J, ((-1 : ℤ) ^ (Fintype.card J + W.card)) • Q (W ×ˢ Finset.univ) =
      ∑ c : J → Fin 2, ∑ W : Finset J,
        ((-1 : ℤ) ^ (Fintype.card J + W.card)) • Q (W.image fun j => (j, c j)) := by
  -- the left side in terms of the alternating sums
  have hleft :
      ∑ W : Finset J, ((-1 : ℤ) ^ (Fintype.card J + W.card)) • Q (W ×ˢ Finset.univ) =
        ∑ T ∈ Finset.univ.filter
          (fun T : Finset (J × Fin 2) => T.image Prod.fst = Finset.univ), altSum Q T := by
    have h1 : ∀ W : Finset J,
        ((-1 : ℤ) ^ (Fintype.card J + W.card)) • Q (W ×ˢ Finset.univ) =
          ∑ T ∈ (W ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
            ((-1 : ℤ) ^ (Fintype.card J + W.card)) • altSum Q T := by
      intro W
      rw [← Finset.smul_sum, sum_powerset_altSum]
    rw [Finset.sum_congr rfl fun W _ => h1 W,
      Finset.sum_comm' (s' := fun T => Finset.Icc (T.image Prod.fst) Finset.univ)
        (t' := Finset.univ)]
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro T _
      rw [← Finset.sum_smul]
      have hsum : ∑ W ∈ Finset.Icc (T.image Prod.fst) Finset.univ,
          (-1 : ℤ) ^ (Fintype.card J + W.card) =
            if T.image Prod.fst = Finset.univ then 1 else 0 := by
        simp_rw [pow_add]
        rw [← Finset.mul_sum, sum_Icc_neg_one_pow_card (Finset.subset_univ _)]
        split_ifs with h
        · rw [h, Finset.card_univ, ← mul_pow]
          simp
        · simp
      rw [hsum]
      split_ifs <;> simp
    · intro W T
      simp only [Finset.mem_univ, Finset.mem_powerset, Finset.mem_Icc, true_and, and_true]
      constructor
      · intro h
        refine ⟨?_, Finset.subset_univ _⟩
        intro j hj
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
        exact (Finset.mem_product.mp (h ht)).1
      · rintro ⟨h, _⟩ t ht
        exact Finset.mem_product.mpr ⟨h (Finset.mem_image_of_mem _ ht), Finset.mem_univ _⟩
  rw [hleft]
  -- the sets that count are the graphs
  have hgraph : ∀ c : J → Fin 2, Function.Injective (fun j : J => (j, c j)) :=
    fun c j j' h => (Prod.mk.inj h).1
  have hinj : Function.Injective
      (fun c : J → Fin 2 => (Finset.univ.image fun j => (j, c j) : Finset (J × Fin 2))) := by
    intro c c' h
    funext j
    have h' : (Finset.univ.image fun j => (j, c j) : Finset (J × Fin 2)) =
        Finset.univ.image fun j => (j, c' j) := h
    have hj : (j, c j) ∈ (Finset.univ.image fun j => (j, c' j) : Finset (J × Fin 2)) := by
      rw [← h']
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hj
    have h1 : j' = j := (Prod.mk.inj hj').1
    rw [h1] at hj'
    exact (Prod.mk.inj hj').2.symm
  rw [Finset.sum_congr rfl fun c _ => (altSum_image_univ Q (hgraph c)).symm,
    ← Finset.sum_image (f := altSum Q) (fun c _ c' _ h => hinj h)]
  symm
  apply Finset.sum_subset
  · intro T hT
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hT
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.image_image]
    exact Finset.image_id
  · intro T hT hT'
    rw [Finset.mem_filter] at hT
    apply hQ
    by_contra hcard
    obtain ⟨c, hc⟩ := exists_graph_eq hT.2 (not_lt.mp hcard)
    exact hT' (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, hc⟩)

end Layers

namespace ChordAlgebra

variable (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The cabling of `x` along a set `U` of pairs of a layer and one of two sublayers: the strand
`((i, j), e)` is a copy of `i` when `(j, e)` lies in `U`, and has no end points otherwise. -/
noncomputable def sublayerPull (J : Type*) [DecidableEq J] [Fintype J] (x : ChordAlgebra R ι)
    (U : Finset (J × Fin 2)) : ChordAlgebra R ((ι × J) × Fin 2) :=
  pull R (fun z : (ι × J) × Fin 2 => if (z.1.2, z.2) ∈ U then some z.1.1 else none) x

variable {J : Type*} [DecidableEq J] [Fintype J]

/-- Doubling every strand of a cabling along the layers `W` is cabling along both sublayers of
the layers in `W`. -/
theorem pull_fst_pull_copyMap (W : Finset J) (x : ChordAlgebra R ι) :
    pull R (fun z : (ι × J) × Fin 2 => some z.1) (pull R (copyMap W) x) =
      sublayerPull R J x (W ×ˢ Finset.univ) := by
  have hf : (fun z : (ι × J) × Fin 2 => (some z.1).bind (copyMap W)) =
      fun z : (ι × J) × Fin 2 =>
        if (z.1.2, z.2) ∈ W ×ˢ (Finset.univ : Finset (Fin 2)) then some z.1.1 else none := by
    funext z
    by_cases h : z.1.2 ∈ W
    · have hmem : (z.1.2, z.2) ∈ W ×ˢ (Finset.univ : Finset (Fin 2)) :=
        Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩
      rw [if_pos hmem, Option.bind_some, copyMap, if_pos h]
    · have hmem : (z.1.2, z.2) ∉ W ×ˢ (Finset.univ : Finset (Fin 2)) :=
        fun h' => h (Finset.mem_product.mp h').1
      rw [if_neg hmem, Option.bind_some, copyMap, if_neg h]
  rw [pull_pull, hf]
  rfl

/-- Putting each strand of a cabling along the layers `W` on the sublayer `c j` of its layer
`j` is cabling along the part of the graph of `c` over `W`. -/
theorem pull_layerMap_pull_copyMap (c : J → Fin 2) (W : Finset J) (x : ChordAlgebra R ι) :
    pull R (layerMap (c ∘ Prod.snd)) (pull R (copyMap W) x) =
      sublayerPull R J x (W.image fun j => (j, c j)) := by
  have hf : (fun z : (ι × J) × Fin 2 => (layerMap (c ∘ Prod.snd) z).bind (copyMap W)) =
      fun z : (ι × J) × Fin 2 =>
        if (z.1.2, z.2) ∈ W.image (fun j => (j, c j)) then some z.1.1 else none := by
    funext z
    by_cases h1 : z.2 = c z.1.2
    · have hl : layerMap (c ∘ Prod.snd) z = some z.1 := if_pos h1
      rw [hl, Option.bind_some]
      by_cases h2 : z.1.2 ∈ W
      · have hmem : (z.1.2, z.2) ∈ W.image fun j => (j, c j) :=
          Finset.mem_image.mpr ⟨z.1.2, h2, by rw [h1]⟩
        rw [if_pos hmem, copyMap, if_pos h2]
      · have hmem : (z.1.2, z.2) ∉ W.image fun j => (j, c j) := by
          intro h
          obtain ⟨j, hj, hjz⟩ := Finset.mem_image.mp h
          rw [(Prod.mk.inj hjz).1] at hj
          exact h2 hj
        rw [if_neg hmem, copyMap, if_neg h2]
    · have hl : layerMap (c ∘ Prod.snd) z = none := if_neg h1
      have hmem : (z.1.2, z.2) ∉ W.image fun j => (j, c j) := by
        intro h
        obtain ⟨j, hj, hjz⟩ := Finset.mem_image.mp h
        apply h1
        rw [← (Prod.mk.inj hjz).2, (Prod.mk.inj hjz).1]
      rw [hl, if_neg hmem]
      rfl
  rw [pull_pull, hf]
  rfl

/-- The alternating sum of the cablings of `x` along the subsets of a set `T` of sublayers is a
cabling of the part of the cabling of `x` along as many layers as `T` has elements, in which
every layer carries an end point. -/
theorem altSum_sublayerPull (x : ChordAlgebra R ι) (T : Finset (J × Fin 2)) :
    ∃ ρ : (ι × J) × Fin 2 → Option (ι × Fin T.card),
      altSum (sublayerPull R J x) T = pull R ρ (fullPart R (Fin T.card) x) := by
  classical
  set g : Fin T.card → J × Fin 2 := fun k => (T.equivFin.symm k : J × Fin 2) with hg
  have hginj : Function.Injective g := fun k k' h =>
    T.equivFin.symm.injective (Subtype.ext h)
  have himage : Finset.univ.image g = T := by
    ext t
    rw [Finset.mem_image]
    constructor
    · rintro ⟨k, _, rfl⟩
      exact (T.equivFin.symm k).2
    · intro ht
      exact ⟨T.equivFin ⟨t, ht⟩, Finset.mem_univ _, by rw [hg]; simp⟩
  have hpi := Function.Injective.isPartialInv hginj
  set ρ : (ι × J) × Fin 2 → Option (ι × Fin T.card) :=
    fun z => (Function.partialInv g (z.1.2, z.2)).map fun k => (z.1.1, k) with hρ
  refine ⟨ρ, ?_⟩
  have hf : ∀ W : Finset (Fin T.card),
      (fun z : (ι × J) × Fin 2 => (ρ z).bind (copyMap W)) =
        fun z : (ι × J) × Fin 2 => if (z.1.2, z.2) ∈ W.image g then some z.1.1 else none := by
    intro W
    funext z
    rcases hk : Function.partialInv g (z.1.2, z.2) with _ | k
    · have hmem : (z.1.2, z.2) ∉ W.image g := by
        intro h
        obtain ⟨k, _, hkz⟩ := Finset.mem_image.mp h
        have := (hpi k (z.1.2, z.2)).mpr hkz
        rw [hk] at this
        exact Option.some_ne_none k this.symm
      rw [if_neg hmem, hρ]
      simp only [hk, Option.map_none, Option.bind_none]
    · have hgk : g k = (z.1.2, z.2) := (hpi k _).mp hk
      have hρz : ρ z = some (z.1.1, k) := by
        rw [hρ]
        simp only [hk, Option.map_some]
      rw [hρz, Option.bind_some]
      by_cases hkW : k ∈ W
      · have hmem : (z.1.2, z.2) ∈ W.image g := Finset.mem_image.mpr ⟨k, hkW, hgk⟩
        rw [if_pos hmem, copyMap, if_pos hkW]
      · have hmem : (z.1.2, z.2) ∉ W.image g := by
          intro h
          obtain ⟨k', hk', hkz⟩ := Finset.mem_image.mp h
          have : k' = k := hginj (hkz.trans hgk.symm)
          rw [this] at hk'
          exact hkW hk'
        rw [if_neg hmem, copyMap, if_neg hkW]
  conv_lhs => rw [← himage]
  rw [altSum_image_univ _ hginj]
  unfold fullPart
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro W _
  rw [map_zsmul, pull_pull, hf W]
  rfl

/-- If the parts of the cablings of `x` along more layers than `J` has, in which every layer
carries an end point, vanish, then the doubling operation multiplies the part of the cabling of
`x` along the layers `J`, in which every layer carries an end point, by `2 ^ card J`. -/
theorem adams_fullPart_of_weightLE {x : ChordAlgebra R ι} (hx : WeightLE R x (Fintype.card J)) :
    adams R (fullPart R J x) = (2 : R) ^ Fintype.card J • fullPart R J x := by
  have hQ : ∀ T : Finset (J × Fin 2), Fintype.card J < T.card →
      altSum (sublayerPull R J x) T = 0 := by
    intro T hT
    obtain ⟨ρ, hρ⟩ := altSum_sublayerPull R x T
    rw [hρ, hx T.card hT, map_zero]
  have hcomb := sum_neg_one_pow_smul_product_eq (sublayerPull R J x) hQ
  have hleft : (pull R (fun z : (ι × J) × Fin 2 => some z.1)) (fullPart R J x) =
      ∑ W : Finset J, ((-1 : ℤ) ^ (Fintype.card J + W.card)) •
        sublayerPull R J x (W ×ˢ Finset.univ) := by
    unfold fullPart
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro W _
    rw [map_zsmul, pull_fst_pull_copyMap]
  have hright : ∀ c : J → Fin 2, pull R (layerMap (c ∘ Prod.snd)) (fullPart R J x) =
      ∑ W : Finset J, ((-1 : ℤ) ^ (Fintype.card J + W.card)) •
        sublayerPull R J x (W.image fun j => (j, c j)) := by
    intro c
    unfold fullPart
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro W _
    rw [map_zsmul, pull_layerMap_pull_copyMap]
  rw [adams_apply, hleft, hcomb, ← Finset.sum_congr rfl fun c _ => hright c, map_sum,
    Finset.sum_congr rfl fun c _ => merge_pull_layerMap R (c ∘ Prod.snd) (fullPart R J x),
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul R, Nat.cast_pow, Nat.cast_ofNat]

/-- If `x` needs at most `r + 1` layers then `adams R x - 2 ^ (r + 1) • x` needs at most `r`. -/
theorem WeightLE.adams_sub {x : ChordAlgebra R ι} {r : ℕ} (hx : WeightLE R x (r + 1)) :
    WeightLE R (adams R x - (2 : R) ^ (r + 1) • x) r := by
  intro m hm
  rw [fullPart_sub, fullPart_smul, fullPart_adams]
  rcases Nat.lt_or_ge (r + 1) m with h | h
  · rw [hx m h, map_zero, smul_zero, sub_zero]
  · have hmr : m = r + 1 := le_antisymm h hm
    subst hmr
    have hx' : WeightLE R x (Fintype.card (Fin (r + 1))) := by
      rw [Fintype.card_fin]
      exact hx
    have key := adams_fullPart_of_weightLE R (J := Fin (r + 1)) hx'
    rw [Fintype.card_fin] at key
    rw [key, sub_self]

end ChordAlgebra

end StrandChord


end

section

/-!
## Cocycles of chord diagrams on three strands are coboundaries

A combination `ψ` of diagrams with `k ≥ 1` chords on three strands that satisfies the linearised
pentagon, skew symmetry and hexagon relations and vanishes when a strand is deleted is the
coboundary `1 ⊗ f - Δ₁ f + Δ₂ f - f ⊗ 1` of a symmetric combination `f` of diagrams with `k`
chords on two strands that vanishes when a strand is deleted.

The proof is an induction on the number of layers that `ψ` needs.  The doubling operation
`adams R` commutes with all cabling maps; `adams R ψ - 2 • ψ` is a coboundary by an explicit
homotopy, and `adams R ψ - 2 ^ r • ψ` needs fewer layers than `ψ` when `ψ` needs at most `r`;
an element that needs at most two layers and vanishes when a strand is deleted is zero.
-/

namespace StrandChord

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R]

/-- The coboundary `1 ⊗ f - Δ₁ f + Δ₂ f - f ⊗ 1` of an element `f` on two strands. -/
noncomputable def coboundary : ChordAlgebra R (Fin 2) →ₗ[R] ChordAlgebra R (Fin 3) :=
  (pull R (![none, some 0, some 1] : Fin 3 → Option (Fin 2))).toLinearMap
    - (pull R (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2))).toLinearMap
    + (pull R (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))).toLinearMap
    - (pull R (![some 0, some 1, none] : Fin 3 → Option (Fin 2))).toLinearMap

/-- The coboundary of an element on two strands. -/
theorem coboundary_apply (f : ChordAlgebra R (Fin 2)) :
    coboundary R f = pull R (![none, some 0, some 1] : Fin 3 → Option (Fin 2)) f
      - pull R (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) f
      + pull R (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) f
      - pull R (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) f := by
  unfold coboundary
  rw [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sub_apply]
  rfl

/-- The linearised axioms of an associator for an element `ψ` on three strands: the linearised
pentagon, skew symmetry and hexagon relations, and vanishing when a strand is emptied. -/
structure IsCocycle (ψ : ChordAlgebra R (Fin 3)) : Prop where
  /-- The linearised pentagon relation. -/
  pentagon : pull R (![none, some 0, some 1, some 2] : Fin 4 → Option (Fin 3)) ψ
      - pull R (![some 0, some 0, some 1, some 2] : Fin 4 → Option (Fin 3)) ψ
      + pull R (![some 0, some 1, some 1, some 2] : Fin 4 → Option (Fin 3)) ψ
      - pull R (![some 0, some 1, some 2, some 2] : Fin 4 → Option (Fin 3)) ψ
      + pull R (![some 0, some 1, some 2, none] : Fin 4 → Option (Fin 3)) ψ = 0
  /-- The linearised skew symmetry. -/
  skew : ψ + pull R (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) ψ = 0
  /-- The linearised hexagon relation. -/
  hexagon : pull R (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) ψ + ψ =
      pull R (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) ψ
  /-- Emptying a strand gives zero. -/
  empty : ∀ i : Fin 3, pull R (fun a : Fin 3 => if a = i then none else some a) ψ = 0

/-- The linearised axioms are inherited by `adams R ψ - c • ψ`. -/
theorem IsCocycle.adams_sub {ψ : ChordAlgebra R (Fin 3)} (h : IsCocycle R ψ) (c : R) :
    IsCocycle R (adams R ψ - c • ψ) := by
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · have h1 := congrArg (adams R) h.pentagon
    have h2 := congrArg (fun y => c • y) h.pentagon
    simp only [map_add, map_sub, map_zero, smul_add, smul_sub, smul_zero] at h1 h2
    simp only [map_sub, map_smul, pull_adams]
    linear_combination (norm := abel) h1 - h2
  · have h1 := congrArg (adams R) h.skew
    have h2 := congrArg (fun y => c • y) h.skew
    simp only [map_add, map_zero, smul_add, smul_zero] at h1 h2
    simp only [map_sub, map_smul, pull_adams]
    linear_combination (norm := abel) h1 - h2
  · have h1 := congrArg (adams R) h.hexagon
    have h2 := congrArg (fun y => c • y) h.hexagon
    simp only [map_add, smul_add] at h1 h2
    simp only [map_sub, map_smul, pull_adams]
    linear_combination (norm := abel) h1 - h2
  · rw [map_sub, map_smul, pull_adams, h.empty i, map_zero, smul_zero, sub_zero]

/-- The homotopy keeps the number of chords. -/
theorem pairHomotopy_mem_degreePart {k : ℕ} {ψ : ChordAlgebra R (Fin 3)}
    (hψ : ψ ∈ degreePart R (Fin 3) k) : pairHomotopy R ψ ∈ degreePart R (Fin 2 × Fin 2) k := by
  unfold pairHomotopy
  exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.neg_mem _ (pull_mem_degreePart R _ k ψ hψ)) (pull_mem_degreePart R _ k ψ hψ))
    (pull_mem_degreePart R _ k ψ hψ)) (pull_mem_degreePart R _ k ψ hψ))
    (pull_mem_degreePart R _ k ψ hψ)

/-- For an element `ψ` satisfying the linearised axioms, `adams R ψ - 2 • ψ` is the coboundary
of the merged homotopy. -/
theorem IsCocycle.adams_sub_two_smul {ψ : ChordAlgebra R (Fin 3)} (h : IsCocycle R ψ) :
    adams R ψ - (2 : R) • ψ = coboundary R (merge R (Fin 2) (pairHomotopy R ψ)) := by
  have key := congrArg (merge R (Fin 3))
    (pull_fst_sub_pull_layerMap R ψ h.pentagon h.skew h.hexagon)
  rw [map_sub, map_sub, merge_pull_layerMap, merge_pull_layerMap, ← adams_apply, map_sub,
    map_add, map_sub, ← pull_merge, ← pull_merge, ← pull_merge, ← pull_merge,
    ← coboundary_apply] at key
  rw [← key, two_smul]
  abel

/-- Cabling along a map of strands under which no strand has a copy kills the combinations of
diagrams with at least one chord. -/
theorem pull_eq_zero_of_forall_eq_none {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]
    {f : κ → Option ι} (hf : ∀ a, f a = none) {k : ℕ} (hk : 1 ≤ k) {x : ChordAlgebra R ι}
    (hx : x ∈ degreePart R ι k) : pull R f x = 0 := by
  unfold degreePart at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    have hne : D.chords.Nonempty := by
      rw [← Finset.card_pos]
      exact lt_of_lt_of_le hk (le_of_eq (hD : D.degree = k).symm)
    obtain ⟨c, hc⟩ := hne
    induction c using Sym2.ind with
    | _ u v =>
      have hu : (u.1, u.2) ∈ Raw.points D.chords :=
        Raw.mem_points.mpr ⟨_, hc, Sym2.mem_mk_left u v⟩
      have hcount : D.count u.1 ≠ 0 := Nat.ne_of_gt
        (lt_of_le_of_lt (Nat.zero_le _) ((D.mem_points_iff u.1 u.2).mp hu))
      have hj : ∀ a, f a ≠ some u.1 := fun a h => by
        rw [hf a] at h
        exact Option.some_ne_none _ h.symm
      rw [pull_of, lifts_eq_zero_of_count_ne_zero hj hcount]
      rfl
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

/-- The coboundary of the image of `g` under the exchange of the two strands is minus the image
of the coboundary of `g` under the exchange of the first and the third strand. -/
theorem coboundary_pull_swap (g : ChordAlgebra R (Fin 2)) :
    coboundary R (pull R (![some 1, some 0] : Fin 2 → Option (Fin 2)) g) +
      pull R (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) (coboundary R g) = 0 := by
  have h₁ : (fun c : Fin 3 => ((![none, some 0, some 1] : Fin 3 → Option (Fin 2)) c).bind
      (![some 1, some 0] : Fin 2 → Option (Fin 2))) = ![none, some 1, some 0] :=
    funext (by decide)
  have h₂ : (fun c : Fin 3 => ((![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) c).bind
      (![some 1, some 0] : Fin 2 → Option (Fin 2))) = ![some 1, some 1, some 0] :=
    funext (by decide)
  have h₃ : (fun c : Fin 3 => ((![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) c).bind
      (![some 1, some 0] : Fin 2 → Option (Fin 2))) = ![some 1, some 0, some 0] :=
    funext (by decide)
  have h₄ : (fun c : Fin 3 => ((![some 0, some 1, none] : Fin 3 → Option (Fin 2)) c).bind
      (![some 1, some 0] : Fin 2 → Option (Fin 2))) = ![some 1, some 0, none] :=
    funext (by decide)
  have h₅ : (fun c : Fin 3 => ((![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) c).bind
      (![none, some 0, some 1] : Fin 3 → Option (Fin 2))) = ![some 1, some 0, none] :=
    funext (by decide)
  have h₆ : (fun c : Fin 3 => ((![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) c).bind
      (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2))) = ![some 1, some 0, some 0] :=
    funext (by decide)
  have h₇ : (fun c : Fin 3 => ((![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) c).bind
      (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))) = ![some 1, some 1, some 0] :=
    funext (by decide)
  have h₈ : (fun c : Fin 3 => ((![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) c).bind
      (![some 0, some 1, none] : Fin 3 → Option (Fin 2))) = ![none, some 1, some 0] :=
    funext (by decide)
  rw [coboundary_apply, coboundary_apply, map_sub, map_add, map_sub, pull_pull, pull_pull,
    pull_pull, pull_pull, pull_pull, pull_pull, pull_pull, pull_pull, h₁, h₂, h₃, h₄, h₅, h₆, h₇,
    h₈]
  abel

section Rat

variable [Algebra ℚ R]

/-- An element with `k` chords on three strands that satisfies the linearised axioms and needs
at most `r` layers is a coboundary. -/
theorem exists_coboundary_of_weightLE {k : ℕ} (r : ℕ) :
    ∀ ψ ∈ degreePart R (Fin 3) k, IsCocycle R ψ → WeightLE R ψ r →
      ∃ g ∈ degreePart R (Fin 2) k, coboundary R g = ψ := by
  have base : ∀ ψ ∈ degreePart R (Fin 3) k, IsCocycle R ψ → WeightLE R ψ 2 →
      ∃ g ∈ degreePart R (Fin 2) k, coboundary R g = ψ := by
    intro ψ _ hc hw
    have h0 : ψ = 0 := eq_zero_of_fullPart_eq_zero R ψ hc.empty (hw 3 (by norm_num))
    exact ⟨0, Submodule.zero_mem _, by rw [map_zero, h0]⟩
  induction r with
  | zero => exact fun ψ hψ hc hw => base ψ hψ hc fun m hm => hw m (by omega)
  | succ r ih =>
    intro ψ hψ hc hw
    by_cases hr : r + 1 ≤ 2
    · exact base ψ hψ hc fun m hm => hw m (by omega)
    · obtain ⟨g₁, hg₁, e₁⟩ := ih (adams R ψ - (2 : R) ^ (r + 1) • ψ)
        (Submodule.sub_mem _ (adams_mem_degreePart R k ψ hψ) (Submodule.smul_mem _ _ hψ))
        (hc.adams_sub R _) hw.adams_sub
      have e₂ := hc.adams_sub_two_smul R
      have hq : ((2 : ℚ) ^ (r + 1) - 2) ≠ 0 := by
        have h4 : (2 : ℚ) ^ 2 ≤ 2 ^ (r + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        intro h
        norm_num at h4
        linarith
      refine ⟨algebraMap ℚ R ((2 : ℚ) ^ (r + 1) - 2)⁻¹ •
          (merge R (Fin 2) (pairHomotopy R ψ) - g₁), Submodule.smul_mem _ _
          (Submodule.sub_mem _ (merge_mem_degreePart R (Fin 2) k _
            (pairHomotopy_mem_degreePart R hψ)) hg₁), ?_⟩
      have e₃ : coboundary R (merge R (Fin 2) (pairHomotopy R ψ) - g₁) =
          algebraMap ℚ R ((2 : ℚ) ^ (r + 1) - 2) • ψ := by
        rw [map_sub, ← e₂, e₁, map_sub, map_pow, map_ofNat, sub_smul]
        abel
      rw [map_smul, e₃, smul_smul, ← map_mul, inv_mul_cancel₀ hq, map_one, one_smul]

/-- A combination `ψ` of diagrams with `k ≥ 1` chords on three strands that satisfies the
linearised pentagon relation, vanishes when a strand is deleted, and satisfies the linearised
skew symmetry and hexagon relations, is `1 ⊗ f - Δ₁ f + Δ₂ f - f ⊗ 1` for a symmetric combination
`f` of diagrams with `k` chords on two strands that vanishes when a strand is deleted. -/
theorem exists_symmetric_coboundary {k : ℕ} (hk : 1 ≤ k) (ψ : ChordAlgebra R (Fin 3))
    (hψ : ψ ∈ degreePart R (Fin 3) k)
    (hcocycle : pull R (Fin.insertNth (0 : Fin 4) none (fun a => some a)) ψ
        - pull R (fun a => some ((0 : Fin 3).predAbove a)) ψ
        + pull R (fun a => some ((1 : Fin 3).predAbove a)) ψ
        - pull R (fun a => some ((2 : Fin 3).predAbove a)) ψ
        + pull R (Fin.insertNth (3 : Fin 4) none (fun a => some a)) ψ = 0)
    (hdel : ∀ i : Fin 3, pull R (fun a => some (i.succAbove a)) ψ = 0)
    (hskew : ψ + pull R (fun a => some ((Equiv.swap (0 : Fin 3) 2).symm a)) ψ = 0)
    (hhex : pull R (fun a => some ((finRotate 3).symm a)) ψ + ψ =
      pull R (fun a => some ((Equiv.swap (0 : Fin 3) 1).symm a)) ψ) :
    ∃ f ∈ degreePart R (Fin 2) k,
      pull R (fun a => some ((Equiv.swap (0 : Fin 2) 1).symm a)) f = f ∧
      (∀ i : Fin 2, pull R (fun a => some (i.succAbove a)) f = 0) ∧
      pull R (Fin.insertNth (0 : Fin 3) none (fun a => some a)) f
        - pull R (fun a => some ((0 : Fin 2).predAbove a)) f
        + pull R (fun a => some ((1 : Fin 2).predAbove a)) f
        - pull R (Fin.insertNth (2 : Fin 3) none (fun a => some a)) f = ψ := by
  -- the hypotheses in table form
  have m₁ : (Fin.insertNth (0 : Fin 4) none (fun a => some a) : Fin 4 → Option (Fin 3)) =
      ![none, some 0, some 1, some 2] := funext (by decide)
  have m₂ : (fun a : Fin 4 => some ((0 : Fin 3).predAbove a)) =
      ![some 0, some 0, some 1, some 2] := funext (by decide)
  have m₃ : (fun a : Fin 4 => some ((1 : Fin 3).predAbove a)) =
      ![some 0, some 1, some 1, some 2] := funext (by decide)
  have m₄ : (fun a : Fin 4 => some ((2 : Fin 3).predAbove a)) =
      ![some 0, some 1, some 2, some 2] := funext (by decide)
  have m₅ : (Fin.insertNth (3 : Fin 4) none (fun a => some a) : Fin 4 → Option (Fin 3)) =
      ![some 0, some 1, some 2, none] := funext (by decide)
  have m₆ : (fun a : Fin 3 => some ((Equiv.swap (0 : Fin 3) 2).symm a)) =
      ![some 2, some 1, some 0] := funext (by decide)
  have m₇ : (fun a : Fin 3 => some ((finRotate 3).symm a)) = ![some 2, some 0, some 1] :=
    funext (by decide)
  have m₈ : (fun a : Fin 3 => some ((Equiv.swap (0 : Fin 3) 1).symm a)) =
      ![some 1, some 0, some 2] := funext (by decide)
  have m₉ : ∀ i : Fin 3, (fun a : Fin 3 => if a = i then none else some a) =
      fun a => (Fin.insertNth (α := fun _ => Option (Fin 2)) i none (fun b => some b) a).bind
        (fun b => some (i.succAbove b)) := by
    intro i
    funext a
    revert i a
    decide
  rw [m₁, m₂, m₃, m₄, m₅] at hcocycle
  rw [m₆] at hskew
  rw [m₇, m₈] at hhex
  have hc : IsCocycle R ψ := ⟨hcocycle, hskew, hhex, fun i => by
    rw [m₉ i, ← pull_pull, hdel i, map_zero]⟩
  obtain ⟨g, hg, hgψ⟩ := exists_coboundary_of_weightLE R (2 * k) ψ hψ hc
    (weightLE_of_mem_degreePart R hψ)
  -- symmetrise
  have hsw : pull R (![some 1, some 0] : Fin 2 → Option (Fin 2))
      (pull R (![some 1, some 0] : Fin 2 → Option (Fin 2)) g) = g := by
    have h : (fun c : Fin 2 => ((![some 1, some 0] : Fin 2 → Option (Fin 2)) c).bind
        (![some 1, some 0] : Fin 2 → Option (Fin 2))) = some := funext (by decide)
    rw [pull_pull, h, pull_some]
    rfl
  have hcob : coboundary R (pull R (![some 1, some 0] : Fin 2 → Option (Fin 2)) g) = ψ := by
    have h := coboundary_pull_swap R g
    rw [hgψ] at h
    exact (eq_neg_of_add_eq_zero_left h).trans (eq_neg_of_add_eq_zero_left hskew).symm
  set f : ChordAlgebra R (Fin 2) := algebraMap ℚ R 2⁻¹ •
    (g + pull R (![some 1, some 0] : Fin 2 → Option (Fin 2)) g) with hf
  have hfdeg : f ∈ degreePart R (Fin 2) k :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ hg (pull_mem_degreePart R _ k g hg))
  have hfsym : pull R (![some 1, some 0] : Fin 2 → Option (Fin 2)) f = f := by
    rw [hf, map_smul, map_add, hsw, add_comm]
  have hfψ : coboundary R f = ψ := by
    rw [hf, map_smul, map_add, hgψ, hcob, ← two_smul R ψ, smul_smul]
    have h2 : algebraMap ℚ R 2⁻¹ * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
    rw [h2, one_smul]
  have n₁ : (fun a : Fin 2 => some ((Equiv.swap (0 : Fin 2) 1).symm a)) = ![some 1, some 0] :=
    funext (by decide)
  have n₂ : (Fin.insertNth (0 : Fin 3) none (fun a => some a) : Fin 3 → Option (Fin 2)) =
      ![none, some 0, some 1] := funext (by decide)
  have n₃ : (fun a : Fin 3 => some ((0 : Fin 2).predAbove a)) = ![some 0, some 0, some 1] :=
    funext (by decide)
  have n₄ : (fun a : Fin 3 => some ((1 : Fin 2).predAbove a)) = ![some 0, some 1, some 1] :=
    funext (by decide)
  have n₅ : (Fin.insertNth (2 : Fin 3) none (fun a => some a) : Fin 3 → Option (Fin 2)) =
      ![some 0, some 1, none] := funext (by decide)
  have hzero : pull R (fun a : Fin 1 => some ((0 : Fin 2).succAbove a)) f = 0 := by
    have e := congrArg (pull R (fun a : Fin 2 => some ((0 : Fin 3).succAbove a))) hfψ
    have k₁ : (fun c : Fin 2 => (some ((0 : Fin 3).succAbove c)).bind
        (![none, some 0, some 1] : Fin 3 → Option (Fin 2))) = some := funext (by decide)
    have k₂ : (fun c : Fin 2 => (some ((0 : Fin 3).succAbove c)).bind
        (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2))) = some := funext (by decide)
    have k₃ : (fun c : Fin 2 => (some ((0 : Fin 3).succAbove c)).bind
        (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))) = ![some 1, some 1] :=
      funext (by decide)
    have k₄ : (fun c : Fin 2 => (some ((0 : Fin 3).succAbove c)).bind
        (![some 0, some 1, none] : Fin 3 → Option (Fin 2))) = ![some 1, none] :=
      funext (by decide)
    rw [coboundary_apply, map_sub, map_add, map_sub, pull_pull, pull_pull, pull_pull, pull_pull,
      k₁, k₂, k₃, k₄, hdel 0, sub_self, zero_add, sub_eq_zero] at e
    have e' := congrArg (pull R (fun a : Fin 1 => some ((0 : Fin 2).succAbove a))) e
    have k₅ : (fun c : Fin 1 => (some ((0 : Fin 2).succAbove c)).bind
        (![some 1, some 1] : Fin 2 → Option (Fin 2))) =
        fun a : Fin 1 => some ((0 : Fin 2).succAbove a) := funext (by decide)
    rw [pull_pull, pull_pull, k₅] at e'
    rw [e']
    exact pull_eq_zero_of_forall_eq_none R (by decide) hk hfdeg
  refine ⟨f, hfdeg, by rw [n₁]; exact hfsym, fun i => ?_, by
    rw [n₂, n₃, n₄, n₅, ← coboundary_apply]; exact hfψ⟩
  have hone : pull R (fun a : Fin 1 => some ((1 : Fin 2).succAbove a)) f = 0 := by
    have k₆ : (fun c : Fin 1 => (some ((0 : Fin 2).succAbove c)).bind
        (![some 1, some 0] : Fin 2 → Option (Fin 2))) =
        fun a : Fin 1 => some ((1 : Fin 2).succAbove a) := funext (by decide)
    have e := congrArg (pull R (fun a : Fin 1 => some ((0 : Fin 2).succAbove a))) hfsym
    rw [pull_pull, k₆] at e
    rw [e]
    exact hzero
  revert i
  rw [Fin.forall_fin_two]
  exact ⟨hzero, hone⟩

end Rat

end ChordAlgebra

end StrandChord


end


end

section

/-
Any two associators are related by a symmetric twist: induction on the degree.
-/

/-!
# Any two associators are related by a symmetric twist

Congruences modulo the terms of high degree in a graded completion may be multiplied, and the
first term of the difference of two products of elements with term of degree `0` equal to `1`
is the sum of the first terms of the differences of the factors.  Applied to the axioms of two
associators that agree below degree `k`, this shows that the term of degree `k` of their
difference satisfies the linearised pentagon, deletion, skew symmetry and hexagon relations.  It
is then a coboundary, and twisting by a correction of degree `k` makes the associators agree
below degree `k + 1`.  The corrections multiply up to an invertible symmetric element of the
completed algebra on two strands, which twists the first associator into the second.

The induction only uses the axioms of the second associator below the degree reached, so it is
carried out for an element that satisfies the axioms below a degree `n`
(`IsAssociatorBelow`): such an element agrees below degree `n` with a twist of any associator.
-/

namespace GradedCompletion

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- The elements with terms in degrees `≥ n` absorb products on the right. -/
theorem mul_mem_degreeGE_of_mem_left {n : ℕ} {x : GradedCompletion 𝒜} (hx : x ∈ degreeGE 𝒜 n)
    (y : GradedCompletion 𝒜) : x * y ∈ degreeGE 𝒜 n := by
  have hy : y ∈ degreeGE 𝒜 0 := by
    rw [degreeGE_zero]
    exact Submodule.mem_top
  have h := mul_mem_degreeGE hx hy
  rwa [add_zero] at h

/-- The elements with terms in degrees `≥ n` absorb products on the left. -/
theorem mul_mem_degreeGE_of_mem_right {n : ℕ} (x : GradedCompletion 𝒜) {y : GradedCompletion 𝒜}
    (hy : y ∈ degreeGE 𝒜 n) : x * y ∈ degreeGE 𝒜 n := by
  have hx : x ∈ degreeGE 𝒜 0 := by
    rw [degreeGE_zero]
    exact Submodule.mem_top
  have h := mul_mem_degreeGE hx hy
  rwa [zero_add] at h

/-- The term of degree `n` of a product whose first factor has terms in degrees `≥ n` only. -/
theorem component_mul_of_mem_degreeGE_left {n : ℕ} {x : GradedCompletion 𝒜}
    (hx : x ∈ degreeGE 𝒜 n) (y : GradedCompletion 𝒜) :
    component 𝒜 n (x * y) = component 𝒜 n x * component 𝒜 0 y := by
  rw [component_mul, Finset.sum_eq_single (n, 0)]
  · intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    have hlt : p.1 < n := by
      rcases Nat.lt_or_ge p.1 n with h | h
      · exact h
      · exact absurd (Prod.ext (by simp only; omega) (by simp only; omega)) hne
    rw [mem_degreeGE.mp hx _ hlt, zero_mul]
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (add_zero n)) h

/-- The term of degree `n` of a product whose second factor has terms in degrees `≥ n` only. -/
theorem component_mul_of_mem_degreeGE_right {n : ℕ} (x : GradedCompletion 𝒜)
    {y : GradedCompletion 𝒜} (hy : y ∈ degreeGE 𝒜 n) :
    component 𝒜 n (x * y) = component 𝒜 0 x * component 𝒜 n y := by
  rw [component_mul, Finset.sum_eq_single (0, n)]
  · intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    have hlt : p.2 < n := by
      rcases Nat.lt_or_ge p.2 n with h | h
      · exact h
      · exact absurd (Prod.ext (by simp only; omega) (by simp only; omega)) hne
    rw [mem_degreeGE.mp hy _ hlt, mul_zero]
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) h

/-- Two elements that agree modulo terms of degrees `≥ n + 1` have the same term of
degree `n`. -/
theorem component_eq_of_sub_mem_degreeGE {n d : ℕ} {x y : GradedCompletion 𝒜}
    (h : x - y ∈ degreeGE 𝒜 n) (hd : d < n) : component 𝒜 d x = component 𝒜 d y := by
  have := mem_degreeGE.mp h d hd
  rwa [map_sub, sub_eq_zero] at this

/-- If the terms of degree `n` of `a - b` and of `a' - b'` vanish, then `a' - a` and `b' - b`
have the same term of degree `n`. -/
theorem component_sub_eq_component_sub {n : ℕ} {a a' b b' : GradedCompletion 𝒜}
    (h : component 𝒜 n (a - b) = 0) (h' : component 𝒜 n (a' - b') = 0) :
    component 𝒜 n (a' - a) = component 𝒜 n (b' - b) := by
  rw [map_sub, sub_eq_zero] at h h'
  rw [map_sub, map_sub, h, h']

/-- Congruences modulo the terms of degrees `≥ n` may be multiplied. -/
theorem mul_sub_mul_mem_degreeGE_of_sub_mem {n : ℕ} {x x' y y' : GradedCompletion 𝒜}
    (hx : x' - x ∈ degreeGE 𝒜 n) (hy : y' - y ∈ degreeGE 𝒜 n) :
    x' * y' - x * y ∈ degreeGE 𝒜 n := by
  have e : x' * y' - x * y = (x' - x) * y' + x * (y' - y) := by
    rw [sub_mul, mul_sub]
    abel
  rw [e]
  exact Submodule.add_mem _ (mul_mem_degreeGE_of_mem_left hx y')
    (mul_mem_degreeGE_of_mem_right x hy)

/-- The first term of the difference of two products whose factors agree modulo the terms of
degrees `≥ n`, when the terms of degree `0` concerned are `1`: it is the sum of the first terms
of the differences of the factors. -/
theorem component_mul_sub_mul_of_sub_mem {n : ℕ} {x x' y y' : GradedCompletion 𝒜}
    (hx : x' - x ∈ degreeGE 𝒜 n) (hy : y' - y ∈ degreeGE 𝒜 n)
    (hx0 : component 𝒜 0 x = 1) (hy0 : component 𝒜 0 y' = 1) :
    component 𝒜 n (x' * y' - x * y) = component 𝒜 n (x' - x) + component 𝒜 n (y' - y) := by
  have e : x' * y' - x * y = (x' - x) * y' + x * (y' - y) := by
    rw [sub_mul, mul_sub]
    abel
  rw [e, map_add, component_mul_of_mem_degreeGE_left hx, component_mul_of_mem_degreeGE_right x hy,
    hx0, hy0, mul_one, one_mul]

/-- The inverses of two invertible elements that agree modulo the terms of degrees `≥ n` agree
modulo the terms of degrees `≥ n`. -/
theorem inv_sub_inv_mem_degreeGE {n : ℕ} {u v : (GradedCompletion 𝒜)ˣ}
    (h : u.val - v.val ∈ degreeGE 𝒜 n) : u⁻¹.val - v⁻¹.val ∈ degreeGE 𝒜 n := by
  have e : u⁻¹.val - v⁻¹.val = -(u⁻¹.val * (u.val - v.val) * v⁻¹.val) := by
    rw [mul_sub, sub_mul, Units.inv_mul, one_mul, mul_assoc, Units.mul_inv, mul_one, neg_sub]
  rw [e]
  exact Submodule.neg_mem _
    (mul_mem_degreeGE_of_mem_left (mul_mem_degreeGE_of_mem_right _ h) _)

/-- The term of degree `0` of the inverse of an invertible element with term of degree `0`
equal to `1` is `1`. -/
theorem component_zero_inv {u : (GradedCompletion 𝒜)ˣ} (h : component 𝒜 0 u.val = 1) :
    component 𝒜 0 u⁻¹.val = 1 := by
  have h1 := congrArg (component 𝒜 0) u.mul_inv
  rwa [component_zero_mul, h, one_mul, component_zero_one] at h1

/-- The first term of the difference of two products of three factors that agree modulo the
terms of degrees `≥ n`, when the terms of degree `0` concerned are `1`: it is the sum of the
first terms of the differences of the factors. -/
theorem component_mul_mul_sub_mul_mul_of_sub_mem {n : ℕ} {x x' y y' z z' : GradedCompletion 𝒜}
    (hx : x' - x ∈ degreeGE 𝒜 n) (hy : y' - y ∈ degreeGE 𝒜 n) (hz : z' - z ∈ degreeGE 𝒜 n)
    (hx0 : component 𝒜 0 x = 1) (hy0 : component 𝒜 0 y = 1) (hy0' : component 𝒜 0 y' = 1)
    (hz0 : component 𝒜 0 z' = 1) :
    component 𝒜 n (x' * y' * z' - x * y * z) =
      component 𝒜 n (x' - x) + component 𝒜 n (y' - y) + component 𝒜 n (z' - z) := by
  rw [component_mul_sub_mul_of_sub_mem (mul_sub_mul_mem_degreeGE_of_sub_mem hx hy) hz
    (by rw [component_zero_mul, hx0, hy0, one_mul]) hz0,
    component_mul_sub_mul_of_sub_mem hx hy hx0 hy0']

/-- A sequence whose consecutive elements `x n`, `x (n + 1)` agree below degree `n + 1` has a
limit: an element that agrees with `x n` below degree `n + 1` for every `n`. -/
theorem exists_forall_sub_mem_degreeGE (x : ℕ → GradedCompletion 𝒜)
    (h : ∀ n, x (n + 1) - x n ∈ degreeGE 𝒜 (n + 1)) :
    ∃ L : GradedCompletion 𝒜, ∀ n, L - x n ∈ degreeGE 𝒜 (n + 1) := by
  refine ⟨mk 𝒜 (fun d => ⟨component 𝒜 d (x d), component_mem d (x d)⟩), fun n => ?_⟩
  rw [mem_degreeGE]
  intro d hd
  rw [map_sub, component_mk, sub_eq_zero]
  have key : ∀ m, d ≤ m → component 𝒜 d (x m) = component 𝒜 d (x d) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [← ih]
      exact component_eq_of_sub_mem_degreeGE (h m) (Nat.lt_succ_of_le hm)
  exact (key n (Nat.lt_succ_iff.mp hd)).symm

/-- Two elements that agree below every degree are equal. -/
theorem eq_of_forall_sub_mem_degreeGE_succ {x y : GradedCompletion 𝒜}
    (h : ∀ n, x - y ∈ degreeGE 𝒜 (n + 1)) : x = y := by
  ext d
  exact component_eq_of_sub_mem_degreeGE (h d) (Nat.lt_succ_self d)

end GradedCompletion

namespace StrandChord

namespace CompletedChordAlgebra

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- A cabling map sends an element with terms in degrees `≥ n` to such an element. -/
theorem pull_mem_degreeGE [Fintype κ] (f : κ → Option ι) {n : ℕ} {x : CompletedChordAlgebra R ι}
    (hx : x ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R ι) n) :
    pull R f x ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R κ) n := by
  rw [GradedCompletion.mem_degreeGE] at hx ⊢
  intro d hd
  rw [component_pull, hx d hd, map_zero]

/-- The images under a cabling map of two elements that agree modulo the terms of degrees `≥ n`
agree modulo the terms of degrees `≥ n`. -/
theorem pull_sub_pull_mem_degreeGE [Fintype κ] (f : κ → Option ι) {n : ℕ}
    {x x' : CompletedChordAlgebra R ι}
    (h : x' - x ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R ι) n) :
    pull R f x' - pull R f x ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R κ) n := by
  rw [← map_sub]
  exact pull_mem_degreeGE R f h

/-- The terms of the difference of the images of two elements under a cabling map. -/
theorem component_pull_sub_pull [Fintype κ] (f : κ → Option ι) (n : ℕ)
    (x x' : CompletedChordAlgebra R ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R κ) n (pull R f x' - pull R f x) =
      ChordAlgebra.pull R f
        (GradedCompletion.component (ChordAlgebra.degreePart R ι) n (x' - x)) := by
  rw [← map_sub, component_pull]

/-- A cabling map sends an element with term of degree `0` equal to `1` to such an element. -/
theorem component_zero_pull_eq_one [Fintype κ] (f : κ → Option ι)
    {x : CompletedChordAlgebra R ι}
    (hx : GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 x = 1) :
    GradedCompletion.component (ChordAlgebra.degreePart R κ) 0 (pull R f x) = 1 := by
  rw [component_pull, hx, map_one]

/-- A cabling map sends a homogeneous element of the completed algebra to the homogeneous
element given by the image of its only term. -/
theorem pull_ofHomogeneous [Fintype κ] (f : κ → Option ι) (d : ℕ)
    (a : ChordAlgebra.degreePart R ι d)
    (b : ChordAlgebra.degreePart R κ d) (h : ChordAlgebra.pull R f (a : ChordAlgebra R ι) = b) :
    pull R f (GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart R ι) d a) =
      GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart R κ) d b := by
  apply GradedCompletion.ext
  intro e
  rw [component_pull, GradedCompletion.component_ofHomogeneous,
    GradedCompletion.component_ofHomogeneous]
  split_ifs
  · exact h
  · exact map_zero _

/-- An element whose image under a cabling map has the unit as its term of degree `0` has the
unit as its term of degree `0`. -/
theorem component_zero_eq_one_of_component_zero_pull [Fintype κ] (f : κ → Option ι)
    {x : CompletedChordAlgebra R ι}
    (h : GradedCompletion.component (ChordAlgebra.degreePart R κ) 0 (pull R f x) = 1) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 x = 1 := by
  rw [component_pull] at h
  have hmem := GradedCompletion.component_mem (𝒜 := ChordAlgebra.degreePart R ι) 0 x
  rw [ChordAlgebra.degreePart_zero, Submodule.mem_span_singleton] at hmem
  obtain ⟨r, hr⟩ := hmem
  rw [← hr, map_smul, map_one] at h
  have hr1 : r = 1 := ChordAlgebra.algebraMap_injective R κ (by
    rw [Algebra.algebraMap_eq_smul_one, h, map_one])
  rw [← hr, hr1, one_smul]

end CompletedChordAlgebra

open CompletedChordAlgebra

variable (R : Type*) [CommRing R]

/-- The twists of an element by two invertible elements that agree modulo the terms of degrees
`≥ n` agree modulo the terms of degrees `≥ n`. -/
theorem twist_sub_twist_mem_degreeGE {n : ℕ} {F G : (CompletedChordAlgebra R (Fin 2))ˣ}
    (h : F.val - G.val ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 2)) n)
    (Φ : CompletedChordAlgebra R (Fin 3)) :
    twist R F Φ - twist R G Φ ∈
      GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) n := by
  have hinv := GradedCompletion.inv_sub_inv_mem_degreeGE h
  have hΦ : Φ - Φ ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) n := by
    rw [sub_self]
    exact Submodule.zero_mem _
  unfold twist
  exact GradedCompletion.mul_sub_mul_mem_degreeGE_of_sub_mem
    (GradedCompletion.mul_sub_mul_mem_degreeGE_of_sub_mem
      (GradedCompletion.mul_sub_mul_mem_degreeGE_of_sub_mem
        (GradedCompletion.mul_sub_mul_mem_degreeGE_of_sub_mem
          (pull_sub_pull_mem_degreeGE R _ hinv) (pull_sub_pull_mem_degreeGE R _ hinv)) hΦ)
      (pull_sub_pull_mem_degreeGE R _ h)) (pull_sub_pull_mem_degreeGE R _ h)

variable [Algebra ℚ R]

/-- The term of degree `0` of an associator is `1`. -/
theorem IsAssociator.component_zero {Φ : CompletedChordAlgebra R (Fin 3)}
    (hΦ : IsAssociator R Φ) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1 :=
  component_zero_eq_one_of_pull_eq_one R _ hΦ.delete_zero

/-- An associator below degree `n`: an element of the completed algebra of chord diagrams on
three strands that satisfies each of the axioms of an associator up to terms of degree `≥ n`. -/
structure IsAssociatorBelow (n : ℕ) (Φ : CompletedChordAlgebra R (Fin 3)) : Prop where
  /-- Deleting the first strand gives `1` below degree `n`. -/
  delete_zero : delete R 0 Φ - 1 ∈
    GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 2)) n
  /-- Deleting the second strand gives `1` below degree `n`. -/
  delete_one : delete R 1 Φ - 1 ∈
    GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 2)) n
  /-- Deleting the third strand gives `1` below degree `n`. -/
  delete_two : delete R 2 Φ - 1 ∈
    GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 2)) n
  /-- `Φ * Φ^{321} = 1` below degree `n`. -/
  mul_permute : Φ * permute R (Equiv.swap 0 2) Φ - 1 ∈
    GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) n
  /-- `Φ^{321} * Φ = 1` below degree `n`. -/
  permute_mul : permute R (Equiv.swap 0 2) Φ * Φ - 1 ∈
    GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) n
  /-- The pentagon relation below degree `n`. -/
  pentagon : addStrand R 0 Φ * double R 1 Φ * addStrand R 3 Φ - double R 2 Φ * double R 0 Φ ∈
    GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 4)) n
  /-- The hexagon relation below degree `n`. -/
  hexagon : permute R (finRotate 3) Φ * double R 1 (rMatrix R (0 : Fin 2) 1).val * Φ -
    (rMatrix R (0 : Fin 3) 2).val * permute R (Equiv.swap 0 1) Φ *
      (rMatrix R (0 : Fin 3) 1).val ∈
    GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) n

/-- An associator is an associator below every degree. -/
theorem IsAssociator.isAssociatorBelow {Φ : CompletedChordAlgebra R (Fin 3)}
    (h : IsAssociator R Φ) (n : ℕ) : IsAssociatorBelow R n Φ where
  delete_zero := by
    rw [h.delete_zero, sub_self]
    exact Submodule.zero_mem _
  delete_one := by
    rw [h.delete_one, sub_self]
    exact Submodule.zero_mem _
  delete_two := by
    rw [h.delete_two, sub_self]
    exact Submodule.zero_mem _
  mul_permute := by
    rw [h.mul_permute, sub_self]
    exact Submodule.zero_mem _
  permute_mul := by
    rw [h.permute_mul, sub_self]
    exact Submodule.zero_mem _
  pentagon := by
    rw [h.pentagon, sub_self]
    exact Submodule.zero_mem _
  hexagon := by
    rw [h.hexagon, sub_self]
    exact Submodule.zero_mem _

/-- An associator below degree `n` is an associator below every smaller degree. -/
theorem IsAssociatorBelow.mono {Φ : CompletedChordAlgebra R (Fin 3)} {m n : ℕ}
    (h : IsAssociatorBelow R n Φ) (hmn : m ≤ n) : IsAssociatorBelow R m Φ where
  delete_zero := GradedCompletion.degreeGE_antitone _ hmn h.delete_zero
  delete_one := GradedCompletion.degreeGE_antitone _ hmn h.delete_one
  delete_two := GradedCompletion.degreeGE_antitone _ hmn h.delete_two
  mul_permute := GradedCompletion.degreeGE_antitone _ hmn h.mul_permute
  permute_mul := GradedCompletion.degreeGE_antitone _ hmn h.permute_mul
  pentagon := GradedCompletion.degreeGE_antitone _ hmn h.pentagon
  hexagon := GradedCompletion.degreeGE_antitone _ hmn h.hexagon

/-- The term of degree `0` of an associator below a positive degree is `1`. -/
theorem IsAssociatorBelow.component_zero {Φ : CompletedChordAlgebra R (Fin 3)} {n : ℕ}
    (h : IsAssociatorBelow R n Φ) (hn : 1 ≤ n) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1 := by
  have h1 := GradedCompletion.mem_degreeGE.mp h.delete_zero 0 hn
  rw [map_sub, GradedCompletion.component_zero_one, sub_eq_zero] at h1
  exact component_zero_eq_one_of_component_zero_pull R _ h1

/-- An element that agrees below degree `n` with an associator below degree `n` is an
associator below degree `n`. -/
theorem IsAssociatorBelow.congr {Φ Φ' : CompletedChordAlgebra R (Fin 3)} {n : ℕ}
    (hΦ : IsAssociatorBelow R n Φ)
    (h : Φ' - Φ ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) n) :
    IsAssociatorBelow R n Φ' := by
  have hp : ∀ {m : ℕ} (f : Fin m → Option (Fin 3)),
      pull R f Φ' - pull R f Φ ∈
        GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin m)) n :=
    fun f => pull_sub_pull_mem_degreeGE R f h
  have hself : ∀ x : CompletedChordAlgebra R (Fin 3),
      x - x ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) n := by
    intro x
    rw [sub_self]
    exact Submodule.zero_mem _
  have key : ∀ {m : ℕ} {a a' b b' : CompletedChordAlgebra R (Fin m)},
      a - b ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin m)) n →
      a' - a ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin m)) n →
      b' - b ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin m)) n →
      a' - b' ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin m)) n := by
    intro m a a' b b' h1 h2 h3
    have e : a' - b' = (a' - a) + (a - b) - (b' - b) := by abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.add_mem _ h2 h1) h3
  have hone : ∀ {m : ℕ}, (1 : CompletedChordAlgebra R (Fin m)) - 1 ∈
      GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin m)) n := by
    intro m
    rw [sub_self]
    exact Submodule.zero_mem _
  exact
    { delete_zero := key hΦ.delete_zero (hp _) hone
      delete_one := key hΦ.delete_one (hp _) hone
      delete_two := key hΦ.delete_two (hp _) hone
      mul_permute := key hΦ.mul_permute
        (GradedCompletion.mul_sub_mul_mem_degreeGE_of_sub_mem h (hp _)) hone
      permute_mul := key hΦ.permute_mul
        (GradedCompletion.mul_sub_mul_mem_degreeGE_of_sub_mem (hp _) h) hone
      pentagon := key hΦ.pentagon
        (GradedCompletion.mul_sub_mul_mem_degreeGE_of_sub_mem
          (GradedCompletion.mul_sub_mul_mem_degreeGE_of_sub_mem (hp _) (hp _)) (hp _))
        (GradedCompletion.mul_sub_mul_mem_degreeGE_of_sub_mem (hp _) (hp _))
      hexagon := key hΦ.hexagon
        (GradedCompletion.mul_sub_mul_mem_degreeGE_of_sub_mem
          (GradedCompletion.mul_sub_mul_mem_degreeGE_of_sub_mem (hp _) (hself _)) h)
        (GradedCompletion.mul_sub_mul_mem_degreeGE_of_sub_mem
          (GradedCompletion.mul_sub_mul_mem_degreeGE_of_sub_mem (hself _) (hp _)) (hself _)) }

/-- An element that is an associator below every degree is an associator. -/
theorem isAssociator_of_forall_isAssociatorBelow {Φ : CompletedChordAlgebra R (Fin 3)}
    (h : ∀ n, IsAssociatorBelow R n Φ) : IsAssociator R Φ where
  delete_zero :=
    GradedCompletion.eq_of_forall_sub_mem_degreeGE_succ fun n => (h (n + 1)).delete_zero
  delete_one :=
    GradedCompletion.eq_of_forall_sub_mem_degreeGE_succ fun n => (h (n + 1)).delete_one
  delete_two :=
    GradedCompletion.eq_of_forall_sub_mem_degreeGE_succ fun n => (h (n + 1)).delete_two
  mul_permute :=
    GradedCompletion.eq_of_forall_sub_mem_degreeGE_succ fun n => (h (n + 1)).mul_permute
  permute_mul :=
    GradedCompletion.eq_of_forall_sub_mem_degreeGE_succ fun n => (h (n + 1)).permute_mul
  pentagon :=
    GradedCompletion.eq_of_forall_sub_mem_degreeGE_succ fun n => (h (n + 1)).pentagon
  hexagon :=
    GradedCompletion.eq_of_forall_sub_mem_degreeGE_succ fun n => (h (n + 1)).hexagon

/-- The term of degree `k` of the difference of two associators below degree `k + 1` that agree
below degree `k` satisfies the linearised axioms. -/
theorem IsAssociatorBelow.linearised {Φ Φ' : CompletedChordAlgebra R (Fin 3)} {k : ℕ}
    (hΦ : IsAssociatorBelow R (k + 1) Φ) (hΦ' : IsAssociatorBelow R (k + 1) Φ')
    (h : Φ' - Φ ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) k)
    (ψ : ChordAlgebra R (Fin 3))
    (hψ : ψ = GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) k (Φ' - Φ)) :
    (ChordAlgebra.pull R (Fin.insertNth (0 : Fin 4) none (fun a => some a)) ψ
        - ChordAlgebra.pull R (fun a => some ((0 : Fin 3).predAbove a)) ψ
        + ChordAlgebra.pull R (fun a => some ((1 : Fin 3).predAbove a)) ψ
        - ChordAlgebra.pull R (fun a => some ((2 : Fin 3).predAbove a)) ψ
        + ChordAlgebra.pull R (Fin.insertNth (3 : Fin 4) none (fun a => some a)) ψ = 0) ∧
    (∀ i : Fin 3, ChordAlgebra.pull R (fun a => some (i.succAbove a)) ψ = 0) ∧
    (ψ + ChordAlgebra.pull R (fun a => some ((Equiv.swap (0 : Fin 3) 2).symm a)) ψ = 0) ∧
    (ChordAlgebra.pull R (fun a => some ((finRotate 3).symm a)) ψ + ψ =
      ChordAlgebra.pull R (fun a => some ((Equiv.swap (0 : Fin 3) 1).symm a)) ψ) := by
  have hk : k < k + 1 := Nat.lt_succ_self k
  have h0 := hΦ.component_zero R (Nat.succ_pos k)
  have h0' := hΦ'.component_zero R (Nat.succ_pos k)
  have hp : ∀ {m : ℕ} (f : Fin m → Option (Fin 3)),
      pull R f Φ' - pull R f Φ ∈
        GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin m)) k :=
    fun f => pull_sub_pull_mem_degreeGE R f h
  have hc : ∀ {m : ℕ} (f : Fin m → Option (Fin 3)),
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin m)) k
        (pull R f Φ' - pull R f Φ) = ChordAlgebra.pull R f ψ := by
    intro m f
    rw [component_pull_sub_pull, hψ]
  have hz : ∀ {m : ℕ} (f : Fin m → Option (Fin 3)),
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin m)) 0 (pull R f Φ) = 1 :=
    fun f => component_zero_pull_eq_one R f h0
  have hz' : ∀ {m : ℕ} (f : Fin m → Option (Fin 3)),
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin m)) 0 (pull R f Φ') = 1 :=
    fun f => component_zero_pull_eq_one R f h0'
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hP : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 4)) k
        (pull R (Fin.insertNth (0 : Fin 4) none (fun a => some a)) Φ *
        pull R (fun a => some ((1 : Fin 3).predAbove a)) Φ *
        pull R (Fin.insertNth (3 : Fin 4) none (fun a => some a)) Φ -
        pull R (fun a => some ((2 : Fin 3).predAbove a)) Φ *
        pull R (fun a => some ((0 : Fin 3).predAbove a)) Φ) = 0 :=
      GradedCompletion.mem_degreeGE.mp hΦ.pentagon k hk
    have hP' : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 4)) k
        (pull R (Fin.insertNth (0 : Fin 4) none (fun a => some a)) Φ' *
        pull R (fun a => some ((1 : Fin 3).predAbove a)) Φ' *
        pull R (Fin.insertNth (3 : Fin 4) none (fun a => some a)) Φ' -
        pull R (fun a => some ((2 : Fin 3).predAbove a)) Φ' *
        pull R (fun a => some ((0 : Fin 3).predAbove a)) Φ') = 0 :=
      GradedCompletion.mem_degreeGE.mp hΦ'.pentagon k hk
    have e := GradedCompletion.component_sub_eq_component_sub hP hP'
    rw [GradedCompletion.component_mul_mul_sub_mul_mul_of_sub_mem (hp _) (hp _) (hp _)
      (hz (Fin.insertNth (0 : Fin 4) none (fun a => some a)))
      (hz (fun a => some ((1 : Fin 3).predAbove a)))
      (hz' (fun a => some ((1 : Fin 3).predAbove a)))
      (hz' (Fin.insertNth (3 : Fin 4) none (fun a => some a))),
      GradedCompletion.component_mul_sub_mul_of_sub_mem (hp _) (hp _)
      (hz (fun a => some ((2 : Fin 3).predAbove a)))
      (hz' (fun a => some ((0 : Fin 3).predAbove a))), hc, hc, hc, hc, hc] at e
    rw [← sub_eq_zero] at e
    rw [← e]
    abel
  · have hdel : ∀ i : Fin 3, GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) k
        (delete R i Φ - 1) = 0 := by
      intro i
      fin_cases i
      exacts [GradedCompletion.mem_degreeGE.mp hΦ.delete_zero k hk,
        GradedCompletion.mem_degreeGE.mp hΦ.delete_one k hk,
        GradedCompletion.mem_degreeGE.mp hΦ.delete_two k hk]
    have hdel' : ∀ i : Fin 3, GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) k
        (delete R i Φ' - 1) = 0 := by
      intro i
      fin_cases i
      exacts [GradedCompletion.mem_degreeGE.mp hΦ'.delete_zero k hk,
        GradedCompletion.mem_degreeGE.mp hΦ'.delete_one k hk,
        GradedCompletion.mem_degreeGE.mp hΦ'.delete_two k hk]
    intro i
    have e1 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) k
        (pull R (fun a => some (i.succAbove a)) Φ - 1) = 0 := hdel i
    have e2 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) k
        (pull R (fun a => some (i.succAbove a)) Φ' - 1) = 0 := hdel' i
    have e := GradedCompletion.component_sub_eq_component_sub e1 e2
    rw [hc, sub_self, map_zero] at e
    exact e
  · have hS : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) k
        (Φ * pull R (fun a => some ((Equiv.swap (0 : Fin 3) 2).symm a)) Φ - 1) = 0 :=
      GradedCompletion.mem_degreeGE.mp hΦ.mul_permute k hk
    have hS' : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) k
        (Φ' * pull R (fun a => some ((Equiv.swap (0 : Fin 3) 2).symm a)) Φ' - 1) = 0 :=
      GradedCompletion.mem_degreeGE.mp hΦ'.mul_permute k hk
    have e := GradedCompletion.component_sub_eq_component_sub hS hS'
    rw [GradedCompletion.component_mul_sub_mul_of_sub_mem h (hp _) h0
      (hz' (fun a => some ((Equiv.swap (0 : Fin 3) 2).symm a))), hc, ← hψ, sub_self,
      map_zero] at e
    exact e
  · have hH : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) k
        (pull R (fun a => some ((finRotate 3).symm a)) Φ *
        double R 1 (rMatrix R (0 : Fin 2) 1).val * Φ -
        (rMatrix R (0 : Fin 3) 2).val *
          pull R (fun a => some ((Equiv.swap (0 : Fin 3) 1).symm a)) Φ *
        (rMatrix R (0 : Fin 3) 1).val) = 0 :=
      GradedCompletion.mem_degreeGE.mp hΦ.hexagon k hk
    have hH' : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) k
        (pull R (fun a => some ((finRotate 3).symm a)) Φ' *
        double R 1 (rMatrix R (0 : Fin 2) 1).val * Φ' -
        (rMatrix R (0 : Fin 3) 2).val *
          pull R (fun a => some ((Equiv.swap (0 : Fin 3) 1).symm a)) Φ' *
        (rMatrix R (0 : Fin 3) 1).val) = 0 :=
      GradedCompletion.mem_degreeGE.mp hΦ'.hexagon k hk
    have hR0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0
        (double R 1 (rMatrix R (0 : Fin 2) 1).val) = 1 :=
      component_zero_pull_eq_one R _ (component_zero_rMatrix R 0 1)
    have hself : ∀ x : CompletedChordAlgebra R (Fin 3),
        x - x ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) k := by
      intro x
      rw [sub_self]
      exact Submodule.zero_mem _
    have e := GradedCompletion.component_sub_eq_component_sub hH hH'
    rw [GradedCompletion.component_mul_mul_sub_mul_mul_of_sub_mem
      (hp (fun a => some ((finRotate 3).symm a)))
      (hself (double R 1 (rMatrix R (0 : Fin 2) 1).val)) h
      (hz _) hR0 hR0 h0',
      GradedCompletion.component_mul_mul_sub_mul_mul_of_sub_mem
      (hself (rMatrix R (0 : Fin 3) 2).val)
      (hp (fun a => some ((Equiv.swap (0 : Fin 3) 1).symm a)))
      (hself (rMatrix R (0 : Fin 3) 1).val)
      (component_zero_rMatrix R 0 2) (hz _) (hz' _) (component_zero_rMatrix R 0 1),
      hc, hc, ← hψ] at e
    simp only [sub_self, map_zero, add_zero, zero_add] at e
    exact e

/-- One step of the induction: an invertible symmetric element, equal to `1` after deleting a
strand, whose twist of the associator `Φ` agrees below degree `n + 1` with `Φ'`, an associator
below degree `n + 2`, can be corrected in degree `n + 1` so that the twist agrees with `Φ'`
below degree `n + 2`. -/
theorem exists_twist_succ {Φ Φ' : CompletedChordAlgebra R (Fin 3)}
    (hΦ : IsAssociator R Φ) (n : ℕ) (hΦ' : IsAssociatorBelow R (n + 1 + 1) Φ')
    (F : (CompletedChordAlgebra R (Fin 2))ˣ)
    (hsym : permute R (Equiv.swap 0 1) F.val = F.val) (hd0 : delete R 0 F.val = 1)
    (hd1 : delete R 1 F.val = 1)
    (hF : Φ' - twist R F Φ ∈
      GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) (n + 1)) :
    ∃ F' : (CompletedChordAlgebra R (Fin 2))ˣ,
      (permute R (Equiv.swap 0 1) F'.val = F'.val ∧ delete R 0 F'.val = 1 ∧
        delete R 1 F'.val = 1 ∧
        Φ' - twist R F' Φ ∈
          GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) (n + 1 + 1)) ∧
      F'.val - F.val ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 2)) (n + 1) := by
  have hΨ : IsAssociator R (twist R F Φ) :=
    isAssociator_twist R hΦ F hsym ⟨1, by rw [hd0, map_one]⟩ ⟨1, by rw [hd1, map_one]⟩
  obtain ⟨ha, hb, hc, hd⟩ :=
    (hΨ.isAssociatorBelow R (n + 1 + 1)).linearised R hΦ' hF _ rfl
  obtain ⟨f, hf, hfsym, hfdel, hfψ⟩ := ChordAlgebra.exists_symmetric_coboundary R
    (Nat.succ_le_succ (Nat.zero_le n)) _ (GradedCompletion.component_mem (n + 1) _) ha hb hc hd
  -- the correction
  set g : CompletedChordAlgebra R (Fin 2) :=
    GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart R (Fin 2)) (n + 1) ⟨f, hf⟩ with hg
  have hg_mem : g ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 2)) (n + 1) :=
    GradedCompletion.ofHomogeneous_mem_degreeGE _ _
  have hg_comp : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) (n + 1) g = f :=
    GradedCompletion.component_ofHomogeneous_self _ _
  have hg0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) 0 g = 0 :=
    GradedCompletion.mem_degreeGE.mp hg_mem 0 (Nat.succ_pos n)
  have hG0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) 0 (1 - g) = 1 := by
    rw [map_sub, hg0, GradedCompletion.component_zero_one, sub_zero]
  obtain ⟨G, hG⟩ := GradedCompletion.isUnit_of_component_zero_eq_one _ hG0
  have hGinv0 := GradedCompletion.component_zero_inv (u := G) (by rw [hG]; exact hG0)
  -- the correction and its inverse modulo terms of degree `≥ n + 2`
  have hG1 : G.val - 1 = -g := by rw [hG]; abel
  have hGi1 : G⁻¹.val - 1 = G⁻¹.val * g := by
    have : G⁻¹.val * (1 - g) = 1 := by rw [← hG]; exact G.inv_mul
    rw [mul_sub, mul_one] at this
    rw [← this]
    abel
  have hG_mem : G.val - 1 ∈
      GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 2)) (n + 1) := by
    rw [hG1]
    exact Submodule.neg_mem _ hg_mem
  have hG_comp : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) (n + 1)
      (G.val - 1) = -f := by
    rw [hG1, map_neg, hg_comp]
  have hGi_mem : G⁻¹.val - 1 ∈
      GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 2)) (n + 1) := by
    rw [hGi1]
    exact GradedCompletion.mul_mem_degreeGE_of_mem_right _ hg_mem
  have hGi_comp : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) (n + 1)
      (G⁻¹.val - 1) = f := by
    rw [hGi1, GradedCompletion.component_mul_of_mem_degreeGE_right _ hg_mem, hGinv0, one_mul,
      hg_comp]
  -- symmetry and deletions of the correction
  have hpullG : ∀ {m : ℕ} (p : Fin m → Option (Fin 2)) (c : ChordAlgebra R (Fin m))
      (hc : ChordAlgebra.pull R p f = c),
      pull R p G.val = 1 - GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart R (Fin m))
        (n + 1) ⟨c, hc ▸ ChordAlgebra.pull_mem_degreePart R p _ f hf⟩ := by
    intro m p c hc
    rw [hG, map_sub, map_one, hg]
    congr 1
    exact pull_ofHomogeneous R p (n + 1) _ _ hc
  have hGsym : permute R (Equiv.swap 0 1) G.val = G.val := by
    show pull R _ G.val = G.val
    rw [hpullG _ f hfsym, hG]
  have hGdel : ∀ i : Fin 2, delete R i G.val = 1 := by
    intro i
    show pull R _ G.val = 1
    rw [hpullG _ 0 (hfdel i)]
    have : (⟨0, (hfdel i) ▸ ChordAlgebra.pull_mem_degreePart R _ _ f hf⟩ :
        ChordAlgebra.degreePart R (Fin 1) (n + 1)) = 0 := rfl
    rw [this, map_zero, sub_zero]
  refine ⟨F * G, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Units.val_mul, map_mul, hsym, hGsym]
  · rw [Units.val_mul, map_mul, hd0, hGdel 0, one_mul]
  · rw [Units.val_mul, map_mul, hd1, hGdel 1, one_mul]
  · rw [twist_mul]
    have hGv0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) 0 G.val = 1 := by
      rw [hG]
      exact hG0
    have hΨ0 := hΨ.component_zero R
    have hAi : ∀ p : Fin 3 → Option (Fin 2), pull R p G⁻¹.val - 1 ∈
        GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) (n + 1) := by
      intro p
      have := pull_sub_pull_mem_degreeGE R p (x := 1) (x' := G⁻¹.val) hGi_mem
      rwa [map_one] at this
    have hAic : ∀ p : Fin 3 → Option (Fin 2),
        GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) (n + 1)
          (pull R p G⁻¹.val - 1) = ChordAlgebra.pull R p f := by
      intro p
      have := component_pull_sub_pull R p (n + 1) 1 G⁻¹.val
      rwa [map_one, hGi_comp] at this
    have hA : ∀ p : Fin 3 → Option (Fin 2), pull R p G.val - 1 ∈
        GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) (n + 1) := by
      intro p
      have := pull_sub_pull_mem_degreeGE R p (x := 1) (x' := G.val) hG_mem
      rwa [map_one] at this
    have hAc : ∀ p : Fin 3 → Option (Fin 2),
        GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) (n + 1)
          (pull R p G.val - 1) = -ChordAlgebra.pull R p f := by
      intro p
      have := component_pull_sub_pull R p (n + 1) 1 G.val
      rwa [map_one, hG_comp, map_neg] at this
    have hΨΨ : twist R F Φ - twist R F Φ ∈
        GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) (n + 1) := by
      rw [sub_self]
      exact Submodule.zero_mem _
    have h1 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0
        (1 : CompletedChordAlgebra R (Fin 3)) = 1 := GradedCompletion.component_zero_one
    have s1m := GradedCompletion.mul_sub_mul_mem_degreeGE_of_sub_mem
      (hAi (Fin.insertNth (0 : Fin 3) none (fun a => some a)))
      (hAi (fun a => some ((1 : Fin 2).predAbove a)))
    have s1c := GradedCompletion.component_mul_sub_mul_of_sub_mem
      (hAi (Fin.insertNth (0 : Fin 3) none (fun a => some a)))
      (hAi (fun a => some ((1 : Fin 2).predAbove a))) h1
      (component_zero_pull_eq_one R _ hGinv0)
    have s2m := GradedCompletion.mul_sub_mul_mem_degreeGE_of_sub_mem s1m hΨΨ
    have s2c := GradedCompletion.component_mul_sub_mul_of_sub_mem s1m hΨΨ
      (by rw [one_mul]; exact h1) hΨ0
    have s3m := GradedCompletion.mul_sub_mul_mem_degreeGE_of_sub_mem s2m
      (hA (fun a => some ((0 : Fin 2).predAbove a)))
    have s3c := GradedCompletion.component_mul_sub_mul_of_sub_mem s2m
      (hA (fun a => some ((0 : Fin 2).predAbove a)))
      (by rw [one_mul, one_mul]; exact hΨ0) (component_zero_pull_eq_one R _ hGv0)
    have s4m := GradedCompletion.mul_sub_mul_mem_degreeGE_of_sub_mem s3m
      (hA (Fin.insertNth (2 : Fin 3) none (fun a => some a)))
    have s4c := GradedCompletion.component_mul_sub_mul_of_sub_mem s3m
      (hA (Fin.insertNth (2 : Fin 3) none (fun a => some a)))
      (by rw [one_mul, one_mul, mul_one]; exact hΨ0) (component_zero_pull_eq_one R _ hGv0)
    rw [s3c, s2c, s1c, hAic, hAic, hAc, hAc, sub_self, map_zero, add_zero] at s4c
    simp only [one_mul, mul_one] at s4m s4c
    have hT : twist R G (twist R F Φ) =
        pull R (Fin.insertNth (0 : Fin 3) none (fun a => some a)) G⁻¹.val *
          pull R (fun a => some ((1 : Fin 2).predAbove a)) G⁻¹.val * twist R F Φ *
          pull R (fun a => some ((0 : Fin 2).predAbove a)) G.val *
          pull R (Fin.insertNth (2 : Fin 3) none (fun a => some a)) G.val := rfl
    rw [← hT] at s4m s4c
    have e : Φ' - twist R G (twist R F Φ) =
        (Φ' - twist R F Φ) - (twist R G (twist R F Φ) - twist R F Φ) := by abel
    rw [e]
    refine GradedCompletion.mem_degreeGE_succ (Submodule.sub_mem _ hF s4m) ?_
    rw [map_sub, s4c, ← hfψ]
    abel
  · rw [Units.val_mul]
    have : F.val * G.val - F.val = F.val * (G.val - 1) := by rw [mul_sub, mul_one]
    rw [this]
    exact GradedCompletion.mul_mem_degreeGE_of_mem_right _ hG_mem

/-- An associator below degree `n` agrees below degree `n` with the twist of any given
associator by an invertible symmetric element which becomes `1` when either strand is
deleted. -/
theorem exists_symmetric_twist_below {Φ Φ' : CompletedChordAlgebra R (Fin 3)}
    (hΦ : IsAssociator R Φ) (n : ℕ) (hΦ' : IsAssociatorBelow R n Φ') :
    ∃ F : (CompletedChordAlgebra R (Fin 2))ˣ,
      permute R (Equiv.swap 0 1) F.val = F.val ∧ delete R 0 F.val = 1 ∧ delete R 1 F.val = 1 ∧
        Φ' - twist R F Φ ∈
          GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) n := by
  induction n with
  | zero =>
    refine ⟨1, by rw [Units.val_one, map_one], by rw [Units.val_one, map_one],
      by rw [Units.val_one, map_one], ?_⟩
    rw [GradedCompletion.degreeGE_zero]
    exact Submodule.mem_top
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨1, by rw [Units.val_one, map_one], by rw [Units.val_one, map_one],
        by rw [Units.val_one, map_one], ?_⟩
      rw [twist_one, GradedCompletion.mem_degreeGE]
      intro d hd
      obtain rfl : d = 0 := by omega
      rw [map_sub, hΦ'.component_zero R le_rfl, hΦ.component_zero, sub_self]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨F, hsym, hd0, hd1, hF⟩ := ih (hΦ'.mono R (Nat.le_succ _))
      obtain ⟨F', ⟨h1, h2, h3, h4⟩, -⟩ := exists_twist_succ R hΦ m hΦ' F hsym hd0 hd1 hF
      exact ⟨F', h1, h2, h3, h4⟩

/-- Any two associators are related by the twist by an invertible symmetric element which
becomes `1` when either strand is deleted. -/
theorem exists_symmetric_twist {Φ Φ' : CompletedChordAlgebra R (Fin 3)}
    (hΦ : IsAssociator R Φ) (hΦ' : IsAssociator R Φ') :
    ∃ F : (CompletedChordAlgebra R (Fin 2))ˣ,
      permute R (Equiv.swap 0 1) F.val = F.val ∧ delete R 0 F.val = 1 ∧ delete R 1 F.val = 1 ∧
        Φ' = twist R F Φ := by
  have step := fun n => exists_twist_succ R hΦ n (hΦ'.isAssociatorBelow R (n + 1 + 1))
  choose! next hnext using step
  let F : ℕ → (CompletedChordAlgebra R (Fin 2))ˣ := fun n => Nat.rec 1 (fun n F => next n F) n
  have hF0 : F 0 = 1 := rfl
  have hFs : ∀ n, F (n + 1) = next n (F n) := fun n => rfl
  have hP : ∀ n, permute R (Equiv.swap 0 1) (F n).val = (F n).val ∧ delete R 0 (F n).val = 1 ∧
      delete R 1 (F n).val = 1 ∧ Φ' - twist R (F n) Φ ∈
        GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) (n + 1) := by
    intro n
    induction n with
    | zero =>
      rw [hF0]
      refine ⟨by rw [Units.val_one, map_one], by rw [Units.val_one, map_one],
        by rw [Units.val_one, map_one], ?_⟩
      rw [twist_one, GradedCompletion.mem_degreeGE]
      intro d hd
      obtain rfl : d = 0 := by omega
      rw [map_sub, hΦ'.component_zero, hΦ.component_zero, sub_self]
    | succ n ih =>
      rw [hFs]
      exact (hnext n (F n) ih.1 ih.2.1 ih.2.2.1 ih.2.2.2).1
  have hstep : ∀ n, (F (n + 1)).val - (F n).val ∈
      GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 2)) (n + 1) := by
    intro n
    rw [hFs]
    exact (hnext n (F n) (hP n).1 (hP n).2.1 (hP n).2.2.1 (hP n).2.2.2).2
  obtain ⟨L, hL⟩ := GradedCompletion.exists_forall_sub_mem_degreeGE (fun n => (F n).val) hstep
  have hL0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) 0 L = 1 := by
    rw [GradedCompletion.component_eq_of_sub_mem_degreeGE (hL 0) (Nat.succ_pos 0)]
    show GradedCompletion.component _ 0 (F 0).val = 1
    rw [hF0, Units.val_one, GradedCompletion.component_zero_one]
  obtain ⟨G, hG⟩ := GradedCompletion.isUnit_of_component_zero_eq_one L hL0
  have hGF : ∀ n, G.val - (F n).val ∈
      GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 2)) (n + 1) := by
    intro n
    rw [hG]
    exact hL n
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · apply GradedCompletion.eq_of_forall_sub_mem_degreeGE_succ
    intro n
    have e : permute R (Equiv.swap 0 1) G.val - G.val =
        permute R (Equiv.swap 0 1) (G.val - (F n).val) - (G.val - (F n).val) := by
      rw [map_sub, (hP n).1]
      abel
    rw [e]
    exact Submodule.sub_mem _ (pull_mem_degreeGE R _ (hGF n)) (hGF n)
  · apply GradedCompletion.eq_of_forall_sub_mem_degreeGE_succ
    intro n
    have e : delete R 0 G.val - 1 = delete R 0 (G.val - (F n).val) := by
      rw [map_sub, (hP n).2.1]
    rw [e]
    exact pull_mem_degreeGE R _ (hGF n)
  · apply GradedCompletion.eq_of_forall_sub_mem_degreeGE_succ
    intro n
    have e : delete R 1 G.val - 1 = delete R 1 (G.val - (F n).val) := by
      rw [map_sub, (hP n).2.2.1]
    rw [e]
    exact pull_mem_degreeGE R _ (hGF n)
  · apply GradedCompletion.eq_of_forall_sub_mem_degreeGE_succ
    intro n
    have e : Φ' - twist R G Φ = (Φ' - twist R (F n) Φ) - (twist R G Φ - twist R (F n) Φ) := by
      abel
    rw [e]
    exact Submodule.sub_mem _ (hP n).2.2.2 (twist_sub_twist_mem_degreeGE R (hGF n) Φ)

end StrandChord


end
