/-
The regions at the corners of gluing data as nodes of the folded short sides.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Folding.Cross

/-!
# Regions at corners

The chords of the region at the corner after a dart lead from the end of the side of this dart
round to the start of the side of the next one.  The points where they pass from one chord to the
next make one node of the tree of the short sides, with no other corner in it, and the sides are
folded back exactly at the corners of regions with one chord.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.FatGraph.FatMap.GluingData.cross_corner_unique`: one corner at a node.
* `Surface.FatGraph.FatMap.GluingData.cross_isPeak_iff`,
  `Surface.FatGraph.FatMap.GluingData.cross_noPeak`: the local maxima.
-/

noncomputable section

open Classical
open Surface.Contour (IsAt)

namespace Surface

namespace FatGraph

namespace FatMap.GluingData

variable {G : FatGraph} {g : FatMap G G} {D : g.GluingData} {a d : G.Dart} {r s : ℕ} {u t : ℝ}

/-! ### Chains -/

/-- The step from one chord of a region to the next. -/
theorem chain_next (a : G.Dart) {k : ℕ} (hk : k + 1 < (D.chain a).length) :
    let e := (D.chain a)[k]
    let e' := (D.chain a)[k + 1]
    e'.1 = (G.mate e).1 ∧ (G.mate e).2 < e'.2 ∧ 0 < D.x e'.1 e'.2 ∧
      G.sideStart D.x e' + D.x e'.1 e'.2 = G.sideStart D.x (G.mate e) := by
  intro e e'
  obtain ⟨h₁, h₂, h₃, h₄⟩ := (List.isChain_iff_getElem.1 (D.chain_step a)) k hk
  refine ⟨h₁, h₂, h₃, ?_⟩
  have hK := (D.isChordEnd h₃).2
  have h := D.sideStart_eq_of_gap (a := e'.1) (r := (G.mate e).2) (s := e'.2) h₂ hK h₄
  rw [show G.mate e = (e'.1, (G.mate e).2) from Prod.ext h₁.symm rfl]
  exact h.symm

/-- The first chord of a region ends the side of its dart. -/
theorem chain_first (a : G.Dart) :
    let e := (D.chain a)[0]'(List.length_pos_of_ne_nil (D.chain_ne_nil a))
    e.1 = a ∧ 0 < D.x e.1 e.2 ∧ (∀ k < e.2, D.x e.1 k = 0) ∧
      G.sideStart D.x e + D.x e.1 e.2 = D.v a := by
  intro e
  obtain ⟨h₁, h₂, h₃⟩ := D.chain_head a e (by
    rw [Option.mem_def, List.head?_eq_getElem?]
    exact List.getElem?_eq_getElem _)
  obtain ⟨b, r⟩ := e
  simp only at h₁ h₂ h₃
  subst h₁
  exact ⟨rfl, h₂, h₃, D.sideStart_add_eq h₃ h₂⟩

/-- Every chord of a region has weight. -/
theorem chain_pos (a : G.Dart) {k : ℕ} (hk : k < (D.chain a).length) :
    0 < D.x (D.chain a)[k].1 (D.chain a)[k].2 := by
  cases k with
  | zero => exact (chain_first a).2.1
  | succ k => exact (chain_next a hk).2.2.1

/-- The last chord of a region leads to the start of the next side. -/
theorem chain_final (a : G.Dart) {k : ℕ} (hk : k + 1 = (D.chain a).length) :
    let e := (D.chain a)[k]'(by omega)
    (G.mate e).1 = G.σ a ∧ (∀ j, (G.mate e).2 < j → D.x (G.σ a) j = 0) ∧
      G.sideStart D.x (G.mate e) = 0 := by
  intro e
  obtain ⟨h₁, h₂⟩ := D.chain_last a e (by
    rw [Option.mem_def, List.getLast?_eq_getElem?, show (D.chain a).length - 1 = k by omega]
    exact List.getElem?_eq_getElem _)
  refine ⟨h₁, h₂, ?_⟩
  rw [show G.mate e = (G.σ a, (G.mate e).2) from Prod.ext h₁ rfl]
  exact D.sideStart_eq_zero h₂

/-- The chords of a region are at one vertex. -/
theorem cycleBase_chain (a : G.Dart) {k : ℕ} (hk : k < (D.chain a).length) :
    cycleBase G.σ (D.chain a)[k].1 = cycleBase G.σ a := by
  induction k with
  | zero => rw [(chain_first a).1]
  | succ k ih =>
    rw [(chain_next a hk).1, mate_fst, cycleBase_mateDart]
    exact ih (by omega)

/-- Only the first chord of a region is the smallest one at its dart. -/
theorem eq_zero_of_smallest (a : G.Dart) {k : ℕ} (hk : k < (D.chain a).length)
    (h : ∀ j < (D.chain a)[k].2, D.x (D.chain a)[k].1 j = 0) : k = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    obtain ⟨h₁, h₂, -, -⟩ := chain_next a hk
    have hμ := D.x_mate_pos (chain_pos a (show k < (D.chain a).length by omega))
    rw [← h₁] at hμ
    exact absurd (h _ h₂) hμ.ne'

/-! ### Points of intervals -/

/-- Intervals starting at one point are one interval. -/
theorem eq_of_isAt_start {e f : G.Dart × ℕ} (he : 0 < D.x e.1 e.2) (hf : 0 < D.x f.1 f.2)
    {b : G.Dart} {c : ℝ} (h : IsAt G.σ D.v b c (e.1, G.sideStart D.x e))
    (h' : IsAt G.σ D.v b c (f.1, G.sideStart D.x f)) : e = f := by
  obtain ⟨a, r⟩ := e
  obtain ⟨a', r'⟩ := f
  simp only at he hf
  rcases Contour.eq_or_corner_of_isAt D.isLength_v.1 h h' with e | ⟨-, e⟩ | ⟨-, e⟩
  · obtain ⟨rfl, e⟩ := Prod.mk.injEq _ _ _ _ ▸ e
    rw [D.key_eq_of_mem (a := a) (r := r) (s := r') le_rfl (by linarith) e.ge (by linarith)]
  · simp only at e
    linarith [D.sideStart_add_le a r]
  · simp only at e
    linarith [D.sideStart_add_le a' r']

/-- A point of an interval which is the end of another one is the start of the first one or
their common end. -/
theorem eq_zero_or_of_isAt_top {e f : G.Dart × ℕ} (he : 0 < D.x e.1 e.2) (hf : 0 < D.x f.1 f.2)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ D.x e.1 e.2) {b : G.Dart} {c : ℝ}
    (h : IsAt G.σ D.v b c (e.1, G.sideStart D.x e + u))
    (h' : IsAt G.σ D.v b c (f.1, G.sideStart D.x f + D.x f.1 f.2)) :
    u = 0 ∨ (u = D.x e.1 e.2 ∧ e = f) := by
  obtain ⟨a, r⟩ := e
  obtain ⟨a', r'⟩ := f
  simp only at he hf hu₁ h h' ⊢
  rcases Contour.eq_or_corner_of_isAt D.isLength_v.1 h h' with e | ⟨e, -⟩ | ⟨e, -⟩
  · obtain ⟨rfl, e⟩ := Prod.mk.injEq _ _ _ _ ▸ e
    rcases lt_trichotomy r r' with hlt | rfl | hlt
    · exact Or.inl (by linarith [D.sideStart_add_le_of_lt (a := a) hlt])
    · exact Or.inr ⟨by linarith, rfl⟩
    · exfalso
      linarith [D.sideStart_add_le_of_lt (a := a) hlt]
  · have := congrArg Prod.snd e
    simp only at this
    linarith [D.sideStart_nonneg (a', r')]
  · have := congrArg Prod.snd e
    simp only at this
    exact Or.inl (by linarith [D.sideStart_nonneg (a, r)])

/-! ### Nodes -/

/-- The points where the region of the corner after `a` passes from one chord to the next. -/
def OnNode (D : g.GluingData) (a : G.Dart) (p : G.Dart × ℝ) : Prop :=
  ∃ (k : ℕ) (hk : k < (D.chain a).length), IsAt G.σ D.v (cycleBase G.σ a)
    (D.endStart (D.chain a)[k] + D.x (D.chain a)[k].1 (D.chain a)[k].2) p

/-- The end of every chord of a region is a start of a following one, up to turns. -/
theorem isAt_mate_start (a : G.Dart) {k : ℕ} (hk : k < (D.chain a).length) :
    ∃ (j : ℕ) (hj : j < (D.chain a).length),
      (k + 1 = (D.chain a).length → j = 0) ∧ (k + 1 < (D.chain a).length → j = k + 1) ∧
      IsAt G.σ D.v (cycleBase G.σ a)
        (D.endStart (D.chain a)[j] + D.x (D.chain a)[j].1 (D.chain a)[j].2)
        ((G.mate (D.chain a)[k]).1, G.sideStart D.x (G.mate (D.chain a)[k])) := by
  rcases (Nat.succ_le_of_lt hk).eq_or_lt with h | h
  · obtain ⟨h₁, -, h₃⟩ := chain_final a h
    obtain ⟨e₁, -, -, e₄⟩ := chain_first (D := D) a
    refine ⟨0, by omega, fun _ => rfl, fun h' => absurd h (by omega), ?_⟩
    rw [h₁, h₃]
    have := isAt_σ (D := D) a
    rw [← e₄] at this
    unfold endStart
    simp only [e₁] at this ⊢
    rwa [add_assoc]
  · obtain ⟨h₁, -, h₃, h₄⟩ := chain_next a h
    refine ⟨k + 1, h, fun h' => absurd h' (by omega), fun _ => rfl, ?_⟩
    rw [← h₁, ← h₄, ← cycleBase_chain a h]
    exact isAt_interval _ _ h₃.le le_rfl

/-- The end of every chord of a region is reached from one before it. -/
theorem exists_isAt_mate_start (a : G.Dart) {j : ℕ} (hj : j < (D.chain a).length) :
    ∃ (k : ℕ) (hk : k < (D.chain a).length), IsAt G.σ D.v (cycleBase G.σ a)
      (D.endStart (D.chain a)[j] + D.x (D.chain a)[j].1 (D.chain a)[j].2)
      ((G.mate (D.chain a)[k]).1, G.sideStart D.x (G.mate (D.chain a)[k])) := by
  cases j with
  | zero =>
    refine ⟨(D.chain a).length - 1, by omega, ?_⟩
    obtain ⟨i, hi, h₁, -, h⟩ :=
      isAt_mate_start (D := D) a (k := (D.chain a).length - 1) (by omega)
    obtain rfl := h₁ (by omega)
    exact h
  | succ k =>
    refine ⟨k, by omega, ?_⟩
    obtain ⟨i, hi, -, h₂, h⟩ := isAt_mate_start (D := D) a (k := k) (by omega)
    obtain rfl := h₂ hj
    exact h

/-- Points at one place of a circle are together at a node. -/
theorem OnNode.congr {p q : G.Dart × ℝ} {b : G.Dart} {c : ℝ} (h : D.OnNode a p)
    (hp : IsAt G.σ D.v b c p) (hq : IsAt G.σ D.v b c q) : D.OnNode a q := by
  obtain ⟨k, hk, hb, -, z, hz⟩ := h
  obtain ⟨hpb, -, z', hz'⟩ := hp
  obtain ⟨hqb, hqr, z'', hz''⟩ := hq
  obtain rfl : cycleBase G.σ a = b := hb.symm.trans hpb
  exact ⟨k, hk, hqb, hqr, z - z' + z'', by rw [add_smul, sub_smul]; linarith⟩

/-- A node contains with one end of a chord also the other one. -/
theorem OnNode.chord (hr : 0 < D.x d r) (hu₀ : 0 ≤ u) (hu₁ : u ≤ D.x d r)
    (h : D.OnNode a (d, G.sideStart D.x (d, r) + u)) :
    D.OnNode a ((G.mate (d, r)).1, G.sideStart D.x (G.mate (d, r)) + D.x d r - u) := by
  obtain ⟨j, hj, h⟩ := h
  have hda : cycleBase G.σ d = cycleBase G.σ a := h.1
  have hμ := D.x_mate d r hr
  have hq : ∀ w, 0 ≤ w → w ≤ D.x d r → IsAt G.σ D.v (cycleBase G.σ a)
      (D.endStart (G.mate (d, r)) + w)
      ((G.mate (d, r)).1, G.sideStart D.x (G.mate (d, r)) + w) := fun w hw₀ hw₁ => by
    have := isAt_interval (D := D) (G.mate (d, r)).1 (G.mate (d, r)).2 hw₀ (hμ.symm ▸ hw₁)
    rwa [show cycleBase G.σ (G.mate (d, r)).1 = cycleBase G.σ a from
      (cycleBase_mateDart (d, r)).trans hda] at this
  have hje : IsAt G.σ D.v (cycleBase G.σ a)
      (D.endStart (D.chain a)[j] + D.x (D.chain a)[j].1 (D.chain a)[j].2)
      ((D.chain a)[j].1, G.sideStart D.x (D.chain a)[j] + D.x (D.chain a)[j].1 (D.chain a)[j].2) :=
    cycleBase_chain (D := D) a hj ▸ isAt_interval _ _ (chain_pos a hj).le le_rfl
  rcases eq_zero_or_of_isAt_top (e := (d, r)) hr (chain_pos a hj) hu₀ hu₁ h hje with
    rfl | ⟨rfl, he⟩
  · -- a start of an interval
    obtain ⟨k, hk, hk'⟩ := exists_isAt_mate_start (D := D) a hj
    rw [add_zero] at h
    have he := eq_of_isAt_start (e := (d, r)) hr (D.x_mate_pos (chain_pos a hk)) h hk'
    refine ⟨k, hk, ?_⟩
    have := hq (D.x d r) hr.le le_rfl
    have he' : G.mate (d, r) = (D.chain a)[k] := by
      rw [he, mate_mate (D.isChordEnd (chain_pos a hk))]
    rw [sub_zero, ← he', hμ]
    exact this
  · -- an end of an interval
    obtain ⟨i, hi, -, -, hi'⟩ := isAt_mate_start (D := D) a hj
    refine ⟨i, hi, ?_⟩
    rw [← he] at hi'
    rwa [add_sub_cancel_right]

/-- Identified points are at one node together. -/
theorem OnNode.of_rel {p q : G.Dart × ℝ} (hp : p.2 ∈ Set.Icc 0 (D.v p.1))
    (hq : q.2 ∈ Set.Icc 0 (D.v q.1)) (h : D.cross.Rel p q) :
    D.OnNode a p ↔ D.OnNode a q := by
  refine cross_induction (S := fun p q => D.OnNode a p ↔ D.OnNode a q) (fun _ _ _ => Iff.rfl)
    (fun _ _ h => h.symm) (fun _ _ _ _ h h' => h.trans h') (fun d => ?_)
    (fun d r u hr hu₀ hu₁ => ⟨fun h => h.chord hr hu₀ hu₁, fun h => ?_⟩) hp hq h
  · have h₁ := Contour.isAt_self (π := G.σ) (ℓ := D.v) d
      (show D.v d ∈ Set.Icc 0 (D.v d) from ⟨(D.isLength_v.1 d).le, le_rfl⟩)
    exact ⟨fun h => h.congr h₁ (isAt_σ d), fun h => h.congr (isAt_σ d) h₁⟩
  · rw [add_sub_assoc] at h
    have h' := h.chord (D.x_mate_pos hr) (by linarith) (by rw [D.x_mate d r hr]; linarith)
    rw [D.x_mate d r hr] at h'
    rw [show G.mate ((G.mate (d, r)).1, (G.mate (d, r)).2) = (d, r) from
      mate_mate (D.isChordEnd hr), add_sub_assoc, sub_sub_cancel] at h'
    exact h'

/-- The corner is at the node of its region. -/
theorem onNode_corner (a : G.Dart) : D.OnNode a (G.σ a, 0) := by
  obtain ⟨e₁, -, -, e₄⟩ := chain_first (D := D) a
  refine ⟨0, List.length_pos_of_ne_nil (D.chain_ne_nil a), ?_⟩
  have := isAt_σ (D := D) a
  rw [← e₄] at this
  unfold endStart
  simp only [e₁] at this ⊢
  rwa [add_assoc]

/-- A node of the short sides has one corner at most. -/
theorem cross_corner_unique {d d' : G.Dart} (h : D.cross.Rel (d, 0) (d', 0)) : d = d' := by
  obtain ⟨a, rfl⟩ : ∃ a, G.σ a = d := ⟨G.σ.symm d, G.σ.apply_symm_apply d⟩
  obtain ⟨a', rfl⟩ : ∃ a', G.σ a' = d' := ⟨G.σ.symm d', G.σ.apply_symm_apply d'⟩
  have hr : ∀ c, (0 : ℝ) ∈ Set.Icc 0 (D.v c) := fun c => ⟨le_rfl, (D.isLength_v.1 c).le⟩
  obtain ⟨k, hk, hk'⟩ := (OnNode.of_rel (a := a) (hr _) (hr _) h).1 (onNode_corner a)
  obtain ⟨e₁, e₂, e₃, e₄⟩ := chain_first (D := D) a'
  set f := (D.chain a')[0]'(List.length_pos_of_ne_nil (D.chain_ne_nil a'))
  have hbase : cycleBase G.σ a' = cycleBase G.σ a := by
    have := hk'.1
    rwa [cycleBase_apply] at this
  have h₁ : IsAt G.σ D.v (cycleBase G.σ a)
      (D.endStart (D.chain a)[k] + D.x (D.chain a)[k].1 (D.chain a)[k].2)
      (f.1, G.sideStart D.x f + D.x f.1 f.2) := by
    obtain ⟨-, -, z, hz⟩ := hk'
    obtain ⟨w, hw⟩ := exists_coord_apply (π := G.σ) (ℓ := D.v) a'
    rw [e₁] at e₄
    refine ⟨by rw [e₁, hbase], ⟨by linarith [D.sideStart_nonneg f, e₁ ▸ e₂], by
      rw [e₁] at *; linarith⟩, z - w, ?_⟩
    rw [hbase] at hw
    rw [e₁, e₄, sub_smul]
    simp only [add_zero] at hz
    linarith
  have h₂ : IsAt G.σ D.v (cycleBase G.σ a)
      (D.endStart (D.chain a)[k] + D.x (D.chain a)[k].1 (D.chain a)[k].2)
      ((D.chain a)[k].1,
        G.sideStart D.x (D.chain a)[k] + D.x (D.chain a)[k].1 (D.chain a)[k].2) :=
    cycleBase_chain (D := D) a hk ▸ isAt_interval _ _ (chain_pos a hk).le le_rfl
  rcases eq_zero_or_of_isAt_top (e := f) e₂ (chain_pos a hk) e₂.le le_rfl h₁ h₂ with h0 | ⟨-, he⟩
  · exact absurd h0 e₂.ne'
  · have := eq_zero_of_smallest a hk (he ▸ e₃)
    subst this
    rw [← e₁, he, (chain_first a).1]

/-! ### Local maxima -/

/-- At a local maximum two intervals of one chord meet at their ends. -/
theorem exists_chord_of_isLocalMax (h : IsLocalMax (D.cross.height d) t)
    (ht : t ∈ Set.Icc 0 (D.v d)) :
    ∃ e : G.Dart × ℕ, 0 < D.x e.1 e.2 ∧ (e.1 ∈ G.marked → e.2 ≤ G.valence e.1) ∧
      IsAt G.σ D.v (cycleBase G.σ d) (coord G.σ D.v d + t)
        (e.1, G.sideStart D.x e + D.x e.1 e.2) ∧
      IsAt G.σ D.v (cycleBase G.σ d) (coord G.σ D.v d + t)
        ((G.mate e).1, G.sideStart D.x (G.mate e)) := by
  obtain ⟨⟨⟨⟨a, r⟩, hr, hba⟩, b⟩, hop, ⟨z₁, hz₁⟩, z₂, hz₂⟩ :=
    Contour.exists_adjacent_of_isLocalMax (B := D.crossHalves) (root := D.crossRoot) h
  have hbase : cycleBase G.σ a = cycleBase G.σ d :=
    (cycleBase_eq hba).symm.trans (cycleBase_cycleBase d)
  have hμ := D.x_mate a r hr
  have hself := Contour.isAt_self (π := G.σ) (ℓ := D.v) d ht
  have hp : ∀ w, 0 ≤ w → w ≤ D.x a r → ∀ z : ℤ,
      coord G.σ D.v d + t = D.endStart (a, r) + w + z • cycleLength G.σ D.v (cycleBase G.σ d) →
      IsAt G.σ D.v (cycleBase G.σ d) (coord G.σ D.v d + t) (a, G.sideStart D.x (a, r) + w) :=
    fun w hw₀ hw₁ z hz => by
      obtain ⟨h₁, h₂, y, hy⟩ := isAt_interval (D := D) a r hw₀ hw₁
      rw [hbase] at hy
      exact ⟨hbase, h₂, y - z, by rw [sub_smul]; linarith⟩
  have hq : ∀ w, 0 ≤ w → w ≤ D.x a r → ∀ z : ℤ,
      coord G.σ D.v d + t = D.endStart (G.mate (a, r)) + w +
        z • cycleLength G.σ D.v (cycleBase G.σ d) →
      IsAt G.σ D.v (cycleBase G.σ d) (coord G.σ D.v d + t)
        ((G.mate (a, r)).1, G.sideStart D.x (G.mate (a, r)) + w) := fun w hw₀ hw₁ z hz => by
    obtain ⟨h₁, h₂, y, hy⟩ :=
      isAt_interval (D := D) (G.mate (a, r)).1 (G.mate (a, r)).2 hw₀ (hμ.symm ▸ hw₁)
    have hb : cycleBase G.σ (G.mate (a, r)).1 = cycleBase G.σ d :=
      (cycleBase_mateDart (a, r)).trans hbase
    rw [hb] at hy
    exact ⟨hb, h₂, y - z, by rw [sub_smul]; linarith⟩
  cases b
  · -- the middle of an interval cannot be a local maximum
    exfalso
    change coord G.σ D.v d + t = D.endStart (a, r) + 0 + D.x a r / 2 + _ at hz₁
    change coord G.σ D.v d + t =
      D.endStart (G.mate (a, r)) + D.x (G.mate (a, r)).1 (G.mate (a, r)).2 / 2 + _ at hz₂
    rw [add_zero] at hz₁
    rw [hμ] at hz₂
    have h₁ := hp _ (half_pos hr).le (by linarith) z₁ hz₁
    have h₂ := hq _ (half_pos hr).le (by linarith) z₂ hz₂
    rcases Contour.eq_or_corner_of_isAt D.isLength_v.1 h₁ h₂ with e | ⟨-, e⟩ | ⟨-, e⟩
    · have e₁ := congrArg Prod.fst e
      have e₂ := congrArg Prod.snd e
      simp only at e₁ e₂
      have hne : G.mate (a, r) ≠ (a, r) := fun h =>
        (D.crossBands (cycleBase G.σ d)).mate_ne ⟨(a, r), hr, hba⟩ (Subtype.ext h)
      refine hne (Prod.ext e₁.symm (D.key_eq_of_mem (a := a) (u := G.sideStart D.x (a, r)) ?_ ?_
        le_rfl (by linarith)))
      · rw [show ((a, (G.mate (a, r)).2) : G.Dart × ℕ) = G.mate (a, r) from Prod.ext e₁ rfl]
        linarith
      · rw [show ((a, (G.mate (a, r)).2) : G.Dart × ℕ) = G.mate (a, r) from Prod.ext e₁ rfl]
        have : D.x a (G.mate (a, r)).2 = D.x a r := by rw [← hμ, ← e₁]
        linarith
    · simp only at e
      linarith [D.sideStart_add_le a r]
    · simp only at e
      linarith [D.sideStart_add_le (G.mate (a, r)).1 (G.mate (a, r)).2]
  · change coord G.σ D.v d + t = D.endStart (a, r) + D.x a r / 2 + D.x a r / 2 + _ at hz₁
    change coord G.σ D.v d + t = D.endStart (G.mate (a, r)) + 0 + _ at hz₂
    rw [add_assoc (D.endStart (a, r)), add_halves] at hz₁
    refine ⟨(a, r), hr, fun ha => ?_, hp _ hr.le le_rfl z₁ hz₁, ?_⟩
    · have hbm : cycleBase G.σ d ∈ G.marked := (hba.mem_marked).2 ha
      rw [crossRoot_of_mem hbm, Bands.isOpener_halve] at hop
      exact le_valence_of_isOpener (D.isRootEnd_rootEnd _)
        ((D.rootEnd _).2.2.mem_marked.1 hbm) hop
    · simpa using hq 0 le_rfl hr.le z₂ (by linarith)

/-- Short sides are folded back only at corners. -/
theorem cross_noPeak (ht : t ∈ Set.Ioo 0 (D.v d)) : ¬ IsLocalMax (D.cross.height d) t := by
  intro h
  obtain ⟨⟨a, r⟩, hr, hfwd, h₁, h₂⟩ := exists_chord_of_isLocalMax h ⟨ht.1.le, ht.2.le⟩
  have hself := Contour.isAt_self (π := G.σ) (ℓ := D.v) d (⟨ht.1.le, ht.2.le⟩ : t ∈ Set.Icc 0 _)
  have key : ∀ q, IsAt G.σ D.v (cycleBase G.σ d) (coord G.σ D.v d + t) q → q = (d, t) := by
    intro q hq
    rcases Contour.eq_or_corner_of_isAt D.isLength_v.1 hq hself with e | ⟨e, -⟩ | ⟨-, e⟩
    · exact e
    · exact absurd (congrArg Prod.snd e) ht.1.ne'
    · exact absurd e ht.2.ne
  have e₁ := key _ h₁
  have e₂ := key _ h₂
  simp only at e₁ hfwd hr
  obtain ⟨rfl, e₁⟩ := Prod.mk.injEq _ _ _ _ ▸ e₁
  obtain ⟨hμd, e₂⟩ := Prod.mk.injEq _ _ _ _ ▸ e₂
  have hK := D.isChordEnd hr
  by_cases ha : a ∈ G.marked
  · have hle := hfwd ha
    have h3 := keyBound_of_mem ha
    rw [show G.mate (a, r) = (a, G.keyBound a - r) from
      Prod.ext hμd (mate_snd _)] at e₂
    linarith [D.sideStart_add_le_of_lt (a := a) (show r < G.keyBound a - r by omega),
      D.x_nonneg a (G.keyBound a - r)]
  · have hlt := lt_valence_of_notMem hr ha
    have h3 : G.mateDart (a, r) = a := hμd
    rw [mateDart_of_le hlt.le] at h3
    refine pow_ne_pow hK.1 (by rw [Nat.zero_add]; exact hlt) ?_
    simpa using h3.symm

/-- The sides are folded back at the corners of the regions with one chord only. -/
theorem cross_isPeak_iff : D.cross.IsPeak (G.σ a) ↔ (D.chain a).length = 1 := by
  have hpos : 0 < (D.chain a).length := List.length_pos_of_ne_nil (D.chain_ne_nil a)
  obtain ⟨e₁, e₂, e₃, e₄⟩ := chain_first (D := D) a
  set f := (D.chain a)[0]'hpos
  have hbase : cycleBase G.σ (G.σ a) = cycleBase G.σ a := cycleBase_apply a
  have hzero : (0 : ℝ) ∈ Set.Icc 0 (D.v (G.σ a)) := ⟨le_rfl, (D.isLength_v.1 _).le⟩
  obtain ⟨w, hw⟩ := exists_coord_apply (π := G.σ) (ℓ := D.v) a
  have hf : IsAt G.σ D.v (cycleBase G.σ (G.σ a)) (coord G.σ D.v (G.σ a) + 0)
      (f.1, G.sideStart D.x f + D.x f.1 f.2) := by
    refine ⟨by rw [e₁, hbase], ⟨by linarith [D.sideStart_nonneg f], by rw [e₁] at *; linarith⟩,
      -w, ?_⟩
    rw [hbase, neg_smul]
    rw [e₁] at e₄ ⊢
    linarith
  constructor
  · intro h
    obtain ⟨e, he, -, h₁, h₂⟩ := exists_chord_of_isLocalMax h hzero
    rcases eq_zero_or_of_isAt_top he e₂ he.le le_rfl h₁ hf with h0 | ⟨-, rfl⟩
    · exact absurd h0 he.ne'
    by_contra hne
    obtain ⟨-, h1lt, -, h1eq⟩ := chain_next (D := D) a (k := 0) (by omega)
    have hlast : (D.chain a).length - 1 < (D.chain a).length := by omega
    obtain ⟨j, hj, hj0, -, hj'⟩ := isAt_mate_start (D := D) a hlast
    obtain rfl := hj0 (by omega)
    have h₃ : IsAt G.σ D.v (cycleBase G.σ a) (D.endStart f + D.x f.1 f.2)
        ((G.mate f).1, G.sideStart D.x (G.mate f)) := by
      obtain ⟨hb₂, hr₂, y, hy⟩ := h₂
      obtain ⟨hb₁, hr₁, y', hy'⟩ := hf
      refine ⟨by rw [hb₂, hbase], hr₂, y - y', ?_⟩
      rw [hbase] at hy hy'
      rw [sub_smul, endStart]
      simp only at hy hy' ⊢
      linarith
    have heq := eq_of_isAt_start (D.x_mate_pos e₂) (D.x_mate_pos (chain_pos a hlast)) h₃ hj'
    have heq' : (D.chain a)[(D.chain a).length - 1] = f := by
      have h := congrArg G.mate heq
      rw [mate_mate (D.isChordEnd (chain_pos a hlast))] at h
      exact h.symm.trans (mate_mate (D.isChordEnd e₂))
    have := eq_zero_of_smallest (D := D) a hlast (heq' ▸ e₃)
    omega
  · intro h1
    obtain ⟨h₁, -, h₃⟩ := chain_final (D := D) a (k := 0) (by omega)
    set k : D.CrossEnd (cycleBase G.σ (G.σ a)) :=
      ⟨f, e₂, by rw [hbase, e₁]; exact sameCycle_cycleBase a⟩
    refine Contour.isLocalMax_of_adjacent (B := D.crossHalves) (root := D.crossRoot)
      (i := (k, true)) ?_ ?_ ?_
    · intro hroot
      refine D.cross_start_ne_zero (G.σ a) ?_
      have hz : coord G.σ D.v (G.σ a) + 0 =
          (D.crossHalves (cycleBase G.σ (G.σ a))).start
            (D.crossRoot (cycleBase G.σ (G.σ a))) + 0 +
          (0 : ℤ) • cycleLength G.σ D.v (cycleBase G.σ (G.σ a)) := by
        rw [← hroot]
        show _ = D.endStart (G.mate f) + 0 + 0 + _
        rw [endStart, h₁, h₃, zero_smul]
        ring
      rw [cross, Contour.ofBands_height, hz, Contour.bandHeight_add_zsmul,
        Contour.bandHeight_start_add le_rfl (cycleLength_pos D.isLength_v.1 _).le,
        Bands.levelHeight_zero]
    · obtain ⟨-, -, y, hy⟩ := hf
      refine ⟨-y, ?_⟩
      show _ = D.endStart f + D.x f.1 f.2 / 2 + D.x f.1 f.2 / 2 + _
      rw [endStart, neg_smul]
      simp only at hy
      linarith
    · refine ⟨0, ?_⟩
      show _ = D.endStart (G.mate f) + 0 + _
      rw [endStart, h₁, h₃, zero_smul]
      ring

end FatMap.GluingData

end FatGraph

end Surface

end
