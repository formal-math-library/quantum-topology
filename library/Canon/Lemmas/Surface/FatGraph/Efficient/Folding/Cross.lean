/-
The contour of the short sides of the rectangles of gluing data.
-/
import Canon.Lemmas.Surface.Bands.Contour
import Canon.Lemmas.Surface.Bands.Halve
import Canon.Lemmas.Surface.FatGraph.Efficient.Folding.CrossBands

/-!
# The folding of the short sides

Halved, so that at an unmarked vertex the root can be the middle of a band, the chords fold the
short sides round every vertex into a tree.  At a marked vertex the root is the puncture, in the
gap at an uncovered dart.  The two ends of every chord are identified, the corners never have
height zero, and only at corners whose region has one chord are the sides folded back.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.FatGraph.FatMap.GluingData.cross`: the contour.
* `Surface.FatGraph.FatMap.GluingData.cross_rel_chord`,
  `Surface.FatGraph.FatMap.GluingData.cross_induction`: its identifications.
* `Surface.FatGraph.FatMap.GluingData.cross_gap_eq_zero`,
  `Surface.FatGraph.FatMap.GluingData.cross_corner_ne_zero`: its zeros.
-/

noncomputable section

open Classical
open Surface.Contour (IsAt)

namespace Surface

namespace FatGraph

namespace FatMap.GluingData

variable {G : FatGraph} {g : FatMap G G} (D : g.GluingData)

/-- A root end at every vertex. -/
def rootEnd (b : G.Dart) : D.CrossEnd b :=
  (exists_isRootEnd (D := D) b).choose

/-- The chosen root end is one. -/
theorem isRootEnd_rootEnd (b : G.Dart) : D.IsRootEnd (D.rootEnd b).1 :=
  (exists_isRootEnd (D := D) b).choose_spec

/-- The halved bands at a vertex. -/
abbrev crossHalves (b : G.Dart) : Bands (cycleLength G.σ D.v b) :=
  (D.crossBands b).halve

/-- The root: at a marked vertex a gap, at an unmarked one the middle of a band. -/
def crossRoot (b : G.Dart) : (D.crossHalves b).Index :=
  (D.rootEnd b, decide (b ∉ G.marked))

/-- The folding of the short sides. -/
def cross : Contour G.σ D.v :=
  Contour.ofBands D.crossHalves D.crossRoot D.isLength_v.1

variable {D} {a d : G.Dart} {r : ℕ} {t u : ℝ}

/-- The base of a vertex is marked when the vertex is. -/
theorem cycleBase_mem_marked : cycleBase G.σ d ∈ G.marked ↔ d ∈ G.marked :=
  SameVertex.mem_marked (sameCycle_cycleBase d)

/-- At a marked vertex the root is the start of the root end. -/
theorem crossRoot_of_mem {b : G.Dart} (h : b ∈ G.marked) :
    D.crossRoot b = (D.rootEnd b, false) := by
  rw [crossRoot, decide_eq_false (not_not.2 h)]

/-- At an unmarked vertex the root is the middle of the root end. -/
theorem crossRoot_of_notMem {b : G.Dart} (h : b ∉ G.marked) :
    D.crossRoot b = (D.rootEnd b, true) := by
  rw [crossRoot, decide_eq_true h]

/-- The chord end as an element at the base of its vertex. -/
theorem crossEnd_mem (hr : 0 < D.x a r) :
    0 < D.x (a, r).1 (a, r).2 ∧ G.SameVertex (cycleBase G.σ a) (a, r).1 :=
  ⟨hr, sameCycle_cycleBase a⟩

/-- The other end of a chord is at the same base. -/
theorem cycleBase_mateDart (e : G.Dart × ℕ) :
    cycleBase G.σ (G.mateDart e) = cycleBase G.σ e.1 :=
  (cycleBase_eq (sameVertex_mateDart e)).symm

/-- A place in an interval. -/
theorem isAt_interval (a : G.Dart) (r : ℕ) (hu₀ : 0 ≤ u) (hu₁ : u ≤ D.x a r) :
    IsAt G.σ D.v (cycleBase G.σ a) (D.endStart (a, r) + u) (a, G.sideStart D.x (a, r) + u) :=
  ⟨rfl, ⟨by linarith [D.sideStart_nonneg (a, r)], by linarith [D.sideStart_add_le a r]⟩, 0, by
    simp [endStart]
    ring⟩

/-- The corner after a dart is the start of the next dart. -/
theorem isAt_σ (d : G.Dart) :
    IsAt G.σ D.v (cycleBase G.σ d) (coord G.σ D.v d + D.v d) (G.σ d, 0) := by
  refine ⟨cycleBase_apply d, ⟨le_rfl, (D.isLength_v.1 _).le⟩, ?_⟩
  obtain ⟨z, hz⟩ := exists_coord_apply (π := G.σ) (ℓ := D.v) d
  exact ⟨z, by rw [hz, add_zero]⟩

/-- Places in the rectangle stay in their range. -/
theorem interval_mem (hu₀ : 0 ≤ u) (hu₁ : u ≤ D.x a r) :
    G.sideStart D.x (a, r) + u ∈ Set.Icc 0 (D.v a) :=
  (isAt_interval a r hu₀ hu₁).2.1

/-- The two ends of a corner are identified. -/
theorem cross_rel_corner (d : G.Dart) : D.cross.Rel (d, D.v d) (G.σ d, 0) :=
  Contour.rel_of_isAt (Contour.isAt_self d ⟨(D.isLength_v.1 d).le, le_rfl⟩) (isAt_σ d)

/-- Identification is transitive. -/
theorem cross_rel_trans {p q s : G.Dart × ℝ} (hp : p.2 ∈ Set.Icc 0 (D.v p.1))
    (hq : q.2 ∈ Set.Icc 0 (D.v q.1)) (hs : s.2 ∈ Set.Icc 0 (D.v s.1))
    (h : D.cross.Rel p q) (h' : D.cross.Rel q s) : D.cross.Rel p s :=
  Contour.rel_ofBands_trans hp hq hs h h'

/-- A point is identified with itself. -/
theorem cross_rel_refl (ht : t ∈ Set.Icc 0 (D.v d)) : D.cross.Rel (d, t) (d, t) :=
  Contour.rel_of_isAt (Contour.isAt_self d ht) (Contour.isAt_self d ht)

/-- The two ends of a chord are identified, one of them reversed. -/
theorem cross_rel_chord (hr : 0 < D.x a r) (hu₀ : 0 ≤ u) (hu₁ : u ≤ D.x a r) :
    D.cross.Rel (a, G.sideStart D.x (a, r) + u)
      ((G.mate (a, r)).1, G.sideStart D.x (G.mate (a, r)) + D.x a r - u) := by
  have hμ := D.x_mate a r hr
  have hp := isAt_interval a r hu₀ hu₁
  have hq := isAt_interval (G.mate (a, r)).1 (G.mate (a, r)).2 (u := D.x a r - u) (by linarith)
    (by linarith)
  rw [show cycleBase G.σ (G.mate (a, r)).1 = cycleBase G.σ a from cycleBase_mateDart (a, r),
    ← add_sub_assoc, ← add_sub_assoc] at hq
  set k : D.CrossEnd (cycleBase G.σ a) := ⟨(a, r), crossEnd_mem hr⟩
  rcases le_total u (D.x a r / 2) with h | h
  · refine Contour.rel_of_pair (i := (k, false)) (v := u) hu₀ h ?_ ?_
    · show IsAt _ _ _ (D.endStart (a, r) + 0 + u) _
      rwa [add_zero]
    · show IsAt _ _ _ (D.endStart (G.mate (a, r)) + D.x (G.mate (a, r)).1 (G.mate (a, r)).2 / 2 +
        D.x a r / 2 - u) _
      rwa [hμ, add_assoc, add_halves]
  · refine Contour.rel_of_pair (i := (k, true)) (v := u - D.x a r / 2) (by linarith)
      (show _ ≤ D.x a r / 2 by linarith) ?_ ?_
    · show IsAt _ _ _ (D.endStart (a, r) + D.x a r / 2 + (u - D.x a r / 2)) _
      rwa [add_assoc, add_sub_cancel]
    · show IsAt _ _ _ (D.endStart (G.mate (a, r)) + 0 + D.x a r / 2 - (u - D.x a r / 2)) _
      rwa [show D.endStart (G.mate (a, r)) + 0 + D.x a r / 2 - (u - D.x a r / 2) =
        D.endStart (G.mate (a, r)) + D.x a r - u by ring]

/-- A relation which holds at corners and between the ends of every chord holds between
identified points. -/
theorem cross_induction {S : G.Dart × ℝ → G.Dart × ℝ → Prop}
    (hrefl : ∀ d t, t ∈ Set.Icc 0 (D.v d) → S (d, t) (d, t))
    (hsymm : ∀ p q, S p q → S q p)
    (htrans : ∀ p q s, q.2 ∈ Set.Icc 0 (D.v q.1) → S p q → S q s → S p s)
    (hcorner : ∀ d, S (d, D.v d) (G.σ d, 0))
    (hchord : ∀ a r u, 0 < D.x a r → 0 ≤ u → u ≤ D.x a r →
      S (a, G.sideStart D.x (a, r) + u)
        ((G.mate (a, r)).1, G.sideStart D.x (G.mate (a, r)) + D.x a r - u))
    {p q : G.Dart × ℝ} (hp : p.2 ∈ Set.Icc 0 (D.v p.1)) (hq : q.2 ∈ Set.Icc 0 (D.v q.1))
    (h : D.cross.Rel p q) : S p q := by
  refine Contour.rel_ofBands_induction hrefl hsymm htrans hcorner
    (fun b hb i v p q hv₀ hv₁ hp hq => ?_) hp hq h
  have same : ∀ {c : ℝ} {p q}, IsAt G.σ D.v b c p → IsAt G.σ D.v b c q → S p q := by
    intro c p q hp hq
    rcases Contour.eq_or_corner_of_isAt D.isLength_v.1 hp hq with rfl | ⟨rfl, hp2⟩ | ⟨rfl, hq2⟩
    · exact hrefl p.1 p.2 hp.2.1
    · exact (Prod.ext rfl hp2 : p = (p.1, D.v p.1)) ▸ hcorner p.1
    · exact hsymm _ _ ((Prod.ext rfl hq2 : q = (q.1, D.v q.1)) ▸ hcorner q.1)
  obtain ⟨⟨⟨a, r⟩, hr, hba⟩, h⟩ := i
  have hbase : cycleBase G.σ a = b := (cycleBase_eq hba).symm.trans hb
  obtain ⟨o, ho, hoff⟩ : ∃ o, (o = 0 ∧ h = false ∨ o = D.x a r / 2 ∧ h = true) ∧
      (D.crossBands b).halfOffset ⟨(a, r), hr, hba⟩ h = o := by
    cases h
    · exact ⟨0, Or.inl ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨rfl, rfl⟩, rfl⟩
  have hv₁' : v < D.x a r / 2 := hv₁
  have hu₀ : 0 ≤ o + v := by rcases ho with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> linarith
  have hu₁ : o + v ≤ D.x a r := by rcases ho with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> linarith
  have hμ := D.x_mate a r hr
  have hp' := isAt_interval a r hu₀ hu₁
  have hq' := isAt_interval (G.mate (a, r)).1 (G.mate (a, r)).2 (u := D.x a r - (o + v))
    (by linarith) (by linarith)
  rw [show cycleBase G.σ (G.mate (a, r)).1 = cycleBase G.σ a from cycleBase_mateDart (a, r),
    hbase, ← add_sub_assoc, ← add_sub_assoc] at hq'
  rw [hbase] at hp'
  have e₁ : (D.crossHalves b).start ((⟨(a, r), hr, hba⟩ : D.CrossEnd b), h) + v =
      D.endStart (a, r) + (o + v) := by
    show D.endStart (a, r) + (D.crossBands b).halfOffset _ h + v = _
    rw [hoff, add_assoc]
  have e₂ : (D.crossHalves b).start
        ((D.crossHalves b).mate ((⟨(a, r), hr, hba⟩ : D.CrossEnd b), h)) +
        (D.crossHalves b).len ((⟨(a, r), hr, hba⟩ : D.CrossEnd b), h) - v =
      D.endStart (G.mate (a, r)) + D.x a r - (o + v) := by
    show D.endStart (G.mate (a, r)) + (D.crossBands b).halfOffset _ (!h) + D.x a r / 2 - v = _
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Bool.not_false, Bands.halfOffset_true]
      show D.endStart (G.mate (a, r)) + D.x (G.mate (a, r)).1 (G.mate (a, r)).2 / 2 +
        D.x a r / 2 - v = _
      rw [hμ]
      ring
    · simp only [Bool.not_true, Bands.halfOffset_false]
      ring
  rw [e₁] at hp
  rw [e₂] at hq
  exact htrans _ _ _ hp'.2.1 (same hp hp') (htrans _ _ _ hq'.2.1 (hchord a r (o + v) hr hu₀ hu₁)
    (same hq' hq))

/-! ### Zeros -/

/-- The middle of an interval is no corner. -/
theorem not_isAt_middle (hr : 0 < D.x a r) (hd : cycleBase G.σ d = cycleBase G.σ a) :
    ¬ IsAt G.σ D.v (cycleBase G.σ a) (D.endStart (a, r) + D.x a r / 2) (d, D.v d) := by
  intro h
  have h₁ := D.sideStart_add_le a r
  have h₂ := D.sideStart_nonneg (a, r)
  rcases Contour.eq_or_corner_of_isAt D.isLength_v.1 h
    (isAt_interval a r (half_pos hr).le (by linarith)) with h' | ⟨h', -⟩ | ⟨h', -⟩
  · have e₁ := congrArg Prod.fst h'
    have e₂ := congrArg Prod.snd h'
    simp only at e₁ e₂
    subst e₁
    linarith
  · have e₂ := congrArg Prod.snd h'
    simp only at e₂
    linarith
  · have e₂ := congrArg Prod.snd h'
    simp only at e₂
    linarith [D.isLength_v.1 d]

/-- The gap at an uncovered dart of a marked vertex is at height zero. -/
theorem cross_gap_eq_zero (ha : a ∈ G.marked) (hcov : ¬ G.IsCovered D.x a) :
    D.cross.height a (G.sideStart D.x (a, G.valence a)) = 0 := by
  obtain ⟨b, hb⟩ : ∃ b, cycleBase G.σ a = b := ⟨_, rfl⟩
  have hbm : b ∈ G.marked := hb ▸ cycleBase_mem_marked.2 ha
  have hba : G.SameVertex b a := hb ▸ sameCycle_cycleBase a
  have hL := cycleLength_pos (π := G.σ) D.isLength_v.1 b
  rw [cross, Contour.ofBands_height, hb]
  unfold Contour.bandHeight
  rw [crossRoot_of_mem hbm]
  refine Bands.levelHeight_halve_eq_zero fun i hi => ?_
  have hrootm : (D.rootEnd b).1.1 ∈ G.marked := (D.rootEnd b).2.2.mem_marked.1 hbm
  have hle := le_valence_of_isOpener (D.isRootEnd_rootEnd b) hrootm hi
  have hspan := toIcoMod_chordSpan (D := D) hL i.2.2 i.2.1 hle
  have hpos := Bands.toIcoMod_sub_of_le (B := D.crossBands b) hi.le
  change toIcoMod hL 0 (D.endStart (G.mate i.1) - D.endStart i.1) = _ at hpos
  rw [show G.mate i.1 = G.mate (i.1.1, i.1.2) from rfl, hspan] at hpos
  obtain ⟨m, hm, rfl⟩ := exists_pow_lt_valence (i.2.2.symm.trans hba)
  rw [valence_σ_pow]
  have h := gap_offset (D := D) hL i.2.2 ((i.2.2.mem_marked).1 hbm) i.2.1 hle hm hcov
  simp only at h
  set P := coord G.σ D.v ((G.σ ^ m) i.1.1) +
    G.sideStart D.x ((G.σ ^ m) i.1.1, G.valence i.1.1)
  have hroot0 : (D.crossHalves b).start (D.rootEnd b, false) =
      (D.crossBands b).start (D.rootEnd b) := add_zero _
  show toIcoMod hL 0 (P - (D.crossHalves b).start (D.rootEnd b, false)) ≤ _ ∨
    _ ≤ toIcoMod hL 0 (P - (D.crossHalves b).start (D.rootEnd b, false))
  rw [hroot0]
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  obtain ⟨h₁, h₂⟩ := hcon
  have hd := toIcoMod_add_toIcoDiv_zsmul hL 0 (P - (D.crossBands b).start (D.rootEnd b))
  have hi0 := toIcoMod_add_toIcoDiv_zsmul hL 0
    ((D.crossBands b).start i - (D.crossBands b).start (D.rootEnd b))
  have hmem := toIcoMod_mem_Ico' hL (P - (D.crossBands b).start (D.rootEnd b))
  have hp := Bands.pos_nonneg (B := D.crossBands b) (root := D.rootEnd b) (i := i)
  have hend := Bands.pos_add_len_le (B := D.crossBands b) (D.rootEnd b) ((D.crossBands b).mate i)
  have hlen := (D.crossBands b).len_mate i
  have hδ : toIcoMod hL 0 (P - D.endStart i.1) =
      toIcoMod hL 0 (P - (D.crossBands b).start (D.rootEnd b)) -
        (D.crossBands b).pos (D.rootEnd b) i := by
    refine (toIcoMod_eq_iff _).2 ⟨⟨by linarith, by linarith [hmem.2]⟩,
      toIcoDiv hL 0 (P - (D.crossBands b).start (D.rootEnd b)) -
        toIcoDiv hL 0 ((D.crossBands b).start i - (D.crossBands b).start (D.rootEnd b)), ?_⟩
    change (D.crossBands b).pos (D.rootEnd b) i + _ = _ at hi0
    rw [sub_smul]
    show P - (D.crossBands b).start i = _
    linarith
  change (D.crossBands b).pos (D.rootEnd b) i < _ at h₁
  change _ < (D.crossBands b).pos (D.rootEnd b) ((D.crossBands b).mate i) + D.x i.1.1 i.1.2 at h₂
  rw [hδ] at h
  rcases h with h | h <;> linarith

/-- At a marked vertex every corner is strictly inside a band. -/
private theorem cross_corner_pos (hd : d ∈ G.marked) : 0 < D.cross.height d (D.v d) := by
  obtain ⟨b, hb⟩ : ∃ b, cycleBase G.σ d = b := ⟨_, rfl⟩
  have hbm : b ∈ G.marked := hb ▸ cycleBase_mem_marked.2 hd
  have hbd : G.SameVertex b d := hb ▸ sameCycle_cycleBase d
  have hL := cycleLength_pos (π := G.σ) D.isLength_v.1 b
  obtain ⟨a, m, r, rfl, hmr, hr, hx⟩ := D.exists_over_corner d hd
  have hba : G.SameVertex b a := hbd.trans (sameVertex_σ_pow a m).symm
  rw [cross, Contour.ofBands_height, hb]
  unfold Contour.bandHeight
  rw [crossRoot_of_mem hbm]
  have hrootm : (D.rootEnd b).1.1 ∈ G.marked := (D.rootEnd b).2.2.mem_marked.1 hbm
  set i : D.CrossEnd b := ⟨(a, r), hx, hba⟩
  have hi := isOpener_of_le (D.rootEnd b) i (D.isRootEnd_rootEnd b) hrootm hr
  have hspan := toIcoMod_chordSpan (D := D) hL hba hx hr
  have hpos := Bands.toIcoMod_sub_of_le (B := D.crossBands b) hi.le
  change toIcoMod hL 0 (D.endStart (G.mate (a, r)) - D.endStart (a, r)) = _ at hpos
  rw [hspan] at hpos
  obtain ⟨h₁, h₂⟩ := corner_offset (D := D) hL hba hx hr hmr
  set P := coord G.σ D.v ((G.σ ^ m) a) + D.v ((G.σ ^ m) a)
  have hp := Bands.pos_nonneg (B := D.crossBands b) (root := D.rootEnd b) (i := i)
  have hend := Bands.pos_add_len_le (B := D.crossBands b) (D.rootEnd b) ((D.crossBands b).mate i)
  have hlen : (D.crossBands b).len ((D.crossBands b).mate i) = D.x a r :=
    (D.crossBands b).len_mate i
  have hroot0 : (D.crossHalves b).start (D.rootEnd b, false) =
      (D.crossBands b).start (D.rootEnd b) := add_zero _
  have hd' := toIcoMod_add_toIcoDiv_zsmul hL 0 (P - D.endStart (a, r))
  have hi0 := toIcoMod_add_toIcoDiv_zsmul hL 0
    ((D.crossBands b).start i - (D.crossBands b).start (D.rootEnd b))
  change (D.crossBands b).pos (D.rootEnd b) i + _ = D.endStart (a, r) - _ at hi0
  have ht : toIcoMod hL 0 (P - (D.crossHalves b).start (D.rootEnd b, false)) =
      (D.crossBands b).pos (D.rootEnd b) i + toIcoMod hL 0 (P - D.endStart (a, r)) := by
    rw [hroot0]
    refine (toIcoMod_eq_iff _).2 ⟨⟨by linarith, by linarith⟩,
      toIcoDiv hL 0 ((D.crossBands b).start i - (D.crossBands b).start (D.rootEnd b)) +
        toIcoDiv hL 0 (P - D.endStart (a, r)), ?_⟩
    rw [add_smul]
    linarith
  refine Bands.levelHeight_halve_pos hi ?_ ?_
  · exact lt_of_lt_of_eq (by linarith) ht.symm
  · refine lt_of_eq_of_lt ht ?_
    show _ < _ + D.x a r
    linarith

/-- At an unmarked vertex the height is zero only in the middle of the two ends of the root
band. -/
private theorem exists_middle_of_eq_zero (hd : d ∉ G.marked) (ht : t ∈ Set.Icc 0 (D.v d))
    (h : D.cross.height d t = 0) :
    ∃ a r, 0 < D.x a r ∧ cycleBase G.σ d = cycleBase G.σ a ∧
      IsAt G.σ D.v (cycleBase G.σ a) (D.endStart (a, r) + D.x a r / 2) (d, t) := by
  have hbm : cycleBase G.σ d ∉ G.marked := fun h => hd (cycleBase_mem_marked.1 h)
  obtain ⟨z, hz⟩ := Contour.exists_window_eq (B := D.crossHalves) (root := D.crossRoot) d t
  have hw := Contour.window_mem (B := D.crossHalves) (root := D.crossRoot) d t
  rw [cross, Contour.height_eq_levelHeight_window] at h
  generalize Contour.window D.crossHalves D.crossRoot d t = w at h hw hz
  rw [crossRoot_of_notMem hbm] at h hz
  obtain ⟨b, hb⟩ : ∃ b, cycleBase G.σ d = b := ⟨_, rfl⟩
  rw [hb] at h hz hw hbm ⊢
  set R := D.rootEnd b
  change coord G.σ D.v d + t =
    D.endStart R.1 + D.x R.1.1 R.1.2 / 2 + w + z • cycleLength G.σ D.v b at hz
  have hbR : cycleBase G.σ R.1.1 = b :=
    (cycleBase_eq R.2.2).symm.trans (hb ▸ cycleBase_cycleBase d)
  rcases hw.1.eq_or_lt with rfl | hw0
  · refine ⟨R.1.1, R.1.2, R.2.1, hbR.symm, ?_⟩
    rw [hbR]
    exact ⟨hb, ht, z, by simpa using hz⟩
  · have hM := ((D.crossBands b).levelHeight_mid R).2.2.2 w hw0 hw.2 h
    refine ⟨(G.mate R.1).1, (G.mate R.1).2, D.x_mate_pos R.2.1, ?_, ?_⟩
    · rw [mate_fst, cycleBase_mateDart, hbR]
    rw [mate_fst, cycleBase_mateDart, hbR, ← mate_fst, D.x_mate _ _ R.2.1]
    have hpe := toIcoMod_add_toIcoDiv_zsmul (D.crossBands b).L_pos 0
      ((D.crossBands b).start ((D.crossBands b).mate R) - (D.crossBands b).start R)
    change (D.crossBands b).pos R ((D.crossBands b).mate R) + _ =
      D.endStart (G.mate R.1) - D.endStart R.1 at hpe
    refine ⟨hb, ht, z - toIcoDiv (D.crossBands b).L_pos 0
      ((D.crossBands b).start ((D.crossBands b).mate R) - (D.crossBands b).start R), ?_⟩
    rw [sub_smul]
    show coord G.σ D.v d + t = D.endStart (G.mate R.1) + _ + _
    linarith

/-- No corner is at height zero. -/
theorem cross_corner_ne_zero (d : G.Dart) : D.cross.height d (D.v d) ≠ 0 := by
  by_cases hd : d ∈ G.marked
  · exact (cross_corner_pos hd).ne'
  · intro h
    obtain ⟨a, r, hr, hba, hat⟩ :=
      exists_middle_of_eq_zero hd ⟨(D.isLength_v.1 d).le, le_rfl⟩ h
    exact not_isAt_middle hr hba hat

/-- The start of a side is not at height zero. -/
theorem cross_start_ne_zero (d : G.Dart) : D.cross.height d 0 ≠ 0 := by
  have h := D.cross.height_shift (G.σ.symm d) 0
  rw [Equiv.apply_symm_apply, zero_add] at h
  rw [h]
  exact cross_corner_ne_zero _

/-- At an unmarked vertex there are two zeros within one turn. -/
theorem cross_two_zeros (hd : d ∉ G.marked) :
    ∃ t u : ℝ, t < u ∧ u < t + arcSum G.σ D.v d (G.steps d d) ∧
      D.cross.height d t = 0 ∧ D.cross.height d u = 0 := by
  obtain ⟨b, hb⟩ : ∃ b, cycleBase G.σ d = b := ⟨_, rfl⟩
  have hbm : b ∉ G.marked := hb ▸ fun h => hd (cycleBase_mem_marked.1 h)
  set R := D.rootEnd b
  obtain ⟨hz, h₀, h₁, -⟩ := (D.crossBands b).levelHeight_mid R
  have hL : cycleLength G.σ D.v b = arcSum G.σ D.v d (G.steps d d) :=
    cycleLength_eq_of_sameVertex (hb ▸ sameCycle_cycleBase d)
  have hroot : D.crossRoot b = (R, true) := crossRoot_of_notMem hbm
  refine ⟨(D.crossHalves b).start (D.crossRoot b) - coord G.σ D.v d,
    (D.crossHalves b).start (D.crossRoot b) - coord G.σ D.v d +
      (D.crossBands b).pos R ((D.crossBands b).mate R), by linarith, by linarith, ?_, ?_⟩
  · rw [cross, Contour.ofBands_height, hb, add_sub_cancel,
      ← add_zero ((D.crossHalves b).start (D.crossRoot b)),
      Contour.bandHeight_start_add le_rfl (cycleLength_pos D.isLength_v.1 b).le,
      Bands.levelHeight_zero]
  · rw [cross, Contour.ofBands_height, hb, ← add_assoc, add_sub_cancel,
      Contour.bandHeight_start_add h₀.le h₁.le, hroot]
    exact hz

/-- At a marked vertex the height goes up along the forward ends and down along the others. -/
theorem cross_height_interval (ha : a ∈ G.marked) (hr : 0 < D.x a r) (hu₀ : 0 ≤ u)
    (hu₁ : u ≤ D.x a r) :
    D.cross.height a (G.sideStart D.x (a, r) + u) =
      D.cross.height a (G.sideStart D.x (a, r)) + (if r ≤ G.valence a then u else -u) := by
  obtain ⟨b, hb⟩ : ∃ b, cycleBase G.σ a = b := ⟨_, rfl⟩
  have hbm : b ∈ G.marked := hb ▸ cycleBase_mem_marked.2 ha
  have hba : G.SameVertex b a := hb ▸ sameCycle_cycleBase a
  set k : (D.crossBands b).Index := (⟨(a, r), hr, hba⟩ : D.CrossEnd b)
  have hrootm : (D.rootEnd b).1.1 ∈ G.marked := (D.rootEnd b).2.2.mem_marked.1 hbm
  have hopen : ∀ h, (D.crossHalves b).IsOpener (D.crossRoot b) (k, h) ↔ r ≤ G.valence a := by
    intro h
    rw [crossRoot_of_mem hbm, Bands.isOpener_halve]
    exact ⟨le_valence_of_isOpener (D.isRootEnd_rootEnd b) hrootm,
      isOpener_of_le (D.rootEnd b) k (D.isRootEnd_rootEnd b) hrootm⟩
  have piece : ∀ (h : Bool) (v : ℝ), 0 ≤ v → v ≤ D.x a r / 2 →
      D.cross.height a (G.sideStart D.x (a, r) + ((D.crossBands b).halfOffset k h + v)) =
        D.cross.height a (G.sideStart D.x (a, r) + (D.crossBands b).halfOffset k h) +
          (if r ≤ G.valence a then v else -v) := by
    intro h v hv₀ hv₁
    rw [cross, Contour.ofBands_height, Contour.ofBands_height, hb,
      show coord G.σ D.v a + (G.sideStart D.x (a, r) + ((D.crossBands b).halfOffset k h + v)) =
        (D.crossHalves b).start (k, h) + v from by
          show _ = D.endStart (a, r) + _ + v
          rw [endStart]; ring,
      show coord G.σ D.v a + (G.sideStart D.x (a, r) + (D.crossBands b).halfOffset k h) =
        (D.crossHalves b).start (k, h) + 0 from by
          show _ = D.endStart (a, r) + _ + 0
          rw [endStart]; ring,
      Contour.bandHeight_start hv₀ hv₁, Contour.bandHeight_start le_rfl (half_pos hr).le, add_zero]
    split_ifs with hle
    · exact Bands.levelHeight_of_isOpener ((hopen h).2 hle) hv₀ hv₁
    · rw [Bands.levelHeight_of_not_isOpener (fun h' => hle ((hopen h).1 h')) hv₀ hv₁]
      rfl
  have h₁ : ∀ v, 0 ≤ v → v ≤ D.x a r / 2 →
      D.cross.height a (G.sideStart D.x (a, r) + v) =
        D.cross.height a (G.sideStart D.x (a, r)) + (if r ≤ G.valence a then v else -v) :=
    fun v hv₀ hv₁ => by simpa using piece false v hv₀ hv₁
  rcases le_total u (D.x a r / 2) with h | h
  · exact h₁ u hu₀ h
  · have h₂ := piece true (u - D.x a r / 2) (by linarith) (by linarith)
    simp only [Bands.halfOffset_true] at h₂
    change D.cross.height a (G.sideStart D.x (a, r) + (D.x a r / 2 + (u - D.x a r / 2))) =
      D.cross.height a (G.sideStart D.x (a, r) + D.x a r / 2) + _ at h₂
    rw [add_sub_cancel, h₁ _ (half_pos hr).le le_rfl] at h₂
    rw [h₂]
    split_ifs <;> ring

/-- At a marked vertex some gap of height zero is at an uncovered dart. -/
theorem exists_uncovered (ha : a ∈ G.marked) :
    ∃ c, G.SameVertex a c ∧ c ∈ G.marked ∧ ¬ G.IsCovered D.x c := by
  obtain ⟨b, hb⟩ : ∃ b, cycleBase G.σ a = b := ⟨_, rfl⟩
  have hba : G.SameVertex b a := hb ▸ sameCycle_cycleBase a
  have hm : (D.rootEnd b).1.1 ∈ G.marked :=
    (D.rootEnd b).2.2.mem_marked.1 (hb ▸ cycleBase_mem_marked.2 ha)
  exact ⟨_, hba.symm.trans (D.rootEnd b).2.2, hm, (D.isRootEnd_rootEnd b hm).2.1⟩

end FatMap.GluingData

end FatGraph

end Surface

end
