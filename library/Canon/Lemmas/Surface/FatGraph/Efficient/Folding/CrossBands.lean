/-
The bands of the chords round a vertex in gluing data.
-/
import Canon.Lemmas.Surface.Bands.Basic
import Canon.Lemmas.Surface.FatGraph.Efficient.Folding.Interval

/-!
# Bands of chords

Round a vertex the intervals of the chord ends cut the circle of the short sides, and the chords
match them into bands without crossings.  At a marked vertex the circle is cut at the puncture:
then the end whose free arc runs forward is the first one of every band, and the gap between the
two kinds of ends at an uncovered dart lies outside all bands.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.FatGraph.FatMap.GluingData.crossBands`: the bands at a vertex.
* `Surface.FatGraph.FatMap.GluingData.IsInside`: the chord ends inside a chord.
* `Surface.FatGraph.FatMap.GluingData.exists_isRootEnd`: the root at a vertex.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

namespace FatMap.GluingData

variable {G : FatGraph} {g : FatMap G G} (D : g.GluingData)

/-- The chord ends with weight at one vertex. -/
abbrev CrossEnd (b : G.Dart) : Type :=
  {e : G.Dart × ℕ // 0 < D.x e.1 e.2 ∧ G.SameVertex b e.1}

/-- The chord ends with weight at one vertex are finitely many. -/
instance instFiniteCrossEnd (b : G.Dart) : Finite (D.CrossEnd b) :=
  Finite.of_injective
    (fun e : D.CrossEnd b =>
      (⟨e.1.1, e.1.2, (D.isChordEnd e.2.1).2⟩ : (a : G.Dart) × Fin (G.keyBound a)))
    fun _ _ h => Subtype.ext (Prod.ext (congrArg Sigma.fst h)
      (congrArg (fun p : (a : G.Dart) × Fin (G.keyBound a) => (p.2 : ℕ)) h))

/-- The start of an interval on the line over the circle of its vertex. -/
def endStart (e : G.Dart × ℕ) : ℝ :=
  coord G.σ D.v e.1 + G.sideStart D.x e

/-- The distance from the end whose free arc runs forward to the other end of its chord. -/
def chordSpan (a : G.Dart) (r : ℕ) : ℝ :=
  arcSum G.σ D.v a r + G.sideStart D.x (G.mate (a, r)) - G.sideStart D.x (a, r)

/-- The chord end is inside the chord which starts with the key `r` at `a`. -/
def IsInside (a : G.Dart) (r : ℕ) (f : G.Dart × ℕ) : Prop :=
  ∃ m, (G.σ ^ m) a = f.1 ∧
    ((m = 0 ∧ f.2 < r) ∨ (0 < m ∧ m < r) ∨ (m = r ∧ G.keyBound a - r < f.2))

variable {D} {a b : G.Dart} {r s m : ℕ} {u : ℝ}

/-- The circle of a vertex has one length. -/
theorem cycleLength_eq_of_sameVertex (h : G.SameVertex b a) :
    cycleLength G.σ D.v b = arcSum G.σ D.v a (G.valence a) := by
  rw [cycleLength_eq h, cycleLength_σ]

/-- An offset along the sides of a vertex. -/
theorem toIcoMod_offset (hL : 0 < cycleLength G.σ D.v b) (hb : G.SameVertex b a) {p q : ℝ}
    (h₀ : 0 ≤ arcSum G.σ D.v a m + q - p)
    (h₁ : arcSum G.σ D.v a m + q - p < cycleLength G.σ D.v b) :
    toIcoMod hL 0 (coord G.σ D.v ((G.σ ^ m) a) + q - (coord G.σ D.v a + p)) =
      arcSum G.σ D.v a m + q - p := by
  obtain ⟨z, hz⟩ := exists_coord_pow (π := G.σ) (ℓ := D.v) a m
  rw [cycleLength_eq (sameCycle_cycleBase a), ← cycleLength_eq hb] at hz
  exact (toIcoMod_eq_iff _).2 ⟨⟨h₀, by linarith⟩, z, by rw [hz]; ring⟩

/-- An offset to an earlier place of the same side goes round the vertex. -/
theorem toIcoMod_offset_back (hL : 0 < cycleLength G.σ D.v b) {p q : ℝ}
    (h₀ : q < p) (hp : p ≤ D.v a) (hq : 0 ≤ q) (hv : D.v a ≤ cycleLength G.σ D.v b) :
    toIcoMod hL 0 (coord G.σ D.v a + q - (coord G.σ D.v a + p)) =
      cycleLength G.σ D.v b + q - p :=
  (toIcoMod_eq_iff _).2 ⟨⟨by linarith, by linarith⟩, -1, by simp; ring⟩

/-- A side fits into the circle of its vertex. -/
theorem arcSum_add_le (hb : G.SameVertex b a) (hm : m < G.valence a) :
    arcSum G.σ D.v a m + D.v ((G.σ ^ m) a) ≤ cycleLength G.σ D.v b := by
  rw [cycleLength_eq_of_sameVertex hb, ← arcSum_succ]
  exact arcSum_mono D.isLength_v.1 hm

/-- The offset between two intervals at a vertex. -/
theorem toIcoMod_endStart (hL : 0 < cycleLength G.σ D.v b) (hb : G.SameVertex b a)
    (hr : 0 < D.x a r) (hs : 0 < D.x ((G.σ ^ m) a) s) (hm : m < G.valence a) :
    toIcoMod hL 0 (D.endStart ((G.σ ^ m) a, s) - D.endStart (a, r)) =
      if m = 0 ∧ r < s then
        cycleLength G.σ D.v b + G.sideStart D.x (a, s) - G.sideStart D.x (a, r)
      else arcSum G.σ D.v a m + G.sideStart D.x ((G.σ ^ m) a, s) - G.sideStart D.x (a, r) := by
  have h₁ := D.sideStart_add_le a r
  have h₂ := D.sideStart_add_le ((G.σ ^ m) a) s
  have h₃ := D.sideStart_nonneg (a, r)
  have h₄ := D.sideStart_nonneg ((G.σ ^ m) a, s)
  have h₅ := arcSum_add_le (D := D) hb hm
  split_ifs with h
  · obtain ⟨rfl, hlt⟩ := h
    simp only [pow_zero, Equiv.Perm.one_apply, arcSum_zero, zero_add] at *
    have := D.sideStart_add_le_of_lt (a := a) hlt
    exact toIcoMod_offset_back hL (by linarith) (by linarith) h₄ h₅
  · refine toIcoMod_offset hL hb ?_ (by linarith)
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp only [pow_zero, Equiv.Perm.one_apply, arcSum_zero, zero_add, true_and, not_lt] at *
      rcases h.eq_or_lt with rfl | hlt
      · simp
      · linarith [D.sideStart_add_le_of_lt (a := a) hlt]
    · have := arcSum_mono (π := G.σ) (d := a) D.isLength_v.1 hm0
      rw [arcSum_one] at this
      linarith

/-- The two ends of a chord with key up to the valence. -/
theorem mate_of_le (h : r ≤ G.valence a) : G.mate (a, r) = ((G.σ ^ r) a, G.keyBound a - r) :=
  Prod.ext (mateDart_of_le h) (mate_snd _)

/-- At an unmarked vertex keys are below the valence. -/
theorem lt_valence_of_notMem (hr : 0 < D.x a r) (ha : a ∉ G.marked) : r < G.valence a :=
  keyBound_of_notMem ha ▸ (D.isChordEnd hr).2

/-- The span of a chord is the offset of its far end. -/
theorem toIcoMod_chordSpan (hL : 0 < cycleLength G.σ D.v b) (hb : G.SameVertex b a)
    (hr : 0 < D.x a r) (hle : r ≤ G.valence a) :
    toIcoMod hL 0 (D.endStart (G.mate (a, r)) - D.endStart (a, r)) = D.chordSpan a r := by
  have hμ := D.x_mate_pos hr
  have h0 : 0 < r := (D.isChordEnd hr).1
  rw [chordSpan]
  rw [mate_of_le hle] at hμ ⊢
  rcases hle.eq_or_lt with rfl | hlt
  · have ha : a ∈ G.marked := not_not.1 fun ha => (lt_valence_of_notMem hr ha).false
    have hk := keyBound_of_mem ha
    rw [σ_pow_valence] at hμ ⊢
    have := toIcoMod_endStart (m := 0) hL hb hr (by simpa using hμ) (valence_pos a)
    simp only [pow_zero, Equiv.Perm.one_apply] at this
    rw [this, if_pos ⟨trivial, by omega⟩, cycleLength_eq_of_sameVertex hb]
  · rw [toIcoMod_endStart hL hb hr hμ hlt, if_neg fun h => h0.ne' h.1]

/-- An end before the far end of a chord is inside it. -/
theorem isInside_of_lt (hL : 0 < cycleLength G.σ D.v b) (hb : G.SameVertex b a)
    (hr : 0 < D.x a r) (hle : r ≤ G.valence a) (hm : m < G.valence a)
    (hs : 0 < D.x ((G.σ ^ m) a) s) (hne : ((G.σ ^ m) a, s) ≠ (a, r))
    (hlt : toIcoMod hL 0 (D.endStart ((G.σ ^ m) a, s) - D.endStart (a, r)) < D.chordSpan a r) :
    IsInside a r ((G.σ ^ m) a, s) := by
  rw [toIcoMod_endStart hL hb hr hs hm, chordSpan, mate_of_le hle] at hlt
  have hf₀ := D.sideStart_nonneg ((G.σ ^ m) a, s)
  have hμle := D.sideStart_add_le ((G.σ ^ r) a) (G.keyBound a - r)
  have hμ := D.x_mate_pos hr
  rw [mate_of_le hle] at hμ
  have key : G.sideStart D.x ((G.σ ^ r) a, s) <
      G.sideStart D.x ((G.σ ^ r) a, G.keyBound a - r) → G.keyBound a - r < s := fun h => by
    rcases lt_trichotomy (G.keyBound a - r) s with h' | h' | h'
    · exact h'
    · exact absurd h (h' ▸ _root_.lt_irrefl _)
    · linarith [D.sideStart_add_le_of_lt (a := (G.σ ^ r) a) h', D.x_nonneg ((G.σ ^ r) a)
        (G.keyBound a - r)]
  split_ifs at hlt with h
  · obtain ⟨rfl, hrs⟩ := h
    simp only [pow_zero, Equiv.Perm.one_apply] at *
    rcases hle.eq_or_lt with rfl | hlt'
    · refine ⟨G.valence a, σ_pow_valence a, Or.inr (Or.inr ⟨rfl, key ?_⟩)⟩
      rw [σ_pow_valence] at hlt ⊢
      rw [cycleLength_eq_of_sameVertex hb] at hlt
      linarith
    · exfalso
      linarith [arcSum_add_le (D := D) hb hlt', D.sideStart_nonneg (a, r)]
  · rcases Nat.eq_zero_or_pos m with rfl | hm0
    · refine ⟨0, rfl, Or.inl ⟨rfl, ?_⟩⟩
      simp only [true_and, not_lt] at h
      refine lt_of_le_of_ne h fun e => hne ?_
      simp only at e
      simp [e]
    rcases lt_trichotomy m r with hmr | rfl | hmr
    · exact ⟨m, rfl, Or.inr (Or.inl ⟨hm0, hmr⟩)⟩
    · exact ⟨m, rfl, Or.inr (Or.inr ⟨rfl, key (by linarith)⟩)⟩
    · exfalso
      have := arcSum_mono (π := G.σ) (d := a) D.isLength_v.1 (show r + 1 ≤ m from hmr)
      rw [arcSum_succ] at this
      linarith

/-- An end inside a chord comes before its far end. -/
theorem lt_of_isInside (hL : 0 < cycleLength G.σ D.v b) (hb : G.SameVertex b a)
    (hr : 0 < D.x a r) (hle : r ≤ G.valence a) {f : G.Dart × ℕ} (hf : 0 < D.x f.1 f.2)
    (h : IsInside a r f) :
    toIcoMod hL 0 (D.endStart f - D.endStart (a, r)) < D.chordSpan a r := by
  obtain ⟨c, s⟩ := f
  obtain ⟨m, hm, h⟩ := h
  simp only at hm hf h
  subst hm
  have hr1 := D.sideStart_add_le a r
  have hμ0 := D.sideStart_nonneg (G.mate (a, r))
  have hr0 : 0 < r := (D.isChordEnd hr).1
  have hfle := D.sideStart_add_le ((G.σ ^ m) a) s
  rw [chordSpan]
  rcases h with ⟨rfl, hsr⟩ | ⟨hm0, hmr⟩ | ⟨rfl, hks⟩
  · rw [toIcoMod_endStart hL hb hr hf (valence_pos a), if_neg fun h => _root_.lt_asymm hsr h.2]
    have := arcSum_mono (π := G.σ) (d := a) D.isLength_v.1 hr0
    simp only [arcSum_one, arcSum_zero, pow_zero, Equiv.Perm.one_apply, zero_add] at *
    linarith
  · rw [toIcoMod_endStart hL hb hr hf (hmr.trans_le hle), if_neg fun h => hm0.ne' h.1]
    have := arcSum_mono (π := G.σ) (d := a) D.isLength_v.1 (show m + 1 ≤ r from hmr)
    rw [arcSum_succ] at this
    linarith
  · have hlt := D.sideStart_add_le_of_lt (a := (G.σ ^ m) a) hks
    rw [mate_of_le hle]
    rcases hle.eq_or_lt with rfl | hlt'
    · have ha : a ∈ G.marked := not_not.1 fun ha => (lt_valence_of_notMem hr ha).false
      have hk := keyBound_of_mem ha
      rw [σ_pow_valence] at hlt hf ⊢
      have := toIcoMod_endStart (m := 0) hL hb hr (by simpa using hf) (valence_pos a)
      simp only [pow_zero, Equiv.Perm.one_apply] at this
      rw [this, if_pos ⟨trivial, by omega⟩, cycleLength_eq_of_sameVertex hb]
      linarith
    · rw [toIcoMod_endStart hL hb hr hf hlt', if_neg fun h => hr0.ne' h.1]
      linarith

/-- An end inside a chord has the other end of its chord inside it. -/
theorem IsInside.mate (hr : 0 < D.x a r) (hle : r ≤ G.valence a) {f : G.Dart × ℕ}
    (hf : 0 < D.x f.1 f.2) (h : IsInside a r f) : IsInside a r (G.mate f) := by
  obtain ⟨c, s⟩ := f
  obtain ⟨m, hm, h⟩ := h
  simp only at hm hf h
  subst hm
  obtain ⟨hs0, hsK⟩ : 0 < s ∧ s < G.keyBound a :=
    ⟨(D.isChordEnd hf).1, by
      have := (D.isChordEnd hf).2
      rwa [keyBound_eq_of_sameVertex (sameVertex_σ_pow a m)] at this⟩
  have hN := valence_σ_pow a m
  have hK := keyBound_eq_of_sameVertex (sameVertex_σ_pow a m)
  have hmem : (G.σ ^ m) a ∈ G.marked ↔ a ∈ G.marked := (sameVertex_σ_pow a m).mem_marked.symm
  have hadd : ∀ k, (G.σ ^ k) ((G.σ ^ m) a) = (G.σ ^ (k + m)) a := fun k => by
    rw [pow_add, Equiv.Perm.mul_apply]
  have hback : ∀ k, G.valence a ≤ k → (G.σ ^ k) a = (G.σ ^ (k - G.valence a)) a := fun k hk => by
    conv_lhs => rw [← Nat.sub_add_cancel hk, σ_pow_add_valence]
  by_cases hsN : s ≤ G.valence a
  · -- the end with the forward free arc
    have e : G.mate ((G.σ ^ m) a, s) = ((G.σ ^ (s + m)) a, G.keyBound a - s) := by
      rw [mate_of_le (hN.symm ▸ hsN), hadd, hK]
    rw [e]
    have wrap : a ∉ G.marked → G.valence a ≤ m + s →
        m ≤ r → IsInside a r ((G.σ ^ (s + m)) a, G.keyBound a - s) := fun ha hw hmr => by
      have hk := keyBound_of_notMem ha
      have := lt_valence_of_notMem hr ha
      refine ⟨s + m - G.valence a, (hback _ (by omega)).symm, ?_⟩
      rcases Nat.eq_zero_or_pos (s + m - G.valence a) with h0 | h0
      · exact Or.inl ⟨h0, by simp only; omega⟩
      · exact Or.inr (Or.inl ⟨h0, by omega⟩)
    rcases h with ⟨rfl, hsr⟩ | ⟨hm0, hmr⟩ | ⟨rfl, hks⟩
    · exact ⟨s, rfl, Or.inr (Or.inl ⟨hs0, hsr⟩)⟩
    · rcases D.noncrossing a r m s hr hf hle hsN hm0 hmr with h' | ⟨ha, h'⟩
      · rcases h'.eq_or_lt with h'' | h''
        · exact ⟨s + m, rfl, Or.inr (Or.inr ⟨by omega, by simp only; omega⟩)⟩
        · exact ⟨s + m, rfl, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
      · exact wrap ha h' hmr.le
    · by_cases ha : a ∈ G.marked
      · have := keyBound_of_mem ha
        omega
      · have := keyBound_of_notMem ha
        exact wrap ha (by omega) le_rfl
  · -- the end with the backward free arc
    rw [not_le] at hsN
    have ha : a ∈ G.marked := not_not.1 fun ha =>
      absurd (keyBound_of_notMem ha ▸ hsK) (not_lt.2 hsN.le)
    have hk := keyBound_of_mem ha
    have e : G.mate ((G.σ ^ m) a, s) = ((G.σ ^ (s - 1 + m)) a, G.keyBound a - s) := by
      refine Prod.ext ?_ (by rw [mate_snd, hK])
      rw [mate_fst, mateDart_of_lt (hmem.2 ha) (hN.symm ▸ hsN), hadd]
    rw [e]
    have hs' : G.keyBound a - s ≤ G.valence a := by omega
    rcases h with ⟨rfl, hsr⟩ | h
    · omega
    have hm0 : 0 < m := by
      rcases h with h | ⟨h, -⟩
      exacts [h.1, h ▸ (D.isChordEnd hr).1]
    by_cases hcase : G.keyBound a - s ≤ m
    · have hmle : m ≤ r := by rcases h with h | h <;> omega
      refine ⟨m - (G.keyBound a - s), ?_, ?_⟩
      · show _ = (G.σ ^ (s - 1 + m)) a
        rw [hback (s - 1 + m) (by omega), hback (s - 1 + m - G.valence a) (by omega)]
        congr 2
        omega
      · rcases Nat.eq_zero_or_pos (m - (G.keyBound a - s)) with h0 | h0
        · exact Or.inl ⟨h0, by simp only; omega⟩
        · exact Or.inr (Or.inl ⟨h0, by omega⟩)
    · exfalso
      obtain ⟨hm', hmr⟩ : m < G.valence a ∧ m < r := by rcases h with h | h <;> omega
      have hfm := D.x_mate_pos hf
      rw [e, hback _ (by omega)] at hfm
      simp only at hfm
      have hpos : 0 < D.x ((G.σ ^ (G.keyBound a - s - m))
          ((G.σ ^ (s - 1 + m - G.valence a)) a)) r := by
        rwa [← Equiv.Perm.mul_apply, ← pow_add,
          show G.keyBound a - s - m + (s - 1 + m - G.valence a) = G.valence a by omega,
          σ_pow_valence]
      rcases D.noncrossing _ _ _ _ hfm hpos (by rw [valence_σ_pow]; exact hs')
        (by rw [valence_σ_pow]; exact hle) (by omega) (by omega) with h' | ⟨h', -⟩
      · omega
      · exact h' ((sameVertex_σ_pow a _).mem_marked.1 ha)

variable (D) in
/-- The bands of the chords at a vertex. -/
abbrev crossBands (b : G.Dart) : Bands (cycleLength G.σ D.v b) where
  Index := D.CrossEnd b
  fintypeIndex := Fintype.ofFinite _
  L_pos := cycleLength_pos D.isLength_v.1 b
  start e := D.endStart e.1
  len e := D.x e.1.1 e.1.2
  mate e := ⟨G.mate e.1, D.x_mate_pos e.2.1, e.2.2.trans (sameVertex_mateDart e.1)⟩
  len_pos e := e.2.1
  mate_mate e := Subtype.ext (mate_mate (D.isChordEnd e.2.1))
  mate_ne e h := by
    obtain ⟨⟨a, r⟩, hx, hbe⟩ := e
    have h' : G.mate (a, r) = (a, r) := congrArg Subtype.val h
    have h₁ : G.mateDart (a, r) = a := congrArg Prod.fst h'
    have h₂ : G.keyBound a - r = r := congrArg Prod.snd h'
    by_cases ha : a ∈ G.marked
    · have := keyBound_of_mem ha
      omega
    · have hr := lt_valence_of_notMem hx ha
      rw [mateDart_of_le hr.le] at h₁
      refine pow_ne_pow (D.isChordEnd hx).1 (by rw [Nat.zero_add]; exact hr) ?_
      simpa using h₁.symm
  len_mate e := D.x_mate _ _ e.2.1
  exists_mem t := by
    have hL := cycleLength_pos (π := G.σ) D.isLength_v.1 b
    have hLb := cycleLength_eq (ℓ := D.v) (sameCycle_cycleBase (π := G.σ) b)
    have hu := toIcoMod_mem_Ico' hL t
    obtain ⟨d, hd, h₀, h₁⟩ := exists_arc D.isLength_v.1 (cycleBase_cycleBase b) hu.1
      (by rw [hLb]; simpa using hu.2)
    obtain ⟨r, hr, h₂, h₃⟩ := D.exists_interval (a := d) (u := toIcoMod hL 0 t - coord G.σ D.v d)
      (by linarith) (by linarith)
    have hbd := sameCycle_cycleBase (π := G.σ) d
    rw [hd] at hbd
    refine ⟨⟨(d, r), hr, (sameCycle_cycleBase (π := G.σ) b).symm.trans hbd⟩, ?_⟩
    have he : toIcoMod hL 0 (t - D.endStart (d, r)) =
        toIcoMod hL 0 t - coord G.σ D.v d - G.sideStart D.x (d, r) := by
      have := coord_add_le (π := G.σ) D.isLength_v.1 d
      rw [hd, hLb] at this
      refine (toIcoMod_eq_iff _).2 ⟨⟨by linarith, by
        linarith [coord_nonneg (π := G.σ) D.isLength_v.1 d, D.sideStart_nonneg (d, r)]⟩,
        toIcoDiv hL 0 t, ?_⟩
      have := toIcoMod_add_toIcoDiv_zsmul hL 0 t
      rw [endStart]
      linarith
    rw [he]
    linarith
  disjoint e f hne := by
    obtain ⟨⟨a, r⟩, hr, hb⟩ := e
    obtain ⟨⟨c, s⟩, hs, hc⟩ := f
    obtain ⟨m, hm, rfl⟩ := exists_pow_lt_valence (hb.symm.trans hc)
    rw [toIcoMod_endStart (cycleLength_pos D.isLength_v.1 b) hb hr hs hm]
    split_ifs with h
    · obtain ⟨rfl, hlt⟩ := h
      have := arcSum_add_le (D := D) hb hm
      simp only [arcSum_zero, pow_zero, Equiv.Perm.one_apply, zero_add] at *
      linarith [D.sideStart_add_le a r, D.sideStart_nonneg (a, s)]
    · rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp only [true_and, not_lt] at h
        have hlt : s < r := lt_of_le_of_ne h fun e => hne (by simp [e])
        have := D.sideStart_add_le_of_lt (a := a) hlt
        simp only [arcSum_zero, pow_zero, Equiv.Perm.one_apply, zero_add]
        linarith
      · have := arcSum_mono (π := G.σ) (d := a) D.isLength_v.1 hm0
        rw [arcSum_one] at this
        linarith [D.sideStart_add_le a r, D.sideStart_nonneg ((G.σ ^ m) a, s)]
  noncrossing := by
    intro e
    obtain ⟨k, hk, hle⟩ : ∃ k : D.CrossEnd b, (k = e ∨ k =
        ⟨G.mate e.1, D.x_mate_pos e.2.1, e.2.2.trans (sameVertex_mateDart e.1)⟩) ∧
        k.1.2 ≤ G.valence k.1.1 := by
      by_cases h : e.1.2 ≤ G.valence e.1.1
      · exact ⟨e, Or.inl rfl, h⟩
      · refine ⟨_, Or.inr rfl, ?_⟩
        have ha : e.1.1 ∈ G.marked :=
          not_not.1 fun ha => h (lt_valence_of_notMem e.2.1 ha).le
        show (G.mate e.1).2 ≤ G.valence (G.mateDart e.1)
        rw [valence_eq_of_sameVertex (sameVertex_mateDart e.1)]
        exact ((D.isChordEnd e.2.1).mate_snd_le_iff ha).2 (not_le.1 h)
    refine ⟨k, hk, fun f hne hlt => ?_⟩
    obtain ⟨⟨a, r⟩, hr, hb⟩ := k
    obtain ⟨⟨c, s⟩, hs, hc⟩ := f
    obtain ⟨m, hm, rfl⟩ := exists_pow_lt_valence (hb.symm.trans hc)
    have hL := cycleLength_pos (π := G.σ) D.isLength_v.1 b
    rw [toIcoMod_chordSpan hL hb hr hle] at hlt ⊢
    exact lt_of_isInside hL hb hr hle (D.x_mate_pos hs)
      ((isInside_of_lt hL hb hr hle hm hs (fun h => hne (Subtype.ext h)) hlt).mate hr hle hs)

variable (D) in
/-- At a marked vertex a root end has the free arc running forward from an uncovered dart, none
longer at that dart. -/
def IsRootEnd (e : G.Dart × ℕ) : Prop :=
  e.1 ∈ G.marked → e.2 ≤ G.valence e.1 ∧ ¬ G.IsCovered D.x e.1 ∧
    ∀ k, e.2 < k → k ≤ G.valence e.1 → D.x e.1 k = 0

/-- Every vertex has a root end. -/
theorem exists_isRootEnd (b : G.Dart) : ∃ e : D.CrossEnd b, D.IsRootEnd e.1 := by
  obtain ⟨r, hr, -, -⟩ := D.exists_interval (a := b) le_rfl (D.isLength_v.1 b)
  by_cases hb : b ∈ G.marked
  · have hne : ∃ e : D.CrossEnd b, e.1.2 ≤ G.valence e.1.1 := by
      by_cases h : r ≤ G.valence b
      · exact ⟨⟨(b, r), hr, SameVertex.refl G b⟩, h⟩
      · refine ⟨⟨G.mate (b, r), D.x_mate_pos hr, sameVertex_mateDart (b, r)⟩, ?_⟩
        show (G.mate (b, r)).2 ≤ G.valence (G.mateDart (b, r))
        rw [valence_eq_of_sameVertex (sameVertex_mateDart (b, r))]
        exact ((D.isChordEnd hr).mate_snd_le_iff hb).2 (not_le.1 h)
    have hfin : {e : D.CrossEnd b | e.1.2 ≤ G.valence e.1.1}.Finite := Set.toFinite _
    obtain ⟨⟨⟨a, k⟩, hk, hba⟩, hka, hmax⟩ :=
      Set.exists_max_image _ (fun e : D.CrossEnd b => e.1.2) hfin hne
    have ha : a ∈ G.marked := hba.mem_marked.1 hb
    refine ⟨⟨(a, k), hk, hba⟩, fun _ => ⟨hka, ?_, fun j hj hj' => ?_⟩⟩
    · rintro ⟨c, i, q, hca, hi, hiq, hq, hx⟩
      have hcb : G.SameVertex b c := hba.trans (hca ▸ (sameVertex_σ_pow c i).symm)
      subst hca
      rcases D.noncrossing c q i k hx hk hq
        (valence_σ_pow c i ▸ hka) hi hiq with h | ⟨h, -⟩
      · have := hmax ⟨(c, q), hx, hcb⟩ hq
        simp only at this
        omega
      · exact h (hcb.mem_marked.1 hb)
    · by_contra h
      have := hmax ⟨(a, j), lt_of_le_of_ne (D.x_nonneg _ _) (Ne.symm h), hba⟩ hj'
      simp only at this hj
      omega
  · exact ⟨⟨(b, r), hr, SameVertex.refl G b⟩, fun h => absurd h hb⟩

/-- Seen from a root, a chord starts with its forward end. -/
theorem isOpener_of_le (root e : (D.crossBands b).Index) (hroot : D.IsRootEnd root.1)
    (hm : root.1.1 ∈ G.marked) (hle : e.1.2 ≤ G.valence e.1.1) :
    (D.crossBands b).IsOpener root e := by
  rcases eq_or_ne root e with rfl | hne
  · exact Bands.isOpener_root root
  obtain ⟨hrN, hcov, hmax⟩ := hroot hm
  obtain ⟨⟨a, r⟩, hr, hb⟩ := e
  obtain ⟨⟨a₀, k⟩, hk, hb₀⟩ := root
  obtain ⟨m, hm', rfl⟩ := exists_pow_lt_valence (hb.symm.trans hb₀)
  simp only [valence_σ_pow] at hrN hcov hmax hle hm
  have ha : a ∈ G.marked := (sameVertex_σ_pow a m).mem_marked.2 hm
  have hK := keyBound_of_mem ha
  refine Bands.isOpener_of_offset (fun h => ?_) (le_of_not_gt fun h => ?_)
  · have h' : G.keyBound a - r = k :=
      congrArg Prod.snd (congrArg (fun f : D.CrossEnd b => f.1) h)
    omega
  · have hL := cycleLength_pos (π := G.σ) D.isLength_v.1 b
    change toIcoMod hL 0 (D.endStart ((G.σ ^ m) a, k) - D.endStart (a, r)) <
      toIcoMod hL 0 (D.endStart (G.mate (a, r)) - D.endStart (a, r)) at h
    rw [toIcoMod_chordSpan hL hb hr hle] at h
    obtain ⟨j, hj, hcase⟩ :=
      isInside_of_lt hL hb hr hle hm' hk (fun e => hne (Subtype.ext e)) h
    simp only at hj hcase
    rcases hcase with ⟨rfl, hlt'⟩ | ⟨hj0, hjr⟩ | ⟨rfl, hkk⟩
    · rw [pow_zero, Equiv.Perm.one_apply] at hj
      rw [← hj] at hmax
      exact hr.ne' (hmax r hlt' hle)
    · exact hcov ⟨a, j, r, hj, hj0, hjr, hle, hr⟩
    · omega

/-- Seen from a root at a marked vertex, the first ends are those with the free arc forward. -/
theorem le_valence_of_isOpener {root e : (D.crossBands b).Index} (hroot : D.IsRootEnd root.1)
    (hm : root.1.1 ∈ G.marked) (h : (D.crossBands b).IsOpener root e) :
    e.1.2 ≤ G.valence e.1.1 := by
  by_contra hlt
  have ha : e.1.1 ∈ G.marked := (root.2.2.symm.trans e.2.2).mem_marked.1 hm
  refine Bands.isOpener_mate_iff.1 (isOpener_of_le root ((D.crossBands b).mate e) hroot hm ?_) h
  show (G.mate e.1).2 ≤ G.valence (G.mateDart e.1)
  rw [valence_eq_of_sameVertex (sameVertex_mateDart e.1)]
  exact ((D.isChordEnd e.2.1).mate_snd_le_iff ha).2 (not_le.1 hlt)

/-- The gap at an uncovered dart of a marked vertex lies strictly within its side. -/
theorem gap_lt (ha : a ∈ G.marked) (hcov : ¬ G.IsCovered D.x a) :
    G.sideStart D.x (a, G.valence a) < D.v a := by
  obtain ⟨c, i, q, hca, hiq, hq, hx⟩ := D.exists_over_corner a ha
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [pow_zero, Equiv.Perm.one_apply] at hca
    subst hca
    have := D.sideStart_add_le c q
    rcases hq.eq_or_lt with rfl | hlt
    · linarith
    · linarith [D.sideStart_add_le_of_lt (a := c) hlt, D.x_nonneg c (G.valence c)]
  · exact absurd ⟨c, i, q, hca, hi, hiq, hq, hx⟩ hcov

/-- The gap at an uncovered dart between the two kinds of chord ends is outside every chord. -/
theorem gap_offset (hL : 0 < cycleLength G.σ D.v b) (hb : G.SameVertex b a) (ha : a ∈ G.marked)
    (hr : 0 < D.x a r) (hle : r ≤ G.valence a) (hm : m < G.valence a)
    (hcov : ¬ G.IsCovered D.x ((G.σ ^ m) a)) :
    let δ := toIcoMod hL 0 (coord G.σ D.v ((G.σ ^ m) a) +
      G.sideStart D.x ((G.σ ^ m) a, G.valence a) - D.endStart (a, r))
    δ = 0 ∨ D.chordSpan a r + D.x a r ≤ δ := by
  intro δ
  have hK := keyBound_of_mem ha
  have hr1 := D.sideStart_add_le a r
  have hr0 := D.sideStart_nonneg (a, r)
  have hg0 := D.sideStart_nonneg ((G.σ ^ m) a, G.valence a)
  have hg1 := D.sideStart_add_le ((G.σ ^ m) a) (G.valence a)
  have hg2 := D.x_nonneg ((G.σ ^ m) a) (G.valence a)
  have hfit := arcSum_add_le (D := D) hb hm
  have hμ := D.x_mate a r hr
  have hμle := D.sideStart_add_le (G.mate (a, r)).1 (G.mate (a, r)).2
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp only [δ, pow_zero, Equiv.Perm.one_apply, endStart, arcSum_zero, zero_add] at *
    have hgr : G.sideStart D.x (a, G.valence a) ≤ G.sideStart D.x (a, r) := by
      rcases hle.eq_or_lt with rfl | h
      · exact le_rfl
      · linarith [D.sideStart_add_le_of_lt (a := a) h]
    rcases hgr.eq_or_lt with e | hlt
    · exact Or.inl (by rw [e, sub_self, toIcoMod_apply_left])
    refine Or.inr ?_
    rw [toIcoMod_offset_back hL hlt (by linarith) hg0 hfit]
    rcases hle.eq_or_lt with rfl | hlt'
    · exact absurd hlt (_root_.lt_irrefl _)
    · rw [chordSpan]
      rw [mate_of_le hle] at hμ hμle ⊢
      linarith [arcSum_add_le (D := D) hb hlt']
  have hgap : G.sideStart D.x ((G.σ ^ m) a, G.valence a) < D.v ((G.σ ^ m) a) := by
    have := gap_lt ((sameVertex_σ_pow a m).mem_marked.1 ha) hcov
    rwa [valence_σ_pow] at this
  have hδ : δ = arcSum G.σ D.v a m + G.sideStart D.x ((G.σ ^ m) a, G.valence a) -
      G.sideStart D.x (a, r) := by
    have := arcSum_mono (π := G.σ) (d := a) D.isLength_v.1 hm0
    rw [arcSum_one] at this
    exact toIcoMod_offset hL hb (by linarith [D.x_nonneg a r]) (by linarith)
  refine Or.inr ?_
  rw [hδ, chordSpan]
  rw [mate_of_le hle] at hμ hμle ⊢
  rcases lt_trichotomy m r with h | rfl | h
  · exact absurd ⟨a, m, r, rfl, hm0, h, hle, hr⟩ hcov
  · have := D.sideStart_add_le_of_lt (a := (G.σ ^ m) a)
      (show G.valence a < G.keyBound a - m by omega)
    linarith
  · have := arcSum_mono (π := G.σ) (d := a) D.isLength_v.1 (show r + 1 ≤ m from h)
    rw [arcSum_succ] at this
    linarith

/-- A corner within the free arc of a chord is strictly inside it. -/
theorem corner_offset (hL : 0 < cycleLength G.σ D.v b) (hb : G.SameVertex b a)
    (hr : 0 < D.x a r) (hle : r ≤ G.valence a) (hm : m < r) :
    let δ := toIcoMod hL 0 (coord G.σ D.v ((G.σ ^ m) a) + D.v ((G.σ ^ m) a) - D.endStart (a, r))
    0 < δ ∧ δ < D.chordSpan a r + D.x a r := by
  intro δ
  have hr1 := D.sideStart_add_le a r
  have hfit := arcSum_add_le (D := D) hb (hm.trans_le hle)
  have h1 := arcSum_mono (π := G.σ) (d := a) D.isLength_v.1 (show 1 ≤ m + 1 by omega)
  rw [arcSum_one, arcSum_succ] at h1
  have h2 := arcSum_mono (π := G.σ) (d := a) D.isLength_v.1 (show m + 1 ≤ r from hm)
  rw [arcSum_succ] at h2
  have hμ := D.sideStart_nonneg (G.mate (a, r))
  obtain hlt | heq := (show arcSum G.σ D.v a m + D.v ((G.σ ^ m) a) - G.sideStart D.x (a, r) ≤
    cycleLength G.σ D.v b by linarith [D.sideStart_nonneg (a, r)]).lt_or_eq
  · rw [show δ = _ from toIcoMod_offset hL hb (by linarith) hlt]
    rw [chordSpan]
    exact ⟨by linarith, by linarith⟩
  · exfalso
    have h0 : G.sideStart D.x (a, r) = 0 := by linarith [D.sideStart_nonneg (a, r)]
    by_cases ha : a ∈ G.marked
    · have hlt : r < G.keyBound a - r := by
        have := keyBound_of_mem ha
        omega
      rcases hle.eq_or_lt with rfl | hrlt
      · have := D.sideStart_add_le_of_lt (a := a) hlt
        have hμ' := D.x_mate_pos hr
        rw [mate_of_le le_rfl, σ_pow_valence] at hμ'
        linarith [D.sideStart_nonneg (a, G.keyBound a - G.valence a)]
      · linarith [arcSum_add_le (D := D) hb hrlt, D.isLength_v.1 ((G.σ ^ r) a)]
    · linarith [arcSum_add_le (D := D) hb (lt_valence_of_notMem hr ha),
        D.isLength_v.1 ((G.σ ^ r) a)]

end FatMap.GluingData

end FatGraph

end Surface

end
