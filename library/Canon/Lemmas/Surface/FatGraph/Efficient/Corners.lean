/-
The turns at corners and the folding of neighbouring strands.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Items
import Canon.Lemmas.Surface.FatGraph.Efficient.Legal
import Canon.Lemmas.Surface.FatGraph.SubdivideGrowth

/-!
# Corners

The corner after a dart at its vertex is the chord end with key one, which crosses no other chord.

* `Surface.FatGraph.IsNoncrossing.union_corners`: corners may be added to chords without
  crossings.
* `Surface.FatGraph.FatMap.isLtSucc_of_cornerTurn`: a degenerate corner folds neighbours.
* `Surface.FatGraph.FatMap.isLtSucc_step`: folded neighbours whose turns agree continue with
  folded neighbours.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

/-- The chord ends across the corners. -/
def cornerEnds (G : FatGraph) : Set (G.Dart × ℕ) :=
  {e | ∃ a, e = (a, 1) ∨ e = G.mate (a, 1)}

theorem mateDart_one (a : G.Dart) : G.mateDart (a, 1) = G.σ a := by
  rw [mateDart_of_le (valence_pos a), pow_one]

/-- Corners cross nothing. -/
theorem IsNoncrossing.union_corners {E : Set (G.Dart × ℕ)} (hE : G.IsNoncrossing E) :
    G.IsNoncrossing (E ∪ G.cornerEnds) := by
  -- the keys of corners up to the valence are one or one less than the valence
  have key : ∀ {a : G.Dart} {r : ℕ}, (a, r) ∈ G.cornerEnds → r ≤ G.valence a →
      r = 1 ∨ (a ∉ G.marked ∧ r + 1 = G.valence a) ∨ r = 0 := by
    rintro a r ⟨b, h | h⟩ hr
    · exact Or.inl (congrArg Prod.snd h)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have hv : G.valence (G.mateDart (b, 1)) = G.valence b :=
        valence_eq_of_sameVertex (sameVertex_mateDart (b, 1))
      have hbm : (G.mateDart (b, 1) ∈ G.marked ↔ b ∈ G.marked) :=
        (sameVertex_mateDart (b, 1)).mem_marked.symm
      by_cases hb : b ∈ G.marked
      · have := keyBound_of_mem hb
        have := valence_pos b
        dsimp only at *
        omega
      · have := keyBound_of_notMem hb
        have := valence_pos b
        by_cases h1 : G.valence b = 1
        · exact Or.inr (Or.inr (by simp only; omega))
        · exact Or.inr (Or.inl ⟨fun h' => hb (hbm.1 h'), by simp only; omega⟩)
  intro a r i s ha hs hr hsN hi hir
  have hval : G.valence ((G.σ ^ i) a) = G.valence a := valence_σ_pow a i
  have hmk : ((G.σ ^ i) a ∈ G.marked ↔ a ∈ G.marked) := (sameVertex_σ_pow a i).mem_marked.symm
  rcases ha with ha | ha
  · rcases hs with hs | hs
    · exact hE a r i s ha hs hr hsN hi hir
    · rcases key hs (hval.symm ▸ hsN) with h | ⟨h₁, h₂⟩ | h
      · exact Or.inl (by omega)
      · exact Or.inr ⟨fun h' => h₁ (hmk.2 h'), by omega⟩
      · exact Or.inl (by omega)
  · rcases key ha hr with h | ⟨h₁, h₂⟩ | h
    · omega
    · by_cases hle : i + s ≤ r
      · exact Or.inl hle
      · exact Or.inr ⟨h₁, by omega⟩
    · omega

namespace FatMap

/-- An unmarked vertex of a tight map has two darts at least. -/
theorem IsTight.two_le_valence {g : FatMap G H} (ht : g.IsTight) {a : G.Dart}
    (ha : a ∉ G.marked) : 2 ≤ G.valence a := by
  by_contra h
  have h1 : G.valence a = 1 := le_antisymm (by omega) (valence_pos a)
  have hfix := σ_pow_valence a
  rw [h1, pow_one] at hfix
  obtain ⟨t, hst, ht'⟩ := ht (g.first a) fun hm => ha hm.2
  obtain ⟨h₀, hsv⟩ := sameVertex_first_iff.1 hst
  have : t = g.first a := by
    rw [eq_first_of_eq_zero h₀, hsv.eq_of_left hfix]
  subst this
  rcases ht' with h' | ⟨u, -, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
  · exact h' rfl
  all_goals exact g.lt_asymm h₁ h₂

/-- The corners of a tight map are chord ends. -/
theorem IsTight.isChordEnd_corner {g : FatMap G H} (ht : g.IsTight) :
    ∀ e ∈ G.cornerEnds, G.IsChordEnd e := by
  have h1 : ∀ a : G.Dart, G.IsChordEnd (a, 1) := fun a => by
    refine ⟨one_pos, ?_⟩
    have := valence_pos a
    by_cases ha : a ∈ G.marked
    · rw [keyBound_of_mem ha]
      omega
    · rw [keyBound_of_notMem ha]
      exact ht.two_le_valence ha
  rintro e ⟨a, rfl | rfl⟩
  exacts [h1 a, (h1 a).mate]

theorem mate_mem_cornerEnds {g : FatMap G H} (ht : g.IsTight) {e : G.Dart × ℕ}
    (he : e ∈ G.cornerEnds) : G.mate e ∈ G.cornerEnds := by
  obtain ⟨a, rfl | rfl⟩ := he
  · exact ⟨a, Or.inr rfl⟩
  · exact ⟨a, Or.inl (mate_mate (ht.isChordEnd_corner _ ⟨a, Or.inl rfl⟩))⟩

variable {g : FatMap G H}

theorem cornerTurn_fst (s : g.Strands) : (g.cornerTurn s).1 = (g.strandRev s).over :=
  g.over_unit_first _

theorem mate_strandRev (s : g.Strands) :
    (g.subdivision.mate (g.strandRev s, 1)).1 = g.subdivision.next s :=
  mateDart_one (G := g.subdivision) _

theorem mate_cornerTurn (ht : g.IsTight) {s : g.Strands} (h0 : (g.cornerTurn s).2 ≠ 0) :
    H.IsChordEnd (g.cornerTurn s) ∧
      H.mate (g.cornerTurn s) = g.unit.endImage (g.subdivision.mate (g.strandRev s, 1)) ∧
      (H.mate (g.cornerTurn s)).1 = (g.subdivision.next s).over := by
  have h := (g.unit.endImage_spec (((g.isTight_unit_iff).2 ht).isChordEnd_corner _
    ⟨g.strandRev s, Or.inl rfl⟩)).2 h0
  refine ⟨h.1, h.2.symm, ?_⟩
  rw [show H.mate (g.cornerTurn s) = _ from h.2.symm, ← mate_strandRev]
  exact g.over_unit_first _

variable {g : FatMap G G}

/-- **A degenerate corner folds neighbours.** -/
theorem isLtSucc_of_cornerTurn (ht : g.IsTight) (hg : g.IsLegal) {s : g.Strands}
    (h0 : (g.cornerTurn s).2 = 0) : g.IsLtSucc (g.strandRev s) (g.subdivision.next s) := by
  have hrev : ((g.strandRev s).2 : ℕ) = 0 := by
    by_contra h
    rw [cornerTurn, g.unit_endImage_inner h] at h0
    exact hg _ h 0 h0
  set a := (g.strandRev s).1 with ha
  have hx : g.strandRev s = g.first a := g.eq_first hrev
  have hy : g.subdivision.next s = g.first (G.σ a) := by
    show g.subdivision.σ (g.strandRev s) = _
    rw [hx, g.σ_first]
  rw [hx, hy]
  rw [cornerTurn, hx, g.unit_endImage_first] at h0
  change g.imageKey (a, 1) = 0 at h0
  have hsv : (g.first a).SameVertex (g.first (G.σ a)) := g.first_sameVertex (sameVertex_σ a)
  have hv := g.sameVertex_over hsv
  suffices hr : g.PinchedRun a (G.σ a) by
    obtain ⟨h₁, h₂⟩ := hr.adjacent ht
    exact ⟨h₁, fun u h h' => h₂ u ⟨h, h'⟩⟩
  by_cases hm : a ∈ G.marked
  · rw [g.imageKey_of_le (e := (a, 1)) hm (valence_pos a), mateDart_one,
      g.arcLen_eq_zero_iff hv] at h0
    refine ⟨sameVertex_σ a, h0, fun u hu h₁ _ => ?_⟩
    have h := g.sameVertex_of_isMarked (g.isMarked_first hm) hu
      (g.lt_over _ _ h₁ ▸ SameVertex.refl G _)
    exact (sameVertex_first_iff.1 h).2.symm
  have hvalence := ht.two_le_valence hm
  have hne : a ≠ G.σ a := fun e => by
    have := steps_le (a := a) (b := a) one_pos (by simpa using e.symm)
    change G.valence a ≤ 1 at this
    omega
  rw [g.imageKey_of_notMem (e := (a, 1)) hm, mateDart_one] at h0
  rcases g.pinched_of_turnKey_eq_zero hsv (fun h => hm h.2) (fun e => hne (g.first_injective e))
    h0 with hp | hp
  · exact ⟨sameVertex_σ a, hp.2.1, fun u hu h₁ h₂ => absurd h₂ (hp.2.2 u hu h₁)⟩
  -- in the other order the whole vertex would lie in one bundle
  exfalso
  obtain ⟨t, hst, hout⟩ := ht (g.first a) fun h => hm h.2
  obtain ⟨ht0, htv⟩ := sameVertex_first_iff.1 hst
  have hin : t = g.first a ∨ t = g.first (G.σ a) ∨
      g.lt (g.first (G.σ a)) t ∧ g.lt t (g.first a) := by
    rw [eq_first_of_eq_zero ht0]
    by_cases h₁ : t.1 = a
    · exact Or.inl (by rw [h₁])
    by_cases h₂ : t.1 = G.σ a
    · exact Or.inr (Or.inl (by rw [h₂]))
    exact Or.inr (Or.inr (lt_lt_of_cycBtw hp.2.1 (g.cycBtw_rotate
      (g.ordered _ _ _ rfl rfl rfl (btw_σ htv (Ne.symm h₁) (Ne.symm h₂))))))
  rcases hout with h | ⟨u, hu, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
  · rcases hin with rfl | rfl | hin
    · exact h rfl
    · exact h (g.lt_over _ _ hp.2.1)
    · exact h (g.lt_over _ _ hin.2)
  · -- a marked strand above the first one and below the other
    have := g.lt_trans _ _ _ h₁ h₂
    rcases hin with rfl | rfl | hin
    · exact g.lt_irrefl _ this
    · exact g.lt_asymm this hp.2.1
    · exact g.lt_asymm this hin.2
  · rcases hin with rfl | rfl | hin
    · exact g.lt_asymm h₁ h₂
    · exact hp.2.2 u hu h₁ h₂
    · exact hp.2.2 u hu (g.lt_trans _ _ _ hin.1 h₁) h₂

/-- **Folded neighbours continue.** If the turn before the first and the turn after the second
are one chord run in opposite directions, their other strands are neighbours. -/
theorem isLtSucc_step (ht : g.IsTight) (hg : g.IsLegal) (hall : ∀ a, ∃ r, (a, r) ∈ g.takenEnds)
    {u f r : g.Strands} (huf : g.IsLtSucc u f) (hr : g.subdivision.next r = g.strandRev u)
    (hf0 : (g.cornerTurn f).2 ≠ 0) (he : G.mate (g.cornerTurn r) = g.cornerTurn f)
    (hr0 : (g.cornerTurn r).2 ≠ 0) :
    g.IsLtSucc (g.strandRev r) (g.subdivision.next f) := by
  have ht' := g.isTight_unit_iff.2 ht
  have hττ : ∀ s : g.Strands, g.strandRev (g.strandRev s) = s := g.subdivision.τ_τ
  let E : Set (g.Strands × ℕ) := g.pieces g.takenEnds ∪ g.subdivision.cornerEnds
  have hE : g.subdivision.IsNoncrossing E :=
    (isNoncrossing_pieces hg.isNoncrossing_takenEnds fun _ => hg.isChordEnd).union_corners
  have hEc : ∀ e ∈ E, g.subdivision.IsChordEnd e := fun e he => he.elim
    (isChordEnd_pieces (fun _ => hg.isChordEnd) e) (ht'.isChordEnd_corner e)
  have hEm : ∀ e ∈ E, g.subdivision.mate e ∈ E := fun e he => he.imp
    (mate_mem_pieces (fun _ => hg.mate_mem) e) (mate_mem_cornerEnds ht')
  set x := g.strandRev r with hx
  set y := g.subdivision.next f with hy
  set b := g.strandRev u with hb
  set c := g.strandRev f with hc
  -- the piece at the second strand comes before the one at the first
  set q : g.Strands × ℕ := (c, 1) with hq
  set p : g.Strands × ℕ := g.subdivision.mate (x, 1) with hp
  have hqE : q ∈ E := Or.inr ⟨c, Or.inl rfl⟩
  have hxE : (x, 1) ∈ E := Or.inr ⟨x, Or.inl rfl⟩
  have hpE : p ∈ E := hEm _ hxE
  have hp1 : p.1 = b := by rw [hp, hx, mate_strandRev, hr]
  have hcb : g.IsLtSucc c b := by
    refine ⟨g.lt_rev u f b c ((g.isRev_iff u b).2 rfl) ((g.isRev_iff f c).2 rfl) huf.1,
      fun z h₁ h₂ => huf.2 (g.strandRev z) ?_ ?_⟩
    · exact g.lt_rev z b (g.strandRev z) u ((g.isRev_iff z _).2 rfl)
        ((g.isRev_iff b u).2 (hττ u)) h₂
    · exact g.lt_rev c z f (g.strandRev z) ((g.isRev_iff c f).2 (hττ f))
        ((g.isRev_iff z _).2 rfl) h₁
  have hbef : g.unit.Before q p := Or.inl ((g.unit_lt_first _ _).2 (hp1 ▸ hcb.1))
  have hkp : g.unit.endImage p = G.mate (g.cornerTurn r) :=
    (mate_cornerTurn ht hr0).2.1.symm
  have hkeq : g.unit.endImage p = g.unit.endImage q := hkp.trans he
  have hp0 : g.unit.imageKey p ≠ 0 := by
    show (g.unit.endImage p).2 ≠ 0
    rw [hkp, he]
    exact hf0
  have hmp : g.subdivision.mate p = (x, 1) := mate_mate (hEc _ hxE)
  have hmono := (g.unit.imageKey_le_of_before hE hEc hEm hqE hpE hf0 hp0 hbef).2
    (congrArg Prod.snd hkeq)
  rw [hmp] at hmono
  have hxy : g.lt x y := by
    rcases hmono with h | ⟨-, h⟩
    · have h' := (g.unit_lt_first _ _).1 h
      have e : (g.subdivision.mate q).1 = g.subdivision.next f := mate_strandRev f
      rwa [e] at h'
    · have := ((hEc _ hqE).mate).1
      change (g.subdivision.mate q).2 < 1 at h
      omega
  refine ⟨hxy, fun z h₁ h₂ => ?_⟩
  -- a piece between would come back between the two neighbours
  obtain ⟨ω, hωE, hω⟩ : ∃ ω, ω ∈ g.pieces g.takenEnds ∧ ω.1 = z := by
    by_cases h : (z.2 : ℕ) = 0
    · obtain ⟨k, hk⟩ := hall z.1
      exact ⟨(g.first z.1, k), first_mem_pieces.2 hk, (g.eq_first h).symm⟩
    · exact ⟨(z, 1), inner_mem_pieces h, rfl⟩
  have hω0 : g.unit.imageKey ω ≠ 0 := by
    show (g.unit.endImage ω).2 ≠ 0
    rcases pieces_cases hωE with ⟨a, k, hk, rfl⟩ | ⟨h, he'⟩
    · rw [g.unit_endImage_first]
      exact (hg.imageKey_pos hk).ne'
    · rw [he', g.unit_endImage_inner h]
      exact hg ω.1 h 0
  have hb₁ : g.unit.Before (x, 1) ω := Or.inl ((g.unit_lt_first _ _).2 (hω ▸ h₁))
  have hb₂ : g.unit.Before ω (g.subdivision.mate q) := by
    refine Or.inl ((g.unit_lt_first _ _).2 ?_)
    rw [hω, hq, hc, mate_strandRev]
    exact h₂
  have hq' : g.unit.endImage (g.subdivision.mate q) = G.mate (g.unit.endImage q) :=
    ((g.unit.endImage_spec (hEc q hqE)).2 hf0).2
  have hkx : g.unit.endImage (g.subdivision.mate q) = g.cornerTurn r := by
    rw [hq', ← hkeq, hkp, mate_mate (mate_cornerTurn ht hr0).1]
  have hk₁ := g.unit.imageKey_le_of_before hE hEc hEm hxE (Or.inl hωE) hr0 hω0 hb₁
  have hk₂ := g.unit.imageKey_le_of_before hE hEc hEm (Or.inl hωE) (hEm q hqE) hω0
    (show (g.unit.endImage _).2 ≠ 0 from hkx ▸ hr0) hb₂
  have hkx' : g.unit.imageKey (g.subdivision.mate q) = g.unit.imageKey (x, 1) :=
    congrArg Prod.snd hkx
  have heq : g.unit.imageKey ω = g.unit.imageKey (x, 1) :=
    le_antisymm hk₁.1 (hkx' ▸ hk₂.1)
  have hw₁ := hk₂.2 (hkx'.trans heq.symm)
  rw [mate_mate (hEc q hqE)] at hw₁
  have hw₂ := hk₁.2 heq
  rw [← hp] at hw₂
  have hmω := hEc _ (hEm ω (Or.inl hωE))
  set w := (g.subdivision.mate ω).1 with hw
  rcases hw₁ with hw₁ | ⟨-, hw₁⟩
  · rcases hw₂ with hw₂ | ⟨hwb, hw₂⟩
    · have h' := (g.unit_lt_first _ _).1 hw₂
      rw [hp1] at h'
      exact hcb.2 w ((g.unit_lt_first _ _).1 hw₁) h'
    · -- nothing at one strand comes before the end of a corner
      have hkb : g.subdivision.keyBound (g.subdivision.mate ω).1 =
          g.subdivision.keyBound x := by
        rw [show (g.subdivision.mate ω).1 = p.1 from hwb, hp]
        exact keyBound_mate _
      have h₁ : (g.subdivision.mate ω).2 < g.subdivision.keyBound x := hkb ▸ hmω.2
      have h₂ : g.subdivision.keyBound x - 1 < (g.subdivision.mate ω).2 := hw₂
      omega
  · have := hmω.1
    change (g.subdivision.mate ω).2 < 1 at hw₁
    omega

end FatMap

end FatGraph

end Surface

end
