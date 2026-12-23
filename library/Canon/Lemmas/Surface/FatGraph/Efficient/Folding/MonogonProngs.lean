/-
Monogons of gluing data and the zeros of the folded sides.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Folding.ToFolding
import Canon.Lemmas.Surface.FatGraph.Efficient.Monogon
import Canon.Lemmas.Surface.FatGraph.Gluing.GluedProngs

/-!
# Monogons and lone zeros

Round a marked vertex the zero of the folded short sides is alone exactly when a chord goes all
the way round the puncture, and along a boundary cycle the zero of the folded long sides is alone
exactly when the cycle has one cusp only.  So the one-pronged punctures of the surface glued from
gluing data are the monogons.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.FatGraph.FatMap.GluingData.cross_isLone_iff`,
  `Surface.FatGraph.FatMap.GluingData.along_isLone_iff`.
* `Surface.FatGraph.FatMap.GluingData.prongs_longSpot_iff`,
  `Surface.FatGraph.FatMap.GluingData.prongs_shortSpot_iff`: one prong means monogon.
-/

noncomputable section

open Classical
open Surface.Contour (IsAt)

namespace Surface

namespace FatGraph

namespace FatMap.GluingData

variable {G : FatGraph} {g : FatMap G G} {D : g.GluingData} {a : G.Dart} {t : ℝ}

/-- The zero round a marked vertex is alone exactly when a chord goes all the way round. -/
theorem cross_isLone_iff (ha : a ∈ G.marked) (ht : t ∈ Set.Icc 0 (D.v a))
    (h0 : D.cross.height a t = 0) :
    D.cross.IsLone (a, t) ↔ ∃ c, G.SameVertex a c ∧ 0 < D.x c (G.valence c) := by
  obtain ⟨b, hb⟩ : ∃ b, cycleBase G.σ a = b := ⟨_, rfl⟩
  have hbm : b ∈ G.marked := hb ▸ cycleBase_mem_marked.2 ha
  have hba : G.SameVertex b a := hb ▸ sameCycle_cycleBase a
  have hL := cycleLength_pos (π := G.σ) D.isLength_v.1 b
  set R := D.rootEnd b
  have hR := D.isRootEnd_rootEnd b
  have hRm : R.1.1 ∈ G.marked := R.2.2.mem_marked.1 hbm
  have hroot : D.crossRoot b = (R, false) := crossRoot_of_mem hbm
  have hstart : (D.crossHalves b).start (R, false) = (D.crossBands b).start R := add_zero _
  have hspan : ∀ i : D.CrossEnd b, i.1.2 ≤ G.valence i.1.1 →
      (D.crossBands b).IsOpener R i ∧ (D.crossBands b).pos R ((D.crossBands b).mate i) =
        (D.crossBands b).pos R i + D.chordSpan i.1.1 i.1.2 := by
    intro i hle
    have ho := isOpener_of_le R i hR hRm hle
    refine ⟨ho, ?_⟩
    have h := Bands.toIcoMod_sub_of_le (B := D.crossBands b) ho.le
    change toIcoMod hL 0 (D.endStart (G.mate (i.1.1, i.1.2)) - D.endStart (i.1.1, i.1.2)) = _ at h
    rw [toIcoMod_chordSpan hL i.2.2 i.2.1 hle] at h
    linarith
  constructor
  · intro hlone
    obtain ⟨hle, hcov, -⟩ := hR hRm
    obtain ⟨hop, hpos⟩ := hspan R hle
    rw [Bands.pos_self, zero_add] at hpos
    refine ⟨R.1.1, hba.symm.trans R.2.2, ?_⟩
    rcases hle.eq_or_lt with e | hlt
    · exact e ▸ R.2.1
    exfalso
    set w := (D.crossBands b).pos R ((D.crossBands b).mate R) + D.x R.1.1 R.1.2
    have hfree : ∀ i, (D.crossBands b).IsOpener R i →
        w ≤ (D.crossBands b).pos R i ∨
          (D.crossBands b).pos R ((D.crossBands b).mate i) + (D.crossBands b).len i ≤ w := by
      intro i hi
      rcases eq_or_ne i R with rfl | hne
      · exact Or.inr le_rfl
      have hlen : (D.crossBands b).len R = D.x R.1.1 R.1.2 := rfl
      have := (D.crossBands b).len_pos i
      rcases Bands.cases_of_isOpener hop hi hne with ⟨-, h⟩ | ⟨h, -⟩ | h | h
      · exact Or.inr (by simp only [w]; linarith [R.2.1])
      · rw [Bands.pos_self] at h
        linarith [Bands.pos_nonneg (B := D.crossBands b) (root := R) (i := i)]
      · rw [Bands.pos_self] at h
        linarith [Bands.pos_nonneg (B := D.crossBands b) (root := R)
          (i := (D.crossBands b).mate i)]
      · exact Or.inl (by simp only [w]; linarith)
    have hwpos : 0 < w :=
      add_pos_of_nonneg_of_pos Bands.pos_nonneg R.2.1
    have hwlt : w < cycleLength G.σ D.v b := by
      have hs : 0 < G.sideStart D.x (R.1.1, R.1.2) := by
        refine lt_of_le_of_ne (D.sideStart_nonneg _) fun e => D.cross_start_ne_zero R.1.1 ?_
        have h := cross_gap_eq_zero hRm hcov
        have h' : G.sideStart D.x (R.1.1, G.valence R.1.1) ≤ 0 := by
          linarith [D.sideStart_add_le_of_lt (a := R.1.1) hlt, D.x_nonneg R.1.1 (G.valence R.1.1)]
        rwa [le_antisymm h' (D.sideStart_nonneg _)] at h
      simp only [w, hpos, chordSpan]
      rw [mate_of_le hle]
      have h1 := D.x_mate R.1.1 R.1.2 R.2.1
      rw [mate_of_le hle] at h1
      have h2 := D.sideStart_add_le ((G.σ ^ R.1.2) R.1.1) (G.keyBound R.1.1 - R.1.2)
      have h3 := arcSum_add_le (D := D) R.2.2 hlt
      linarith
    obtain ⟨p, hp⟩ := Contour.exists_isAt (π := G.σ) (ℓ := D.v) D.isLength_v.1
      (hb ▸ cycleBase_cycleBase a : cycleBase G.σ b = b) ((D.crossHalves b).start (R, false) + w)
    have hp0 : D.cross.height p.1 p.2 = 0 := by
      have h := Contour.bandHeight_start_add (B := D.crossHalves) (root := D.crossRoot) (b := b)
        hwpos.le hwlt.le
      rw [hroot] at h
      rw [cross, Contour.height_of_isAt hp, h]
      exact Bands.levelHeight_halve_eq_zero hfree
    obtain ⟨q, hq⟩ := Contour.exists_isAt (π := G.σ) (ℓ := D.v) D.isLength_v.1
      (hb ▸ cycleBase_cycleBase a : cycleBase G.σ b = b) ((D.crossHalves b).start (R, false) + 0)
    have hq0 : D.cross.height q.1 q.2 = 0 := by
      have h := Contour.bandHeight_start_add (B := D.crossHalves) (root := D.crossRoot) (b := b)
        le_rfl hL.le
      rw [hroot] at h
      rw [cross, Contour.height_of_isAt hq, h]
      exact Bands.levelHeight_zero
    have hself := Contour.isAt_self (π := G.σ) (ℓ := D.v) a ht
    rw [hb] at hself
    have at_a : ∀ {u : ℝ} {p : G.Dart × ℝ}, IsAt G.σ D.v b u p →
        D.cross.height p.1 p.2 = 0 → IsAt G.σ D.v b u (a, t) := by
      intro u p hp hp0
      have hcyc : G.σ.SameCycle a p.1 :=
        (hba.symm : G.σ.SameCycle a b).trans (hp.1 ▸ sameCycle_cycleBase p.1)
      rcases hlone p hp.2.1 (Contour.rel_of_height_eq_zero D.isLength_v.1 (a := (a, t)) hcyc ht
        hp.2.1 h0 hp0) with rfl | h | h
      · exact hp
      · have e : t = D.v a := h.1
        exact absurd (e ▸ h0) (D.cross_corner_ne_zero a)
      · have e : t = 0 := congrArg Prod.snd h.2
        exact absurd (e ▸ h0) (D.cross_start_ne_zero a)
    obtain ⟨-, -, z₁, h₁⟩ := at_a hp hp0
    obtain ⟨-, -, z₂, h₂⟩ := at_a hq hq0
    have e : toIcoMod hL 0 w = toIcoMod hL 0 0 := by
      refine (toIcoMod_eq_toIcoMod hL).2 ⟨z₁ - z₂, ?_⟩
      rw [sub_smul]
      linarith
    rw [toIcoMod_apply_left, (toIcoMod_eq_self hL).2 ⟨hwpos.le, by simpa using hwlt⟩] at e
    exact hwpos.ne' e
  · rintro ⟨c, hac, hc⟩
    have hcm : c ∈ G.marked := hac.mem_marked.1 ha
    have hbc : G.SameVertex b c := hba.trans hac
    obtain ⟨hop, hpos⟩ := hspan ⟨(c, G.valence c), hc, hbc⟩ le_rfl
    set i : D.CrossEnd b := ⟨(c, G.valence c), hc, hbc⟩
    have hlen := Bands.pos_add_len_le (B := D.crossBands b) R ((D.crossBands b).mate i)
    rw [(D.crossBands b).len_mate i] at hlen
    have hQ : D.chordSpan c (G.valence c) + D.x c (G.valence c) = cycleLength G.σ D.v b := by
      have hK := keyBound_of_mem hcm
      have hμ := D.x_mate c (G.valence c) hc
      have hμ' := D.x_mate_pos hc
      rw [mate_of_le le_rfl, σ_pow_valence] at hμ hμ'
      rw [chordSpan, mate_of_le le_rfl, σ_pow_valence, cycleLength_eq_of_sameVertex hbc,
        D.sideStart_eq_of_gap (r := G.valence c) (s := G.keyBound c - G.valence c) (by omega)
          (D.isChordEnd hμ').2 (fun k h₁ h₂ => absurd h₁ (by omega)), hμ]
      ring
    have hi0 : (D.crossBands b).pos R i = 0 := by
      refine le_antisymm ?_ Bands.pos_nonneg
      have : (D.crossBands b).len i = D.x c (G.valence c) := rfl
      linarith
    have key : ∀ (p : G.Dart × ℝ), cycleBase G.σ p.1 = b → p.2 ∈ Set.Icc 0 (D.v p.1) →
        D.cross.height p.1 p.2 = 0 → IsAt G.σ D.v b ((D.crossBands b).start R) p := by
      intro p hpb hp h
      obtain ⟨z, hz⟩ := Contour.exists_window_eq (B := D.crossHalves) (root := D.crossRoot)
        p.1 p.2
      have hw := Contour.window_mem (B := D.crossHalves) (root := D.crossRoot) p.1 p.2
      rw [cross, Contour.height_eq_levelHeight_window] at h
      generalize Contour.window D.crossHalves D.crossRoot p.1 p.2 = w at h hw hz
      rw [hpb] at h hz hw
      rw [hroot] at h hz
      rcases hw.1.eq_or_lt with rfl | hw0
      · rw [hstart, add_zero] at hz
        exact ⟨hpb, hp, z, hz⟩
      · exfalso
        have := Bands.levelHeight_halve_pos hop (by rw [hi0]; exact hw0)
          (show w < (D.crossBands b).pos R ((D.crossBands b).mate i) + D.x c (G.valence c) by
            rw [hpos, hi0]
            linarith [hw.2])
        linarith
    intro p hp hrel
    rcases Contour.eq_or_corner_of_isAt D.isLength_v.1 (key (a, t) hb ht h0)
      (key p ((cycleBase_eq (Contour.sameCycle_of_rel hrel)).symm.trans hb) hp
        ((Contour.height_eq_of_rel hrel).trans h0)) with e | ⟨e, e'⟩ | ⟨e, e'⟩
    · exact Or.inl e.symm
    · exact Or.inr (Or.inl ⟨e', e⟩)
    · exact Or.inr (Or.inr ⟨e', e⟩)

/-- A boundary cycle in the two ways of writing it. -/
theorem sameFace_iff {d e : G.Dart} : G.SameFace d e ↔ G.nextPerm.SameCycle d (G.next e) := by
  rw [show G.next e = G.nextPerm e from rfl, Equiv.Perm.sameCycle_apply_right]
  refine ⟨fun ⟨n, h⟩ => ⟨n, by rw [zpow_natCast, nextPerm_pow_apply, h]⟩, fun h => ?_⟩
  obtain ⟨n, h⟩ := h.exists_nat_pow_eq
  exact ⟨n, (nextPerm_pow_apply n d).symm.trans h⟩

/-- The two names of a corner are at one place. -/
private theorem isAt_congr {b : G.Dart} {u : ℝ} {p q : G.Dart × ℝ}
    (hp : IsAt G.nextPerm D.w b u p)
    (h : q = p ∨ Contour.IsEnd G.nextPerm D.w p q ∨ Contour.IsEnd G.nextPerm D.w q p) :
    IsAt G.nextPerm D.w b u q := by
  obtain ⟨hb, -, z, hz⟩ := id hp
  rcases h with rfl | ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩
  · exact hp
  · obtain ⟨y, hy⟩ := exists_coord_apply (π := G.nextPerm) (ℓ := D.w) p.1
    refine ⟨by rw [cycleBase_apply, hb], ⟨le_rfl, (D.isLength_w.1 _).le⟩, z + y, ?_⟩
    rw [hb] at hy
    rw [add_smul]
    simp only
    linarith
  · obtain ⟨y, hy⟩ := exists_coord_apply (π := G.nextPerm) (ℓ := D.w) q.1
    rw [cycleBase_apply] at hb
    refine ⟨hb, ⟨by rw [h₁]; exact (D.isLength_w.1 _).le, h₁.le⟩, z - y, ?_⟩
    rw [hb] at hy
    simp only at hz
    rw [sub_smul]
    linarith

/-- The zero along a boundary cycle is alone exactly when the cycle has one cusp only. -/
theorem along_isLone_iff {d : G.Dart} (ht : t ∈ Set.Icc 0 (D.w d))
    (h0 : D.along.height d t = 0) :
    D.along.IsLone (d, t) ↔ ∀ c ∈ D.cusps, ∀ c' ∈ D.cusps,
      G.SameFace d c → G.SameFace d c' → c = c' := by
  constructor
  · intro hlone
    have key : ∀ c ∈ D.cusps, G.SameFace d c → IsAt G.nextPerm D.w (cycleBase G.nextPerm d)
        (D.cuspPos c + D.h c) (d, t) := by
      intro c hc hdc
      have hdc := sameFace_iff.1 hdc
      rw [cycleBase_eq hdc]
      obtain ⟨p, hp⟩ := Contour.exists_isAt (π := G.nextPerm) (ℓ := D.w) D.isLength_w.1
        (cycleBase_cycleBase (G.next c)) (D.cuspPos c + D.h c)
      have hp0 : D.along.height p.1 p.2 = 0 := by
        rw [along_height_of_isAt hc (t := D.h c) (abs_of_pos (D.h_pos c hc)).le hp,
          abs_of_pos (D.h_pos c hc), sub_self]
      have hcyc : G.nextPerm.SameCycle d p.1 :=
        hdc.trans ((sameCycle_cycleBase (G.next c)).symm.trans (hp.1 ▸ sameCycle_cycleBase p.1))
      refine isAt_congr hp ?_
      rcases hlone p hp.2.1 (Contour.rel_of_height_eq_zero D.isLength_w.1 (a := (d, t)) hcyc ht
        hp.2.1 h0 hp0) with e | e | e
      exacts [Or.inl e.symm, Or.inr (Or.inr e), Or.inr (Or.inl e)]
    suffices H : ∀ c ∈ D.cusps, ∀ c' ∈ D.cusps, G.SameFace d c → G.SameFace d c' →
        D.h c' ≤ D.h c → c = c' from
      fun c hc c' hc' h h' => (le_total (D.h c') (D.h c)).elim (H c hc c' hc' h h')
        fun hle => (H c' hc' c hc h' h hle).symm
    intro c hc c' hc' h h' hle
    by_contra hne
    obtain ⟨-, -, z, hz⟩ := key c hc h
    obtain ⟨-, -, z', hz'⟩ := key c' hc' h'
    set b := cycleBase G.nextPerm d
    have hL := cycleLength_pos (π := G.nextPerm) D.isLength_w.1 b
    set C : D.CycleCusp b := ⟨c, hc, (sameCycle_cycleBase d).trans (sameFace_iff.1 h)⟩
    set C' : D.CycleCusp b := ⟨c', hc', (sameCycle_cycleBase d).trans (sameFace_iff.1 h')⟩
    have h₁ := le_toIcoMod_foldStart hL C C' true true
      fun e => hne (congrArg (fun x : D.CycleCusp b => x.1) (congrArg Prod.fst e))
    have h₂ := (toIcoMod_mem_Ico' hL (D.foldStart c' true - D.foldStart c true)).2
    change D.h c ≤ toIcoMod hL 0 (D.foldStart c' true - D.foldStart c true) at h₁
    have h₃ : toIcoMod hL 0 (D.foldStart c' true - D.foldStart c true) = D.h c - D.h c' := by
      refine (toIcoMod_eq_iff _).2 ⟨⟨by linarith, by linarith [D.h_pos c' hc']⟩, z - z', ?_⟩
      simp only [foldStart, if_true]
      rw [sub_smul]
      linarith
    linarith [D.h_pos c' hc']
  · intro h p hp hrel
    obtain ⟨c, hc, hdc⟩ := exists_cusp_of_along_eq_zero ht h0
    obtain ⟨c', hc', hpc⟩ := exists_cusp_of_along_eq_zero (d := p.1) (t := p.2) hp
      ((Contour.height_eq_of_rel hrel).trans h0)
    have face : ∀ {c : G.Dart}, cycleBase G.nextPerm d = cycleBase G.nextPerm (G.next c) →
        G.SameFace d c := fun {c} e => sameFace_iff.2
      ((sameCycle_cycleBase d).symm.trans (e ▸ sameCycle_cycleBase (G.next c)))
    obtain rfl := h c hc c' hc' (face hdc.1)
      (face ((cycleBase_eq (Contour.sameCycle_of_rel hrel)).trans hpc.1))
    rcases Contour.eq_or_corner_of_isAt D.isLength_w.1 hdc hpc with e | ⟨e, e'⟩ | ⟨e, e'⟩
    · exact Or.inl e.symm
    · exact Or.inr (Or.inl ⟨e', e⟩)
    · exact Or.inr (Or.inr ⟨e', e⟩)

/-- The puncture of a boundary cycle has one prong exactly when the cycle is a monogon. -/
theorem prongs_longSpot_iff {a : G.Dart × ℝ} (ha : a.2 ∈ Set.Ico 0 (D.w a.1))
    (h0 : D.along.height a.1 a.2 = 0) :
    D.toFolding.panels.prongs (D.toFolding.longSpot a) = 1 ↔ D.IsMonogonFace a.1 := by
  refine (D.toFolding.prongs_longSpot_eq_one_iff ha h0).trans (and_congr
    (along_isLone_iff (Set.Ico_subset_Icc_self ha) h0) ⟨fun h c hc hcusp => ?_,
      fun h d hd hp => ?_⟩)
  · refine (cross_isPeak_iff (D := D)).1 (h (G.next c) (sameFace_iff.1 hc) fun hpk => ?_)
    obtain ⟨c', hc', he⟩ := (along_isPeak_iff (D := D)).1 hpk
    exact hcusp (G.nextPerm.injective he ▸ hc')
  · obtain ⟨c, rfl, -⟩ := exists_next_eq d
    exact (cross_isPeak_iff (D := D)).2 (h c (sameFace_iff.2 hd) fun hc =>
      hp ((along_isPeak_iff (D := D)).2 ⟨c, hc, rfl⟩))

/-- The puncture of a marked vertex has one prong exactly when it is a monogon. -/
theorem prongs_shortSpot_iff {u : {d // d ∈ G.marked}} {a : G.Dart × ℝ}
    (hu : G.SameVertex u.1 a.1) (ha : a.2 ∈ Set.Icc 0 (D.v a.1))
    (h0 : D.cross.height a.1 a.2 = 0) :
    D.toFolding.panels.prongs (D.toFolding.shortSpot a) = 1 ↔
      D.IsMonogon (Sum.inr (u, false)) := by
  refine (D.toFolding.prongs_shortSpot_eq_one_iff (hu.mem_marked.1 u.2) ha h0).trans
    ((cross_isLone_iff (hu.mem_marked.1 u.2) ha h0).trans (exists_congr fun c => ?_))
  exact and_congr_left fun _ => ⟨hu.trans, hu.symm.trans⟩

end FatMap.GluingData

end FatGraph

end Surface

end
