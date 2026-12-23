/-
Breaks between parallel tiles of a surface given by chord systems.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Tiles

/-!
# Breaks between parallel tiles

Flags of one kind at successive heights go on turning around their points in parallel up to the next
tiles, unless a chord beside them is extreme.  So there are at most `16 n ^ 2` breaks in each of the
two directions, and at most `24 n ^ 2` kinds of tiles.  On good flags the changes of the end and of
the side respect the kinds.

## Main definitions

* `LowDimensionalTopology.Matching.Sheet.endTurn`: the other end at a flag away from bigons.
* `LowDimensionalTopology.Matching.Sheet.tileKinds`: the kinds that occur.
* `LowDimensionalTopology.Matching.Sheet.turnBreaks`: the breaks in front of the turn around a point.

## Main results

* `LowDimensionalTopology.Matching.Sheet.card_tileKinds_le`, `card_turnBreaks_le`: the counts.
* `LowDimensionalTopology.Matching.Sheet.IsGood.tileKind_saddleSide_eq`: sides respect kinds.
-/

namespace LowDimensionalTopology.Matching

open Equiv Finset

variable {n : ℕ} {R : Rim n}

namespace Sheet

variable (S : Sheet R)

/-- The other end at a flag away from the bigons. -/
def endTurn : Perm S.Saddle :=
  S.changeEnd.subtypePerm fun x => not_congr (S.inBigon_changeEnd x)

variable [NeZero n]

open Classical in
/-- The kinds of the tiles. -/
noncomputable def tileKinds :
    Finset ((ZMod n × Bool × Fin (2 * n)) × Fin (2 * n) × Fin (2 * n) × Fin (2 * n)) :=
  letI := Fintype.ofFinite (R.Flag S.pts)
  (univ.filter S.IsTile).image S.tileKind

/-- A tile in front of a break in direction `δ`: turning around the point takes a flag of its kind
at the next height to another kind. -/
def turnBreaks (δ : ℤ) : Set S.Saddle :=
  {u | S.IsTile u.1 ∧ S.IsTile (S.pointTurn u).1 ∧ ∃ v : S.Saddle,
    S.tileKind v.1 = S.tileKind u.1 ∧ S.height v.1 = S.height u.1 + δ ∧
      S.tileKind (S.pointTurn v).1 ≠ S.tileKind (S.pointTurn u).1}

variable {S}

/-- The kind of a tile occurs. -/
theorem tileKind_mem {u : R.Flag S.pts} (h : S.IsTile u) : S.tileKind u ∈ S.tileKinds := by
  classical
  exact mem_image_of_mem _ (mem_filter.2 ⟨@mem_univ _ (Fintype.ofFinite _) _, h⟩)

omit [NeZero n] in
/-- At an interior point the change of the polygon changes the side only. -/
theorem changePolygon_val_of_isInner {u : R.Flag S.pts} (h : S.IsInner u) :
    (R.changePolygon S.pts u).1 = (u.1.1, u.1.2.1, !u.1.2.2) := by
  obtain ⟨x, hx⟩ := h
  rw [Rim.changePolygon_val, if_pos]
  rw [hx]
  exact R.meets_inl x _

omit [NeZero n] in
/-- One turn keeps the height, and its chord is the one across the slab. -/
theorem flagTurn_spec {u : R.Flag S.pts} (h : S.IsInner u) :
    S.IsInner (S.flagTurn u) ∧ S.height (S.flagTurn u) = S.height u ∧
      S.endSite (S.flagTurn u) = S.endSite (R.changeSide S.pts u) := by
  have hv := changePolygon_val_of_isInner h.changeSide
  have hi : S.IsInner (S.flagTurn u) := by
    refine h.changeSide.of_site ?_
    rw [show S.flagTurn u = R.changePolygon S.pts (R.changeSide S.pts u) from rfl, hv]
  refine ⟨hi, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := h.changeSide
    rw [← neg_neg (S.height u), ← height_changeSide h]
    simp only [height, flagTurn, Perm.mul_apply, hv, hx, Sum.elim_inl]
    cases (R.changeSide S.pts u).1.2.2 <;> simp
  · simp only [endSite, changeEnd_val, flagTurn, Perm.mul_apply, hv]

omit [NeZero n] in
/-- One turn keeps aligned flags aligned. -/
theorem Aligned.flagTurn {u v : R.Flag S.pts} (hu : S.IsInner u) (h : S.Aligned u v) :
    S.Aligned (S.flagTurn u) (S.flagTurn v) := by
  have hu' := changePolygon_val_of_isInner hu.changeSide
  have hv' := changePolygon_val_of_isInner (hu.of_site h.2.2).changeSide
  obtain ⟨h₁, h₂, h₃⟩ := h.changeSide
  simp only [Aligned, Sheet.flagTurn, Perm.mul_apply, hu', hv', h₁, h₂, h₃, and_self]

omit [NeZero n] in
/-- A bigon after a tile reads interior points. -/
theorem IsTile.flagTurn {u : R.Flag S.pts} (h : S.IsTile u) (hb : S.InBigon (S.flagTurn u)) :
    S.IsTile (S.flagTurn u) := by
  obtain ⟨hi, -, he⟩ := flagTurn_spec h.1
  have he' : S.IsInner (S.changeEnd (S.flagTurn u)) := h.2.2.1.of_site he
  refine ⟨hi, he', ?_, ?_⟩
  · rw [show S.changeEnd (R.changeSide S.pts (S.flagTurn u)) = _ from hb]
    exact he'.changeSide
  · rw [← show S.changeEnd (R.changeSide S.pts (S.flagTurn u)) = _ from hb,
      S.isBorderedSurface.invol₀]
    exact hi.changeSide

/-- **In front of a break a chord beside the turning flag is extreme.** -/
theorem exists_iterate_isExtreme (hS : S.NoGapChord) {δ : ℤ} (hδ : δ = 1 ∨ δ = -1) {u : S.Saddle}
    (hu : u ∈ S.turnBreaks δ) :
    ∃ i, 0 < i ∧ (∀ j, 0 < j → j < i → S.InBigon (S.flagTurn^[j] u.1)) ∧
      S.IsTile (S.flagTurn^[i] u.1) ∧
      (S.IsExtreme (-δ) (R.changeSide S.pts (S.flagTurn^[i] u.1)) ∨
        S.IsExtreme δ (R.changeSide S.pts (S.changeEnd (S.flagTurn^[i] u.1)))) := by
  classical
  obtain ⟨htu, htF, v, hk, hh, hne⟩ := hu
  obtain ⟨m, hm, hF, hlt⟩ := exists_returnTo S.flagTurn (fun x => ¬ S.InBigon x) u
  replace hF : (S.pointTurn u).1 = S.flagTurn^[m] u.1 := hF
  replace hlt : ∀ j, 0 < j → j < m → S.InBigon (S.flagTurn^[j] u.1) :=
    fun j h h' => not_not.1 (hlt j h h')
  have htile : ∀ i, i ≤ m → S.IsTile (S.flagTurn^[i] u.1) := by
    intro i
    induction i with
    | zero => exact fun _ => htu
    | succ i ih =>
      intro hi
      rcases hi.eq_or_lt with e | e
      · rw [e, ← hF]
        exact htF
      · have hb := hlt (i + 1) (by omega) e
        rw [Function.iterate_succ_apply'] at hb ⊢
        exact (ih (by omega)).flagTurn hb
  -- the first turn at which the kinds differ
  have hex : ∃ i, i ≤ m ∧ S.tileKind (S.flagTurn^[i] v.1) ≠ S.tileKind (S.flagTurn^[i] u.1) := by
    by_contra hcon
    push Not at hcon
    have hF' : (S.pointTurn v).1 = S.flagTurn^[m] v.1 := by
      refine returnPerm_eq S.flagTurn _ v hm (fun hb => ?_) fun j hj hjm hnb => hnb
        (InBigon.of_tileKind hS (htile j hjm.le) (hlt j hj hjm) (hcon j hjm.le))
      exact (S.pointTurn u).2
        (hF ▸ InBigon.of_tileKind hS ((htile m le_rfl).of_tileKind (hcon m le_rfl)) hb
          (hcon m le_rfl).symm)
    exact hne (by rw [hF, hF']; exact hcon m le_rfl)
  obtain ⟨him, hi⟩ := Nat.find_spec hex
  have hi0 : 0 < Nat.find hex := Nat.pos_of_ne_zero fun e => hi (by rw [e]; exact hk)
  set i := Nat.find hex with hfind
  refine ⟨i, hi0, fun j hj hji => hlt j hj (by omega), htile i him, ?_⟩
  have hheight : ∀ (w : R.Flag S.pts), S.IsInner w → ∀ j, S.IsInner (S.flagTurn^[j] w) ∧
      S.height (S.flagTurn^[j] w) = S.height w := fun w hw j => by
    induction j with
    | zero => exact ⟨hw, rfl⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(flagTurn_spec ih.1).1, (flagTurn_spec ih.1).2.1.trans ih.2⟩
  obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hprev : S.tileKind (S.flagTurn^[j] v.1) = S.tileKind (S.flagTurn^[j] u.1) :=
    not_not.1 fun h => Nat.find_min hex (hfind ▸ by omega : j < Nat.find hex) ⟨by omega, h⟩
  obtain ⟨ha, -, he₂, -⟩ := tileKind_eq_iff.1 hprev
  have hu' := htile j (by omega)
  refine isExtreme_of_tileKind_ne (w := S.flagTurn^[i] v.1) hS hδ (htile i him) ?_ ?_ ?_ hi
  · rw [hj, Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ha.flagTurn hu'.1
  · rw [hj, Function.iterate_succ_apply', Function.iterate_succ_apply',
      (flagTurn_spec hu'.1).2.2, (flagTurn_spec (hu'.1.of_site ha.2.2)).2.2, he₂]
  · rw [(hheight v.1 (htu.1.of_site (tileKind_eq_iff.1 hk).1.2.2) i).2, (hheight u.1 htu.1 i).2, hh]

/-- **In each direction there are at most `16 n ^ 2` breaks.** -/
theorem card_turnBreaks_le (hS : S.NoGapChord) {δ : ℤ} (hδ : δ = 1 ∨ δ = -1) :
    Nat.card (S.turnBreaks δ) ≤ 16 * n ^ 2 := by
  classical
  choose i hpos hlt htile hext using fun u : S.turnBreaks δ =>
    exists_iterate_isExtreme hS hδ u.2
  let E := fun δ : ℤ => {u : R.Flag S.pts //
    S.IsExtreme δ u ∧ S.IsInner u ∧ S.IsInner (S.changeEnd u)}
  let f : S.turnBreaks δ → E (-δ) ⊕ E δ := fun u =>
    if h : S.IsExtreme (-δ) (R.changeSide S.pts (S.flagTurn^[i u] u.1.1)) then
      .inl ⟨_, h, (htile u).1.changeSide, (htile u).2.2.1⟩
    else .inr ⟨_, (hext u).resolve_left h, (htile u).2.1.changeSide, (htile u).2.2.2⟩
  have hiter : ∀ (a b : S.turnBreaks δ), i a ≤ i b →
      S.flagTurn^[i a] a.1.1 = S.flagTurn^[i b] b.1.1 → a = b := by
    intro a b hab e
    rw [show i b = i a + (i b - i a) by omega, Function.iterate_add_apply] at e
    replace e := (S.flagTurn.injective.iterate (i a)) e
    rcases Nat.eq_zero_or_pos (i b - i a) with h0 | h0
    · rw [h0] at e
      exact Subtype.ext (Subtype.ext e)
    · exact absurd (e ▸ hlt b _ h0 (by have := hpos a; omega)) a.1.2
  have hf : Function.Injective f := fun a b e => by
    have key : S.flagTurn^[i a] a.1.1 = S.flagTurn^[i b] b.1.1 := by
      simp only [f] at e
      split at e <;> split at e <;>
        simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e
      · exact (R.changeSide S.pts).injective (congrArg Subtype.val e)
      · exact S.changeEnd.injective ((R.changeSide S.pts).injective (congrArg Subtype.val e))
    rcases le_total (i a) (i b) with h | h
    · exact hiter a b h key
    · exact (hiter b a h key.symm).symm
  calc _ ≤ Nat.card (E (-δ) ⊕ E δ) := Nat.card_le_card_of_injective f hf
    _ ≤ _ := by
      rw [Nat.card_sum]
      have h₁ := card_isExtreme_le (S := S) hS (δ := -δ) (by rcases hδ with rfl | rfl <;> decide)
      have h₂ := card_isExtreme_le (S := S) hS (δ := δ) (by rcases hδ with rfl | rfl <;> decide)
      simp only [E]
      omega

/-- **There are at most `24 n ^ 2` kinds of tiles.** -/
theorem card_tileKinds_le (hS : S.NoGapChord) : S.tileKinds.card ≤ 24 * n ^ 2 := by
  classical
  let := Fintype.ofFinite (R.Flag S.pts)
  let A := univ.filter fun u : R.Flag S.pts =>
    S.IsExtreme 1 u ∧ S.IsInner u ∧ S.IsInner (S.changeEnd u)
  let B := univ.filter fun u : R.Flag S.pts =>
    S.IsExtreme (-1) u ∧ S.IsInner u ∧ S.IsInner (S.changeEnd u)
  have hA : A.card ≤ 8 * n ^ 2 := by
    have := card_isExtreme_le (S := S) hS (δ := 1) one_ne_zero
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  have hB : B.card ≤ 8 * n ^ 2 := by
    have := card_isExtreme_le (S := S) hS (δ := -1) (by decide)
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  have h₀ := S.isBorderedSurface.invol₀
  have h₁ := S.isBorderedSurface.invol₁
  have hsub : S.tileKinds ⊆ (A ∪ B.image (R.changeSide S.pts) ∪
      A.image fun w => S.changeEnd (R.changeSide S.pts w)).image S.tileKind := by
    intro K hK
    obtain ⟨u₀, hu₀, rfl⟩ := mem_image.1 hK
    obtain ⟨u, hu, hmax⟩ := exists_max_image (univ.filter fun v => S.tileKind v = S.tileKind u₀)
      S.height ⟨u₀, by simp⟩
    have hk := (mem_filter.1 hu).2
    have htu : S.IsTile u := (mem_filter.1 hu₀).2.of_tileKind hk
    refine mem_image.2 ⟨u, ?_, hk⟩
    simp only [mem_union]
    by_cases hext : S.IsExtreme 1 u
    · exact Or.inl (Or.inl (mem_filter.2 ⟨mem_univ _, hext, htu.1, htu.2.1⟩))
    simp only [IsExtreme, one_mul, not_forall, not_le] at hext
    obtain ⟨v, hv, hve, hvh⟩ := hext
    obtain ⟨w, hw, hwh⟩ := exists_height_eq htu.1 hv (j := S.height u + 1)
      (by omega) (by omega)
    have hne : S.tileKind w ≠ S.tileKind u := fun e => by
      have := hmax w (mem_filter.2 ⟨mem_univ _, e.trans hk⟩)
      omega
    have hwe := endSite_of_between hS htu.1 hv hw hve (by omega) (by omega)
    rcases isExtreme_of_tileKind_ne hS (Or.inl rfl) htu hw hwe hwh hne with h | h
    · exact Or.inl (Or.inr (mem_image.2 ⟨_, mem_filter.2
        ⟨mem_univ _, h, htu.1.changeSide, htu.2.2.1⟩, h₁ u⟩))
    · exact Or.inr (mem_image.2 ⟨_, mem_filter.2
        ⟨mem_univ _, h, htu.2.1.changeSide, htu.2.2.2⟩, by rw [h₁, h₀]⟩)
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  refine (card_union_le _ _).trans ?_
  refine (Nat.add_le_add (card_union_le _ _) card_image_le).trans ?_
  have := card_image_le (s := B) (f := R.changeSide S.pts)
  omega

omit [NeZero n] in
/-- A flag at an interior point. -/
theorem isInner_of_pointOf {x : R.Flag S.pts} {q} (h : S.pointOf x = .inl q) : S.IsInner x := by
  obtain ⟨⟨k, p, b⟩, hx⟩ := x
  rcases p with p | p
  · exact ⟨p, rfl⟩
  · exact absurd h (by rw [pointOf_inr]; simp)

/-- The other side of a good flag is good. -/
theorem IsGood.saddleSide {x : S.Saddle} (h : S.IsGood x) : S.IsGood (S.saddleSide x) := by
  have hb := S.isBorderedSurface
  have hconj : ∀ z, S.polyTurn (S.saddleSide (S.polyTurn z)) = S.saddleSide z := fun z =>
    Subtype.ext (by simp [Sheet.polyTurn, Sheet.saddleSide, hb.invol₀, hb.invol₁])
  have hstep : ∀ i, S.polyTurn^[i] (S.saddleSide x) = S.saddleSide (S.polyTurn^[3 * i] x) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      conv_lhs => rw [← h.1, ← Function.iterate_add_apply, show 3 * i + 4 = (3 * (i + 1)) + 1
        by omega, Function.iterate_succ_apply', hconj]
  refine ⟨?_, fun i => ?_⟩
  · rw [hstep, show 3 * 4 = 4 + 4 + 4 from rfl, Function.iterate_add_apply,
      Function.iterate_add_apply, h.1, h.1, h.1]
  · obtain ⟨q, hq, hv⟩ := h.2 (3 * i)
    exact ⟨q, by rw [hstep]; exact (S.pointOf_changeSide _).trans hq, hv⟩

/-- The other end of a good flag is good. -/
theorem IsGood.endTurn {x : S.Saddle} (h : S.IsGood x) : S.IsGood (S.endTurn x) := by
  rw [show S.endTurn x = S.polyTurn (S.saddleSide x) from Subtype.ext (by
    simp [Sheet.polyTurn, Sheet.saddleSide, Sheet.endTurn, S.isBorderedSurface.invol₁])]
  exact h.saddleSide.polyTurn

/-- A good flag reads a tile. -/
theorem IsGood.isTile {x : S.Saddle} (h : S.IsGood x) : S.IsTile x.1 := by
  have hin : ∀ {y : S.Saddle}, S.IsGood y → S.IsInner y.1 := fun {y} hy =>
    (hy.2 0).elim fun q hq => isInner_of_pointOf hq.1
  exact ⟨hin h, hin h.endTurn, hin h.saddleSide.endTurn, hin h.endTurn.saddleSide.endTurn⟩

omit [NeZero n] in
/-- The kind at the other end. -/
theorem tileKind_changeEnd_eq {u v : R.Flag S.pts} (h : S.tileKind v = S.tileKind u) :
    S.tileKind (S.changeEnd v) = S.tileKind (S.changeEnd u) := by
  obtain ⟨⟨h₁, h₂, h₃⟩, he, he₂, he₃⟩ := tileKind_eq_iff.1 h
  refine tileKind_eq_iff.2 ⟨⟨h₁, h₂, he⟩, ?_, he₃, ?_⟩
  · simpa only [endSite, S.isBorderedSurface.invol₀] using h₃
  · rwa [S.isBorderedSurface.invol₀, S.isBorderedSurface.invol₀]

/-- **Sides of good flags of one kind have one kind.** -/
theorem IsGood.tileKind_saddleSide_eq {x y : S.Saddle} (hx : S.IsGood x) (hy : S.IsGood y)
    (h : S.tileKind y.1 = S.tileKind x.1) :
    S.tileKind (S.saddleSide y).1 = S.tileKind (S.saddleSide x).1 := by
  have hb := S.isBorderedSurface
  have key : ∀ z : S.Saddle, S.IsGood z →
      S.endSite (R.changeSide S.pts (S.changeEnd (R.changeSide S.pts z.1))) =
        S.endSite (R.changeSide S.pts (S.changeEnd z.1)) := fun z hz => by
    have e := congrArg Subtype.val hz.1
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Sheet.polyTurn,
      Perm.subtypePerm_apply, Perm.mul_apply] at e
    have e' : S.changeEnd (R.changeSide S.pts (S.changeEnd (R.changeSide S.pts z.1))) =
        R.changeSide S.pts (S.changeEnd (R.changeSide S.pts (S.changeEnd z.1))) := by
      apply (R.changeSide S.pts).injective
      apply S.changeEnd.injective
      apply (R.changeSide S.pts).injective
      apply S.changeEnd.injective
      rw [e, hb.invol₁, hb.invol₀, hb.invol₁, hb.invol₀]
    simp only [endSite]
    rw [e', S.site_changeSide]
  obtain ⟨ha, he, he₂, he₃⟩ := tileKind_eq_iff.1 h
  refine tileKind_eq_iff.2 ⟨ha.changeSide, he₂, ?_, ?_⟩
  · show S.endSite (R.changeSide S.pts (R.changeSide S.pts y.1)) =
      S.endSite (R.changeSide S.pts (R.changeSide S.pts x.1))
    rw [hb.invol₁, hb.invol₁, he]
  · show S.endSite (R.changeSide S.pts (S.changeEnd (R.changeSide S.pts y.1))) =
      S.endSite (R.changeSide S.pts (S.changeEnd (R.changeSide S.pts x.1)))
    rw [key y hy, key x hx, he₃]

end Sheet

end LowDimensionalTopology.Matching
