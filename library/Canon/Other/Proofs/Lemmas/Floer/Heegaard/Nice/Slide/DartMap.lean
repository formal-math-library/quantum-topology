import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Algorithm.Slide
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerMap
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.AlphaEdges
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.BetaEdges
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Side

/-!
# The darts of a slid system are those of the slid map

Where the bridge of a site runs between the edges of `t` and `e`, the old darts and two new ones
for each dart of the circle slid over on the side of `e` are all the darts after the slide, and
the four involutions are those of `SquareMap.slide`.

## Main definitions

* `Canon.Floer.Heegaard.CurveSystem.SlideSite.slideDart`: the dart after the slide;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.slideEquiv`: the same as a bijection.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.SlideSite.slideEquiv_sA`,
  `Canon.Floer.Heegaard.CurveSystem.SlideSite.slideEquiv_sB`,
  `Canon.Floer.Heegaard.CurveSystem.SlideSite.slideEquiv_fA`,
  `Canon.Floer.Heegaard.CurveSystem.SlideSite.slideEquiv_fB`: the involutions.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Canon.Floer.Heegaard.CurveSystem

open Slide Nice

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} {F : H.CurveFrame o}

theorem CurveFrame.OnEdge.sideOf_eq {a : Bool} {i : Fin m} {u : ℝ} {v : Bool} {d : H.Dart}
    (h : F.OnEdge a i u v d) : F.sideOf a d = (i, v) :=
  let ⟨_, _, _, _, _, hd⟩ := h
  hd.sideOf_eq

namespace SlideSite

variable [T2Space S] (site : H.SlideSite o)

theorem oldDart_flipDart (b : Bool) (d : H.Dart) :
    site.slidSystem.flipDart b (site.oldDart F d) = site.oldDart F (H.flipDart b d) := by
  obtain ⟨j, t, σ, v, h⟩ := F.exists_dartAt true d
  cases b
  · exact (site.oldDart_dartAt_true h).flip_direction.eq
      (site.oldDart_dartAt_true h.flip_direction)
  · exact (site.oldDart_dartAt_true h).flip_side.eq (site.oldDart_dartAt_true h.flip_side)

omit [T2Space S] in
/-- A dart of a foot has a name along it with time in the unit interval. -/
theorem exists_dartAt_foot (hf : site.HasFootBands F) {b : Bool} {d : H.Dart}
    (hd : (F.sideOf false d).1 = site.foot b) :
    ∃ x σ v, x ∈ Ioo (0 : ℝ) 1 ∧ F.DartAt false (site.foot b) x σ v d := by
  obtain ⟨i, x, σ, v, h⟩ := F.exists_dartAt false d
  obtain rfl := site.foot_eq_of_sideOf hd h
  refine ⟨Int.fract x, σ, v, site.fract_mem_Ioo hf h.mem_times, ?_⟩
  have := h.add_int (-⌊x⌋)
  rwa [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor] at this

omit [T2Space S] in
theorem sideOf_flipDart_fst {d : H.Dart} (hd : (F.sideOf false d).1 = site.over) (b : Bool) :
    (F.sideOf false (H.flipDart b d)).1 = site.over := by
  obtain ⟨i, t, σ, v, h⟩ := F.exists_dartAt false d
  obtain rfl := site.foot_eq_of_sideOf (b := true) hd h
  cases b
  exacts [congrArg Prod.fst h.flip_side.sideOf_eq, congrArg Prod.fst h.flip_direction.sideOf_eq]

theorem topDart_flipDart (hf : site.HasFootBands F) {d : H.Dart}
    (hd : (F.sideOf false d).1 = site.over) (b : Bool) :
    site.slidSystem.flipDart b (site.topDart hf d hd) =
      site.topDart hf (H.flipDart b d) (site.sideOf_flipDart_fst hd b) := by
  obtain ⟨x, σ, v, hx, h⟩ := site.exists_dartAt_foot hf (b := true) hd
  cases b
  · exact (site.topDart_dartAt hf hd hx h).flip_side.eq
      (site.topDart_dartAt hf _ hx h.flip_side)
  · exact (site.topDart_dartAt hf hd hx h).flip_direction.eq
      (site.topDart_dartAt hf _ hx h.flip_direction)

theorem topDart_congr (hf : site.HasFootBands F) {d d' : H.Dart} (he : d = d')
    (hd : (F.sideOf false d).1 = site.over) (hd' : (F.sideOf false d').1 = site.over) :
    site.topDart hf d hd = site.topDart hf d' hd' := by
  subst he
  rfl

/-- The dart after the slide: an old dart, or one on the parallel next to a dart below the circle
slid over, within the strip for `true`. -/
def slideDart (hf : site.HasFootBands F) :
    H.Dart ⊕ {x : H.Dart // site.IsBelow F x} × Bool → site.slidSystem.Dart
  | .inl x => site.oldDart F x
  | .inr (x, false) => site.topDart hf x.1 x.2.fst_eq
  | .inr (x, true) =>
      site.topDart hf (H.flipDart false x.1) (site.sideOf_flipDart_fst x.2.fst_eq false)

theorem slideDart_injective (hf : site.HasFootBands F) : Injective (site.slideDart hf) := by
  have hold : Injective (site.oldDart F) := fun x y he => by
    obtain ⟨j, t, σ, v, hx⟩ := F.exists_dartAt true x
    obtain ⟨j', t', σ', v', hy⟩ := F.exists_dartAt true y
    obtain ⟨rfl, rfl, rfl, n, rfl⟩ :=
      (site.oldDart_dartAt_true hx).rep_eq (he ▸ site.oldDart_dartAt_true hy)
    exact (hx.add_int n).eq hy
  have htop : ∀ {x y : H.Dart} (hx : (F.sideOf false x).1 = site.over)
      (hy : (F.sideOf false y).1 = site.over),
      site.topDart hf x hx = site.topDart hf y hy → x = y := by
    intro x y hx hy he
    obtain ⟨a, σ, v, ha, hxa⟩ := site.exists_dartAt_foot hf (b := true) hx
    obtain ⟨c, σ', v', hc, hyc⟩ := site.exists_dartAt_foot hf (b := true) hy
    obtain ⟨-, rfl, rfl, n, hn⟩ :=
      (site.topDart_dartAt hf hx ha hxa).rep_eq (he ▸ site.topDart_dartAt hf hy hc hyc)
    obtain ⟨haw, haI⟩ := site.slidTime_mem_half hf ha hxa.mem_times
    obtain ⟨hcw, hcI⟩ := site.slidTime_mem_half hf hc hyc.mem_times
    simp only [cond_true, mem_Ioo] at haI hcI
    obtain rfl : n = 0 := by
      refine int_eq_zero_of_abs_lt (abs_lt.2 ⟨?_, ?_⟩) <;> linarith
    rw [Int.cast_zero, add_zero] at hn
    rcases lt_trichotomy a c with h | rfl | h
    · simpa [hn] using site.slidTime_lt (b := true) haw ha hcw hc h
    · exact hxa.eq hyc
    · simpa [hn] using site.slidTime_lt (b := true) hcw hc haw ha h
  have hne : ∀ (x y : H.Dart) (hy : (F.sideOf false y).1 = site.over),
      site.oldDart F x ≠ site.topDart hf y hy := by
    intro x y hy he
    obtain ⟨c, σ', v', hc, hyc⟩ := site.exists_dartAt_foot hf (b := true) hy
    have htY := site.topDart_dartAt hf hy hc hyc
    by_cases hl : (F.sideOf false x).1 = site.src
    · obtain ⟨a, σ, v, ha, hxa⟩ := site.exists_dartAt_foot hf (b := false) hl
      obtain ⟨-, -, -, n, hn⟩ := (site.oldDart_dartAt_src hf ha hxa).rep_eq (he ▸ htY)
      obtain ⟨-, haI⟩ := site.slidTime_mem_half hf ha hxa.mem_times
      obtain ⟨-, hcI⟩ := site.slidTime_mem_half hf hc hyc.mem_times
      simp only [cond_true, cond_false, mem_Ioo] at haI hcI
      obtain rfl : n = 0 := by
        refine int_eq_zero_of_abs_lt (abs_lt.2 ⟨?_, ?_⟩) <;> linarith
      simp only [Int.cast_zero, add_zero] at hn
      linarith
    · obtain ⟨l, a, σ, v, hxa⟩ := F.exists_dartAt false x
      rw [hxa.sideOf_eq] at hl
      exact hl ((site.oldDart_dartAt hl hxa).rep_eq (he ▸ htY)).1.symm
  rintro (x | ⟨x, _ | _⟩) (y | ⟨y, _ | _⟩) he <;> simp only [slideDart] at he
  · exact congrArg _ (hold he)
  · exact absurd he (hne _ _ _)
  · exact absurd he (hne _ _ _)
  · exact absurd he.symm (hne _ _ _)
  · exact congrArg (fun z => Sum.inr (z, false)) (Subtype.ext (htop _ _ he))
  · exfalso
    obtain ⟨a, σ, v, -, hya⟩ := site.exists_dartAt_foot hf (b := true) y.2.fst_eq
    have h1 := x.2
    rw [htop _ _ he, IsBelow, hya.flip_side.sideOf_eq, Prod.ext_iff] at h1
    have h2 := y.2
    rw [IsBelow, hya.sideOf_eq, Prod.ext_iff] at h2
    simp_all
  · exact absurd he.symm (hne _ _ _)
  · exfalso
    obtain ⟨a, σ, v, -, hxa⟩ := site.exists_dartAt_foot hf (b := true) x.2.fst_eq
    have h1 := y.2
    rw [← htop _ _ he, IsBelow, hxa.flip_side.sideOf_eq, Prod.ext_iff] at h1
    have h2 := x.2
    rw [IsBelow, hxa.sideOf_eq, Prod.ext_iff] at h2
    simp_all
  · refine congrArg (fun z => Sum.inr (z, true)) (Subtype.ext ?_)
    simpa [flipDart, flipSide_flipSide] using congrArg (H.flipDart false) (htop _ _ he)

theorem slideDart_surjective (hf : site.HasFootBands F) : Surjective (site.slideDart hf) := by
  intro D
  obtain ⟨i, u, σ, v, hD⟩ := (site.slidFrame F).exists_dartAt false D
  by_cases hi : i = site.src
  · subst hi
    obtain ⟨b, x, n, hx, hxt, rfl⟩ := site.slidTime_times_cases hf hD.mem_times
    obtain ⟨s, hs⟩ := F.exists_sign false (site.foot b) hxt
    cases b
    · obtain ⟨d, hd⟩ : ∃ d, F.DartAt false site.src x (!σ) (!v) d := ⟨_, hs _ _⟩
      have h := (site.oldDart_dartAt_src hf hx hd).add_int n
      rw [Bool.not_not, Bool.not_not] at h
      exact ⟨.inl d, h.eq hD⟩
    obtain ⟨d, hd⟩ : ∃ d, F.DartAt false site.over x σ v d := ⟨_, hs _ _⟩
    have h := (site.topDart_dartAt hf (congrArg Prod.fst hd.sideOf_eq) hx hd).add_int n
    cases v
    · exact ⟨.inr (⟨d, hd.sideOf_eq⟩, false), h.eq hD⟩
    · refine ⟨.inr (⟨H.flipDart false d, hd.flip_side.sideOf_eq⟩, true), Eq.trans ?_ (h.eq hD)⟩
      simp [slideDart, flipDart, flipSide_flipSide]
  · have hu : u ∈ F.times false i := by
      have h := hD.mem_times
      have hc : (site.slidFrame F).core false i u ∈ site.slidSystem.crossings := h
      rw [site.slidFrame_core_of_ne F hi, site.crossings_slidSystem] at hc
      refine hc.resolve_right ?_
      rintro ⟨x, hx, he⟩
      have hx' : ∀ n : ℤ, site.width / 2 ≤ |x - n| := fun n => by
        linarith [site.width_le_of_mem_alpha (b := true) hx n, site.width_pos]
      have hs : site.map (x, 5 / 2) ∈ site.slidCircle :=
        (site.mem_slidCircle_iff_of_forall (Or.inr (Or.inl (by norm_num))) hx').2 (Or.inr rfl)
      exact Set.disjoint_left.1 (site.disjoint_slidCircle_beta (F.disjoint false) hi) hs
        (he ▸ F.core_mem_circle false i u)
    obtain ⟨s, hs⟩ := F.exists_sign false i hu
    exact ⟨.inl _, (site.oldDart_dartAt hi (hs σ v)).eq hD⟩

attribute [local implicit_reducible] CurveFrame.toSquareMap

variable {t e : H.Dart} (hte : site.AreEnds F t e)

theorem mem_side_iff {site : H.SlideSite o} (hte : site.AreEnds F t e) {x : H.Dart} :
    x ∈ F.toSquareMap.side e ↔ site.IsBelow F x := by
  rw [F.mem_side_toSquareMap_iff, hte.onEdge_over.sideOf_eq]
  rfl

/-- The darts of the slid map are those of the slid system. -/
def slideEquiv : F.toSquareMap.SlideDart t e ≃ site.slidSystem.Dart :=
  (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.subtypeEquivRight fun _ => mem_side_iff hte).prodCongr (Equiv.refl Bool))).trans
    (Equiv.ofBijective _ ⟨site.slideDart_injective hte.hasFootBands,
      site.slideDart_surjective hte.hasFootBands⟩)

theorem slideEquiv_slideOld (x : H.Dart) :
    site.slideEquiv hte (SquareMap.slideOld (M := F.toSquareMap) t e x) =
      site.slideStart hte.hasFootBands x := by
  by_cases hx : x ∈ F.toSquareMap.side e
  · rw [SquareMap.slideOld_of_mem hx, slideStart, dif_pos ((mem_side_iff hte).1 hx)]
    rfl
  · rw [SquareMap.slideOld_of_notMem hx, slideStart, dif_neg (mt (mem_side_iff hte).2 hx)]
    rfl

variable {site} (h : F.toSquareMap.CanSlide t e)

theorem slideEquiv_sA (x : F.toSquareMap.SlideDart t e) :
    site.slideEquiv hte ((F.toSquareMap.slide t e h).sA x) =
      (site.slidFrame F).edgeStep true (site.slideEquiv hte x) := by
  have hstrip : ∀ (y : H.Dart) (hy : y ∈ F.toSquareMap.side e),
      (site.slidFrame F).edgeStep true (site.oldDart F y) =
        site.slideEquiv hte (.inr (⟨y, hy⟩, true)) := fun y hy =>
    site.edgeStep_true_oldDart_of_isBelow hte.hasFootBands ((mem_side_iff hte).1 hy)
  have hold : ∀ y : H.Dart,
      site.slideEquiv hte
          ((F.toSquareMap.slide t e h).sA (SquareMap.slideOld (M := F.toSquareMap) t e y)) =
        (site.slidFrame F).edgeStep true
          (site.slideEquiv hte (SquareMap.slideOld (M := F.toSquareMap) t e y)) :=
    fun y => by
      rw [SquareMap.slide_sA_old h y, site.slideEquiv_slideOld hte, site.slideEquiv_slideOld hte]
      exact (site.edgeStep_true_slideStart hte.hasFootBands y).symm
  rcases x with y | ⟨⟨y, hy⟩, _ | _⟩
  · by_cases hy : y ∈ F.toSquareMap.side e
    · rw [SquareMap.slide_sA_inl h hy]
      exact (hstrip y hy).symm
    · simpa only [SquareMap.slideOld_of_notMem hy] using hold y
  · simpa only [SquareMap.slideOld_of_mem hy] using hold y
  · refine Eq.trans ?_ ((congrArg _ (hstrip y hy)).trans rfl)
    rw [(site.slidFrame F).involutive_edgeStep true]
    rfl

theorem slideEquiv_fA (x : F.toSquareMap.SlideDart t e) :
    site.slideEquiv hte ((F.toSquareMap.slide t e h).fA x) =
      site.slidSystem.flipDart true (site.slideEquiv hte x) := by
  rcases x with y | ⟨⟨y, hy⟩, _ | _⟩
  · exact (site.oldDart_flipDart true y).symm
  · exact (site.topDart_flipDart hte.hasFootBands ((mem_side_iff hte).1 hy).fst_eq true).symm
  · refine Eq.trans ?_ (site.topDart_flipDart hte.hasFootBands
      (site.sideOf_flipDart_fst ((mem_side_iff hte).1 hy).fst_eq false) true).symm
    apply topDart_congr
    · exact Prod.ext rfl (flipSide_comm y.2).symm
    · exact site.sideOf_flipDart_fst
        (site.sideOf_flipDart_fst ((mem_side_iff hte).1 hy).fst_eq true) false

theorem slideEquiv_fB (x : F.toSquareMap.SlideDart t e) :
    site.slideEquiv hte ((F.toSquareMap.slide t e h).fB x) =
      site.slidSystem.flipDart false (site.slideEquiv hte x) := by
  rcases x with y | ⟨⟨y, hy⟩, _ | _⟩
  · exact (site.oldDart_flipDart false y).symm
  · exact (site.topDart_flipDart hte.hasFootBands ((mem_side_iff hte).1 hy).fst_eq false).symm
  · refine Eq.trans ?_ (site.topDart_flipDart hte.hasFootBands
      (site.sideOf_flipDart_fst ((mem_side_iff hte).1 hy).fst_eq false) false).symm
    apply topDart_congr
    · exact Prod.ext rfl (flipSide_flipSide false y.2).symm
    · exact ((mem_side_iff hte).1 hy).fst_eq

/-- The ends of the edge at the foot on the circle slid. -/
theorem AreEnds.onEdge_betaEnd {site : H.SlideSite o} (hte : site.AreEnds F t e) (b k : Bool) :
    F.OnEdge false site.src 0 (!k) (SquareMap.betaEnd (M := F.toSquareMap) t (b, k)) := by
  cases b <;> cases k
  exacts [hte.onEdge_src.edgeStep, hte.onEdge_src.edgeStep.flip_side, hte.onEdge_src,
    hte.onEdge_src.flip_side]

theorem slideEquiv_sB (x : F.toSquareMap.SlideDart t e) :
    site.slideEquiv hte ((F.toSquareMap.slide t e h).sB x) =
      (site.slidFrame F).edgeStep false (site.slideEquiv hte x) := by
  have hf := hte.hasFootBands
  have hbelow : ∀ y : F.toSquareMap.side e, site.IsBelow F y.1 := fun y => (mem_side_iff hte).1 y.2
  -- across the bridge
  have hbridge : ∀ b k, (site.slidFrame F).edgeStep false
      (site.oldDart F (SquareMap.betaEnd (M := F.toSquareMap) t (b, k))) =
        site.slideEquiv hte (.inr (SquareMap.slideEnd (M := F.toSquareMap) e b, k)) := by
    have hpar : ∀ d : H.Dart, (F.edgeStep false d).2.val % 2 ≠ d.2.val % 2 ∧
        (H.flipDart false d).2.val % 2 ≠ d.2.val % 2 := fun d =>
      ⟨CurveFrame.edgeStep_mod_two false d, flipSide_mod_two false d.2⟩
    have hend : ∀ b : Bool,
        F.OnEdge false site.over 0 false (SquareMap.slideEnd (M := F.toSquareMap) e b).1 := by
      intro b
      cases b
      exacts [hte.onEdge_over, hte.onEdge_over.edgeStep]
    intro b k
    obtain ⟨t1, t2⟩ := hpar t
    obtain ⟨t3, t4⟩ := hpar (F.edgeStep false t)
    obtain ⟨e1, e2⟩ := hpar e
    obtain ⟨e3, e4⟩ := hpar (F.edgeStep false e)
    have := hte.mod_two_src
    have := hte.mod_two_over
    cases k
    · refine site.edgeStep_false_bridge hf (hte.onEdge_betaEnd b false) (hend b) ?_
        (hbelow _).fst_eq
      cases b
      · show (F.edgeStep false t).2.val % 2 ≠ e.2.val % 2
        omega
      · show t.2.val % 2 ≠ (F.edgeStep false e).2.val % 2
        omega
    · refine site.edgeStep_false_bridge hf (hte.onEdge_betaEnd b true) (hend b).flip_side ?_
        (site.sideOf_flipDart_fst (hbelow _).fst_eq false)
      cases b
      · show (H.flipDart false (F.edgeStep false t)).2.val % 2 ≠
          (H.flipDart false e).2.val % 2
        omega
      · show (H.flipDart false t).2.val % 2 ≠
          (H.flipDart false (F.edgeStep false e)).2.val % 2
        omega
  rcases x with y | ⟨⟨y, hy⟩, l⟩
  · by_cases hy : ∃ p, SquareMap.betaEnd (M := F.toSquareMap) t p = y
    · obtain ⟨⟨b, l⟩, rfl⟩ := hy
      rw [SquareMap.slide_sB_betaEnd h]
      exact (hbridge b l).symm
    rw [SquareMap.slide_sB_inl h hy]
    show site.oldDart F (F.edgeStep false y) = _
    by_cases hl : (F.sideOf false y).1 = site.src
    · refine (site.edgeStep_false_footDart hf (b := false) hl fun v hon => hy ?_).symm
      rcases (hte.onEdge_betaEnd false (!v)).eq_or_eq_edgeStep
        (by rw [Bool.not_not]; exact hon) with he | he
      · exact ⟨(false, !v), he.symm⟩
      · refine ⟨(true, !v), Eq.trans ?_ he.symm⟩
        cases v
        · show H.flipDart false t = F.edgeStep false (H.flipDart false (F.edgeStep false t))
          rw [CurveFrame.edgeStep_flipDart, F.involutive_edgeStep false]
        · exact (F.involutive_edgeStep false t).symm
    · exact (site.edgeStep_false_oldDart F hl).symm
  · by_cases hy₁ : y = e
    · subst hy₁
      rw [SquareMap.slide_sB_end h hy false rfl]
      exact ((site.slidFrame F).involutive_edgeStep false).eq_iff.1 (hbridge false l) |>.trans rfl
    by_cases hy₂ : y = F.edgeStep false e
    · subst hy₂
      rw [SquareMap.slide_sB_end h hy true rfl]
      exact ((site.slidFrame F).involutive_edgeStep false).eq_iff.1 (hbridge true l) |>.trans rfl
    have hyb : site.IsBelow F y := (mem_side_iff hte).1 hy
    have hno : ∀ v, ¬ F.OnEdge false site.over 0 v y := fun v hon => by
      obtain rfl : v = false := (Prod.ext_iff.1 (hon.sideOf_eq.symm.trans hyb)).2
      rcases hte.onEdge_over.eq_or_eq_edgeStep hon with he | he
      exacts [hy₁ he, hy₂ he]
    have hval : (F.toSquareMap.slide t e h).sB (.inr (⟨y, hy⟩, l)) =
        .inr (⟨F.edgeStep false y, (SquareMap.sB_mem_side (M := F.toSquareMap) e).2 hy⟩, l) := by
      show SquareMap.slideSB (M := F.toSquareMap) t e (.inr (⟨y, hy⟩, l)) = _
      simp only [SquareMap.slideSB]
      rw [if_neg hy₁, if_neg (show y ≠ F.toSquareMap.sB e from hy₂)]
      rfl
    rw [hval]
    cases l
    · exact (site.edgeStep_false_footDart hf (b := true) hyb.fst_eq hno).symm
    · refine Eq.trans ?_ (site.edgeStep_false_footDart hf (b := true)
        (site.sideOf_flipDart_fst hyb.fst_eq false) fun v hon => hno (!v) ?_).symm
      · apply topDart_congr
        case he => exact (CurveFrame.edgeStep_flipDart false y).symm
        case hf => exact hf
        case hd =>
          exact site.sideOf_flipDart_fst (site.sideOf_edgeStep_foot (b := true) hyb.fst_eq) false
        case hd' =>
          exact site.sideOf_edgeStep_foot (b := true) (site.sideOf_flipDart_fst hyb.fst_eq false)
      · have := hon.flip_side
        rwa [show H.flipDart false (H.flipDart false y) = y from
          Prod.ext rfl (flipSide_flipSide false y.2)] at this

end SlideSite

end Canon.Floer.Heegaard.CurveSystem

end
