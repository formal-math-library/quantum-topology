/-
Exactness passes to the complex cut along a surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Coorientation
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Potential
import Canon.Lemmas.NormalSurfaces.Knottedness.RunPattern
import Mathlib.Algebra.BigOperators.Fin

/-!
# Exactness and cutting

A closed surface of the complex cut along a pattern is a closed surface of the complex: its
changes along the segments of an edge add up to changes along the darts, as along the new lakes
there is none. A height at the vertices accounting for these extends over the points, as an arc
cuts off whole regions of the cut complex and so joins points of one height.

## Main results

* `PatternedComplex.sum_sub_eq_zero_of_closed`: changes cancel on closed sets of darts.
* `PatternedComplex.IsExact.cut`: exactness passes to the cut along any pattern.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

variable {C : PatternedComplex} {A : Type*} [AddCommGroup A]

/-- Changes of a value along an injection cancel on a finite set that it keeps. -/
theorem sum_sub_eq_zero_of_closed {α : Type*} {f : α → α} (hf : Injective f)
    (F : α → A) (S : Finset α) (hS : ∀ u ∈ S, f u ∈ S) : ∑ u ∈ S, (F (f u) - F u) = 0 := by
  classical
  rw [Finset.sum_sub_distrib, sub_eq_zero, ← Finset.sum_image fun u _ v _ e => hf e]
  refine Finset.sum_congr (Finset.eq_of_subset_of_card_le ?_ ?_) fun _ _ => rfl
  · exact Finset.image_subset_iff.2 hS
  · rw [Finset.card_image_of_injective S hf]

namespace Pattern

variable (P : C.Pattern)

/-- The next dart of the cut complex along a rim tells the dart. -/
theorem cutNext_injective : Injective P.cutNext := fun u v e => by
  have h := congrArg (cutEquiv P) e
  rw [← cut_next, ← cut_next] at h
  exact (cutEquiv P).injective ((C.cut P).next.injective h)

/-- Reversing the gap after a point on the edge leads to the gap before its other side. -/
theorem succPlace_reverseGap_place {f : Perm (Fin C.size)} (hf : ∀ d, f (f d) = d)
    (hc : ∀ d, P.count (f d) = P.count d) {p : Point P.count} (hp : f p.1 ≠ p.1) :
    succPlace P.count (P.reverseGap f hc p.place) = (reversePoint f hf hc p).place := by
  have := p.2.2
  have hcp := hc p.1
  rw [succPlace, dif_pos (by simp only [reverseGap, Point.place, Fin.val_succ]; omega)]
  refine Place.ext_val (fst_reversePoint f hf hc p).symm ?_
  simp only [reverseGap, Point.place, Fin.val_succ, val_reversePoint hf hc hp]
  omega

/-- **Heights along the segments.** Values on the segments that no arc changes, from changes along
the segments that the closed sets of cut darts cancel: the points of an arc have one height. -/
theorem height_arc {Δ : P.CutDart → A} (halong : ∀ p, Δ (.along p) = 0)
    (hclosed : ∀ S : Finset P.CutDart, (∀ u ∈ S, P.cutNext u ∈ S) → ∑ u ∈ S, Δ u = 0)
    {F : Place P.count → A} (hF : ∀ x, F (succPlace P.count x) = F x + Δ (.seg x))
    (q : Point P.count) : F (P.arc q).place = F q.place := by
  classical
  have key : ∀ (d : Fin C.size) (q : Point P.count), C.SameRegion d q.1 →
      rimPos d q < rimPos d (P.arc q) → F (P.arc q).place = F q.place := by
    intro d q hq hlt
    have ha : C.SameRegion d (P.arc q).1 := hq.trans (P.sameRegion_arc q)
    set a := rimPos d q with hadef
    set b := rimPos d (P.arc q) with hbdef
    have hbL : b < rimLength P.count d := rimPos_lt ha
    let S₁ : Finset P.CutDart :=
      (Finset.Ico a b).image fun n => CutDart.seg (rimPlace P.count d n)
    let S₂ : Finset P.CutDart :=
      ({r | C.SameRegion d r.1 ∧ a < rimPos d r ∧ rimPos d r ≤ b} : Finset (Point P.count)).image
        CutDart.along
    have hS : ∀ u ∈ S₁ ∪ S₂, P.cutNext u ∈ S₁ ∪ S₂ := by
      intro u hu
      rcases Finset.mem_union.1 hu with hu | hu
      · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hu
        rw [Finset.mem_Ico] at hn
        have hsucc : rimPlace P.count d (n + 1) = succPlace P.count (rimPlace P.count d n) :=
          iterate_succ_apply' _ _ _
        have hreg : C.SameRegion d (rimPlace P.count d n).1 :=
          sameRegion_iterate_succPlace (⟨d, 0⟩ : Place P.count) n
        generalize rimPlace P.count d n = x at hsucc hreg ⊢
        by_cases hx : x.2.1 < P.count x.1
        · have hplace : rimPlace P.count d (n + 1) = Point.place ⟨x.1, ⟨x.2.1, hx⟩⟩ := by
            rw [hsucc, succPlace, dif_pos hx]
            rfl
          have hpos : rimPos d (⟨x.1, ⟨x.2.1, hx⟩⟩ : Point P.count) = n + 1 :=
            rimPlace_injOn d (rimPos_lt hreg) (by omega)
              ((rimPlace_rimPos (p := (⟨x.1, ⟨x.2.1, hx⟩⟩ : Point P.count)) hreg).trans hplace.symm)
          refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨x.1, ⟨x.2.1, hx⟩⟩, ?_, ?_⟩)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hreg, by omega, by omega⟩
          · simp only [cutNext, dif_pos hx]
        · have hcorner : rimPlace P.count d (n + 1) = ⟨C.next x.1, 0⟩ := by
            rw [hsucc, succPlace, dif_neg hx]
          have hne : n + 1 ≠ b := fun e => by
            have h := congrArg (fun y : Place P.count => y.2.1)
              ((rimPlace_rimPos (count := P.count) ha).symm.trans (by rw [← hbdef, ← e, hcorner]))
            simp [Point.place] at h
          refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨n + 1, ?_, ?_⟩)
          · exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
          · rw [hcorner, cutNext, dif_neg hx]
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        obtain ⟨hr, har, hrb⟩ := hr
        have hr' : C.SameRegion d (P.arc r).1 := hr.trans (P.sameRegion_arc r)
        refine Finset.mem_union_left _ (Finset.mem_image.2
          ⟨rimPos d (P.arc r), ?_, by rw [rimPlace_rimPos hr']; rfl⟩)
        rcases Nat.lt_or_eq_of_le hrb with h | h
        · have := (between_place_iff hq ha hr').1
            (P.between_arc q r ((between_place_iff hq ha hr).2 (Or.inl ⟨har, h⟩)))
          exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
        · have e : r.place = (P.arc q).place := by
            rw [← rimPlace_rimPos hr, ← rimPlace_rimPos ha, h]
          have e' : r = P.arc q := Point.ext_val (congrArg (fun y : Place P.count => y.1) e)
            (by simpa [Point.place] using congrArg (fun y : Place P.count => y.2.1) e)
          rw [e', P.arc_arc]
          exact Finset.mem_Ico.2 ⟨le_rfl, hlt⟩
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.2 fun u h₁ h₂ => by
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 h₁
      obtain ⟨r, -, hr⟩ := Finset.mem_image.1 h₂
      simp at hr
    have hsum := hclosed _ hS
    rw [Finset.sum_union hdisj, Finset.sum_eq_zero (s := S₂) fun u hu => by
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hu
        exact halong r, add_zero,
      Finset.sum_image fun m hm n hn e => rimPlace_injOn d
        (by have := (Finset.mem_Ico.1 hm).2; omega) (by have := (Finset.mem_Ico.1 hn).2; omega)
        (CutDart.seg.inj e)] at hsum
    have htel : ∀ m, a ≤ m → F (rimPlace P.count d m) =
        F (rimPlace P.count d a) + ∑ n ∈ Finset.Ico a m, Δ (.seg (rimPlace P.count d n)) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top hm, ← add_assoc, ← ih, rimPlace, iterate_succ_apply']
        exact hF _
    have h := htel b hlt.le
    rw [hsum, add_zero, rimPlace_rimPos ha, rimPlace_rimPos hq] at h
    exact h
  have hq : C.SameRegion q.1 q.1 := Perm.SameCycle.refl _ _
  have ha : C.SameRegion q.1 (P.arc q).1 := P.sameRegion_arc q
  rcases lt_trichotomy (rimPos q.1 q) (rimPos q.1 (P.arc q)) with h | h | h
  · exact key q.1 q hq h
  · refine absurd (Point.ext_val ?_ ?_) (P.arc_ne q)
    all_goals
      have e : (P.arc q).place = q.place := by
        rw [← rimPlace_rimPos ha, ← rimPlace_rimPos hq, h]
    · exact congrArg (fun y : Place P.count => y.1) e
    · simpa [Point.place] using congrArg (fun y : Place P.count => y.2.1) e
  · have := key q.1 (P.arc q) ha (by rwa [P.arc_arc])
    rw [P.arc_arc] at this
    exact this.symm

end Pattern

/-- **The changes along the segments of each dart add up to a cocycle.** -/
theorem Pattern.isCocycle_segSum (P : C.Pattern) {Δ : P.CutDart → A}
    (hflip : ∀ x : Place P.count, Δ (.seg (P.reverseGap C.flip P.count_flip x)) = -Δ (.seg x))
    (hglue : ∀ x : Place P.count, C.kind x.1 = .glued →
      Δ (.seg (P.reverseGap C.glue P.count_glue x)) = -Δ (.seg x))
    (halong : ∀ p, Δ (.along p) = 0)
    (hclosed : ∀ S : Finset P.CutDart, (∀ u ∈ S, P.cutNext u ∈ S) → ∑ u ∈ S, Δ u = 0) :
    C.IsCocycle fun d => ∑ i, Δ (.seg ⟨d, i⟩) := by
  classical
  let w : Fin C.size → A := fun d => ∑ i, Δ (.seg ⟨d, i⟩)
  have hrev : ∀ (f : Perm (Fin C.size)) (hc : ∀ d, P.count (f d) = P.count d) (d : Fin C.size),
      (∀ x : Place P.count, x.1 = d → Δ (.seg (P.reverseGap f hc x)) = -Δ (.seg x)) →
        w (f d) = -w d := by
    intro f hc d hneg
    rw [← Finset.sum_neg_distrib]
    refine (Fintype.sum_equiv (Fin.revPerm.trans (finCongr (by rw [hc]))) _ _ fun i => ?_).symm
    rw [← hneg ⟨d, i⟩ rfl]
    refine congrArg (fun y => Δ (.seg y)) (Place.ext_val rfl ?_)
    simp [Pattern.reverseGap]
  refine ⟨fun d => hrev C.flip P.count_flip d fun x _ => hflip x,
    fun d hd => hrev C.glue P.count_glue d fun x e => hglue x (e ▸ hd), fun d => ?_⟩
  let S : Finset P.CutDart :=
    {u | C.SameRegion d (P.origin u) ∧ ∀ p, u ≠ .beside p}
  refine Eq.trans ?_ (hclosed S fun u hu => ?_)
  · rw [← Finset.sum_sigma (C.regionDarts d)
      (fun e => (Finset.univ : Finset (Fin (P.count e + 1)))) (fun x => Δ (.seg x)),
      ← Finset.sum_image (g := Pattern.CutDart.seg) (f := Δ) fun x _ y _ e =>
        Pattern.CutDart.seg.inj e]
    refine Finset.sum_subset (fun u hu => ?_) fun u hu hu' => ?_
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
      simp only [Finset.mem_sigma, mem_regionDarts] at hx
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx.1, fun p e => by cases e⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases u with x | p | p
      · exact absurd (Finset.mem_image.2 ⟨x, by simpa [Pattern.origin] using hu.1, rfl⟩) hu'
      · exact halong p
      · exact absurd rfl (hu.2 p)
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨h₁, h₂⟩ := P.sameRegion_origin_cutNext hu.2
    exact ⟨hu.1.trans h₁, h₂⟩

/-- A height that goes on along the segments goes on across reversed ones. -/
theorem Pattern.height_reverseGap (P : C.Pattern) {Δ : P.CutDart → A} {F : Place P.count → A}
    (hF : ∀ x, F (succPlace P.count x) = F x + Δ (.seg x)) (f : Perm (Fin C.size))
    (hc : ∀ d, P.count (f d) = P.count d) (x : Place P.count)
    (hneg : ∀ y : Place P.count, y.1 = x.1 → Δ (.seg (P.reverseGap f hc y)) = -Δ (.seg y))
    (hbase : F ⟨f x.1, 0⟩ = F ⟨x.1, Fin.last _⟩ + Δ (.seg ⟨x.1, Fin.last _⟩)) :
    F (P.reverseGap f hc x) = F x + Δ (.seg x) := by
  have hstep : ∀ d j (hj : j < P.count d),
      F ⟨d, ⟨j + 1, by omega⟩⟩ = F ⟨d, ⟨j, by omega⟩⟩ + Δ (.seg ⟨d, ⟨j, by omega⟩⟩) :=
    fun d j hj => by
      rw [← hF, succPlace, dif_pos (show (⟨d, ⟨j, by omega⟩⟩ : Place P.count).2.1 < _ from hj)]
  have key : ∀ m (hm : m ≤ P.count x.1),
      F ⟨f x.1, ⟨m, by rw [hc]; omega⟩⟩ = F ⟨x.1, ⟨P.count x.1 - m, by omega⟩⟩ +
        Δ (.seg ⟨x.1, ⟨P.count x.1 - m, by omega⟩⟩) := by
    intro m
    induction m with
    | zero => intro _; exact hbase
    | succ m ih =>
      intro hm
      have h1 := hneg ⟨x.1, ⟨P.count x.1 - m, by omega⟩⟩ rfl
      simp only [Pattern.reverseGap, show P.count x.1 - (P.count x.1 - m) = m by omega] at h1
      have h2 := hstep x.1 (P.count x.1 - (m + 1)) (by omega)
      simp only [show P.count x.1 - (m + 1) + 1 = P.count x.1 - m by omega] at h2
      rw [hstep (f x.1) m (by rw [hc]; omega), ih (by omega), h1, h2]
      abel
  have hk := key (P.count x.1 - x.2.1) (Nat.sub_le _ _)
  simp only [show P.count x.1 - (P.count x.1 - x.2.1) = x.2.1 by omega] at hk
  exact hk

/-- Heights on the segments that the changes account for extend to the darts of the cut. -/
theorem Pattern.exists_cutHeight (P : C.Pattern) {Δ : P.CutDart → A}
    (halong : ∀ p, Δ (.along p) = 0) (hbeside : ∀ p, Δ (.beside p) = 0)
    (hclosed : ∀ S : Finset P.CutDart, (∀ u ∈ S, P.cutNext u ∈ S) → ∑ u ∈ S, Δ u = 0)
    (hflip : ∀ u, Δ (P.cutFlip u) = -Δ u)
    (hglueseg : ∀ x : Place P.count, C.kind x.1 = .glued →
      Δ (.seg (P.reverseGap C.glue P.count_glue x)) = -Δ (.seg x))
    {F : Place P.count → A} (hF : ∀ x, F (succPlace P.count x) = F x + Δ (.seg x))
    (hFflip : ∀ x, F (P.reverseGap C.flip P.count_flip x) = F x + Δ (.seg x))
    (hFglue : ∀ x, C.kind x.1 = .glued →
      F (P.reverseGap C.glue P.count_glue x) = F x + Δ (.seg x)) :
    ∃ G : P.CutDart → A, (∀ u, G (P.cutNext u) = G u + Δ u) ∧
      (∀ u, G (P.cutNext (P.cutFlip u)) = G u) ∧
      ∀ u, P.cutKind u = .glued → G (P.cutGlue u) = G u + Δ u := by
  classical
  have hflipseg : ∀ x : Place P.count,
      Δ (.seg (P.reverseGap C.flip P.count_flip x)) = -Δ (.seg x) := fun x => hflip (.seg x)
  have hFpoint : ∀ p : Point P.count, F (P.flipPoint p).place = F p.place := fun p => by
    rw [show (P.flipPoint p).place = succPlace P.count (P.reverseGap C.flip P.count_flip p.place)
      from (P.succPlace_reverseGap_place C.flip_flip P.count_flip (C.flip_ne _)).symm, hF,
      hFflip, hflipseg]
    abel
  have hFgluePoint : ∀ p : Point P.count, C.kind p.1 = .glued →
      F (P.gluePoint p).place = F p.place := fun p hp => by
    rw [show (P.gluePoint p).place = succPlace P.count (P.reverseGap C.glue P.count_glue p.place)
      from (P.succPlace_reverseGap_place C.glue_glue P.count_glue ((C.glue_ne_iff _).2 hp)).symm,
      hF, hFglue _ hp, hglueseg _ hp]
    abel
  have hFarc : ∀ q, F (P.arc q).place = F q.place := P.height_arc halong hclosed hF
  let G : P.CutDart → A
    | .seg x => F x
    | .along p => F p.place
    | .beside p => F (P.arc p).place
  have hGnext : ∀ u, G (P.cutNext u) = G u + Δ u := by
    rintro (x | p | p)
    · refine Eq.trans ?_ (hF x)
      by_cases hx : x.2.1 < P.count x.1
      · rw [Pattern.cutNext, dif_pos hx, succPlace, dif_pos hx]
        rfl
      · rw [Pattern.cutNext, dif_neg hx, succPlace, dif_neg hx]
    · simp only [Pattern.cutNext, G, halong, add_zero, hFarc]
    · simp only [Pattern.cutNext, G, hbeside, add_zero, hFpoint, hFarc]
  have hGflip : ∀ u, G (P.cutFlip u) = G u + Δ u := by
    rintro (x | p | p)
    · exact hFflip x
    · simp only [Pattern.cutFlip, G, halong, add_zero, hFarc]
    · simp only [Pattern.cutFlip, G, hbeside, add_zero, hFarc]
  have hGrot : ∀ u, G (P.cutNext (P.cutFlip u)) = G u := fun u => by
    rw [hGnext, hGflip, hflip]
    abel
  have hGglue : ∀ u, P.cutKind u = .glued → G (P.cutGlue u) = G u + Δ u := by
    rintro (x | p | p) hu
    · rw [Pattern.cutGlue, if_pos (show C.kind x.1 = .glued from hu)]
      exact hFglue x hu
    · simp only [Pattern.cutGlue, if_pos (show C.kind p.1 = .glued from hu), G, halong, add_zero]
      rw [hFgluePoint _ (by rw [P.kind_arc]; exact hu), hFarc]
    · exact absurd hu (by simp [Pattern.cutKind])
  exact ⟨G, hGnext, hGrot, hGglue⟩

/-- A cocycle that vanishes off the glued darts of an exact spherical complex is null. -/
theorem IsExact.isNull_of_isCocycle [Finite A] (hC : C.IsSpherical) (hex : C.IsExact A)
    {w : Fin C.size → A} (hw : C.IsCocycle w) (hw0 : ∀ d, C.kind d ≠ .glued → w d = 0) :
    C.IsNull w := by
  obtain ⟨h, hrot, hfl⟩ := hC.exists_cellPotential hw.flip fun d => by
    convert hw.rim d using 2
    ext e
    simp
  have hnext : ∀ d, h (C.next d) = h d + w d := fun d => by rw [next_apply, hrot, hfl]
  have hh : C.IsClosedLevel h :=
    ⟨isLevel_of_isCocycle hw (fun d hd => hw0 d (by rw [hd]; decide)) hrot hnext,
      fun d hd => by rw [hnext, hw0 d (by rw [hd]; decide), add_zero]⟩
  obtain ⟨g, hg, hgw⟩ := (hasZeroClass_iff_isNull hh.toIsLevel).1 (hex h hh)
  refine ⟨g, hg, fun d => ?_⟩
  rw [hgw]
  simp only [hnext]
  abel

/-- **Exactness passes to the cut along any pattern.** -/
theorem IsExact.cut [Finite A] (hC : C.IsSpherical) (hex : C.IsExact A) (P : C.Pattern) :
    (C.cut P).IsExact A := by
  classical
  intro H hH
  rw [hasZeroClass_iff_isNull hH.toIsLevel]
  have hco := hH.toIsLevel.isCocycle
  let Δ : P.CutDart → A := fun u => H (cutEquiv P (P.cutNext u)) - H (cutEquiv P u)
  have hΔ : ∀ u, H ((C.cut P).next (cutEquiv P u)) - H (cutEquiv P u) = Δ u := fun u => by
    rw [cut_next]
  have hbeside : ∀ p, Δ (.beside p) = 0 := fun p => by
    rw [← hΔ, hH.apply_next_lake _ (by rw [cut_kind]; rfl), sub_self]
  have hflip : ∀ u, Δ (P.cutFlip u) = -Δ u := fun u => by
    have h := hco.flip (cutEquiv P u)
    simp only [cut_flip] at h
    rw [← hΔ, ← hΔ]
    exact h
  have hglue : ∀ u, P.cutKind u = .glued → Δ (P.cutGlue u) = -Δ u := fun u hu => by
    have h := hco.glue (cutEquiv P u) (by rw [cut_kind]; exact hu)
    simp only [cut_glue] at h
    rw [← hΔ, ← hΔ]
    exact h
  have halong : ∀ p, Δ (.along p) = 0 := fun p => by
    rw [← neg_eq_zero, ← hflip]
    exact hbeside p
  have hclosed : ∀ S : Finset P.CutDart, (∀ u ∈ S, P.cutNext u ∈ S) → ∑ u ∈ S, Δ u = 0 :=
    fun S hS => sum_sub_eq_zero_of_closed P.cutNext_injective (fun u => H (cutEquiv P u)) S hS
  have hend : ∀ d, C.kind d ≠ .glued → ∀ i, Δ (.seg ⟨d, i⟩) = 0 := fun d hd i => by
    rw [← hΔ, sub_eq_zero]
    cases hk : C.kind d with
    | glued => exact absurd hk hd
    | lake => exact hH.apply_next_lake _ (by rw [cut_kind]; exact hk)
    | cap => exact hH.apply_next_cap _ (by rw [cut_kind]; exact hk)
  -- the changes along the darts are the changes of a closed level
  let w : Fin C.size → A := fun d => ∑ i, Δ (.seg ⟨d, i⟩)
  have hflipseg : ∀ x : Place P.count,
      Δ (.seg (P.reverseGap C.flip P.count_flip x)) = -Δ (.seg x) := fun x => hflip (.seg x)
  have hglueseg : ∀ x : Place P.count, C.kind x.1 = .glued →
      Δ (.seg (P.reverseGap C.glue P.count_glue x)) = -Δ (.seg x) := fun x hx => by
    have h := hglue (.seg x) hx
    rw [Pattern.cutGlue, if_pos hx] at h
    exact h
  have hw : C.IsCocycle w := P.isCocycle_segSum hflipseg hglueseg halong hclosed
  have hw0 : ∀ d, C.kind d ≠ .glued → w d = 0 := fun d hd =>
    Finset.sum_eq_zero fun i _ => hend d hd i
  obtain ⟨g, hg, hgw⟩ := hex.isNull_of_isCocycle hC hw hw0
  -- the heights at the vertices extend along the segments
  let Δn : Fin C.size → ℕ → A := fun d j =>
    if hj : j < P.count d + 1 then Δ (.seg ⟨d, ⟨j, hj⟩⟩) else 0
  let F : Place P.count → A := fun x => g x.1 + ∑ j ∈ Finset.range x.2.1, Δn x.1 j
  have hΔn : ∀ x : Place P.count, Δn x.1 x.2.1 = Δ (.seg x) := fun x => dif_pos x.2.2
  have hwn : ∀ d, w d = ∑ j ∈ Finset.range (P.count d + 1), Δn d j := fun d => by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => (hΔn ⟨d, i⟩).symm
  have hF : ∀ x, F (succPlace P.count x) = F x + Δ (.seg x) := by
    intro x
    by_cases hx : x.2.1 < P.count x.1
    · rw [succPlace, dif_pos hx]
      simp only [F, Finset.sum_range_succ, ← add_assoc, hΔn]
    · have he : x.2.1 = P.count x.1 := by omega
      rw [succPlace, dif_neg hx]
      simp only [F, Fin.val_zero, Finset.range_zero, Finset.sum_empty, add_zero, hgw, hwn]
      have e := congrArg (fun n => ∑ j ∈ Finset.range (n + 1), Δn x.1 j) he.symm
      rw [e, Finset.sum_range_succ, hΔn, add_assoc]
  have hFrev : ∀ (f : Perm (Fin C.size)) (hc : ∀ d, P.count (f d) = P.count d) (x : Place P.count),
      (∀ y : Place P.count, y.1 = x.1 → Δ (.seg (P.reverseGap f hc y)) = -Δ (.seg y)) →
        g (f x.1) = g x.1 + w x.1 → F (P.reverseGap f hc x) = F x + Δ (.seg x) :=
    fun f hc x hneg hbase => P.height_reverseGap hF f hc x hneg (by
      have e := Finset.sum_range_succ (Δn x.1) (P.count x.1)
      rw [← hwn] at e
      simp only [F, Fin.val_zero, Finset.range_zero, Finset.sum_empty, add_zero, Fin.val_last,
        hbase, e, ← hΔn]
      abel)
  have hFflip : ∀ x, F (P.reverseGap C.flip P.count_flip x) = F x + Δ (.seg x) := fun x =>
    hFrev _ _ x (fun y _ => hflipseg y) (by
      rw [← hgw, next_apply]
      exact hg _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))
  have hFglue : ∀ x, C.kind x.1 = .glued →
      F (P.reverseGap C.glue P.count_glue x) = F x + Δ (.seg x) := fun x hx =>
    hFrev _ _ x (fun y e => hglueseg y (e ▸ hx)) (by
      have h1 := hgw (C.glue x.1)
      rw [← hg x.1 (C.next (C.glue x.1)) (Relation.EqvGen.rel _ _ (Or.inr ⟨hx, rfl⟩)),
        hw.glue _ hx] at h1
      rw [h1]
      abel)
  obtain ⟨G, hGnext, hGrot, hGglue⟩ :=
    P.exists_cutHeight halong hbeside hclosed hflip hglueseg hF hFflip hFglue
  refine ⟨fun d => G ((cutEquiv P).symm d), fun d e hde => eq_of_vertexSetoid
    (g := fun d => G ((cutEquiv P).symm d)) (fun d => ?_) (fun d hd => ?_) hde, fun d => ?_⟩
  all_goals obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  · rw [cut_rot, symm_apply_apply, symm_apply_apply, hGrot]
  · rw [cut_kind] at hd
    rw [cut_glue, cut_next, symm_apply_apply, symm_apply_apply, hGnext, hGglue u hd, hglue u hd]
    abel
  · dsimp only
    rw [hΔ, cut_next, symm_apply_apply, symm_apply_apply, hGnext]

end NormalSurfaces.Knottedness.PatternedComplex
