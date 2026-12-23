/-
The punctures of the surface glued from a folding.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.ContourTurn
import Canon.Lemmas.Surface.FatGraph.Gluing.GluedPanels
import Canon.Lemmas.Surface.FatGraph.Order
import Canon.Lemmas.Surface.FatGraph.PathEquiv
import Canon.Lemmas.Surface.Panels.Star

/-!
# The punctures of the glued surface

They are the zeros of the heights along the boundary cycles and those across the marked
vertices.  At every other point there are two prongs or more.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.FatGraph.FatMap.Folding.punctures`, `finite_punctures`.
* `Surface.FatGraph.FatMap.Folding.two_le_prongs`.
-/

noncomputable section

open Set Filter Topology Complex

namespace Surface

namespace FatGraph

variable {G : FatGraph}

/-- A power of the rotation which keeps a dart is a number of whole turns. -/
theorem exists_eq_mul_steps {d : G.Dart} {n : ℕ} (h : (G.σ ^ n) d = d) :
    ∃ j, n = j * G.steps d d := by
  set m := G.steps d d
  have hm : (G.σ ^ m) d = d := pow_steps (SameVertex.refl G d)
  have hfix : ∀ j, (G.σ ^ (m * j)) d = d := fun j => by
    rw [pow_mul]
    exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hm j
  rw [← Nat.mod_add_div n m, pow_add, Equiv.Perm.mul_apply, hfix] at h
  refine ⟨n / m, ?_⟩
  rcases Nat.eq_zero_or_pos (n % m) with e | e
  · rw [mul_comm]
    exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero e)).symm
  · have h1 : m ≤ n % m := steps_le e h
    exact absurd h1 (not_le.2 (Nat.mod_lt _ (steps_pos (SameVertex.refl G d))))

namespace FatMap

variable {g : FatMap G G}

namespace Folding

open Rectangles Panels

variable (R : g.Folding)

/-- The point of the rectangles is at a puncture. -/
def IsPuncture (p : RectPoint G) : Prop :=
  (∃ a : G.Dart × ℝ, a.2 ∈ Icc 0 (R.len a.1) ∧ R.along.height a.1 a.2 = 0 ∧ p = longPt a) ∨
    ∃ a : G.Dart × ℝ, a.1 ∈ G.marked ∧ a.2 ∈ Icc 0 (R.wid a.1) ∧ R.cross.height a.1 a.2 = 0 ∧
      p = shortPt a

/-- The punctures of the glued surface. -/
def punctures : Set R.panels.Space :=
  {x | ∃ p, R.panels.pt p = x ∧ R.IsPuncture (unzee p.1)}

theorem finite_isPuncture : {p | R.IsPuncture p}.Finite := by
  refine ((finite_iUnion fun d : G.Dart =>
    ((R.along.line R.len_pos d).finite_level 0 0 (R.len d)).image
      fun t => longPt (d, t)).union (finite_iUnion fun d : G.Dart =>
    ((R.cross.line R.wid_pos d).finite_level 0 0 (R.wid d)).image
      fun t => shortPt (d, t))).subset ?_
  rintro p (⟨a, ha, h0, rfl⟩ | ⟨a, -, ha, h0, rfl⟩)
  · exact Or.inl (mem_iUnion.2 ⟨a.1, a.2, ⟨ha, h0⟩, rfl⟩)
  · exact Or.inr (mem_iUnion.2 ⟨a.1, a.2, ⟨ha, h0⟩, rfl⟩)

theorem finite_punctures : R.punctures.Finite :=
  ((R.finite_isPuncture.preimage (f := fun p : R.shape.Point => unzee p.1)
    fun _ _ _ _ h => Subtype.ext (unzee_injective h)).image R.panels.pt).subset
      fun _ ⟨p, hp, h⟩ => ⟨p, h, hp⟩

variable {R}

theorem mem_punctures_of {a : RectPoint G} (ha : R.InRect a) (h : R.IsPuncture a)
    {p : R.shape.Point} (hp : R.Related a (unzee p.1)) : R.panels.pt p ∈ R.punctures := by
  refine ⟨R.point a ha, R.panels.pt_eq_pt.2 ?_, by rwa [R.unzee_point]⟩
  show R.gluedSetoid (R.point a ha) p
  rwa [gluedSetoid_iff, R.unzee_point]

variable (R)

/-- A short side folded on itself is folded at a maximum, unless it is a puncture. -/
theorem isLocalMax_of_isNext_short {a b : G.Dart × ℝ} (h : R.cross.IsNext a b)
    (hab : b = a ∨ Contour.IsEnd G.σ R.wid b a) :
    IsLocalMax (R.cross.height a.1) a.2 ∨ (a.1 ∈ G.marked ∧ R.cross.height a.1 a.2 = 0) := by
  rcases h.turn R.wid_pos hab with hmax | ⟨n, k, hn, hL, hz, hin⟩
  · exact Or.inl hmax
  refine (em (a.1 ∈ G.marked)).elim (fun hm => Or.inr ⟨hm, hz⟩) fun hm => ?_
  exfalso
  obtain ⟨t, u, htu, hut, ht, hu⟩ := R.two_zeros a.1 hm
  set Q := Surface.arcSum G.σ R.wid a.1 (G.steps a.1 a.1)
  have hQ0 : 0 < Q := by linarith
  have hQ : Function.Periodic (R.cross.height a.1) Q :=
    Contour.periodic_height_of_fixed (pow_steps (SameVertex.refl G a.1))
  have hQL : Q ≤ Surface.arcSum G.σ R.wid a.1 n + k * Contour.linePeriod G.σ R.wid a.1 := by
    obtain ⟨j, hj⟩ := exists_eq_mul_steps hn
    obtain ⟨i, hi⟩ := exists_eq_mul_steps (n := orderOf G.σ) (d := a.1)
      (by rw [pow_orderOf_eq_one]; rfl)
    have hfix : (G.σ ^ G.steps a.1 a.1) a.1 = a.1 := pow_steps (SameVertex.refl G a.1)
    have e : Surface.arcSum G.σ R.wid a.1 n + k * Contour.linePeriod G.σ R.wid a.1 =
        ((j + k * i : ℤ) : ℝ) * Q := by
      rw [Contour.linePeriod, hj, hi, Contour.arcSum_mul_of_fixed hfix,
        Contour.arcSum_mul_of_fixed hfix]
      push_cast
      ring
    rw [e] at hL ⊢
    have : (1 : ℤ) ≤ j + k * i := by
      have h0 : (0 : ℝ) < ((j + k * i : ℤ) : ℝ) := pos_of_mul_pos_left hL hQ0.le
      exact_mod_cast h0
    have h1 : (1 : ℝ) ≤ ((j + k * i : ℤ) : ℝ) := by exact_mod_cast this
    nlinarith
  have only : ∀ z, R.cross.height a.1 z = 0 → ∃ l : ℤ, z = a.2 + l * Q := by
    intro z hz'
    have hm := toIcoMod_mem_Ico hQ0 a.2 z
    have he : R.cross.height a.1 (toIcoMod hQ0 a.2 z) = 0 := by
      rw [← hz', ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
      exact hQ.sub_int_mul_eq _
    rcases hm.1.eq_or_lt with e | e
    · refine ⟨toIcoDiv hQ0 a.2 z, ?_⟩
      have h2 := self_sub_toIcoDiv_zsmul hQ0 a.2 z
      rw [zsmul_eq_mul, ← e] at h2
      linarith
    · exact absurd he (hin _ ⟨e, by linarith [hm.2]⟩)
  obtain ⟨i, hi⟩ := only t ht
  obtain ⟨l, hl⟩ := only u hu
  have e1 : (0 : ℝ) < ((l - i : ℤ) : ℝ) * Q := by push_cast; linarith
  have e2 : ((l - i : ℤ) : ℝ) * Q < 1 * Q := by push_cast; linarith
  have i1 : (0 : ℤ) < l - i := by exact_mod_cast pos_of_mul_pos_left e1 hQ0.le
  have i2 : l - i < (1 : ℤ) := by exact_mod_cast lt_of_mul_lt_mul_right e2 hQ0.le
  omega

/-- A long side folded on itself is folded at a maximum, unless it is a puncture. -/
theorem isLocalMax_of_isNext_long {a b : G.Dart × ℝ} (h : R.along.IsNext a b)
    (hab : b = a ∨ Contour.IsEnd G.nextPerm R.len b a) :
    IsLocalMax (R.along.height a.1) a.2 ∨ R.along.height a.1 a.2 = 0 :=
  (h.turn R.len_pos hab).imp_right fun ⟨_, _, _, _, hz, _⟩ => hz

variable {R}

/-- A spot whose forward ray is glued to its backward one is a puncture. -/
theorem mem_punctures_of_next_eq_self {u : R.shape.Spot} (hq : R.shape.quarters u = 2)
    (hn : R.next u = u) : R.panels.pt (R.shape.spotPoint u) ∈ R.punctures := by
  obtain ⟨hs0, hs1⟩ : u.1.2 ≠ 0 ∧ u.1.2 ≠ R.wid u.1.1 := by
    refine not_or.1 fun h => ?_
    have h1 : R.shape.quarters u = 1 := if_pos h
    omega
  rcases R.forward_cases u with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
  · obtain ⟨b, hb⟩ := R.cross.exists_isNext R.wid_pos ha
    have e := congrArg Subtype.val ((R.next_eq (raysGlued_short hb)).symm.trans hn)
    have ha' := Ico_subset_Icc_self ha
    rw [shortSpot_val (Ioc_subset_Icc_self hb.mem.2), shortSpot_val ha'] at e
    rw [shortSpot_val ha'] at hs0
    rcases R.isLocalMax_of_isNext_short hb (Or.inl e) with h | ⟨hm, hz⟩
    · exact absurd h (R.cross_noPeak a.1 a.2 ⟨lt_of_le_of_ne ha.1 (Ne.symm hs0), ha.2⟩)
    · exact mem_punctures_of (inRect_shortPt ha') (Or.inr ⟨a, hm, ha', hz, rfl⟩)
        ((SamePoint.related (Or.inl (unzee_edge_shortSpot ha'))) (inRect_shortPt ha'))
  · obtain ⟨a, ha⟩ := R.along.exists_isPrev R.len_pos hb
    have e := congrArg Subtype.val ((R.next_eq (raysGlued_long ha)).symm.trans hn)
    have ha' := Ico_subset_Icc_self ha.mem.1
    have hb' := Ioc_subset_Icc_self hb
    rw [longSpot_val ha', longSpot_val hb', if_neg hb.1.ne'] at e
    have ha0 : a.2 ≠ 0 := fun h0 => by
      rw [longSpot_val hb', if_neg hb.1.ne'] at hs0
      rw [if_pos h0] at e
      exact hs0 (congrArg Prod.snd e ▸ h0)
    rw [if_neg ha0] at e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have hd : a.1 = b.1 := by rw [← G.τ_τ a.1, e1, G.τ_τ]
    rw [hd] at e2
    obtain rfl : b = a := Prod.ext hd.symm (by linarith)
    have hlt : b.2 < R.len b.1 := ha.mem.1.2
    rcases R.isLocalMax_of_isNext_long ha (Or.inl rfl) with h | hz
    · exact absurd h (R.along_noPeak b.1 b.2 ⟨hb.1, hlt⟩)
    · exact mem_punctures_of (inRect_longPt hb') (Or.inl ⟨b, hb', hz, rfl⟩)
        ((samePoint_edge_longSpot hb').related (inRect_longPt hb'))

/-- A corner whose two spots make up the whole point is a puncture. -/
theorem mem_punctures_of_corner {c : G.Dart} {v : R.shape.Spot}
    (hv : R.next (R.shortSpot (c, 0)) = v) (hq : R.shape.quarters v = 1)
    (hback : R.next v = R.shortSpot (c, 0)) :
    R.panels.pt (R.shape.spotPoint (R.shortSpot (c, 0))) ∈ R.punctures := by
  have hc : (0 : ℝ) ∈ Icc 0 (R.wid c) := ⟨le_rfl, (R.wid_pos c).le⟩
  have hc' : (0 : ℝ) ∈ Icc 0 (R.len c) := ⟨le_rfl, (R.len_pos c).le⟩
  obtain ⟨⟨d, t⟩, hb⟩ := R.cross.exists_isNext R.wid_pos (a := (c, 0)) ⟨le_rfl, R.wid_pos c⟩
  obtain rfl := (R.next_eq (raysGlued_short hb)).symm.trans hv
  obtain ⟨ht0, ht1⟩ : 0 < t ∧ t ≤ R.wid d := hb.mem.2
  obtain rfl : t = R.wid d := by
    simp only [PanelShape.quarters, shape, shortSpot_val (R := R) (a := (d, t)) ⟨ht0.le, ht1⟩,
      ht0.ne', false_or] at hq
    by_contra hne
    simp [hne] at hq
  have hd : G.σ d = c :=
    (R.corner_unique c (G.σ d) (R.cross.rel_trans R.wid_pos hc ⟨ht0.le, le_rfl⟩
      ⟨le_rfl, (R.wid_pos _).le⟩ (hb.rel R.wid_pos) (cross_rel_end d))).symm
  rcases R.isLocalMax_of_isNext_short hb (Or.inr ⟨rfl, by rw [hd]⟩) with hpk | ⟨hm, hz⟩
  swap
  · exact absurd hz (R.corner_ne_zero c hm)
  have hlen : R.len (G.τ d) ∈ Ioc 0 (R.len (G.τ d)) := ⟨R.len_pos _, le_rfl⟩
  have heq : R.longSpot (G.τ d, R.len (G.τ d)) = R.shortSpot (d, R.wid d) := by
    rw [longSpot_end, G.τ_τ]
  rw [← heq] at hback
  obtain ⟨a, ha⟩ := R.along.exists_isPrev R.len_pos (b := (G.τ d, R.len (G.τ d))) hlen
  have e := congrArg Subtype.val ((R.next_eq (raysGlued_long ha)).symm.trans hback)
  have ha' := Ico_subset_Icc_self ha.mem.1
  rw [longSpot_val ha', shortSpot_val hc] at e
  obtain rfl : a = (c, 0) := by
    split_ifs at e with h0
    · exact e
    · have e2 : R.wid a.1 + R.len a.1 - a.2 = 0 := congrArg Prod.snd e
      linarith [R.wid_pos a.1, ha'.2]
  have hend : Contour.IsEnd G.nextPerm R.len (G.τ d, R.len (G.τ d)) (c, 0) :=
    ⟨rfl, by rw [nextPerm_apply, G.τ_τ, hd]⟩
  rcases R.isLocalMax_of_isNext_long ha (Or.inr hend) with h | h
  · exact absurd ⟨hpk, h⟩ (R.not_peak c)
  · refine mem_punctures_of (inRect_longPt hc') (Or.inl ⟨(c, 0), hc', h, rfl⟩) ?_
    rw [← longSpot_start]
    exact (samePoint_edge_longSpot (a := (c, 0)) hc').related (inRect_longPt hc')

variable (R)

theorem succ_eq_next (u : R.shape.Spot) : R.panels.succ u = R.next u :=
  (R.next_eq (R.panels.glues_succ u)).symm

/-- Off the punctures there are two prongs or more. -/
theorem two_le_prongs {u : R.shape.Spot}
    (hu : R.panels.pt (R.shape.spotPoint u) ∉ R.punctures) : 2 ≤ R.panels.prongs u := by
  by_contra hlt
  have hp := R.panels.prongs_pos u
  have ht : R.panels.turns u (R.panels.period u) = 2 := by
    rw [← R.panels.two_mul_prongs u]
    omega
  have hper := R.panels.period_pos u
  have hseq : ∀ k, R.panels.seq u (k + 1) = R.next (R.panels.seq u k) := fun k => by
    rw [R.panels.seq_succ]
    exact R.succ_eq_next _
  have hqu : ∀ v, 0 < R.shape.quarters v := R.shape.quarters_pos
  have h0 : R.panels.seq u (R.panels.period u) = u := R.panels.seq_period u
  obtain h1 | h2 : R.panels.period u = 1 ∨ R.panels.period u = 2 := by
    have : R.panels.period u ≤ 2 := by
      rw [← ht]
      calc R.panels.period u = ∑ _i ∈ Finset.range (R.panels.period u), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => hqu _
    omega
  · rw [h1] at ht h0
    have hn : R.next u = u := (hseq 0).symm.trans h0
    simp only [Panels.turns, Finset.sum_range_one, zero_add, h0] at ht
    exact hu (mem_punctures_of_next_eq_self ht hn)
  · rw [h2] at ht h0
    set v := R.next u
    have hv : R.panels.seq u 1 = v := hseq 0
    have hback : R.next v = u := by rw [← hv, ← hseq 1, h0]
    simp only [Panels.turns, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at ht
    rw [show 1 + 1 = 2 from rfl, h0, hv] at ht
    have qv : R.shape.quarters v = 1 := by
      have := hqu u
      have := hqu v
      change R.shape.quarters v + R.shape.quarters u = 2 at ht
      omega
    have qu : R.shape.quarters u = 1 := by
      have := hqu u
      change R.shape.quarters v + R.shape.quarters u = 2 at ht
      omega
    obtain ⟨⟨d, s⟩, hs⟩ := u
    have hcase : s = 0 ∨ s = R.wid d := by
      by_contra hc
      have h1 : R.shape.quarters (⟨(d, s), hs⟩ : R.shape.Spot) = 2 := if_neg hc
      omega
    rcases hcase with e | e
    · subst e
      have he : R.shortSpot (d, 0) = ⟨(d, 0), hs⟩ :=
        Subtype.ext (shortSpot_val ⟨le_rfl, (R.wid_pos d).le⟩)
      rw [← he] at hback hu
      exact hu (mem_punctures_of_corner (by rw [he]) qv hback)
    · subst e
      have qu' : R.shape.quarters (⟨(d, R.wid d), hs⟩ : R.shape.Spot) = 1 := by
        simp [PanelShape.quarters, shape]
      have hlen : R.len (G.τ d) ∈ Ioc 0 (R.len (G.τ d)) := ⟨R.len_pos _, le_rfl⟩
      have he : R.longSpot (G.τ d, R.len (G.τ d)) = (⟨(d, R.wid d), hs⟩ : R.shape.Spot) := by
        rw [longSpot_end, G.τ_τ]
        exact Subtype.ext (shortSpot_val ⟨(R.wid_pos d).le, le_rfl⟩)
      obtain ⟨⟨c, t⟩, ha⟩ :=
        R.along.exists_isPrev R.len_pos (b := (G.τ d, R.len (G.τ d))) hlen
      have hvc : v = R.longSpot (c, t) := by
        simp only [v, ← he]
        exact R.next_eq (raysGlued_long ha)
      obtain ⟨ht0, ht1⟩ : 0 ≤ t ∧ t < R.len c := ha.mem.1
      obtain rfl : t = 0 := by
        by_contra h
        rw [hvc] at qv
        have hpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h)
        have e1 : R.wid c < R.wid c + R.len c - t := by linarith
        have e2 : R.wid c + R.len c - t ≠ 0 := by linarith [R.wid_pos c]
        simp [PanelShape.quarters, longSpot_val (R := R) (a := (c, t)) ⟨ht0, ht1.le⟩, h, shape,
          R.isLength_wid.2, e1.ne', e2] at qv
      rw [longSpot_start] at hvc
      have hback' : R.next (R.shortSpot (c, 0)) = ⟨(d, R.wid d), hs⟩ := hvc ▸ hback
      refine hu ?_
      have hsame : R.panels.pt (R.shape.spotPoint (R.shortSpot (c, 0))) =
          R.panels.pt (R.shape.spotPoint ⟨(d, R.wid d), hs⟩) := by
        rw [← hvc]
        exact R.panels.pt_eq_pt.2 (R.gluedSetoid.symm (R.related_next _))
      rw [← hsame]
      exact mem_punctures_of_corner hback' qu' hvc

end Folding

end FatMap

end FatGraph

end Surface

end
