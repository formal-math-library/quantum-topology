/-
The cyclic order of disjoint arcs of the circle, and their hulls in the disc.
-/
import Canon.Lemmas.SkeinStructure.Guts.ArcComplement
import Canon.Lemmas.SkeinStructure.Guts.ChordHalves
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Hulls of disjoint arcs

Each of finitely many disjoint arcs of the circle is followed by a gap up to the start of one
other arc, and the arcs with their gaps make the circle.  A connected set that holds two ends and
meets the arcs nowhere else is held between the two sides of one gap.  The chords across some of
the gaps cut a convex cell out of the disc whose rim is made of the arcs, the other gaps and these
chords.

## Main results

* `SkeinStructure.Guts.exists_arcs_cycle`: the successor of each arc.
* `SkeinStructure.Guts.exists_arcs_hull`: the convex cell.
-/

open Set Metric Topology Real
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- Outside the open arc under a chord its function is not negative. -/
theorem chordMap_exp_nonneg_iff {a b : ℝ} (hab : a < b) (hb : b < a + 2 * π) {w : Circle} :
    0 ≤ chordMap (Circle.exp a) (Circle.exp b) w ↔ w ∉ Circle.exp '' Ioo a b := by
  obtain ⟨c, ⟨hc, hc'⟩, hw⟩ := exists_exp_eq (Circle.norm_coe w) a
  obtain rfl : Circle.exp c = w := Circle.ext hw
  rw [← not_lt, chordMap_exp_neg_iff hab hb hc hc', not_iff_not]
  refine ⟨fun h => ⟨c, h, rfl⟩, ?_⟩
  rintro ⟨d, hd, e⟩
  obtain rfl := circleExp_inj e (abs_lt.2 ⟨by linarith [hd.1], by linarith [hd.2]⟩)
  exact hd

/-- Outside the closed arc under a chord its function is positive. -/
theorem chordMap_exp_pos_iff {a b : ℝ} (hab : a < b) (hb : b < a + 2 * π) {w : Circle} :
    0 < chordMap (Circle.exp a) (Circle.exp b) w ↔ w ∉ Circle.exp '' Icc a b := by
  obtain ⟨c, ⟨hc, hc'⟩, hw⟩ := exists_exp_eq (Circle.norm_coe w) a
  obtain rfl : Circle.exp c = w := Circle.ext hw
  constructor
  · rintro h ⟨d, hd, e⟩
    obtain rfl := circleExp_inj e (abs_lt.2 ⟨by linarith [hd.1], by linarith [hd.2]⟩)
    rw [chordMap_exp] at h
    rcases hc.eq_or_lt with rfl | hc
    · simp at h
    rcases hd.2.eq_or_lt with rfl | hd
    · simp at h
    exact ((chordMap_exp_neg_iff hab hb hc.le hc').2 ⟨hc, hd⟩).not_gt (by rwa [chordMap_exp])
  · intro h
    have hbc : b < c := not_le.1 fun hcb => h ⟨c, ⟨hc, hcb⟩, rfl⟩
    rw [chordMap_exp]
    have h1 : 0 < sin ((b - a) / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h2 : 0 < sin ((c - a) / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h3 : 0 < sin ((c - b) / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    positivity

/-- Every point of the circle has an angle in a given half open turn. -/
theorem exists_exp_eq_mem_Ioc (w : Circle) (a : ℝ) :
    ∃ t ∈ Ioc a (a + 2 * π), Circle.exp t = w := by
  obtain ⟨c, ⟨hc, hc'⟩, hw⟩ := exists_exp_eq (Circle.norm_coe w) a
  rcases hc.eq_or_lt with rfl | hc
  · exact ⟨a + 2 * π, right_mem_Ioc.2 (by linarith [pi_pos]),
      by rw [Circle.exp_add_two_pi]; exact Circle.ext hw⟩
  · exact ⟨c, ⟨hc, hc'.le⟩, Circle.ext hw⟩

/-- Moving two angles by the same amount keeps their points together. -/
theorem circleExp_eq_of_sub_eq {a b a' b' : ℝ} (h : Circle.exp a = Circle.exp b)
    (e : a' - a = b' - b) : Circle.exp a' = Circle.exp b' := by
  rw [← sub_add_cancel a' a, ← sub_add_cancel b' b, Circle.exp_add, Circle.exp_add, e, h]

variable {ι : Type*} [Finite ι] {lo hi nx : ι → ℝ} {π₁ : ι → ι}

/-- Arcs each followed by a gap up to the start of another make the circle. -/
theorem iUnion_arcs_gaps [Nonempty ι] (h : ∀ k, lo k < hi k ∧ hi k < nx k ∧ nx k < lo k + 2 * π ∧
      Circle.exp (nx k) = Circle.exp (lo (π₁ k))) :
    (⋃ k, Circle.exp '' Icc (lo k) (hi k) ∪ Circle.exp '' Icc (hi k) (nx k)) = univ := by
  refine eq_univ_of_forall fun w => ?_
  obtain ⟨c, rfl⟩ := Circle.exp_surjective w
  choose s hs he using fun k => exists_exp_eq_mem_Ioc (Circle.exp (lo k)) (c - 2 * π)
  obtain ⟨k, hk⟩ := Finite.exists_max s
  obtain ⟨h1, h2, h3, h4⟩ := h k
  have hsc : s k ≤ c := (hs k).2.trans_eq (sub_add_cancel c _)
  refine mem_iUnion.2 ⟨k, ?_⟩
  by_cases hin : lo k + (c - s k) ≤ hi k
  · exact Or.inl ⟨_, ⟨by linarith, hin⟩, circleExp_eq_of_sub_eq (he k).symm (by ring)⟩
  by_cases hgap : lo k + (c - s k) ≤ nx k
  · exact Or.inr ⟨_, ⟨(not_le.1 hin).le, hgap⟩, circleExp_eq_of_sub_eq (he k).symm (by ring)⟩
  exfalso
  have e : Circle.exp (s k + (nx k - lo k)) = Circle.exp (s (π₁ k)) := by
    rw [he, ← h4]
    exact circleExp_eq_of_sub_eq (he k) (by ring)
  have := circleExp_inj e (abs_lt.2 ⟨by linarith [(hs k).1, (hs (π₁ k)).2],
    by linarith [not_le.1 hgap, (hs (π₁ k)).1]⟩)
  linarith [hk (π₁ k)]

omit [Finite ι] in
/-- Two gaps between disjoint arcs have no common point. -/
theorem disjoint_gaps {π₁ : Equiv.Perm ι}
    (h : ∀ k, lo k < hi k ∧ hi k < nx k ∧ nx k < lo k + 2 * π ∧
      Circle.exp (nx k) = Circle.exp (lo (π₁ k)))
    (hd : ∀ k l, Disjoint (Circle.exp '' Ioo (hi k) (nx k)) (Circle.exp '' Icc (lo l) (hi l)))
    (hA : Pairwise fun k l =>
      Disjoint (Circle.exp '' Icc (lo k) (hi k)) (Circle.exp '' Icc (lo l) (hi l)))
    {k l : ι} (hkl : k ≠ l) :
    Disjoint (Circle.exp '' Icc (hi k) (nx k)) (Circle.exp '' Icc (hi l) (nx l)) := by
  have hlo : ∀ j, Circle.exp (lo j) ∈ Circle.exp '' Icc (lo j) (hi j) := fun j =>
    mem_image_of_mem _ (left_mem_Icc.2 (h j).1.le)
  have hhi : ∀ j, Circle.exp (hi j) ∈ Circle.exp '' Icc (lo j) (hi j) := fun j =>
    mem_image_of_mem _ (right_mem_Icc.2 (h j).1.le)
  have hsame : ∀ {i j} {w : Circle}, w ∈ Circle.exp '' Icc (lo i) (hi i) →
      w ∈ Circle.exp '' Icc (lo j) (hi j) → i = j := fun {i j w} hi' hj' => by
    by_contra hne
    exact disjoint_left.1 (hA hne) hi' hj'
  -- a common inner point of two gaps
  have hopen : ∀ {i j} {a b : ℝ}, i ≠ j → a ∈ Ioo (hi i) (nx i) → b ∈ Ioo (hi j) (nx j) →
      Circle.exp a ≠ Circle.exp b := by
    intro i j a b hij ha hb e
    rcases lt_trichotomy (a - hi i) (b - hi j) with hlt | heq | hlt
    · refine disjoint_left.1 (hd j i) ⟨b - (a - hi i), ⟨by linarith, by linarith [ha.1, hb.2]⟩,
        ?_⟩ (hhi i)
      exact circleExp_eq_of_sub_eq e.symm (by ring)
    · exact hij (hsame (hhi i) (by
        rw [show Circle.exp (hi i) = Circle.exp (hi j) from circleExp_eq_of_sub_eq e (by linarith)]
        exact hhi j))
    · refine disjoint_left.1 (hd i j) ⟨a - (b - hi j), ⟨by linarith, by linarith [hb.1, ha.2]⟩,
        ?_⟩ (hhi j)
      exact circleExp_eq_of_sub_eq e (by ring)
  -- an end of one gap in the other
  have hend : ∀ {i j} {b : ℝ}, b ∈ Icc (hi j) (nx j) →
      Circle.exp b ∈ Circle.exp '' Icc (lo i) (hi i) →
      b = hi j ∧ i = j ∨ b = nx j ∧ i = π₁ j := by
    intro i j b hb hbA
    rcases hb.1.eq_or_lt with rfl | hb₁
    · exact Or.inl ⟨rfl, hsame hbA (hhi j)⟩
    rcases hb.2.eq_or_lt with rfl | hb₂
    · exact Or.inr ⟨rfl, hsame hbA ((h j).2.2.2.symm ▸ hlo _)⟩
    exact absurd hbA (disjoint_left.1 (hd j i) ⟨b, ⟨hb₁, hb₂⟩, rfl⟩)
  refine disjoint_left.2 ?_
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
  rcases ha.1.eq_or_lt with rfl | ha₁
  · rcases hend (i := k) hb (e.symm ▸ hhi k) with ⟨-, hkl'⟩ | ⟨rfl, hkl'⟩
    · exact hkl hkl'
    · subst hkl'
      have := circleExp_inj ((h l).2.2.2.symm.trans e) (abs_lt.2
        ⟨by linarith [(h (π₁ l)).2.1, (h (π₁ l)).2.2.1], by linarith [(h (π₁ l)).1, pi_pos]⟩)
      linarith [(h (π₁ l)).1]
  rcases ha.2.eq_or_lt with rfl | ha₂
  · rw [(h k).2.2.2] at e
    rcases hend (i := π₁ k) hb (e.symm ▸ hlo _) with ⟨rfl, hkl'⟩ | ⟨-, hkl'⟩
    · subst hkl'
      have := circleExp_inj e (abs_lt.2
        ⟨by linarith [(h (π₁ k)).1, pi_pos], by linarith [(h (π₁ k)).2.1, (h (π₁ k)).2.2.1]⟩)
      linarith [(h (π₁ k)).1]
    · exact hkl (π₁.injective hkl')
  rcases hb.1.eq_or_lt with rfl | hb₁
  · exact disjoint_left.1 (hd k l) ⟨a, ⟨ha₁, ha₂⟩, rfl⟩ (e ▸ hhi l)
  rcases hb.2.eq_or_lt with rfl | hb₂
  · exact disjoint_left.1 (hd k (π₁ l)) ⟨a, ⟨ha₁, ha₂⟩, rfl⟩ (e ▸ (h l).2.2.2.symm ▸ hlo _)
  exact hopen hkl ⟨ha₁, ha₂⟩ ⟨hb₁, hb₂⟩ e.symm

/-- A connected set off a point of the circle holds the angles between two of its own. -/
theorem exp_Icc_subset_of_isPreconnected {S : Set Circle} (hS : IsPreconnected S) {c α β : ℝ}
    (hc : Circle.exp c ∉ S) (hα : c < α) (hβ : β < c + 2 * π) (hαβ : α ≤ β)
    (ha : Circle.exp α ∈ S) (hb : Circle.exp β ∈ S) : Circle.exp '' Icc α β ⊆ S := by
  let f : Ioo c (c + 2 * π) → Circle := fun t => Circle.exp t
  have hf : IsOpenEmbedding f := by
    refine .of_continuous_injective_isOpenMap (by fun_prop) (fun x y e => Subtype.ext
      (circleExp_inj e (abs_lt.2 ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩))) ?_
    exact isLocalHomeomorph_circleExp.isOpenMap.comp isOpen_Ioo.isOpenMap_subtype_val
  have hrange : S ⊆ range f := fun w hw => by
    obtain ⟨t, ⟨ht, ht'⟩, e⟩ := exists_exp_eq (Circle.norm_coe w) c
    obtain rfl : Circle.exp t = w := Circle.ext e
    exact ⟨⟨t, ht.lt_of_ne fun h => hc (by rwa [h]), ht'⟩, rfl⟩
  have hpre : IsPreconnected (Subtype.val '' (f ⁻¹' S)) := by
    refine IsPreconnected.image ?_ _ continuous_subtype_val.continuousOn
    rw [← hf.isInducing.isPreconnected_image, image_preimage_eq_of_subset hrange]
    exact hS
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨⟨v, hv⟩, hvS, rfl⟩ := hpre.ordConnected.out
    (x := α) ⟨⟨α, hα, by linarith⟩, ha, rfl⟩ (y := β) ⟨⟨β, by linarith, hβ⟩, hb, rfl⟩ ht
  exact hvS

/-- **Disjoint arcs lie in a cycle**, each followed by a gap up to the start of the next. -/
theorem exists_arcs_cycle [Nontrivial ι] (A : ι → Set Circle) (γ : ι → C(I, Circle))
    (hγ : ∀ k, Function.Injective (γ k)) (hA : ∀ k, A k = range (γ k))
    (hd : Pairwise fun k l => Disjoint (A k) (A l)) :
    ∃ (lo hi nx : ι → ℝ) (π₁ : Equiv.Perm ι),
      (∀ k, A k = Circle.exp '' Icc (lo k) (hi k) ∧ lo k < hi k ∧ hi k < nx k ∧
        nx k < lo k + 2 * π ∧ Circle.exp (nx k) = Circle.exp (lo (π₁ k)) ∧ π₁ k ≠ k ∧
        ∀ l, Disjoint (Circle.exp '' Ioo (hi k) (nx k)) (A l)) ∧
      ((⋃ k, A k ∪ Circle.exp '' Icc (hi k) (nx k)) = univ) ∧
      ∀ S : Set Circle, IsPreconnected S → ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
        (∃ k, a = Circle.exp (lo k) ∨ a = Circle.exp (hi k)) →
        (∃ k, b = Circle.exp (lo k) ∨ b = Circle.exp (hi k)) →
        (∀ k, S ∩ A k ⊆ {a, b}) →
        ∃ k, ({a, b} : Set Circle) = {Circle.exp (hi k), Circle.exp (nx k)} ∧
          Circle.exp '' Icc (hi k) (nx k) ⊆ S := by
  classical
  have hI : ∀ k, ∃ u v, u < v ∧ v < u + 2 * π ∧ A k = Circle.exp '' Icc u v := by
    intro k
    obtain ⟨u, v, huv, hlen, he, -⟩ := exists_angle_interval (a := 0) (b := 1)
      (γ := fun t => (γ k (projIcc 0 1 zero_le_one t) : ℂ)) zero_lt_one (by fun_prop)
      (fun t ht t' ht' e => by
        simpa [projIcc_of_mem, ht, ht'] using congrArg Subtype.val (hγ k (Circle.ext e)))
      fun t _ => Circle.norm_coe _
    refine ⟨u, v, huv, hlen, ?_⟩
    refine (image_injective.2 Subtype.val_injective) ?_
    show Subtype.val '' A k = Subtype.val '' (Circle.exp '' Icc u v)
    rw [Set.image_image Subtype.val Circle.exp, ← he, hA]
    ext z
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, t.2, by simp⟩
    · rintro ⟨t, -, rfl⟩
      exact ⟨_, mem_range_self _, rfl⟩
  choose lo hi huv hlen hAeq using hI
  have hlo : ∀ k, Circle.exp (lo k) ∈ A k := fun k =>
    hAeq k ▸ mem_image_of_mem _ (left_mem_Icc.2 (huv k).le)
  have hhi : ∀ k, Circle.exp (hi k) ∈ A k := fun k =>
    hAeq k ▸ mem_image_of_mem _ (right_mem_Icc.2 (huv k).le)
  have hsame : ∀ {i j} {w : Circle}, w ∈ A i → w ∈ A j → i = j := fun {i j w} hi' hj' => by
    by_contra hne
    exact disjoint_left.1 (hd hne) hi' hj'
  -- the first start after each end
  choose s hs hse using fun k l => exists_exp_eq_mem_Ioc (Circle.exp (lo l)) (hi k)
  have hπex : ∀ k, ∃ l, ∀ l', s k l ≤ s k l' := fun k => Finite.exists_min _
  choose next hnext using hπex
  have hnk : ∀ k, s k (next k) < lo k + 2 * π ∧ next k ≠ k := fun k => by
    obtain ⟨l, hl⟩ := exists_ne k
    have hkk : s k k = lo k + 2 * π := by
      refine circleExp_inj ((hse k k).trans (Circle.exp_add_two_pi _).symm) (abs_lt.2 ⟨?_, ?_⟩)
      · linarith [(hs k k).1, huv k]
      · linarith [(hs k k).2, hlen k]
    have hlt : s k l < lo k + 2 * π := by
      refine not_le.1 fun hge => hl (hsame (hlo l) ?_)
      rw [hAeq, ← hse k l]
      exact ⟨s k l - 2 * π, ⟨by linarith, by linarith [(hs k l).2]⟩, Circle.exp_sub_two_pi _⟩
    refine ⟨(hnext k l).trans_lt hlt, fun e => ?_⟩
    have := (hnext k l).trans_lt hlt
    rw [e, hkk] at this
    exact lt_irrefl _ this
  have hgap : ∀ k l, Disjoint (Circle.exp '' Ioo (hi k) (s k (next k))) (A l) := by
    intro k l
    refine disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ hl
    rw [hAeq] at hl
    obtain ⟨t', ht', e⟩ := hl
    have hmin := hnext k l
    have hwin := (hs k (next k)).2
    by_cases hlk : l = k
    · subst hlk
      have := circleExp_inj e (abs_lt.2 ⟨by linarith [ht.2, ht'.1, (hnk l).1],
        by linarith [ht.1, ht'.2, pi_pos]⟩)
      linarith [ht.1, ht'.2]
    have e' : Circle.exp (t - (t' - lo l)) = Circle.exp (lo l) :=
      circleExp_eq_of_sub_eq e.symm (by ring)
    by_cases hlt : hi k < t - (t' - lo l)
    · have := circleExp_inj (e'.trans (hse k l).symm) (abs_lt.2
        ⟨by linarith [(hs k l).2], by linarith [(hs k l).1, ht.2, ht'.1]⟩)
      linarith [ht.2, ht'.1]
    · refine hlk (hsame ?_ (hhi k))
      rw [hAeq]
      exact ⟨t' - (t - hi k), ⟨by linarith, by linarith [ht.1, ht'.2]⟩,
        circleExp_eq_of_sub_eq e (by ring)⟩
  have hinj : Function.Injective next := by
    intro k k' e
    have e' : Circle.exp (s k (next k)) = Circle.exp (s k' (next k')) := by rw [hse, hse, e]
    rcases lt_trichotomy (s k (next k) - hi k) (s k' (next k') - hi k') with hlt | heq | hlt
    · exact absurd (hhi k) (disjoint_left.1 (hgap k' k)
        ⟨s k' (next k') - (s k (next k) - hi k), ⟨by linarith, by linarith [(hs k (next k)).1]⟩,
          circleExp_eq_of_sub_eq e'.symm (by ring)⟩)
    · refine hsame (hhi k) ?_
      rw [show Circle.exp (hi k) = Circle.exp (hi k') from
        circleExp_eq_of_sub_eq e' (by linarith)]
      exact hhi k'
    · exact absurd (hhi k') (disjoint_left.1 (hgap k k')
        ⟨s k (next k) - (s k' (next k') - hi k'), ⟨by linarith, by linarith [(hs k' (next k')).1]⟩,
          circleExp_eq_of_sub_eq e' (by ring)⟩)
  let π₁ : Equiv.Perm ι := Equiv.ofBijective next ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
  have hh : ∀ k, lo k < hi k ∧ hi k < s k (next k) ∧ s k (next k) < lo k + 2 * π ∧
      Circle.exp (s k (next k)) = Circle.exp (lo (π₁ k)) := fun k =>
    ⟨huv k, (hs k _).1, (hnk k).1, hse k _⟩
  refine ⟨lo, hi, fun k => s k (next k), π₁,
    fun k => ⟨hAeq k, huv k, (hs k _).1, (hnk k).1, hse k _, (hnk k).2, hgap k⟩, ?_, ?_⟩
  · simp only [hAeq]
    exact iUnion_arcs_gaps hh
  intro S hS a ha b hb hab hae hbe hsub
  obtain ⟨k₀⟩ := (inferInstance : Nonempty ι)
  -- a point of an arc off `S`
  set c := (lo k₀ + hi k₀) / 2 with hc
  have hcA : Circle.exp c ∈ A k₀ := by
    rw [hAeq]
    exact ⟨c, ⟨by linarith [huv k₀], by linarith [huv k₀]⟩, rfl⟩
  have hcS : Circle.exp c ∉ S := fun hcS => by
    have hne : ∀ e, (∃ k, e = Circle.exp (lo k) ∨ e = Circle.exp (hi k)) → Circle.exp c ≠ e := by
      rintro _ ⟨k, rfl | rfl⟩ e
      · obtain rfl := hsame hcA (e ▸ hlo k)
        linarith [circleExp_inj e (abs_lt.2 ⟨by linarith [huv k₀, pi_pos],
          by linarith [hlen k₀, pi_pos]⟩), huv k₀]
      · obtain rfl := hsame hcA (e ▸ hhi k)
        linarith [circleExp_inj e (abs_lt.2 ⟨by linarith [hlen k₀, pi_pos],
          by linarith [huv k₀, pi_pos]⟩), huv k₀]
    rcases hsub k₀ ⟨hcS, hcA⟩ with h | h
    exacts [hne a hae h, hne b hbe h]
  -- the ends in their order after it
  obtain ⟨α, hα, rfl⟩ := exists_exp_eq_mem_Ioc a c
  obtain ⟨β, hβ, rfl⟩ := exists_exp_eq_mem_Ioc b c
  have key : ∀ {α β}, c < α → α < β → β < c + 2 * π → Circle.exp α ∈ S → Circle.exp β ∈ S →
      (∃ k, Circle.exp α = Circle.exp (lo k) ∨ Circle.exp α = Circle.exp (hi k)) →
      (∃ k, Circle.exp β = Circle.exp (lo k) ∨ Circle.exp β = Circle.exp (hi k)) →
      (∀ k, S ∩ A k ⊆ {Circle.exp α, Circle.exp β}) →
      ∃ k, ({Circle.exp α, Circle.exp β} : Set Circle) =
          {Circle.exp (hi k), Circle.exp (s k (next k))} ∧
        Circle.exp '' Icc (hi k) (s k (next k)) ⊆ S := by
    intro α β hα hαβ hβ ha hb hae hbe hsub
    have hSI := exp_Icc_subset_of_isPreconnected hS hcS hα hβ hαβ.le ha hb
    -- no arc inside
    have hno : ∀ {t} k, α < t → t < β → Circle.exp t ∉ A k := fun {t} k ht ht' htA => by
      rcases hsub k ⟨hSI ⟨t, ⟨ht.le, ht'.le⟩, rfl⟩, htA⟩ with e | e
      · linarith [circleExp_inj e (abs_lt.2 ⟨by linarith, by linarith⟩)]
      · linarith [circleExp_inj e (abs_lt.2 ⟨by linarith, by linarith⟩)]
    obtain ⟨k, e | e⟩ := hae
    · exfalso
      have hmid : α < (α + min β (α + (hi k - lo k))) / 2 ∧
          (α + min β (α + (hi k - lo k))) / 2 < β := by
        constructor
        · linarith [lt_min hαβ (show α < α + (hi k - lo k) by linarith [huv k])]
        · linarith [min_le_left β (α + (hi k - lo k))]
      refine hno k hmid.1 hmid.2 ?_
      rw [hAeq]
      refine ⟨lo k + ((α + min β (α + (hi k - lo k))) / 2 - α),
        ⟨by linarith [hmid.1], by linarith [min_le_right β (α + (hi k - lo k)), huv k]⟩,
        circleExp_eq_of_sub_eq e.symm (by ring)⟩
    refine ⟨k, ?_⟩
    obtain ⟨-, h2, h3, h4⟩ := hh k
    have hβeq : β - α = s k (next k) - hi k := by
      rcases lt_trichotomy (β - α) (s k (next k) - hi k) with hlt | heq | hlt
      · exfalso
        have hm : Circle.exp β ∈ Circle.exp '' Ioo (hi k) (s k (next k)) :=
          ⟨hi k + (β - α), ⟨by linarith, by linarith⟩, circleExp_eq_of_sub_eq e.symm (by ring)⟩
        obtain ⟨l, e' | e'⟩ := hbe
        · exact disjoint_left.1 (hgap k l) hm (e' ▸ hlo l)
        · exact disjoint_left.1 (hgap k l) hm (e' ▸ hhi l)
      · exact heq
      · exfalso
        refine hno (next k) (t := α + (s k (next k) - hi k)) (by linarith) (by linarith) ?_
        rw [show Circle.exp (α + (s k (next k) - hi k)) = Circle.exp (s k (next k)) from
          circleExp_eq_of_sub_eq e (by ring), hse]
        exact hlo _
    have eβ : Circle.exp β = Circle.exp (s k (next k)) :=
      circleExp_eq_of_sub_eq e (by linarith)
    refine ⟨by rw [e, eβ], ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hSI ⟨α + (t - hi k), ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      circleExp_eq_of_sub_eq e (by ring)⟩
  have hlast : ∀ {t}, t ∈ Ioc c (c + 2 * π) → Circle.exp t ∈ S → t < c + 2 * π := fun {t} ht htS =>
    ht.2.lt_of_ne fun e => hcS (by rwa [e, Circle.exp_add_two_pi] at htS)
  rcases lt_trichotomy α β with hlt | rfl | hlt
  · exact key hα.1 hlt (hlast hβ hb) ha hb hae hbe hsub
  · exact absurd rfl hab
  · rw [pair_comm (Circle.exp α)]
    exact key hβ.1 hlt (hlast hα ha) hb ha hbe hae fun k => by
      rw [pair_comm]
      exact hsub k

/-- **The hull of disjoint arcs and some of their gaps** is a convex cell whose rim is made of
them and of the chords across the other gaps. -/
theorem exists_arcs_hull [Nontrivial ι] {π₁ : Equiv.Perm ι}
    (h : ∀ k, lo k < hi k ∧ hi k < nx k ∧ nx k < lo k + 2 * π ∧
      Circle.exp (nx k) = Circle.exp (lo (π₁ k)))
    (hd : ∀ k l, Disjoint (Circle.exp '' Ioo (hi k) (nx k)) (Circle.exp '' Icc (lo l) (hi l)))
    (hA : Pairwise fun k l =>
      Disjoint (Circle.exp '' Icc (lo k) (hi k)) (Circle.exp '' Icc (lo l) (hi l)))
    (held : Set ι) :
    let H : Set ℂ := closedBall 0 1 ∩
      {z | ∀ k, k ∉ held → 0 ≤ chordMap (Circle.exp (hi k)) (Circle.exp (nx k)) z}
    Convex ℝ H ∧ IsCompact H ∧ (interior H).Nonempty ∧
      frontier H = (⋃ k, (fun t => (Circle.exp t : ℂ)) '' Icc (lo k) (hi k)) ∪
        (⋃ k ∈ held, (fun t => (Circle.exp t : ℂ)) '' Icc (hi k) (nx k)) ∪
        ⋃ k ∈ heldᶜ, segment ℝ (Circle.exp (hi k) : ℂ) (Circle.exp (nx k)) ∧
      H ∩ sphere 0 1 = (⋃ k, (fun t => (Circle.exp t : ℂ)) '' Icc (lo k) (hi k)) ∪
        (⋃ k ∈ held, (fun t => (Circle.exp t : ℂ)) '' Icc (hi k) (nx k)) ∧
      ∀ k l, k ∉ held → l ∉ held → k ≠ l →
        Disjoint (segment ℝ (Circle.exp (hi k) : ℂ) (Circle.exp (nx k)))
          (segment ℝ (Circle.exp (hi l) : ℂ) (Circle.exp (nx l))) := by
  intro H
  have hlen : ∀ k, hi k < nx k ∧ nx k < hi k + 2 * π := fun k =>
    ⟨(h k).2.1, by linarith [(h k).1, (h k).2.2.1]⟩
  have hne : ∀ k, (Circle.exp (hi k) : ℂ) ≠ Circle.exp (nx k) := fun k e => by
    have := circleExp_inj (Circle.ext e) (abs_lt.2 ⟨by linarith [hlen k], by linarith [hlen k]⟩)
    linarith [hlen k]
  -- the points of the arcs
  have hgapA : ∀ {t} k l, t ∈ Icc (lo l) (hi l) →
      Circle.exp t ∉ Circle.exp '' Ioo (hi k) (nx k) :=
    fun {t} k l ht hm => disjoint_left.1 (hd k l) hm ⟨t, ht, rfl⟩
  have hmid : ∀ {t} k l, t ∈ Ioo (lo l) (hi l) →
      Circle.exp t ∉ Circle.exp '' Icc (hi k) (nx k) := by
    rintro t k l ht ⟨u, hu, e⟩
    rcases hu.1.eq_or_lt with rfl | hu₁
    · obtain rfl : k = l := by
        by_contra hkl
        exact disjoint_left.1 (hA hkl) ⟨_, right_mem_Icc.2 (h k).1.le, rfl⟩
          ⟨t, Ioo_subset_Icc_self ht, e.symm⟩
      linarith [circleExp_inj e (abs_lt.2 ⟨by linarith [ht.2, pi_pos],
        by linarith [ht.1, (h k).2.1, (h k).2.2.1]⟩), ht.2]
    rcases hu.2.eq_or_lt with rfl | hu₂
    · rw [(h k).2.2.2] at e
      obtain rfl : π₁ k = l := by
        by_contra hkl
        exact disjoint_left.1 (hA hkl) ⟨_, left_mem_Icc.2 (h _).1.le, rfl⟩
          ⟨t, Ioo_subset_Icc_self ht, e.symm⟩
      linarith [circleExp_inj e (abs_lt.2 ⟨by linarith [ht.2, (h (π₁ k)).2.1, (h (π₁ k)).2.2.1],
        by linarith [ht.1, pi_pos]⟩), ht.1]
    exact hgapA k l (Ioo_subset_Icc_self ht) ⟨u, ⟨hu₁, hu₂⟩, e⟩
  -- a point inside
  obtain ⟨k₀⟩ := (inferInstance : Nonempty ι)
  set t₁ := lo k₀ + (hi k₀ - lo k₀) / 3
  set t₂ := lo k₀ + 2 * (hi k₀ - lo k₀) / 3
  have ht : t₁ ∈ Ioo (lo k₀) (hi k₀) ∧ t₂ ∈ Ioo (lo k₀) (hi k₀) := by
    obtain ⟨h1, -, -, -⟩ := h k₀
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [t₁, t₂] <;> linarith
  set x : ℂ := (1 / 2 : ℝ) • (Circle.exp t₁ : ℂ) + (1 / 2 : ℝ) • (Circle.exp t₂ : ℂ)
  have hxball : ‖x‖ < 1 := by
    refine norm_combo_lt_of_ne (Circle.norm_coe _).le (Circle.norm_coe _).le (fun e => ?_)
      (by norm_num) (by norm_num) (by norm_num)
    have := circleExp_inj (Circle.ext e) (abs_lt.2
      ⟨by simp only [t₁, t₂]; linarith [(h k₀).2.1, (h k₀).2.2.1, pi_pos],
        by simp only [t₁, t₂]; linarith [(h k₀).1, pi_pos]⟩)
    simp only [t₁, t₂] at this
    linarith [(h k₀).1]
  have hxpos : ∀ k, 0 < chordMap (Circle.exp (hi k)) (Circle.exp (nx k)) x := fun k => by
    rw [Convex.combo_affine_apply (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1), smul_eq_mul,
      smul_eq_mul]
    linarith [(chordMap_exp_pos_iff (hlen k).1 (hlen k).2).2 (hmid k k₀ ht.1),
      (chordMap_exp_pos_iff (hlen k).1 (hlen k).2).2 (hmid k k₀ ht.2)]
  have hx0 : ∀ k : ↥heldᶜ, chordMap (Circle.exp (hi k) : ℂ) (Circle.exp (nx k)) x ≠ 0 :=
    fun k => (hxpos k).ne'
  have hH : H = chordCell (fun k : ↥heldᶜ => (Circle.exp (hi k) : ℂ))
      (fun k => (Circle.exp (nx k) : ℂ)) x := by
    ext z
    simp only [H, chordCell, mem_inter_iff, mem_ofPred_eq, Subtype.forall,
      mul_nonneg_iff_of_pos_left, hxpos, mem_compl_iff]
  have hint : interior H = ball 0 1 ∩
      {z | ∀ k, k ∉ held → 0 < chordMap (Circle.exp (hi k)) (Circle.exp (nx k)) z} := by
    rw [hH, interior_chordCell (fun k : ↥heldᶜ => hne k) hx0]
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, Subtype.forall, mul_pos_iff_of_pos_left, hxpos,
      mem_compl_iff]
  have hconv : Convex ℝ H := hH ▸ convex_chordCell _ _ _
  have hcpt : IsCompact H := hH ▸ isCompact_chordCell _ _ _
  have harc : ∀ {t} l, t ∈ Icc (lo l) (hi l) → (Circle.exp t : ℂ) ∈ H := fun {t} l ht' =>
    ⟨mem_closedBall_zero_iff.2 (Circle.norm_coe _).le, fun k _ =>
      (chordMap_exp_nonneg_iff (hlen k).1 (hlen k).2).2 (hgapA k l ht')⟩
  have hsphere : H ∩ sphere 0 1 = (⋃ k, (fun t => (Circle.exp t : ℂ)) '' Icc (lo k) (hi k)) ∪
      (⋃ k ∈ held, (fun t => (Circle.exp t : ℂ)) '' Icc (hi k) (nx k)) := by
    refine Subset.antisymm ?_ (union_subset (iUnion_subset fun l => ?_)
      (iUnion₂_subset fun l hl => ?_))
    · rintro z ⟨hz, hz1⟩
      obtain ⟨w, rfl⟩ : ∃ w : Circle, (w : ℂ) = z := ⟨⟨z, hz1⟩, rfl⟩
      obtain ⟨k, ⟨t, ht', rfl⟩ | ⟨t, ht', rfl⟩⟩ :=
        mem_iUnion.1 ((iUnion_arcs_gaps h).symm.subset (mem_univ w))
      · exact Or.inl (mem_iUnion.2 ⟨k, t, ht', rfl⟩)
      by_cases hk : k ∈ held
      · exact Or.inr (mem_iUnion₂.2 ⟨k, hk, t, ht', rfl⟩)
      rcases ht'.1.eq_or_lt with rfl | ht₁
      · exact Or.inl (mem_iUnion.2 ⟨k, hi k, right_mem_Icc.2 (h k).1.le, rfl⟩)
      rcases ht'.2.eq_or_lt with rfl | ht₂
      · exact Or.inl (mem_iUnion.2 ⟨π₁ k, lo (π₁ k), left_mem_Icc.2 (h _).1.le,
          congrArg Subtype.val (h k).2.2.2.symm⟩)
      exact absurd ⟨t, ⟨ht₁, ht₂⟩, rfl⟩
        ((chordMap_exp_nonneg_iff (hlen k).1 (hlen k).2).1 (hz.2 k hk))
    · rintro _ ⟨t, ht', rfl⟩
      exact ⟨harc l ht', mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)⟩
    · rintro _ ⟨t, ht', rfl⟩
      refine ⟨⟨mem_closedBall_zero_iff.2 (Circle.norm_coe _).le, fun k hk =>
        (chordMap_exp_nonneg_iff (hlen k).1 (hlen k).2).2 fun hm => ?_⟩,
        mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)⟩
      exact disjoint_left.1 (disjoint_gaps h hd hA (show k ≠ l from fun e => hk (e ▸ hl)))
        (image_mono Ioo_subset_Icc_self hm) ⟨t, ht', rfl⟩
  have hends : ∀ k, (Circle.exp (hi k) : ℂ) ∈ H ∧ (Circle.exp (nx k) : ℂ) ∈ H := fun k =>
    ⟨harc k (right_mem_Icc.2 (h k).1.le),
      (h k).2.2.2.symm ▸ harc (π₁ k) (left_mem_Icc.2 (h _).1.le)⟩
  refine ⟨hconv, hcpt, ⟨x, hint ▸ ⟨mem_ball_zero_iff.2 hxball, fun k _ => hxpos k⟩⟩, ?_, hsphere,
    fun k l hk hl hkl => ?_⟩
  · rw [hcpt.isClosed.frontier_eq, hint, ← hsphere]
    ext z
    constructor
    · rintro ⟨hz, hz'⟩
      by_cases hz1 : ‖z‖ = 1
      · exact Or.inl ⟨hz, mem_sphere_zero_iff_norm.2 hz1⟩
      have hzb : z ∈ ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz.1).lt_of_ne hz1)
      by_contra! hno
      refine hz' ⟨hzb, fun k hk => (hz.2 k hk).lt_of_ne fun h0 => hno ?_⟩
      exact Or.inr (mem_iUnion₂.2 ⟨k, hk, (setOf_chordMap_eq_zero (Circle.norm_coe _)
        (Circle.norm_coe _) (hne k)).subset ⟨hz.1, h0.symm⟩⟩)
    · rintro (⟨hz, hz1⟩ | hz)
      · exact ⟨hz, fun hb => (mem_ball_zero_iff.1 hb.1).ne (mem_sphere_zero_iff_norm.1 hz1)⟩
      · obtain ⟨k, hk, hz⟩ := mem_iUnion₂.1 hz
        refine ⟨hconv.segment_subset (hends k).1 (hends k).2 hz, fun hb => (hb.2 k hk).ne' ?_⟩
        exact ((setOf_chordMap_eq_zero (Circle.norm_coe _) (Circle.norm_coe _)
          (hne k)).symm.subset hz).2
  · have hzero : ∀ j {z}, z ∈ segment ℝ (Circle.exp (hi j) : ℂ) (Circle.exp (nx j)) →
        z ∈ closedBall (0 : ℂ) 1 ∩
          {z | 0 ≤ chordMap (Circle.exp (nx j) : ℂ) (Circle.exp (hi j)) z} := fun j z hz => by
      obtain ⟨h1, h2⟩ := (setOf_chordMap_eq_zero (Circle.norm_coe _) (Circle.norm_coe _)
        (hne j)).symm.subset hz
      exact ⟨h1, show (0 : ℝ) ≤ chordMap _ _ z by rw [chordMap_swap, show chordMap _ _ z = 0 from h2,
        neg_zero]⟩
    refine (disjoint_halves (hne k).symm fun w hw hwk => ?_).mono (fun z hz => hzero k hz)
      fun z hz => hzero l hz
    obtain ⟨w, rfl⟩ : ∃ v : Circle, (v : ℂ) = w := ⟨⟨w, mem_sphere_zero_iff_norm.2 hw⟩, rfl⟩
    rw [chordMap_swap] at hwk ⊢
    have hmk : w ∈ Circle.exp '' Icc (hi k) (nx k) := by
      by_contra hm
      linarith [(chordMap_exp_pos_iff (hlen k).1 (hlen k).2).2 hm]
    linarith [(chordMap_exp_pos_iff (hlen l).1 (hlen l).2).2
      (disjoint_left.1 (disjoint_gaps h hd hA hkl) hmk)]

end SkeinStructure.Guts

end
