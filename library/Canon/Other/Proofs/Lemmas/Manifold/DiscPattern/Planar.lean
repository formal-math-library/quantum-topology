import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
# Arcs across a triangle separate its rim

In the triangle with corners `(0, 0)`, `(2, 0)` and `(1, 1)` take finitely many segments, not
meeting the bottom side, which have as their only odd ends two points of the two upper sides.
Count mod 2 the segments above a point and the two odd ends to its right. This count is locally
constant off the segments, so points of the rim that are joined off the segments are not separated
by the two ends.

## Main results

* `Canon.DiscPattern.rimCount_eq`: the count at two rim points joined off the segments agrees.
-/

namespace Canon.DiscPattern

open Filter Topology Set Finset

/-- One if the condition holds, mod 2. -/
noncomputable def ind (P : Prop) : ZMod 2 :=
  open Classical in if P then 1 else 0

/-- Whether a segment crosses, mod 2, the ray upwards from a point, the lower end of a side being
counted as on the right. -/
noncomputable def crossing (a b q : ℝ × ℝ) : ZMod 2 :=
  if q.2 < a.2 + (q.1 - a.1) / (b.1 - a.1) * (b.2 - a.2) then ind (q.1 < a.1) + ind (q.1 < b.1)
  else 0

/-- The change that an end above a point makes to the crossing number near it. -/
noncomputable def jump (v q q' : ℝ × ℝ) : ZMod 2 :=
  if v.1 = q.1 ∧ q.2 < v.2 then ind (q'.1 < q.1) else 0

/-- Near a point off a segment its crossing number changes only below the ends. -/
theorem eventually_crossing {a b q : ℝ × ℝ} (hq : q ∉ segment ℝ a b) :
    ∀ᶠ q' in 𝓝 q, crossing a b q' = crossing a b q + jump a q q' + jump b q q' := by
  set h : ℝ × ℝ → ℝ := fun z => a.2 + (z.1 - a.1) / (b.1 - a.1) * (b.2 - a.2) with hh
  have hcross : ∀ z, crossing a b z =
      if z.2 < h z then ind (z.1 < a.1) + ind (z.1 < b.1) else 0 := fun z => rfl
  have hc : Continuous h := by fun_prop
  have hfst : Continuous (Prod.fst : ℝ × ℝ → ℝ) := continuous_fst
  have hsnd : Continuous (Prod.snd : ℝ × ℝ → ℝ) := continuous_snd
  -- a strict comparison with a coordinate is stable
  have stable : ∀ r, r ≠ q.1 → ∀ᶠ z in 𝓝 q, ind (z.1 < r) = ind (q.1 < r) := fun r hr => by
    rcases hr.lt_or_gt with hr | hr
    · filter_upwards [hfst.continuousAt.eventually (eventually_gt_nhds hr)] with z hz
      simp [ind, hz.not_gt, hr.not_gt]
    · filter_upwards [hfst.continuousAt.eventually (eventually_lt_nhds hr)] with z hz
      simp [ind, hz, hr]
  have height : q.2 ≠ h q → ∀ᶠ z in 𝓝 q, (z.2 < h z ↔ q.2 < h q) := fun hne => by
    rcases hne.lt_or_gt with hne | hne
    · filter_upwards [(hc.sub hsnd).continuousAt.eventually (eventually_gt_nhds (sub_pos.2 hne))]
        with z hz
      exact iff_of_true (sub_pos.1 hz) hne
    · filter_upwards [(hsnd.sub hc).continuousAt.eventually (eventually_gt_nhds (sub_pos.2 hne))]
        with z hz
      exact iff_of_false (sub_pos.1 hz).not_gt hne.not_gt
  rcases eq_or_ne a.1 b.1 with hab | hab
  · -- a vertical segment never counts, and has its ends on one side of the point
    refine .of_forall fun q' => ?_
    have h0 : ∀ z, crossing a b z = 0 := fun z => by
      rw [hcross, hab, CharTwo.add_self_eq_zero, ite_self]
    rw [h0, h0, zero_add]
    by_cases hv : a.1 = q.1
    · have : q.2 < a.2 ↔ q.2 < b.2 := by
        by_contra hn
        refine hq (segment_eq_image' ℝ a b ▸ ⟨(q.2 - a.2) / (b.2 - a.2), ?_, ?_⟩)
        · rcases lt_or_ge q.2 a.2 with h1 | h1
          · have h2 : b.2 ≤ q.2 := not_lt.1 fun h2 => hn (iff_of_true h1 h2)
            refine ⟨div_nonneg_of_nonpos (by linarith) (by linarith), ?_⟩
            rw [div_le_one_of_neg (by linarith)]
            linarith
          · have h2 : q.2 < b.2 := not_le.1 fun h2 => hn (iff_of_false h1.not_gt h2.not_gt)
            exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2
              (by linarith)⟩
        · have : b.2 - a.2 ≠ 0 := fun he => hn (by rw [sub_eq_zero.1 he])
          ext
          · simp [← hab, hv]
          · simp [this]
      simp only [jump, ← hab, this, CharTwo.add_self_eq_zero]
    · simp [jump, ← hab, hv]
  rcases eq_or_ne a.1 q.1 with haq | haq
  · -- the first end is on the line
    have hha : h q = a.2 := by simp [hh, haq]
    have hne : q.2 ≠ h q := fun e => hq <| by
      rw [show q = a from Prod.ext haq.symm (e.trans hha)]
      exact left_mem_segment ℝ a b
    filter_upwards [stable b.1 (haq ▸ hab.symm), height hne] with z hb hz
    have hjb : jump b q z = 0 := by simp [jump, (haq ▸ hab.symm : b.1 ≠ q.1)]
    rw [hcross, hcross, hjb, add_zero, hb]
    simp only [hz, jump, haq, true_and, hha]
    split_ifs with h1
    · simp [ind]; ring
    · simp
  rcases eq_or_ne b.1 q.1 with hbq | hbq
  · have hhb : h q = b.2 := by
      have : b.1 - a.1 ≠ 0 := sub_ne_zero.2 hab.symm
      simp [hh, ← hbq, this]
    have hne : q.2 ≠ h q := fun e => hq <| by
      rw [show q = b from Prod.ext hbq.symm (e.trans hhb)]
      exact right_mem_segment ℝ a b
    filter_upwards [stable a.1 haq, height hne] with z ha hz
    have hja : jump a q z = 0 := by simp [jump, haq]
    rw [hcross, hcross, hja, add_zero, ha]
    simp only [hz, jump, hbq, true_and, hhb]
    split_ifs with h1
    · simp [ind]
    · simp
  have hj : ∀ z, jump a q z = 0 ∧ jump b q z = 0 := fun z =>
    ⟨by simp [jump, haq], by simp [jump, hbq]⟩
  by_cases hsame : ind (q.1 < a.1) + ind (q.1 < b.1) = 0
  · filter_upwards [stable a.1 haq, stable b.1 hbq] with z ha hb
    simp [hcross, ha, hb, hsame, hj z]
  · have hne : q.2 ≠ h q := fun e => hq <| by
      refine segment_eq_image' ℝ a b ▸ ⟨(q.1 - a.1) / (b.1 - a.1), ?_, ?_⟩
      · rcases hab.lt_or_gt with hlt | hlt
        · have : a.1 < q.1 ∧ q.1 < b.1 := by
            by_contra hn
            refine hsame ?_
            rcases lt_or_gt_of_ne haq with h1 | h1
            · have : b.1 < q.1 := lt_of_le_of_ne (not_lt.1 fun h2 => hn ⟨h1, h2⟩) hbq
              simp [ind, h1.not_gt, this.not_gt]
            · simp [ind, h1, h1.trans hlt, CharTwo.add_self_eq_zero]
          exact ⟨div_nonneg (by linarith) (by linarith),
            (div_le_one (by linarith)).2 (by linarith)⟩
        · have : b.1 < q.1 ∧ q.1 < a.1 := by
            by_contra hn
            refine hsame ?_
            rcases lt_or_gt_of_ne hbq with h1 | h1
            · have : a.1 < q.1 := lt_of_le_of_ne (not_lt.1 fun h2 => hn ⟨h1, h2⟩) haq
              simp [ind, h1.not_gt, this.not_gt]
            · simp [ind, h1, h1.trans hlt, CharTwo.add_self_eq_zero]
          refine ⟨div_nonneg_of_nonpos (by linarith) (by linarith), ?_⟩
          rw [div_le_one_of_neg (by linarith)]
          linarith
      · have : b.1 - a.1 ≠ 0 := sub_ne_zero.2 hab.symm
        ext
        · simp [this]
        · simp [hh] at e
          simp [e]
    filter_upwards [stable a.1 haq, stable b.1 hbq, height hne] with z ha hb hz
    simp [hcross, ha, hb, hz, hj z]

/-- The triangle with corners `(0, 0)`, `(2, 0)` and `(1, 1)`. -/
def model : Set (ℝ × ℝ) := {q | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 ≤ 2}

/-- The rim count at a point: the odd ends right of it if it is on an upper side, zero on the
bottom side. -/
noncomputable def rimCount (p p' z : ℝ × ℝ) : ZMod 2 :=
  if z.2 = 0 then 0 else ind (z.1 < p.1) + ind (z.1 < p'.1)

/-- The model triangle is convex. -/
theorem convex_model : Convex ℝ model := by
  intro u hu w hw s t hs ht hst
  simp only [model, Set.mem_ofPred_eq, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
    smul_eq_mul] at *
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

variable {ι : Type*} [Fintype ι] {f g : ι → ℝ × ℝ} {p p' : ℝ × ℝ}

/-- Two rim points joined in the triangle off segments whose odd ends are two points of the upper
sides are not separated by these two ends. -/
theorem rimCount_eq (hΔ : ∀ i, f i ∈ model ∧ g i ∈ model)
    (hdeg : ∀ v, ∑ i, (ind (f i = v) + ind (g i = v)) = ind (v = p) + ind (v = p'))
    (hp : p.2 = p.1 ∨ p.1 + p.2 = 2) (hp' : p'.2 = p'.1 ∨ p'.1 + p'.2 = 2) (hpp : p ≠ p')
    (hbot : ∀ i, ∀ q ∈ segment ℝ (f i) (g i), q.2 ≠ 0)
    {S : Set (ℝ × ℝ)} (hS : IsPreconnected S) (hSΔ : S ⊆ model)
    (hSf : ∀ q ∈ S, ∀ i, q ∉ segment ℝ (f i) (g i)) {z z' : ℝ × ℝ} (hz : z ∈ S) (hz' : z' ∈ S)
    (hzr : z.2 = 0 ∨ z.2 = z.1 ∨ z.1 + z.2 = 2) (hz'r : z'.2 = 0 ∨ z'.2 = z'.1 ∨ z'.1 + z'.2 = 2) :
    rimCount p p' z = rimCount p p' z' := by
  classical
  -- the sum over all ends is the sum over the two odd ends
  have collapse : ∀ F : ℝ × ℝ → ZMod 2, ∑ i, (F (f i) + F (g i)) = F p + F p' := by
    intro F
    let W : Finset (ℝ × ℝ) := univ.image f ∪ univ.image g ∪ {p, p'}
    have expand : ∀ u ∈ W, F u = ∑ v ∈ W, ind (u = v) * F v := fun u hu => by
      rw [sum_eq_single_of_mem u hu fun v _ hv => by simp [ind, Ne.symm hv]]
      simp [ind]
    calc ∑ i, (F (f i) + F (g i))
        = ∑ i, ∑ v ∈ W, (ind (f i = v) + ind (g i = v)) * F v :=
          sum_congr rfl fun i _ => by
            rw [expand (f i) (by simp [W]), expand (g i) (by simp [W]), ← sum_add_distrib]
            simp only [add_mul]
      _ = ∑ v ∈ W, (ind (v = p) + ind (v = p')) * F v := by
          rw [sum_comm]
          exact sum_congr rfl fun v _ => by rw [← sum_mul, hdeg v]
      _ = F p + F p' := by
          rw [expand p (by simp [W]), expand p' (by simp [W]), ← sum_add_distrib]
          exact sum_congr rfl fun v _ => by simp [ind, eq_comm, add_mul]
  -- the odd ends are ends of segments
  have hend : ∀ v, v = p ∨ v = p' → ∃ i, v ∈ segment ℝ (f i) (g i) := by
    intro v hv
    by_contra! hn
    have hi : ∀ i, f i ≠ v ∧ g i ≠ v := fun i =>
      ⟨fun e => hn i (e ▸ left_mem_segment ℝ _ _), fun e => hn i (e ▸ right_mem_segment ℝ _ _)⟩
    have := hdeg v
    rcases hv with rfl | rfl <;> simp [ind, hi, hpp, hpp.symm] at this
  let G : ℝ × ℝ → ZMod 2 := fun q =>
    (∑ i, crossing (f i) (g i) q) + (ind (q.1 < p.1) + ind (q.1 < p'.1))
  have hseg : ∀ i, segment ℝ (f i) (g i) ⊆ model := fun i =>
    convex_model.segment_subset (hΔ i).1 (hΔ i).2
  have hmem : ∀ v, v = p ∨ v = p' → v ∈ model := fun v hv => by
    obtain ⟨i, hi⟩ := hend v hv
    exact hseg i hi
  -- near a point off the segments and below the odd ends on its line the count is constant
  have hloc : ∀ q, (∀ i, q ∉ segment ℝ (f i) (g i)) →
      (∀ v, v = p ∨ v = p' → v.1 = q.1 → q.2 < v.2) → ∀ᶠ q' in 𝓝 q, G q' = G q := by
    intro q hq hlt
    have hev : ∀ i, ∀ᶠ q' in 𝓝 q, crossing (f i) (g i) q' =
        crossing (f i) (g i) q + jump (f i) q q' + jump (g i) q q' := fun i =>
      eventually_crossing (hq i)
    have htail : ∀ v, v = p ∨ v = p' → ∀ᶠ q' in 𝓝 q,
        jump v q q' + ind (q'.1 < v.1) = ind (q.1 < v.1) := by
      intro v hv
      rcases eq_or_ne v.1 q.1 with e | e
      · refine .of_forall fun q' => ?_
        simp [jump, e, hlt v hv e, CharTwo.add_self_eq_zero, ind]
      · rcases e.lt_or_gt with h | h
        · filter_upwards [continuous_fst.continuousAt.eventually (eventually_gt_nhds h)] with w hw
          simp [jump, e, ind, h.not_gt, hw.not_gt]
        · filter_upwards [continuous_fst.continuousAt.eventually (eventually_lt_nhds h)] with w hw
          simp [jump, e, ind, h, hw]
    filter_upwards [eventually_all.2 hev, htail p (.inl rfl), htail p' (.inr rfl)]
      with q' h hq1 hq2
    have hj := collapse fun v => jump v q q'
    simp only [G, sum_congr rfl fun i _ => h i]
    rw [← hq1, ← hq2]
    simp only [sum_add_distrib] at hj ⊢
    linear_combination hj
  have hG : ∀ q ∈ S, ∀ᶠ q' in 𝓝[S] q, G q' = G q := by
    intro q hq
    refine (hloc q (hSf q hq) fun v hv e => ?_).filter_mono nhdsWithin_le_nhds
    -- an odd end on the line is above the point
    obtain ⟨h1, h2, h3⟩ := hSΔ hq
    obtain ⟨i, hi⟩ := hend v hv
    have hvq : v ≠ q := fun h => hSf q hq i (h ▸ hi)
    have hup : v.2 = v.1 ∨ v.1 + v.2 = 2 := by rcases hv with rfl | rfl <;> assumption
    rcases (show q.2 ≤ v.2 by rcases hup with h | h <;> linarith).lt_or_eq with h | h
    exacts [h, absurd (Prod.ext e h.symm) hvq]
  have hconst : ∀ u ∈ S, ∀ w ∈ S, G u = G w := fun u hu w hw => by
    let : TopologicalSpace (ZMod 2) := ⊥
    have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
    exact hS.constant (fun q hq => tendsto_nhds_of_eventually_eq (hG q hq)) hu hw
  -- nothing is above an upper side
  have hupper : ∀ q, q.2 = q.1 ∨ q.1 + q.2 = 2 → ∀ i, crossing (f i) (g i) q = 0 := by
    intro q hq i
    by_contra hne
    unfold crossing at hne
    split_ifs at hne with hlt
    · set s := (q.1 - (f i).1) / ((g i).1 - (f i).1) with hs
      have hfg : (g i).1 ≠ (f i).1 := fun e => hne (by rw [e, CharTwo.add_self_eq_zero])
      have hbetween : s ∈ Icc (0 : ℝ) 1 := by
        rcases hfg.lt_or_gt with h | h <;> by_cases h1 : q.1 < (f i).1 <;>
          by_cases h2 : q.1 < (g i).1 <;> simp [ind, h1, h2, CharTwo.add_self_eq_zero] at hne <;>
          first
            | (exfalso; linarith)
            | exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2
                (by linarith)⟩
            | exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
                by rw [div_le_one_of_neg (by linarith)]; linarith⟩
      have hm : f i + s • (g i - f i) ∈ model :=
        hseg i (by rw [segment_eq_image']; exact ⟨s, hbetween, rfl⟩)
      have hu : (f i).1 + s * ((g i).1 - (f i).1) = q.1 := by
        rw [hs, div_mul_cancel₀ _ (sub_ne_zero.2 hfg)]; ring
      obtain ⟨-, h2, h3⟩ := hm
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul, hu] at h2 h3
      rcases hq with h | h <;> linarith
    · exact hne rfl
  -- the bottom side is free, and right of everything at its last point
  have hval : ∀ q ∈ S, (q.2 = 0 ∨ q.2 = q.1 ∨ q.1 + q.2 = 2) → G q = rimCount p p' q := by
    intro q hq hr
    by_cases h0 : q.2 = 0
    · rw [rimCount, if_pos h0]
      have key : ∀ u ∈ segment ℝ q (2, 0), u.2 = 0 := by
        rintro _ ⟨s, t, -, -, -, rfl⟩
        simp [h0]
      have hB : ∀ u ∈ segment ℝ q ((2 : ℝ), (0 : ℝ)), ∀ᶠ u' in 𝓝[segment ℝ q (2, 0)] u,
          G u' = G u := by
        intro u hu
        have hu0 := key u hu
        refine (hloc u (fun i h => hbot i u h hu0) fun v hv _ => ?_).filter_mono nhdsWithin_le_nhds
        obtain ⟨i, hi⟩ := hend v hv
        exact hu0 ▸ lt_of_le_of_ne (hseg i hi).1 (Ne.symm (hbot i v hi))
      have : G q = G (2, 0) := by
        let : TopologicalSpace (ZMod 2) := ⊥
        have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
        exact (convex_segment q ((2 : ℝ), (0 : ℝ))).isPreconnected.constant
          (fun u hu => tendsto_nhds_of_eventually_eq (hB u hu)) (left_mem_segment ℝ _ _)
          (right_mem_segment ℝ _ _)
      rw [this]
      have hle : ∀ v ∈ model, ¬ (2 : ℝ) < v.1 := fun v ⟨h1, _, h3⟩ => by linarith
      simp [G, crossing, ind, hle _ (hΔ _).1, hle _ (hΔ _).2, hle p (hmem p (.inl rfl)),
        hle p' (hmem p' (.inr rfl))]
    · rw [rimCount, if_neg h0]
      simp only [G, sum_eq_zero fun i _ => hupper q (hr.resolve_left h0) i, zero_add]
  rw [← hval z hz hzr, ← hval z' hz' hz'r]
  exact hconst z hz z' hz'

end Canon.DiscPattern
