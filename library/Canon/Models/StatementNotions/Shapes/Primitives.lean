/-
The shapes of born annuli.
-/
import Canon.Lemmas.Lasagna.PairStrands
import Canon.Models.StatementNotions.Shapes.BornCurve
import Canon.Models.StatementNotions.Shapes.Layers

/-!
# Born annuli as shapes

A cable with a further pair has the old strands and the two new ones.  An annulus born along a
component is the born curve with straight ends over the interval on which its radius is at most
`1`; strands and born annuli with disjoint places make a profile.

## Main definitions and results

* `Lasagna.Shape.bornShape k i ε c`: a born annulus scaled by `c`.
* `Lasagna.Shape.bareShape k i ε r`: the bare annulus with the old strands.
* `Lasagna.Shape.isProfile_born`: strands with born annuli are a profile.
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace Lasagna

variable {m : ℕ}

variable (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m)

namespace Shape

/-- The parameter at which a born annulus scaled by `c` reaches the unit sphere. -/
def bornEnd (c : ℝ) : ℝ :=
  if h : 0 < c ∧ c ≤ 1 then
    (exists_bornHeight_eq (show (1 : ℝ) ≤ c⁻¹ from (one_le_inv₀ h.1).2 h.2)).choose
  else 1

/-- The end is after the unit interval and has radius `1`. -/
theorem bornEnd_spec {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    1 ≤ bornEnd c ∧ c * bornHeight (bornEnd c) = 1 := by
  rw [bornEnd, dif_pos ⟨hc, hc1⟩]
  obtain ⟨h1, h2⟩ :=
    (exists_bornHeight_eq (show (1 : ℝ) ≤ c⁻¹ from (one_le_inv₀ hc).2 hc1)).choose_spec
  exact ⟨h1, by rw [h2, mul_inv_cancel₀ hc.ne']⟩

/-- The interval of parameters of a born annulus scaled by `c`. -/
def bornInterval (c : ℝ) : Set ℝ := Icc (1 - bornEnd c) (bornEnd c)

/-- The interval is where the radius is at most `1`. -/
theorem mem_bornInterval {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (u : ℝ) :
    u ∈ bornInterval c ↔ c * bornHeight (1 - u) ≤ 1 := by
  obtain ⟨h1, h2⟩ := bornEnd_spec hc hc1
  have hm := strictMonoOn_bornHeight
  rw [bornInterval, mem_Icc]
  constructor
  · intro hu
    refine (mul_le_mul_of_nonneg_left ?_ hc.le).trans_eq h2
    rcases le_total (1 / 2) u with h | h
    · rw [bornHeight_one_sub]
      exact hm.monotoneOn h (show 1 / 2 ≤ bornEnd c by linarith) hu.2
    · exact hm.monotoneOn (show 1 / 2 ≤ 1 - u by linarith) (show 1 / 2 ≤ bornEnd c by linarith)
        (by linarith [hu.1])
  · intro hu
    have hle : bornHeight (1 - u) ≤ bornHeight (bornEnd c) := by
      refine le_of_mul_le_mul_left ?_ hc
      rwa [h2]
    rcases le_total (1 / 2) u with h | h
    · rw [bornHeight_one_sub, hm.le_iff_le h (show 1 / 2 ≤ bornEnd c by linarith)] at hle
      constructor <;> linarith
    · rw [hm.le_iff_le (show 1 / 2 ≤ 1 - u by linarith) (show 1 / 2 ≤ bornEnd c by linarith)]
        at hle
      constructor <;> linarith

/-- A born annulus with straight ends, scaled by `c`. -/
def bornShape (ε c : ℝ) : Shape m := arc i (bornCurve k i ε c) (bornInterval c)

/-- The constant paths of the strands. -/
def constPath : Strand k → ℝ → ℂ := fun a _ => a.point

/-- The bare annulus born along a component, with the old strands. -/
def bareShape (ε r : ℝ) : Shape m :=
  strands k (constPath k) (Icc r 1) ∪ bornShape k i ε 1

/-- A born curve stays on its arc. -/
theorem bornCurve_snd_mem {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) (c u : ℝ) :
    ∃ s ∈ Icc (0 : ℝ) 1, (bornCurve k i ε c u).2 = bornArc k i s := by
  refine ⟨_, ?_, rfl⟩
  rcases le_total (1 - u) (1 / 2) with h | h
  · exact ⟨((bornTime_bounds hε hε').1 h).1,
      ((bornTime_bounds hε hε').1 h).2.trans (max_le (by linarith) zero_le_one)⟩
  · exact ⟨le_trans (le_min (by linarith) zero_le_one) ((bornTime_bounds hε hε').2 h).1,
      ((bornTime_bounds hε hε').2 h).2⟩

/-- A born curve is injective. -/
theorem bornCurve_injective {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) {c : ℝ} (hc : c ≠ 0)
    {u v : ℝ} (h : bornCurve k i ε c u = bornCurve k i ε c v) : u = v := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  rcases eq_or_eq_one_sub_of_bornHeight_eq (mul_left_cancel₀ hc h1) with e | e
  · linarith
  · by_contra hne
    have hv : 1 - v ≠ 1 / 2 := fun hh => hne (by linarith)
    have key : ∀ s : ℝ, s < 1 / 2 →
        0 < (bornArc k i (bornTime ε s)).re ∧ (bornArc k i (bornTime ε (1 - s))).re < 0 := by
      intro s hs
      have b1 := (bornTime_bounds hε hε').1 hs.le
      have b2 := (bornTime_bounds hε hε').2 (show 1 / 2 ≤ 1 - s by linarith)
      have l1 : bornTime ε s < 1 / 2 := lt_of_le_of_lt b1.2 (max_lt hs (by norm_num))
      have l2 : 1 / 2 < bornTime ε (1 - s) :=
        lt_of_lt_of_le (lt_min (by linarith) (by norm_num)) b2.1
      exact ⟨(bornArc_re k i ⟨b1.1, by linarith⟩).1 l1,
        (bornArc_re k i ⟨by linarith, b2.2⟩).2 l2⟩
    simp only [bornCurve, e] at h2
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · have := key _ hlt
      rw [h2] at this
      linarith [this.1, this.2]
    · have := key (1 - (1 - v)) (by linarith)
      rw [h2, sub_sub_cancel] at this
      linarith [this.1, this.2]

/-- Where the radius of a born curve is stationary its velocity has a real part. -/
theorem bornCurve_re_ne_zero {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) {c : ℝ} (hc : c ≠ 0)
    {u : ℝ} (h : (deriv (bornCurve k i ε c) u).1 = 0) :
    (deriv (bornCurve k i ε c) u).2.re ≠ 0 := by
  have h0 : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := (hasDerivAt_id u).const_sub 1
  have h1 : HasDerivAt (fun v => c * bornHeight (1 - v))
      (c * (deriv bornHeight (1 - u) * -1)) u :=
    (((contDiff_bornHeight.differentiable (by simp)) _).hasDerivAt.comp u h0).const_mul c
  have hτ : DifferentiableAt ℝ (fun s => bornArc k i (bornTime ε s)) (1 - u) :=
    ((contDiff_bornArc k i).comp (contDiff_bornTime ε)).differentiable (by simp) _
  have h2 : HasDerivAt (fun v => bornArc k i (bornTime ε (1 - v)))
      ((-1 : ℝ) • deriv (fun s => bornArc k i (bornTime ε s)) (1 - u)) u :=
    hτ.hasDerivAt.scomp u h0
  rw [show deriv (bornCurve k i ε c) u = _ from (h1.prodMk h2).deriv] at h ⊢
  simp only [mul_eq_zero, hc, false_or, mul_neg, mul_one, neg_eq_zero] at h
  have hu : 1 - u = 1 / 2 := by
    rcases lt_trichotomy (1 - u) (1 / 2) with h' | h' | h'
    · exact absurd h (deriv_bornHeight_neg h').ne
    · exact h'
    · exact absurd h (deriv_bornHeight_pos h').ne'
  have hev : (fun s => bornArc k i (bornTime ε s)) =ᶠ[𝓝 (1 - u)] bornArc k i := by
    rw [hu]
    filter_upwards [Icc_mem_nhds (show 2 * ε < 1 / 2 by linarith)
      (show (1 / 2 : ℝ) < 1 - 2 * ε by linarith)] with s hs
    rw [bornTime_of_mem hε hs]
  rw [hev.deriv_eq, hu]
  simp only [Complex.smul_re, smul_eq_mul]
  linarith [deriv_bornArc_half_re k i]

/-- The ends of a born curve are the new strands, run in their directions. -/
theorem bornCurve_ends {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    (bornCurve k i ε c (bornEnd c) = (1, (Strand.newPos k i).point) ∧
      0 < (deriv (bornCurve k i ε c) (bornEnd c)).1) ∧
    bornCurve k i ε c (1 - bornEnd c) = (1, (Strand.newNeg k i).point) ∧
      (deriv (bornCurve k i ε c) (1 - bornEnd c)).1 < 0 := by
  obtain ⟨h1, h2⟩ := bornEnd_spec hc hc1
  have hd : ∀ u, (deriv (bornCurve k i ε c) u).1 = -(c * deriv bornHeight (1 - u)) := by
    intro u
    have hp := (((contDiff_bornCurve k i ε c).differentiable (by simp)) u).hasDerivAt
    have h0 : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := (hasDerivAt_id u).const_sub 1
    have hr : HasDerivAt (fun v => c * bornHeight (1 - v))
        (c * (deriv bornHeight (1 - u) * -1)) u :=
      (((contDiff_bornHeight.differentiable (by simp)) _).hasDerivAt.comp u h0).const_mul c
    have := ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt u hp).unique hr
    rw [ContinuousLinearMap.coe_fst'] at this
    rw [this]
    ring
  refine ⟨⟨Prod.ext ?_ ?_, ?_⟩, Prod.ext ?_ ?_, ?_⟩
  · simpa only [bornCurve, bornHeight_one_sub] using h2
  · simp only [bornCurve]
    rw [bornTime_of_le hε hε' (by linarith), (bornArc_ends k i).1]
  · rw [hd]
    nlinarith [deriv_bornHeight_neg (show 1 - bornEnd c < 1 / 2 by linarith)]
  · simpa only [bornCurve, sub_sub_cancel] using h2
  · simp only [bornCurve, sub_sub_cancel]
    rw [bornTime_of_ge hε (by linarith), (bornArc_ends k i).2]
  · rw [hd, sub_sub_cancel]
    nlinarith [deriv_bornHeight_pos (show 1 / 2 < bornEnd c by linarith)]

/-- **Strands and born annuli make a profile.**  Every born annulus `j` is born along the
component `comp j` from `base j` copies, scaled by `scales j`, above the inner sphere; the strands
keep off the arcs, arcs of one component are disjoint, and the strands of the outer cable are
the old ones and the new pairs. -/
theorem isProfile_born {k l : (Fin m → ℕ) × (Fin m → ℕ)} {β : Type} {r ε : ℝ} (hr : r < 1)
    (hε : 0 < ε) (hε' : ε < 1 / 4)
    (w : Strand k → ℝ → ℂ) (hw : ∀ a, ContDiff ℝ ∞ (w a))
    (oldStrand : Strand k → Strand l)
    (hold : ∀ a, (oldStrand a).1 = a.1 ∧ (oldStrand a).direction = a.direction)
    (hw0 : ∀ a, w a r = a.point) (hw1 : ∀ a, w a 1 = (oldStrand a).point)
    (hwinj : ∀ a b, ∀ ρ ∈ Icc r 1, a.1 = b.1 → w a ρ = w b ρ → a = b)
    (base : β → (Fin m → ℕ) × (Fin m → ℕ)) (comp : β → Fin m) (scales : β → ℝ)
    (hs : ∀ j, 0 < scales j ∧ scales j ≤ 1 ∧ r < 3 / 4 * scales j)
    (hoff : ∀ a j, a.1 = comp j → ∀ ρ ∈ Icc r 1, ∀ s ∈ Icc (0 : ℝ) 1,
      bornArc (base j) (comp j) s ≠ w a ρ)
    (harcs : ∀ i j, i ≠ j → comp i = comp j → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      bornArc (base i) (comp i) s ≠ bornArc (base j) (comp j) t)
    (pos neg : β → Strand l)
    (hpos : ∀ j, (pos j).1 = comp j ∧ (pos j).point = (Strand.newPos (base j) (comp j)).point ∧
      (pos j).direction = 1)
    (hneg : ∀ j, (neg j).1 = comp j ∧ (neg j).point = (Strand.newNeg (base j) (comp j)).point ∧
      (neg j).direction = -1)
    (hcover : ∀ a : Strand l, (∃ b, oldStrand b = a) ∨ ∃ j, a = pos j ∨ a = neg j) :
    IsProfile r k l (layerComp comp)
      (layerCurves r k w (fun j => bornCurve (base j) (comp j) ε (scales j))
        (fun j => 1 - bornEnd (scales j)) (fun j => bornEnd (scales j))) ∧
    ofCurves (layerComp comp)
        (layerCurves r k w (fun j => bornCurve (base j) (comp j) ε (scales j))
          (fun j => 1 - bornEnd (scales j)) (fun j => bornEnd (scales j))) =
      strands k w (Icc r 1) ∪ ⋃ j, bornShape (base j) (comp j) ε (scales j) := by
  have hend := fun j => bornEnd_spec (hs j).1 (hs j).2.1
  have hlh : ∀ j, 1 - bornEnd (scales j) < bornEnd (scales j) := fun j => by linarith [(hend j).1]
  refine ⟨isProfile_layers hr w hw oldStrand hold hw0 hw1 hwinj comp _
    (fun j => contDiff_bornCurve _ _ _ _) _ _ hlh (fun j u hu => ?_) (fun j u hu => ?_)
    (fun j u _ h => bornCurve_re_ne_zero _ _ hε hε' (hs j).1.ne' h)
    (fun i j u _ v _ hc he => ?_) (fun a j u hu hc => ?_) (fun j u hu => ?_) (fun a => ?_),
    ofCurves_layers hr hlh (fun a => (hw a).differentiable (by simp))
      (fun j => (contDiff_bornCurve _ _ _ _).differentiable (by simp))⟩
  · refine ⟨lt_of_lt_of_le (hs j).2.2 ?_, (mem_bornInterval (hs j).1 (hs j).2.1 u).1 hu⟩
    show _ ≤ scales j * bornHeight (1 - u)
    rw [mul_comm (3 / 4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (le_bornHeight _) (hs j).1.le
  · refine lt_of_le_of_ne ((mem_bornInterval (hs j).1 (hs j).2.1 u).1 (Ioo_subset_Icc_self hu))
      fun h => ?_
    rcases eq_or_eq_one_sub_of_bornHeight_eq
      (mul_left_cancel₀ (hs j).1.ne' (h.trans (hend j).2.symm)) with e | e <;>
      linarith [hu.1, hu.2]
  · by_cases hij : i = j
    · subst hij
      exact ⟨rfl, bornCurve_injective _ _ hε hε' (hs i).1.ne' he⟩
    · obtain ⟨s, hs', e1⟩ := bornCurve_snd_mem (base i) (comp i) hε hε' (scales i) u
      obtain ⟨t, ht, e2⟩ := bornCurve_snd_mem (base j) (comp j) hε hε' (scales j) v
      exact absurd (e1.symm.trans ((congrArg Prod.snd he).trans e2))
        (harcs i j hij hc s hs' t ht)
  · obtain ⟨s, hs', e⟩ := bornCurve_snd_mem (base j) (comp j) hε hε' (scales j) u
    rw [e]
    refine hoff a j hc _ ⟨le_trans ?_ (mul_le_mul_of_nonneg_left (le_bornHeight _) (hs j).1.le),
      (mem_bornInterval (hs j).1 (hs j).2.1 u).1 hu⟩ s hs'
    linarith [(hs j).2.2]
  · obtain ⟨⟨p1, p2⟩, n1, n2⟩ := bornCurve_ends (base j) (comp j) hε hε' (hs j).1 (hs j).2.1
    rcases hu with rfl | rfl
    · refine ⟨neg j, (hneg j).1.symm, by rw [n1, (hneg j).2.1], ?_⟩
      rw [(hneg j).2.2]
      linarith
    · refine ⟨pos j, (hpos j).1.symm, by rw [p1, (hpos j).2.1], ?_⟩
      rw [(hpos j).2.2]
      linarith
  · rcases hcover a with h | ⟨j, rfl | rfl⟩
    · exact .inl h
    · exact .inr ⟨j, _, .inr rfl, (hpos j).1.symm, by
        rw [(bornCurve_ends (base j) (comp j) hε hε' (hs j).1 (hs j).2.1).1.1, (hpos j).2.1]⟩
    · exact .inr ⟨j, _, .inl rfl, (hneg j).1.symm, by
        rw [(bornCurve_ends (base j) (comp j) hε hε' (hs j).1 (hs j).2.1).2.1, (hneg j).2.1]⟩

end Shape

end Lasagna

end
