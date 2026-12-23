import Canon.Other.Proofs.Lemmas.Analysis.WindowCutoff
import Canon.Other.Proofs.Lemmas.Knot.PlaneReidemeister.EventDisc
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.Events
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.GenericTimes

/-!
# Windows round an event of a moving tangle

A small round disc round the point of an event cuts out one short strand of each branch there.
Near the time of the event a member is changed outside smaller windows into the member of the
event, which does not change its diagram. The changed members differ from each other inside the
disc only, and their crossings there are those of the members in the windows.
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff
open Canon.Link (planeCross)

namespace Canon.Tangle

variable {n m : ℕ} {T : Tangle n m} {k : ℕ}

/-- The parameters within `ε` of those in `a`, up to periods. -/
def cores (a : Fin k → T.Component × ℝ) (ε : ℝ) (c : T.Component) : Set ℝ :=
  {t | ∃ l, (a l).1 = c ∧ ∃ j : ℤ, T.IsPeriod c j ∧ |t + j - (a l).2| < ε}

lemma isOpen_cores (a : Fin k → T.Component × ℝ) (ε : ℝ) (c : T.Component) :
    IsOpen (cores a ε c) := by
  have : cores a ε c = ⋃ l ∈ {l | (a l).1 = c}, ⋃ j ∈ {j | T.IsPeriod c j},
      (fun t : ℝ => |t + j - (a l).2|) ⁻¹' Iio ε := by
    ext t
    simp [cores]
  rw [this]
  exact isOpen_biUnion fun l _ => isOpen_biUnion fun j _ => isOpen_Iio.preimage (by fun_prop)

/-- A cut-off that is one near the parameters in `a` and their translates. -/
def cutoff (a : Fin k → T.Component × ℝ) (ε : ℝ) (c : T.Component) (t : ℝ) : ℝ :=
  1 - ∏ l, if (a l).1 = c then 1 - windowBump ε (t - (a l).2) else 1

lemma contDiff_cutoff (a : Fin k → T.Component × ℝ) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4)
    (c : T.Component) : ContDiff ℝ ∞ (cutoff a ε c) := by
  refine contDiff_const.sub (contDiff_prod fun l _ => ?_)
  by_cases h : (a l).1 = c
  · simpa only [h, if_true, comp_def, id] using contDiff_const.sub
      ((contDiff_windowBump hε hε').comp (contDiff_id.sub contDiff_const))
  · simpa only [h, if_false] using contDiff_const

lemma periodic_cutoff (a : Fin k → T.Component × ℝ) (ε : ℝ) (c : T.Component) :
    Periodic (cutoff a ε c) 1 := fun t => by
  simp [cutoff, add_sub_right_comm, periodic_windowBump ε (t - _)]

lemma cutoff_eq_one (a : Fin k → T.Component × ℝ) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4)
    {c : T.Component} {l : Fin k} (hl : (a l).1 = c) {j : ℤ} {t : ℝ}
    (ht : |t + j - (a l).2| ≤ ε / 2) : cutoff a ε c t = 1 := by
  have h : windowBump ε (t - (a l).2) = 1 := by
    rw [← (periodic_windowBump ε).int_mul j, mul_one]
    exact windowBump_eq_one hε hε' (by rwa [sub_add_eq_add_sub])
  rw [cutoff, Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl, h]), sub_zero]

lemma exists_of_cutoff_ne_zero (a : Fin k → T.Component × ℝ) {ε : ℝ} (hε : 0 < ε)
    {c : T.Component} {t : ℝ} (h : cutoff a ε c t ≠ 0) :
    ∃ l, (a l).1 = c ∧ ∃ j : ℤ, |t + j - (a l).2| < ε := by
  by_contra! hn
  refine h (sub_eq_zero.2 (Eq.symm (Finset.prod_eq_one fun l _ => ?_)))
  by_cases hl : (a l).1 = c
  · rw [if_pos hl, sub_eq_self]
    by_contra hb
    obtain ⟨r, j, hr, hj⟩ := exists_of_windowBump_ne_zero hε hb
    refine not_lt.2 (hn l hl (-j)) ?_
    rwa [Int.cast_neg, ← sub_eq_add_neg, sub_right_comm, hj, add_sub_cancel_right]
  · rw [if_neg hl]

namespace Motion

variable (H : T.Motion)

/-- The member at time `τ₀` changed into that at `q.1`, fully near the parameters in `a` and by
the share `q.2` elsewhere. -/
def blend (τ₀ : ℝ) (a : Fin k → T.Component × ℝ) (ε : ℝ) (q : ℝ × ℝ) (c : T.Component) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  H.curve c (τ₀, t) +
    (q.2 + (1 - q.2) * cutoff a ε c t) • (H.curve c (q.1, t) - H.curve c (τ₀, t))

lemma contDiff_blend (τ₀ : ℝ) (a : Fin k → T.Component × ℝ) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 4) (c : T.Component) :
    ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => H.blend τ₀ a ε p.1 c p.2 := by
  have h₀ : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => H.curve c (τ₀, p.2) :=
    (H.contDiff c).comp (contDiff_const.prodMk contDiff_snd)
  have hs : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => p.1.2 := contDiff_snd.comp contDiff_fst
  exact h₀.add ((hs.add ((contDiff_const.sub hs).mul
    ((contDiff_cutoff a hε hε' c).comp contDiff_snd))).smul
      (((H.contDiff c).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).sub h₀))

@[simp] lemma blend_self (τ₀ : ℝ) (a : Fin k → T.Component × ℝ) (ε s : ℝ) (c : T.Component)
    (t : ℝ) : H.blend τ₀ a ε (τ₀, s) c t = H.curve c (τ₀, t) := by
  simp [blend]

@[simp] lemma blend_one (τ₀ : ℝ) (a : Fin k → T.Component × ℝ) (ε τ : ℝ) (c : T.Component)
    (t : ℝ) : H.blend τ₀ a ε (τ, 1) c t = H.curve c (τ, t) := by
  simp [blend]

lemma blend_eq_curve (τ₀ : ℝ) (a : Fin k → T.Component × ℝ) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 4) {c : T.Component} {l : Fin k} (hl : (a l).1 = c) {j : ℤ} {t : ℝ}
    (ht : |t + j - (a l).2| ≤ ε / 2) (q : ℝ × ℝ) :
    H.blend τ₀ a ε q c t = H.curve c (q.1, t) := by
  simp [blend, cutoff_eq_one a hε hε' hl ht]

/-- The crossings of the branches in windows at time `τ`, as pairs of parameters. -/
def windowCrossings (τ : ℝ) (a : Fin k → T.Component × ℝ) (w : ℝ) (i j : Fin k) : Set (ℝ × ℝ) :=
  {p | |p.1 - (a i).2| ≤ w ∧ |p.2 - (a j).2| ≤ w ∧
    H.plane (a i).1 (τ, p.1) = H.plane (a j).1 (τ, p.2) ∧ (i = j → p.1 < p.2)}

/-- Windows of half width `w` round an event, in which the branches meet at the event only and
leave it with increasing distance. -/
structure IsWindowAt (τ₀ : ℝ) (a : Fin k → T.Component × ℝ) (w : ℝ) : Prop where
  event : H.IsEventAt τ₀ a
  pos : 0 < w
  lt : w < 1 / 8
  arc : ∀ l i, (a l).1 = .inl i → w < (a l).2 ∧ (a l).2 + w < 1
  separated : ∀ l l' x y, |x - (a l).2| ≤ w → |y - (a l').2| ≤ w →
    H.plane (a l).1 (τ₀, x) = H.plane (a l').1 (τ₀, y) →
    (l = l' ∧ x = y) ∨ (x = (a l).2 ∧ y = (a l').2)
  away : ∀ l r, |r| ≤ w → r ≠ 0 → 0 < r * radialRate (H.plane (a l).1 (τ₀, (a l).2))
    (H.plane (a l).1 (τ₀, (a l).2 + r)) (partialParam (H.plane (a l).1) (τ₀, (a l).2 + r))

variable {H}

/-- An event at which branches meet only at the centre and leave it has small windows. -/
theorem IsEventAt.exists_isWindowAt {τ₀ : ℝ} {a : Fin k → T.Component × ℝ}
    (h : H.IsEventAt τ₀ a)
    (hsep : ∀ l l', ∀ᶠ p : ℝ × ℝ in 𝓝 ((a l).2, (a l').2),
      H.plane (a l).1 (τ₀, p.1) = H.plane (a l').1 (τ₀, p.2) →
        (l = l' ∧ p.1 = p.2) ∨ (p.1 = (a l).2 ∧ p.2 = (a l').2))
    (haway : ∀ l, ∀ᶠ r in 𝓝 (0 : ℝ), r ≠ 0 → 0 < r * radialRate (H.plane (a l).1 (τ₀, (a l).2))
      (H.plane (a l).1 (τ₀, (a l).2 + r)) (partialParam (H.plane (a l).1) (τ₀, (a l).2 + r)))
    {ε : ℝ} (hε : 0 < ε) : ∃ w, w ≤ ε ∧ H.IsWindowAt τ₀ a w := by
  have hev : ∀ᶠ w in 𝓝[>] (0 : ℝ), w < ε ∧ w < 1 / 8 ∧
      (∀ l i, (a l).1 = .inl i → w < (a l).2 ∧ (a l).2 + w < 1) ∧
      (∀ l l' x y, |x - (a l).2| ≤ w → |y - (a l').2| ≤ w →
        H.plane (a l).1 (τ₀, x) = H.plane (a l').1 (τ₀, y) →
        (l = l' ∧ x = y) ∨ (x = (a l).2 ∧ y = (a l').2)) ∧
      ∀ l r, |r| ≤ w → r ≠ 0 → 0 < r * radialRate (H.plane (a l).1 (τ₀, (a l).2))
        (H.plane (a l).1 (τ₀, (a l).2 + r))
        (partialParam (H.plane (a l).1) (τ₀, (a l).2 + r)) := by
    refine (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hε)).and
      ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by norm_num))).and
      ((eventually_all.2 fun l => eventually_all.2 fun i => ?_).and
      ((eventually_all.2 fun l => eventually_all.2 fun l' => ?_).and
      (eventually_all.2 fun l => ?_))))
    · by_cases hi : (a l).1 = .inl i
      · obtain ⟨h₀, h₁⟩ := h.arc_mem l i hi
        filter_upwards [Ioo_mem_nhdsGT (lt_min h₀ (sub_pos.2 h₁))] with w hw _
        obtain ⟨w₁, w₂⟩ := lt_min_iff.1 hw.2
        exact ⟨w₁, by linarith⟩
      · exact Eventually.of_forall fun _ h => absurd h hi
    · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hsep l l')
      filter_upwards [Ioo_mem_nhdsGT hδ] with w hw x y hx hy
      refine hball (y := (x, y)) ?_
      rw [Prod.dist_eq]
      exact max_lt (lt_of_le_of_lt hx hw.2) (lt_of_le_of_lt hy hw.2)
    · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (haway l)
      filter_upwards [Ioo_mem_nhdsGT hδ] with w hw r hr
      exact hball (by simpa using lt_of_le_of_lt hr hw.2)
  obtain ⟨w, ⟨h₁, h₂, h₃, h₄, h₅⟩, hw⟩ :=
    (hev.and (eventually_mem_nhdsWithin : ∀ᶠ w in 𝓝[>] (0 : ℝ), w ∈ Ioi 0)).exists
  exact ⟨w, h₁.le, h, hw, h₂, h₃, h₄, h₅⟩

namespace IsWindowAt

variable {τ₀ : ℝ} {a : Fin k → T.Component × ℝ} {w : ℝ} (h : H.IsWindowAt τ₀ a w)

include h

lemma mem_Icc : τ₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self h.event.time_mem

lemma admits : T.Admits fun c t => H.curve c (τ₀, t) := H.admits τ₀ h.mem_Icc

lemma mem_paramSet (l : Fin k) {x : ℝ} (hx : |x - (a l).2| ≤ w) :
    x ∈ T.paramSet (a l).1 := by
  cases hc : (a l).1 with
  | inl i =>
    have := h.arc l i hc
    rw [abs_le] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  | inr i => exact mem_univ x

/-- A translate of a parameter in a window is a period. -/
lemma isPeriod {c : T.Component} {l : Fin k} (hl : (a l).1 = c) {t : ℝ}
    (ht : t ∈ T.paramSet c) {j : ℤ} (hj : |t + j - (a l).2| ≤ w) : T.IsPeriod c j := by
  rcases c with i | i
  · obtain ⟨h₀, h₁⟩ := h.arc l i hl
    rw [abs_le] at hj
    have a₁ : (-1 : ℝ) < j := by linarith [hj.1, ht.2]
    have a₂ : (j : ℝ) < 1 := by linarith [hj.2, ht.1]
    norm_cast at a₁ a₂
    show j = 0
    omega
  · trivial

/-- Windows of distinct branches have no common point, and a window none with its translates. -/
lemma eq_of_translate {l l' : Fin k} (hc : (a l).1 = (a l').1) {x : ℝ} {j : ℤ}
    (hj : T.IsPeriod (a l).1 j) (hx : |x - (a l).2| ≤ w) (hy : |x + j - (a l').2| ≤ w) :
    l = l' ∧ j = 0 := by
  have e : H.curve (a l).1 (τ₀, x + j) = H.curve (a l).1 (τ₀, x) := h.admits.add_period hj x
  rcases h.separated l l' x (x + j) hx hy (by
    show frontProjection _ = frontProjection _
    rw [← hc, e]) with ⟨hll, he⟩ | ⟨e₁, e₂⟩
  · exact ⟨hll, by exact_mod_cast (show (j : ℝ) = 0 by linarith)⟩
  · have hll : l = l' := h.event.injective l l' (by rw [← e₁, ← e₂, ← hc, e])
    subst hll
    exact ⟨rfl, by exact_mod_cast (show (j : ℝ) = 0 by linarith)⟩

/-- A parameter of a window has a translate in the unit interval. -/
lemma exists_translate (l : Fin k) {x : ℝ} (hx : |x - (a l).2| ≤ w) :
    ∃ j, T.IsPeriod (a l).1 j ∧ x + (j : ℤ) ∈ Icc (0 : ℝ) 1 := by
  have := h.mem_paramSet l hx
  revert this
  cases (a l).1 with
  | inl i => exact fun hm => ⟨0, isPeriod_zero, by simpa [paramSet] using hm⟩
  | inr i =>
    intro _
    refine ⟨-⌊x⌋, trivial, ?_⟩
    rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
    exact ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

/-- Off the centres the branches in the windows are immersed at the time of the event. -/
lemma partialParam_ne (l : Fin k) {x : ℝ} (hx : |x - (a l).2| ≤ w) (hne : x ≠ (a l).2) :
    partialParam (H.plane (a l).1) (τ₀, x) ≠ 0 := by
  intro h0
  obtain ⟨j, hj, hjI⟩ := h.exists_translate l hx
  obtain ⟨-, l', he⟩ : x + (j : ℤ) ∈ H.eventSet τ₀ a (a l).1 := by
    by_contra hn
    refine h.event.genericOff.immersed _ _ hjI hn ?_
    rw [← deriv_comp_add_const]
    simp only [h.admits.add_period hj]
    rwa [← H.partialParam_plane]
  rw [h.admits.add_period hj x] at he
  rcases h.separated l l x (a l).2 hx (by simp [h.pos.le])
    ((congrArg frontProjection he).trans (h.event.meets l' l)) with ⟨-, e⟩ | ⟨e, -⟩ <;>
    exact hne e

/-- The parameters of the points of the event lie in the cores. -/
lemma eventSet_subset_cores {ε : ℝ} (hε : 0 < ε) (c : T.Component) :
    H.eventSet τ₀ a c ⊆ cores a ε c := by
  rintro t ⟨ht, l, he⟩
  obtain ⟨rfl, j, hj, hjt⟩ := h.admits.eq_imp c (a l).1 t ht (a l).2 (h.event.mem l) he
  exact ⟨l, rfl, j, hj, by simp [hjt, hε]⟩

/-- Near the time of the event the blended curves are admitted and generic off the cores. -/
theorem eventually_blend {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    ∀ᶠ τ in 𝓝 τ₀, τ ∈ Icc (0 : ℝ) 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      T.Admits (H.blend τ₀ a ε (τ, s)) ∧
        T.IsGenericOff (H.blend τ₀ a ε (τ, s)) (cores a (ε / 2)) := by
  refine ((isOpen_Ioo.eventually_mem h.event.time_mem).mono fun _ => (Ioo_subset_Icc_self ·)).and
    (eventually_forall_of_prod_nhdsWithin isCompact_Icc fun s _ => ?_)
  have hle : 𝓝 τ₀ ×ˢ 𝓝[Icc (0 : ℝ) 1] s ≤ 𝓝 (τ₀, s) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mono le_rfl nhdsWithin_le_nhds
  have hl := (tendsToCurves_nhds (T := T) (f := H.blend τ₀ a ε)
    (fun c => H.contDiff_blend τ₀ a hε hε' c) (τ₀, s)).mono hle
  rw [show H.blend τ₀ a ε (τ₀, s) = fun c t => H.curve c (τ₀, t) from
    funext₂ fun c t => H.blend_self τ₀ a ε s c t] at hl
  have hI : ∀ᶠ z : ℝ × ℝ in 𝓝 τ₀ ×ˢ 𝓝[Icc (0 : ℝ) 1] s, z.1 ∈ Icc (0 : ℝ) 1 :=
    tendsto_fst.eventually (Icc_mem_nhds h.event.time_mem.1 h.event.time_mem.2)
  have hsm : ∀ (z : ℝ × ℝ) (c : T.Component), ContDiff ℝ ∞ (H.blend τ₀ a ε z c) := fun z c =>
    (H.contDiff_blend τ₀ a hε hε' c).comp (contDiff_const.prodMk contDiff_id)
  have hper : ∀ᶠ z in 𝓝 τ₀ ×ˢ 𝓝[Icc (0 : ℝ) 1] s,
      ∀ i, Periodic (H.blend τ₀ a ε z (.inr i)) 1 := hI.mono fun z hz i t => by
    have e₁ : H.curve (.inr i) (z.1, t + 1) = H.curve (.inr i) (z.1, t) :=
      (H.admits z.1 hz).periodic i t
    have e₂ : H.curve (.inr i) (τ₀, t + 1) = H.curve (.inr i) (τ₀, t) := h.admits.periodic i t
    simp [blend, e₁, e₂, periodic_cutoff a ε _ t]
  have hd : ∀ᶠ z in 𝓝 τ₀ ×ˢ 𝓝[Icc (0 : ℝ) 1] s, ∀ c, Differentiable ℝ (H.blend τ₀ a ε z c) :=
    Eventually.of_forall fun z c => (hsm z c).differentiable (by simp)
  have key := (hl.eventually_admits h.admits hd hper (Eventually.of_forall hsm)
    (hI.mono fun z hz i b => ?_) (hI.mono fun z hz i b => ?_)).and
    (hl.eventually_isGenericOff h.admits hd hper (isOpen_cores a (ε / 2))
      (h.event.genericOff.mono (h.eventSet_subset_cores (half_pos hε))))
  · exact key
  · have e₁ : H.curve (.inl i) (z.1, ((b : ℕ) : ℝ)) = tangleBoundaryPoint (T.endpoint (i, b)) :=
      (H.admits z.1 hz).arc_endpoint i b
    have e₂ : H.curve (.inl i) (τ₀, ((b : ℕ) : ℝ)) = tangleBoundaryPoint (T.endpoint (i, b)) :=
      h.admits.arc_endpoint i b
    simp [blend, e₁, e₂]
  · obtain ⟨ε₁, hε₁, h₁⟩ := (H.admits z.1 hz).vertical i b
    obtain ⟨ε₂, hε₂, h₂⟩ := h.admits.vertical i b
    have e₁ : H.curve (.inl i) (z.1, ((b : ℕ) : ℝ)) = tangleBoundaryPoint (T.endpoint (i, b)) :=
      (H.admits z.1 hz).arc_endpoint i b
    have e₂ : H.curve (.inl i) (τ₀, ((b : ℕ) : ℝ)) = tangleBoundaryPoint (T.endpoint (i, b)) :=
      h.admits.arc_endpoint i b
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht htb => ?_⟩
    obtain ⟨b₁, b₂⟩ := lt_min_iff.1 htb
    obtain ⟨x₁, y₁⟩ := h₁ t ht b₁
    obtain ⟨x₂, y₂⟩ := h₂ t ht b₂
    rw [e₁] at x₁ y₁
    rw [e₂] at x₂ y₂
    simp [blend, e₁, e₂, x₁, y₁, x₂, y₂]

/-- Near the time of the event the branches in the windows meet near the centres only. -/
theorem eventually_near {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ τ in 𝓝 τ₀, ∀ s ∈ Icc (0 : ℝ) 1, ∀ l l' x y, |x - (a l).2| ≤ w → |y - (a l').2| ≤ w →
      frontProjection (H.blend τ₀ a ε (τ, s) (a l).1 x) =
        frontProjection (H.blend τ₀ a ε (τ, s) (a l').1 y) →
      (l = l' ∧ x = y) ∨ (|x - (a l).2| < η ∧ |y - (a l').2| < η) := by
  have hmain : ∀ l l', ∀ᶠ τ in 𝓝 τ₀,
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (Icc ((a l).2 - w) ((a l).2 + w) ×ˢ
        Icc ((a l').2 - w) ((a l').2 + w)),
      frontProjection (H.blend τ₀ a ε (τ, p.1) (a l).1 p.2.1) =
        frontProjection (H.blend τ₀ a ε (τ, p.1) (a l').1 p.2.2) →
      (l = l' ∧ p.2.1 = p.2.2) ∨ (|p.2.1 - (a l).2| < η ∧ |p.2.2 - (a l').2| < η) := by
    intro l l'
    refine eventually_forall_of_prod_nhdsWithin
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) ?_
    rintro ⟨s, x, y⟩ ⟨-, hx, hy⟩
    replace hx : |x - (a l).2| ≤ w := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    replace hy : |y - (a l').2| ≤ w := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    refine Eventually.filter_mono (show _ ≤ 𝓝 (τ₀, s, x, y) by
      rw [nhds_prod_eq]; exact Filter.prod_mono le_rfl nhdsWithin_le_nhds) ?_
    by_cases hin : |x - (a l).2| < η ∧ |y - (a l').2| < η
    · have h₁ : Continuous fun p : ℝ × ℝ × ℝ × ℝ => |p.2.2.1 - (a l).2| := by fun_prop
      have h₂ : Continuous fun p : ℝ × ℝ × ℝ × ℝ => |p.2.2.2 - (a l').2| := by fun_prop
      filter_upwards [h₁.continuousAt.eventually (gt_mem_nhds hin.1),
        h₂.continuousAt.eventually (gt_mem_nhds hin.2)] with p p₁ p₂ _
      exact Or.inr ⟨p₁, p₂⟩
    have hf : ∀ c, Continuous fun q : (ℝ × ℝ) × ℝ =>
        frontProjection (H.blend τ₀ a ε q.1 c q.2) := fun c =>
      frontProjection.continuous.comp (H.contDiff_blend τ₀ a hε hε' c).continuous
    by_cases hm : H.plane (a l).1 (τ₀, x) = H.plane (a l').1 (τ₀, y)
    swap
    · have hc : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
          frontProjection (H.blend τ₀ a ε (p.1, p.2.1) (a l).1 p.2.2.1) -
            frontProjection (H.blend τ₀ a ε (p.1, p.2.1) (a l').1 p.2.2.2) :=
        ((hf _).comp (f := fun p : ℝ × ℝ × ℝ × ℝ => ((p.1, p.2.1), p.2.2.1)) (by fun_prop)).sub
          ((hf _).comp (f := fun p : ℝ × ℝ × ℝ × ℝ => ((p.1, p.2.1), p.2.2.2)) (by fun_prop))
      have h0 : frontProjection (H.blend τ₀ a ε (τ₀, s) (a l).1 x) -
          frontProjection (H.blend τ₀ a ε (τ₀, s) (a l').1 y) ≠ 0 := by
        simpa [sub_eq_zero, plane] using hm
      filter_upwards [(hc.continuousAt (x := (τ₀, s, x, y))).eventually_ne h0] with p hp he
      exact absurd (sub_eq_zero.2 he) hp
    rcases h.separated l l' x y hx hy hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    swap
    · exact absurd (by simp [hη]) hin
    have hne : x ≠ (a l).2 := fun e => hin (by simp [e, hη])
    -- near an immersed parameter the blended curve is injective
    have hlim : Tendsto (fun p : (ℝ × ℝ) × ℝ =>
        deriv (fun u => frontProjection (H.blend τ₀ a ε p.1 (a l).1 u)) p.2)
        (𝓝 (τ₀, s) ×ˢ 𝓝[univ] x) (𝓝 (partialParam (H.plane (a l).1) (τ₀, x))) := by
      rw [nhdsWithin_univ, ← nhds_prod_eq, H.partialParam_plane]
      have hd : ∀ p : (ℝ × ℝ) × ℝ,
          deriv (fun u => frontProjection (H.blend τ₀ a ε p.1 (a l).1 u)) p.2 =
            frontProjection (deriv (H.blend τ₀ a ε p.1 (a l).1) p.2) := fun p =>
        (frontProjection.hasFDerivAt.comp_hasDerivAt p.2
          ((((H.contDiff_blend τ₀ a hε hε' (a l).1).comp (contDiff_const.prodMk contDiff_id)
            ).differentiable (by simp) p.2).hasDerivAt)).deriv
      simp only [hd]
      convert ((frontProjection.continuous.comp (continuous_prodMk_deriv
        (H.contDiff_blend τ₀ a hε hε' (a l).1)).snd).tendsto ((τ₀, s), x)) using 2
      · rfl
      show _ = frontProjection (deriv (H.blend τ₀ a ε (τ₀, s) (a l).1) x)
      rw [show H.blend τ₀ a ε (τ₀, s) (a l).1 = fun u => H.curve (a l).1 (τ₀, u) from
        funext fun u => H.blend_self τ₀ a ε s _ u]
    have hinj := eventually_injective_near
      (f := fun q u => frontProjection (H.blend τ₀ a ε q (a l).1 u)) ordConnected_univ
      (Eventually.of_forall fun q => frontProjection.differentiable.comp
        (((H.contDiff_blend τ₀ a hε hε' (a l).1).comp (contDiff_const.prodMk contDiff_id)
          ).differentiable (by simp))) hlim (h.partialParam_ne l hx hne)
    simp only [nhdsWithin_univ, ← nhds_prod_eq] at hinj
    have hmap : Tendsto (fun p : ℝ × ℝ × ℝ × ℝ => ((p.1, p.2.1), p.2.2.1, p.2.2.2))
        (𝓝 (τ₀, s, x, x)) (𝓝 ((τ₀, s), x, x)) :=
      (Continuous.tendsto' (by fun_prop) _ _ rfl)
    exact (hmap.eventually hinj).mono fun p hp he => Or.inl ⟨rfl, hp he⟩
  filter_upwards [eventually_all.2 fun l => eventually_all.2 fun l' => hmain l l'] with
    τ hτ s hs l l' x y hx hy
  rw [abs_le] at hx hy
  exact hτ l l' (s, x, y) ⟨hs, ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    by linarith [hy.1], by linarith [hy.2]⟩

/-- Near the time of the event a member is generic if it is generic in the windows. -/
theorem eventually_isGeneric :
    ∀ᶠ τ in 𝓝 τ₀, ∀ hτ : τ ∈ Icc (0 : ℝ) 1,
      (∀ l x, |x - (a l).2| ≤ w → partialParam (H.plane (a l).1) (τ, x) ≠ 0) →
      (∀ l l' x y, |x - (a l).2| ≤ w → |y - (a l').2| ≤ w →
        H.plane (a l).1 (τ, x) = H.plane (a l').1 (τ, y) → ¬ (l = l' ∧ x = y) →
        planeCross (partialParam (H.plane (a l).1) (τ, x))
          (partialParam (H.plane (a l').1) (τ, y)) ≠ 0) →
      (∀ p q r : Fin k × ℝ, |p.2 - (a p.1).2| ≤ w → |q.2 - (a q.1).2| ≤ w →
        |r.2 - (a r.1).2| ≤ w →
        H.plane (a p.1).1 (τ, p.2) = H.plane (a q.1).1 (τ, q.2) →
        H.plane (a p.1).1 (τ, p.2) = H.plane (a r.1).1 (τ, r.2) → p = q ∨ p = r ∨ q = r) →
      (H.member hτ).IsGeneric := by
  have hw4 : w ≤ 1 / 4 := by linarith [h.lt]
  filter_upwards [h.eventually_blend h.pos hw4] with τ hev hτ h₁ h₂ h₃
  obtain ⟨-, hoff⟩ := hev.2 1 ⟨zero_le_one, le_rfl⟩
  rw [show H.blend τ₀ a w (τ, 1) = fun c t => H.curve c (τ, t) from
    funext₂ fun c t => H.blend_one τ₀ a w τ c t] at hoff
  have hA := H.admits τ hτ
  -- a parameter in a core, moved into its window
  have hrep : ∀ c t, t ∈ cores a (w / 2) c → ∃ l x, (a l).1 = c ∧ |x - (a l).2| ≤ w ∧
      H.curve c (τ, t) = H.curve (a l).1 (τ, x) ∧
      frontProjection (deriv (fun u => H.curve c (τ, u)) t) =
        partialParam (H.plane (a l).1) (τ, x) := by
    rintro c t ⟨l, rfl, j, hj, hlt⟩
    refine ⟨l, t + j, rfl, by linarith [h.pos], (hA.add_period hj t).symm, ?_⟩
    rw [H.partialParam_plane, ← deriv_comp_add_const]
    simp only [hA.add_period hj]
  rw [H.isGeneric_member_iff]
  refine ⟨fun c t ht _ => ?_, fun p q hp hq _ hm hne => ?_, fun p q r hp hq hr _ e₁ e₂ => ?_⟩
  · by_cases hc : t ∈ cores a (w / 2) c
    · obtain ⟨l, x, rfl, hx, -, hv⟩ := hrep c t hc
      rw [hv]
      exact h₁ l x hx
    · exact hoff.immersed c t ht hc
  · by_cases hc : p.2 ∈ cores a (w / 2) p.1 ∧ q.2 ∈ cores a (w / 2) q.1
    · obtain ⟨l, x, -, hx, px, vx⟩ := hrep _ _ hc.1
      obtain ⟨l', y, -, hy, py, vy⟩ := hrep _ _ hc.2
      rw [vx, vy]
      simp only [px, py] at hm hne
      exact h₂ l l' x y hx hy hm fun e => hne (by obtain ⟨rfl, rfl⟩ := e; rfl)
    · exact hoff.transverse p q hp hq hc hm hne
  · by_cases hc : p.2 ∈ cores a (w / 2) p.1 ∧ q.2 ∈ cores a (w / 2) q.1 ∧
        r.2 ∈ cores a (w / 2) r.1
    · obtain ⟨l, x, -, hx, px, -⟩ := hrep _ _ hc.1
      obtain ⟨l', y, -, hy, py, -⟩ := hrep _ _ hc.2.1
      obtain ⟨l'', z, -, hz, pz, -⟩ := hrep _ _ hc.2.2
      simp only [px, py, pz] at e₁ e₂ ⊢
      rcases h₃ (l, x) (l', y) (l'', z) hx hy hz e₁ e₂ with e | e | e <;>
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    · exact hoff.double p q r hp hq hr hc e₁ e₂

/-- A small disc cuts the branches of the event out of its member. -/
theorem exists_disc :
    ∃ (r : ℝ) (L U : Fin k → ℝ), 0 < r ∧
      (∀ l, (a l).2 - w < L l ∧ L l < (a l).2 ∧ (a l).2 < U l ∧ U l < (a l).2 + w) ∧
      (∀ l, 0 < (H.plane (a l).1 (τ₀, (a l).2)).2 - r ∧
        (H.plane (a l).1 (τ₀, (a l).2)).2 + r < 1) ∧
      (∀ l, sqDist (H.plane (a l).1 (τ₀, (a l).2)) (H.plane (a l).1 (τ₀, L l)) = r ^ 2 ∧
        sqDist (H.plane (a l).1 (τ₀, (a l).2)) (H.plane (a l).1 (τ₀, U l)) = r ^ 2 ∧
        ∀ x ∈ Ioo (L l) (U l),
          sqDist (H.plane (a l).1 (τ₀, (a l).2)) (H.plane (a l).1 (τ₀, x)) < r ^ 2) ∧
      ∀ l₀ c, ∀ t ∈ Icc (0 : ℝ) 1,
        sqDist (H.plane (a l₀).1 (τ₀, (a l₀).2)) (H.plane c (τ₀, t)) ≤ r ^ 2 →
          ∃ l, (a l).1 = c ∧ ∃ j : ℤ, T.IsPeriod c j ∧ t + j ∈ Icc (L l) (U l) := by
  let f : Fin k → ℝ → ℝ := fun l x =>
    sqDist (H.plane (a l).1 (τ₀, (a l).2)) (H.plane (a l).1 (τ₀, x))
  have hf : ∀ l x, HasDerivAt (f l) (2 * radialRate (H.plane (a l).1 (τ₀, (a l).2))
      (H.plane (a l).1 (τ₀, x)) (partialParam (H.plane (a l).1) (τ₀, x))) x := fun l x =>
    hasDerivAt_sqDist (hasDerivAt_param ((H.contDiff_plane _).differentiable (by simp) _))
  have hfc : ∀ l, Continuous (f l) := fun l =>
    continuous_iff_continuousAt.2 fun x => (hf l x).continuousAt
  have hinc : ∀ l, StrictMonoOn (f l) (Icc (a l).2 ((a l).2 + w)) := fun l => by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hfc l).continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    have h := h.away l (t - (a l).2) (abs_le.2 ⟨by linarith [ht.1, h.pos], by linarith [ht.2, h.pos]⟩)
      (sub_pos.2 ht.1).ne'
    rw [add_sub_cancel] at h
    rw [(hf l t).deriv]
    linarith [pos_of_mul_pos_right h (sub_pos.2 ht.1).le]
  have hdec : ∀ l, StrictAntiOn (f l) (Icc ((a l).2 - w) (a l).2) := fun l => by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hfc l).continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    have h := h.away l (t - (a l).2) (abs_le.2 ⟨by linarith [ht.1, h.pos], by linarith [ht.2, h.pos]⟩)
      (sub_neg.2 ht.2).ne
    rw [add_sub_cancel] at h
    rw [(hf l t).deriv]
    nlinarith [sub_neg.2 ht.2]
  have hf0 : ∀ l, f l (a l).2 = 0 := fun l => by simp [f, sqDist]
  have hw := h.pos
  have hz : ∀ l, (H.plane (a l).1 (τ₀, (a l).2)).2 ∈ Ioo (0 : ℝ) 1 := fun l => by
    show H.curve (a l).1 (τ₀, (a l).2) 2 ∈ Ioo (0 : ℝ) 1
    cases hc : (a l).1 with
    | inl i => exact h.admits.arc_mem_slab i _ (h.event.arc_mem l i hc)
    | inr i => exact h.admits.circle_mem_slab i _
  -- the rest of the member keeps away from the point
  let K : T.Component → Set ℝ := fun c => Icc (0 : ℝ) 1 ∩ (cores a w c)ᶜ
  have hpos : ∀ l₀ c, ∀ t ∈ K c,
      0 < sqDist (H.plane (a l₀).1 (τ₀, (a l₀).2)) (H.plane c (τ₀, t)) := fun l₀ c t ht =>
    sqDist_pos fun he =>
      ht.2 (h.eventSet_subset_cores hw c (h.event.mem_eventSet l₀ c t ht.1 he))
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), (∀ l, r ^ 2 < f l ((a l).2 - w) ∧ r ^ 2 < f l ((a l).2 + w)) ∧
      (∀ l, 0 < (H.plane (a l).1 (τ₀, (a l).2)).2 - r ∧
        (H.plane (a l).1 (τ₀, (a l).2)).2 + r < 1) ∧
      ∀ l₀ c, ∀ t ∈ K c, r ^ 2 < sqDist (H.plane (a l₀).1 (τ₀, (a l₀).2)) (H.plane c (τ₀, t)) := by
    have ht : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_pow 2).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    refine (eventually_all.2 fun l => (ht.eventually (gt_mem_nhds ?_)).and
      (ht.eventually (gt_mem_nhds ?_))).and ((eventually_all.2 fun l => ?_).and
      (eventually_all.2 fun l₀ => eventually_all.2 fun c => ?_))
    · exact hf0 l ▸ hdec l ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    · exact hf0 l ▸ hinc l ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    · filter_upwards [Ioo_mem_nhdsGT (lt_min (hz l).1 (sub_pos.2 (hz l).2))] with r hr
      obtain ⟨r₁, r₂⟩ := lt_min_iff.1 hr.2
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨μ, hμ, hμK⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).inter_right
        (isOpen_cores a w c).isClosed_compl).exists_forall_le'
          (f := fun t => sqDist (H.plane (a l₀).1 (τ₀, (a l₀).2)) (H.plane c (τ₀, t)))
          (((continuous_sqDist _).comp
            ((H.contDiff_plane c).continuous.comp (by fun_prop))).continuousOn) (hpos l₀ c)
      filter_upwards [ht.eventually (gt_mem_nhds hμ)] with r hr t htK
      exact hr.trans_le (hμK t htK)
  obtain ⟨r, ⟨hrf, hrz, hrK⟩, hr⟩ :=
    (hev.and (eventually_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi 0)).exists
  have hr0 : (0 : ℝ) < r := hr
  have hr2 : 0 < r ^ 2 := pow_pos hr0 2
  have hL : ∀ l, ∃ x ∈ Ioo ((a l).2 - w) (a l).2, f l x = r ^ 2 := fun l =>
    intermediate_value_Ioo' (show (a l).2 - w ≤ (a l).2 by linarith) (hfc l).continuousOn
      ⟨(hf0 l).trans_lt hr2, (hrf l).1⟩
  have hU : ∀ l, ∃ x ∈ Ioo (a l).2 ((a l).2 + w), f l x = r ^ 2 := fun l =>
    intermediate_value_Ioo (show (a l).2 ≤ (a l).2 + w by linarith) (hfc l).continuousOn
      ⟨(hf0 l).trans_lt hr2, (hrf l).2⟩
  choose L hL hLf using hL
  choose U hU hUf using hU
  refine ⟨r, L, U, hr0, fun l => ⟨(hL l).1, (hL l).2, (hU l).1, (hU l).2⟩, hrz,
    fun l => ⟨hLf l, hUf l, fun x hx => ?_⟩, fun l₀ c t ht hd => ?_⟩
  · show f l x < r ^ 2
    rcases le_total x (a l).2 with h' | h'
    · exact hLf l ▸ hdec l ⟨(hL l).1.le, (hL l).2.le⟩ ⟨by linarith [(hL l).1, hx.1], h'⟩ hx.1
    · exact hUf l ▸ hinc l ⟨h', by linarith [(hU l).2, hx.2]⟩ ⟨(hU l).1.le, (hU l).2.le⟩ hx.2
  obtain ⟨l, hl, j, hj, hlt⟩ : t ∈ cores a w c := by
    by_contra hn
    exact hd.not_gt (hrK l₀ c t ⟨ht, hn⟩)
  subst hl
  refine ⟨l, rfl, j, hj, ?_⟩
  have hd' : f l (t + j) ≤ r ^ 2 := by
    have e : H.curve (a l).1 (τ₀, t + j) = H.curve (a l).1 (τ₀, t) := h.admits.add_period hj t
    show sqDist _ (frontProjection _) ≤ _
    rw [h.event.meets l l₀, e]
    exact hd
  rw [abs_lt] at hlt
  rcases le_total (t + j) (a l).2 with h' | h'
  · refine ⟨?_, h'.trans (hU l).1.le⟩
    exact ((hdec l).le_iff_ge ⟨by linarith [hlt.1], h'⟩ ⟨(hL l).1.le, (hL l).2.le⟩).1
      (hd'.trans_eq (hLf l).symm)
  · refine ⟨(hL l).2.le.trans h', ?_⟩
    exact ((hinc l).le_iff_le ⟨h', by linarith [hlt.2]⟩ ⟨(hU l).1.le, (hU l).2.le⟩).1
      (hd'.trans_eq (hUf l).symm)

end IsWindowAt

end Motion

end Canon.Tangle
