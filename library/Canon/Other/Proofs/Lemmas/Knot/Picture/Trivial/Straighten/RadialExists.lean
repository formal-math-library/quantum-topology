import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Motion
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.RadialShape

/-!
# Descending arcs are moved to a radial picture

Descending arcs over a disc are moved, all other points resting, to a radial picture with given
outer slots, in the order of their ends, and given inner slots whose pairing by the arcs does not
interlace: next to the rim the angle of each arc is blended into its outer slot, the radius into
one that has a single minimum, and at the minimum the angle turns from the inner slot of the first
end to that of the second, deeper for longer turns.

## Main results

* `Link.DescendingArcs.exists_radialShape`, `Link.DescendingArcs.exists_radialMotion`.
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Canon

private lemma eventually_forall_widen {P : ℝ → Prop} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ y ∈ Icc (a - 2 * η) (b + 2 * η), P y := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc (a := a) (b := b)).exists_cthickening_subset_open
    isOpen_interior (show Icc a b ⊆ interior {y | P y} from fun x hx =>
      mem_interior_iff_mem_nhds.2 (h x hx))
  filter_upwards [Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds (half_pos hδ)),
    self_mem_nhdsWithin] with η hη hη0 y hy
  have hη0 : (0 : ℝ) < η := hη0
  refine interior_subset (hsub (Metric.mem_cthickening_of_dist_le y (max a (min b y)) δ _
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩ ?_))
  rw [Real.dist_eq, abs_le]
  rcases le_total b y with hb | hb
  · rw [min_eq_left hb, max_eq_right hab]; constructor <;> linarith [hy.2]
  · rw [min_eq_right hb]
    rcases le_total a y with ha | ha
    · rw [max_eq_right ha]; constructor <;> linarith
    · rw [max_eq_left ha]; constructor <;> linarith [hy.1]

private lemma deriv_endsWeight_nonpos {a b η s : ℝ} (hη : 0 < η) (h : a + 2 * η < s) :
    deriv (endsWeight a b η) s ≤ 0 := by
  have he : endsWeight a b η =ᶠ[𝓝 s] fun x => smoothTransition ((b - x) / η - 1) := by
    filter_upwards [lt_mem_nhds h] with x hx
    rw [endsWeight, smoothTransition.one_of_one_le, one_mul]
    rw [le_sub_iff_add_le, le_div_iff₀ hη]; linarith
  rw [he.deriv_eq]
  have hS : DifferentiableAt ℝ smoothTransition ((b - s) / η - 1) :=
    (smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _
  have hd : HasDerivAt (fun x => smoothTransition ((b - x) / η - 1))
      (deriv smoothTransition ((b - s) / η - 1) * (-1 / η)) s :=
    HasDerivAt.comp (h₂ := smoothTransition) s hS.hasDerivAt
      ((((hasDerivAt_id' s).const_sub b).div_const η).sub_const 1)
  rw [hd.deriv]
  exact mul_nonpos_of_nonneg_of_nonpos smoothTransition.monotone.deriv_nonneg
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hη.le)

private lemma deriv_endsWeight_nonneg {a b η s : ℝ} (hη : 0 < η) (h : s < b - 2 * η) :
    0 ≤ deriv (endsWeight a b η) s := by
  have he : endsWeight a b η =ᶠ[𝓝 s] fun x => smoothTransition ((x - a) / η - 1) := by
    filter_upwards [gt_mem_nhds h] with x hx
    rw [endsWeight, mul_comm, smoothTransition.one_of_one_le, one_mul]
    rw [le_sub_iff_add_le, le_div_iff₀ hη]; linarith
  rw [he.deriv_eq]
  exact (smoothTransition.monotone.comp fun x y hxy => by gcongr).deriv_nonneg

/-- A convex combination of two points of an interval lies in it. -/
private lemma mix_mem {S : Set ℝ} (hS : Convex ℝ S) {x y w : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hw : w ∈ Icc (0 : ℝ) 1) : (1 - w) * x + w * y ∈ S := by
  simpa [smul_eq_mul] using hS hx hy (sub_nonneg.2 hw.2) hw.1 (sub_add_cancel 1 w)

/-- The derivative of a blend. -/
private lemma hasDerivAt_blend {T D w : ℝ → ℝ} {T' D' w' s : ℝ} (hT : HasDerivAt T T' s)
    (hD : HasDerivAt D D' s) (hw : HasDerivAt w w' s) :
    HasDerivAt (fun x => T x + w x * (D x - T x))
      ((1 - w s) * T' + w s * D' + w' * (D s - T s)) s :=
  (hT.add (hw.mul (hD.sub hT))).congr_deriv (by simp only [Pi.sub_apply]; ring)

/-- A radius squared with a single minimum `d` at the middle of an arc, that of the arc on the
windows next to its ends. -/
private lemma exists_radiusSq {D : ℝ → ℝ} (hDs : ContDiff ℝ ∞ D) {lo a b hi ρ η d : ℝ}
    (hla : lo < a) (hbh : b < hi) (hη : 0 < η) (hlen : 8 * η < b - a) (hd0 : 0 < d)
    (hd : d ≤ ρ ^ 2 / 8)
    (hlo : ∀ x ∈ Icc (lo - 2 * η) (a + 2 * η), ρ ^ 2 / 2 < D x ∧ deriv D x < 0)
    (hhi : ∀ x ∈ Icc (b - 2 * η) (hi + 2 * η), ρ ^ 2 / 2 < D x ∧ 0 < deriv D x)
    (hin : ∀ x ∈ Ioo a b, D x < ρ ^ 2) :
    ∃ (E : ℝ → ℝ) (K : ℝ), 0 < K ∧ ContDiff ℝ ∞ E ∧
      (∀ s, min (d + K * (s - (a + b) / 2) ^ 2) (ρ ^ 2 / 2) ≤ E s) ∧
      (∀ s, |s - (a + b) / 2| ≤ (b - a) / 4 → E s = d + K * (s - (a + b) / 2) ^ 2) ∧
      (∀ s ∈ Ioo a b, E s < ρ ^ 2) ∧ (∀ s ∈ Icc lo (a + η), E s = D s) ∧
      (∀ s ∈ Icc (b - η) hi, E s = D s) ∧ (∀ s ∈ Ico lo ((a + b) / 2), deriv E s < 0) ∧
      ∀ s ∈ Ioc ((a + b) / 2) hi, 0 < deriv E s := by
  set t := (a + b) / 2 with ht
  set K := (ρ ^ 2 / 2 - d) / ((b - a) / 2) ^ 2 with hK
  have hK0 : 0 < K := div_pos (by linarith) (pow_pos (by linarith) 2)
  set T := fun s : ℝ => d + K * (s - t) ^ 2 with hT
  have hTle : ∀ s ∈ Icc a b, T s ≤ ρ ^ 2 / 2 := fun s hs => by
    have h1 : (s - t) ^ 2 ≤ ((b - a) / 2) ^ 2 := sq_le_sq' (by linarith [hs.1]) (by linarith [hs.2])
    have e : K * ((b - a) / 2) ^ 2 = ρ ^ 2 / 2 - d := div_mul_cancel₀ _
      (pow_ne_zero 2 (div_ne_zero (sub_ne_zero.2 (by linarith)) two_ne_zero))
    linarith [mul_le_mul_of_nonneg_left h1 hK0.le]
  set vl := endsWeight (lo - 3 * η) (a + 3 * η) η with hvl
  set vr := endsWeight (b - 3 * η) (hi + 3 * η) η with hvr
  have hvl0 : ∀ s, s ≤ lo - 2 * η ∨ a + 2 * η ≤ s → vl s = 0 := fun s h =>
    endsWeight_eq_zero hη (by rcases h with h | h <;> [left; right] <;> linarith)
  have hvr0 : ∀ s, s ≤ b - 2 * η ∨ hi + 2 * η ≤ s → vr s = 0 := fun s h =>
    endsWeight_eq_zero hη (by rcases h with h | h <;> [left; right] <;> linarith)
  have hvl1 : ∀ s, lo - η ≤ s → s ≤ a + η → vl s = 1 := fun s h h' =>
    endsWeight_eq_one hη (by linarith) (by linarith)
  have hvr1 : ∀ s, b - η ≤ s → s ≤ hi + η → vr s = 1 := fun s h h' =>
    endsWeight_eq_one hη (by linarith) (by linarith)
  have hsum : ∀ s, vl s + vr s ∈ Icc (0 : ℝ) 1 := fun s => by
    rcases le_or_gt s t with h | h
    · rw [hvr0 s (.inl (by linarith)), add_zero]; exact endsWeight_mem _ _ _ _
    · rw [hvl0 s (.inr (by linarith)), zero_add]; exact endsWeight_mem _ _ _ _
  have hTd : ∀ s, HasDerivAt T (2 * K * (s - t)) s := fun s =>
    ((((hasDerivAt_id' s).sub_const t).pow 2).const_mul K |>.const_add d).congr_deriv
      (by simp; ring)
  have hwd : ∀ s, HasDerivAt (fun x => vl x + vr x) (deriv vl s + deriv vr s) s := fun s =>
    ((contDiff_endsWeight _ _ _).differentiable (by simp) s).hasDerivAt.add
      ((contDiff_endsWeight _ _ _).differentiable (by simp) s).hasDerivAt
  set E := fun s => T s + (vl s + vr s) * (D s - T s) with hE
  have hderiv : ∀ s, deriv E s = (1 - (vl s + vr s)) * (2 * K * (s - t)) +
      (vl s + vr s) * deriv D s + (deriv vl s + deriv vr s) * (D s - T s) := fun s =>
    (hasDerivAt_blend (hTd s) (hDs.differentiable (by simp) s).hasDerivAt (hwd s)).deriv
  have hflat : ∀ (f : ℝ → ℝ) (s k : ℝ), (∀ᶠ x in 𝓝 s, f x = k) → deriv f s = 0 :=
    fun f s k h => by rw [EventuallyEq.deriv_eq (f₁ := f) (f := fun _ => k) h, deriv_const]
  have hTs : ContDiff ℝ ∞ T := by rw [hT]; fun_prop
  refine ⟨E, K, hK0, hTs.add (((contDiff_endsWeight _ _ _).add (contDiff_endsWeight _ _ _)).mul
    (hDs.sub hTs)), fun s => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_,
    fun s hs => ?_, fun s hs => ?_⟩
  · by_cases hv : vl s + vr s = 0
    · simp [hE, hT, hv]
    · have hD : ρ ^ 2 / 2 < D s := by
        by_contra hD
        refine hv ?_
        rw [hvl0 s ?_, hvr0 s ?_, add_zero]
        · by_contra hc; rw [not_or, not_le, not_le] at hc
          exact hD (hhi s ⟨hc.1.le, hc.2.le⟩).1
        · by_contra hc; rw [not_or, not_le, not_le] at hc
          exact hD (hlo s ⟨hc.1.le, hc.2.le⟩).1
      have h1 := mix_mem (convex_Ici (min (T s) (ρ ^ 2 / 2))) (mem_Ici.2 (min_le_left _ _))
        (mem_Ici.2 ((min_le_right _ _).trans hD.le)) (hsum s)
      simp only [mem_Ici] at h1
      show min (T s) (ρ ^ 2 / 2) ≤ T s + (vl s + vr s) * (D s - T s)
      linarith
  · obtain ⟨h1, h2⟩ := abs_le.1 hs
    simp [hE, hT, hvl0 s (.inr (by linarith)), hvr0 s (.inl (by linarith))]
  · have h := mix_mem (convex_Iio (ρ ^ 2)) ((hTle s (Ioo_subset_Icc_self hs)).trans_lt
      (by linarith)) (hin s hs) (hsum s)
    simp only [mem_Iio] at h
    simp only [hE]; linarith
  · simp only [hE]; rw [hvl1 s (by linarith [hs.1]) hs.2, hvr0 s (.inl (by linarith [hs.2]))]; ring
  · simp only [hE]; rw [hvr1 s hs.1 (by linarith [hs.2]), hvl0 s (.inr (by linarith [hs.1]))]; ring
  · have hst : s < t := hs.2
    rw [hderiv, hvr0 s (.inl (by linarith)), hflat vr s 0 (by
      filter_upwards [gt_mem_nhds (show s < b - 2 * η by linarith)] with x hx
      exact hvr0 x (.inl hx.le)), add_zero, add_zero]
    have hT' : 2 * K * (s - t) < 0 := mul_neg_of_pos_of_neg (by linarith) (sub_neg.2 hst)
    rcases le_or_gt s (a + 2 * η) with hle | hgt
    · obtain ⟨hD, hsp⟩ := hlo s ⟨by linarith [hs.1], hle⟩
      have h1 : deriv vl s * (D s - T s) ≤ 0 := by
        rcases lt_or_ge s (a + η) with hl | hl
        · rw [hflat vl s 1 (by
            filter_upwards [lt_mem_nhds (show lo - η < s by linarith [hs.1]), gt_mem_nhds hl]
              with x hx hx'
            exact hvl1 x hx.le hx'.le), zero_mul]
        · exact mul_nonpos_of_nonpos_of_nonneg (deriv_endsWeight_nonpos hη (by linarith))
            (by linarith [hTle s ⟨by linarith, by linarith⟩])
      have hw : vl s ∈ Icc (0 : ℝ) 1 := endsWeight_mem _ _ _ _
      rcases hw.1.eq_or_lt with e | e
      · rw [← e]; linarith
      · linarith [mul_neg_of_pos_of_neg e hsp,
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hw.2) hT'.le]
    · rw [hvl0 s (.inr hgt.le), hflat vl s 0 (by
        filter_upwards [lt_mem_nhds hgt] with x hx; exact hvl0 x (.inr hx.le))]
      linarith
  · have hst : t < s := hs.1
    rw [hderiv, hvl0 s (.inr (by linarith)), hflat vl s 0 (by
      filter_upwards [lt_mem_nhds (show a + 2 * η < s by linarith)] with x hx
      exact hvl0 x (.inr hx.le)), zero_add, zero_add]
    have hT' : 0 < 2 * K * (s - t) := mul_pos (by linarith) (sub_pos.2 hst)
    rcases le_or_gt (b - 2 * η) s with hle | hgt
    · obtain ⟨hD, hsp⟩ := hhi s ⟨hle, by linarith [hs.2]⟩
      have h1 : 0 ≤ deriv vr s * (D s - T s) := by
        rcases lt_or_ge (b - η) s with hl | hl
        · rw [hflat vr s 1 (by
            filter_upwards [gt_mem_nhds (show s < hi + η by linarith [hs.2]), lt_mem_nhds hl]
              with x hx hx'
            exact hvr1 x hx'.le hx.le), zero_mul]
        · exact mul_nonneg (deriv_endsWeight_nonneg hη (by linarith))
            (by linarith [hTle s ⟨by linarith, by linarith⟩])
      have hw : vr s ∈ Icc (0 : ℝ) 1 := endsWeight_mem _ _ _ _
      rcases hw.1.eq_or_lt with e | e
      · rw [← e]; linarith
      · linarith [mul_pos e hsp, mul_nonneg (sub_nonneg.2 hw.2) hT'.le]
    · rw [hvr0 s (.inl hgt.le), hflat vr s 0 (by
        filter_upwards [gt_mem_nhds hgt] with x hx; exact hvr0 x (.inl hx.le))]
      linarith

variable {f : ℝ → ℝ} {v : ℝ → ℝ} {l h y α : ℝ}

/-- A value blended into a function on a window where the function is smooth is smooth. -/
private lemma contDiff_windowBlend (hv : ContDiff ℝ ∞ v) (hv0 : ∀ x, x ∉ Icc l h → v x = 0)
    (hf : ∀ x ∈ Icc l h, ContDiffAt ℝ ∞ f x) :
    ContDiff ℝ ∞ fun x => y + v x * (f x - y) := by
  refine contDiff_const.add (contDiff_iff_contDiffAt.2 fun s => ?_)
  by_cases hs : s ∈ Icc l h
  · exact hv.contDiffAt.mul ((hf s hs).sub contDiffAt_const)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hs] with x hx
    rw [hv0 x hx, zero_mul]

/-- The blend stays where the value and the function are. -/
private lemma windowBlend_mem {S : Set ℝ} (hS : Convex ℝ S) (hv : ∀ x, v x ∈ Icc (0 : ℝ) 1)
    (hv0 : ∀ x, x ∉ Icc l h → v x = 0) (hf : ∀ x ∈ Icc l h, f x ∈ S) (hy : y ∈ S) (s : ℝ) :
    y + v s * (f s - y) ∈ S := by
  by_cases hs : s ∈ Icc l h
  · convert mix_mem hS hy (hf s hs) (hv s) using 1; ring
  · rw [hv0 s hs, zero_mul, add_zero]; exact hy

namespace Link.DescendingArcs

variable {L : Link} {c : ℝ × ℝ} {r : ℝ} {m : ℕ} (A : L.DescendingArcs c r m)

/-- The inner slots of the arcs do not interlace: one slot of an arc lies within the span of
another exactly if both do. -/
def IsUnlinked (φ : Fin m × Bool → ℝ) : Prop :=
  ∀ j j', j ≠ j' → (φ (j', false) ∈ uIcc (φ (j, false)) (φ (j, true)) ↔
    φ (j', true) ∈ uIcc (φ (j, false)) (φ (j, true)))

variable {φ ψ : Fin m × Bool → ℝ} {α : ℝ}

/-- An arc with a slot within the span of another has a shorter span. -/
private lemma IsUnlinked.span_lt (h : IsUnlinked φ) (hφ : Function.Injective φ) {j : Fin m}
    {e : Fin m × Bool} (hj : j ≠ e.1) (hm : φ e ∈ uIcc (φ (j, false)) (φ (j, true))) :
    |φ (e.1, true) - φ (e.1, false)| < |φ (j, true) - φ (j, false)| := by
  have key : ∀ b : Bool, φ (e.1, b) ∈ uIcc (φ (j, false)) (φ (j, true)) := fun b => by
    obtain ⟨j', b'⟩ := e
    cases b <;> cases b'
    exacts [hm, (h j j' hj).2 hm, (h j j' hj).1 hm, hm]
  have strict : ∀ b : Bool, min (φ (j, false)) (φ (j, true)) < φ (e.1, b) ∧
      φ (e.1, b) < max (φ (j, false)) (φ (j, true)) := fun b => by
    have n1 := hφ.ne (show ((e.1, b) : Fin m × Bool) ≠ (j, false) by simp [Ne.symm hj])
    have n2 := hφ.ne (show ((e.1, b) : Fin m × Bool) ≠ (j, true) by simp [Ne.symm hj])
    obtain ⟨h1, h2⟩ := key b
    refine ⟨lt_of_le_of_ne h1 fun e => ?_, lt_of_le_of_ne h2 fun e => ?_⟩
    · rcases min_choice (φ (j, false)) (φ (j, true)) with hc | hc <;> rw [hc] at e
      exacts [n1 e.symm, n2 e.symm]
    · rcases max_choice (φ (j, false)) (φ (j, true)) with hc | hc <;> rw [hc] at e
      exacts [n1 e, n2 e]
  rw [← max_sub_min_eq_abs (φ (j, false)) (φ (j, true)), abs_sub_lt_iff]
  constructor <;> linarith [strict false, strict true]

/-- Arcs with equal spans have disjoint spans. -/
private lemma IsUnlinked.disjoint (h : IsUnlinked φ) (hφ : Function.Injective φ) {j j' : Fin m}
    (hj : j ≠ j') (hs : |φ (j, true) - φ (j, false)| = |φ (j', true) - φ (j', false)|) {x : ℝ}
    (hx : x ∈ uIcc (φ (j, false)) (φ (j, true))) : x ∉ uIcc (φ (j', false)) (φ (j', true)) := by
  intro hx'
  have k1 : ∀ b, φ (j', b) ∉ uIcc (φ (j, false)) (φ (j, true)) := fun b hb =>
    (h.span_lt hφ (e := (j', b)) hj hb).ne hs.symm
  have k2 : ∀ b, φ (j, b) ∉ uIcc (φ (j', false)) (φ (j', true)) := fun b hb =>
    (h.span_lt hφ (e := (j, b)) hj.symm hb).ne hs
  rcases le_total (min (φ (j, false)) (φ (j, true))) (min (φ (j', false)) (φ (j', true))) with h0
      | h0
  · have hmem : min (φ (j', false)) (φ (j', true)) ∈ uIcc (φ (j, false)) (φ (j, true)) :=
      ⟨h0, hx'.1.trans hx.2⟩
    rcases min_choice (φ (j', false)) (φ (j', true)) with hc | hc <;> rw [hc] at hmem
    exacts [k1 false hmem, k1 true hmem]
  · have hmem : min (φ (j, false)) (φ (j, true)) ∈ uIcc (φ (j', false)) (φ (j', true)) :=
      ⟨h0, hx.1.trans hx'.2⟩
    rcases min_choice (φ (j, false)) (φ (j, true)) with hc | hc <;> rw [hc] at hmem
    exacts [k2 false hmem, k2 true hmem]

/-- Two turns, or a turn and a leg, meet only in equal parameters. -/
private lemma turns_inner (hφ : Function.Injective φ) (hlink : IsUnlinked φ)
    {E : Fin m → ℝ → ℝ} {d K t : Fin m → ℝ} {u : Fin m → ℝ → ℝ} {κ ρ : ℝ} (hκ : 0 < κ)
    (hd : ∀ j, d j = ρ ^ 2 / (4 * (2 + |φ (j, true) - φ (j, false)|))) (hρ : 0 < ρ ^ 2)
    (hK : ∀ j, 0 < K j) (hu : ∀ j x, u j x = smoothTransition ((x - t j) / κ + 1 / 2))
    (hlow : ∀ j x, min (d j + K j * (x - t j) ^ 2) (ρ ^ 2 / 2) ≤ E j x)
    (hturn : ∀ j x, |x - t j| ≤ κ / 2 → E j x = d j + K j * (x - t j) ^ 2)
    (hgap : ∀ j j', d j < d j' → d j + K j * κ ^ 2 < d j')
    (hκρ : ∀ j, d j + K j * κ ^ 2 < ρ ^ 2 / 4) {j j' : Fin m} {s x : ℝ}
    (hinj : legOf t j s = legOf t j' x → j = j' ∧ s = x) (hE : E j s = E j' x)
    (hΘ : φ (j, false) + u j s * (φ (j, true) - φ (j, false)) =
      φ (j', false) + u j' x * (φ (j', true) - φ (j', false))) : j = j' ∧ s = x := by
  have hκ2 : ∀ j, K j * (κ / 2) ^ 2 ≤ K j * κ ^ 2 := fun j =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hκ).le (half_lt_self hκ).le 2) (hK j).le
  have hd4 : ∀ j, d j ≤ ρ ^ 2 / 2 := fun j => by
    rw [hd]; exact div_le_div_of_nonneg_left hρ.le two_pos
      (by linarith [abs_nonneg (φ (j, true) - φ (j, false))])
  have hEd : ∀ j x, d j ≤ E j x := fun j x =>
    (le_min (le_add_of_nonneg_right (mul_nonneg (hK j).le (sq_nonneg _))) (hd4 j)).trans (hlow j x)
  have hwin : ∀ j x, |x - t j| < κ / 2 → E j x < d j + K j * (κ / 2) ^ 2 := fun j x hx => by
    rw [hturn j x hx.le]
    linarith [mul_lt_mul_of_pos_left (sq_lt_sq' (abs_lt.1 hx).1 (abs_lt.1 hx).2) (hK j)]
  have hout : ∀ j x, κ / 2 ≤ |x - t j| →
      φ (j, false) + u j x * (φ (j, true) - φ (j, false)) = φ (legOf t j x) := fun j x hx => by
    rcases le_abs.1 hx with h | h
    · have : t j < x := by linarith
      rw [hu, smoothTransition.one_of_one_le]
      · simp [legOf, this]
      · rw [show (x - t j) / κ + 1 / 2 = (x - (t j - κ / 2)) / κ by field_simp; ring, one_le_div hκ]
        linarith
    · have : ¬ t j < x := by linarith
      rw [hu, smoothTransition.zero_of_nonpos]
      · simp [legOf, this]
      · rw [show (x - t j) / κ + 1 / 2 = (x - (t j - κ / 2)) / κ by field_simp; ring]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hκ.le
  have hspan : ∀ j x, φ (j, false) + u j x * (φ (j, true) - φ (j, false)) ∈
      uIcc (φ (j, false)) (φ (j, true)) := fun j x => by
    convert mix_mem (convex_uIcc (φ (j, false)) (φ (j, true))) left_mem_uIcc right_mem_uIcc
      (show u j x ∈ Icc (0 : ℝ) 1 by
        rw [hu]; exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩) using 1
    ring
  -- a turn meets no leg
  have hone : ∀ j j' y z, |y - t j| < κ / 2 → κ / 2 ≤ |z - t j'| → E j y = E j' z →
      φ (j, false) + u j y * (φ (j, true) - φ (j, false)) ≠
        φ (j', false) + u j' z * (φ (j', true) - φ (j', false)) := by
    intro j j' y z hy hz hE heq
    rw [hout j' z hz] at heq
    by_cases hjj : j = j'
    · subst hjj
      have h2 : d j + K j * (κ / 2) ^ 2 ≤ d j + K j * (z - t j) ^ 2 := by
        have : (κ / 2) ^ 2 ≤ (z - t j) ^ 2 := by
          rw [sq_le_sq, abs_of_pos (half_pos hκ)]; exact hz
        linarith [mul_le_mul_of_nonneg_left this (hK j).le]
      linarith [(le_min h2 (show d j + K j * (κ / 2) ^ 2 ≤ ρ ^ 2 / 2 by
        linarith [hκρ j, hκ2 j])).trans (hlow j z), hwin j y hy]
    · have hlt := hlink.span_lt hφ (e := legOf t j' z) hjj (heq ▸ hspan j y)
      have hdd : d j < d j' := by
        rw [hd, hd]
        exact div_lt_div_of_pos_left hρ (by positivity) (by simp only [legOf] at hlt; linarith)
      linarith [hgap j j' hdd, hEd j' z, hwin j y hy, hκ2 j]
  rcases lt_or_ge |s - t j| (κ / 2) with a1 | a1 <;>
    rcases lt_or_ge |x - t j'| (κ / 2) with a2 | a2
  · have hdd : d j = d j' := by
      rcases lt_trichotomy (d j) (d j') with h | h | h
      · linarith [hgap j j' h, hEd j' x, hwin j s a1, hκ2 j]
      · exact h
      · linarith [hgap j' j h, hEd j s, hwin j' x a2, hκ2 j']
    by_cases hjj : j = j'
    · subst hjj
      refine ⟨rfl, ?_⟩
      have hI : ∀ y, |y - t j| < κ / 2 → (y - t j) / κ + 1 / 2 ∈ Icc (0 : ℝ) 1 := fun y hy => by
        obtain ⟨h2, h3⟩ := abs_lt.1 hy
        rw [show (y - t j) / κ + 1 / 2 = (y - (t j - κ / 2)) / κ by field_simp; ring]
        exact ⟨div_nonneg (by linarith) hκ.le, (div_le_one hκ).2 (by linarith)⟩
      have h1 : u j s = u j x := mul_right_cancel₀ (sub_ne_zero.2 (hφ.ne (show
        ((j, true) : Fin m × Bool) ≠ (j, false) by simp))) (by linarith)
      rw [hu, hu] at h1
      have := smoothTransition_strictMonoOn.injOn (hI s a1) (hI x a2) h1
      rw [add_left_inj, div_left_inj' hκ.ne'] at this
      linarith
    · have hs' : |φ (j, true) - φ (j, false)| = |φ (j', true) - φ (j', false)| := by
        rw [hd, hd, div_eq_div_iff (by positivity) (by positivity), mul_right_inj' hρ.ne'] at hdd
        linarith
      exact absurd (hΘ ▸ hspan j' x) (hlink.disjoint hφ hjj hs' (hspan j s))
  · exact absurd hΘ (hone j j' s x a1 a2 hE)
  · exact absurd hΘ.symm (hone j' j x s a2 a1 hE.symm)
  · exact hinj (hφ (by rw [← hout j s a1, ← hout j' x a2, hΘ]))

/-- Next to the ends of a core the shapes of a radial picture can be those of the arcs. -/
theorem exists_radialShape (hray : ∀ e, IsOffRay c α (L.shadow (A.comp e.1) (A.endParam e)))
    (hψ : ∀ e, ψ e ∈ Ioo α (α + 2 * π))
    (hord : ∀ e e', ψ e < ψ e' → rayAngle c α (L.shadow (A.comp e.1) (A.endParam e)) <
      rayAngle c α (L.shadow (A.comp e'.1) (A.endParam e')))
    (hφmem : ∀ e, φ e ∈ Ioo α (α + 2 * π)) (hφ : Function.Injective φ) (hlink : IsUnlinked φ) :
    ∃ (ρ : ℝ) (a b : Fin m → ℝ) (η₀ : ℝ) (R Θ : Fin m → ℝ → ℝ) (t : Fin m → ℝ) (ρ₀ ρ₁ : ℝ),
      A.IsCore ρ a b ∧ 0 < η₀ ∧ ρ₁ < ρ ∧ IsRadialShape α ψ φ A.lo A.hi R Θ t ρ₀ ρ₁ ∧
      (∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j), s ≤ a j + η₀ ∨ b j - η₀ ≤ s →
        radialCurve c R Θ j s = L.shadow (A.comp j) s) ∧
      ∀ j, ∀ s ∈ Ioo (a j) (b j), radialCurve c R Θ j s ∈ openRoundDisc c ρ := by
  set p := fun j => L.shadow (A.comp j) with hp
  set θ := fun e : Fin m × Bool => rayAngle c α (p e.1 (A.endParam e)) with hθdef
  have hθmem : ∀ e, θ e ∈ Ioo α (α + 2 * π) := fun e => (hray e).rayAngle_mem
  have hθinj : Function.Injective θ := by
    intro e e' he
    have h1 := circlePlanePoint_rayAngle c α (p e.1 (A.endParam e))
    have h2 := circlePlanePoint_rayAngle c α (p e'.1 (A.endParam e'))
    have hr : ∀ e : Fin m × Bool, L.sqDist c (A.comp e.1) (A.endParam e) = r ^ 2 := fun e => by
      obtain ⟨j, b⟩ := e; cases b <;> simp [endParam, A.sqDist_lo, A.sqDist_hi]
    have hs : ∀ e : Fin m × Bool, ((p e.1 (A.endParam e)).1 - c.1) ^ 2 +
        ((p e.1 (A.endParam e)).2 - c.2) ^ 2 = r ^ 2 := hr
    rw [hs] at h1 h2
    rw [show rayAngle c α (p e.1 (A.endParam e)) = θ e from rfl, he] at h1
    obtain ⟨hj, ht⟩ := A.rim_injective _ _ _ (A.endParam_mem e) _ (A.endParam_mem e')
      (h1.symm.trans h2)
    obtain ⟨j, b⟩ := e
    obtain ⟨j', b'⟩ := e'
    obtain rfl : j = j' := hj
    cases b <;> cases b' <;>
      simp only [endParam, Bool.false_eq_true, if_false, if_true] at ht ⊢ <;>
        linarith [A.lo_lt j]
  have hord' : ∀ e e', ψ e < ψ e' → θ e < θ e' := hord
  obtain ⟨ε, hε, hgap⟩ : ∃ ε > (0 : ℝ), ∀ e e', e ≠ e' → 2 * ε ≤ |θ e - θ e'| := by
    have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ e e', e ≠ e' → 2 * ε ≤ |θ e - θ e'| := by
      refine eventually_all.2 fun e => eventually_all.2 fun e' => ?_
      by_cases he : e = e'
      · exact .of_forall fun _ h => absurd he h
      · filter_upwards [Eventually.filter_mono nhdsWithin_le_nhds
          (eventually_lt_nhds (half_pos (abs_pos.2 (sub_ne_zero.2 (hθinj.ne he)))))] with ε hε _
        linarith
    obtain ⟨ε, h0, h⟩ := (eventually_mem_nhdsWithin.and h).exists
    exact ⟨ε, h0, h⟩
  -- near the ends the angle is almost that of the end
  obtain ⟨δ₀, hδ₀, hnear⟩ : ∃ δ₀ > (0 : ℝ), ∀ e : Fin m × Bool, ∀ x, |x - A.endParam e| < δ₀ →
      IsOffRay c α (p e.1 x) ∧ |rayAngle c α (p e.1 x) - θ e| < ε := by
    have h : ∀ e : Fin m × Bool, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x, |x - A.endParam e| < δ →
        IsOffRay c α (p e.1 x) ∧ |rayAngle c α (p e.1 x) - θ e| < ε := fun e => by
      have hc : ContinuousAt (p e.1) (A.endParam e) :=
        (L.contDiff_shadow_infty _).continuous.continuousAt
      obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.1
        ((hc.eventually ((isOpen_isOffRay c α).mem_nhds (hray e))).and
          ((((hray e).contDiffAt.continuousAt.comp hc).sub continuousAt_const).abs.eventually
            (gt_mem_nhds (show |θ e - θ e| < ε by simpa using hε))))
      filter_upwards [Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds hδ)]
        with δ' hδ' x hx
      exact hP (by rw [Real.dist_eq]; exact hx.trans hδ')
    obtain ⟨δ₀, h0, h1⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 h)).exists
    exact ⟨δ₀, h0, h1⟩
  obtain ⟨ρ, a, b, hC, -, hab⟩ := A.exists_isCore hδ₀ A.radius_pos
  have hρ := hC.pos
  have hρ2 : 0 < ρ ^ 2 := by positivity
  set D := fun j => L.sqDist c (A.comp j) with hDdef
  have hDs : ∀ j, ContDiff ℝ ∞ (D j) := fun j => by
    have h := L.contDiff_shadow_infty (A.comp j)
    exact ((h.fst.sub contDiff_const).pow 2).add ((h.snd.sub contDiff_const).pow 2)
  have hDout : ∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j), s ∉ Ioo (a j) (b j) → ρ ^ 2 ≤ D j s :=
    fun j s hs h => not_lt.1 fun hlt => h ((hC.mem_iff j s hs).1 hlt)
  -- the windows of the legs
  obtain ⟨η, hη, hηlo, hηhi, hηlen⟩ : ∃ η > (0 : ℝ),
      (∀ j, ∀ x ∈ Icc (A.lo j - 2 * η) (a j + 2 * η), ρ ^ 2 / 2 < D j x ∧
        L.radialSpeed c (A.comp j) x < 0 ∧ IsOffRay c α (p j x) ∧
        |rayAngle c α (p j x) - θ (j, false)| < ε) ∧
      (∀ j, ∀ x ∈ Icc (b j - 2 * η) (A.hi j + 2 * η), ρ ^ 2 / 2 < D j x ∧
        0 < L.radialSpeed c (A.comp j) x ∧ IsOffRay c α (p j x) ∧
        |rayAngle c α (p j x) - θ (j, true)| < ε) ∧
      ∀ j, 8 * η < b j - a j := by
    have hang : ∀ (e : Fin m × Bool) x, |x - A.endParam e| < δ₀ → ∀ᶠ y in 𝓝 x,
        IsOffRay c α (p e.1 y) ∧ |rayAngle c α (p e.1 y) - θ e| < ε := fun e x hx =>
      eventually_of_mem ((isOpen_lt (f := fun y => |y - A.endParam e|) (g := fun _ => δ₀) (by
          fun_prop)
        continuous_const).mem_nhds hx)
        fun y hy => hnear e y hy
    have h1 : ∀ j, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc (A.lo j - 2 * η) (a j + 2 * η),
        ρ ^ 2 / 2 < D j x ∧ L.radialSpeed c (A.comp j) x < 0 ∧ IsOffRay c α (p j x) ∧
        |rayAngle c α (p j x) - θ (j, false)| < ε := fun j => by
      refine eventually_forall_widen (hC.lo_lt j).le fun x hx => ?_
      have hx' : |x - A.endParam (j, false)| < δ₀ := by
        simp only [endParam, Bool.false_eq_true, if_false]
        exact abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2, (hab j).1]⟩
      have hD := hDout j x ⟨hx.1, by linarith [hx.2, hC.lt_b j, hC.b_lt j]⟩
        fun h => (not_le.2 h.1) hx.2
      filter_upwards [(hDs j).continuous.continuousAt.eventually
          (lt_mem_nhds (show ρ ^ 2 / 2 < D j x by linarith)),
        (L.continuous_radialSpeed c (A.comp j)).continuousAt.eventually
          (gt_mem_nhds (hC.speed_neg j x hx)), hang (j, false) x hx'] with y e1 e2 e3
      exact ⟨e1, e2, e3⟩
    have h2 : ∀ j, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc (b j - 2 * η) (A.hi j + 2 * η),
        ρ ^ 2 / 2 < D j x ∧ 0 < L.radialSpeed c (A.comp j) x ∧ IsOffRay c α (p j x) ∧
        |rayAngle c α (p j x) - θ (j, true)| < ε := fun j => by
      refine eventually_forall_widen (hC.b_lt j).le fun x hx => ?_
      have hx' : |x - A.endParam (j, true)| < δ₀ := by
        simp only [endParam, if_true]
        exact abs_lt.2 ⟨by linarith [hx.1, (hab j).2], by linarith [hx.2]⟩
      have hD := hDout j x ⟨by linarith [hx.1, hC.lt_b j, hC.lo_lt j], hx.2⟩
        fun h => (not_le.2 h.2) hx.1
      filter_upwards [(hDs j).continuous.continuousAt.eventually
          (lt_mem_nhds (show ρ ^ 2 / 2 < D j x by linarith)),
        (L.continuous_radialSpeed c (A.comp j)).continuousAt.eventually
          (lt_mem_nhds (hC.speed_pos j x hx)), hang (j, true) x hx'] with y e1 e2 e3
      exact ⟨e1, e2, e3⟩
    obtain ⟨η, h0, e1, e2, e3⟩ := (eventually_mem_nhdsWithin.and ((eventually_all.2 h1).and
      ((eventually_all.2 h2).and (eventually_all.2 fun j => Eventually.filter_mono
        nhdsWithin_le_nhds (eventually_lt_nhds
          (show (0 : ℝ) < (b j - a j) / 8 by linarith [hC.lt_b j])))))).exists
    exact ⟨η, h0, e1, e2, fun j => by linarith [e3 j]⟩
  have hlen : ∀ j, 8 * η < b j - a j := hηlen
  set d := fun j => ρ ^ 2 / (4 * (2 + |φ (j, true) - φ (j, false)|)) with hd
  have hd0 : ∀ j, 0 < d j := fun j => by positivity
  have hd8 : ∀ j, d j ≤ ρ ^ 2 / 8 := fun j =>
    div_le_div_of_nonneg_left hρ2.le (by norm_num) (by
      linarith [abs_nonneg (φ (j, true) - φ (j, false))])
  choose E K hK hEs hlow hmid hEcore hEl hEr hneg hpos using fun j => exists_radiusSq (hDs j)
    (hC.lo_lt j) (hC.b_lt j) hη (hlen j) (hd0 j) (hd8 j)
    (fun x hx => ⟨(hηlo j x hx).1, by
      rw [(L.hasDerivAt_sqDist_self c _ x).deriv]; linarith [(hηlo j x hx).2.1]⟩)
    (fun x hx => ⟨(hηhi j x hx).1, by
      rw [(L.hasDerivAt_sqDist_self c _ x).deriv]; linarith [(hηhi j x hx).2.1]⟩)
    (fun x hx => (hC.mem_iff j x
      ⟨by linarith [hx.1, hC.lo_lt j], by linarith [hx.2, hC.b_lt j]⟩).2 hx)
  set t := fun j => (a j + b j) / 2 with ht
  have hEpos : ∀ j s, 0 < E j s := fun j s => lt_of_lt_of_le
    (lt_min (lt_add_of_pos_of_le (hd0 j) (mul_nonneg (hK j).le (sq_nonneg _))) (by positivity))
    (hlow j s)
  set R := fun j s => √(E j s) with hR
  have hRs : ∀ j, ContDiff ℝ ∞ (R j) := fun j => (hEs j).sqrt fun s => (hEpos j s).ne'
  have hRd : ∀ j s, deriv (R j) s = deriv (E j) s / (2 * R j s) := fun j s =>
    (((hEs j).differentiable (by simp) s).hasDerivAt.sqrt (hEpos j s).ne').deriv
  -- the radii of the annulus and of the blend
  obtain ⟨ρ₁, hρ₁0, hρ₁ρ, hρ₁mid⟩ : ∃ ρ₁, ρ / 2 < ρ₁ ∧ ρ₁ < ρ ∧
      ∀ j, ∀ s ∈ Icc (a j + η) (b j - η), R j s < ρ₁ := by
    have h1 : ∀ j, ∀ᶠ x in 𝓝[<] ρ, ∀ s ∈ Icc (a j + η) (b j - η), R j s < x := fun j => by
      obtain ⟨s₀, hs₀, hle⟩ := (isCompact_Icc (a := a j + η) (b := b j - η)).exists_isMaxOn
        (nonempty_Icc.2 (by linarith [hlen j])) (hRs j).continuous.continuousOn
      have h0 : R j s₀ < ρ :=
        (Real.sqrt_lt' hρ).2 (hEcore j s₀ ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩)
      filter_upwards [Eventually.filter_mono nhdsWithin_le_nhds (eventually_gt_nhds h0)] with x hx
          s hs
      exact (hle hs).trans_lt hx
    obtain ⟨x, e1, e2, e3⟩ := (eventually_mem_nhdsWithin.and
      ((Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_gt_nhds (show ρ / 2 < ρ by linarith))).and (eventually_all.2 h1))).exists
    exact ⟨x, e2, e1, e3⟩
  set ρ₂ := (ρ₁ + ρ) / 2 with hρ₂
  set ρ₀ := ρ / 2 with hρ₀
  set W := fun x : ℝ => smoothTransition ((ρ₂ - x) / (ρ₂ - ρ₁)) with hW
  have hW1 : ∀ x, x ≤ ρ₁ → W x = 1 := fun x hx => smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))
  have hW0 : ∀ x, ρ₂ ≤ x → W x = 0 := fun x hx => smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hWm : ∀ x, W x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  -- the width of the turns
  obtain ⟨κ, hκ, hκwin, hκgap, hκρ⟩ : ∃ κ > (0 : ℝ), (∀ j, κ / 2 ≤ (b j - a j) / 4) ∧
      (∀ j j', d j < d j' → d j + K j * κ ^ 2 < d j') ∧ ∀ j, d j + K j * κ ^ 2 < ρ ^ 2 / 4 := by
    have hlim : ∀ j, ∀ y, d j < y → ∀ᶠ κ in 𝓝[>] (0 : ℝ), d j + K j * κ ^ 2 < y := fun j y hy =>
      Eventually.filter_mono nhdsWithin_le_nhds ((show ContinuousAt (fun κ => d j + K j * κ ^ 2) 0
          by
        fun_prop).eventually (gt_mem_nhds (by simpa using hy)))
    have h2 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ j j', d j < d j' → d j + K j * κ ^ 2 < d j' := by
      refine eventually_all.2 fun j => eventually_all.2 fun j' => ?_
      by_cases hj : d j < d j'
      · exact (hlim j _ hj).mono fun _ hx _ => hx
      · exact .of_forall fun _ h => absurd h hj
    obtain ⟨κ, e0, e1, e2, e3⟩ := (eventually_mem_nhdsWithin.and
      ((eventually_all.2 fun j => Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds
        (show (0 : ℝ) < (b j - a j) / 2 by linarith [hC.lt_b j]))).and
      (h2.and (eventually_all.2 fun j => hlim j (ρ ^ 2 / 4) (by linarith [hd8 j]))))).exists
    exact ⟨κ, e0, fun j => by linarith [e1 j], e2, e3⟩
  set u := fun j s => smoothTransition ((s - t j) / κ + 1 / 2) with hu
  have hturn : ∀ j s, |s - t j| ≤ κ / 2 → E j s = d j + K j * (s - t j) ^ 2 := fun j s hs =>
    hmid j s (hs.trans (hκwin j))
  have hsmall : ∀ j s, |s - t j| ≤ κ / 2 → R j s < ρ₀ := fun j s hs => by
    refine (Real.sqrt_lt' (by linarith)).2 ?_
    rw [hturn j s hs, hρ₀, div_pow]
    have : (s - t j) ^ 2 ≤ κ ^ 2 := by rw [sq_le_sq, abs_of_pos hκ]; linarith
    linarith [mul_le_mul_of_nonneg_left this (hK j).le, hκρ j]
  set side := fun (e : Fin m × Bool) => if e.2
    then endsWeight (b e.1 - 3 * η) (A.hi e.1 + 3 * η) η
    else endsWeight (A.lo e.1 - 3 * η) (a e.1 + 3 * η) η with hside
  set wl := fun (e : Fin m × Bool) => if e.2 then b e.1 - 2 * η else A.lo e.1 - 2 * η with hwl
  set wh := fun (e : Fin m × Bool) => if e.2 then A.hi e.1 + 2 * η else a e.1 + 2 * η with hwh
  have hside_mem : ∀ e x, side e x ∈ Icc (0 : ℝ) 1 := fun e x => by
    obtain ⟨j, bb⟩ := e; cases bb <;> simp only [hside, Bool.false_eq_true, if_false, if_true] <;>
      exact endsWeight_mem _ _ _ _
  have hside0 : ∀ e x, x ∉ Icc (wl e) (wh e) → side e x = 0 := fun e x hx => by
    obtain ⟨j, bb⟩ := e
    cases bb <;> simp only [hside, hwl, hwh, Bool.false_eq_true, if_false, if_true] at hx ⊢ <;>
      refine endsWeight_eq_zero hη ?_ <;>
      rcases not_and_or.1 hx with h | h <;> [left; right; left; right] <;> linarith [not_le.1 h]
  have hsideff : ∀ e, ContDiff ℝ ∞ (side e) := fun e => by
    obtain ⟨j, bb⟩ := e; cases bb <;> simp only [hside, Bool.false_eq_true, if_false, if_true] <;>
      exact contDiff_endsWeight _ _ _
  have hoff : ∀ e, ∀ x ∈ Icc (wl e) (wh e), IsOffRay c α (p e.1 x) ∧
      |rayAngle c α (p e.1 x) - θ e| < ε := fun e x hx => by
    obtain ⟨j, bb⟩ := e; cases bb
    exacts [(hηlo j x hx).2.2, (hηhi j x hx).2.2]
  set θt := fun (e : Fin m × Bool) (s : ℝ) =>
    θ e + side e s * (rayAngle c α (p e.1 s) - θ e) with hθt
  set G := fun (e : Fin m × Bool) (s : ℝ) => (1 - W (R e.1 s)) * θt e s +
    W (R e.1 s) * legAngle (φ e) (ψ e) ρ₀ ρ₁ (R e.1 s) with hG
  set Θ := fun j s => (1 - u j s) * G (j, false) s + u j s * G (j, true) s with hΘ
  have hS : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun x => smoothTransition (f x) :=
    fun f hf => smoothTransition.contDiff.comp hf
  have hGs : ∀ e, ContDiff ℝ ∞ (G e) := fun e => by
    have hW' : ContDiff ℝ ∞ fun x => W (R e.1 x) :=
      hS _ ((contDiff_const.sub (hRs e.1)).div_const _)
    exact ((contDiff_const.sub hW').mul (contDiff_windowBlend (hsideff e) (hside0 e) fun x hx =>
      (hoff e x hx).1.contDiffAt.comp x (L.contDiff_shadow_infty _).contDiffAt)).add
      (hW'.mul (contDiff_const.add
        ((hS _ (((hRs e.1).sub contDiff_const).div_const _)).mul contDiff_const)))
  have hΘs : ∀ j, ContDiff ℝ ∞ (Θ j) := fun j => by
    have hu' : ContDiff ℝ ∞ (u j) := hS _ (by fun_prop)
    exact ((contDiff_const.sub hu').mul (hGs _)).add (hu'.mul (hGs _))
  have hIoo : Convex ℝ (Ioo α (α + 2 * π)) := convex_Ioo _ _
  have hGmem : ∀ e s, G e s ∈ Ioo α (α + 2 * π) := fun e s => by
    refine mix_mem hIoo (windowBlend_mem hIoo (hside_mem e) (hside0 e)
      (fun x hx => (hoff e x hx).1.rayAngle_mem) (hθmem e) s) ?_ (hWm _)
    convert mix_mem hIoo (hφmem e) (hψ e)
      ⟨smoothTransition.nonneg ((R e.1 s - ρ₀) / (ρ₁ - ρ₀)), smoothTransition.le_one _⟩ using 1
    simp only [legAngle]; ring
  have hleg : ∀ j s, ρ₀ ≤ R j s → Θ j s = G (legOf t j s) s := fun j s hs => by
    have h1 : κ / 2 < |s - t j| := lt_of_not_ge fun hc => (hsmall j s hc).not_ge hs
    rcases lt_abs.1 h1 with h2 | h2
    · have : t j < s := by linarith
      have e : u j s = 1 := smoothTransition.one_of_one_le (by
        rw [show (s - t j) / κ + 1 / 2 = (s - (t j - κ / 2)) / κ by field_simp; ring, one_le_div hκ]
        linarith)
      simp [hΘ, legOf, this, e]
    · have : ¬ t j < s := by linarith
      have e : u j s = 0 := smoothTransition.zero_of_nonpos (by
        rw [show (s - t j) / κ + 1 / 2 = (s - (t j - κ / 2)) / κ by field_simp; ring]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hκ.le)
      simp [hΘ, legOf, this, e]
  have hin : ∀ j s, R j s ≤ ρ₀ → Θ j s = φ (j, false) + u j s * (φ (j, true) - φ (j, false)) :=
    fun j s hs => by
    simp only [hΘ, hG, hW1 _ (le_trans hs (by linarith)), legAngle,
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hs)
        (show (0 : ℝ) ≤ ρ₁ - ρ₀ by linarith))]
    ring
  have hfix : ∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j), s ≤ a j + η ∨ b j - η ≤ s →
      E j s = D j s ∧ side (legOf t j s) s = 1 ∧ s ∈ Icc (wl (legOf t j s)) (wh (legOf t j s)) :=
    fun j s hs h => by
    have := hlen j
    rcases h with h | h
    · have : ¬ t j < s := by simp only [ht]; linarith
      simp only [legOf, hside, hwl, hwh, this, decide_false, Bool.false_eq_true, if_false]
      exact ⟨hEl j s ⟨hs.1, h⟩, endsWeight_eq_one hη (by linarith [hs.1]) (by linarith),
        by linarith [hs.1], by linarith⟩
    · have : t j < s := by simp only [ht]; linarith
      simp only [legOf, hside, hwl, hwh, this, decide_true, if_true]
      exact ⟨hEr j s ⟨h, hs.2⟩, endsWeight_eq_one hη (by linarith) (by linarith [hs.2]),
        by linarith, by linarith [hs.2]⟩
  have houter : ∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j), ρ₁ ≤ R j s →
      θt (legOf t j s) s = rayAngle c α (p j s) ∧
        |rayAngle c α (p j s) - θ (legOf t j s)| < ε := fun j s hs hR' => by
    obtain ⟨-, e1, e2⟩ := hfix j s hs (by
      by_contra! hc
      exact (hρ₁mid j s ⟨hc.1.le, hc.2.le⟩).not_ge hR')
    refine ⟨?_, (hoff _ s e2).2⟩
    simp only [hθt, e1, show (legOf t j s).1 = j from rfl]; ring
  have hend : ∀ j, R j (a j) = ρ ∧ R j (b j) = ρ := fun j => by
    constructor <;> simp only [hR]
    · rw [hEl j _ ⟨(hC.lo_lt j).le, by linarith⟩]
      simp only [hDdef, hC.sqDist_a j, Real.sqrt_sq hρ.le]
    · rw [hEr j _ ⟨by linarith, (hC.b_lt j).le⟩]
      simp only [hDdef, hC.sqDist_b j, Real.sqrt_sq hρ.le]
  obtain ⟨η₀, hη₀, hη₀η, hnearρ⟩ : ∃ η₀ > (0 : ℝ), η₀ ≤ η ∧ ∀ j,
      (∀ s ∈ Icc (a j) (a j + η₀), ρ₂ ≤ R j s) ∧ ∀ s ∈ Icc (b j - η₀) (b j), ρ₂ ≤ R j s := by
    have h1 : ∀ j, ∀ᶠ η₀ in 𝓝[>] (0 : ℝ), (∀ s ∈ Icc (a j) (a j + η₀), ρ₂ ≤ R j s) ∧
        ∀ s ∈ Icc (b j - η₀) (b j), ρ₂ ≤ R j s := fun j => by
      obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.1
        ((hRs j).continuous.continuousAt.eventually
          (lt_mem_nhds (show ρ₂ < R j (a j) by rw [(hend j).1]; linarith)))
      obtain ⟨δ', hδ', hP'⟩ := Metric.eventually_nhds_iff.1
        ((hRs j).continuous.continuousAt.eventually
          (lt_mem_nhds (show ρ₂ < R j (b j) by rw [(hend j).2]; linarith)))
      filter_upwards [Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_lt_nhds (lt_min hδ hδ'))] with x hx
      refine ⟨fun s hs => (hP ?_).le, fun s hs => (hP' ?_).le⟩ <;>
        rw [Real.dist_eq, abs_lt] <;>
        constructor <;> linarith [hs.1, hs.2, min_le_left δ δ', min_le_right δ δ']
    obtain ⟨x, e0, e1, e2⟩ := (eventually_mem_nhdsWithin.and
      ((Eventually.filter_mono nhdsWithin_le_nhds (eventually_le_nhds hη)).and
        (eventually_all.2 h1))).exists
    exact ⟨x, e0, e1, e2⟩
  refine ⟨ρ, a, b, η₀, R, Θ, t, ρ₀, ρ₁, hC, hη₀, hρ₁ρ, ?_, fun j s hs hnd => ?_, fun j s hs => ?_⟩
  · have hrim : ∀ j, ρ < R j (A.lo j) ∧ ρ < R j (A.hi j) := fun j => by
      have hlt : ρ ^ 2 < r ^ 2 := pow_lt_pow_left₀ hC.lt hρ.le two_ne_zero
      constructor <;> refine Real.lt_sqrt_of_sq_lt ?_
      · rw [hEl j _ ⟨le_rfl, by linarith [hC.lo_lt j]⟩]
        simpa [hDdef, A.sqDist_lo j] using hlt
      · rw [hEr j _ ⟨by linarith [hC.b_lt j], le_rfl⟩]
        simpa [hDdef, A.sqDist_hi j] using hlt
    have hinj : ∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j), ∀ j', ∀ x ∈ Icc (A.lo j') (A.hi j'),
        E j s = E j' x → legOf t j s = legOf t j' x → j = j' ∧ s = x := by
      intro j s hs j' x hx hE' he
      simp only [legOf, Prod.mk.injEq, decide_eq_decide] at he
      obtain ⟨rfl, he⟩ := he
      refine ⟨rfl, ?_⟩
      rcases le_or_gt s (t j) with h1 | h1
      · have hanti : StrictAntiOn (E j) (Icc (A.lo j) (t j)) :=
          strictAntiOn_of_deriv_neg (convex_Icc _ _) (hEs j).continuous.continuousOn fun y hy => by
            rw [interior_Icc] at hy; exact hneg j y ⟨hy.1.le, hy.2⟩
        exact hanti.injOn ⟨hs.1, h1⟩ ⟨hx.1, le_of_not_gt fun h2 => h1.not_gt (he.2 h2)⟩ hE'
      · have hmono : StrictMonoOn (E j) (Icc (t j) (A.hi j)) :=
          strictMonoOn_of_deriv_pos (convex_Icc _ _) (hEs j).continuous.continuousOn fun y hy => by
            rw [interior_Icc] at hy; exact hpos j y ⟨hy.1, hy.2.le⟩
        exact hmono.injOn ⟨h1.le, hs.2⟩ ⟨(he.1 h1).le, hx.2⟩ hE'
    exact
      { inner_pos := by linarith
        inner_lt := hρ₁0
        lo_lt := fun j => by simp only [ht]; linarith [hC.lo_lt j, hC.lt_b j]
        lt_hi := fun j => by simp only [ht]; linarith [hC.b_lt j, hC.lt_b j]
        contDiff_radius := hRs
        contDiff_angle := hΘs
        radius_pos := fun j s _ => Real.sqrt_pos.2 (hEpos j s)
        angle_mem := fun j s _ => mix_mem hIoo (hGmem _ s) (hGmem _ s)
          ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
        radius_deriv_neg := fun j s hs => by
          rw [hRd]
          exact div_neg_of_neg_of_pos (hneg j s hs)
            (mul_pos two_pos (Real.sqrt_pos.2 (hEpos j s)))
        radius_deriv_pos := fun j s hs => by
          rw [hRd]
          exact div_pos (hpos j s hs) (mul_pos two_pos (Real.sqrt_pos.2 (hEpos j s)))
        turn_lt := fun j => hsmall j (t j) (by rw [sub_self, abs_zero]; linarith)
        turn_immersed := fun j => by
          have hev : Θ j =ᶠ[𝓝 (t j)]
              fun x => φ (j, false) + u j x * (φ (j, true) - φ (j, false)) := by
            filter_upwards [(hRs j).continuous.continuousAt.eventually
              (gt_mem_nhds (hsmall j (t j) (by rw [sub_self, abs_zero]; linarith)))] with x hx
            exact hin j x hx.le
          have hd' : HasDerivAt (u j)
              (deriv smoothTransition ((t j - t j) / κ + 1 / 2) * (1 / κ)) (t j) :=
            ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp (t
                j)
              ((((hasDerivAt_id' (t j)).sub_const (t j)).div_const κ).add_const (1 / 2))
          rw [hev.deriv_eq, ((hd'.mul_const _).const_add _).deriv, sub_self, zero_div, zero_add]
          exact mul_ne_zero (mul_ne_zero (deriv_smoothTransition_pos (by norm_num)
            (by norm_num)).ne' (one_div_ne_zero hκ.ne')) (sub_ne_zero.2 (hφ.ne (by simp)))
        lt_radius_lo := fun j => hρ₁ρ.trans (hrim j).1
        lt_radius_hi := fun j => hρ₁ρ.trans (hrim j).2
        leg := fun j s _ hR' => by
          rw [hleg j s hR'.1]
          simp only [hG, legOf, hW1 _ hR'.2]; ring
        outer := fun j j' s hs x hx hRR hR1 hlt => by
          rw [hleg j s (by linarith), hleg j' x (by linarith)]
          obtain ⟨g1, f1⟩ := houter j s hs hR1
          obtain ⟨g2, f2⟩ := houter j' x hx (hRR ▸ hR1)
          have hS1 : smoothTransition ((R j s - ρ₀) / (ρ₁ - ρ₀)) = 1 :=
            smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
          simp only [hG, show (legOf t j s).1 = j from rfl, show (legOf t j' x).1 = j' from rfl, g1,
            g2, legAngle, ← hRR, hS1, one_mul, add_sub_cancel]
          have hθlt := hord' _ _ hlt
          have := hgap (legOf t j s) (legOf t j' x) (fun e => hlt.ne (congrArg ψ e))
          rw [abs_of_neg (sub_neg.2 hθlt)] at this
          have hlt' : rayAngle c α (p j s) < rayAngle c α (p j' x) := by
            linarith [(abs_lt.1 f1).2, (abs_lt.1 f2).1]
          rcases (hWm (R j s)).1.eq_or_lt with e | e
          · rw [← e]; linarith
          · linarith [mul_lt_mul_of_pos_left hlt e,
              mul_le_mul_of_nonneg_left hlt'.le (sub_nonneg.2 (hWm (R j s)).2)]
        inner := fun j j' s hs x hx hRR hR0 hΘΘ => by
          rw [hin j s hR0, hin j' x (hRR ▸ hR0)] at hΘΘ
          have hEE : E j s = E j' x := (Real.sqrt_inj (hEpos j s).le (hEpos j' x).le).1 hRR
          exact turns_inner hφ hlink hκ (fun _ => rfl) hρ2 hK (fun _ _ => rfl) hlow hturn hκgap hκρ
            (hinj j s hs j' x hx hEE) hEE hΘΘ }
  · -- next to the rim nothing changes
    have hρ' : ρ₂ ≤ R j s := by
      by_cases h2 : s ∈ Ioo (a j) (b j)
      · rcases hnd with h1 | h1
        exacts [(hnearρ j).1 s ⟨h2.1.le, h1⟩, (hnearρ j).2 s ⟨h1, h2.2.le⟩]
      · refine Real.le_sqrt_of_sq_le ?_
        rw [(hfix j s hs (by rcases not_and_or.1 h2 with h | h <;> [left; right] <;> linarith)).1]
        exact (pow_le_pow_left₀ (by linarith) (by linarith) 2).trans (hDout j s hs h2)
    obtain ⟨hED, e1, -⟩ := hfix j s hs (by rcases hnd with h | h <;> [left; right] <;> linarith)
    show circlePlanePoint c (R j s) (Θ j s) = _
    rw [hleg j s (by linarith)]
    simp only [hG, hW0 _ hρ', hθt, e1, show (legOf t j s).1 = j from rfl, sub_zero, one_mul,
      zero_mul, add_zero, add_sub_cancel]
    simp only [hR, hED]
    exact circlePlanePoint_rayAngle c α (p j s)
  · show ((circlePlanePoint c (R j s) (Θ j s)).1 - c.1) ^ 2 +
      ((circlePlanePoint c (R j s) (Θ j s)).2 - c.2) ^ 2 < ρ ^ 2
    rw [sqDist_circlePlanePoint, Real.sq_sqrt (hEpos j s).le]
    exact hEcore j s hs

/-- Descending arcs are moved, the rest resting, to a radial picture with the given slots. -/
theorem exists_radialMotion (hray : ∀ e, IsOffRay c α (L.shadow (A.comp e.1) (A.endParam e)))
    (hψ : ∀ e, ψ e ∈ Ioo α (α + 2 * π))
    (hord : ∀ e e', ψ e < ψ e' → rayAngle c α (L.shadow (A.comp e.1) (A.endParam e)) <
      rayAngle c α (L.shadow (A.comp e'.1) (A.endParam e')))
    (hφmem : ∀ e, φ e ∈ Ioo α (α + 2 * π)) (hφ : Function.Injective φ) (hlink : IsUnlinked φ) :
    ∃ (a b : Fin m → ℝ) (R Θ : Fin m → ℝ → ℝ) (t : Fin m → ℝ) (r₁ ρ₀ ρ₁ : ℝ) (F : CurveFamily)
      (e : Fin L.numComponents ≃ Fin F.numComponents),
      A.IsShapeMotion r₁ a b (radialCurve c R Θ) F e ∧ ρ₁ < r ∧
      IsRadialShape α ψ φ A.lo A.hi R Θ t ρ₀ ρ₁ ∧
      ∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j),
        F.plane (e (A.comp j)) (1, s) = radialCurve c R Θ j s := by
  obtain ⟨ρ, a, b, η₀, R, Θ, t, ρ₀, ρ₁, hC, hη₀, hρ, hshape, heq, hin⟩ :=
    A.exists_radialShape hray hψ hord hφmem hφ hlink
  obtain ⟨r₁, F, e, hF⟩ := A.exists_isShapeMotion hC
    (fun j => (contDiff_circlePlanePoint c).comp ((hshape.contDiff_radius j).prodMk
      (hshape.contDiff_angle j))) hη₀
    (fun j s hs h => heq j s ⟨(hC.lo_lt j).le.trans hs.1, hs.2.trans (hC.b_lt j).le⟩ h) hin
  refine ⟨a, b, R, Θ, t, r₁, ρ₀, ρ₁, F, e, hF, hρ.trans hC.lt, hshape, fun j s hs => ?_⟩
  by_cases h : s ∈ Ioo (a j) (b j)
  · exact hF.final_core j s (Ioo_subset_Icc_self h)
  · rw [hF.final_rest j s hs h, heq j s hs]
    rcases not_and_or.1 h with h | h <;> [left; right] <;> linarith

end Link.DescendingArcs

end Canon

end
