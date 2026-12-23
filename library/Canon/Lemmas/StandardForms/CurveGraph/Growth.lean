/-
Covering of windows by images of crossings gives the rate of displacement.
-/
import Canon.Lemmas.StandardForms.CurveGraph.MarkedLong
import Canon.Lemmas.StandardForms.CurveGraph.Nesting
import Canon.Lemmas.StandardForms.CurveGraph.Window
import Canon.Lemmas.Surface.FlatCover.Growth
import Canon.Lemmas.Surface.FlatCover.Anchor

/-!
# The rate from covered windows

Let the image under the `N`-th power of a stretch map of every crossing run through a translate of
every window.  The vertices with a deck transformation which is long by marks are then nested:
a neighbour of the `N`-th image of one would otherwise turn inside a window, which the long
transformation crosses.  So the automorphism moves some vertex at the rate `1 / N`.

* `StandardForms.CurveGraph.CoversWindows`: the covering.
* `StandardForms.CurveGraph.exists_div_sub_le_dist`: the rate.
-/

open Complex Filter Topology Set
open Surface Surface.FlatCover

namespace StandardForms.CurveGraph

variable {G X W : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}
  {CG : SimpleGraph W} {decks : W → Set G} {Φ : X ≃ₜ X} {θ : G ≃* G} {c : ℝ} {N : ℕ}

/-- The image under `Φ ^ N` of a crossing of any leaf runs, between the images of its ends,
through a translate of every window: of some natural rectangle around it. -/
def CoversWindows (D : FlatCover G X) (Φ : X ≃ₜ X) (c : ℝ) (N : ℕ) : Prop :=
  ∀ (l p : ℝ → X) (h : Fin 5 → ℝ) (u₁ u₂ : ℝ), D.IsHSeg l univ → D.IsHSeg p univ →
    IsWindow D p h → u₁ < u₂ → l u₁ ∈ marked D → l u₂ ∈ marked D →
    (∀ x ∈ Ioo u₁ u₂, l x ∉ marked D) → ∀ bn bp : ℝ, bn ∈ Ioo (h 0) (h 1) →
      bp ∈ Ioo (h 3) (h 4) → ∃ (F : ℂ → X) (xl xr yb yt b : ℝ) (δ : G), xl < bn ∧ bp < xr ∧
        yb < 0 ∧ 0 < yt ∧ IsNatural D.charts F (Ioo xl xr ×ℂ Ioo yb yt) ∧
        (∀ x ∈ Ioo xl xr, F (x : ℂ) = p x) ∧ b ∈ Ioo yb yt ∧
        ∀ x ∈ Icc bn bp, ∃ v ∈ Ioo (c ^ N * u₁) (c ^ N * u₂),
          δ • F ((x : ℂ) + b * I) = (Φ : X → X)^[N] (l (v / c ^ N))

/-- The image of a complete leaf under a power of a stretch map is a leaf. -/
theorem isHSeg_iterate (hc : c ≠ 0) (hΦ : D.IsStretch Φ θ c) {l : ℝ → X}
    (hl : D.IsHSeg l univ) :
    ∀ n : ℕ, D.IsHSeg (fun t => (Φ : X → X)^[n] (l (t / c ^ n))) univ := by
  intro n
  induction n with
  | zero => simpa using hl
  | succ n ih =>
    have e : (c * ·) '' (univ : Set ℝ) = univ :=
      eq_univ_of_forall fun t => ⟨t / c, trivial, mul_div_cancel₀ t hc⟩
    refine (e ▸ ih.stretch hΦ).congr fun t _ => ?_
    simp only [Function.iterate_succ_apply', pow_succ', div_div]

/-- The image of a vertical leaf under a power of a stretch map. -/
theorem exists_vleaf_iterate (hc : c ≠ 0) (hΦ : D.IsStretch Φ θ c) {m : ℝ → X} {γ : G}
    (hm : D.IsVSeg m univ) (hs : Separates γ (range m)) :
    ∀ n : ℕ, ∃ m', D.IsVSeg m' univ ∧ m' 0 = (Φ : X → X)^[n] (m 0) ∧
      Separates ((θ : G → G)^[n] γ) (range m') := by
  intro n
  induction n with
  | zero => exact ⟨m, hm, rfl, hs⟩
  | succ n ih =>
    obtain ⟨m', hm', e', hs'⟩ := ih
    refine ⟨_, hm'.stretch_univ hΦ hc, by simp [e', Function.iterate_succ_apply'], ?_⟩
    have key : range (fun t => Φ (m' (t * c))) = Φ '' range m' := by
      rw [← range_comp]
      exact Function.Surjective.range_comp (f := fun t : ℝ => t * c)
        (fun t => ⟨t / c, div_mul_cancel₀ t hc⟩) (Φ ∘ m')
    rw [key, Function.iterate_succ_apply']
    exact hs'.stretch hΦ

/-- The iterates of the conjugation carry the deck transformations of a vertex to those of its
images. -/
theorem iterate_mem_decks (e : CG ≃g CG) (hmap : ∀ v, ∀ γ ∈ decks v, θ γ ∈ decks (e v)) {v : W}
    {γ : G} (hγ : γ ∈ decks v) : ∀ n : ℕ, (θ : G → G)^[n] γ ∈ decks ((e ^ n) v) := by
  intro n
  induction n with
  | zero => simpa using hγ
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', RelIso.mul_apply]
    exact hmap _ _ ih

variable [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
  [ContinuousConstSMul G X] [Nonempty D.Special]

/-- **The rate.** If the windows are covered after `N` steps, some vertex moves at the rate
`1 / N`. -/
theorem exists_div_sub_le_dist (P : D.IsIrreducible) {κ κ' : Type*} [Finite κ] [Finite κ']
    {r : κ → ℝ → X} {w : κ' → ℝ → X} (hr : IsProngBasis D r) (hw : IsProngBasis D.rotate w)
    (hG : CG.Connected) (e : CG ≃g CG) (hc : 1 < c) (hΦ : D.IsStretch Φ θ c)
    (hΦ' : D.IsStretch Φ.symm θ.symm c⁻¹) (hne : ∀ v, (decks v).Nonempty)
    (hmap : ∀ v, ∀ γ ∈ decks v, θ γ ∈ decks (e v))
    (hmap' : ∀ v, ∀ γ ∈ decks v, θ.symm γ ∈ decks (e.symm v))
    (hdisj : ∀ v w, CG.Adj v w → ∀ α ∈ decks v, ∀ β ∈ decks w, ∃ L L' : ℝ → X,
      Continuous L ∧ Continuous L' ∧ (∀ t, L (t + 1) = α • L t) ∧
        (∀ t, L' (t + 1) = β • L' t) ∧ ∀ a : G, Disjoint (range L) ((a • ·) '' range L'))
    (hsepar : ∀ v, ∀ γ ∈ decks v, ∃ l, D.IsHSeg l univ ∧ Separates γ (range l))
    {ε : ℝ} (hε : 0 < ε) (hdich : ∀ v, ∀ γ ∈ decks v, D.rotate.HLong γ ε ∨ D.HLong γ ε)
    (hbdd : ∀ v, ∃ H, ∀ γ ∈ decks v, ¬ D.HLong γ H)
    (hbdd' : ∀ v, ∃ H, ∀ γ ∈ decks v, ¬ D.rotate.HLong γ H)
    (hN : 0 < N) (hcov : CoversWindows D Φ c N) :
    ∃ (v : W) (b : ℝ), ∀ k : ℕ, (k : ℝ) / N - b ≤ CG.dist v ((e ^ k) v) := by
  have hc0 : 0 < c := one_pos.trans hc
  have hgrow : ∀ δ > (0 : ℝ), ∀ H, ∃ k : ℕ, H ≤ c ^ k * δ := fun δ hδ H => by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (H / δ) hc
    exact ⟨k, ((div_lt_iff₀ hδ).1 hk).le⟩
  have hΦr : D.rotate.IsStretch Φ.symm θ.symm c := inv_inv c ▸ hΦ'.rotate
  obtain ⟨R, hR⟩ := exists_mLong_of_hLong P hr
  obtain ⟨ε₁, hε₁, hlen⟩ := exists_hLong_of_mLong P hr hw
  set U := {v | ∃ γ ∈ decks v, MLong D γ}
  obtain ⟨v₀⟩ := hG.nonempty
  -- some vertex is in `U`, some is not
  obtain ⟨u, hu⟩ : U.Nonempty := by
    by_contra hU
    rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hU
    have hrot : ∀ v, ∀ γ ∈ decks v, D.rotate.HLong γ ε := fun v γ hγ =>
      (hdich v γ hγ).resolve_right fun h => by
        obtain ⟨k, hk⟩ := hgrow ε hε R
        obtain ⟨δ, hδ, hl⟩ := exists_hLong_pow hc0 hΦ e hmap hγ h k
        exact hU _ ⟨δ, hδ, hR δ (hl.mono hk)⟩
    obtain ⟨H, hH⟩ := hbdd' v₀
    obtain ⟨k, hk⟩ := hgrow ε hε H
    obtain ⟨γ, hγ⟩ := hne ((e ^ k) v₀)
    obtain ⟨δ, hδ, hl⟩ := exists_hLong_pow hc0 hΦr e.symm hmap' hγ (hrot _ γ hγ) k
    rw [show e.symm = e⁻¹ from rfl, inv_pow, ← RelIso.mul_apply, inv_mul_cancel, RelIso.coe_one,
      id] at hδ
    exact hH δ hδ (hl.mono hk)
  obtain ⟨v, hv⟩ : ∃ v, v ∉ U := by
    by_contra! hU
    obtain ⟨H, hH⟩ := hbdd v₀
    obtain ⟨k, hk⟩ := hgrow ε₁ hε₁ H
    obtain ⟨γ, hγ, hl⟩ := hU ((e ^ k)⁻¹ v₀)
    obtain ⟨δ, hδ, hl'⟩ := exists_hLong_pow hc0 hΦ e hmap hγ (hlen γ hl) k
    rw [← RelIso.mul_apply, mul_inv_cancel, RelIso.coe_one, id] at hδ
    exact hH δ hδ (hl'.mono hk)
  suffices hadj : ∀ u ∈ U, ∀ v, CG.Adj ((e ^ N) u) v → v ∈ U by
    obtain ⟨b, hb⟩ := exists_div_sub_le_dist_of_nesting hG hN
      (fun v ⟨γ, hγ, hl⟩ => ⟨θ γ, hmap v γ hγ, hl.stretch hc.le hΦ hΦ'⟩) (U := U) hadj hu hv
    exact ⟨u, b, hb⟩
  rintro v ⟨γ, hγ, l, m₀, m₁, a, hl, hm₀, hm₁, e₀, e₁, s₀, s₁, v₁, v₂, h1, h12, h2, hv₁, hv₂⟩ x hx
  obtain ⟨β, hβ⟩ := hne x
  refine ⟨β, hβ, by_contra fun hno => ?_⟩
  obtain ⟨l', hl', hsep'⟩ := hsepar x β hβ
  obtain ⟨p, mn, mp, h, bn, bp, hp, hsep, hwin, hbn, hbp, hbn0, hbp0, hmn, emn, hmp, emp, hbn',
    hbp'⟩ := exists_window P hr hw hsep'.not_isOfFinOrder hl' hsep' hno
  -- a crossing of the long leaf and its image through the window
  obtain ⟨y, hy, hym, hyno⟩ := exists_next P hr hw hl v₁
  have hya : y < a := (le_of_not_gt fun hlt => hyno v₂ ⟨h12, hlt⟩ hv₂).trans_lt h2
  obtain ⟨F, xl, xr, yb, yt, z, δ, hxl, hxr, hyb, hyt, hF, hFp, hz, hthrough⟩ :=
    hcov l p h v₁ y hl hp hwin hy hv₁ hym hyno bn bp hbn hbp
  obtain ⟨n₀, hn₀, en₀, t₀⟩ := exists_vleaf_iterate hc0.ne' hΦ hm₀ s₀ N
  obtain ⟨n₁, hn₁, en₁, t₁⟩ := exists_vleaf_iterate hc0.ne' hΦ hm₁ s₁ N
  obtain ⟨L, L', hL, hL', hLα, hLβ, hd⟩ :=
    hdisj _ _ hx _ (iterate_mem_decks e hmap hγ N) β hβ
  have hin : ∀ t ∈ Icc bn bp, ∃ s ∈ Ioo 0 (c ^ N * a),
      δ • F ((t : ℂ) + z * I) = (Φ : X → X)^[N] (l (s / c ^ N)) := fun t ht => by
    obtain ⟨s, hs, es⟩ := hthrough t ht
    have hcN : 0 < c ^ N := pow_pos hc0 N
    exact ⟨s, ⟨(mul_pos hcN h1).trans hs.1, hs.2.trans (mul_lt_mul_of_pos_left hya hcN)⟩, es⟩
  obtain ⟨k, hk⟩ := inter_nonempty_of_window P hp hsep hyb hyt hF hFp ⟨hbp0, hxr⟩ ⟨hxl, hbn0⟩
    hmp emp hmn emn hbp' hbn' (isHSeg_iterate hc0.ne' hΦ hl N) hn₀ hn₁ (a := c ^ N * a)
    (by simp [en₀, e₀]) (by simp [en₁, e₁, hc0.ne']) t₀ t₁ hz (δ := δ) hin hL hL' hLα hLβ
  exact Set.not_disjoint_iff_nonempty_inter.2 hk (hd k)

end StandardForms.CurveGraph
