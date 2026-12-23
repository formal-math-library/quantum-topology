/-
The exceptional slab of levels left by thin position.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.ExtremumArc
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Outermost

/-!
# A slab between two saddles of the band

Let a low level lie below a high one with only spanning levels between the extreme events `v`,
`w`. Either the knot improves, or the slab is exceptional: the height is regular on it, the knot
has no critical height in it, low arcs persist up to `v` and high arcs down to `w`, and each of
`v` and `w` is the value of one orbit of saddles of the band. The structure is invariant under a
change of sign of the height.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.IsSpanningLevel`
* `Manifold3.SeifertIsotopy.Thin.IsSaddleOrbit`
* `Manifold3.SeifertIsotopy.Thin.IsEventSlab`

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsEventSlab.exists_isSimpleBand`
* `Manifold3.SeifertIsotopy.Thin.isImprovable_or_isEventSlab`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Pointwise

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- Every arc of the level runs from one edge to the other. -/
def IsSpanningLevel (g : ℝ × ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ u : ℝ → ℝ × ℝ, IsBandArc g t u → (u (-1)).1 ≠ (u 1).1

/-- The translates of `z` are the only critical points with value `v` in the strip, and are
non-degenerate saddles inside it. -/
structure IsSaddleOrbit (g : ℝ × ℝ → ℝ) (v : ℝ) (z : ℝ × ℝ) : Prop where
  inside : |z.1| < 1
  value : g z = v
  critical : fderiv ℝ g z = 0
  nondegenerate : ∀ u, u ≠ 0 → ∃ u', fderiv ℝ (fderiv ℝ g) z u u' ≠ 0
  unique : ∀ y : ℝ × ℝ, |y.1| ≤ 1 → g y = v → fderiv ℝ g y = 0 →
    ∃ k : ℤ, y = z + (0, (k : ℝ))
  saddle : ¬IsLocalExtr g z

variable {g : ℝ × ℝ → ℝ} {t₀ t₁ p v d : ℝ} {z : ℝ × ℝ}
  {e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}

/-- A saddle orbit of the opposite height. -/
theorem IsSaddleOrbit.neg (h : IsSaddleOrbit g v z) :
    IsSaddleOrbit (fun y => -g y) (-v) z where
  inside := h.inside
  value := by rw [h.value]
  critical := by rw [fderiv_fun_neg, h.critical, neg_zero]
  nondegenerate u hu := by
    obtain ⟨u', hu'⟩ := h.nondegenerate u hu
    refine ⟨u', ?_⟩
    rw [show fderiv ℝ (fun y => -g y) = fun y => -fderiv ℝ g y from funext fun y => fderiv_fun_neg,
      fderiv_fun_neg]
    simpa using hu'
  unique y hy hv hd := h.unique y hy (neg_injective hv) (by rwa [fderiv_fun_neg, neg_eq_zero] at hd)
  saddle hx := h.saddle (by simpa using hx.neg)

/-- The centre of a saddle box is no extremum. -/
theorem IsMorseBox.not_isLocalExtr (hB : IsMorseBox g t₀ t₁ z e 1 (-1) d) :
    ¬IsLocalExtr g z := by
  have h0 : (0 : ℝ × ℝ) ∈ e.target := hB.center ▸ e.map_source hB.center_mem
  have hz : e.symm 0 = z := by rw [← hB.center, e.left_inv hB.center_mem]
  have hray : ∀ u : ℝ × ℝ, Tendsto (fun r : ℝ => r • u) (𝓝[>] 0) (𝓝 0) := fun u => by
    simpa using ((continuous_id.smul continuous_const).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) (f := fun r : ℝ => r • u)
  have hval : ∀ u : ℝ × ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 < r ∧ g (e.symm (r • u)) = g z + r ^ 2 * (u.1 ^ 2 - u.2 ^ 2) := fun u => by
    filter_upwards [self_mem_nhdsWithin, (hray u).eventually (e.open_target.mem_nhds h0)]
      with r hr ht
    refine ⟨hr, ?_⟩
    rw [hB.height _ (e.map_target ht), e.right_inv ht]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hlim : ∀ u : ℝ × ℝ, Tendsto (fun r : ℝ => e.symm (r • u)) (𝓝[>] 0) (𝓝 z) := fun u => by
    have := (e.continuousAt_symm h0).tendsto.comp (hray u)
    rwa [hz] at this
  rintro (hmin | hmax)
  · obtain ⟨r, ⟨hr, he⟩, hle⟩ :=
      ((hval (0, 1)).and ((hlim (0, 1)).eventually hmin)).exists
    simp only at he hle
    nlinarith [sq_pos_of_pos hr]
  · obtain ⟨r, ⟨hr, he⟩, hle⟩ :=
      ((hval (1, 0)).and ((hlim (1, 0)).eventually hmax)).exists
    simp only at he hle
    nlinarith [sq_pos_of_pos hr]

/-- Around a saddle orbit in a band there is a saddle box. -/
theorem IsSaddleOrbit.exists_isMorseBox (h : IsSaddleOrbit g v z)
    (hS : IsSimpleBand g t₀ t₁ p z) (hv : v ∈ Ioo t₀ t₁) :
    ∃ e d, IsMorseBox g t₀ t₁ z e 1 (-1) d := by
  obtain ⟨e, σ, τ, d, hB, heq | ⟨rfl, rfl⟩⟩ :=
    Thin.exists_isMorseBox hS h.inside (h.value ▸ hv) h.critical
  · refine absurd ?_ h.saddle
    subst heq
    rcases hB.sign_fst with rfl | rfl
    · exact Or.inl <| (e.open_source.eventually_mem hB.center_mem).mono fun y hy => by
        nlinarith [hB.height y hy, sq_nonneg (e y).1, sq_nonneg (e y).2]
    · exact Or.inr <| (e.open_source.eventually_mem hB.center_mem).mono fun y hy => by
        nlinarith [hB.height y hy, sq_nonneg (e y).1, sq_nonneg (e y).2]
  · exact ⟨e, d, hB⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- **The exceptional slab.** The levels `t ∈ [t₀, t₁]` are regular for the height, in `U` and
critical for the knot at none of its points. On the band there are low arcs below `v`, high arcs
above `w` and spanning arcs alone between, with an orbit of saddles at each of `v` and `w`. -/
structure IsEventSlab (h : M → ℝ) (γ : ℝ → M) (α : ℕ) (a : ℝ × ℝ → M) (U : Set ℝ)
    (t₀ v w t₁ : ℝ) : Prop where
  lower : t₀ < v
  lt : v < w
  upper : w < t₁
  subset : Icc t₀ t₁ ⊆ U
  range : Icc t₀ t₁ ⊆ range (h ∘ γ)
  regular : ∀ x, h x ∈ Icc t₀ t₁ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0
  knot : ∀ s, h (γ s) ∈ Icc t₀ t₁ → deriv (h ∘ γ) s ≠ 0
  finite : {t ∈ Icc t₀ t₁ | ¬IsRegularLevel (h ∘ a) t}.Finite
  outside : ∀ t ∈ Icc t₀ t₁, t < v ∨ w < t → IsRegularLevel (h ∘ a) t
  low_saddle : ∃ z, IsSaddleOrbit (h ∘ a) v z
  high_saddle : ∃ z, IsSaddleOrbit (h ∘ a) w z
  low_arc : ∀ t ∈ Ico t₀ v, HasLowArc (h ∘ a) (α : ℝ)⁻¹ t
  high_arc : ∀ t ∈ Ioc w t₁, HasLowArc (fun z => -(h ∘ a) z) (α : ℝ)⁻¹ (-t)
  spanning : ∀ t ∈ Ioo v w, IsRegularLevel (h ∘ a) t → IsSpanningLevel (h ∘ a) t

variable {h : M → ℝ} {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {U : Set ℝ} {w : ℝ}

/-- The slab of the opposite height. -/
theorem IsEventSlab.neg (hs : IsEventSlab h γ α a U t₀ v w t₁) :
    IsEventSlab (fun x => -h x) γ α a (-U) (-t₁) (-w) (-v) (-t₀) := by
  have hI : ∀ {t x y : ℝ}, t ∈ Icc (-y) (-x) → -t ∈ Icc x y := fun {t x y} ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨neg_lt_neg hs.upper, neg_lt_neg hs.lt, neg_lt_neg hs.lower,
    fun t ht => hs.subset (hI ht), fun t ht => ?_, fun x hx => ?_, fun s hs' => ?_, ?_,
    fun t ht hout => ?_, ?_, ?_, fun t ht => ?_, fun t ht => ?_, fun t ht hR u hu => ?_⟩
  · obtain ⟨s, hst⟩ := hs.range (hI ht)
    exact ⟨s, neg_eq_iff_eq_neg.2 hst⟩
  · exact mt (mfderiv_neg_eq_zero_iff x).1 (hs.regular x (by simpa using hI hx))
  · rw [show ((fun x => -h x) ∘ γ) = fun r => -(h ∘ γ) r from rfl, deriv.fun_neg, neg_ne_zero]
    exact hs.knot s (by simpa using hI hs')
  · exact (hs.finite.image Neg.neg).subset fun t ⟨ht, hn⟩ => ⟨-t,
      ⟨hI ht, fun hR => hn (by simpa [comp_def] using hR.neg)⟩, neg_neg t⟩
  · simpa [comp_def] using (hs.outside (-t) (hI ht)
      (hout.symm.imp (fun h' => by linarith) fun h' => by linarith)).neg
  · obtain ⟨z, hz⟩ := hs.high_saddle
    exact ⟨z, hz.neg⟩
  · obtain ⟨z, hz⟩ := hs.low_saddle
    exact ⟨z, hz.neg⟩
  · simpa [comp_def] using hs.high_arc (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · simpa [comp_def] using hs.low_arc (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · exact hs.spanning (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      (by simpa [comp_def] using hR.neg) u (by simpa [comp_def] using hu.neg)

/-- Next to the two saddle values the levels between are regular. -/
theorem IsEventSlab.exists_regular_near (hs : IsEventSlab h γ α a U t₀ v w t₁) :
    ∃ ε > 0, v + ε < w - ε ∧
      ∀ t, t ∈ Ioc v (v + ε) ∨ t ∈ Ico (w - ε) w → IsRegularLevel (h ∘ a) t := by
  set S := {t ∈ Icc t₀ t₁ | ¬IsRegularLevel (h ∘ a) t}
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ S, (v < x → v + ε < x) ∧ (x < w → x < w - ε) := by
    refine hs.finite.eventually_all.2 fun x _ => ?_
    have hlt : ∀ c : ℝ, 0 < c → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < c := fun c hc =>
      nhdsWithin_le_nhds (eventually_lt_nhds hc)
    rcases le_or_gt x v with h₁ | h₁ <;> rcases le_or_gt w x with h₂ | h₂
    · exact Eventually.of_forall fun ε => ⟨fun h' => by linarith, fun h' => by linarith⟩
    · filter_upwards [hlt (w - x) (sub_pos.2 h₂)] with ε he
      exact ⟨fun h' => by linarith, fun _ => by linarith⟩
    · filter_upwards [hlt (x - v) (sub_pos.2 h₁)] with ε he
      exact ⟨fun _ => by linarith, fun h' => by linarith⟩
    · filter_upwards [hlt (x - v) (sub_pos.2 h₁), hlt (w - x) (sub_pos.2 h₂)] with ε he he'
      exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  obtain ⟨ε, hε, ⟨hpos, hhalf⟩⟩ := (hev.and (Ioo_mem_nhdsGT
    (show (0 : ℝ) < (w - v) / 2 by linarith [hs.lt]))).exists
  have := hs.lower
  have := hs.upper
  refine ⟨ε, hpos, by linarith, fun t ht => ?_⟩
  by_contra hn
  rcases ht with ht | ht
  · have hmem : t ∈ S := ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hn⟩
    linarith [(hε t hmem).1 ht.1, ht.2]
  · have hmem : t ∈ S := ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hn⟩
    linarith [(hε t hmem).2 ht.2, ht.1]

variable [IsManifold (𝓡 3) ∞ M] (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (B : IsBandMap γ α a)
  (G : IsGeneralPosition h γ a)
include hh B G

omit [IsManifold (𝓡 3) ∞ M] in
/-- **A band around one critical orbit.** Two levels without events, between which the knot has
none and the band at most the value of the critical point `z`, bound a simple band around it. -/
theorem isSimpleBand_of_one_orbit {x y : ℝ} (hxy : x < y) (hx : x ∉ eventValues h γ a)
    (hy : y ∉ eventValues h γ a)
    (hcrit : ∀ u : ℝ × ℝ, |u.1| ≤ 1 → h (a u) ∈ Icc x y →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a u) ≠ 0)
    (hknot : ∀ s, h (γ s) ∈ Icc x y → deriv (h ∘ γ) s ≠ 0) (hz : |z.1| < 1)
    (hzI : h (a z) ∈ Icc x y) (hd : fderiv ℝ (h ∘ a) z = 0)
    (hone : ∀ r ∈ Icc x y, r ∈ eventValues h γ a → r = h (a z)) :
    IsSimpleBand (h ∘ a) x y (α : ℝ)⁻¹ z := by
  obtain ⟨z₀, hS, -⟩ := exists_isSimpleBand hh B G hxy hx hy hcrit hknot hone
  exact ⟨hS.low, hS.high, hS.lt, hS.edge, hS.period_pos, hS.period_le, hS.edge_period,
    fun u hu huI hud => G.band_separated z u hz hu hd hud (hcrit z hz.le hzI) (hcrit u hu.le huI)
      (hone _ huI (B.band_mem_eventValues hh hu.le hud)).symm,
    fun _ _ => (G.band_morse z hz.le hd).2⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The slab bounds simple bands around its lower saddle, which reach just above it. -/
theorem IsEventSlab.exists_isSimpleBand (hs : IsEventSlab h γ α a U t₀ v w t₁) :
    ∃ z, IsSaddleOrbit (h ∘ a) v z ∧ ∃ ε > 0, v + ε < w ∧
      ∀ t ∈ Ico t₀ v, ∀ t' ∈ Ioc v (v + ε), IsSimpleBand (h ∘ a) t t' (α : ℝ)⁻¹ z := by
  obtain ⟨z, hz⟩ := hs.low_saddle
  obtain ⟨ε, hε, hsep, hreg⟩ := hs.exists_regular_near
  refine ⟨z, hz, ε, hε, by linarith, fun t ht t' ht' => ?_⟩
  have hzv : h (a z) = v := hz.value
  have := hs.lower
  have := hs.upper
  have hsub : Icc t t' ⊆ Icc t₀ t₁ := Icc_subset_Icc ht.1 (by linarith [ht'.2])
  have hR : ∀ r ∈ Icc t t', r ≠ v → IsRegularLevel (h ∘ a) r := fun r hr hne => by
    rcases hne.lt_or_gt with hlt | hlt
    · exact hs.outside r (hsub hr) (Or.inl hlt)
    · exact hreg r (Or.inl ⟨hlt, hr.2.trans ht'.2⟩)
  have htt' : t < t' := ht.2.trans ht'.1
  exact isSimpleBand_of_one_orbit hh B G htt'
    (B.notMem_eventValues hh (hR t (left_mem_Icc.2 htt'.le) ht.2.ne))
    (B.notMem_eventValues hh (hR t' (right_mem_Icc.2 htt'.le) ht'.1.ne'))
    (fun u _ hu => hs.regular _ (hsub hu)) (fun s hs' => hs.knot s (hsub hs')) hz.inside
    (hzv ▸ ⟨ht.2.le, ht'.1.le⟩) hz.critical fun r hr hrE =>
      by_contra fun hne => B.notMem_eventValues hh (hR r hr (hzv ▸ hne)) hrE

variable (hcrit : ∀ u : ℝ × ℝ, |u.1| ≤ 1 → h (a u) ∈ range (h ∘ γ) →
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a u) ≠ 0)
  (hU : ∀ t ∈ range (h ∘ γ), t ∉ U → t ∈ h '' {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = 0})
include hcrit hU

omit hh B [IsManifold (𝓡 3) ∞ M] in
/-- The events at the heights of the knot lie in `U`, which holds all regular values there. -/
theorem IsGeneralPosition.eventValues_subset {t : ℝ} (ht : t ∈ range (h ∘ γ))
    (htE : t ∈ eventValues h γ a) : t ∈ U := by
  by_contra htU
  have hcv := hU t ht htU
  rcases htE with ⟨u, ⟨hu, hd⟩, rfl⟩ | ⟨s, ⟨-, hd⟩, rfl⟩
  · have hu' : |u.1| ≤ 1 := abs_le.2 hu.1
    exact G.band_value u (G.band_morse u hu' hd).1 hd (hcrit u hu' ht) hcv
  · exact G.knot_value s hd hcv

variable (hUfin : (range (h ∘ γ) \ U).Finite)
include hUfin

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The event which stops a low arc.** If low arcs rise to `v` and none is found just above it,
a low and a high arc meet at one level or `v` is the value of one orbit of saddles alone. -/
theorem IsBandMap.exists_meet_or_saddleOrbit (h₀v : t₀ < v) (hvw : v < w)
    (hrange : Icc t₀ w ⊆ range (h ∘ γ))
    (hout : ∀ t ∈ Ico t₀ v, t ∈ U ∧ IsRegularLevel (h ∘ a) t)
    (hL : HasLowArc (h ∘ a) (α : ℝ)⁻¹ t₀)
    (hnone : ∀ t ∈ Ioo v w, t ∈ U → IsRegularLevel (h ∘ a) t →
      ¬HasLowArc (h ∘ a) (α : ℝ)⁻¹ t) :
    (∃ t ∈ U, IsRegularLevel (h ∘ a) t ∧ HasLowArc (h ∘ a) (α : ℝ)⁻¹ t ∧
        HasLowArc (fun u => -(h ∘ a) u) (α : ℝ)⁻¹ (-t)) ∨
      v ∈ U ∧ (∀ s, h (γ s) = v → deriv (h ∘ γ) s ≠ 0) ∧ (∃ z, IsSaddleOrbit (h ∘ a) v z) ∧
        ∀ t ∈ Ico t₀ v, HasLowArc (h ∘ a) (α : ℝ)⁻¹ t := by
  have hX := (B.finite_eventValues hh G).1.union hUfin
  have hbelow : ∀ r ∈ Ico t₀ v, r ∉ eventValues h γ a := fun r hr =>
    B.notMem_eventValues hh (hout r hr).2
  have hlow : ∀ t ∈ Ico t₀ v, HasLowArc (h ∘ a) (α : ℝ)⁻¹ t := fun t ht =>
    B.hasLowArc_rise hh G ht.1
      (fun u hu hI => hcrit u hu (hrange ⟨hI.1, (hI.2.trans ht.2.le).trans hvw.le⟩))
      (fun r hr => hbelow r ⟨hr.1, hr.2.trans_lt ht.2⟩) hL
  -- just above `v` there is no further event, and no low arc
  obtain ⟨y, hy, hyI⟩ : ∃ y, (∀ r ∈ eventValues h γ a ∪ (range (h ∘ γ) \ U), v < r → y < r) ∧
      y ∈ Ioo v w := by
    refine ((hX.eventually_all.2 fun r _ => ?_).and (Ioo_mem_nhdsGT hvw)).exists
    by_cases hr : v < r
    · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hr)] with y hy _ using hy
    · exact Eventually.of_forall fun y h' => absurd h' hr
  have hyw : Icc t₀ y ⊆ Icc t₀ w := Icc_subset_Icc_right hyI.2.le
  have hgood : ∀ r ∈ Ioc v y, r ∈ U ∧ r ∉ eventValues h γ a := fun r hr =>
    ⟨by_contra fun hn => (hy r (Or.inr ⟨hrange (hyw ⟨(h₀v.trans hr.1).le, hr.2⟩), hn⟩) hr.1).not_ge
      hr.2, fun hE => (hy r (Or.inl hE) hr.1).not_ge hr.2⟩
  have hstop : ∀ r ∈ Ioc v y, ¬HasLowArc (h ∘ a) (α : ℝ)⁻¹ r := fun r hr =>
    hnone r ⟨hr.1, hr.2.trans_lt hyI.2⟩ (hgood r hr).1
      (B.isRegularLevel_of_notMem hh (hgood r hr).2)
  have hone : ∀ r ∈ Icc t₀ y, r ∈ eventValues h γ a → r = v := fun r hr hE => by
    rcases lt_trichotomy r v with hlt | heq | hgt
    · exact absurd hE (hbelow r ⟨hr.1, hlt⟩)
    · exact heq
    · exact absurd hE (hgood r ⟨hgt, hr.2⟩).2
  have hcI : ∀ u : ℝ × ℝ, |u.1| ≤ 1 → h (a u) ∈ Icc t₀ y →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a u) ≠ 0 := fun u hu hI => hcrit u hu (hrange (hyw hI))
  have hy₀ : t₀ < y := h₀v.trans hyI.1
  have hvE : v ∈ eventValues h γ a := by_contra fun hv =>
    hstop y (right_mem_Ioc.2 hyI.1) (B.hasLowArc_rise hh G hy₀.le hcI
      (fun r hr hE => hv (hone r hr hE ▸ hE)) hL)
  have hvU : v ∈ U := G.eventValues_subset hcrit hU (hrange ⟨h₀v.le, hvw.le⟩) hvE
  by_cases hcase : ∃ s, h (γ s) = v ∧ deriv (h ∘ γ) s = 0
  · obtain ⟨s, rfl, hds⟩ := hcase
    have hc : ContinuousAt (h ∘ γ) s :=
      (hh.continuous.comp B.knot_smooth.continuous).continuousAt
    rcases lt_or_gt_of_ne (G.knot_morse s hds) with hneg | hpos
    · obtain ⟨t, hhigh, htI⟩ := ((eventually_hasLowArc_of_isLocalMax hh B G
        (isLocalMax_of_deriv_deriv_neg hneg hds hc)).and (Ioo_mem_nhdsLT h₀v)).exists
      have ht : t ∈ Ico t₀ (h (γ s)) := Ioo_subset_Ico_self htI
      exact Or.inl ⟨t, (hout t ht).1, (hout t ht).2, hlow t ht, hhigh⟩
    · obtain ⟨t, hl, htI⟩ := ((eventually_hasLowArc_of_isLocalMin hh B G
        (isLocalMin_of_deriv_deriv_pos hpos hds hc)).and (Ioc_mem_nhdsGT hyI.1)).exists
      exact absurd hl (hstop t htI)
  simp only [not_exists, not_and] at hcase
  obtain ⟨z, hz, hzd, hzv⟩ : ∃ z : ℝ × ℝ, |z.1| < 1 ∧ fderiv ℝ (h ∘ a) z = 0 ∧ h (a z) = v := by
    rcases id hvE with ⟨z, ⟨hz, hd⟩, hzv⟩ | ⟨s, ⟨-, hd⟩, hsv⟩
    · exact ⟨z, (G.band_morse z (abs_le.2 hz.1) hd).1, hd, hzv⟩
    · exact absurd hd (hcase s hsv)
  refine Or.inr ⟨hvU, hcase, ⟨z, hz, hzv, hzd, (G.band_morse z hz.le hzd).2,
    fun u hu huv hud => ?_, fun hext => ?_⟩, hlow⟩
  · have hrv : v ∈ range (h ∘ γ) := hrange ⟨h₀v.le, hvw.le⟩
    exact G.band_separated z u hz (G.band_morse u hu hud).1 hzd hud
      (hcrit z hz.le (hzv.symm ▸ hrv)) (hcrit u hu ((show h (a u) = v from huv).symm ▸ hrv))
      (hzv.trans huv.symm)
  -- a low arc survives an extremum
  have hS : IsSimpleBand (h ∘ a) t₀ y (α : ℝ)⁻¹ z := isSimpleBand_of_one_orbit hh B G hy₀
    (hbelow t₀ (left_mem_Ico.2 h₀v)) (hgood y (right_mem_Ioc.2 hyI.1)).2 hcI
    (fun s hs hd => hcase s (hone _ hs (B.knot_mem_eventValues hd)) hd) hz
    (hzv.symm ▸ ⟨h₀v.le, hyI.1.le⟩) hzd (hzv.symm ▸ hone)
  obtain ⟨e, σ, τ, d, hB, heq | ⟨rfl, rfl⟩⟩ :=
    Thin.exists_isMorseBox hS hz (hzv.symm ▸ ⟨h₀v, hyI.1⟩ : h (a z) ∈ Ioo t₀ y) hzd
  swap
  · exact hB.not_isLocalExtr hext
  obtain ⟨c, A, C, u₀, hu₀, -⟩ := hL
  obtain ⟨ε₁, hε₁, -, -, hreg₁⟩ := hB.exists_push hS
  obtain ⟨ε₂, hε₂, -, -, hreg₂⟩ := hB.neg.exists_push hS.neg
  have hzI : h (a z) ∈ Ioo t₀ y := hzv.symm ▸ ⟨h₀v, hyI.1⟩
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  obtain ⟨P, Q, hr⟩ := hS.exists_pushed hB hu₀ (ε := min ε₁ ε₂) fun s hs => by
    obtain ⟨h₁, h₂, h₃⟩ := push_segment_mem hzI.1 ⟨hε, min_le_left _ _⟩ hs
    exact hreg₁ _ h₁ _ h₂ h₃
  obtain ⟨u, hu, hua, hub⟩ := hr.arc
  obtain ⟨P', Q', u', hu', hshort, -⟩ := hS.exists_side_top_of_not_touches hB (fun s hs => by
      obtain ⟨h₁, h₂, h₃⟩ := push_segment_mem (neg_lt_neg hzI.2) ⟨hε, min_le_right _ _⟩ hs
      exact hreg₂ _ h₁ _ h₂ h₃) hr hu₀.lt hu hua hub
    (hB.not_touches hS.low.period heq hu)
  exact hstop y (right_mem_Ioc.2 hyI.1) ⟨c, P', Q', u', hu', hshort⟩

variable [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M]
  (o : Manifold.Orientation (𝓡 3) M)
  (hcommon : ∀ t ∈ U, IsRegularLevel (h ∘ a) t → ∀ e e' μ μ' A B A' B' w w',
    (∀ u : ℝ, a (e, (α : ℝ)⁻¹ * u + μ) = γ u) → (∀ u : ℝ, a (e', (α : ℝ)⁻¹ * u + μ') = γ u) →
    IsSideArc (h ∘ a) t e ((α : ℝ)⁻¹ * A + μ) ((α : ℝ)⁻¹ * B + μ) w →
    IsSideArc (fun z => -(h ∘ a) z) (-t) e' ((α : ℝ)⁻¹ * A' + μ') ((α : ℝ)⁻¹ * B' + μ') w' →
    B < A + 1 → B' < A' + 1 → ∀ x ∈ Icc A B, ∀ y ∈ Icc A' B', ∀ k : ℤ, x = y + k →
    IsImprovable h γ U)
  (hUreg : ∀ t ∈ U, ∀ x, h x = t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
  (hbetween : ∀ t t', t < t' → t ∈ U → t' ∈ U → t ∈ range (h ∘ γ) → t' ∈ range (h ∘ γ) →
    IsRegularLevel (h ∘ a) t → IsRegularLevel (h ∘ a) t' → IsSpanningLevel (h ∘ a) t →
    IsSpanningLevel (h ∘ a) t' → Icc t t' ⊆ U)
include o hcommon hUreg hbetween

/-- **Spanning levels between two events** improve the knot or form an exceptional slab. The
values of the knot outside `U` are critical values of the height, finitely many, and none lies
between two spanning levels. -/
theorem isImprovable_or_isEventSlab {w : ℝ} (h₀v : t₀ < v) (hvw : v < w) (hw₁ : w < t₁)
    (hL : HasLowArc (h ∘ a) (α : ℝ)⁻¹ t₀)
    (hH : HasLowArc (fun z => -(h ∘ a) z) (α : ℝ)⁻¹ (-t₁))
    (hout : ∀ t ∈ Icc t₀ t₁, t < v ∨ w < t → t ∈ U ∧ IsRegularLevel (h ∘ a) t)
    (hnone : ∀ t ∈ Ioo v w, t ∈ U → IsRegularLevel (h ∘ a) t →
      ¬HasLowArc (h ∘ a) (α : ℝ)⁻¹ t ∧ ¬HasLowArc (fun z => -(h ∘ a) z) (α : ℝ)⁻¹ (-t)) :
    IsImprovable h γ U ∨ IsEventSlab h γ α a U t₀ v w t₁ := by
  have hrange : Icc t₀ t₁ ⊆ range (h ∘ γ) := by
    refine (isPreconnected_range (hh.continuous.comp B.knot_smooth.continuous)).Icc_subset ?_ ?_
    · obtain ⟨c, A, C, u, hu, -⟩ := hL
      obtain ⟨μ, hμ⟩ := B.exists_edge_height hh hu.abs_edge
      exact ⟨_, (hμ A).1.symm.trans hu.apply_ends.1⟩
    · obtain ⟨c, A, C, u, hu, -⟩ := hH
      obtain ⟨μ, hμ⟩ := B.exists_edge_height hh hu.abs_edge
      exact ⟨_, (hμ A).1.symm.trans (neg_injective hu.apply_ends.1)⟩
  have hsub : Icc t₀ w ⊆ Icc t₀ t₁ := Icc_subset_Icc_right hw₁.le
  -- the event at `v`, and the one at `w` for the opposite height
  rcases B.exists_meet_or_saddleOrbit hh G hcrit hU hUfin h₀v hvw (hsub.trans hrange)
    (fun t ht => hout t ⟨ht.1, (ht.2.trans (hvw.trans hw₁)).le⟩ (Or.inl ht.2)) hL
    (fun t ht htU htR => (hnone t ht htU htR).1) with
    ⟨t, htU, htR, hl, hhi⟩ | ⟨hvU, hkv, hsv, hlv⟩
  · exact Or.inl (isImprovable_of_lowArc_of_highArc hh B G o hcommon hcrit htU htR hl hhi)
  have hmf := mfderiv_neg_eq_zero_iff (h := h)
  rcases B.exists_meet_or_saddleOrbit (h := fun x => -h x) (U := -U) (t₀ := -t₁) (v := -w)
    (w := -v) hh.neg G.neg
    (fun u hu ⟨s, hs⟩ => mt (hmf _).1 (hcrit u hu ⟨s, neg_injective hs⟩))
    (fun t ⟨s, hs⟩ htU => by
      obtain ⟨x, hx, hxt⟩ := hU (-t) ⟨s, neg_eq_iff_eq_neg.1 hs⟩ htU
      exact ⟨x, (hmf x).2 hx, by simp [hxt]⟩)
    ((hUfin.preimage neg_injective.injOn).subset fun t ⟨⟨s, hs⟩, htU⟩ =>
      ⟨⟨s, by simp [← hs]⟩, htU⟩)
    (neg_lt_neg hw₁) (neg_lt_neg hvw)
    (fun t ht => by
      obtain ⟨s, hs⟩ := hrange (show -t ∈ Icc t₀ t₁ from
        ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      exact ⟨s, by simp [show h (γ s) = -t from hs]⟩)
    (fun t ht => by
      obtain ⟨h1, h2⟩ := hout (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        (Or.inr (by linarith [ht.2]))
      exact ⟨h1, by simpa [comp_def] using h2.neg⟩)
    (by simpa [comp_def] using hH)
    (fun t ht htU htR hl => (hnone (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ htU
      (by simpa [comp_def] using htR.neg)).2 (by simpa [comp_def] using hl)) with
    ⟨t, htU, htR, hl, hhi⟩ | ⟨hwU, hkw, ⟨zw, hsw⟩, hlw⟩
  · exact Or.inl (isImprovable_of_lowArc_of_highArc hh B G o hcommon hcrit (t := -t) htU
      (by simpa [comp_def] using htR.neg) (by simpa [comp_def] using hhi)
      (by simpa [comp_def] using hl))
  right
  have hsw' : IsSaddleOrbit (h ∘ a) w zw := by simpa [comp_def] using hsw.neg
  have hoff : ∀ x, ∀ᶠ t in 𝓝[>] x, t ∉ eventValues h γ a ∪ (range (h ∘ γ) \ U) := fun x =>
    (((B.finite_eventValues hh G).1.union hUfin).eventually_cofinite_notMem).filter_mono
      ((nhdsGT_le_nhdsNE x).trans (nhdsNE_le_cofinite x))
  have hoff' : ∀ x, ∀ᶠ t in 𝓝[<] x, t ∉ eventValues h γ a ∪ (range (h ∘ γ) \ U) := fun x =>
    (((B.finite_eventValues hh G).1.union hUfin).eventually_cofinite_notMem).filter_mono
      ((nhdsLT_le_nhdsNE x).trans (nhdsNE_le_cofinite x))
  have hmid : ∀ t ∈ Ioo v w, t ∈ Icc t₀ t₁ := fun t ht =>
    ⟨(h₀v.trans ht.1).le, (ht.2.trans hw₁).le⟩
  have hfree : ∀ t ∈ Ioo v w, t ∉ eventValues h γ a ∪ (range (h ∘ γ) \ U) →
      t ∈ U ∧ IsRegularLevel (h ∘ a) t := fun t ht htX =>
    ⟨by_contra fun hn => htX (Or.inr ⟨hrange (hmid t ht), hn⟩),
      B.isRegularLevel_of_notMem hh fun hE => htX (Or.inl hE)⟩
  have hspan : ∀ t ∈ Ioo v w, t ∈ U → IsRegularLevel (h ∘ a) t →
      IsSpanningLevel (h ∘ a) t := fun t ht htU htR u hu hret => by
    obtain ⟨c, P, Q, z, hlt, hz | hz⟩ := IsBandArc.exists_isSideArc htR
      (inv_pos.2 (Nat.cast_pos.2 (by have := B.two_le; omega : 0 < α)))
      (B.height_edge_add_period hh) hu hret
    · exact (hnone t ht htU htR).1 ⟨c, P, Q, z, hz, by linarith⟩
    · exact (hnone t ht htU htR).2 ⟨c, P, Q, z, hz, by linarith⟩
  -- all the levels are in `U`
  have hIU : Icc t₀ t₁ ⊆ U := fun x hx => by
    rcases lt_trichotomy x v with hxv | rfl | hvx
    · exact (hout x hx (Or.inl hxv)).1
    · exact hvU
    rcases lt_trichotomy x w with hxw | rfl | hwx
    · obtain ⟨t, htX, htI⟩ := ((hoff v).and (Ioo_mem_nhdsGT hvx)).exists
      obtain ⟨t', ht'X, ht'I⟩ := ((hoff x).and (Ioo_mem_nhdsGT hxw)).exists
      have ht : t ∈ Ioo v w := ⟨htI.1, htI.2.trans hxw⟩
      have ht' : t' ∈ Ioo v w := ⟨hvx.trans ht'I.1, ht'I.2⟩
      obtain ⟨h1, h2⟩ := hfree t ht htX
      obtain ⟨h1', h2'⟩ := hfree t' ht' ht'X
      exact hbetween t t' (htI.2.trans ht'I.1) h1 h1' (hrange (hmid t ht))
        (hrange (hmid t' ht')) h2 h2' (hspan t ht h1 h2) (hspan t' ht' h1' h2')
        ⟨htI.2.le, ht'I.1.le⟩
    · simpa using hwU
    · exact (hout x hx (Or.inr hwx)).1
  refine ⟨h₀v, hvw, hw₁, hIU, hrange, fun x hx => hUreg _ (hIU hx) x rfl, fun s hs hd => ?_, ?_,
    fun t ht ht' => (hout t ht ht').2, hsv, ⟨zw, hsw'⟩, hlv, fun t ht => ?_,
    fun t ht htR => hspan t ht (hIU (hmid t ht)) htR⟩
  · have houtE : h (γ s) < v ∨ w < h (γ s) → False := fun h' =>
      B.notMem_eventValues hh (hout _ hs h').2 (B.knot_mem_eventValues hd)
    rcases lt_trichotomy (h (γ s)) v with h1 | h1 | h1
    · exact houtE (Or.inl h1)
    · exact hkv s h1 hd
    rcases lt_trichotomy (h (γ s)) w with h2 | h2 | h2
    swap
    · refine hkw s (congrArg Neg.neg h2) ?_
      rw [show ((fun x => -h x) ∘ γ) = fun r => -(h ∘ γ) r from rfl, deriv.fun_neg, hd, neg_zero]
    swap
    · exact houtE (Or.inr h2)
    have hc : ContinuousAt (h ∘ γ) s :=
      (hh.continuous.comp B.knot_smooth.continuous).continuousAt
    rcases lt_or_gt_of_ne (G.knot_morse s hd) with hneg | hpos
    · obtain ⟨t, ⟨hhi, htI⟩, htX⟩ := (((eventually_hasLowArc_of_isLocalMax hh B G
        (isLocalMax_of_deriv_deriv_neg hneg hd hc)).and (Ioo_mem_nhdsLT h1)).and (hoff' _)).exists
      have ht : t ∈ Ioo v w := ⟨htI.1, htI.2.trans h2⟩
      exact (hnone t ht (hfree t ht htX).1 (hfree t ht htX).2).2 hhi
    · obtain ⟨t, ⟨hl, htI⟩, htX⟩ := (((eventually_hasLowArc_of_isLocalMin hh B G
        (isLocalMin_of_deriv_deriv_pos hpos hd hc)).and (Ioo_mem_nhdsGT h2)).and (hoff _)).exists
      have ht : t ∈ Ioo v w := ⟨h1.trans htI.1, htI.2⟩
      exact (hnone t ht (hfree t ht htX).1 (hfree t ht htX).2).1 hl
  · exact (B.finite_eventValues hh G).1.subset fun t ⟨_, hn⟩ =>
      by_contra fun hE => hn (B.isRegularLevel_of_notMem hh hE)
  · simpa [comp_def] using hlw (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

end Manifold3.SeifertIsotopy.Thin
