/-
Carrying one collar of an end to another by a motion.
-/
import Canon.Lemmas.DecompositionSpace.BingWhitehead.Isotopy
import Canon.Lemmas.OrientedStratified.Collar
import Canon.Lemmas.Surface.OpenSmoothing

/-!
# Exchange of collars

Two collars of one end of a compact space, with the same slice at the end, are carried to each other
near the end by a motion of the space.  The part of the first collar up to a height `r` is moved
onto that of the second, and the rest of the space is first spread out along the first collar and
then pushed in along the second one.  So the motion keeps all pieces of the space in which both
collars run along the half lines.

## Main definitions

* `OrientedStratified.exchange`: the map at the height `r`.

## Main results

* `OrientedStratified.exists_isMotionIn_collar`: the motion near one end.
* `OrientedStratified.Bord.exists_isotopy_collar`: a homeomorphism of stratified bordisms that
  agrees with the parametrisations of the two ends respects the collars after an isotopy.
-/

open Set Function Topology Filter DecompositionSpace
open scoped unitInterval

noncomputable section

universe u

/-- A motion of a compact space is an isotopy. -/
theorem Surface.IsMotionIn.exists_slice_eq {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {U : Set X} {T : I → X → X} (h : Surface.IsMotionIn U T) :
    ∃ Φ : SupportedIsotopy X U, ∀ s x, Φ.slice s x = T s x := by
  have hb : Bijective fun q : I × X => (q.1, T q.1 q.2) :=
    ⟨fun q r hqr => by
      obtain ⟨s, x⟩ := q
      obtain ⟨t, y⟩ := r
      obtain ⟨rfl, hxy⟩ := Prod.mk.inj hqr
      exact Prod.ext rfl ((h.bijective s).1 hxy),
    fun q => ((h.bijective q.1).2 q.2).imp' (Prod.mk q.1) fun x hx => Prod.ext rfl hx⟩
  let A : I × X ≃ₜ I × X :=
    (continuous_fst.prodMk h.continuous).homeoOfEquivCompactToT2 (f := .ofBijective _ hb)
  exact ⟨⟨A, fun _ => rfl, fun x => Prod.ext rfl (h.zero x), fun s x hx => Prod.ext rfl
    (h.off s x hx)⟩, fun _ _ => rfl⟩

namespace OrientedStratified

variable {M X : Type*}

open scoped Classical in
/-- The points of the collar `c` are moved to the collar `c'`, at the place on their half line given
by `f`; other points are fixed. -/
def slide (c c' : M × (Ici 0 : Set ℝ) → X) (f : (Ici 0 : Set ℝ) → (Ici 0 : Set ℝ)) (p : X) : X :=
  if h : ∃ q, c q = p then c' (h.choose.1, f h.choose.2) else p

variable {c c' : M × (Ici 0 : Set ℝ) → X} {f : (Ici 0 : Set ℝ) → (Ici 0 : Set ℝ)}

theorem slide_apply (hc : Injective c) (q) : slide c c' f (c q) = c' (q.1, f q.2) := by
  have h : ∃ q', c q' = c q := ⟨q, rfl⟩
  rw [slide, dif_pos h, hc h.choose_spec]

theorem slide_of_notMem {p : X} (hp : p ∉ range c) : slide c c' f p = p :=
  dif_neg hp

/-- The places `t ≥ r` of a half line are spread over all of it. -/
def spread (r : ℝ) (t : (Ici 0 : Set ℝ)) : (Ici 0 : Set ℝ) :=
  ⟨max 0 (min (t : ℝ) (3 / 2 * (t - r))), mem_Ici.2 (le_max_left _ _)⟩

/-- All places of a half line are pushed to the places `t ≥ r`. -/
def push (r : ℝ) (t : (Ici 0 : Set ℝ)) : (Ici 0 : Set ℝ) :=
  ⟨max (t : ℝ) (r + 2 / 3 * t), mem_Ici.2 (le_max_of_le_left t.2)⟩

theorem spread_push (r : ℝ) (t : (Ici 0 : Set ℝ)) : spread r (push r t) = t := by
  have ht : (0 : ℝ) ≤ t := t.2
  apply Subtype.ext
  simp only [spread, push]
  rcases le_total (t : ℝ) (r + 2 / 3 * t) with h | h
  · rw [max_eq_right h, min_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_left h, min_eq_left (by linarith), max_eq_right ht]

theorem push_spread {r : ℝ} {t : (Ici 0 : Set ℝ)} (ht : r ≤ t) : push r (spread r t) = t := by
  have ht0 : (0 : ℝ) ≤ t := t.2
  apply Subtype.ext
  simp only [spread, push]
  rcases le_total (t : ℝ) (3 / 2 * (t - r)) with h | h
  · rw [min_eq_left h, max_eq_right ht0, max_eq_left (by linarith)]
  · rw [min_eq_right h, max_eq_right (show (0 : ℝ) ≤ 3 / 2 * (t - r) by linarith),
      max_eq_right (by linarith)]
    ring

theorem spread_of_le {r : ℝ} {t : (Ici 0 : Set ℝ)} (ht : 3 * r ≤ t) : spread r t = t := by
  have ht0 : (0 : ℝ) ≤ t := t.2
  apply Subtype.ext
  simp only [spread]
  rw [min_eq_left (by linarith), max_eq_right ht0]

theorem push_of_le {r : ℝ} {t : (Ici 0 : Set ℝ)} (ht : 3 * r ≤ t) : push r t = t := by
  apply Subtype.ext
  simp only [push]
  rw [max_eq_left (by linarith)]

open scoped Classical in
/-- The collar `c` is moved onto the collar `c'` up to the height `r`, and what is above is spread
out along `c` and pushed in along `c'`. -/
def exchange (c c' : M × (Ici 0 : Set ℝ) → X) (r : ℝ) (p : X) : X :=
  if ∃ q, c q = p ∧ (q.2 : ℝ) ≤ r then slide c c' id p
    else slide c' c' (push r) (slide c c (spread r) p)

theorem exchange_apply (hc : Injective c) {r : ℝ} {q} (hq : (q.2 : ℝ) ≤ r) :
    exchange c c' r (c q) = c' q := by
  rw [exchange, if_pos ⟨q, rfl, hq⟩, slide_apply hc]
  rfl

theorem exchange_of_le (hc : Injective c) (hc' : Injective c')
    (h0 : ∀ y, c (y, halfLineZero) = c' (y, halfLineZero)) {r : ℝ} (hr : 0 ≤ r) {p : X}
    (hp : ∀ q, c q = p → r ≤ q.2) :
    exchange c c' r p = slide c' c' (push r) (slide c c (spread r) p) := by
  rw [exchange]
  split_ifs with h
  · obtain ⟨⟨y, t⟩, rfl, hq⟩ := h
    have ht : (t : ℝ) = r := le_antisymm hq (hp _ rfl)
    have hs : spread r t = halfLineZero := Subtype.ext (by simp [spread, ht, halfLineZero, hr])
    have hs' : push r halfLineZero = t := Subtype.ext (by simp [push, ht, halfLineZero, hr])
    rw [slide_apply hc, slide_apply hc, hs, h0, slide_apply hc', hs']
    rfl
  · rfl

/-- The exchange of the collars back undoes the exchange. -/
theorem exchange_exchange (hc : Injective c) (hc' : Injective c')
    (h0 : ∀ y, c (y, halfLineZero) = c' (y, halfLineZero)) {r : ℝ} (hr : 0 ≤ r) (p : X) :
    exchange c' c r (exchange c c' r p) = p := by
  by_cases h : ∃ q, c q = p ∧ (q.2 : ℝ) ≤ r
  · obtain ⟨q, rfl, hq⟩ := h
    rw [exchange_apply hc hq, exchange_apply hc' hq]
  push Not at h
  rw [exchange_of_le hc hc' h0 hr fun q hq => (h q hq).le]
  have h1 : ∀ x, slide c' c' (spread r) (slide c' c' (push r) x) = x := fun x => by
    by_cases hx : x ∈ range c'
    · obtain ⟨q, rfl⟩ := hx
      rw [slide_apply hc', slide_apply hc', spread_push]
    · rw [slide_of_notMem hx, slide_of_notMem hx]
  rw [exchange_of_le hc' hc (fun y => (h0 y).symm) hr, h1]
  · by_cases hx : p ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      rw [slide_apply hc, slide_apply hc, push_spread (h q rfl).le]
    · rw [slide_of_notMem hx, slide_of_notMem hx]
  · intro q hq
    by_cases hx : slide c c (spread r) p ∈ range c'
    · obtain ⟨q', hq'⟩ := hx
      have h2 : (0 : ℝ) ≤ q'.2 := q'.2.2
      rw [← hq', slide_apply hc'] at hq
      rw [hc' hq]
      exact le_max_of_le_right (by linarith)
    · rw [slide_of_notMem hx] at hq
      exact absurd ⟨q, hq⟩ hx

theorem label_slide {L : Type*} {ℓ : X → L} (hc : Injective c)
    (hℓ : ∀ y t t', ℓ (c (y, t)) = ℓ (c' (y, t'))) (p : X) : ℓ (slide c c' f p) = ℓ p := by
  by_cases hp : p ∈ range c
  · obtain ⟨q, rfl⟩ := hp
    rw [slide_apply hc]
    exact (hℓ q.1 q.2 _).symm
  · rw [slide_of_notMem hp]

theorem label_exchange {L : Type*} {ℓ : X → L} (hc : Injective c) (hc' : Injective c')
    (hℓ : ∀ y t t', ℓ (c (y, t)) = ℓ (c' (y, t'))) (r : ℝ) (p : X) :
    ℓ (exchange c c' r p) = ℓ p := by
  rw [exchange]
  split_ifs
  · exact label_slide hc hℓ p
  · rw [label_slide hc' fun y t t' => (hℓ y t' t).symm.trans (hℓ y t' t'),
      label_slide hc fun y t t' => (hℓ y t t).trans (hℓ y t' t).symm]

variable [TopologicalSpace M] [TopologicalSpace X]

theorem isCompact_below [CompactSpace M] (b : ℝ) :
    IsCompact {q : M × (Ici 0 : Set ℝ) | (q.2 : ℝ) ≤ b} := by
  have h : IsCompact {t : (Ici 0 : Set ℝ) | (t : ℝ) ≤ b} := by
    convert isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_Icc (a := 0)
      (b := b)) using 1
    ext t
    exact ⟨fun h => ⟨t.2, h⟩, fun h => h.2⟩
  exact (isCompact_univ.prod h).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun q hq => ⟨trivial, hq⟩

theorem continuousAt_slide (hc : IsOpenEmbedding c) (hc' : Continuous c')
    {F : I → (Ici 0 : Set ℝ) → (Ici 0 : Set ℝ)}
    (hF : Continuous fun q : I × (Ici 0 : Set ℝ) => F q.1 q.2) (s : I) (q) :
    ContinuousAt (fun z : I × X => slide c c' (F z.1) z.2) (s, c q) := by
  refine (((IsOpenEmbedding.id (X := I)).prodMap hc).continuousAt_iff (x := (s, q))).1
    (Continuous.continuousAt ?_)
  exact Continuous.congr (f := fun z : I × M × (Ici 0 : Set ℝ) => c' (z.2.1, F z.1 z.2.2))
    (hc'.comp (by fun_prop)) fun z => (slide_apply hc.injective _).symm

/-- A family of slides along a collar that fix the points far out is continuous. -/
theorem continuous_slide [CompactSpace M] [T2Space X] (hc : IsOpenEmbedding c)
    {F : I → (Ici 0 : Set ℝ) → (Ici 0 : Set ℝ)}
    (hF : Continuous fun q : I × (Ici 0 : Set ℝ) => F q.1 q.2) {b : ℝ}
    (hb : ∀ s (t : (Ici 0 : Set ℝ)), b ≤ t → F s t = t) :
    Continuous fun q : I × X => slide c c (F q.1) q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨s, p⟩ => ?_
  by_cases hp : p ∈ range c
  · obtain ⟨q, rfl⟩ := hp
    exact continuousAt_slide hc hc.continuous hF s q
  · have hK := ((isCompact_below b).image hc.continuous).isClosed
    refine (continuous_snd (X := I) (Y := X)).continuousAt.congr ?_
    filter_upwards [continuous_snd.continuousAt.eventually_mem
      (hK.isOpen_compl.mem_nhds fun h => hp (image_subset_range _ _ h))] with q hq
    by_cases hq' : q.2 ∈ range c
    · obtain ⟨q', hq'⟩ := hq'
      rw [← hq', slide_apply hc.injective, hb _ _ (not_lt.1 fun h => hq ⟨q', h.le, hq'⟩)]
    · rw [slide_of_notMem hq']

/-- **Exchange of collars**: a motion of the space near an end carries one collar to another with
the same slice at the end, and keeps all pieces of the space along which both collars run. -/
theorem exists_isMotionIn_collar [CompactSpace M] [T2Space X] {L : Type*} {ℓ : X → L}
    (hc : IsOpenEmbedding c) (hc' : IsOpenEmbedding c')
    (h0 : ∀ y, c (y, halfLineZero) = c' (y, halfLineZero))
    (hℓ : ∀ y t, ℓ (c (y, t)) = ℓ (c (y, halfLineZero)))
    (hℓ' : ∀ y t, ℓ (c' (y, t)) = ℓ (c' (y, halfLineZero))) {U : Set X} (hU : IsOpen U)
    (hcU : ∀ y, c (y, halfLineZero) ∈ U) :
    ∃ T : I → X → X, Surface.IsMotionIn (U \ range fun y => c (y, halfLineZero)) T ∧
      (∀ s p, ℓ (T s p) = ℓ p) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ q : M × (Ici 0 : Set ℝ), (q.2 : ℝ) < δ → T 1 (c q) = c' q := by
  have hlab : ∀ y t t', ℓ (c (y, t)) = ℓ (c' (y, t')) := fun y t t' => by
    rw [hℓ, h0, ← hℓ' y t']
  -- both collars stay in `U` up to some height
  have hnear : ∀ {d : M × (Ici 0 : Set ℝ) → X}, Continuous d → (∀ y, d (y, halfLineZero) ∈ U) →
      ∀ᶠ t in 𝓝 halfLineZero, ∀ y, d (y, t) ∈ U := fun {d} hd h => by
    have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := halfLineZero)
      (K := (univ : Set M)) (P := fun t y => d (y, t) ∈ U) fun y _ =>
        (hd.comp continuous_swap).continuousAt.eventually_mem (hU.mem_nhds (h y))
    exact this.mono fun t ht y => ht y trivial
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ∀ t : (Ici 0 : Set ℝ), (t : ℝ) < ε → ∀ y, c (y, t) ∈ U ∧
      c' (y, t) ∈ U := by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
      ((hnear hc.continuous hcU).and (hnear hc'.continuous fun y => h0 y ▸ hcU y))
    refine ⟨ε, hε, fun t ht y => ?_⟩
    have := h (y := t) (by
      rw [Subtype.dist_eq, Real.dist_eq, halfLineZero, sub_zero, abs_of_nonneg t.2]
      exact ht)
    exact ⟨this.1 y, this.2 y⟩
  have hr : ∀ s : I, 0 ≤ (s : ℝ) * (ε / 4) := fun s => mul_nonneg s.2.1 (by positivity)
  have hrε : ∀ s : I, 3 * ((s : ℝ) * (ε / 4)) < ε := fun s => by nlinarith [s.2.2]
  have hid : ∀ {d : M × (Ici 0 : Set ℝ) → X} {f : (Ici 0 : Set ℝ) → (Ici 0 : Set ℝ)} {p : X},
      Injective d → (∀ q, d q = p → f q.2 = q.2) → slide d d f p = p := fun {d f p} hd h => by
    by_cases hp : p ∈ range d
    · obtain ⟨q, rfl⟩ := hp
      rw [slide_apply hd, h q rfl]
    · exact slide_of_notMem hp
  have hoff : ∀ s : I, ∀ p ∉ U, exchange c c' (s * (ε / 4)) p = p := fun s p hp => by
    have h1 : ∀ q, c q = p → 3 * ((s : ℝ) * (ε / 4)) ≤ q.2 := fun q hq =>
      (hrε s).le.trans (not_lt.1 fun h => hp (hq ▸ (hεU _ h _).1))
    have h2 : ∀ q, c' q = p → 3 * ((s : ℝ) * (ε / 4)) ≤ q.2 := fun q hq =>
      (hrε s).le.trans (not_lt.1 fun h => hp (hq ▸ (hεU _ h _).2))
    rw [exchange_of_le hc.injective hc'.injective h0 (hr s) fun q hq => by
        linarith [h1 q hq, hr s], hid hc.injective fun q hq => spread_of_le (h1 q hq),
      hid hc'.injective fun q hq => push_of_le (h2 q hq)]
  refine ⟨fun s => exchange c c' (s * (ε / 4)), ⟨?_, fun s => ?_, fun p => ?_, fun s p hp => ?_⟩,
    fun s => label_exchange hc.injective hc'.injective hlab _, ε / 4, by positivity,
    fun q hq => exchange_apply hc.injective (by simpa using hq.le)⟩
  · set K₁ : Set (I × X) := {z | ∃ q, c q = z.2 ∧ (q.2 : ℝ) ≤ z.1 * (ε / 4)}
    set K₂ : Set (I × X) := {z | ∀ q, c q = z.2 → (z.1 : ℝ) * (ε / 4) ≤ q.2}
    have hK₁ : IsClosed K₁ := by
      have h : IsCompact {z : I × M × (Ici 0 : Set ℝ) | (z.2.2 : ℝ) ≤ z.1 * (ε / 4)} :=
        (isCompact_univ.prod (isCompact_below (ε / 4))).of_isClosed_subset
          (isClosed_le (by fun_prop) (by fun_prop)) fun z hz =>
            ⟨trivial, le_trans hz (mul_le_of_le_one_left (by positivity) z.1.2.2)⟩
      convert (h.image (f := fun z => (z.1, c z.2)) (by fun_prop)).isClosed using 1
      ext z
      exact ⟨fun ⟨q, hq, hq'⟩ => ⟨(z.1, q), hq', Prod.ext rfl hq⟩,
        fun ⟨w, hw, hw'⟩ => hw' ▸ ⟨w.2, rfl, hw⟩⟩
    have hK₂ : IsClosed K₂ := by
      have h : IsOpen {z : I × M × (Ici 0 : Set ℝ) | (z.2.2 : ℝ) < z.1 * (ε / 4)} :=
        isOpen_lt (by fun_prop) (by fun_prop)
      have := ((IsOpenEmbedding.id (X := I)).prodMap hc).isOpenMap _ h
      convert this.isClosed_compl using 1
      ext z
      refine ⟨fun hz ⟨w, hw, hw'⟩ => ?_, fun hz q hq => ?_⟩
      · subst hw'
        exact not_lt.2 (hz w.2 rfl) hw
      · exact not_lt.1 fun h => hz ⟨(z.1, q), h, Prod.ext rfl hq⟩
    have hU : univ = K₁ ∪ K₂ := (eq_univ_of_forall fun z => or_iff_not_imp_left.2
      fun hz q hq => not_lt.1 fun h => hz ⟨q, hq, h.le⟩).symm
    rw [← continuousOn_univ, hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hK₁ hK₂
    · refine ContinuousOn.congr (f := fun z : I × X => slide c c' id z.2) (fun z hz => ?_)
        fun z ⟨q, hq, hq'⟩ => if_pos ⟨q, hq, hq'⟩
      obtain ⟨s, p⟩ := z
      obtain ⟨q, rfl, -⟩ := hz
      exact (continuousAt_slide hc hc'.continuous (F := fun _ => id) continuous_snd
        s q).continuousWithinAt
    · refine ContinuousOn.congr (f := fun z => slide c' c' (push (z.1 * (ε / 4)))
        (slide c c (spread (z.1 * (ε / 4))) z.2)) (Continuous.continuousOn ?_) fun z hz =>
          exchange_of_le hc.injective hc'.injective h0 (hr _) hz
      have h1 := continuous_slide hc (F := fun s : I => spread (s * (ε / 4))) (b := ε)
        (by unfold spread; fun_prop) fun s t ht => spread_of_le ((hrε s).le.trans ht)
      have h2 := continuous_slide hc' (F := fun s : I => push (s * (ε / 4))) (b := ε)
        (by unfold push; fun_prop) fun s t ht => push_of_le ((hrε s).le.trans ht)
      exact h2.comp (continuous_fst.prodMk h1)
  · exact ⟨(LeftInverse.injective (exchange_exchange hc.injective hc'.injective h0 (hr s))),
      RightInverse.surjective
        (exchange_exchange hc'.injective hc.injective (fun y => (h0 y).symm) (hr s))⟩
  · have h1 : ((0 : I) : ℝ) * (ε / 4) = 0 := by simp
    have h2 : ∀ q : M × (Ici 0 : Set ℝ), 3 * (0 : ℝ) ≤ q.2 := fun q => by
      rw [mul_zero]
      exact q.2.2
    rw [h1, exchange_of_le hc.injective hc'.injective h0 le_rfl fun q _ => q.2.2,
      hid hc.injective fun q _ => spread_of_le (h2 q),
      hid hc'.injective fun q _ => push_of_le (h2 q)]
  · by_cases h : p ∈ range fun y => c (y, halfLineZero)
    · obtain ⟨y, rfl⟩ := h
      exact (exchange_apply hc.injective (hr s)).trans (h0 y).symm
    · exact hoff s p fun h' => hp ⟨h', h⟩

namespace Bord

variable {n : ℕ} {M N : Closed.{u} n} {W W' : Bord M N}

/-- A homeomorphism of stratified bordisms that agrees with the parametrisations of the ends
respects the collars near the ends after an isotopy, which rests on the ends and keeps all pieces
along which the collars run. -/
theorem exists_isotopy_collar (g : W.carrier ≃ₜ W'.carrier) {L : Type*} {ℓ : W.carrier → L}
    (hin : ∀ y, g (W.inMap (y, halfLineZero)) = W'.inMap (y, halfLineZero))
    (hout : ∀ y, g (W.outMap (y, halfLineZero)) = W'.outMap (y, halfLineZero))
    (h₁ : ∀ y t, ℓ (W.inMap (y, t)) = ℓ (W.inMap (y, halfLineZero)))
    (h₂ : ∀ y t, ℓ (W.outMap (y, t)) = ℓ (W.outMap (y, halfLineZero)))
    (h₁' : ∀ y t, ℓ (g.symm (W'.inMap (y, t))) = ℓ (g.symm (W'.inMap (y, halfLineZero))))
    (h₂' : ∀ y t, ℓ (g.symm (W'.outMap (y, t))) = ℓ (g.symm (W'.outMap (y, halfLineZero)))) :
    ∃ Φ : SupportedIsotopy W.carrier W.strat.interior, (∀ s p, ℓ (Φ.slice s p) = ℓ p) ∧
      ∃ δ : ℝ, 0 < δ ∧ (∀ p, (p.2 : ℝ) < δ → g (Φ.slice 1 (W.inMap p)) = W'.inMap p) ∧
        ∀ p, (p.2 : ℝ) < δ → g (Φ.slice 1 (W.outMap p)) = W'.outMap p := by
  obtain ⟨T₁, hT₁, hℓ₁, δ₁, hδ₁, hc₁⟩ := OrientedStratified.exists_isMotionIn_collar
    W.inCollar.isOpenEmbedding (g.symm.isOpenEmbedding.comp W'.inCollar.isOpenEmbedding)
    (fun y => g.eq_symm_apply.2 (hin y)) h₁ h₁' W.inCollar.isOpenEmbedding.isOpen_range
    fun y => ⟨_, rfl⟩
  obtain ⟨T₂, hT₂, hℓ₂, δ₂, hδ₂, hc₂⟩ := OrientedStratified.exists_isMotionIn_collar
    W.outCollar.isOpenEmbedding (g.symm.isOpenEmbedding.comp W'.outCollar.isOpenEmbedding)
    (fun y => g.eq_symm_apply.2 (hout y)) h₂ h₂' W.outCollar.isOpenEmbedding.isOpen_range
    fun y => ⟨_, rfl⟩
  have hd := disjoint_left.1 W.disjoint_range
  have hi : ∀ p, (∀ y, W.inMap (y, halfLineZero) ≠ p) → (∀ y, W.outMap (y, halfLineZero) ≠ p) →
      p ∈ W.strat.interior := fun p h h' => by
    by_contra hp
    rcases W.boundary_eq.subset hp with ⟨y, hy⟩ | ⟨y, hy⟩
    exacts [h y hy, h' y hy]
  have hm₁ := hT₁.mono (V := W.strat.interior) fun p hp => hi p (fun y hy => hp.2 ⟨y, hy⟩)
    fun y hy => hd hp.1 ⟨_, hy⟩
  have hm₂ := hT₂.mono (V := W.strat.interior) fun p hp => hi p (fun y hy => hd ⟨_, hy⟩ hp.1)
    fun y hy => hp.2 ⟨y, hy⟩
  obtain ⟨Φ, hΦ⟩ := (hm₁.comp hm₂).exists_slice_eq
  refine ⟨Φ, fun s p => by rw [hΦ, hℓ₁, hℓ₂], min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp => ?_,
    fun p hp => ?_⟩
  · rw [hΦ, hT₂.off 1 _ fun h => hd ⟨p, rfl⟩ h.1, hc₁ p (hp.trans_le (min_le_left _ _))]
    exact g.apply_symm_apply _
  · rw [hΦ, hT₁.off 1 _ fun h => hd h.1 ((hT₂.mono sdiff_subset).apply_mem 1 ⟨p, rfl⟩),
      hc₂ p (hp.trans_le (min_le_right _ _))]
    exact g.apply_symm_apply _

end Bord

end OrientedStratified

end
