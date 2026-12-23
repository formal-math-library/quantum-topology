/-
Loops of points on a circle, one of which returns along a chord.
-/
import Canon.Lemmas.Braid.ConfLoop.HolonomyClose

/-!
# Loops of points on a circle, one of which returns along a chord

While the angle runs through a turn, the points of a loop of configurations move on the circle of
the torus of revolution.  In the last two thirds of the turn the last point leaves the circle and
goes along a chord to the place at which the first point started; every other point ends at the
place at which the next one started.  The angles of the points on the circle determine the
holonomy of the loop up to conjugation, and only their order up to turns matters.

## Main definitions

* `Links5.chordPart θ`: the part of the chord that has been run through.
* `Links5.bridgeRadius`, `Links5.bridgeHeight`: the loop.

## Main results

* `Links5.isConj_of_lifts`: two systems of angles with the same order have conjugate holonomies.
-/

open Set Real Braid Braid.ClosedBraid

namespace Links5

variable {m : ℕ}

/-! ### Families of loops -/

/-- The holonomies of the two ends of a homotopy of loops over a turn are conjugate. -/
theorem isConj_of_continuousOn {R Z : ℝ → Fin (m + 1) → ℝ → ℝ} {π₀ : Equiv.Perm (Fin (m + 1))}
    (hR : ∀ a, ContinuousOn (fun p : ℝ × ℝ => R p.1 a p.2) (Icc 0 1 ×ˢ Icc 0 (2 * π)))
    (hZ : ∀ a, ContinuousOn (fun p : ℝ × ℝ => Z p.1 a p.2) (Icc 0 1 ×ˢ Icc 0 (2 * π)))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc 0 (2 * π), ∀ a b, a ≠ b →
      R u a θ ≠ R u b θ ∨ Z u a θ ≠ Z u b θ)
    (hπR : ∀ u ∈ Icc (0 : ℝ) 1, ∀ a, R u a (2 * π) = R u (π₀ a) 0)
    (hπZ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ a, Z u a (2 * π) = Z u (π₀ a) 0)
    {g g' : BraidGroup (m + 1)} (hg : Holonomy (R 0) (Z 0) 0 (2 * π) g)
    (hg' : Holonomy (R 1) (Z 1) 0 (2 * π) g') : IsConj g g' := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  let k : ℝ → ℝ := fun u => projIcc (0 : ℝ) 1 zero_le_one u
  let l : ℝ → ℝ := fun θ => projIcc 0 (2 * π) h2π θ
  have hk : ∀ u ∈ Icc (0 : ℝ) 1, k u = u := fun u hu => by simp only [k, projIcc_of_mem _ hu]
  have hl : ∀ θ ∈ Icc 0 (2 * π), l θ = θ := fun θ hθ => by simp only [l, projIcc_of_mem _ hθ]
  have hkl : Continuous fun p : ℝ × ℝ => (k p.1, l p.2) :=
    ((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd)
  have hm : ∀ p : ℝ × ℝ, (k p.1, l p.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * π) :=
    fun p => ⟨Subtype.coe_prop _, Subtype.coe_prop _⟩
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, h2π⟩
  have h2 : 2 * π ∈ Icc 0 (2 * π) := ⟨h2π, le_rfl⟩
  refine Holonomy.isConj_of_family (R := fun u a θ => R (k u) a (l θ))
    (Z := fun u a θ => Z (k u) a (l θ)) (fun a => (hR a).comp_continuous hkl hm)
    (fun a => (hZ a).comp_continuous hkl hm)
    (fun u hu θ hθ a b hab => by rw [hk u hu, hl θ hθ]; exact hinj u hu θ hθ a b hab)
    (fun u hu a => by rw [hk u hu, hl _ h0, hl _ h2]; exact hπR u hu a)
    (fun u hu a => by rw [hk u hu, hl _ h0, hl _ h2]; exact hπZ u hu a)
    (hg.congr (fun a θ hθ => ?_) fun a θ hθ => ?_) (hg'.congr (fun a θ hθ => ?_) fun a θ hθ => ?_)
  · rw [hl θ hθ, hk 0 ⟨le_rfl, zero_le_one⟩]
  · rw [hl θ hθ, hk 0 ⟨le_rfl, zero_le_one⟩]
  · rw [hl θ hθ, hk 1 ⟨zero_le_one, le_rfl⟩]
  · rw [hl θ hθ, hk 1 ⟨zero_le_one, le_rfl⟩]

/-! ### The loop -/

/-- The part of the chord that has been run through: it grows from `0` to `1` over the last two
thirds of the turn. -/
noncomputable def chordPart (θ : ℝ) : ℝ := max 0 (min 1 ((3 * θ - 2 * π) / (4 * π)))

/-- The part grows continuously. -/
theorem continuous_chordPart : Continuous chordPart := by unfold chordPart; fun_prop

/-- The part lies between `0` and `1`. -/
theorem chordPart_mem (θ : ℝ) : chordPart θ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- During the first third of the turn the chord has not been entered. -/
theorem chordPart_of_le {θ : ℝ} (h : θ ≤ 2 * π / 3) : chordPart θ = 0 := by
  refine max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg ?_ ?_))
  · linarith
  · positivity

/-- During the last two thirds of the turn the part grows evenly. -/
theorem chordPart_of_ge {θ : ℝ} (h : 2 * π / 3 ≤ θ) (h' : θ ≤ 2 * π) :
    chordPart θ = (3 * θ - 2 * π) / (4 * π) := by
  have hπ := pi_pos
  rw [chordPart, min_eq_right ((div_le_one (by positivity)).2 (by linarith)),
    max_eq_right (div_nonneg (by linarith) (by positivity))]

/-- At the end of the turn the whole chord has been run through. -/
theorem chordPart_two_pi : chordPart (2 * π) = 1 := by
  have hπ := pi_pos
  rw [chordPart_of_ge (by linarith) le_rfl, div_eq_one_iff_eq (by positivity)]
  ring

/-- Before the end of the turn the chord is not finished. -/
theorem chordPart_lt_one {θ : ℝ} (h : θ < 2 * π) : chordPart θ < 1 := by
  have hπ := pi_pos
  rcases le_total θ (2 * π / 3) with h' | h'
  · rw [chordPart_of_le h']; exact zero_lt_one
  · rw [chordPart_of_ge h' h.le, div_lt_one (by positivity)]; linarith

/-- The part of its chord that the point `i` has run through. -/
noncomputable def leave (i : Fin (m + 1)) (θ : ℝ) : ℝ := if i = Fin.last m then chordPart θ else 0

/-- The distances from the axis of the points with the angles `B`. -/
noncomputable def bridgeRadius (a : ℝ) (B : Fin (m + 1) → ℝ → ℝ) (i : Fin (m + 1)) (θ : ℝ) : ℝ :=
  (1 - leave i θ) * trackRadius a (B i θ) + leave i θ * trackRadius a (B 0 0)

/-- The heights of the points with the angles `B`. -/
noncomputable def bridgeHeight (a : ℝ) (B : Fin (m + 1) → ℝ → ℝ) (i : Fin (m + 1)) (θ : ℝ) : ℝ :=
  (1 - leave i θ) * trackHeight a (B i θ) + leave i θ * trackHeight a (B 0 0)

/-- The track is a circle. -/
theorem track_circle {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (ψ : ℝ) :
    (trackRadius a ψ - √2) ^ 2 + trackHeight a ψ ^ 2 = 1 := by
  have h := (sqrt_two_sub_trackU_pos ha0 ha1 ψ).ne'
  have h1 := trackU_sq_add_trackV_sq ha0 ha1 ψ
  have h2 := Real.sq_sqrt (zero_le_two (α := ℝ))
  unfold trackRadius trackHeight
  field_simp
  linear_combination h1 + (√2 ^ 2 - 2 * √2 * trackU a ψ + trackU a ψ ^ 2 - 1) * h2

/-- A point of a chord of a circle that lies on the circle is an end of the chord. -/
theorem eq_of_chord {k x₁ x₂ y₁ y₂ z₁ z₂ t : ℝ} (hx : (x₁ - k) ^ 2 + x₂ ^ 2 = 1)
    (hy : (y₁ - k) ^ 2 + y₂ ^ 2 = 1) (hz : (z₁ - k) ^ 2 + z₂ ^ 2 = 1)
    (h₁ : (1 - t) * x₁ + t * y₁ = z₁) (h₂ : (1 - t) * x₂ + t * y₂ = z₂) :
    t ≠ 1 ∧ z₁ = x₁ ∧ z₂ = x₂ ∨ t = 1 ∧ z₁ = y₁ ∧ z₂ = y₂ := by
  rcases eq_or_ne t 1 with rfl | ht
  · exact Or.inr ⟨rfl, by linarith, by linarith⟩
  have h : (1 - t) * (t * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2)) = 0 := by
    rw [← h₁, ← h₂] at hz
    linear_combination (1 - t) * hx + t * hy - hz
  refine Or.inl ⟨ht, ?_⟩
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 ht.symm)) with h | h
  · exact ⟨by rw [← h₁, h]; ring, by rw [← h₂, h]; ring⟩
  · have e₁ : x₁ = y₁ := by nlinarith [sq_nonneg (x₁ - y₁), sq_nonneg (x₂ - y₂)]
    have e₂ : x₂ = y₂ := by nlinarith [sq_nonneg (x₁ - y₁), sq_nonneg (x₂ - y₂)]
    exact ⟨by rw [← h₁, e₁]; ring, by rw [← h₂, e₂]; ring⟩

/-- The points of the loop are distinct when the angles are, until the end of the turn. -/
theorem bridge_ne {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {B : Fin (m + 1) → ℝ → ℝ}
    (hclose : ∀ i ≠ Fin.last m, B i (2 * π) = B (finRotate (m + 1) i) 0)
    (hne : ∀ θ ∈ Ico 0 (2 * π), ∀ i j, i ≠ j → ∀ q : ℤ, B i θ - B j θ ≠ q * (2 * π)) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (2 * π)) {i j : Fin (m + 1)} (hij : i ≠ j) :
    bridgeRadius a B i θ ≠ bridgeRadius a B j θ ∨
      bridgeHeight a B i θ ≠ bridgeHeight a B j θ := by
  wlog hi : i ≠ Fin.last m generalizing i j
  · rw [not_not] at hi
    exact (this hij.symm (hi ▸ hij.symm)).imp Ne.symm Ne.symm
  by_contra! h
  obtain ⟨h₁, h₂⟩ := h
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hl : leave i θ = 0 := if_neg hi
  simp only [bridgeRadius, bridgeHeight, hl, sub_zero, one_mul, zero_mul, add_zero] at h₁ h₂
  have hrot : ∀ k ≠ Fin.last m, finRotate (m + 1) k ≠ 0 := fun k hk h0 =>
    hk ((finRotate (m + 1)).injective (h0.trans finRotate_last.symm))
  -- at the end of the turn
  have hend : θ = 2 * π → ∀ k ≠ i, k ≠ Fin.last m → ∀ q : ℤ, B i θ - B k θ ≠ q * (2 * π) := by
    rintro rfl k hk hk' q
    rw [hclose i hi, hclose k hk']
    exact hne 0 ⟨le_rfl, h2π⟩ _ _ ((finRotate (m + 1)).injective.ne hk.symm) q
  rcases eq_of_chord (track_circle ha0 ha1 (B j θ)) (track_circle ha0 ha1 (B 0 0))
    (track_circle ha0 ha1 (B i θ)) h₁.symm h₂.symm with ⟨ht, e₁, e₂⟩ | ⟨ht, e₁, e₂⟩
  · obtain ⟨q, hq⟩ := exists_int_of_track_eq ha0 ha1 e₁ e₂
    rcases hθ.2.lt_or_eq with hlt | heq
    · exact hne θ ⟨hθ.1, hlt⟩ i j hij q hq
    · refine hend heq j hij.symm (fun hj => ht ?_) q hq
      rw [leave, if_pos hj, heq, chordPart_two_pi]
  · obtain ⟨q, hq⟩ := exists_int_of_track_eq ha0 ha1 e₁ e₂
    have heq : θ = 2 * π := hθ.2.antisymm (not_lt.1 fun hlt => by
      unfold leave at ht
      split_ifs at ht
      · exact (chordPart_lt_one hlt).ne ht
      · exact zero_ne_one ht)
    rw [heq, hclose i hi] at hq
    exact hne 0 ⟨le_rfl, h2π⟩ _ _ (hrot i hi) q hq

/-- The track depends continuously on its parameters. -/
theorem continuousOn_track {X : Type*} [TopologicalSpace X] {s : Set X} {f ψ : X → ℝ}
    (hf : ContinuousOn f s) (hψ : ContinuousOn ψ s) (h0 : ∀ x ∈ s, 0 ≤ f x)
    (h1 : ∀ x ∈ s, f x < 1) :
    ContinuousOn (fun x => trackRadius (f x) (ψ x)) s ∧
      ContinuousOn (fun x => trackHeight (f x) (ψ x)) s := by
  have hD : ContinuousOn (fun x => trackDen (f x) (ψ x)) s := by unfold trackDen; fun_prop
  have hD0 : ∀ x ∈ s, trackDen (f x) (ψ x) ≠ 0 := fun x hx =>
    (trackDen_pos (h0 x hx) (h1 x hx) _).ne'
  have hU : ContinuousOn (fun x => trackU (f x) (ψ x)) s :=
    ContinuousOn.div (by fun_prop) hD hD0
  have hV : ContinuousOn (fun x => trackV (f x) (ψ x)) s :=
    ContinuousOn.div (by fun_prop) hD hD0
  have hS : ∀ x ∈ s, √2 - trackU (f x) (ψ x) ≠ 0 := fun x hx =>
    (sqrt_two_sub_trackU_pos (h0 x hx) (h1 x hx) _).ne'
  exact ⟨continuousOn_const.div (continuousOn_const.sub hU) hS,
    hV.div (continuousOn_const.sub hU) hS⟩

/-- **Angles in the same order up to turns have conjugate holonomies.** -/
theorem isConj_of_lifts {a₀ a₁ : ℝ} (h₀ : a₀ ∈ Ico (0 : ℝ) 1) (h₁ : a₁ ∈ Ico (0 : ℝ) 1)
    {B₀ B₁ : Fin (m + 1) → ℝ → ℝ} (hc₀ : ∀ i, ContinuousOn (B₀ i) (Icc 0 (2 * π)))
    (hc₁ : ∀ i, ContinuousOn (B₁ i) (Icc 0 (2 * π)))
    (hcl₀ : ∀ i ≠ Fin.last m, B₀ i (2 * π) = B₀ (finRotate (m + 1) i) 0)
    (hcl₁ : ∀ i ≠ Fin.last m, B₁ i (2 * π) = B₁ (finRotate (m + 1) i) 0)
    (hord : ∀ θ ∈ Ico 0 (2 * π), ∀ i j, i ≠ j → ∃ q : ℤ,
      (q * (2 * π) < B₀ i θ - B₀ j θ ∧ B₀ i θ - B₀ j θ < (q + 1) * (2 * π)) ∧
        q * (2 * π) < B₁ i θ - B₁ j θ ∧ B₁ i θ - B₁ j θ < (q + 1) * (2 * π))
    {g g' : BraidGroup (m + 1)}
    (hg : Holonomy (bridgeRadius a₀ B₀) (bridgeHeight a₀ B₀) 0 (2 * π) g)
    (hg' : Holonomy (bridgeRadius a₁ B₁) (bridgeHeight a₁ B₁) 0 (2 * π) g') : IsConj g g' := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  let f : ℝ → ℝ := fun u => (1 - u) * a₀ + u * a₁
  let B : ℝ → Fin (m + 1) → ℝ → ℝ := fun u i θ => (1 - u) * B₀ i θ + u * B₁ i θ
  have hf : ∀ u ∈ Icc (0 : ℝ) 1, f u ∈ Ico (0 : ℝ) 1 := fun u hu =>
    convex_Ico (0 : ℝ) 1 h₀ h₁ (sub_nonneg.2 hu.2) hu.1 (by ring)
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Ico 0 (2 * π), ∀ i j, i ≠ j → ∀ q : ℤ,
      B u i θ - B u j θ ≠ q * (2 * π) := fun u hu θ hθ i j hij q hq => by
    obtain ⟨p, hp₀, hp₁⟩ := hord θ hθ i j hij
    have h : B u i θ - B u j θ ∈ Ioo (p * (2 * π)) ((p + 1) * (2 * π)) := by
      have h := convex_Ioo (p * (2 * π)) ((p + 1) * (2 * π)) hp₀ hp₁ (sub_nonneg.2 hu.2) hu.1
        (by ring)
      convert h using 1
      simp only [B, smul_eq_mul]
      ring
    rw [hq] at h
    have e₁ : (p : ℝ) < q := lt_of_mul_lt_mul_right h.1 h2π.le
    have e₂ : (q : ℝ) < p + 1 := lt_of_mul_lt_mul_right h.2 h2π.le
    have e₁' : p < q := by exact_mod_cast e₁
    have e₂' : q < p + 1 := by exact_mod_cast e₂
    omega
  have hcl : ∀ u, ∀ i ≠ Fin.last m, B u i (2 * π) = B u (finRotate (m + 1) i) 0 :=
    fun u i hi => by simp only [B, hcl₀ i hi, hcl₁ i hi]
  have hBc : ∀ i, ContinuousOn (fun p : ℝ × ℝ => B p.1 i p.2) (Icc 0 1 ×ˢ Icc 0 (2 * π)) :=
    fun i => ((continuous_const.sub continuous_fst).continuousOn.mul
      ((hc₀ i).comp continuousOn_snd fun p hp => hp.2)).add (continuousOn_fst.mul
        ((hc₁ i).comp continuousOn_snd fun p hp => hp.2))
  have hBc0 : ContinuousOn (fun p : ℝ × ℝ => B p.1 0 0) (Icc 0 1 ×ˢ Icc 0 (2 * π)) := by
    unfold B; fun_prop
  have hfc : ContinuousOn (fun p : ℝ × ℝ => f p.1) (Icc 0 1 ×ˢ Icc 0 (2 * π)) := by
    unfold f; fun_prop
  have hlc : ∀ i : Fin (m + 1),
      ContinuousOn (fun p : ℝ × ℝ => leave i p.2) (Icc 0 1 ×ˢ Icc 0 (2 * π)) := fun i => by
    unfold leave
    split_ifs
    · exact (continuous_chordPart.comp continuous_snd).continuousOn
    · exact continuousOn_const
  have htr : ∀ i, _ := fun i => continuousOn_track hfc (hBc i) (fun p hp => (hf _ hp.1).1)
    fun p hp => (hf _ hp.1).2
  have htr0 := continuousOn_track hfc hBc0 (fun p hp => (hf _ hp.1).1) fun p hp => (hf _ hp.1).2
  have hturn : ∀ (F : ℝ → ℝ → ℝ) (u : ℝ) (i : Fin (m + 1)),
      (1 - leave i (2 * π)) * F (f u) (B u i (2 * π)) + leave i (2 * π) * F (f u) (B u 0 0) =
        (1 - leave (finRotate (m + 1) i) 0) * F (f u) (B u (finRotate (m + 1) i) 0) +
          leave (finRotate (m + 1) i) 0 * F (f u) (B u 0 0) := fun F u i => by
    have h0 : leave (finRotate (m + 1) i) 0 = 0 := by
      unfold leave
      split_ifs
      · exact chordPart_of_le (by positivity)
      · rfl
    rw [h0]
    by_cases hi : i = Fin.last m
    · rw [leave, if_pos hi, chordPart_two_pi, hi, finRotate_last]
      ring
    · rw [leave, if_neg hi, hcl u i hi]
  refine isConj_of_continuousOn (R := fun u => bridgeRadius (f u) (B u))
    (Z := fun u => bridgeHeight (f u) (B u)) (π₀ := finRotate (m + 1))
    (fun i => ((continuousOn_const.sub (hlc i)).mul (htr i).1).add ((hlc i).mul htr0.1))
    (fun i => ((continuousOn_const.sub (hlc i)).mul (htr i).2).add ((hlc i).mul htr0.2))
    (fun u hu θ hθ i j hij => bridge_ne (hf u hu).1 (hf u hu).2 (hcl u) (hne u hu) hθ hij)
    (fun u _ i => hturn trackRadius u i) (fun u _ i => hturn trackHeight u i) ?_ ?_
  · simpa [f, B] using hg
  · simpa [f, B] using hg'

end Links5
