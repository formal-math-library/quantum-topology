/-
Sawteeth that avoid a book of triangles.
-/
import Canon.Lemmas.PLMarkov.SawtoothExists

/-!
# Sawteeth off a book of triangles

A book is a finite family of triangles, its pages, with their bases on one line, the spine, which
is skew to the vertical axis. This file proves that a negative edge of a polygonal link carries
a sawtooth whose triangles do not meet the pages of a book next to the edge, except in the end
points of the edge. In the proof of Markov's theorem the pages are the teeth of sawteeth on
another negative edge, or the triangle of a triangle move.

The proof projects along the spine. Two affine coordinates `PolyLink.spineA`, `PolyLink.spineB`
vanish on the spine and send the axis to the line of the points `(h + c, 1)`; a page is sent into
the segment from the origin to the image of its apex, and the apex of a tooth has a positive
second coordinate. That a segment, or a thin triangle with a vertex on the edge, misses a page
is then certified by the signs of three determinants (`PolyLink.BookCert`), which are open
conditions in the target on the axis, and targets with certificates for all pages exist near the
radial projection of the view point, or far out on the axis, on the side that the one page that
is not a tooth leaves open.

## Main definitions

* `PolyLink.BookCert`: the certificate that a sector of the plane misses a ray.
* `PolyLink.spineA`, `PolyLink.spineB`: the coordinates transverse to the spine.
* `PolyLink.IsBook L₁ L₂ A B T`: the triangles `T` are the pages of a book with spine `L₁ L₂`
  next to the segment `A B`.

## Main results

* `PolyLink.BookCert.eq_zero`: the certificate lemma.
* `PolyLink.exists_infinite_bookCert`, `PolyLink.exists_infinite_bookCert_apex`: infinitely many
  targets have certificates for all pages.
* `PolyLink.exists_local_book`: near every point of the edge, the triangles with their apexes
  near suitable points of the axis miss the pages.
* `PolyLink.exists_isSawtooth_of_isBook`, `PolyLink.exists_isSawtooth_of_book`: **a negative
  edge carries a sawtooth off a book**, with and without further conditions on its base points
  and apexes.
-/

open Set Filter Topology

namespace PolyLink

/-! ### Sectors in the plane -/

/-- A certificate that a closed sector of the plane contains no point of a ray but its vertex:
the sector is spanned by the vectors `v` and `q`, the ray by `e`; either `v` and `q` lie strictly
on one side of the line of `e`, or the line through `v` and `q` meets the line of `e` on the
side opposite to `e`, or `v` lies on the line of `e` and `q` does not. -/
def BookCert (e₁ e₂ v₁ v₂ q₁ q₂ : ℝ) : Prop :=
  0 < (e₁ * v₂ - e₂ * v₁) * (e₁ * q₂ - e₂ * q₁) ∨
    (v₁ * q₂ - v₂ * q₁) * ((e₁ * q₂ - e₂ * q₁) - (e₁ * v₂ - e₂ * v₁)) < 0 ∨
    (e₁ * v₂ - e₂ * v₁ = 0 ∧ e₁ * q₂ - e₂ * q₁ ≠ 0)

/-- With a certificate, a combination of `v` and `q` with coefficients `≥ 0` that lies on the
ray of `e` does not use `q`. -/
theorem BookCert.eq_zero {e₁ e₂ v₁ v₂ q₁ q₂ : ℝ} (h : BookCert e₁ e₂ v₁ v₂ q₁ q₂) {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h₁ : α * v₁ + β * q₁ = γ * e₁)
    (h₂ : α * v₂ + β * q₂ = γ * e₂) : β = 0 := by
  rcases h with h | h | ⟨h, h'⟩
  · have key : α * (e₁ * v₂ - e₂ * v₁) + β * (e₁ * q₂ - e₂ * q₁) = 0 := by
      linear_combination e₁ * h₂ - e₂ * h₁
    by_contra hβ0
    have hβpos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
    have hV2 : e₁ * q₂ - e₂ * q₁ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h
      exact lt_irrefl _ h
    have h3 : α * ((e₁ * v₂ - e₂ * v₁) * (e₁ * q₂ - e₂ * q₁)) +
        β * (e₁ * q₂ - e₂ * q₁) ^ 2 = 0 := by
      linear_combination (e₁ * q₂ - e₂ * q₁) * key
    have h4 : 0 < β * (e₁ * q₂ - e₂ * q₁) ^ 2 := mul_pos hβpos (by positivity)
    have h5 : 0 ≤ α * ((e₁ * v₂ - e₂ * v₁) * (e₁ * q₂ - e₂ * q₁)) := mul_nonneg hα h.le
    linarith
  · have key : (α + β) * (v₁ * q₂ - v₂ * q₁) =
        γ * ((e₁ * q₂ - e₂ * q₁) - (e₁ * v₂ - e₂ * v₁)) := by
      linear_combination (q₂ - v₂) * h₁ - (q₁ - v₁) * h₂
    have h3 : (α + β) * ((v₁ * q₂ - v₂ * q₁) * ((e₁ * q₂ - e₂ * q₁) - (e₁ * v₂ - e₂ * v₁))) =
        γ * ((e₁ * q₂ - e₂ * q₁) - (e₁ * v₂ - e₂ * v₁)) ^ 2 := by
      linear_combination ((e₁ * q₂ - e₂ * q₁) - (e₁ * v₂ - e₂ * v₁)) * key
    have h4 : 0 ≤ γ * ((e₁ * q₂ - e₂ * q₁) - (e₁ * v₂ - e₂ * v₁)) ^ 2 :=
      mul_nonneg hγ (by positivity)
    by_contra hβ0
    have hβpos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
    have h5 : (α + β) * ((v₁ * q₂ - v₂ * q₁) * ((e₁ * q₂ - e₂ * q₁) - (e₁ * v₂ - e₂ * v₁))) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) h
    linarith
  · have key : α * (e₁ * v₂ - e₂ * v₁) + β * (e₁ * q₂ - e₂ * q₁) = 0 := by
      linear_combination e₁ * h₂ - e₂ * h₁
    rw [h, mul_zero, zero_add] at key
    exact (mul_eq_zero.1 key).resolve_right h'

/-- The certificates are invariant under the reflection of the first coordinate. -/
theorem bookCert_neg {e₁ e₂ v₁ v₂ q₁ q₂ : ℝ} :
    BookCert (-e₁) e₂ (-v₁) v₂ (-q₁) q₂ ↔ BookCert e₁ e₂ v₁ v₂ q₁ q₂ := by
  unfold BookCert
  have h1 : -e₁ * v₂ - e₂ * -v₁ = -(e₁ * v₂ - e₂ * v₁) := by ring
  have h2 : -e₁ * q₂ - e₂ * -q₁ = -(e₁ * q₂ - e₂ * q₁) := by ring
  have h3 : -v₁ * q₂ - v₂ * -q₁ = -(v₁ * q₂ - v₂ * q₁) := by ring
  have h4 : -(v₁ * q₂ - v₂ * q₁) * (-(e₁ * q₂ - e₂ * q₁) - -(e₁ * v₂ - e₂ * v₁)) =
      (v₁ * q₂ - v₂ * q₁) * ((e₁ * q₂ - e₂ * q₁) - (e₁ * v₂ - e₂ * v₁)) := by ring
  rw [h1, h2, h3, h4, neg_mul_neg, neg_eq_zero, neg_ne_zero]

/-- A view point above the first axis: the targets next to its radial projection to the line at
height one have certificates for every ray. -/
theorem eventually_bookCert_nhdsNE {ea eb a b : ℝ} (he : ea ≠ 0 ∨ eb ≠ 0) (hb : 0 < b) :
    ∀ᶠ τ in 𝓝[≠] (a / b), BookCert ea eb a b τ 1 := by
  by_cases hD : ea * b - eb * a = 0
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    refine Or.inr (Or.inr ⟨hD, fun h0 => hτ ?_⟩)
    have heb : eb * (τ * b - a) = 0 := by linear_combination hD - b * h0
    rcases mul_eq_zero.1 heb with h | h
    · exfalso
      rw [h] at h0
      exact he.elim (fun hea => hea (by linarith)) fun heb' => heb' h
    · rw [Set.mem_singleton_iff, eq_div_iff hb.ne']
      linarith
  · have hcont : ContinuousAt (fun τ : ℝ => (ea * b - eb * a) * (ea * 1 - eb * τ)) (a / b) := by
      fun_prop
    have hpos : 0 < (ea * b - eb * a) * (ea * 1 - eb * (a / b)) := by
      have h1 : ea * 1 - eb * (a / b) = (ea * b - eb * a) / b := by
        field_simp
      rw [h1, ← mul_div_assoc]
      exact div_pos (mul_self_pos.2 hD) hb
    exact ((hcont.eventually (lt_mem_nhds hpos)).filter_mono nhdsWithin_le_nhds).mono
      fun τ h => Or.inl h

/-- A view point below the first axis and targets far out in the positive direction: a
certificate for a ray that points upwards, or downwards to the left of the view point, or along
the first axis in the negative direction. -/
theorem eventually_bookCert_atTop {ea eb a b : ℝ} (hb : b < 0)
    (h : 0 < eb ∨ (eb < 0 ∧ 0 ≤ ea * b - eb * a) ∨ (eb = 0 ∧ ea < 0)) :
    ∀ᶠ τ in atTop, BookCert ea eb a b τ 1 := by
  rcases h with h | ⟨h, hD⟩ | ⟨h, hea⟩
  · filter_upwards [eventually_gt_atTop (a / b),
      eventually_gt_atTop ((ea - (ea * b - eb * a)) / eb)] with τ h1 h2
    refine Or.inr (Or.inl (mul_neg_of_pos_of_neg ?_ ?_))
    · rw [div_lt_iff_of_neg hb] at h1
      linarith
    · rw [div_lt_iff₀ h] at h2
      linarith
  · rcases hD.eq_or_lt with hD0 | hD0
    · filter_upwards [eventually_ne_atTop (ea / eb)] with τ hτ
      refine Or.inr (Or.inr ⟨hD0.symm, fun h0 => hτ ?_⟩)
      rw [eq_div_iff h.ne]
      linarith
    · filter_upwards [eventually_gt_atTop (ea / eb)] with τ hτ
      refine Or.inl (mul_pos hD0 ?_)
      rw [div_lt_iff_of_neg h] at hτ
      linarith
  · subst h
    filter_upwards [eventually_gt_atTop (a / b)] with τ h1
    refine Or.inr (Or.inl (mul_neg_of_pos_of_neg ?_ ?_))
    · rw [div_lt_iff_of_neg hb] at h1
      linarith
    · nlinarith

/-- The mirror image of `eventually_bookCert_atTop`. -/
theorem eventually_bookCert_atBot {ea eb a b : ℝ} (hb : b < 0)
    (h : 0 < eb ∨ (eb < 0 ∧ ea * b - eb * a ≤ 0) ∨ (eb = 0 ∧ 0 < ea)) :
    ∀ᶠ τ in atBot, BookCert ea eb a b τ 1 := by
  have h' : ∀ᶠ τ in atTop, BookCert (-ea) eb (-a) b τ 1 := by
    refine eventually_bookCert_atTop hb ?_
    rcases h with h | ⟨h, hD⟩ | ⟨h, hea⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h, by linarith⟩)
    · exact Or.inr (Or.inr ⟨h, by linarith⟩)
  exact (tendsto_neg_atBot_atTop.eventually h').mono fun τ hτ => bookCert_neg.1 hτ

/-- A view point on the positive first axis and targets far out in the positive direction have
certificates for every ray. -/
theorem eventually_bookCert_atTop_of_pos {ea eb a : ℝ} (he : ea ≠ 0 ∨ eb ≠ 0) (ha : 0 < a) :
    ∀ᶠ τ in atTop, BookCert ea eb a 0 τ 1 := by
  rcases lt_trichotomy eb 0 with h | h | h
  · filter_upwards [eventually_gt_atTop (ea / eb)] with τ hτ
    refine Or.inl (mul_pos (by nlinarith) ?_)
    rw [div_lt_iff_of_neg h] at hτ
    linarith
  · subst h
    have hea : ea ≠ 0 := he.resolve_right (by simp)
    exact Eventually.of_forall fun τ => Or.inr (Or.inr ⟨by ring, by simpa using hea⟩)
  · filter_upwards [eventually_gt_atTop ((ea + eb * a) / eb)] with τ hτ
    refine Or.inr (Or.inl (mul_neg_of_pos_of_neg (by linarith) ?_))
    rw [div_lt_iff₀ h] at hτ
    linarith

/-- A view point on the negative first axis and targets far out in the negative direction have
certificates for every ray. -/
theorem eventually_bookCert_atBot_of_neg {ea eb a : ℝ} (he : ea ≠ 0 ∨ eb ≠ 0) (ha : a < 0) :
    ∀ᶠ τ in atBot, BookCert ea eb a 0 τ 1 := by
  have h' : ∀ᶠ τ in atTop, BookCert (-ea) eb (-a) 0 τ 1 :=
    eventually_bookCert_atTop_of_pos (he.imp (fun h => neg_ne_zero.2 h) id) (by linarith)
  exact (tendsto_neg_atBot_atTop.eventually h').mono fun τ hτ => bookCert_neg.1 hτ

/-- The view point at the origin: every target off the line of the ray has a certificate. -/
theorem bookCert_zero {ea eb τ : ℝ} (h : ea - eb * τ ≠ 0) : BookCert ea eb 0 0 τ 1 :=
  Or.inr (Or.inr ⟨by ring, by simpa using h⟩)

theorem eventually_bookCert_zero {ea eb : ℝ} (he : ea ≠ 0 ∨ eb ≠ 0) {l : Filter ℝ}
    (hl : l ≤ cofinite) : ∀ᶠ τ in l, BookCert ea eb 0 0 τ 1 := by
  by_cases heb : eb = 0
  · subst heb
    have hea : ea ≠ 0 := he.resolve_right (by simp)
    exact Eventually.of_forall fun τ => bookCert_zero (by simpa using hea)
  · filter_upwards [le_cofinite_iff_eventually_ne.1 hl (ea / eb)] with τ hτ
    refine bookCert_zero fun h0 => hτ ?_
    rw [eq_div_iff heb]
    linarith

/-- A set of a proper filter on the line that is finer than the cofinite filter is infinite. -/
theorem infinite_of_mem_of_le_cofinite {l : Filter ℝ} [l.NeBot] (hl : l ≤ cofinite) {s : Set ℝ}
    (hs : s ∈ l) : s.Infinite := by
  intro hfin
  have h1 : sᶜ ∈ l := hl hfin.compl_mem_cofinite
  have h2 : s ∩ sᶜ ∈ l := inter_mem hs h1
  rw [Set.inter_compl_self] at h2
  exact NeBot.ne ‹_› (empty_mem_iff_bot.1 h2)

/-- **Targets for a view point.** Finitely many rays in the plane, all of which but at most one
point strictly upwards, and a view point: the targets `(τ, 1)` that have certificates for all the
rays form an infinite set. -/
theorem exists_infinite_bookCert {ι : Type*} (T : Finset ι) (ea eb : ι → ℝ)
    (he : ∀ i ∈ T, ea i ≠ 0 ∨ eb i ≠ 0) (i₀ : ι) (hpos : ∀ i ∈ T, i ≠ i₀ → 0 < eb i)
    (a b : ℝ) :
    ∃ G : Set ℝ, G.Infinite ∧ ∀ τ ∈ G, ∀ i ∈ T, BookCert (ea i) (eb i) a b τ 1 := by
  suffices h : ∃ l : Filter ℝ, l.NeBot ∧ l ≤ cofinite ∧
      ∀ i ∈ T, ∀ᶠ τ in l, BookCert (ea i) (eb i) a b τ 1 by
    obtain ⟨l, hne, hl, hall⟩ := h
    exact ⟨{τ | ∀ i ∈ T, BookCert (ea i) (eb i) a b τ 1},
      infinite_of_mem_of_le_cofinite hl ((eventually_all_finset T).2 hall), fun τ hτ => hτ⟩
  rcases lt_trichotomy b 0 with hb | hb | hb
  · by_cases hdir : i₀ ∈ T → (0 < eb i₀ ∨ (eb i₀ < 0 ∧ 0 ≤ ea i₀ * b - eb i₀ * a) ∨
        (eb i₀ = 0 ∧ ea i₀ < 0))
    · refine ⟨atTop, inferInstance, le_cofinite_iff_eventually_ne.2 eventually_ne_atTop,
        fun i hi => eventually_bookCert_atTop hb ?_⟩
      by_cases hi0 : i = i₀
      · subst hi0
        exact hdir hi
      · exact Or.inl (hpos i hi hi0)
    · refine ⟨atBot, inferInstance, le_cofinite_iff_eventually_ne.2 eventually_ne_atBot,
        fun i hi => eventually_bookCert_atBot hb ?_⟩
      by_cases hi0 : i = i₀
      · subst hi0
        push Not at hdir
        obtain ⟨-, h1, h2, h3⟩ := hdir
        rcases h1.eq_or_lt with h4 | h4
        · refine Or.inr (Or.inr ⟨h4, lt_of_le_of_ne (h3 h4) ?_⟩)
          exact fun h5 => (he i hi).elim (fun h => h h5.symm) fun h => h h4
        · exact Or.inr (Or.inl ⟨h4, (h2 h4).le⟩)
      · exact Or.inl (hpos i hi hi0)
  · subst hb
    rcases lt_trichotomy a 0 with ha | ha | ha
    · exact ⟨atBot, inferInstance, le_cofinite_iff_eventually_ne.2 eventually_ne_atBot,
        fun i hi => eventually_bookCert_atBot_of_neg (he i hi) ha⟩
    · subst ha
      exact ⟨atTop, inferInstance, le_cofinite_iff_eventually_ne.2 eventually_ne_atTop,
        fun i hi => eventually_bookCert_zero (he i hi)
          (le_cofinite_iff_eventually_ne.2 eventually_ne_atTop)⟩
    · exact ⟨atTop, inferInstance, le_cofinite_iff_eventually_ne.2 eventually_ne_atTop,
        fun i hi => eventually_bookCert_atTop_of_pos (he i hi) ha⟩
  · exact ⟨𝓝[≠] (a / b), inferInstance, nhdsNE_le_cofinite _,
      fun i hi => eventually_bookCert_nhdsNE (he i hi) hb⟩

/-- **Targets for a view point next to the end of a ray.** A ray that ends at the point
`(a₀, b₀)` and runs from there to the origin and beyond, a view point `(aB, bB)`, and finitely
many rays from the origin, all of which point strictly upwards if `b₀ < 0`: the targets `(τ, 1)`
that have a certificate for the first ray, seen from `(aB, bB)` relative to `(a₀, b₀)`, and
certificates for the other rays, seen from `(a₀, b₀)`, form an infinite set. -/
theorem exists_infinite_bookCert_apex {ι : Type*} (T : Finset ι) (ea eb : ι → ℝ)
    (he : ∀ i ∈ T, ea i ≠ 0 ∨ eb i ≠ 0) {a₀ b₀ : ℝ} (h₀ : a₀ ≠ 0 ∨ b₀ ≠ 0)
    (hpos : b₀ < 0 → ∀ i ∈ T, 0 < eb i) (aB bB : ℝ) :
    ∃ G : Set ℝ, G.Infinite ∧ ∀ τ ∈ G,
      BookCert (-a₀) (-b₀) (aB - a₀) (bB - b₀) (τ - a₀) (1 - b₀) ∧
        ∀ i ∈ T, BookCert (ea i) (eb i) a₀ b₀ τ 1 := by
  suffices h : ∃ l : Filter ℝ, l.NeBot ∧ l ≤ cofinite ∧
      (∀ᶠ τ in l, BookCert (-a₀) (-b₀) (aB - a₀) (bB - b₀) (τ - a₀) (1 - b₀)) ∧
      ∀ i ∈ T, ∀ᶠ τ in l, BookCert (ea i) (eb i) a₀ b₀ τ 1 by
    obtain ⟨l, hne, hl, h1, hall⟩ := h
    exact ⟨{τ | BookCert (-a₀) (-b₀) (aB - a₀) (bB - b₀) (τ - a₀) (1 - b₀) ∧
        ∀ i ∈ T, BookCert (ea i) (eb i) a₀ b₀ τ 1},
      infinite_of_mem_of_le_cofinite hl (h1.and ((eventually_all_finset T).2 hall)),
      fun τ hτ => hτ⟩
  have e1 : -a₀ * (bB - b₀) - -b₀ * (aB - a₀) = -(a₀ * bB - b₀ * aB) := by ring
  have e2 : ∀ τ : ℝ, -a₀ * (1 - b₀) - -b₀ * (τ - a₀) = b₀ * τ - a₀ := fun τ => by ring
  have hI : ∀ τ : ℝ, 0 < (a₀ * bB - b₀ * aB) * (a₀ - b₀ * τ) →
      BookCert (-a₀) (-b₀) (aB - a₀) (bB - b₀) (τ - a₀) (1 - b₀) := fun τ h =>
    Or.inl (by rw [e1, e2]; linarith)
  have hIII : ∀ τ : ℝ, a₀ * bB - b₀ * aB = 0 → b₀ * τ - a₀ ≠ 0 →
      BookCert (-a₀) (-b₀) (aB - a₀) (bB - b₀) (τ - a₀) (1 - b₀) := fun τ h h' =>
    Or.inr (Or.inr ⟨by rw [e1, h, neg_zero], by rw [e2]; exact h'⟩)
  rcases lt_trichotomy b₀ 0 with hb | hb | hb
  · rcases lt_trichotomy (a₀ * bB - b₀ * aB) 0 with hD | hD | hD
    · refine ⟨atBot, inferInstance, le_cofinite_iff_eventually_ne.2 eventually_ne_atBot, ?_,
        fun i hi => eventually_bookCert_atBot hb (Or.inl (hpos hb i hi))⟩
      filter_upwards [eventually_lt_atBot (a₀ / b₀)] with τ hτ
      rw [lt_div_iff_of_neg hb] at hτ
      exact hI τ (mul_pos_of_neg_of_neg hD (by linarith))
    · refine ⟨atTop, inferInstance, le_cofinite_iff_eventually_ne.2 eventually_ne_atTop, ?_,
        fun i hi => eventually_bookCert_atTop hb (Or.inl (hpos hb i hi))⟩
      filter_upwards [eventually_gt_atTop (a₀ / b₀)] with τ hτ
      rw [div_lt_iff_of_neg hb] at hτ
      exact hIII τ hD (by linarith)
    · refine ⟨atTop, inferInstance, le_cofinite_iff_eventually_ne.2 eventually_ne_atTop, ?_,
        fun i hi => eventually_bookCert_atTop hb (Or.inl (hpos hb i hi))⟩
      filter_upwards [eventually_gt_atTop (a₀ / b₀)] with τ hτ
      rw [div_lt_iff_of_neg hb] at hτ
      exact hI τ (mul_pos hD (by linarith))
  · subst hb
    have ha₀ : a₀ ≠ 0 := h₀.resolve_right (by simp)
    have hII : ∀ τ : ℝ, bB < 0 → (aB - a₀ - bB * (τ - a₀)) * a₀ > 0 →
        BookCert (-a₀) (-0) (aB - a₀) (bB - 0) (τ - a₀) (1 - 0) := fun τ hbB h => by
      refine Or.inr (Or.inl ?_)
      have e3 : ((aB - a₀) * (1 - 0) - (bB - 0) * (τ - a₀)) *
          (-a₀ * (1 - 0) - -0 * (τ - a₀) - (-a₀ * (bB - 0) - -0 * (aB - a₀))) =
          -((aB - a₀ - bB * (τ - a₀)) * a₀ * (1 - bB)) := by ring
      rw [e3]
      have : 0 < (aB - a₀ - bB * (τ - a₀)) * a₀ * (1 - bB) := mul_pos h (by linarith)
      linarith
    have hcases : ∀ τ : ℝ, (bB < 0 → (aB - a₀ - bB * (τ - a₀)) * a₀ > 0) →
        BookCert (-a₀) (-0) (aB - a₀) (bB - 0) (τ - a₀) (1 - 0) := fun τ h => by
      rcases lt_trichotomy bB 0 with hbB | hbB | hbB
      · exact hII τ hbB (h hbB)
      · refine hIII τ (by rw [hbB]; ring) ?_
        rw [zero_mul, zero_sub]
        exact neg_ne_zero.2 ha₀
      · refine hI τ ?_
        have : (a₀ * bB - 0 * aB) * (a₀ - 0 * τ) = a₀ ^ 2 * bB := by ring
        rw [this]
        exact mul_pos (by positivity) hbB
    rcases lt_or_gt_of_ne ha₀ with ha | ha
    · refine ⟨atBot, inferInstance, le_cofinite_iff_eventually_ne.2 eventually_ne_atBot, ?_,
        fun i hi => eventually_bookCert_atBot_of_neg (he i hi) ha⟩
      filter_upwards [eventually_lt_atBot (a₀ + (aB - a₀) / bB)] with τ hτ
      refine hcases τ fun hbB => ?_
      have h1 : τ - a₀ < (aB - a₀) / bB := by linarith
      rw [lt_div_iff_of_neg hbB] at h1
      exact mul_pos_of_neg_of_neg (by linarith) ha
    · refine ⟨atTop, inferInstance, le_cofinite_iff_eventually_ne.2 eventually_ne_atTop, ?_,
        fun i hi => eventually_bookCert_atTop_of_pos (he i hi) ha⟩
      filter_upwards [eventually_gt_atTop (a₀ + (aB - a₀) / bB)] with τ hτ
      refine hcases τ fun hbB => ?_
      have h1 : (aB - a₀) / bB < τ - a₀ := by linarith
      rw [div_lt_iff_of_neg hbB] at h1
      exact mul_pos (by linarith) ha
  · have hmono : ∀ i ∈ T, ∀ l : Filter ℝ, l ≤ 𝓝[≠] (a₀ / b₀) →
        ∀ᶠ τ in l, BookCert (ea i) (eb i) a₀ b₀ τ 1 := fun i hi l hl =>
      (eventually_bookCert_nhdsNE (he i hi) hb).filter_mono hl
    have hlt : 𝓝[<] (a₀ / b₀) ≤ 𝓝[≠] (a₀ / b₀) :=
      nhdsWithin_mono _ fun x hx => ne_of_lt hx
    have hgt : 𝓝[>] (a₀ / b₀) ≤ 𝓝[≠] (a₀ / b₀) :=
      nhdsWithin_mono _ fun x hx => ne_of_gt hx
    rcases lt_trichotomy (a₀ * bB - b₀ * aB) 0 with hD | hD | hD
    · refine ⟨𝓝[>] (a₀ / b₀), inferInstance, hgt.trans (nhdsNE_le_cofinite _), ?_,
        fun i hi => hmono i hi _ hgt⟩
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      rw [Set.mem_Ioi, div_lt_iff₀ hb] at hτ
      exact hI τ (mul_pos_of_neg_of_neg hD (by linarith))
    · refine ⟨𝓝[>] (a₀ / b₀), inferInstance, hgt.trans (nhdsNE_le_cofinite _), ?_,
        fun i hi => hmono i hi _ hgt⟩
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      rw [Set.mem_Ioi, div_lt_iff₀ hb] at hτ
      exact hIII τ hD (by linarith)
    · refine ⟨𝓝[<] (a₀ / b₀), inferInstance, hlt.trans (nhdsNE_le_cofinite _), ?_,
        fun i hi => hmono i hi _ hlt⟩
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      rw [Set.mem_Iio, lt_div_iff₀ hb] at hτ
      exact hI τ (mul_pos hD (by linarith))

/-- The certificates are open in the target. -/
theorem BookCert.eventually {e₁ e₂ v₁ v₂ q₁ q₂ : ℝ} (h : BookCert e₁ e₂ v₁ v₂ q₁ q₂)
    {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {x₀ : X} (hf : ContinuousAt f x₀)
    (hg : ContinuousAt g x₀) (h1 : f x₀ = q₁) (h2 : g x₀ = q₂) :
    ∀ᶠ x in 𝓝 x₀, BookCert e₁ e₂ v₁ v₂ (f x) (g x) := by
  subst h1 h2
  rcases h with h | h | ⟨h, h'⟩
  · have hc : ContinuousAt (fun x => (e₁ * v₂ - e₂ * v₁) * (e₁ * g x - e₂ * f x)) x₀ := by
      fun_prop
    exact (hc.eventually (lt_mem_nhds h)).mono fun x hx => Or.inl hx
  · have hc : ContinuousAt (fun x => (v₁ * g x - v₂ * f x) *
        ((e₁ * g x - e₂ * f x) - (e₁ * v₂ - e₂ * v₁))) x₀ := by
      fun_prop
    exact (hc.eventually (gt_mem_nhds h)).mono fun x hx => Or.inr (Or.inl hx)
  · have hc : ContinuousAt (fun x => e₁ * g x - e₂ * f x) x₀ := by
      fun_prop
    exact (hc.eventually_ne h').mono fun x hx => Or.inr (Or.inr ⟨h, hx⟩)

/-! ### Coordinates transverse to the spine -/

/-- The first coordinate of a point relative to the line through `L₁` and `L₂`, which is not
vertical: the height of the point above `L₁`, minus the height that the line gains over the
horizontal advance of the point along the line. It vanishes on the line, and on the vertical
axis it is the height up to a constant. -/
noncomputable def spineA (L₁ L₂ p : R3) : ℝ :=
  p 2 - L₁ 2 - (L₂ 2 - L₁ 2) * ((L₂ 0 - L₁ 0) * (p 0 - L₁ 0) + (L₂ 1 - L₁ 1) * (p 1 - L₁ 1)) /
    ((L₂ 0 - L₁ 0) ^ 2 + (L₂ 1 - L₁ 1) ^ 2)

/-- The second coordinate of a point relative to the line through `L₁` and `L₂`, which is skew
to the vertical axis: the horizontal signed distance to the line, in the unit for which the
points of the axis have the coordinate one. It vanishes on the line. -/
noncomputable def spineB (L₁ L₂ p : R3) : ℝ :=
  cross2 (p - L₁) (L₂ - L₁) / -cross2 L₁ L₂

theorem spineA_combo (L₁ L₂ : R3) {α β γ : ℝ} (h : α + β + γ = 1) (X Y Z : R3) :
    spineA L₁ L₂ (α • X + β • Y + γ • Z) =
      α * spineA L₁ L₂ X + β * spineA L₁ L₂ Y + γ * spineA L₁ L₂ Z := by
  have hα : α = 1 - β - γ := by linarith
  subst hα
  simp only [spineA, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem spineB_combo (L₁ L₂ : R3) {α β γ : ℝ} (h : α + β + γ = 1) (X Y Z : R3) :
    spineB L₁ L₂ (α • X + β • Y + γ • Z) =
      α * spineB L₁ L₂ X + β * spineB L₁ L₂ Y + γ * spineB L₁ L₂ Z := by
  have hα : α = 1 - β - γ := by linarith
  subst hα
  simp only [spineB, cross2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

theorem spine_sq_pos {L₁ L₂ : R3} (hL : cross2 L₁ L₂ ≠ 0) :
    0 < (L₂ 0 - L₁ 0) ^ 2 + (L₂ 1 - L₁ 1) ^ 2 := by
  by_contra hcon
  have h0 : (L₂ 0 - L₁ 0) ^ 2 + (L₂ 1 - L₁ 1) ^ 2 = 0 :=
    le_antisymm (not_lt.1 hcon) (by positivity)
  have h1 : (L₂ 0 - L₁ 0) ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (L₂ 1 - L₁ 1)]) (sq_nonneg _)
  have h2 : (L₂ 1 - L₁ 1) ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (L₂ 0 - L₁ 0)]) (sq_nonneg _)
  have h3 : L₂ 0 = L₁ 0 := sub_eq_zero.1 ((pow_eq_zero_iff (two_ne_zero)).1 h1)
  have h4 : L₂ 1 = L₁ 1 := sub_eq_zero.1 ((pow_eq_zero_iff (two_ne_zero)).1 h2)
  apply hL
  simp only [cross2, h3, h4]
  ring

theorem spineA_lineMap {L₁ L₂ : R3} (hL : cross2 L₁ L₂ ≠ 0) (c : ℝ) :
    spineA L₁ L₂ (AffineMap.lineMap L₁ L₂ c) = 0 := by
  have hN := (spine_sq_pos hL).ne'
  simp only [spineA, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  field_simp
  ring

theorem spineB_lineMap (L₁ L₂ : R3) (c : ℝ) :
    spineB L₁ L₂ (AffineMap.lineMap L₁ L₂ c) = 0 := by
  simp only [spineB, cross2, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul]
  rw [div_eq_zero_iff]
  left
  ring

theorem spineA_axisPt (L₁ L₂ : R3) (h : ℝ) :
    spineA L₁ L₂ (axisPt h) = h + spineA L₁ L₂ (axisPt 0) := by
  simp only [spineA, axisPt_zero, axisPt_one, axisPt_two]
  ring

theorem spineB_axisPt {L₁ L₂ : R3} (hL : cross2 L₁ L₂ ≠ 0) (h : ℝ) :
    spineB L₁ L₂ (axisPt h) = 1 := by
  rw [spineB, div_eq_one_iff_eq (neg_ne_zero.2 hL)]
  simp only [cross2, PiLp.sub_apply, axisPt_zero, axisPt_one]
  ring

theorem continuous_spineA (L₁ L₂ : R3) : Continuous (spineA L₁ L₂) := by
  unfold spineA
  fun_prop

theorem continuous_spineB (L₁ L₂ : R3) : Continuous (spineB L₁ L₂) := by
  unfold spineB cross2
  simp only [PiLp.sub_apply]
  fun_prop

/-- A point with both coordinates zero lies on the spine. -/
theorem exists_eq_lineMap_of_spine_eq_zero {L₁ L₂ p : R3} (hL : cross2 L₁ L₂ ≠ 0)
    (hA : spineA L₁ L₂ p = 0) (hB : spineB L₁ L₂ p = 0) :
    ∃ c : ℝ, p = AffineMap.lineMap L₁ L₂ c := by
  have hN := (spine_sq_pos hL).ne'
  have hB' : cross2 (p - L₁) (L₂ - L₁) = 0 := by
    rcases div_eq_zero_iff.1 hB with h | h
    · exact h
    · exact absurd (neg_eq_zero.1 h) hL
  simp only [cross2, PiLp.sub_apply] at hB'
  simp only [spineA] at hA
  rw [mul_div_assoc] at hA
  set c : ℝ := ((L₂ 0 - L₁ 0) * (p 0 - L₁ 0) + (L₂ 1 - L₁ 1) * (p 1 - L₁ 1)) /
    ((L₂ 0 - L₁ 0) ^ 2 + (L₂ 1 - L₁ 1) ^ 2) with hc
  have h0 : p 0 - L₁ 0 = c * (L₂ 0 - L₁ 0) := by
    rw [hc, div_mul_eq_mul_div, eq_div_iff hN]
    linear_combination (L₂ 1 - L₁ 1) * hB'
  have h1 : p 1 - L₁ 1 = c * (L₂ 1 - L₁ 1) := by
    rw [hc, div_mul_eq_mul_div, eq_div_iff hN]
    linear_combination -(L₂ 0 - L₁ 0) * hB'
  refine ⟨c, ext3 ?_ ?_ ?_⟩ <;>
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    linarith

/-- The apex of a tooth over the spine has a positive second coordinate: the half-plane of the
tooth meets the axis. -/
theorem spineB_pos_of_tooth {L₁ L₂ E : R3} {c₁ c₂ : ℝ}
    (h1 : cross2 (AffineMap.lineMap L₁ L₂ c₁ : R3) (AffineMap.lineMap L₁ L₂ c₂) < 0)
    (h2 : 0 < cross2 (AffineMap.lineMap L₁ L₂ c₁) E)
    (h3 : 0 < cross2 E (AffineMap.lineMap L₁ L₂ c₂)) : 0 < spineB L₁ L₂ E := by
  have e1 : (c₂ - c₁) * cross2 (E - L₁) (L₂ - L₁) =
      cross2 (AffineMap.lineMap L₁ L₂ c₁) E + cross2 E (AffineMap.lineMap L₁ L₂ c₂) -
        cross2 (AffineMap.lineMap L₁ L₂ c₁ : R3) (AffineMap.lineMap L₁ L₂ c₂) := by
    simp only [cross2, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    ring
  have e2 : (c₂ - c₁) * -cross2 L₁ L₂ =
      -cross2 (AffineMap.lineMap L₁ L₂ c₁ : R3) (AffineMap.lineMap L₁ L₂ c₂) := by
    simp only [cross2, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  have hc : c₂ - c₁ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at e2
    linarith
  unfold spineB
  rw [← mul_div_mul_left _ _ hc, e1, e2]
  exact div_pos (by linarith) (by linarith)

/-! ### Triangles and pages -/

/-- A closed triangle is compact. -/
theorem isCompact_triangle (A B C : R3) : IsCompact (triangle A B C) := by
  have hK : IsCompact {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by
    refine (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := (1, 1))).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
      exact ⟨⟨ha, hb⟩, ⟨by simp only; linarith, by simp only; linarith⟩⟩
  have himg : triangle A B C = (fun p : ℝ × ℝ => p.1 • A + p.2 • B + (1 - p.1 - p.2) • C) ''
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by
    ext x
    constructor
    · rintro ⟨a, b, c, ha, hb, hc, hsum, rfl⟩
      refine ⟨(a, b), ⟨ha, hb, by simp only; linarith⟩, ?_⟩
      have hc' : c = 1 - a - b := by linarith
      rw [hc']
    · rintro ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
      exact ⟨a, b, 1 - a - b, ha, hb, by simp only at hab; linarith, by ring, rfl⟩
  rw [himg]
  exact hK.image (by fun_prop)

/-- A triangle with its base on the segment `A B` lies in the triangle over the whole
segment. -/
theorem triangle_lineMap_subset {A B D : R3} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) D ⊆ triangle A B D := by
  rintro p ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
  refine ⟨α * (1 - s) + β * (1 - t), α * s + β * t, γ, ?_, ?_, hγ, ?_, ?_⟩
  · have h1 := mul_nonneg hα (sub_nonneg.2 hs.2)
    have h2 := mul_nonneg hβ (sub_nonneg.2 ht.2)
    linarith
  · have h1 := mul_nonneg hα hs.1
    have h2 := mul_nonneg hβ ht.1
    linarith
  · have e : α * (1 - s) + β * (1 - t) + (α * s + β * t) + γ = α + β + γ := by ring
    rw [e, hsum]
  · simp only [AffineMap.lineMap_apply_module]
    module

/-- The coordinates of a point of a page are a multiple, by a factor between zero and one, of
the coordinates of the apex. -/
theorem exists_spine_eq_of_mem_page {L₁ L₂ U V E p : R3} (hUA : spineA L₁ L₂ U = 0)
    (hUB : spineB L₁ L₂ U = 0) (hVA : spineA L₁ L₂ V = 0) (hVB : spineB L₁ L₂ V = 0)
    (hp : p ∈ triangle U V E) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ spineA L₁ L₂ p = c * spineA L₁ L₂ E ∧
      spineB L₁ L₂ p = c * spineB L₁ L₂ E := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := hp
  refine ⟨γ, hγ, by linarith, ?_, ?_⟩
  · rw [spineA_combo L₁ L₂ hsum, hUA, hVA]
    ring
  · rw [spineB_combo L₁ L₂ hsum, hUB, hVB]
    ring

/-- A point of a segment that lies on a page is the starting point of the segment, if the end
point has a certificate for the page, seen from the starting point. -/
theorem eq_of_mem_segment_of_bookCert {L₁ L₂ U V E x q p : R3} (hUA : spineA L₁ L₂ U = 0)
    (hUB : spineB L₁ L₂ U = 0) (hVA : spineA L₁ L₂ V = 0) (hVB : spineB L₁ L₂ V = 0)
    (hc : BookCert (spineA L₁ L₂ E) (spineB L₁ L₂ E) (spineA L₁ L₂ x) (spineB L₁ L₂ x)
      (spineA L₁ L₂ q) (spineB L₁ L₂ q))
    (hp : p ∈ segment ℝ x q) (hpage : p ∈ triangle U V E) : p = x := by
  obtain ⟨c, hc0, -, hA, hB⟩ := exists_spine_eq_of_mem_page hUA hUB hVA hVB hpage
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  have e : a • x + b • q = a • x + b • q + (0 : ℝ) • x := by simp
  rw [e, spineA_combo L₁ L₂ (by linarith)] at hA
  rw [e, spineB_combo L₁ L₂ (by linarith)] at hB
  have hb0 : b = 0 := hc.eq_zero ha hb hc0 (by linarith) (by linarith)
  have ha1 : a = 1 := by linarith
  rw [hb0, ha1]
  simp

/-- **The cone lemma.** Let `Z` be one end point of the segment `A B` and `Z'` the other. If a
point `p` of the triangle `A B D` has coordinates, relative to those of `Z`, on the ray of `e`,
and if `D` has a certificate for this ray, seen from `Z'` relative to `Z`, then `p` lies on the
segment. -/
theorem mem_segment_of_bookCert {L₁ L₂ A B Z Z' D p : R3}
    (hZ : (Z = A ∧ Z' = B) ∨ (Z = B ∧ Z' = A)) {e₁ e₂ : ℝ}
    (hc : BookCert e₁ e₂ (spineA L₁ L₂ Z' - spineA L₁ L₂ Z) (spineB L₁ L₂ Z' - spineB L₁ L₂ Z)
      (spineA L₁ L₂ D - spineA L₁ L₂ Z) (spineB L₁ L₂ D - spineB L₁ L₂ Z))
    (hp : p ∈ triangle A B D) {c : ℝ} (hc0 : 0 ≤ c)
    (hA : spineA L₁ L₂ p - spineA L₁ L₂ Z = c * e₁)
    (hB : spineB L₁ L₂ p - spineB L₁ L₂ Z = c * e₂) : p ∈ segment ℝ A B := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := hp
  rw [spineA_combo L₁ L₂ hsum] at hA
  rw [spineB_combo L₁ L₂ hsum] at hB
  have hγ0 : γ = 0 := by
    rcases hZ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine hc.eq_zero hβ hγ hc0 ?_ ?_
      · have hα' : α = 1 - β - γ := by linarith
        rw [hα'] at hA
        linear_combination hA
      · have hα' : α = 1 - β - γ := by linarith
        rw [hα'] at hB
        linear_combination hB
    · refine hc.eq_zero hα hγ hc0 ?_ ?_
      · have hβ' : β = 1 - α - γ := by linarith
        rw [hβ'] at hA
        linear_combination hA
      · have hβ' : β = 1 - α - γ := by linarith
        rw [hβ'] at hB
        linear_combination hB
  exact ⟨α, β, hα, hβ, by linarith, by rw [hγ0]; simp⟩

/-! ### Books -/

/-- The triangles `T`, each given by its two base points and its apex, are the pages of a book
next to the segment `A B`: their bases lie on the line through `L₁` and `L₂`, the spine, which
is skew to the axis, and their apexes do not; a page meets the segment at most in an end point
of the segment, which is then the apex of the page or a point of the spine; and all pages but
at most one are teeth: the base runs clockwise about the axis and the two other edges run
counterclockwise. -/
structure IsBook (L₁ L₂ A B : R3) (T : Finset (R3 × R3 × R3)) : Prop where
  /-- The spine is skew to the axis. -/
  skew : cross2 L₁ L₂ ≠ 0
  /-- The first base point of a page lies on the spine. -/
  base_left : ∀ t ∈ T, ∃ c : ℝ, t.1 = AffineMap.lineMap L₁ L₂ c
  /-- The second base point of a page lies on the spine. -/
  base_right : ∀ t ∈ T, ∃ c : ℝ, t.2.1 = AffineMap.lineMap L₁ L₂ c
  /-- The apex of a page does not lie on the spine. -/
  apex : ∀ t ∈ T, ∀ c : ℝ, t.2.2 ≠ AffineMap.lineMap L₁ L₂ c
  /-- A page meets the segment at most in an end point, with its apex or on the spine. -/
  touch : ∀ t ∈ T, ∀ x ∈ triangle t.1 t.2.1 t.2.2, x ∈ segment ℝ A B →
    (x = A ∨ x = B) ∧ (x = t.2.2 ∨ ∃ c : ℝ, x = AffineMap.lineMap L₁ L₂ c)
  /-- All pages but at most one are teeth. -/
  teeth : ∃ t₀ : R3 × R3 × R3, ∀ t ∈ T, t ≠ t₀ →
    cross2 t.1 t.2.1 < 0 ∧ 0 < cross2 t.1 t.2.2 ∧ 0 < cross2 t.2.2 t.2.1

/-- **Local existence of teeth off a book.** Let `x` be a point of the segment `A B` next to a
book. Then there are infinitely many heights `h₀` such that, for some `δ`, every triangle with
its base on the segment within `δ` of `x` and its apex within `δ` of a point of the axis whose
height is within `δ` of `h₀` meets the pages of the book at most in the end points of the
segment. -/
theorem exists_local_book {L₁ L₂ A B : R3} {T : Finset (R3 × R3 × R3)}
    (hT : IsBook L₁ L₂ A B T) (hAB : A ≠ B) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ G : Set ℝ, G.Infinite ∧ ∀ h₀ ∈ G, ∃ δ : ℝ, 0 < δ ∧
      ∀ s' ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      dist (AffineMap.lineMap A B s' : R3) (AffineMap.lineMap A B s) < δ →
      dist (AffineMap.lineMap A B t' : R3) (AffineMap.lineMap A B s) < δ →
      ∀ h : ℝ, |h - h₀| < δ → ∀ D : R3, dist D (axisPt h) < δ →
        ∀ t ∈ T, ∀ p ∈ triangle t.1 t.2.1 t.2.2,
          p ∈ triangle (AffineMap.lineMap A B s') (AffineMap.lineMap A B t') D →
            p = A ∨ p = B := by
  classical
  obtain ⟨t₀, ht₀⟩ := hT.teeth
  set x : R3 := AffineMap.lineMap A B s with hx
  set c₀ : ℝ := spineA L₁ L₂ (axisPt 0) with hc₀
  have hxAB : x ∈ segment ℝ A B := by
    rw [segment_eq_image_lineMap]
    exact ⟨s, hs, rfl⟩
  have he : ∀ t ∈ T, spineA L₁ L₂ t.2.2 ≠ 0 ∨ spineB L₁ L₂ t.2.2 ≠ 0 := by
    intro t ht
    by_contra hcon
    push Not at hcon
    obtain ⟨c, hc⟩ := exists_eq_lineMap_of_spine_eq_zero hT.skew hcon.1 hcon.2
    exact hT.apex t ht c hc
  have hpos : ∀ t ∈ T, t ≠ t₀ → 0 < spineB L₁ L₂ t.2.2 := by
    intro t ht hne
    obtain ⟨c₁, h1⟩ := hT.base_left t ht
    obtain ⟨c₂, h2⟩ := hT.base_right t ht
    obtain ⟨g1, g2, g3⟩ := ht₀ t ht hne
    rw [h1, h2] at g1
    rw [h1] at g2
    rw [h2] at g3
    exact spineB_pos_of_tooth g1 g2 g3
  have hbase : ∀ t ∈ T, spineA L₁ L₂ t.1 = 0 ∧ spineB L₁ L₂ t.1 = 0 ∧
      spineA L₁ L₂ t.2.1 = 0 ∧ spineB L₁ L₂ t.2.1 = 0 := by
    intro t ht
    obtain ⟨c₁, h1⟩ := hT.base_left t ht
    obtain ⟨c₂, h2⟩ := hT.base_right t ht
    rw [h1, h2]
    exact ⟨spineA_lineMap hT.skew c₁, spineB_lineMap L₁ L₂ c₁, spineA_lineMap hT.skew c₂,
      spineB_lineMap L₁ L₂ c₂⟩
  have hinf : ∀ G' : Set ℝ, G'.Infinite → {h : ℝ | h + c₀ ∈ G'}.Infinite := fun G' hG' =>
    hG'.preimage (by rw [(add_right_surjective c₀).range_eq]; exact subset_univ _)
  have hhalf : ∀ (h₀ δ h : ℝ) (D : R3), |h - h₀| < δ / 2 → dist D (axisPt h) < δ / 2 →
      dist D (axisPt h₀) < δ := by
    intro h₀ δ h D hh hD
    refine (dist_triangle D (axisPt h) (axisPt h₀)).trans_lt ?_
    rw [dist_axisPt]
    linarith
  have hend : (s = 0 ∨ s = 1) → ∃ Z', (x = A ∧ Z' = B) ∨ (x = B ∧ Z' = A) := by
    rintro (h | h)
    · exact ⟨B, Or.inl ⟨by rw [hx, h, AffineMap.lineMap_apply_zero], rfl⟩⟩
    · exact ⟨A, Or.inr ⟨by rw [hx, h, AffineMap.lineMap_apply_one], rfl⟩⟩
  by_cases hα : (s = 0 ∨ s = 1) ∧ spineA L₁ L₂ x = 0 ∧ spineB L₁ L₂ x = 0
  · -- an end point on the spine: the other end point is the view point for all pages
    obtain ⟨hs01, hxA, hxB⟩ := hα
    obtain ⟨Z', hZ⟩ := hend hs01
    obtain ⟨G', hG', hcert⟩ := exists_infinite_bookCert T (fun t => spineA L₁ L₂ t.2.2)
      (fun t => spineB L₁ L₂ t.2.2) he t₀ hpos (spineA L₁ L₂ Z') (spineB L₁ L₂ Z')
    refine ⟨{h | h + c₀ ∈ G'}, hinf G' hG', fun h₀ hh₀ => ?_⟩
    have hev : ∀ᶠ D in 𝓝 (axisPt h₀), ∀ t ∈ T,
        BookCert (spineA L₁ L₂ t.2.2) (spineB L₁ L₂ t.2.2)
          (spineA L₁ L₂ Z' - spineA L₁ L₂ x) (spineB L₁ L₂ Z' - spineB L₁ L₂ x)
          (spineA L₁ L₂ D - spineA L₁ L₂ x) (spineB L₁ L₂ D - spineB L₁ L₂ x) := by
      refine (eventually_all_finset T).2 fun t ht => ?_
      have h1 := hcert _ hh₀ t ht
      simp only [hxA, hxB, sub_zero]
      exact h1.eventually (continuous_spineA L₁ L₂).continuousAt
        (continuous_spineB L₁ L₂).continuousAt (spineA_axisPt L₁ L₂ h₀)
        (spineB_axisPt hT.skew h₀)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ / 2, half_pos hδ, fun s' hs' t' ht' _ _ h hh D hD t ht p hp hpt => ?_⟩
    have hc := hball (hhalf h₀ δ h D hh hD) t ht
    obtain ⟨hUA, hUB, hVA, hVB⟩ := hbase t ht
    obtain ⟨c, hc0, -, hA, hB⟩ := exists_spine_eq_of_mem_page hUA hUB hVA hVB hp
    have hseg : p ∈ segment ℝ A B :=
      mem_segment_of_bookCert hZ hc (triangle_lineMap_subset hs' ht' hpt) hc0
        (by rw [hxA, sub_zero]; exact hA) (by rw [hxB, sub_zero]; exact hB)
    exact (hT.touch t ht p hp hseg).1
  · -- otherwise a page through `x` has its apex at `x`, and `x` is an end point
    have hapex : ∀ t ∈ T, x ∈ triangle t.1 t.2.1 t.2.2 → x = t.2.2 ∧ (s = 0 ∨ s = 1) := by
      intro t ht hxt
      obtain ⟨h1, h2⟩ := hT.touch t ht x hxt hxAB
      have hs01 : s = 0 ∨ s = 1 := by
        rcases h1 with h1 | h1
        · exact Or.inl ((AffineMap.lineMap_eq_left_iff.1 h1).resolve_left hAB)
        · exact Or.inr ((AffineMap.lineMap_eq_right_iff.1 h1).resolve_left hAB)
      refine ⟨h2.resolve_right fun ⟨c, hc⟩ => hα ⟨hs01, ?_, ?_⟩, hs01⟩
      · rw [hc]
        exact spineA_lineMap hT.skew c
      · rw [hc]
        exact spineB_lineMap L₁ L₂ c
    set T' : Finset (R3 × R3 × R3) := T.filter fun t => x ∉ triangle t.1 t.2.1 t.2.2 with hT'
    -- the pages that do not contain `x`, seen from `x`
    have hfree : ∀ h₀ : ℝ, (∀ t ∈ T', BookCert (spineA L₁ L₂ t.2.2) (spineB L₁ L₂ t.2.2)
        (spineA L₁ L₂ x) (spineB L₁ L₂ x) (h₀ + c₀) 1) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ x' y' D : R3, dist x' x < δ → dist y' x < δ →
          dist D (axisPt h₀) < δ → ∀ t ∈ T', Disjoint (triangle x' y' D)
            (triangle t.1 t.2.1 t.2.2) := by
      intro h₀ hc
      have hK : IsClosed (⋃ t ∈ T', triangle t.1 t.2.1 t.2.2) :=
        isClosed_biUnion_finset fun t _ => (isCompact_triangle _ _ _).isClosed
      have hdisj : Disjoint (segment ℝ x (axisPt h₀)) (⋃ t ∈ T', triangle t.1 t.2.1 t.2.2) := by
        refine Set.disjoint_left.2 fun p hp hpK => ?_
        obtain ⟨t, ht, hpt⟩ := Set.mem_iUnion₂.1 hpK
        obtain ⟨htT, hxt⟩ := Finset.mem_filter.1 ht
        obtain ⟨hUA, hUB, hVA, hVB⟩ := hbase t htT
        have h1 := hc t ht
        rw [← spineA_axisPt L₁ L₂ h₀, ← spineB_axisPt hT.skew h₀] at h1
        have hpx : p = x := eq_of_mem_segment_of_bookCert hUA hUB hVA hVB h1 hp hpt
        exact hxt (hpx ▸ hpt)
      obtain ⟨δ, hδ, hfar⟩ := exists_pos_disjoint_triangle hK hdisj
      exact ⟨δ, hδ, fun x' y' D h1 h2 h3 t ht =>
        (hfar x' y' D h1 h2 h3).mono_right fun q hq => Set.mem_iUnion₂.2 ⟨t, ht, hq⟩⟩
    by_cases hTx : ∃ t ∈ T, x ∈ triangle t.1 t.2.1 t.2.2
    · -- `x` is the apex of a page: the other end point is the view point for such pages
      obtain ⟨tz, htz, hxtz⟩ := hTx
      obtain ⟨hxE, hs01⟩ := hapex tz htz hxtz
      obtain ⟨Z', hZ⟩ := hend hs01
      have he' : ∀ t ∈ T', spineA L₁ L₂ t.2.2 ≠ 0 ∨ spineB L₁ L₂ t.2.2 ≠ 0 := fun t ht =>
        he t (Finset.mem_filter.1 ht).1
      have hx0 : spineA L₁ L₂ x ≠ 0 ∨ spineB L₁ L₂ x ≠ 0 := by
        rw [hxE]
        exact he tz htz
      have hpos' : spineB L₁ L₂ x < 0 → ∀ t ∈ T', 0 < spineB L₁ L₂ t.2.2 := by
        intro hneg t ht
        obtain ⟨htT, hxt⟩ := Finset.mem_filter.1 ht
        refine hpos t htT fun htt₀ => ?_
        have hne : tz ≠ t₀ := by
          rintro rfl
          rw [htt₀] at hxt
          exact hxt hxtz
        have h1 := hpos tz htz hne
        rw [← hxE] at h1
        linarith
      obtain ⟨G', hG', hcert⟩ := exists_infinite_bookCert_apex T'
        (fun t => spineA L₁ L₂ t.2.2) (fun t => spineB L₁ L₂ t.2.2) he' hx0 hpos'
        (spineA L₁ L₂ Z') (spineB L₁ L₂ Z')
      refine ⟨{h | h + c₀ ∈ G'}, hinf G' hG', fun h₀ hh₀ => ?_⟩
      obtain ⟨hcβ, hcfree⟩ := hcert _ hh₀
      obtain ⟨δ₁, hδ₁, hfar⟩ := hfree h₀ hcfree
      have hev : ∀ᶠ D in 𝓝 (axisPt h₀), BookCert (-spineA L₁ L₂ x) (-spineB L₁ L₂ x)
          (spineA L₁ L₂ Z' - spineA L₁ L₂ x) (spineB L₁ L₂ Z' - spineB L₁ L₂ x)
          (spineA L₁ L₂ D - spineA L₁ L₂ x) (spineB L₁ L₂ D - spineB L₁ L₂ x) :=
        hcβ.eventually ((continuous_spineA L₁ L₂).continuousAt.sub continuousAt_const)
          ((continuous_spineB L₁ L₂).continuousAt.sub continuousAt_const)
          (by rw [spineA_axisPt]) (by rw [spineB_axisPt hT.skew])
      obtain ⟨δ₂, hδ₂, hball⟩ := Metric.eventually_nhds_iff.1 hev
      refine ⟨min δ₁ δ₂ / 2, half_pos (lt_min hδ₁ hδ₂),
        fun s' hs' t' ht' hd1 hd2 h hh D hD t ht p hp hpt => ?_⟩
      have hD' := hhalf h₀ (min δ₁ δ₂) h D hh hD
      have hle : min δ₁ δ₂ / 2 ≤ δ₁ := (half_le_self (lt_min hδ₁ hδ₂).le).trans (min_le_left _ _)
      by_cases hxt : x ∈ triangle t.1 t.2.1 t.2.2
      · obtain ⟨hxEt, -⟩ := hapex t ht hxt
        have hc := hball (lt_of_lt_of_le hD' (min_le_right _ _))
        obtain ⟨hUA, hUB, hVA, hVB⟩ := hbase t ht
        obtain ⟨c, hc0, hc1, hA, hB⟩ := exists_spine_eq_of_mem_page hUA hUB hVA hVB hp
        have hseg : p ∈ segment ℝ A B :=
          mem_segment_of_bookCert hZ hc (triangle_lineMap_subset hs' ht' hpt) (c := 1 - c)
            (by linarith) (by rw [hA, hxEt]; ring) (by rw [hB, hxEt]; ring)
        exact (hT.touch t ht p hp hseg).1
      · exfalso
        have hmem : t ∈ T' := Finset.mem_filter.2 ⟨ht, hxt⟩
        exact Set.disjoint_left.1 (hfar _ _ D (lt_of_lt_of_le hd1 hle) (lt_of_lt_of_le hd2 hle)
          (lt_of_lt_of_le hD' (min_le_left _ _)) t hmem) hpt hp
    · -- `x` lies on no page
      push Not at hTx
      obtain ⟨G', hG', hcert⟩ := exists_infinite_bookCert T (fun t => spineA L₁ L₂ t.2.2)
        (fun t => spineB L₁ L₂ t.2.2) he t₀ hpos (spineA L₁ L₂ x) (spineB L₁ L₂ x)
      refine ⟨{h | h + c₀ ∈ G'}, hinf G' hG', fun h₀ hh₀ => ?_⟩
      obtain ⟨δ, hδ, hfar⟩ := hfree h₀ fun t ht => hcert _ hh₀ t (Finset.mem_filter.1 ht).1
      refine ⟨δ / 2, half_pos hδ, fun s' hs' t' ht' hd1 hd2 h hh D hD t ht p hp hpt => ?_⟩
      exfalso
      have hmem : t ∈ T' := Finset.mem_filter.2 ⟨ht, hTx t ht⟩
      exact Set.disjoint_left.1 (hfar _ _ D (hd1.trans (half_lt_self hδ))
        (hd2.trans (half_lt_self hδ)) (hhalf h₀ δ h D hh hD) t hmem) hpt hp

/-! ### Sawteeth off a book -/

variable {n : ℕ}

/-- **Existence of a sawtooth off a book.** Let `Q` be a polygonal link and let `A B` be a
segment that runs clockwise about the axis, where the edges of `Q` other than those that end at
`A` or start at `B` are in no plane through the axis, and let `T` be the pages of a book next to
the segment. Then the segment carries a sawtooth with respect to `Q` whose triangles meet the
pages at most in the end points of the segment. The sawtooth can be chosen with prescribed base
points, the other base points off a finite set, and the apexes off finitely many open
half-planes bounded by the line `A B`, off finitely many planes through the axis, and off a
closed set that contains only finitely many points of the axis, as in
`PolyLink.exists_isSawtooth`. -/
theorem exists_isSawtooth_of_isBook {Q : PolyLink n} {A B : R3} (hAB : cross2 A B < 0)
    (hgen : ∀ e ∈ Q.edges, e.2 ≠ A → e.1 ≠ B → cross2 e.1 e.2 ≠ 0) {L₁ L₂ : R3}
    {T : Finset (R3 × R3 × R3)} (hT : IsBook L₁ L₂ A B T) (pts avoid ps : Finset ℝ)
    (hpts : ∀ τ ∈ pts, τ ∈ Ioo (0 : ℝ) 1) (Ds : Finset R3) {N : Set R3} (hN : IsClosed N)
    (hNfin : {h | axisPt h ∈ N}.Finite) :
    ∃ (ts : List (R3 × ℝ)) (D : R3), IsSawtooth Q A B ts D ∧
      (∀ τ ∈ sawTeeth A B A ts D, ∀ t ∈ T, ∀ x ∈ triangle t.1 t.2.1 t.2.2,
        x ∈ triangle τ.1 τ.2.2 τ.2.1 → x = A ∨ x = B) ∧
      (∀ τ ∈ pts, τ ∈ ts.map Prod.snd) ∧ (∀ τ ∈ ts.map Prod.snd, τ ∉ pts → τ ∉ avoid) ∧
      ∀ D' ∈ D :: ts.map Prod.fst,
        (∀ D₀ ∈ Ds, ¬ ∃ s t : ℝ, 0 < t ∧ D' - A = s • (B - A) + t • (D₀ - A)) ∧
        (∀ τ ∈ ps, cross2 D' (AffineMap.lineMap A B τ) ≠ 0) ∧ D' ∉ N := by
  have hABne : A ≠ B := by
    rintro rfl
    have h0 : cross2 A A = 0 := by
      simp only [cross2]
      ring
    linarith
  obtain ⟨ts, D, h1, h2, h3, h4, h5, h6⟩ := exists_sawtooth_of_local hAB
    (fun X Y D => ((∀ p ∈ triangle X Y D, p ∈ Q.carrier → p ∈ segment ℝ X Y) ∧
      (∀ D₀ ∈ Ds, ¬ InHalfPlane A B D₀ D) ∧ D ∉ N) ∧
      ∀ t ∈ T, ∀ p ∈ triangle t.1 t.2.1 t.2.2, p ∈ triangle X Y D → p = A ∨ p = B)
    (fun s hs => by
      obtain ⟨F₁, hF₁, hfree⟩ := exists_local_segments hAB.ne Q.finite_edges hN hNfin Ds s
        fun e he => not_cross2_lineMap_eq_zero hAB.ne s (hgen e he)
      obtain ⟨G, hG, hbk⟩ := exists_local_book hT hABne hs
      obtain ⟨h₀, hh₀G, hh₀F⟩ := (hG.sdiff hF₁).nonempty
      obtain ⟨δ₁, F, hδ₁, hfree'⟩ := hfree h₀ hh₀F
      obtain ⟨δ₂, hδ₂, hbk'⟩ := hbk h₀ hh₀G
      refine ⟨h₀, min δ₁ δ₂, F, lt_min hδ₁ hδ₂,
        fun s' hs' t' ht' _ hd1 hd2 h hhF hh D hD hDhalf => ⟨?_, ?_⟩⟩
      · obtain ⟨c1, c2⟩ := hfree' s' t' (hd1.trans_le (min_le_left _ _))
          (hd2.trans_le (min_le_left _ _)) h hhF (hh.trans_le (min_le_left _ _)) D
          (hD.trans_le (min_le_left _ _)) hDhalf
        exact ⟨fun p hp ⟨e, he, hpe⟩ => c1 e he p hp hpe, c2⟩
      · exact hbk' s' hs' t' ht' (hd1.trans_le (min_le_right _ _))
          (hd2.trans_le (min_le_right _ _)) h (hh.trans_le (min_le_right _ _)) D
          (hD.trans_le (min_le_right _ _)))
    pts avoid ps hpts
  refine ⟨ts, D, ⟨h1, h2, fun T' hT' => ⟨(h3 T' hT').1, (h3 T' hT').2.1⟩,
    fun T' hT' => (h3 T' hT').2.2.1.1.1, h4⟩, fun τ hτ => (h3 τ hτ).2.2.1.2, h5, h6,
    fun D' hD' => ?_⟩
  obtain ⟨T', hT', rfl⟩ := exists_mem_sawTeeth_of_mem_apex A B ts A D hD'
  exact ⟨(h3 T' hT').2.2.1.1.2.1, (h3 T' hT').2.2.2.2, (h3 T' hT').2.2.1.1.2.2⟩

/-- **Existence of a sawtooth off a book**, without further conditions: a negative edge `A B` of
a polygonal link `Q` none of whose edges lies in a plane through the axis, and the pages `T` of
a book next to this edge, with its spine `L₁ L₂` skew to the axis: triangles with their bases on
the spine, all but at most one of which are teeth, that meet the edge at most in an end point of
the edge, with their apex or in a point of the spine. Then the edge carries a sawtooth whose
triangles meet the pages at most in the end points of the edge. -/
theorem exists_isSawtooth_of_book {Q : PolyLink n} (hgen : Q.AxisGeneric) {A B : R3}
    (hAB : cross2 A B < 0) {L₁ L₂ : R3} (hL : cross2 L₁ L₂ ≠ 0) (T : Finset (R3 × R3 × R3))
    (hT : ∀ t ∈ T, (∃ c : ℝ, t.1 = AffineMap.lineMap L₁ L₂ c) ∧
      (∃ c : ℝ, t.2.1 = AffineMap.lineMap L₁ L₂ c) ∧
      (∀ c : ℝ, t.2.2 ≠ AffineMap.lineMap L₁ L₂ c) ∧
      ∀ x ∈ triangle t.1 t.2.1 t.2.2, x ∈ segment ℝ A B →
        (x = A ∨ x = B) ∧ (x = t.2.2 ∨ ∃ c : ℝ, x = AffineMap.lineMap L₁ L₂ c))
    (hteeth : ∃ t₀ : R3 × R3 × R3, ∀ t ∈ T, t ≠ t₀ →
      cross2 t.1 t.2.1 < 0 ∧ 0 < cross2 t.1 t.2.2 ∧ 0 < cross2 t.2.2 t.2.1) :
    ∃ (ts : List (R3 × ℝ)) (D : R3), IsSawtooth Q A B ts D ∧
      ∀ τ ∈ sawTeeth A B A ts D, ∀ t ∈ T, ∀ x ∈ triangle t.1 t.2.1 t.2.2,
        x ∈ triangle τ.1 τ.2.2 τ.2.1 → x = A ∨ x = B := by
  have hbook : IsBook L₁ L₂ A B T :=
    ⟨hL, fun t ht => (hT t ht).1, fun t ht => (hT t ht).2.1, fun t ht => (hT t ht).2.2.1,
      fun t ht => (hT t ht).2.2.2, hteeth⟩
  obtain ⟨ts, D, h1, h2, -⟩ := exists_isSawtooth_of_isBook (Q := Q) hAB
    (fun e he _ _ => hgen e he) hbook ∅ ∅ ∅ (by simp) ∅ isClosed_empty (by simp)
  exact ⟨ts, D, h1, h2⟩

end PolyLink
