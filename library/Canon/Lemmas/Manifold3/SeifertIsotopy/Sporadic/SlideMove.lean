/-
The move of a stretch of a parked knot along the chain of a slide.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BandMove
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BridgeCurve
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SlideChain
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SlideProfile

/-!
# The move of a slide

A knot which has the two stretches of a slide in common with the knot of the band, and leaves the
pass beside the cap free, is carried by two moves in the band to one which runs along the chain:
first across to the edge on which the pass is, then from the pass into the cap. The second stretch
goes along a bridge curve at the same time.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.IsClearSegment`
* `Manifold3.SeifertIsotopy.Thin.IsSlideEnds`, `Manifold3.SeifertIsotopy.Thin.IsSlideRoom`
* `Manifold3.SeifertIsotopy.Thin.slideLine`, `Manifold3.SeifertIsotopy.Thin.IsSlideCurve`

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_isotopic_slideMove`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- The points of the segment from `L` to `z` inside the strip go in the band off the curve. -/
def IsClearSegment {β : Type*} (g : ℝ → β) (a : ℝ × ℝ → β) (L z : ℝ × ℝ) : Prop :=
  ∀ x ∈ segment ℝ L z, |x.1| < 1 → a x ∉ range g

/-- The left edge before `b` and the edge `x = e'` from `b` on. -/
def slideLine (lam e' μ' b u : ℝ) : ℝ × ℝ :=
  if u < b then (-1, lam * u) else (e', lam * u + μ')

/-- A curve along the first chart, across on the edge `x = 1`, back along the last chart and then
along the bridge curve. -/
structure IsSlideCurve (CA CB C' : ℝ × ℝ → ℝ × ℝ) (lam δ : ℝ) (y τ v y' τ' : ℝ → ℝ)
    (p q η u₁ u₂ u₃ u₄ p' q' η' : ℝ) (c : ℝ → ℝ × ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ c (Ioo (p - η) (q + η) ∪ Ioo (p' - η') (q' + η'))
  velocity : ∀ u ∈ Ioo (p - η) (q + η) ∪ Ioo (p' - η') (q' + η'), deriv c u ≠ 0
  first : ∀ u ∈ Ioo (p - η) (q + η), u ≤ u₂ → c u = CA (chainStep (y u), τ u)
  across : ∀ u ∈ Icc u₁ u₄, c u = (1, lam * v u - δ)
  second : ∀ u ∈ Ioo (p - η) (q + η), u₃ ≤ u → c u = CB (chainStep (-y u), τ u)
  high : ∀ u ∈ Ioo (p' - η') (q' + η'), c u = C' (y' u, τ' u)

variable {M : Type}

/-- The charts of a slide end on the knot: the outer ends by its parameters in `[a₁, b₁]` outside
`[A, B]`, the inner ends by the parameters `κA` and `κB`, in `[a₂, b₂]`, of the height. -/
structure IsSlideEnds (h : M → ℝ) (γ : ℝ → M) (lam δ t₀ ε : ℝ) (CA CL CB : ℝ × ℝ → ℝ × ℝ)
    (κA κB : ℝ → ℝ) (A B a₁ b₁ a₂ b₂ : ℝ) : Prop where
  first_start : ∀ u ∈ Icc a₁ A, CA (-1, h (γ u) - t₀) = (-1, lam * u)
  second_start : ∀ u ∈ Icc B b₁, CB (-1, h (γ u) - t₀) = (-1, lam * u)
  first_finish : ∀ σ, |σ| ≤ ε → CA (1, σ) = (1, lam * κA σ - δ) ∧ CL (-1, σ) = (-1, lam * κA σ)
  second_finish : ∀ σ, |σ| ≤ ε → CB (1, σ) = (1, lam * κB σ - δ) ∧ CL (1, σ) = (-1, lam * κB σ)
  mem : ∀ σ, |σ| ≤ ε → κA σ ∈ Icc a₂ b₂ ∧ κB σ ∈ Icc a₂ b₂
  lt : ∀ σ ∈ Ioo 0 ε, κA σ < κB σ

/-- The curve `γ₁` has the stretches `[a₁, b₁]` and `[a₃, b₃]` in common with the knot, leaves
`[a₂, b₂]` free and is clear of the segments from these stretches to the places they are moved
to. -/
structure IsSlideRoom (γ γ₁ : ℝ → M) (a : ℝ × ℝ → M) (lam δ ε ε' e' μ' : ℝ)
    (CA CL CB C' : ℝ × ℝ → ℝ × ℝ) (u₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : Prop where
  lower : u₀ < a₁
  order : b₁ < a₃
  upper : b₃ < u₀ + 1
  short : b₂ < a₂ + 1
  apart : ∀ v ∈ Icc a₂ b₂, ∀ u ∈ Icc a₁ b₁ ∪ Icc a₃ b₃, ∀ k : ℤ, v ≠ u + k
  edge : ∀ u, a (e', lam * u + μ') = γ u
  agree : ∀ u ∈ Icc a₁ b₁ ∪ Icc a₃ b₃, γ₁ u = γ u
  free : ∀ v ∈ Icc a₂ b₂, γ v ∉ range γ₁
  clear_first : ∀ u ∈ Icc a₁ b₁, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ σ, |σ| ≤ ε →
    IsClearSegment γ₁ a (-1, lam * u) (CA (y, σ))
  clear_second : ∀ u ∈ Icc a₁ b₁, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ σ, |σ| ≤ ε →
    IsClearSegment γ₁ a (-1, lam * u) (CB (y, σ))
  clear_across : ∀ u ∈ Icc a₁ b₁, ∀ v ∈ Icc a₂ b₂,
    IsClearSegment γ₁ a (-1, lam * u) (1, lam * v - δ)
  clear_cap : ∀ v ∈ Icc a₂ b₂, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ σ, |σ| ≤ ε →
    IsClearSegment γ₁ a (-1, lam * v) (CL (y, σ))
  clear_high : ∀ u ∈ Icc a₃ b₃, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ σ, |σ| ≤ ε' →
    IsClearSegment γ₁ a (e', lam * u + μ') (C' (y, σ))

namespace IsSlideProfile

variable {f κA κB y τ v : ℝ → ℝ} {A B ρ ε p q η m u₁ u₂ u₃ u₄ : ℝ}
  (P : IsSlideProfile f κA κB A B ρ ε y τ v p q η m u₁ u₂ u₃ u₄)
include P

/-- The position of a slide is between `-1` and `1`. -/
theorem y_mem (u : ℝ) : y u ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := P.order
  have hpq : p ≤ q := by linarith
  rcases le_or_gt u p with hu | hu
  · rw [P.y_left u hu]; norm_num
  rcases le_or_gt q u with hu' | hu'
  · rw [P.y_right u hu']; norm_num
  · exact ⟨(P.y_left p le_rfl).ge.trans
      (P.y_mono.monotoneOn (left_mem_Icc.2 hpq) ⟨hu.le, hu'.le⟩ hu.le),
      (P.y_mono.monotoneOn ⟨hu.le, hu'.le⟩ (right_mem_Icc.2 hpq) hu'.le).trans
        (P.y_right q le_rfl).le⟩

/-- The position of a slide rises on the whole line. -/
theorem monotone_y : Monotone y := by
  intro r s hrs
  rcases le_or_gt r p with hr | hr
  · rw [P.y_left r hr]
    exact (P.y_mem s).1
  rcases le_or_gt q s with hs | hs
  · rw [P.y_right s hs]
    exact (P.y_mem r).2
  · exact P.y_mono.monotoneOn ⟨hr.le, by linarith⟩ ⟨by linarith, hs.le⟩ hrs

/-- The interval of a slide is inside its widening. -/
theorem Icc_subset : Icc p q ⊆ Ioo (p - η) (q + η) :=
  Icc_subset_Ioo (by linarith [P.pos]) (by linarith [P.pos])

/-- The height of a slide is small. -/
theorem abs_height_le {u : ℝ} (hu : u ∈ Ioo (p - η) (q + η)) : |τ u| ≤ ε := by
  obtain ⟨h1, h2⟩ := P.small u hu
  exact abs_le.2 ⟨by linarith, h2.le⟩

/-- Inside the interval the position is between its ends. -/
theorem y_inside {u : ℝ} (hu : u ∈ Ioo p q) : y u ∈ Ioo (-1 : ℝ) 1 :=
  ⟨(P.y_left p le_rfl).ge.trans_lt (P.y_mono (left_mem_Icc.2 (hu.1.trans hu.2).le)
    (Ioo_subset_Icc_self hu) hu.1),
    (P.y_mono (Ioo_subset_Icc_self hu) (right_mem_Icc.2 (hu.1.trans hu.2).le) hu.2).trans_le
      (P.y_right q le_rfl).le⟩

/-- Before the first rest the position is on the first arc. -/
theorem y_first {u : ℝ} (hu : u ∈ Ioo p u₁) : y u ∈ Ioo (-1 : ℝ) (-1 / 2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := P.order
  exact ⟨(P.y_inside ⟨hu.1, by linarith [hu.2]⟩).1,
    (P.y_mono ⟨hu.1.le, by linarith [hu.2]⟩ ⟨h1.le, by linarith⟩ hu.2).trans_eq P.y_values.1⟩

/-- Between the rests the position is on the middle arc. -/
theorem y_middle {u : ℝ} (hu : u ∈ Ioo u₂ u₃) : y u ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := P.order
  exact ⟨P.y_values.2.1.symm.trans_lt (P.y_mono ⟨by linarith, by linarith⟩
    ⟨by linarith [hu.1], by linarith [hu.2]⟩ hu.1),
    (P.y_mono ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by linarith, by linarith⟩ hu.2).trans_eq
      P.y_values.2.2.2.1⟩

/-- After the second rest the position is on the last arc. -/
theorem y_second {u : ℝ} (hu : u ∈ Ioo u₄ q) : y u ∈ Ioo (1 / 2 : ℝ) 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := P.order
  exact ⟨P.y_values.2.2.2.2.symm.trans_lt
    (P.y_mono ⟨by linarith, h6.le⟩ ⟨by linarith [hu.1], hu.2.le⟩ hu.1),
    (P.y_inside ⟨by linarith [hu.1], hu.2⟩).2⟩

/-- The parameter of the knot rises. -/
theorem strictMonoOn_v : StrictMonoOn v (Icc u₁ u₄) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) P.v_smooth.continuous.continuousOn
    fun r hr => P.v_deriv r (interior_subset hr)

/-- The parameter of the knot is between those of the two corners. -/
theorem v_mem {a₂ b₂ : ℝ} (hκ : ∀ σ, |σ| ≤ ε → κA σ ∈ Icc a₂ b₂ ∧ κB σ ∈ Icc a₂ b₂) {u : ℝ}
    (hu : u ∈ Icc u₁ u₄) : v u ∈ Icc a₂ b₂ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := P.order
  have e1 := P.strictMonoOn_v.monotoneOn (left_mem_Icc.2 (by linarith)) hu hu.1
  have e2 := P.strictMonoOn_v.monotoneOn hu (right_mem_Icc.2 (by linarith)) hu.2
  rw [P.v_left u₁ (left_mem_Icc.2 h2.le)] at e1
  rw [P.v_right u₄ (right_mem_Icc.2 h5.le)] at e2
  exact ⟨(hκ _ (P.abs_height_le (P.Icc_subset ⟨h1.le, by linarith⟩))).1.1.trans e1,
    e2.trans (hκ _ (P.abs_height_le (P.Icc_subset ⟨by linarith, h6.le⟩))).2.2⟩

end IsSlideProfile

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- A regular curve moved by a diffeomorphism is regular. -/
theorem curveVelocity_diffeomorph_comp_ne_zero {g : ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ g)
    {s : ℝ} (hs : curveVelocity g s ≠ 0) (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) :
    curveVelocity (f ∘ g) s ≠ 0 := fun h0 => by
  refine hs ((f.mfderivToContinuousLinearEquiv (by simp) (g s)).injective
    (Eq.trans ?_ (map_zero _).symm))
  have hc := mfderiv_comp s (f.mdifferentiable (by simp) (g s))
    (hg.mdifferentiableAt (x := s) (by simp))
  exact ((congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) hc).symm).trans h0

section Slide

variable {h : M → ℝ} {γ γ₁ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M}
  {δ t₀ t₁ ε ε' e' μ' : ℝ} {wA wl wB wh : ℝ → ℝ × ℝ} {CA CL CB C' : ℝ × ℝ → ℝ × ℝ}
  {κA κB : ℝ → ℝ} {A₁ B₁ u₀ a₁ b₁ a₂ b₂ a₃ b₃ ρ : ℝ} {y τ v y' τ' : ℝ → ℝ}
  {p q η m u₁ u₂ u₃ u₄ p' q' η' : ℝ} {c : ℝ → ℝ × ℝ}
  (B : IsBandMap γ α a) (hseam : ∀ θ : ℝ, a (1, θ) = a (-1, θ + δ))
  (Cs : IsSlideCharts h a t₀ wA wl wB CA CL CB ε)
  (E : IsSlideEnds h γ (α : ℝ)⁻¹ δ t₀ ε CA CL CB κA κB A₁ B₁ a₁ b₁ a₂ b₂)
  (R : IsSlideRoom γ γ₁ a (α : ℝ)⁻¹ δ ε ε' e' μ' CA CL CB C' u₀ a₁ b₁ a₂ b₂ a₃ b₃)
  (P : IsSlideProfile (fun u => h (γ u) - t₀) κA κB A₁ B₁ ρ ε y τ v p q η m u₁ u₂ u₃ u₄)
  (K : IsBridgeCurve (fun z => -(h ∘ a) z) (-t₁) e' (α : ℝ)⁻¹ μ' wh C' ε' y' τ' p' q' η')
  (hI : a₁ ≤ p - η ∧ q + η ≤ b₁) (hI' : a₃ ≤ p' - η' ∧ q' + η' ≤ b₃)

omit [IsManifold (𝓡 3) ∞ M] in
include B hseam in
/-- The two edges beside the seam over a parameter of the knot. -/
theorem slide_edges (x : ℝ) :
    a (1, (α : ℝ)⁻¹ * x - δ) = γ x ∧ a (-1, (α : ℝ)⁻¹ * x) = γ x := by
  have hα : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := B.two_le; omega)
  have h1 : a (-1, (α : ℝ)⁻¹ * x) = γ x := by
    rw [B.left_edge, ← mul_assoc, mul_inv_cancel₀ hα, one_mul]
  exact ⟨by rw [hseam, sub_add_cancel, h1], h1⟩

omit [IsManifold (𝓡 3) ∞ M] in
include B Cs E P K hI hI' R in
/-- **The curve of a slide exists.** -/
theorem exists_isSlideCurve :
    ∃ c, IsSlideCurve CA CB C' (α : ℝ)⁻¹ δ y τ v y' τ' p q η u₁ u₂ u₃ u₄ p' q' η' c := by
  classical
  obtain ⟨hpu, hu12, hu2m, hmu3, hu34, hu4q⟩ := P.order
  obtain ⟨hy1, hy2, -, hy3, hy4⟩ := P.y_values
  have hpA := P.start_mem.2
  have hBq := P.finish_mem.1
  have hη := P.pos
  have hη' := K.pos
  have hp'q' := K.lt
  have hb := R.order
  set lam := (α : ℝ)⁻¹
  have hlam0 : 0 < lam := inv_pos.2 (Nat.cast_pos.2 (by have := B.two_le; omega))
  have hmono := P.monotone_y
  set Ac : ℝ → ℝ × ℝ := fun u => CA (chainStep (y u), τ u)
  set Bc : ℝ → ℝ × ℝ := fun u => CB (chainStep (-y u), τ u)
  set Hc : ℝ → ℝ × ℝ := fun u => C' (y' u, τ' u)
  set Mr : ℝ → ℝ × ℝ := fun u => (1, lam * v u - δ)
  set c : ℝ → ℝ × ℝ := fun u =>
    if u < (u₁ + u₂) / 2 then Ac u else if u < (u₃ + u₄) / 2 then Mr u
    else if u < b₁ then Bc u else Hc u
  have hAline : ∀ u ∈ Ioo (p - η) (q + η), u ≤ p → Ac u = (-1, lam * u) := fun u hu hup => by
    simp only [Ac, P.y_left u hup, chainStep_neg_one]
    rw [P.outer u fun h' => by linarith [h'.1]]
    exact E.first_start u ⟨by linarith [hu.1], by linarith⟩
  have hBline : ∀ u ∈ Ioo (p - η) (q + η), q ≤ u → Bc u = (-1, lam * u) := fun u hu hqu => by
    simp only [Bc, P.y_right u hqu, chainStep_neg_one]
    rw [P.outer u fun h' => by linarith [h'.2]]
    exact E.second_start u ⟨by linarith, by linarith [hu.2]⟩
  have hAM : ∀ u ∈ Icc u₁ u₂, Ac u = Mr u := fun u hu => by
    have hyu : -1 / 2 ≤ y u := hy1 ▸ hmono hu.1
    simp only [Ac, Mr, chainStep_of_ge hyu, P.v_left u hu]
    exact (E.first_finish _
      (P.abs_height_le (P.Icc_subset ⟨by linarith [hu.1], by linarith [hu.2]⟩))).1
  have hBM : ∀ u ∈ Icc u₃ u₄, Bc u = Mr u := fun u hu => by
    have hyu : y u ≤ 1 / 2 := hy4 ▸ hmono hu.2
    simp only [Bc, Mr, chainStep_of_ge (show -1 / 2 ≤ -y u by linarith), P.v_right u hu]
    exact (E.second_finish _
      (P.abs_height_le (P.Icc_subset ⟨by linarith [hu.1], by linarith [hu.2]⟩))).1
  have hcA : ∀ u ≤ u₂, c u = Ac u := fun u hu => by
    by_cases h1 : u < (u₁ + u₂) / 2
    · exact if_pos h1
    · simp only [c, if_neg h1, if_pos (show u < (u₃ + u₄) / 2 by linarith)]
      exact (hAM u ⟨by linarith [not_lt.1 h1], hu⟩).symm
  have hcM : ∀ u ∈ Icc u₁ u₄, c u = Mr u := fun u hu => by
    by_cases h1 : u < (u₁ + u₂) / 2
    · simp only [c, if_pos h1]
      exact hAM u ⟨hu.1, by linarith⟩
    by_cases h2 : u < (u₃ + u₄) / 2
    · simp only [c, if_neg h1, if_pos h2]
    · simp only [c, if_neg h1, if_neg h2, if_pos (show u < b₁ by linarith [hu.2, hI.2])]
      exact hBM u ⟨by linarith [not_lt.1 h2], hu.2⟩
  have hcB : ∀ u, u₃ ≤ u → u < b₁ → c u = Bc u := fun u hu hu' => by
    have h1 : ¬u < (u₁ + u₂) / 2 := by linarith
    by_cases h2 : u < (u₃ + u₄) / 2
    · simp only [c, if_neg h1, if_pos h2]
      exact (hBM u ⟨hu, by linarith⟩).symm
    · simp only [c, if_neg h1, if_neg h2, if_pos hu']
  have hcH : ∀ u, b₁ ≤ u → c u = Hc u := fun u hu => by
    simp only [c, if_neg (show ¬u < (u₁ + u₂) / 2 by linarith [hI.2]),
      if_neg (show ¬u < (u₃ + u₄) / 2 by linarith [hI.2]), if_neg (not_lt.2 hu)]
  have hAs : ContDiff ℝ ∞ Ac :=
    Cs.first.smooth.comp ((contDiff_chainStep.comp P.y_smooth).prodMk P.τ_smooth)
  have hBs : ContDiff ℝ ∞ Bc :=
    Cs.second.smooth.comp ((contDiff_chainStep.comp P.y_smooth.neg).prodMk P.τ_smooth)
  have hMrs : ContDiff ℝ ∞ Mr :=
    contDiff_const.prodMk ((contDiff_const.mul P.v_smooth).sub contDiff_const)
  have hvel : ∀ {C : ℝ × ℝ → ℝ × ℝ} {Y : ℝ → ℝ} {d : ℝ} {u : ℝ}, IsArcChart (h ∘ a) t₀ C ε →
      HasDerivAt Y d u → Y u ∈ Icc (-1 : ℝ) 1 → u ∈ Ioo (p - η) (q + η) → deriv τ u ≠ 0 →
      deriv (fun r => C (Y r, τ r)) u ≠ 0 := fun {C Y d u} hC hY hYu hu hd h0 => by
    have hk := (hC.smooth.differentiable (by simp) (Y u, τ u)).hasFDerivAt.comp_hasDerivAt u
      (hY.prodMk (P.τ_smooth.differentiable (by simp) u).hasDerivAt)
    rw [show deriv (fun r => C (Y r, τ r)) u = _ from hk.deriv] at h0
    exact hd (congrArg Prod.snd (hC.immersed _ hYu _ (P.abs_height_le hu)
      (h0.trans (map_zero _).symm)))
  have hline : ∀ {g : ℝ → ℝ × ℝ} {u : ℝ}, g =ᶠ[𝓝 u] (fun r => (-1, lam * r)) →
      deriv g u ≠ 0 := fun {g u} hg h0 => by
    rw [hg.deriv_eq, ((hasDerivAt_const u (-1 : ℝ)).prodMk
      ((hasDerivAt_id' u).const_mul lam)).deriv] at h0
    exact hlam0.ne' (by simpa using (Prod.ext_iff.1 h0).2)
  have hloc : ∀ u ∈ Ioo (p - η) (q + η) ∪ Ioo (p' - η') (q' + η'),
      ∃ g : ℝ → ℝ × ℝ, ContDiff ℝ ∞ g ∧ c =ᶠ[𝓝 u] g ∧ deriv g u ≠ 0 := by
    rintro u (hu | hu)
    swap
    · exact ⟨Hc, K.smooth, eventually_of_mem
        (Ioi_mem_nhds (show b₁ < u by linarith [hu.1, hI'.1])) fun r hr => hcH r (le_of_lt hr),
        K.velocity hlam0.ne' hu⟩
    have hub : u < b₁ := by linarith [hu.2, hI.2]
    rcases lt_or_ge u u₂ with h1 | h1
    · refine ⟨Ac, hAs, eventually_of_mem (Iio_mem_nhds h1) fun r hr => hcA r (le_of_lt hr), ?_⟩
      rcases lt_or_ge u p with h2 | h2
      · exact hline (eventually_of_mem (Ioo_mem_nhds hu.1 h2) fun r hr =>
          hAline r ⟨hr.1, by linarith [hr.2, hu.2]⟩ hr.2.le)
      · exact hvel Cs.first
          ((contDiff_chainStep.comp P.y_smooth).differentiable (by simp) u).hasDerivAt
          (chainStep_mem (P.y_mem u).1) hu (P.falls u ⟨h2, by linarith⟩).ne
    rcases le_or_gt u u₃ with h2 | h2
    · refine ⟨Mr, hMrs, eventually_of_mem (Ioo_mem_nhds (hu12.trans_le h1) (h2.trans_lt hu34))
        fun r hr => hcM r (Ioo_subset_Icc_self hr), fun h0 => ?_⟩
      rw [show deriv Mr u = _ from ((hasDerivAt_const u (1 : ℝ)).prodMk
        (((P.v_smooth.differentiable (by simp) u).hasDerivAt.const_mul lam).sub_const δ)).deriv]
        at h0
      exact (mul_pos hlam0 (P.v_deriv u ⟨by linarith, by linarith⟩)).ne' (Prod.ext_iff.1 h0).2
    · refine ⟨Bc, hBs, eventually_of_mem (Ioo_mem_nhds h2 hub)
        fun r hr => hcB r hr.1.le hr.2, ?_⟩
      rcases lt_or_ge q u with h3 | h3
      · exact hline (eventually_of_mem (Ioo_mem_nhds h3 hu.2) fun r hr =>
          hBline r ⟨by linarith [hr.1], hr.2⟩ hr.1.le)
      · exact hvel Cs.second
          ((contDiff_chainStep.comp P.y_smooth.neg).differentiable (by simp) u).hasDerivAt
          (chainStep_mem (neg_le_neg (P.y_mem u).2)) hu (P.rises u ⟨by linarith, h3⟩).ne'
  refine ⟨c, fun u hu => ?_, fun u hu => ?_, fun u _ hu => hcA u hu, hcM,
    fun u hu hu' => hcB u hu' (by linarith [hu.2, hI.2]),
    fun u hu => hcH u (by linarith [hu.1, hI'.1])⟩
  · obtain ⟨g, hg, he, -⟩ := hloc u hu
    exact (hg.contDiffAt.congr_of_eventuallyEq he).contDiffWithinAt
  · obtain ⟨g, -, he, hd⟩ := hloc u hu
    rwa [he.deriv_eq]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
include Cs E P K hI hI' R in
/-- A point of the curve of a slide is inside the band, or on the knot at its own parameter, or
on the right edge at the parameter of the pass. -/
theorem IsSlideCurve.classify
    (hc : IsSlideCurve CA CB C' (α : ℝ)⁻¹ δ y τ v y' τ' p q η u₁ u₂ u₃ u₄ p' q' η' c) {u : ℝ}
    (hu : u ∈ Ioo (p - η) (q + η) ∪ Ioo (p' - η') (q' + η')) :
    (u ∈ Ioo p u₁ ∪ Ioo u₄ q ∪ Ioo p' q' ∧ |(c u).1| < 1) ∨
      (u ∉ Ioo p q ∪ Ioo p' q' ∧ c u = slideLine (α : ℝ)⁻¹ e' μ' b₁ u) ∨
      (u ∈ Icc u₁ u₄ ∧ c u = (1, (α : ℝ)⁻¹ * v u - δ)) := by
  obtain ⟨hpu, hu12, hu2m, hmu3, hu34, hu4q⟩ := P.order
  have hpA := P.start_mem.2
  have hBq := P.finish_mem.1
  have hb := R.order
  have hη := P.pos
  have hη' := K.pos
  have hp'q' := K.lt
  rcases hu with hu | hu
  · have hub : u < b₁ := by linarith [hu.2, hI.2]
    have hu' : u ∉ Ioo p' q' := fun h' => by linarith [h'.1, hI'.1]
    rcases le_or_gt u p with h1 | h1
    · refine Or.inr (Or.inl ⟨fun h' => h'.elim (fun h' => by linarith [h'.1]) hu', ?_⟩)
      rw [hc.first u hu (by linarith), slideLine, if_pos hub, P.y_left u h1, chainStep_neg_one,
        P.outer u fun h' => by linarith [h'.1]]
      exact E.first_start u ⟨by linarith [hu.1], by linarith⟩
    rcases le_or_gt q u with h2 | h2
    · refine Or.inr (Or.inl ⟨fun h' => h'.elim (fun h' => by linarith [h'.2]) hu', ?_⟩)
      rw [hc.second u hu (by linarith), slideLine, if_pos hub, P.y_right u h2, chainStep_neg_one,
        P.outer u fun h' => by linarith [h'.2]]
      exact E.second_start u ⟨by linarith, by linarith [hu.2]⟩
    rcases lt_or_ge u u₁ with h3 | h3
    · refine Or.inl ⟨Or.inl (Or.inl ⟨h1, h3⟩), ?_⟩
      rw [hc.first u hu (by linarith)]
      exact Cs.first.inside _ (chainStep_mem_Ioo (P.y_first ⟨h1, h3⟩)) _
    rcases lt_or_ge u₄ u with h4 | h4
    · refine Or.inl ⟨Or.inl (Or.inr ⟨h4, h2⟩), ?_⟩
      rw [hc.second u hu (by linarith)]
      have := P.y_second ⟨h4, h2⟩
      exact Cs.second.inside _
        (chainStep_mem_Ioo ⟨by linarith [this.2], by linarith [this.1]⟩) _
    · exact Or.inr (Or.inr ⟨⟨h3, h4⟩, hc.across u ⟨h3, h4⟩⟩)
  · have hub : ¬u < b₁ := by linarith [hu.1, hI'.1]
    by_cases h1 : u ∈ Ioo p' q'
    · refine Or.inl ⟨Or.inr h1, ?_⟩
      rw [hc.high u hu]
      exact K.inside h1
    · refine Or.inr (Or.inl ⟨fun h' => h'.elim (fun h' => by linarith [h'.2, hI.2]) h1, ?_⟩)
      rw [hc.high u hu, slideLine, if_neg hub]
      exact K.edge u hu h1

omit [IsManifold (𝓡 3) ∞ M] in
include B hseam R in
/-- The line of a slide is over the knot. -/
theorem apply_slideLine (u : ℝ) : a (slideLine (α : ℝ)⁻¹ e' μ' b₁ u) = γ u := by
  rw [slideLine]
  split_ifs
  exacts [(slide_edges B hseam u).2, R.edge u]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
include K hI hI' R in
/-- The line of a slide is on the edges. -/
theorem abs_fst_slideLine {u : ℝ}
    (hu : u ∈ Ioo (p - η) (q + η) ∪ Ioo (p' - η') (q' + η')) :
    |(slideLine (α : ℝ)⁻¹ e' μ' b₁ u).1| = 1 := by
  have hη' := K.pos
  rcases hu with hu | hu
  · simp [slideLine, show u < b₁ by linarith [hu.2, hI.2]]
  · simp only [slideLine, if_neg (show ¬u < b₁ by linarith [hu.1, hI'.1, R.order])]
    have := K.edge (p' - η' / 2) ⟨by linarith, by linarith [K.lt]⟩ fun h' => by linarith [h'.1]
    have h1 := K.chart.start
    rw [K.y_left _ (by linarith)] at this
    rw [← K.chart.fst_end _ (τ' (p' - η' / 2)) (Or.inl rfl), this] at h1
    exact h1

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
include E P K hI hI' R in
/-- The segments to the curve of a slide are clear. -/
theorem IsSlideCurve.clear
    (hc : IsSlideCurve CA CB C' (α : ℝ)⁻¹ δ y τ v y' τ' p q η u₁ u₂ u₃ u₄ p' q' η' c) {u : ℝ}
    (hu : u ∈ Ioo (p - η) (q + η) ∪ Ioo (p' - η') (q' + η')) :
    IsClearSegment γ₁ a (slideLine (α : ℝ)⁻¹ e' μ' b₁ u) (c u) := by
  obtain ⟨hpu, hu12, hu2m, hmu3, hu34, hu4q⟩ := P.order
  rcases hu with hu | hu
  · rw [slideLine, if_pos (show u < b₁ by linarith [hu.2, hI.2])]
    have hJ : u ∈ Icc a₁ b₁ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rcases le_or_gt u u₂ with h1 | h1
    · rw [hc.first u hu h1]
      exact R.clear_first u hJ _ (chainStep_mem (P.y_mem u).1) _ (P.abs_height_le hu)
    rcases le_or_gt u₃ u with h2 | h2
    · rw [hc.second u hu h2]
      exact R.clear_second u hJ _ (chainStep_mem (neg_le_neg (P.y_mem u).2)) _
        (P.abs_height_le hu)
    · have h3 : u ∈ Icc u₁ u₄ := ⟨by linarith, by linarith⟩
      rw [hc.across u h3]
      exact R.clear_across u hJ _ (P.v_mem E.mem h3)
  · rw [slideLine, if_neg (show ¬u < b₁ by linarith [hu.1, hI'.1, R.order]), hc.high u hu]
    exact R.clear_high u ⟨by linarith [hu.1], by linarith [hu.2]⟩ _ (K.y_mem u) _ (K.bound u hu)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
include Cs P in
/-- Outside the middle arc the curve of a slide is on the chain. -/
theorem IsSlideCurve.chain_eq {lam : ℝ}
    (hc : IsSlideCurve CA CB C' lam δ y τ v y' τ' p q η u₁ u₂ u₃ u₄ p' q' η' c)
    {u : ℝ} (hu : u ∈ Ioo (p - η) (q + η)) (hu' : u ∉ Ioo u₂ u₃) :
    slideChain a CA CL CB (y u, τ u) = a (c u) := by
  rcases le_or_gt u u₂ with h1 | h1
  · rw [hc.first u hu h1,
      Cs.slideChain_first (P.abs_height_le hu) (P.y_values.2.1 ▸ P.monotone_y h1)]
  · have h2 : u₃ ≤ u := not_lt.1 fun h' => hu' ⟨h1, h'⟩
    rw [hc.second u hu h2,
      Cs.slideChain_second (P.abs_height_le hu) (P.y_values.2.2.2.1 ▸ P.monotone_y h2)]

omit [IsManifold (𝓡 3) ∞ M] in
include B hseam Cs E R P in
/-- The chain at the heights of a slide repeats a point in the rests only. -/
theorem slideChain_profile_inj {u r : ℝ} (hu : u ∈ Ioo p q) (hr : r ∈ Ioo p q)
    (hu₁ : u ∉ Icc u₁ u₂) (hu₂ : u ∉ Icc u₃ u₄)
    (he : slideChain a CA CL CB (y u, τ u) = slideChain a CA CL CB (y r, τ r)) : u = r := by
  obtain ⟨hpu, hu12, hu2m, hmu3, hu34, hu4q⟩ := P.order
  have huO := P.Icc_subset (Ioo_subset_Icc_self hu)
  have hrO := P.Icc_subset (Ioo_subset_Icc_self hr)
  have hτe : τ u = τ r := by
    have := congrArg h he
    rw [Cs.height_slideChain (P.abs_height_le huO) (P.y_mem u),
      Cs.height_slideChain (P.abs_height_le hrO) (P.y_mem r)] at this
    linarith
  have hrests : a (CL (-1, τ u)) ≠ a (CL (1, τ u)) := fun hee => by
    have hσ := P.small u huO
    have hσ' := P.abs_height_le huO
    rw [(E.first_finish _ hσ').2, (E.second_finish _ hσ').2, (slide_edges B hseam _).2,
      (slide_edges B hseam _).2] at hee
    obtain ⟨k, hk⟩ := B.knot_injective _ _ hee
    obtain ⟨h1, h2⟩ := E.mem _ hσ'
    exact (E.lt _ hσ).ne (eq_of_eq_add_int hk (by linarith [h1.1, h2.2, R.short])
      (by linarith [h1.2, h2.1, R.short]))
  rw [← hτe] at he
  rcases Cs.slideChain_eq_or_rest_of_mem_Ioo B (P.abs_height_le huO) hrests (P.y_inside hu)
    (P.y_inside hr) he with h1 | ⟨h1, -⟩ | ⟨h1, -⟩
  · exact P.y_mono.injOn (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hr) h1
  · refine absurd ⟨?_, ?_⟩ hu₁
    · exact not_lt.1 fun h' => absurd (P.y_first ⟨hu.1, h'⟩).2 (not_lt.2 h1.1)
    · refine not_lt.1 fun h' => absurd h1.2 (not_le.2 ?_)
      exact P.y_values.2.1.symm.trans_lt
        (P.y_mono ⟨by linarith, by linarith⟩ (Ioo_subset_Icc_self hu) h')
  · refine absurd ⟨?_, ?_⟩ hu₂
    · refine not_lt.1 fun h' => absurd h1.1 (not_le.2 ?_)
      exact (P.y_mono (Ioo_subset_Icc_self hu) ⟨by linarith, by linarith⟩ h').trans_eq
        P.y_values.2.2.2.1
    · exact not_lt.1 fun h' => absurd (P.y_second ⟨h', hu.2⟩).1 (not_lt.2 h1.2)

omit [IsManifold (𝓡 3) ∞ M] in
include B hseam E R P K hI hI' in
/-- **An edge point of a slide is given by its parameter on the knot.** -/
theorem slide_edge_injective {Φ : ℝ → ℝ × ℝ} (hΦ : ∀ x ∈ Icc u₁ u₄, a (Φ x) = γ (v x))
    {z w : ℝ × ℝ}
    (hz : (∃ x ∈ Ioo (p - η) (q + η) ∪ Ioo (p' - η') (q' + η'),
        z = slideLine (α : ℝ)⁻¹ e' μ' b₁ x) ∨ ∃ x ∈ Icc u₁ u₄, z = Φ x)
    (hw : (∃ x ∈ Ioo (p - η) (q + η) ∪ Ioo (p' - η') (q' + η'),
        w = slideLine (α : ℝ)⁻¹ e' μ' b₁ x) ∨ ∃ x ∈ Icc u₁ u₄, w = Φ x)
    (he : a z = a w) : ∃ k : ℤ, w = z + (0, (k : ℝ)) := by
  obtain ⟨hpu, hu12, hu2m, hmu3, hu34, hu4q⟩ := P.order
  have hη := P.pos
  have hη' := K.pos
  have hp'q' := K.lt
  refine ⟨0, ?_⟩
  rw [Int.cast_zero, Prod.mk_zero_zero, add_zero]
  have hJ : ∀ {x}, x ∈ Ioo (p - η) (q + η) ∪ Ioo (p' - η') (q' + η') →
      x ∈ Icc a₁ b₁ ∪ Icc a₃ b₃ := fun {x} hx =>
    hx.imp (fun h' => ⟨by linarith [h'.1], by linarith [h'.2]⟩)
      fun h' => ⟨by linarith [h'.1], by linarith [h'.2]⟩
  have hwin : ∀ {x}, x ∈ Ioo (p - η) (q + η) ∪ Ioo (p' - η') (q' + η') →
      x ∈ Ioo u₀ (u₀ + 1) := fun {x} hx => by
    have := R.lower
    have := R.upper
    have := R.order
    rcases hx with hx | hx <;> constructor <;> linarith [hx.1, hx.2]
  rcases hz with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> rcases hw with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · rw [apply_slideLine B hseam R, apply_slideLine B hseam R] at he
    obtain ⟨k, hk⟩ := B.knot_injective _ _ he
    have h1 := hwin hx
    have h2 := hwin hr
    rw [eq_of_eq_add_int hk (by linarith [h1.1, h2.2]) (by linarith [h1.2, h2.1])]
  · rw [apply_slideLine B hseam R, hΦ r hr] at he
    obtain ⟨k, hk⟩ := B.knot_injective _ _ he
    exact absurd hk (R.apart _ (P.v_mem E.mem hr) x (hJ hx) k)
  · rw [hΦ x hx, apply_slideLine B hseam R] at he
    obtain ⟨k, hk⟩ := B.knot_injective _ _ he.symm
    exact absurd hk (R.apart _ (P.v_mem E.mem hx) r (hJ hr) k)
  · rw [hΦ x hx, hΦ r hr] at he
    obtain ⟨k, hk⟩ := B.knot_injective _ _ he
    have h1 := P.v_mem E.mem hx
    have h2 := P.v_mem E.mem hr
    rw [P.strictMonoOn_v.injOn hx hr (eq_of_eq_add_int hk (by linarith [h1.1, h2.2, R.short])
      (by linarith [h1.2, h2.1, R.short]))]

omit [IsManifold (𝓡 3) ∞ M] in
/-- A point short of the end of a segment to a point inside the strip is inside. -/
theorem abs_fst_movePoint_lt {L c : ℝ → ℝ × ℝ} {s u : ℝ} (hL : |(L u).1| ≤ 1)
    (hs : s ∈ Ioc (0 : ℝ) 1) (hc : |(c u).1| < 1) : |(movePoint L c s u).1| < 1 := by
  simp only [movePoint, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
  rw [abs_lt] at hc ⊢
  rw [abs_le] at hL
  constructor <;>
    nlinarith [hs.1, hs.2, mul_pos hs.1 (sub_pos.2 hc.1), mul_pos hs.1 (sub_pos.2 hc.2)]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The moved points are on the segments. -/
theorem movePoint_mem_segment (L c : ℝ → ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    movePoint L c s u ∈ segment ℝ (L u) (c u) := by
  rw [segment_eq_image']
  exact ⟨s, hs, rfl⟩

variable [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) 1 M]
  (hb' : ∀ u ∈ Icc p' q', τ' u ≤ ρ) (hgap : t₀ + 2 * ρ < t₁)

include B hseam Cs E R P K hI hI' hb' hgap in
/-- **The move across.** -/
theorem exists_isotopic_slideAcross (o : Manifold.Orientation (𝓡 3) M)
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ₁) (hper₁ : Periodic γ₁ 1)
    (hinj₁ : ∀ s r, γ₁ s = γ₁ r → ∃ k : ℤ, r = s + k) (himm₁ : ∀ s, curveVelocity γ₁ s ≠ 0)
    (hc : IsSlideCurve CA CB C' (α : ℝ)⁻¹ δ y τ v y' τ' p q η u₁ u₂ u₃ u₄ p' q' η' c) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      (∀ u ∈ Ioo (p - η) (q + η) ∪ Ioo (p' - η') (q' + η'), f (γ₁ u) = a (c u)) ∧
      ∀ u ∈ Ico u₀ (u₀ + 1), u ∉ Ioo (p - η) (q + η) ∪ Ioo (p' - η') (q' + η') →
        f (γ₁ u) = γ₁ u := by
  classical
  obtain ⟨hpu, hu12, hu2m, hmu3, hu34, hu4q⟩ := P.order
  have hη := P.pos
  have hη' := K.pos
  have hp'q' := K.lt
  have hord := R.order
  set L := slideLine (α : ℝ)⁻¹ e' μ' b₁ with hL
  set O₀ := Ioo (p - η) (q + η) with hO₀
  set O₁ := Ioo (p' - η') (q' + η') with hO₁
  have hI₁ : Icc p' q' ⊆ O₁ := Icc_subset_Ioo (by linarith) (by linarith)
  have hclosure : closure (Ioo p q ∪ Ioo p' q') ⊆ Icc p q ∪ Icc p' q' := closure_minimal
    (union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self)
    (isClosed_Icc.union isClosed_Icc)
  have hLf : ∀ u ∈ O₀ ∪ O₁, |(L u).1| = 1 := fun u hu => abs_fst_slideLine R K hI hI' hu
  have hcl : ∀ u ∈ O₀ ∪ O₁, _ := fun u hu => hc.classify Cs E R P K hI hI' hu
  have hwin : O₀ ∪ O₁ ⊆ Ioo u₀ (u₀ + 1) := by
    rintro u (hu | hu) <;> constructor <;>
      linarith [hu.1, hu.2, R.lower, R.upper, hI.1, hI.2, hI'.1, hI'.2]
  refine B.exists_isotopic_bandMove o hγ₁ hper₁ hinj₁ himm₁ (u₀ := u₀) (N := Ioo p q ∪ Ioo p' q')
    (isOpen_Ioo.union isOpen_Ioo)
    ((isCompact_Icc.union isCompact_Icc).of_isClosed_subset isClosed_closure hclosure)
    (hclosure.trans (union_subset_union P.Icc_subset hI₁)) hwin (L := L) (c := c) ?_ hc.smooth
    (fun u hu => ?_) (fun u hu hu' => ?_) (fun u hu => (hLf u hu).le) (fun u hu => ?_) ?_ ?_ ?_
    hc.velocity
  · intro u hu
    refine ContDiffAt.contDiffWithinAt ?_
    rcases hu with hu | hu
    · exact ((contDiff_const (c := (-1 : ℝ))).prodMk (contDiff_const.mul contDiff_id)
        ).contDiffAt.congr_of_eventuallyEq (eventually_of_mem
          (Iio_mem_nhds (show u < b₁ by linarith [hu.2, hI.2])) fun r hr => if_pos hr)
    · exact ((contDiff_const (c := e')).prodMk ((contDiff_const.mul contDiff_id).add
        contDiff_const)).contDiffAt.congr_of_eventuallyEq (eventually_of_mem
          (Ioi_mem_nhds (show b₁ < u by linarith [hu.1, hI'.1]))
          fun r hr => if_neg (not_lt.2 (le_of_lt hr)))
  · rw [hL, apply_slideLine B hseam R u]
    refine (R.agree u (hu.imp ?_ ?_)).symm <;> intro h' <;>
      exact ⟨by linarith [h'.1, hI.1, hI'.1], by linarith [h'.2, hI.2, hI'.2]⟩
  · rcases hcl u hu with ⟨hZ, -⟩ | ⟨-, he⟩ | ⟨h1, -⟩
    · refine absurd ?_ hu'
      rcases hZ with (h' | h') | h'
      exacts [Or.inl ⟨h'.1, by linarith [h'.2]⟩, Or.inl ⟨by linarith [h'.1], h'.2⟩, Or.inr h']
    · exact he
    · exact absurd (Or.inl ⟨by linarith [h1.1], by linarith [h1.2]⟩) hu'
  · rcases hcl u hu with ⟨-, h1⟩ | ⟨-, he⟩ | ⟨-, he⟩
    · exact h1.le
    · exact he ▸ (hLf u hu).le
    · simp [he]
  · rintro z hz w hw hz1 hw1 he
    have hclass : ∀ z ∈ image2 (movePoint L c) (Icc 0 1) (O₀ ∪ O₁), |z.1| = 1 →
        (∃ x ∈ O₀ ∪ O₁, z = L x) ∨ ∃ x ∈ Icc u₁ u₄, z = (1, (α : ℝ)⁻¹ * v x - δ) := by
      rintro _ ⟨s, hs, x, hx, rfl⟩ h1
      rcases hs.1.eq_or_lt with rfl | hs0
      · exact Or.inl ⟨x, hx, by simp [movePoint]⟩
      rcases hcl x hx with ⟨-, hin⟩ | ⟨-, hcx⟩ | ⟨hx', hcx⟩
      · exact absurd h1 (abs_fst_movePoint_lt (hLf x hx).le ⟨hs0, hs.2⟩ hin).ne
      · exact Or.inl ⟨x, hx, by simp [movePoint, hcx, hL]⟩
      rcases hs.2.eq_or_lt with rfl | hs1
      · exact Or.inr ⟨x, hx', by simp [movePoint, hcx]⟩
      · exfalso
        simp only [movePoint, hcx, hL, slideLine,
          if_pos (show x < b₁ by linarith [hx'.2, hI.2]), Prod.fst_add, Prod.smul_fst,
          Prod.fst_sub, smul_eq_mul] at h1
        rcases (abs_eq zero_le_one).1 h1 with h' | h' <;> linarith
    exact slide_edge_injective B hseam E R P K hI hI'
      (fun x _ => (slide_edges B hseam (v x)).1) (hclass z hz hz1) (hclass w hw hw1) he
  · intro s hs u hu r _ _ he
    have huO : u ∈ O₀ ∪ O₁ :=
      union_subset_union (Ioo_subset_Icc_self.trans P.Icc_subset)
        (Ioo_subset_Icc_self.trans hI₁) hu
    have hclr := hc.clear E R P K hI hI' huO
    rcases hcl u huO with ⟨-, hin⟩ | ⟨h', -⟩ | ⟨hu', hcu⟩
    · exact hclr _ (movePoint_mem_segment _ _ (Ioc_subset_Icc_self hs) u)
        (abs_fst_movePoint_lt (hLf u huO).le hs hin) ⟨r, he.symm⟩
    · exact h' hu
    rcases hs.2.eq_or_lt with rfl | hs1
    · rw [show movePoint L c 1 u = c u by simp [movePoint], hcu] at he
      exact R.free _ (P.v_mem E.mem hu') ⟨r, he.symm.trans (slide_edges B hseam (v u)).1⟩
    · refine hclr _ (movePoint_mem_segment _ _ (Ioc_subset_Icc_self hs) u) ?_ ⟨r, he.symm⟩
      simp only [movePoint, hcu, slideLine,
        if_pos (show u < b₁ by linarith [hu'.2, hI.2]), Prod.fst_add, Prod.smul_fst, Prod.fst_sub,
        smul_eq_mul, abs_lt]
      constructor <;> linarith [hs.1]
  · intro u hu r hr k he
    have hper : ∀ z : ℝ × ℝ, a (z + (0, (k : ℝ))) = a z := fun z => by
      simpa using B.period.zsmul k z
    have heq : a (c u) = a (c r) := (congrArg a he).trans (hper _)
    have hfst : (c u).1 = (c r).1 := by simpa using congrArg Prod.fst he
    have hside : ∀ x ∈ Ioo p q ∪ Ioo p' q',
        (x ∈ Ioo p q ∧ x ∉ Icc u₁ u₄ ∧ |(c x).1| < 1) ∨
        (x ∈ Ioo p' q' ∧ |(c x).1| < 1) ∨ (x ∈ Icc u₁ u₄ ∧ (c x).1 = 1) := by
      intro x hx
      have hxO : x ∈ O₀ ∪ O₁ :=
        union_subset_union (Ioo_subset_Icc_self.trans P.Icc_subset)
          (Ioo_subset_Icc_self.trans hI₁) hx
      rcases hcl x hxO with ⟨hZ, hin⟩ | ⟨h', -⟩ | ⟨hx', hcx⟩
      · rcases hZ with (h' | h') | h'
        · exact Or.inl ⟨⟨h'.1, by linarith [h'.2]⟩, fun h'' => by linarith [h''.1, h'.2], hin⟩
        · exact Or.inl ⟨⟨by linarith [h'.1], h'.2⟩, fun h'' => by linarith [h''.2, h'.1], hin⟩
        · exact Or.inr (Or.inl ⟨h', hin⟩)
      · exact absurd hx h'
      · exact Or.inr (Or.inr ⟨hx', by rw [hcx]⟩)
    have hlow : ∀ x ∈ Ioo p q, x ∉ Icc u₁ u₄ →
        slideChain a CA CL CB (y x, τ x) = a (c x) ∧ h (a (c x)) = t₀ + τ x := fun x hx hx' => by
      have hxO := P.Icc_subset (Ioo_subset_Icc_self hx)
      have h1 := hc.chain_eq Cs P hxO fun h' => hx' ⟨by linarith [h'.1], by linarith [h'.2]⟩
      exact ⟨h1, h1 ▸ Cs.height_slideChain (P.abs_height_le hxO) (P.y_mem x)⟩
    have hhigh : ∀ x ∈ Ioo p' q', h (a (c x)) = t₁ - τ' x := fun x hx => by
      have hxO := hI₁ (Ioo_subset_Icc_self hx)
      rw [hc.high x hxO]
      have := K.height hxO
      simp only [comp_apply] at this
      linarith
    rcases hside u hu with ⟨hu', hum, huin⟩ | ⟨hu', huin⟩ | ⟨hu', huf⟩ <;>
      rcases hside r hr with ⟨hr', hrm, hrin⟩ | ⟨hr', hrin⟩ | ⟨hr', hrf⟩
    · refine slideChain_profile_inj B hseam Cs E R P hu' hr'
        (fun h' => hum ⟨h'.1, by linarith [h'.2]⟩) (fun h' => hum ⟨by linarith [h'.1], h'.2⟩) ?_
      rw [(hlow u hu' hum).1, (hlow r hr' hrm).1, heq]
    · exfalso
      have h1 := (hlow u hu' hum).2
      rw [heq, hhigh r hr'] at h1
      linarith [P.bound u (Ioo_subset_Icc_self hu'), hb' r (Ioo_subset_Icc_self hr')]
    · rw [hfst, hrf] at huin
      norm_num at huin
    · exfalso
      have h1 := (hlow r hr' hrm).2
      rw [← heq, hhigh u hu'] at h1
      linarith [P.bound r (Ioo_subset_Icc_self hr'), hb' u (Ioo_subset_Icc_self hu')]
    · rw [hc.high u (hI₁ (Ioo_subset_Icc_self hu')), hc.high r (hI₁ (Ioo_subset_Icc_self hr'))]
        at he
      exact K.injective hu' hr' he
    · rw [hfst, hrf] at huin
      norm_num at huin
    · rw [← hfst, huf] at hrin
      norm_num at hrin
    · rw [← hfst, huf] at hrin
      norm_num at hrin
    · rw [hc.across u hu', hc.across r hr'] at he
      have h2 := congrArg Prod.snd he
      simp only [Prod.snd_add] at h2
      have hα : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := B.two_le; omega)
      have h3 : v u = v r + ((α * k : ℤ) : ℝ) := by
        field_simp at h2
        push_cast
        linarith
      have h4 := P.v_mem E.mem hu'
      have h5 := P.v_mem E.mem hr'
      exact (P.strictMonoOn_v.injOn hr' hu' (eq_of_eq_add_int h3
        (by linarith [h4.2, h5.1, R.short]) (by linarith [h4.1, h5.2, R.short]))).symm

include B hseam Cs E R P K hI hI' hb' hgap in
/-- **A stretch is slid along the chain.** The stretches `[p, q]` and `[p', q']` of `γ₁`, widened
by `η` and `η'`, are carried by an isotopy to the chain and to the bridge curve, and the rest of
one period is fixed. -/
theorem exists_isotopic_slideMove (o : Manifold.Orientation (𝓡 3) M)
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ₁) (hper₁ : Periodic γ₁ 1)
    (hinj₁ : ∀ s r, γ₁ s = γ₁ r → ∃ k : ℤ, r = s + k) (himm₁ : ∀ s, curveVelocity γ₁ s ≠ 0) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      (∀ u ∈ Ioo (p - η) (q + η), f (γ₁ u) = slideChain a CA CL CB (y u, τ u)) ∧
      (∀ u ∈ Ioo (p' - η') (q' + η'), f (γ₁ u) = a (C' (y' u, τ' u))) ∧
      ∀ u ∈ Ico u₀ (u₀ + 1), u ∉ Ioo (p - η) (q + η) → u ∉ Ioo (p' - η') (q' + η') →
        f (γ₁ u) = γ₁ u := by
  classical
  obtain ⟨c, hc⟩ := exists_isSlideCurve B Cs E R P K hI hI'
  obtain ⟨f₁, hf₁, hf₁O, hf₁out⟩ :=
    exists_isotopic_slideAcross B hseam Cs E R P K hI hI' hb' hgap o hγ₁ hper₁ hinj₁ himm₁ hc
  obtain ⟨hpu, hu12, hu2m, hmu3, hu34, hu4q⟩ := P.order
  have hη := P.pos
  have hη' := K.pos
  have hp'q' := K.lt
  have hord := R.order
  set lam := (α : ℝ)⁻¹ with hlam
  set O₀ := Ioo (p - η) (q + η) with hO₀
  set O₁ := Ioo (p' - η') (q' + η') with hO₁
  set g₁ := (2 * u₁ + u₂) / 3 with hg₁
  set g₂ := (u₁ + 2 * u₂) / 3 with hg₂
  set g₃ := (2 * u₃ + u₄) / 3 with hg₃
  set g₄ := (u₃ + 2 * u₄) / 3 with hg₄
  have hg : u₁ < g₁ ∧ g₁ < g₂ ∧ g₂ < u₂ ∧ u₃ < g₃ ∧ g₃ < g₄ ∧ g₄ < u₄ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [g₁, g₂, g₃, g₄] <;> linarith
  set O₂ := (O₀ ∪ O₁) \ (Icc g₁ g₂ ∪ Icc g₃ g₄) with hO₂
  set Z := Ioo p u₁ ∪ Ioo u₄ q ∪ Ioo p' q' with hZ
  set N₂ := Z ∪ Ioo u₂ u₃ with hN₂
  set Mc : ℝ → ℝ × ℝ := fun u => CL (edgeStep (-1 / 4) (1 / 4) (y u), τ u) with hMc
  set Ml : ℝ → ℝ × ℝ := fun u => (-1, lam * v u) with hMl
  set L₂ : ℝ → ℝ × ℝ := fun u => if u ∈ Ioo g₂ g₃ then Ml u else c u with hL₂d
  set c₂ : ℝ → ℝ × ℝ := fun u => if u ∈ Ioo g₂ g₃ then Mc u else c u with hc₂d
  have hI₁ : Icc p' q' ⊆ O₁ := Icc_subset_Ioo (by linarith) (by linarith)
  have hOopen : IsOpen (O₀ ∪ O₁) := isOpen_Ioo.union isOpen_Ioo
  have hwin : O₀ ∪ O₁ ⊆ Ioo u₀ (u₀ + 1) := by
    rintro u (hu | hu) <;> constructor <;>
      linarith [hu.1, hu.2, R.lower, R.upper, hI.1, hI.2, hI'.1, hI'.2]
  have hcl : ∀ u ∈ O₀ ∪ O₁, _ := fun u hu => hc.classify Cs E R P K hI hI' hu
  have hMid : ∀ u ∈ Ioo g₂ g₃, u ∈ Icc u₁ u₄ ∧ u ∈ O₀ := fun u hu =>
    ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩,
      P.Icc_subset ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
  have hout₂ : ∀ u ∈ O₂, u ∉ Ioo g₂ g₃ → ∀ᶠ r in 𝓝 u, r ∉ Ioo g₂ g₃ := fun u hu hu' => by
    rcases le_or_gt u g₂ with h1 | h1
    · have h2 : u < g₁ := not_le.1 fun h' => hu.2 (Or.inl ⟨h', h1⟩)
      exact eventually_of_mem (Iio_mem_nhds h2) fun r hr h' => by linarith [h'.1, mem_Iio.1 hr]
    · have h1' : g₃ ≤ u := not_lt.1 fun h' => hu' ⟨h1, h'⟩
      have h2 : g₄ < u := not_le.1 fun h' => hu.2 (Or.inr ⟨h1', h'⟩)
      exact eventually_of_mem (Ioi_mem_nhds h2) fun r hr h' => by linarith [h'.2, mem_Ioi.1 hr]
  have hZmid : ∀ u ∈ Z, u ∉ Ioo g₂ g₃ := by
    rintro u ((hu | hu) | hu) h'
    · linarith [hu.2, h'.1]
    · linarith [hu.1, h'.2]
    · linarith [hu.1, h'.2, hI.2, hI'.1]
  have hrest : ∀ u ∈ Ioo g₂ g₃, u ∉ Ioo u₂ u₃ → Mc u = Ml u := fun u hu hu' => by
    rcases le_or_gt u u₂ with h1 | h1
    · have hu₁ : u ∈ Icc u₁ u₂ := ⟨by linarith [hu.1], h1⟩
      simp only [Mc, Ml, P.v_left u hu₁, edgeStep_of_le (show (-1 / 4 : ℝ) < 1 / 4 by norm_num)
        (P.y_values.2.1 ▸ P.monotone_y h1)]
      exact (E.first_finish _ (P.abs_height_le (hMid u hu).2)).2
    · have hu₃ : u ∈ Icc u₃ u₄ := ⟨not_lt.1 fun h' => hu' ⟨h1, h'⟩, by linarith [hu.2]⟩
      simp only [Mc, Ml, P.v_right u hu₃, edgeStep_of_ge (show (-1 / 4 : ℝ) < 1 / 4 by norm_num)
        (P.y_values.2.2.2.1 ▸ P.monotone_y hu₃.1)]
      exact (E.second_finish _ (P.abs_height_le (hMid u hu).2)).2
  have hcf : ∀ u ∈ O₀ ∪ O₁, |(c u).1| ≤ 1 := fun u hu => by
    rcases hcl u hu with ⟨-, h1⟩ | ⟨-, he⟩ | ⟨-, he⟩
    · exact h1.le
    · exact he ▸ (abs_fst_slideLine R K hI hI' hu).le
    · simp [he]
  have hL₂f : ∀ u ∈ O₂, |(L₂ u).1| ≤ 1 := fun u hu => by
    simp only [L₂]
    split_ifs
    · simp [Ml]
    · exact hcf u hu.1
  have hclosure : closure N₂ ⊆ Icc p u₁ ∪ Icc u₄ q ∪ Icc p' q' ∪ Icc u₂ u₃ :=
    closure_minimal (union_subset_union (union_subset_union (union_subset_union
      Ioo_subset_Icc_self Ioo_subset_Icc_self) Ioo_subset_Icc_self) Ioo_subset_Icc_self)
      (((isClosed_Icc.union isClosed_Icc).union isClosed_Icc).union isClosed_Icc)
  have hN₂sub : closure N₂ ⊆ O₂ := by
    refine hclosure.trans ?_
    rintro u (((hu | hu) | hu) | hu)
    · refine ⟨Or.inl (P.Icc_subset ⟨hu.1, by linarith [hu.2]⟩), ?_⟩
      rintro (h' | h') <;> linarith [hu.2, h'.1]
    · refine ⟨Or.inl (P.Icc_subset ⟨by linarith [hu.1], hu.2⟩), ?_⟩
      rintro (h' | h') <;> linarith [hu.1, h'.2]
    · refine ⟨Or.inr (hI₁ hu), ?_⟩
      rintro (h' | h') <;> linarith [hu.1, h'.2, hI.2, hI'.1]
    · refine ⟨Or.inl (P.Icc_subset ⟨by linarith [hu.1], by linarith [hu.2]⟩), ?_⟩
      rintro (h' | h')
      · linarith [hu.1, h'.2]
      · linarith [hu.2, h'.1]
  have hN₂in : ∀ u ∈ N₂, |(c₂ u).1| < 1 := by
    intro u hu
    by_cases h1 : u ∈ Ioo u₂ u₃
    · simp only [c₂, if_pos (show u ∈ Ioo g₂ g₃ from ⟨by linarith [h1.1], by linarith [h1.2]⟩)]
      exact Cs.cap.inside _ (capStep_mem_Ioo (P.y_middle h1)) _
    · have hu' : u ∈ Z := hu.resolve_right h1
      simp only [c₂, if_neg (hZmid u hu')]
      rcases hcl u (hN₂sub (subset_closure hu)).1 with ⟨-, hin⟩ | ⟨h', -⟩ | ⟨h', -⟩
      · exact hin
      · refine absurd ?_ h'
        rcases hu' with (h'' | h'') | h''
        exacts [Or.inl ⟨h''.1, by linarith [h''.2]⟩, Or.inl ⟨by linarith [h''.1], h''.2⟩,
          Or.inr h'']
      · rcases hu' with (h'' | h'') | h'' <;>
          linarith [h'.1, h'.2, h''.1, h''.2, hI.2, hI'.1]
  have hlowc : ∀ u ∈ O₀, u ∈ O₂ → slideChain a CA CL CB (y u, τ u) = a (c₂ u) := fun u hu hu₂ => by
    by_cases h1 : u ∈ Ioo g₂ g₃
    · simp only [c₂, if_pos h1]
      exact Cs.slideChain_cap (P.abs_height_le hu)
        ⟨P.y_values.1 ▸ P.monotone_y (hMid u h1).1.1,
          P.y_values.2.2.2.2 ▸ P.monotone_y (hMid u h1).1.2⟩
    · simp only [c₂, if_neg h1]
      refine hc.chain_eq Cs P hu fun h' => ?_
      rcases le_or_gt u g₂ with h2 | h2
      · linarith [h'.1]
      · linarith [h'.2, not_lt.1 fun h'' => h1 ⟨h2, h''⟩]
  set γ₂ : ℝ → M := f₁ ∘ γ₁ with hγ₂
  have hγ₂O : ∀ u ∈ O₀ ∪ O₁, γ₂ u = a (c u) := fun u hu => hf₁O u hu
  have hlocal : ∀ (F : ℝ → ℝ × ℝ), ContDiff ℝ ∞ F →
      ContDiffOn ℝ ∞ (fun u => if u ∈ Ioo g₂ g₃ then F u else c u) O₂ := fun F hF u hu => by
    by_cases h1 : u ∈ Ioo g₂ g₃
    · exact (hF.contDiffAt.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds h1)
        fun r hr => if_pos hr)).contDiffWithinAt
    · exact (((hc.smooth u hu.1).contDiffAt (hOopen.mem_nhds hu.1)).congr_of_eventuallyEq
        ((hout₂ u hu h1).mono fun r hr => if_neg hr)).contDiffWithinAt
  obtain ⟨f₂, hf₂, hf₂O, hf₂out⟩ := B.exists_isotopic_bandMove o (γ₂ := γ₂)
    (f₁.contMDiff.comp hγ₁) (hper₁.comp f₁) (fun s r he => hinj₁ s r (f₁.injective he))
    (fun s => curveVelocity_diffeomorph_comp_ne_zero hγ₁ (himm₁ s) f₁) (u₀ := u₀)
    (O := O₂) (N := N₂) (hOopen.sdiff (isClosed_Icc.union isClosed_Icc))
    ((((isCompact_Icc.union isCompact_Icc).union isCompact_Icc).union isCompact_Icc)
      |>.of_isClosed_subset isClosed_closure hclosure)
    hN₂sub (sdiff_subset.trans hwin) (L := L₂) (c := c₂)
    (hlocal Ml (contDiff_const.prodMk (contDiff_const.mul P.v_smooth)))
    (hlocal Mc (Cs.cap.smooth.comp (((contDiff_edgeStep _ _).comp P.y_smooth).prodMk P.τ_smooth)))
    (fun u hu => by
      rw [hγ₂O u hu.1]
      simp only [L₂]
      split_ifs with h1
      · rw [hc.across u (hMid u h1).1, (slide_edges B hseam (v u)).1]
        exact (slide_edges B hseam (v u)).2
      · rfl)
    (fun u hu hu' => by
      simp only [L₂, c₂]
      split_ifs with h1
      · exact hrest u h1 fun h' => hu' (Or.inr h')
      · rfl)
    hL₂f
    (fun u hu => by
      simp only [c₂]
      split_ifs with h1
      · exact Cs.cap.abs_fst_le (edgeStep_mem _ _ _) _
      · exact hcf u hu.1)
    (by
      rintro z hz w hw hz1 hw1 he
      set Φ : ℝ → ℝ × ℝ := fun u => if u ∈ Ioo g₂ g₃ then Ml u else (1, lam * v u - δ) with hΦ
      have hclass : ∀ z ∈ image2 (movePoint L₂ c₂) (Icc 0 1) O₂, |z.1| = 1 →
          (∃ x ∈ O₀ ∪ O₁, z = slideLine lam e' μ' b₁ x) ∨ ∃ x ∈ Icc u₁ u₄, z = Φ x := by
        rintro _ ⟨s, hs, x, hx, rfl⟩ h1
        by_cases hxm : x ∈ Ioo g₂ g₃
        · refine Or.inr ⟨x, (hMid x hxm).1, ?_⟩
          simp only [Φ, if_pos hxm]
          by_cases hx' : x ∈ Ioo u₂ u₃
          · rcases hs.1.eq_or_lt with rfl | hs0
            · simp only [movePoint, L₂, if_pos hxm]
              simp
            · exact absurd h1 (abs_fst_movePoint_lt (hL₂f x hx) ⟨hs0, hs.2⟩
                (hN₂in x (Or.inr hx'))).ne
          · simp only [movePoint, L₂, c₂, if_pos hxm, hrest x hxm hx']
            simp
        · have hmp : movePoint L₂ c₂ s x = c x := by
            simp only [movePoint, L₂, c₂, if_neg hxm]
            simp
          rw [hmp] at h1 ⊢
          rcases hcl x hx.1 with ⟨-, hin⟩ | ⟨-, hcx⟩ | ⟨hx', hcx⟩
          · exact absurd h1 hin.ne
          · exact Or.inl ⟨x, hx.1, hcx⟩
          · exact Or.inr ⟨x, hx', by simp only [Φ, if_neg hxm, hcx, hlam]⟩
      refine slide_edge_injective B hseam E R P K hI hI' (fun x _ => ?_) (hclass z hz hz1)
        (hclass w hw hw1) he
      simp only [Φ]
      split_ifs
      exacts [(slide_edges B hseam (v x)).2, (slide_edges B hseam (v x)).1])
    (by
      intro s hs u hu r hr hr' he
      have huO : u ∈ O₂ := hN₂sub (subset_closure hu)
      have hint : |(movePoint L₂ c₂ s u).1| < 1 :=
        abs_fst_movePoint_lt (hL₂f u huO) hs (hN₂in u hu)
      have hclear : a (movePoint L₂ c₂ s u) ∉ range γ₁ := by
        by_cases hm : u ∈ Ioo g₂ g₃
        · have h2 := movePoint_mem_segment L₂ c₂ (Ioc_subset_Icc_self hs) u
          simp only [L₂, c₂, if_pos hm] at h2
          exact R.clear_cap _ (P.v_mem E.mem (hMid u hm).1) _ (edgeStep_mem _ _ _) _
            (P.abs_height_le (hMid u hm).2) _ h2 hint
        · have hmp : movePoint L₂ c₂ s u = c u := by
            simp only [movePoint, L₂, c₂, if_neg hm]
            simp
          rw [hmp] at hint ⊢
          exact hc.clear E R P K hI hI' huO.1 _ (right_mem_segment ℝ _ _) hint
      by_cases hrO : r ∈ O₀ ∪ O₁
      · rw [hγ₂O r hrO] at he
        rcases hcl r hrO with ⟨h', -⟩ | ⟨-, hcr⟩ | ⟨-, hcr⟩
        · exact hr' (Or.inl h')
        · rw [hcr, apply_slideLine B hseam R] at he
          exact B.interior_off _ hint ⟨r, he.symm⟩
        · rw [hcr, (slide_edges B hseam (v r)).1] at he
          exact B.interior_off _ hint ⟨v r, he.symm⟩
      · exact hclear ⟨r, (he.trans (hf₁out r hr hrO)).symm⟩)
    (by
      intro u hu r hr k he
      have hper : ∀ z : ℝ × ℝ, a (z + (0, (k : ℝ))) = a z := fun z => by
        simpa using B.period.zsmul k z
      have heq : a (c₂ u) = a (c₂ r) := (congrArg a he).trans (hper _)
      have hside : ∀ x ∈ N₂, (x ∈ Ioo p q ∧ x ∉ Icc u₁ u₂ ∧ x ∉ Icc u₃ u₄) ∨ x ∈ Ioo p' q' := by
        rintro x (((hx | hx) | hx) | hx)
        · exact Or.inl ⟨⟨hx.1, by linarith [hx.2]⟩, fun h' => by linarith [h'.1, hx.2],
            fun h' => by linarith [h'.1, hx.2]⟩
        · exact Or.inl ⟨⟨by linarith [hx.1], hx.2⟩, fun h' => by linarith [h'.2, hx.1],
            fun h' => by linarith [h'.2, hx.1]⟩
        · exact Or.inr hx
        · exact Or.inl ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
            fun h' => by linarith [h'.2, hx.1], fun h' => by linarith [h'.1, hx.2]⟩
      have hlow : ∀ x ∈ N₂, x ∈ Ioo p q → slideChain a CA CL CB (y x, τ x) = a (c₂ x) ∧
          h (a (c₂ x)) = t₀ + τ x := fun x hx hx' => by
        have hxO := P.Icc_subset (Ioo_subset_Icc_self hx')
        have h1 := hlowc x hxO (hN₂sub (subset_closure hx))
        exact ⟨h1, h1 ▸ Cs.height_slideChain (P.abs_height_le hxO) (P.y_mem x)⟩
      have hhi : ∀ x ∈ Ioo p' q', c₂ x = C' (y' x, τ' x) ∧ h (a (c₂ x)) = t₁ - τ' x :=
        fun x hx => by
        have hxO := hI₁ (Ioo_subset_Icc_self hx)
        have h1 : c₂ x = C' (y' x, τ' x) := (if_neg (hZmid x (Or.inr hx))).trans (hc.high x hxO)
        have h2 := K.height hxO
        simp only [comp_apply] at h2
        exact ⟨h1, by rw [h1]; linarith⟩
      rcases hside u hu with ⟨hu', hu₁, hu₂⟩ | hu' <;>
        rcases hside r hr with ⟨hr', -, -⟩ | hr'
      · refine slideChain_profile_inj B hseam Cs E R P hu' hr' hu₁ hu₂ ?_
        rw [(hlow u hu hu').1, (hlow r hr hr').1, heq]
      · exfalso
        have h1 := (hlow u hu hu').2
        rw [heq, (hhi r hr').2] at h1
        linarith [P.bound u (Ioo_subset_Icc_self hu'), hb' r (Ioo_subset_Icc_self hr')]
      · exfalso
        have h1 := (hlow r hr hr').2
        rw [← heq, (hhi u hu').2] at h1
        linarith [P.bound r (Ioo_subset_Icc_self hr'), hb' u (Ioo_subset_Icc_self hu')]
      · rw [(hhi u hu').1, (hhi r hr').1] at he
        exact K.injective hu' hr' he)
    (fun u hu => by
      by_cases h1 : u ∈ Ioo g₂ g₃
      · have hev : c₂ =ᶠ[𝓝 u] Mc :=
          eventually_of_mem (isOpen_Ioo.mem_nhds h1) fun r hr => if_pos hr
        rw [hev.deriv_eq]
        intro h0
        have hY := ((contDiff_edgeStep (-1 / 4) (1 / 4)).differentiable (by simp) (y u)
          ).hasDerivAt.comp u (P.y_smooth.differentiable (by simp) u).hasDerivAt
        have hk := (Cs.cap.smooth.differentiable (by simp) (edgeStep (-1 / 4) (1 / 4) (y u), τ u)
          ).hasFDerivAt.comp_hasDerivAt u
            (hY.prodMk (P.τ_smooth.differentiable (by simp) u).hasDerivAt)
        rw [show deriv Mc u = _ from hk.deriv] at h0
        have h2 := Cs.cap.immersed _ (edgeStep_mem _ _ _) _ (P.abs_height_le (hMid u h1).2)
          (h0.trans (map_zero _).symm)
        simp only [Prod.mk_eq_zero] at h2
        rcases lt_trichotomy u m with h3 | h3 | h3
        · exact (P.falls u ⟨by linarith [h1.1], h3⟩).ne h2.2
        · subst h3
          refine mul_ne_zero ?_ (P.y_deriv u ⟨by linarith, by linarith⟩).ne' h2.1
          rw [P.y_values.2.2.1]
          exact (deriv_edgeStep_pos ⟨by norm_num, by norm_num⟩).ne'
        · exact (P.rises u ⟨h3, by linarith [h1.2]⟩).ne' h2.2
      · have hev : c₂ =ᶠ[𝓝 u] c := (hout₂ u hu h1).mono fun r hr => if_neg hr
        rw [hev.deriv_eq]
        exact hc.velocity u hu.1)
  refine ⟨f₁.trans f₂, ?_, fun u hu => ?_, fun u hu => ?_, fun u hu hu₀ hu₁ => ?_⟩
  · have h1 := hf₂.mul hf₁
    rw [mul_one] at h1
    exact h1
  · show f₂ (γ₂ u) = _
    by_cases h1 : u ∈ O₂
    · rw [hf₂O u h1, hlowc u hu h1]
    · rw [hf₂out u (Ioo_subset_Ico_self (hwin (Or.inl hu))) h1, hγ₂O u (Or.inl hu),
        hc.chain_eq Cs P hu fun h' => h1 ⟨Or.inl hu, ?_⟩]
      rintro (h'' | h'')
      · linarith [h'.1, h''.2]
      · linarith [h'.2, h''.1]
  · show f₂ (γ₂ u) = _
    have h1 : u ∈ O₂ := ⟨Or.inr hu, by
      rintro (h' | h') <;> linarith [h'.2, hu.1, hI.2, hI'.1]⟩
    rw [hf₂O u h1]
    simp only [c₂, if_neg (show u ∉ Ioo g₂ g₃ from fun h' => by
      linarith [h'.2, hu.1, hI.2, hI'.1])]
    rw [hc.high u hu]
  · show f₂ (γ₂ u) = _
    have h1 : u ∉ O₀ ∪ O₁ := fun h' => h'.elim hu₀ hu₁
    rw [hf₂out u hu fun h' => h1 h'.1]
    exact hf₁out u hu h1

end Slide

end Manifold3.SeifertIsotopy.Thin
