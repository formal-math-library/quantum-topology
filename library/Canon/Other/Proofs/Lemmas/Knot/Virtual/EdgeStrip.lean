import Canon.Other.Proofs.Lemmas.Knot.Virtual.CrossingChart

/-!
# Strips along the edges of a regular projection

An edge between two crossings runs along the axis of a strip that at both ends agrees with
coordinates at the crossings, the transverse coordinate reversed at the far end exactly as the
signs of the two crossings require. The projection meets the strip only in the edge and in the
two crossing strands.

## Main definition

* `Canon.SurfaceLink.IsEdgeStrip`: a strip along an edge.

## Main result

* `Canon.SurfaceLink.IsGeneric.exists_isEdgeStrip`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon

/-- The neighbourhood of width `r` of a segment of length `ℓ` of the first axis. -/
def edgeRect (ℓ r : ℝ) : Set (ℝ × ℝ) := Ioo (-r) (ℓ + r) ×ˢ Ioo (-r) r

/-- Membership of the neighbourhood of a segment. -/
theorem mem_edgeRect {ℓ r : ℝ} {z : ℝ × ℝ} :
    z ∈ edgeRect ℓ r ↔ (-r < z.1 ∧ z.1 < ℓ + r) ∧ -r < z.2 ∧ z.2 < r := Iff.rfl

/-- The neighbourhood of a segment is open. -/
theorem isOpen_edgeRect (ℓ r : ℝ) : IsOpen (edgeRect ℓ r) := isOpen_Ioo.prod isOpen_Ioo

/-- The neighbourhood of a segment is convex. -/
theorem convex_edgeRect (ℓ r : ℝ) : Convex ℝ (edgeRect ℓ r) :=
  (convex_Ioo _ _).prod (convex_Ioo _ _)

/-- The neighbourhood of a segment grows with its width. -/
theorem edgeRect_mono {ℓ r r' : ℝ} (h : r' ≤ r) : edgeRect ℓ r' ⊆ edgeRect ℓ r :=
  prod_mono (Ioo_subset_Ioo (neg_le_neg h) (by linarith)) (Ioo_subset_Ioo (neg_le_neg h) h)

/-- A neighbourhood of the segment holds one of some width. -/
theorem exists_edgeRect_subset {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (h : ∀ u ∈ Icc (0 : ℝ) ℓ, (u, (0 : ℝ)) ∈ W) : ∃ r, 0 < r ∧ edgeRect ℓ r ⊆ W := by
  obtain ⟨r, hr, hsub⟩ := (isCompact_Icc.prod isCompact_singleton :
    IsCompact (Icc (0 : ℝ) ℓ ×ˢ ({0} : Set ℝ))).exists_thickening_subset_open hW
      (fun z ⟨hu, hv⟩ => by
        obtain ⟨u, v⟩ := z
        obtain rfl : v = 0 := hv
        exact h u hu)
  refine ⟨r, hr, fun z hz => hsub (mem_thickening_iff.2
    ⟨(max 0 (min ℓ z.1), 0), ⟨⟨le_max_left _ _, max_le hℓ (min_le_left _ _)⟩, rfl⟩, ?_⟩)⟩
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hz
  simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff, abs_lt]
  refine ⟨⟨?_, ?_⟩, h₃, h₄⟩ <;> rcases le_total ℓ z.1 with h | h <;>
    rcases le_total 0 z.1 with h' | h' <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, h', hℓ] <;> linarith

variable {S : ClosedOrientedManifold 2} {f : ℝ × ℝ → S.carrier} {γ : ℝ → S.carrier}

/-- A map that extends a curve on the first axis sends the first unit vector to its velocity. -/
theorem differential_axis {u : ℝ} (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (u, 0))
    (hev : ∀ᶠ a in 𝓝 u, f (a, 0) = γ a) :
    differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (u, 0) (1, 0) = curveVelocity (𝓡 2) γ u := by
  refine (curveVelocity_comp_plane (γ := fun a : ℝ => (a, (0 : ℝ))) (t := u) hf
    ((hasDerivAt_id' u).prodMk (hasDerivAt_const _ _))).symm.trans ?_
  rw [curveVelocity, curveVelocity, EventuallyEq.mfderiv_eq
    (hev.mono fun a ha => (show (f ∘ fun a : ℝ => (a, (0 : ℝ))) a = γ a from ha))]
  rfl

/-- Of two signs one is that of the factor that makes a pair positive. -/
theorem isPositiveFrame_smul_right_iff
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    {v w : EuclideanSpace ℝ (Fin 2)} (h : LinearIndependent ℝ ![v, w]) {s : ℝ} (hs : s ≠ 0) :
    IsPositiveFrame o (planeFrame v (s • w)) ↔ (IsPositiveFrame o (planeFrame v w) ↔ 0 < s) := by
  have h' := isPositiveFrame_planeFrame_combination (o := o) h (a := 1) (b := 0) (c := 0) (d := s)
    (by simpa using hs)
  simpa using h'

/-- An immersed curve is near each point the first axis of a map with either sign. -/
theorem exists_planeGerm (hγ : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ γ) {u₀ : ℝ}
    (hne : (curveVelocity (𝓡 2) γ u₀ : EuclideanSpace ℝ (Fin 2)) ≠ 0) (σ : Prop) :
    ∃ (U : Set (ℝ × ℝ)) (f : ℝ × ℝ → S.carrier), IsOpen U ∧ (u₀, (0 : ℝ)) ∈ U ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f U ∧ (∀ᶠ u in 𝓝 u₀, f (u, 0) = γ u) ∧
      Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (u₀, 0)) ∧
      (IsPositiveMapAt f (u₀, 0) ↔ σ) := by
  classical
  obtain ⟨s, hs, hsσ⟩ : ∃ s : ℝ, s ≠ 0 ∧ (0 < s ↔ σ) := by
    by_cases h : σ
    exacts [⟨1, one_ne_zero, by simp [h]⟩, ⟨-1, by norm_num, by simp [h]⟩]
  obtain ⟨m, hm⟩ := exists_isPositiveFrame_second (S.orientation.orient (γ u₀)) hne
  have hind := linearIndependent_of_isPositiveFrame hm
  obtain ⟨V, d, hV, hV0, hd, hd0, hdm⟩ := exists_curve_velocity (γ u₀) (s • m)
  have hγs : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (fun a => γ (a + u₀)) :=
    hγ.comp (contDiff_id.add contDiff_const).contMDiff
  have hγv : (curveVelocity (𝓡 2) (fun a => γ (a + u₀)) 0 : EuclideanSpace ℝ (Fin 2)) =
      curveVelocity (𝓡 2) γ u₀ := curveVelocity_add_const hγ
  have hind' : LinearIndependent ℝ ![(curveVelocity (𝓡 2) γ u₀ : EuclideanSpace ℝ (Fin 2)),
      s • m] := LinearIndependent.pair_iff.2 fun a b hab => by
    obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 hind a (b * s) (by rw [mul_smul]; exact hab)
    exact ⟨ha, (mul_eq_zero.1 hb).resolve_right hs⟩
  obtain ⟨U, φ, hU, h0U, hφ, hφc, -, hφ10, hφ01⟩ := exists_planeChart (c := fun a => γ (a + u₀))
    hV hV0 hγs.contMDiffOn hd (by simp [hd0]) (by rwa [hγv, hdm])
  rw [hγv] at hφ10
  rw [hdm] at hφ01
  have hmap : ContDiff ℝ ∞ fun z : ℝ × ℝ => (1 * (z.1 - u₀), 1 * z.2) := by fun_prop
  have h00 : ((1 * (u₀ - u₀), 1 * (0 : ℝ)) : ℝ × ℝ) = 0 := by simp
  obtain ⟨hfb, hfs⟩ := isPositiveMapAt_comp_diag (f := φ) (z := (u₀, (0 : ℝ))) (a := (1 : ℝ))
    (b := 1) (c := u₀) (by norm_num)
    (by rw [h00]; exact (hφ.contMDiffAt (hU.mem_nhds h0U)).mdifferentiableAt (by simp))
    (by rw [h00]; exact bijective_differential_plane (by rwa [hφ10, hφ01]))
  refine ⟨(fun z : ℝ × ℝ => (1 * (z.1 - u₀), 1 * z.2)) ⁻¹' U,
    fun z => φ (1 * (z.1 - u₀), 1 * z.2), hU.preimage hmap.continuous,
    (by show (1 * (u₀ - u₀), 1 * (0 : ℝ)) ∈ U; rwa [h00]),
    hφ.comp hmap.contMDiff.contMDiffOn fun z hz => hz, ?_, hfb, ?_⟩
  · filter_upwards [((continuous_sub_right u₀).tendsto' u₀ 0 (sub_self _)).eventually hφc]
      with u hu
    simpa using hu
  · rw [hfs, h00]
    have h0 : φ 0 = γ u₀ := by simpa [Prod.mk_zero_zero] using hφc.self_of_nhds
    rw [IsPositiveMapAt, hφ10, hφ01, h0, isPositiveFrame_smul_right_iff hind hs]
    simp [hm, hsσ]

/-- A segment of an immersed curve is the axis of a map with one sign that agrees with two given
germs on small squares at the ends. -/
theorem exists_signedStrip (hγ : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ γ)
    (hne : ∀ u, (curveVelocity (𝓡 2) γ u : EuclideanSpace ℝ (Fin 2)) ≠ 0) {σ : Prop}
    {ℓ η r₀ r₁ : ℝ} {f₀ f₁ : ℝ × ℝ → S.carrier} (hη : 0 < η) (hη₀ : η < r₀) (hη₁ : η < r₁)
    (hηℓ : 4 * η ≤ ℓ)
    (hf₀ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f₀ (ball 0 r₀))
    (hf₀' : ∀ z ∈ ball (0 : ℝ × ℝ) r₀, Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f₀ z) ∧
      (IsPositiveMapAt f₀ z ↔ σ))
    (hax₀ : ∀ u, |u| < r₀ → f₀ (u, 0) = γ u)
    (hf₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f₁ (ball (ℓ, 0) r₁))
    (hf₁' : ∀ z ∈ ball ((ℓ, 0) : ℝ × ℝ) r₁, Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f₁ z) ∧
      (IsPositiveMapAt f₁ z ↔ σ))
    (hax₁ : ∀ u, |u - ℓ| < r₁ → f₁ (u, 0) = γ u) :
    ∃ (W : Set (ℝ × ℝ)) (c : ℝ × ℝ → S.carrier), IsOpen W ∧
      (∀ u ∈ Icc (0 : ℝ) ℓ, (u, (0 : ℝ)) ∈ W) ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ c W ∧
      (∀ z ∈ W, Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) c z) ∧ (IsPositiveMapAt c z ↔ σ)) ∧
      (∀ u ∈ Icc (0 : ℝ) ℓ, c (u, 0) = γ u) ∧
      (∀ z ∈ closedBall (0 : ℝ × ℝ) η, c z = f₀ z) ∧
      ∀ z ∈ closedBall ((ℓ, 0) : ℝ × ℝ) η, c z = f₁ z := by
  classical
  obtain ⟨s, hs, hsσ⟩ : ∃ s : ℝ, s ≠ 0 ∧ (0 < s ↔ σ) := by
    by_cases h : σ
    exacts [⟨1, one_ne_zero, by simp [h]⟩, ⟨-1, by norm_num, by simp [h]⟩]
  set Q₀ : Set (ℝ × ℝ) := closedBall 0 η
  set Q₁ : Set (ℝ × ℝ) := closedBall (ℓ, 0) η
  set K : Set (ℝ × ℝ) := (Icc (0 : ℝ) ℓ ×ˢ {0}) ∪ (Q₀ ∪ Q₁) with hK
  have hdisj : ∀ z, z ∈ Q₁ → z ∉ Q₀ := fun z hz₁ hz₀ => by
    have := (dist_triangle_left (0 : ℝ × ℝ) (ℓ, 0) z).trans (add_le_add hz₀ hz₁)
    simp [Prod.dist_eq, abs_of_pos (show 0 < ℓ by linarith)] at this
    linarith
  let g : ℝ × ℝ → S.carrier := fun z =>
    if z ∈ Q₀ then f₀ z else if z ∈ Q₁ then f₁ z else γ z.1
  let P : ℝ × ℝ → Set (ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) := fun z =>
    if z ∈ Q₀ then {differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f₀ z}
    else if z ∈ Q₁ then {differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f₁ z}
    else {A | A (1, 0) = curveVelocity (𝓡 2) γ z.1 ∧ IsPositiveFrame (S.orientation.orient (γ z.1))
      (planeFrame (curveVelocity (𝓡 2) γ z.1) (s • A (0, 1)))}
  have hP : ∀ z ∈ K, Convex ℝ (P z) := by
    intro z _
    simp only [P]
    split_ifs
    · exact convex_singleton _
    · exact convex_singleton _
    rintro A ⟨hA, hA'⟩ B ⟨hB, hB'⟩ a b ha hb hab
    obtain ⟨k, -, hiff⟩ := exists_isPositiveFrame_planeFrame_iff (S.orientation.orient (γ z.1))
    replace hA' := (hiff _ _).1 hA'
    replace hB' := (hiff _ _).1 hB'
    refine ⟨?_, (hiff _ _).2 ?_⟩
    · show a • A (1, 0) + b • B (1, 0) = _
      rw [hA, hB]
      exact Convex.combo_self hab _
    have hlin : k * SmoothDisc.cross (curveVelocity (𝓡 2) γ z.1) (s • (a • A + b • B) (0, 1)) =
        a * (k * SmoothDisc.cross (curveVelocity (𝓡 2) γ z.1) (s • A (0, 1))) +
          b * (k * SmoothDisc.cross (curveVelocity (𝓡 2) γ z.1) (s • B (0, 1))) := by
      simp [SmoothDisc.cross]; ring
    rw [hlin]
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab; subst hab; simpa using hB'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha hA') (mul_nonneg hb hB'.le)
  have hmid : ∀ (f : ℝ × ℝ → S.carrier) (y : ℝ × ℝ), y.2 = 0 → f y = g y →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f y → (∀ᶠ u in 𝓝 y.1, f (u, 0) = γ u) →
      Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f y) → (IsPositiveMapAt f y ↔ σ) →
      y ∉ Q₀ → y ∉ Q₁ → f y = g y ∧ differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f y ∈ P y := by
    rintro f ⟨u, v⟩ (rfl : v = 0) hg hf hev hb hsign hy₀ hy₁
    refine ⟨hg, ?_⟩
    simp only [P, hy₀, hy₁, if_false, mem_ofPred_eq]
    refine ⟨differential_axis hf hev, ?_⟩
    rw [← show f (u, 0) = γ u from hev.self_of_nhds, ← differential_axis hf hev,
      isPositiveFrame_smul_right_iff (linearIndependent_differential hb) hs]
    exact hsign.trans hsσ.symm
  have hloc : ∀ x ∈ K, ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ f : ℝ × ℝ → S.carrier,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f U ∧
      ∀ y ∈ K ∩ U, f y = g y ∧ differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f y ∈ P y := by
    intro x hx
    by_cases hx₀ : x ∈ Q₀
    · refine ⟨ball 0 r₀ ∩ Q₁ᶜ, isOpen_ball.inter isClosed_closedBall.isOpen_compl,
        ⟨closedBall_subset_ball hη₀ hx₀, fun h => hdisj x h hx₀⟩, f₀,
        hf₀.mono inter_subset_left, ?_⟩
      rintro y ⟨hy, hyb, hy₁⟩
      by_cases hy₀ : y ∈ Q₀
      · simp [g, P, hy₀]
      obtain ⟨-, hy2⟩ : y.1 ∈ Icc 0 ℓ ∧ y.2 = 0 := by
        rcases hy with h | h | h
        exacts [h, absurd h hy₀, absurd h hy₁]
      have hy' : |y.1| < r₀ := (mem_ball_zero_prod.1 hyb).1
      refine hmid f₀ y hy2 ?_ ((hf₀.contMDiffAt (isOpen_ball.mem_nhds hyb)).mdifferentiableAt
        (by simp)) (((continuous_abs.tendsto _).eventually_lt_const hy').mono hax₀)
        (hf₀' y hyb).1 (hf₀' y hyb).2 hy₀ hy₁
      simp only [g, hy₀, show y ∉ Q₁ from hy₁, if_false]
      rw [← hax₀ y.1 hy', ← hy2]
    by_cases hx₁ : x ∈ Q₁
    · refine ⟨ball (ℓ, 0) r₁ ∩ Q₀ᶜ, isOpen_ball.inter isClosed_closedBall.isOpen_compl,
        ⟨closedBall_subset_ball hη₁ hx₁, hx₀⟩, f₁, hf₁.mono inter_subset_left, ?_⟩
      rintro y ⟨hy, hyb, hy₀⟩
      by_cases hy₁ : y ∈ Q₁
      · simp [g, P, show y ∉ Q₀ from hy₀, hy₁]
      obtain ⟨-, hy2⟩ : y.1 ∈ Icc 0 ℓ ∧ y.2 = 0 := by
        rcases hy with h | h | h
        exacts [h, absurd h hy₀, absurd h hy₁]
      have hy' : |y.1 - ℓ| < r₁ := by
        have := mem_ball.1 hyb
        simp [Prod.dist_eq, Real.dist_eq] at this
        exact this.1
      refine hmid f₁ y hy2 ?_ ((hf₁.contMDiffAt (isOpen_ball.mem_nhds hyb)).mdifferentiableAt
        (by simp)) ((((continuous_id.sub continuous_const).abs.tendsto _).eventually_lt_const
          hy').mono hax₁) (hf₁' y hyb).1 (hf₁' y hyb).2 hy₀ hy₁
      simp only [g, show y ∉ Q₀ from hy₀, hy₁, if_false]
      rw [← hax₁ y.1 hy', ← hy2]
    obtain ⟨u₀, rfl⟩ : ∃ u₀, x = (u₀, 0) := by
      rcases hx with ⟨-, h⟩ | h | h
      exacts [⟨x.1, Prod.ext rfl h⟩, absurd h hx₀, absurd h hx₁]
    obtain ⟨U, f, hU, hxU, hf, hev, hfb, hfσ⟩ := exists_planeGerm hγ (hne u₀) σ
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff_ball.1
      (((eventually_isPositiveMapAt_iff hU hf hxU hfb).and
        (eventually_mem_set.2 (hU.mem_nhds hxU))).and
        ((eventually_mem_set.2 ((isClosed_closedBall (x := (0 : ℝ × ℝ)) (ε := η)).isOpen_compl.mem_nhds
          hx₀)).and (eventually_mem_set.2
            ((isClosed_closedBall (x := ((ℓ, 0) : ℝ × ℝ)) (ε := η)).isOpen_compl.mem_nhds hx₁))))
    obtain ⟨δ₁, hδ₁, hev'⟩ := Metric.eventually_nhds_iff_ball.1 hev
    refine ⟨ball (u₀, 0) (min δ₀ δ₁), isOpen_ball, mem_ball_self (lt_min hδ₀ hδ₁), f,
      hf.mono fun z hz => (hball z (ball_subset_ball (min_le_left _ _) hz)).1.2, ?_⟩
    rintro y ⟨hy, hyb⟩
    obtain ⟨⟨⟨hb, hsg⟩, hyU⟩, hy₀, hy₁⟩ := hball y (ball_subset_ball (min_le_left _ _) hyb)
    have hy2 : y.2 = 0 := by
      rcases hy with h | h | h
      exacts [h.2, absurd h hy₀, absurd h hy₁]
    have hy1 : y.1 ∈ ball u₀ δ₁ := mem_ball.2 <| lt_of_le_of_lt (le_max_left _ _)
      (lt_of_lt_of_le (mem_ball.1 hyb) (min_le_right _ _))
    refine hmid f y hy2 ?_ ((hf.contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt (by simp))
      (eventually_of_mem (isOpen_ball.mem_nhds hy1) fun u hu => hev' u hu) hb (hsg.trans hfσ)
      hy₀ hy₁
    simp only [g, show y ∉ Q₀ from hy₀, show y ∉ Q₁ from hy₁, if_false]
    rw [← hev' y.1 hy1, ← hy2]
  obtain ⟨O, hO, hKO, c, hc, hcg⟩ := exists_contMDiffOn_extension_of_local
    ((isCompact_Icc.prod isCompact_singleton).union
      ((isCompact_closedBall _ _).union (isCompact_closedBall _ _)) : IsCompact K) g P hP hloc
  have hQ₀ : ∀ z ∈ Q₀, c z = f₀ z ∧
      differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) c z = differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f₀ z := fun z hz => by
    simpa [g, P, hz] using hcg z (.inr (.inl hz))
  have hQ₁ : ∀ z ∈ Q₁, c z = f₁ z ∧
      differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) c z = differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f₁ z := fun z hz => by
    simpa [g, P, hdisj z hz, hz] using hcg z (.inr (.inr hz))
  have hgood : ∀ z ∈ K, Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) c z) ∧
      (IsPositiveMapAt c z ↔ σ) := by
    intro z hz
    by_cases hz₀ : z ∈ Q₀
    · obtain ⟨h1, h2⟩ := hQ₀ z hz₀
      unfold IsPositiveMapAt
      rw [h1, h2]
      exact hf₀' z (closedBall_subset_ball hη₀ hz₀)
    by_cases hz₁ : z ∈ Q₁
    · obtain ⟨h1, h2⟩ := hQ₁ z hz₁
      unfold IsPositiveMapAt
      rw [h1, h2]
      exact hf₁' z (closedBall_subset_ball hη₁ hz₁)
    obtain ⟨h1, h2⟩ := hcg z hz
    simp only [g, P, hz₀, hz₁, if_false, mem_ofPred_eq] at h1 h2
    obtain ⟨h2, h3⟩ := h2
    rw [← h2, ← h1] at h3
    have hind : LinearIndependent ℝ ![differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) c z (1, 0),
        differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) c z (0, 1)] := LinearIndependent.pair_iff.2 fun a b hab => by
      obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 (linearIndependent_of_isPositiveFrame h3) a
        (b / s) (by rw [smul_smul, div_mul_cancel₀ _ hs]; exact hab)
      exact ⟨ha, (div_eq_zero_iff.1 hb).resolve_right hs⟩
    refine ⟨bijective_differential_plane hind, ?_⟩
    rw [isPositiveFrame_smul_right_iff hind hs] at h3
    exact h3.trans hsσ
  refine ⟨interior {z | z ∈ O ∧ Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) c z) ∧
      (IsPositiveMapAt c z ↔ σ)}, c, isOpen_interior,
    fun u hu => mem_interior_iff_mem_nhds.2 ?_, hc.mono fun z hz => (interior_subset hz).1,
    fun z hz => (interior_subset hz).2, fun u hu => ?_, fun z hz => (hQ₀ z hz).1,
    fun z hz => (hQ₁ z hz).1⟩
  · have hz : ((u, 0) : ℝ × ℝ) ∈ K := .inl ⟨hu, rfl⟩
    filter_upwards [hO.mem_nhds (hKO hz),
      eventually_isPositiveMapAt_iff hO hc (hKO hz) (hgood _ hz).1] with w hw ⟨hb, hs'⟩
    exact ⟨hw, hb, hs'.trans (hgood _ hz).2⟩
  · by_cases hu₀ : ((u, 0) : ℝ × ℝ) ∈ Q₀
    · rw [(hQ₀ _ hu₀).1]
      refine hax₀ u (lt_of_le_of_lt ?_ hη₀)
      simpa [Q₀, Prod.dist_eq, hη.le] using hu₀
    by_cases hu₁ : ((u, 0) : ℝ × ℝ) ∈ Q₁
    · rw [(hQ₁ _ hu₁).1]
      refine hax₁ u (lt_of_le_of_lt ?_ hη₁)
      simpa [Q₁, Prod.dist_eq, Real.dist_eq, hη.le] using hu₁
    simpa [g, hu₀, hu₁] using (hcg (u, 0) (.inl ⟨hu, rfl⟩)).1

namespace SurfaceLink

variable {L : SurfaceLink S}

/-- A strip along the edge that leaves the parameter `p` in the direction `δ` and has length `ℓ`:
its axis is the edge, near its ends it is given by the coordinates `ψ₀` and `ψ₁` at the crossings
with the transverse factors `ε₀` and `ε₁`, it has one sign, and the projection meets it only on
the axis and on the two strands across its ends. -/
structure IsEdgeStrip (L : SurfaceLink S) (p : Fin L.numComponents × ℝ) (δ ℓ ε₀ ε₁ : ℝ)
    (ψ₀ ψ₁ c : ℝ × ℝ → S.carrier) (r : ℝ) : Prop where
  pos : 0 < r
  two_mul_lt : 2 * r < ℓ
  smoothOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ c (edgeRect ℓ r)
  bijective : ∀ z ∈ edgeRect ℓ r, Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) c z)
  axis : ∀ u ∈ Ioo (-r) (ℓ + r), c (u, 0) = L.shadow p.1 (p.2 + δ * u)
  start : ∀ z ∈ ball (0 : ℝ × ℝ) r, c z = ψ₀ (δ * z.1, ε₀ * z.2)
  finish : ∀ z ∈ ball (0 : ℝ × ℝ) r, c (ℓ + z.1, z.2) = ψ₁ (δ * z.1, ε₁ * z.2)
  sign : ∀ z ∈ edgeRect ℓ r, ∀ w ∈ edgeRect ℓ r, IsPositiveMapAt c z ↔ IsPositiveMapAt c w
  eq_shadow : ∀ z ∈ edgeRect ℓ r, ∀ x, L.shadow x.1 x.2 = c z →
    (z.2 = 0 ∧ SameParam x (p.1, p.2 + δ * z.1)) ∨ z.1 = 0 ∨ z.1 = ℓ

/-- A strip with a smaller width. -/
theorem IsEdgeStrip.mono {p : Fin L.numComponents × ℝ} {δ ℓ ε₀ ε₁ r r' : ℝ}
    {ψ₀ ψ₁ c : ℝ × ℝ → S.carrier} (h : L.IsEdgeStrip p δ ℓ ε₀ ε₁ ψ₀ ψ₁ c r) (h0 : 0 < r')
    (hle : r' ≤ r) : L.IsEdgeStrip p δ ℓ ε₀ ε₁ ψ₀ ψ₁ c r' :=
  ⟨h0, by linarith [h.two_mul_lt], h.smoothOn.mono (edgeRect_mono hle),
    fun z hz => h.bijective z (edgeRect_mono hle hz),
    fun u hu => h.axis u (Ioo_subset_Ioo (neg_le_neg hle) (by linarith) hu),
    fun z hz => h.start z (ball_subset_ball hle hz),
    fun z hz => h.finish z (ball_subset_ball hle hz),
    fun z hz w hw => h.sign z (edgeRect_mono hle hz) w (edgeRect_mono hle hw),
    fun z hz => h.eq_shadow z (edgeRect_mono hle hz)⟩

/-- An edge without interior double points whose ends differ is embedded. -/
theorem injOn_edge {p : Fin L.numComponents × ℝ} {δ ℓ : ℝ} (hδ : δ = 1 ∨ δ = -1) (hℓ1 : ℓ ≤ 1)
    (hno : ∀ u ∈ Ioo 0 ℓ, ¬L.IsDoublePoint (p.1, p.2 + δ * u))
    (hne : L.shadow p.1 p.2 ≠ L.shadow p.1 (p.2 + δ * ℓ)) :
    InjOn (fun u => L.shadow p.1 (p.2 + δ * u)) (Icc 0 ℓ) := by
  intro u hu u' hu' he
  simp only at he
  have hδ0 : δ ≠ 0 := by rcases hδ with rfl | rfl <;> norm_num
  by_contra hne'
  have hcases : (u = 0 ∨ u = ℓ) ∧ (u' = 0 ∨ u' = ℓ) := by
    by_cases hsame : SameParam (p.1, p.2 + δ * u) (p.1, p.2 + δ * u')
    · obtain ⟨-, k, hk⟩ := hsame
      simp only at hk
      have h1 : δ * (u' - u) = k := by linarith
      have h2 : |δ * (u' - u)| = |u' - u| := by rcases hδ with rfl | rfl <;> simp [abs_sub_comm]
      have hk0 : k ≠ 0 := fun h => by
        rw [h, Int.cast_zero, mul_eq_zero] at h1
        exact hne' (sub_eq_zero.1 (h1.resolve_left hδ0)).symm
      have h3 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
      rw [← h1, h2] at h3
      rcases le_total u u' with h | h
      · rw [abs_of_nonneg (sub_nonneg.2 h)] at h3
        exact ⟨.inl (by linarith [hu.1, hu'.2]), .inr (by linarith [hu.1, hu'.2])⟩
      · rw [abs_of_nonpos (sub_nonpos.2 h)] at h3
        exact ⟨.inr (by linarith [hu.2, hu'.1]), .inl (by linarith [hu.2, hu'.1])⟩
    have hd : ∀ a b : ℝ, L.shadow p.1 (p.2 + δ * a) = L.shadow p.1 (p.2 + δ * b) →
        ¬SameParam (p.1, p.2 + δ * a) (p.1, p.2 + δ * b) → a ∈ Icc 0 ℓ → a = 0 ∨ a = ℓ := by
      intro a b he' hne'' ha
      by_contra! h
      refine hno a ⟨ha.1.lt_of_ne' h.1, ha.2.lt_of_ne h.2⟩
        ⟨(p.1, Int.fract (p.2 + δ * b)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
          fun hs => hne'' (SameParam.symm
            ((L.sameParam_fract (p.1, p.2 + δ * b)).symm.trans hs)),
          (L.shadow_eq_of_sameParam (L.sameParam_fract (p.1, p.2 + δ * b))).trans he'.symm⟩
    exact ⟨hd u u' he hsame hu, hd u' u he.symm (fun h => hsame h.symm) hu'⟩
  obtain ⟨rfl | rfl, rfl | rfl⟩ := hcases
  · exact hne' rfl
  · exact hne (by simpa using he)
  · exact hne (by simpa using he.symm)
  · exact hne' rfl

/-- Near an interior point of an edge nothing else of the projection is seen in coordinates whose
axis is the edge. -/
theorem eventually_edge_clear {p : Fin L.numComponents × ℝ} {δ ℓ : ℝ} (hδ : δ = 1 ∨ δ = -1)
    {W : Set (ℝ × ℝ)} {c : ℝ × ℝ → S.carrier} (hW : IsOpen W)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ c W)
    (hax : ∀ u ∈ Icc (0 : ℝ) ℓ, c (u, 0) = L.shadow p.1 (p.2 + δ * u))
    (hno : ∀ u ∈ Ioo 0 ℓ, ¬L.IsDoublePoint (p.1, p.2 + δ * u)) {u : ℝ} (hu : u ∈ Ioo 0 ℓ)
    (huW : (u, (0 : ℝ)) ∈ W) (hb : Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) c (u, 0))) :
    ∀ᶠ z in 𝓝 ((u, 0) : ℝ × ℝ), ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, L.shadow j t = c z →
      z.2 = 0 ∧ SameParam (j, t) (p.1, p.2 + δ * z.1) := by
  have hcat := hc.contMDiffAt (hW.mem_nhds huW)
  obtain ⟨N, hN, hNinj⟩ := exists_injOn_nhds_of_bijective_mfderiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓡 2)
    (f := c) (hcat.of_le (by simp)) hb
  refine eventually_forall_of_shadow_eq hcat.continuousAt hN hNinj
    (fun z x => z.2 = 0 ∧ SameParam x (p.1, p.2 + δ * z.1)) fun x hx => ?_
  rw [hax u (Ioo_subset_Icc_self hu)] at hx
  obtain ⟨hi, k, hk⟩ : SameParam x (p.1, p.2 + δ * u) := by
    by_contra hne
    exact hno u hu ⟨(x.1, Int.fract x.2), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      fun hsame => hne ((L.sameParam_fract x).symm.trans hsame),
      (L.shadow_eq_of_sameParam (L.sameParam_fract x)).trans hx⟩
  simp only at hi hk
  have hδδ : δ * δ = 1 := by rcases hδ with rfl | rfl <;> norm_num
  have hat : δ * (x.2 + k - p.2) = u := by
    rw [← hk, add_sub_cancel_left, ← mul_assoc, hδδ, one_mul]
  refine ⟨fun t => (δ * (t + k - p.2), 0),
    Continuous.tendsto' (by fun_prop) _ _ (by rw [hat]), ?_⟩
  have hto : Tendsto (fun t => δ * (t + k - p.2)) (𝓝 x.2) (𝓝 u) :=
    Continuous.tendsto' (by fun_prop) _ _ hat
  filter_upwards [hto.eventually (Ioo_mem_nhds hu.1 hu.2)] with t ht
  have heq : p.2 + δ * (δ * (t + k - p.2)) = t + k := by rw [← mul_assoc, hδδ, one_mul]; ring
  refine ⟨?_, rfl, hi, k, heq⟩
  rw [hax _ (Ioo_subset_Icc_self ht), heq, hi, L.shadow_add_int]

/-- An edge between two crossings has a strip. Its far transverse factor agrees with the near
one exactly when the two crossings, read with the edge first, have one sign. If the crossings
differ, the strip is embedded. -/
theorem IsGeneric.exists_isEdgeStrip (hL : L.IsGeneric) {p q₀ q₁ : Fin L.numComponents × ℝ}
    {δ ℓ ε₀ r₀ r₁ : ℝ} {ψ₀ ψ₁ : ℝ × ℝ → S.carrier} (hδ : δ = 1 ∨ δ = -1) (hε₀ : ε₀ = 1 ∨ ε₀ = -1)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (h₀ : L.IsCrossingMap p q₀ ψ₀ r₀)
    (h₁ : L.IsCrossingMap (p.1, p.2 + δ * ℓ) q₁ ψ₁ r₁)
    (hno : ∀ u ∈ Ioo 0 ℓ, ¬L.IsDoublePoint (p.1, p.2 + δ * u)) :
    ∃ c r ε₁, r ≤ r₀ ∧ r ≤ r₁ ∧ (ε₁ = 1 ∨ ε₁ = -1) ∧
      (ε₁ = ε₀ ↔ (IsPositiveMapAt ψ₀ 0 ↔ IsPositiveMapAt ψ₁ 0)) ∧
      L.IsEdgeStrip p δ ℓ ε₀ ε₁ ψ₀ ψ₁ c r ∧
      (L.shadow p.1 p.2 ≠ L.shadow p.1 (p.2 + δ * ℓ) → InjOn c (edgeRect ℓ r)) := by
  classical
  obtain ⟨ε₁, hε₁, hrule⟩ : ∃ ε₁ : ℝ, (ε₁ = 1 ∨ ε₁ = -1) ∧
      (ε₁ = ε₀ ↔ (IsPositiveMapAt ψ₀ 0 ↔ IsPositiveMapAt ψ₁ 0)) := by
    by_cases h : IsPositiveMapAt ψ₀ 0 ↔ IsPositiveMapAt ψ₁ 0
    · exact ⟨ε₀, hε₀, by simp [h]⟩
    · refine ⟨-ε₀, hε₀.symm.imp (fun e => by simp [e]) (fun e => by simp [e]), ?_⟩
      simpa [h] using by rcases hε₀ with rfl | rfl <;> norm_num
  have hδ0 : δ ≠ 0 := by rcases hδ with rfl | rfl <;> norm_num
  have habs : ∀ {a : ℝ}, (a = 1 ∨ a = -1) → ∀ x : ℝ, |a * x| = |x| := fun ha x => by
    rcases ha with rfl | rfl <;> simp
  have hmem : ∀ {e c : ℝ}, (e = 1 ∨ e = -1) → ∀ {r : ℝ} {z : ℝ × ℝ},
      z ∈ ball ((c, 0) : ℝ × ℝ) r ↔ (δ * (z.1 - c), e * z.2) ∈ ball (0 : ℝ × ℝ) r := by
    intro e c he r z
    rw [mem_ball_zero_prod, habs hδ, habs he]
    simp [Prod.dist_eq, Real.dist_eq]
  have hgerm : ∀ {e c : ℝ} {p' q : Fin L.numComponents × ℝ} {ψ : ℝ × ℝ → S.carrier} {r : ℝ},
      (e = 1 ∨ e = -1) → L.IsCrossingMap p' q ψ r →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun z => ψ (δ * (z.1 - c), e * z.2))
          (ball ((c, 0) : ℝ × ℝ) r) ∧
        ∀ z ∈ ball ((c, 0) : ℝ × ℝ) r,
          Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun y => ψ (δ * (y.1 - c), e * y.2)) z) ∧
          (IsPositiveMapAt (fun y => ψ (δ * (y.1 - c), e * y.2)) z ↔
            (IsPositiveMapAt ψ 0 ↔ 0 < δ * e)) := by
    intro e c p' q ψ r he hψ
    have hT : ContDiff ℝ ∞ fun z : ℝ × ℝ => (δ * (z.1 - c), e * z.2) := by fun_prop
    refine ⟨hψ.smoothOn.comp hT.contMDiff.contMDiffOn fun z hz => (hmem he).1 hz, fun z hz => ?_⟩
    obtain ⟨hb, hs⟩ := isPositiveMapAt_comp_diag (a := δ) (b := e) (c := c) (f := ψ)
      (mul_ne_zero hδ0 (by rcases he with rfl | rfl <;> norm_num))
      ((hψ.smoothOn.contMDiffAt (isOpen_ball.mem_nhds ((hmem he).1 hz))).mdifferentiableAt
        (by simp)) (hψ.bijective _ ((hmem he).1 hz))
    exact ⟨hb, by rw [hs, isPositiveMapAt_iff_of_isPreconnected isOpen_ball hψ.smoothOn subset_rfl
      (convex_ball _ _).isPreconnected hψ.bijective ((hmem he).1 hz) (mem_ball_self hψ.pos)]⟩
  obtain ⟨hf₀, hf₀'⟩ := hgerm (c := 0) hε₀ h₀
  obtain ⟨hf₁, hf₁'⟩ := hgerm (c := ℓ) hε₁ h₁
  have hσ : (IsPositiveMapAt ψ₁ 0 ↔ 0 < δ * ε₁) ↔ (IsPositiveMapAt ψ₀ 0 ↔ 0 < δ * ε₀) := by
    by_cases h : ε₁ = ε₀
    · rw [h, hrule.1 h]
    · have hneg : ε₁ = -ε₀ := by
        rcases hε₁ with e | e <;> rcases hε₀ with e' | e' <;>
          first
          | exact absurd (e.trans e'.symm) h
          | linarith
      have hpos : 0 < δ * ε₁ ↔ ¬0 < δ * ε₀ := by
        rw [hneg]; rcases hδ with rfl | rfl <;> rcases hε₀ with rfl | rfl <;> norm_num
      have := mt hrule.2 h
      rw [hpos]
      tauto
  set γ : ℝ → S.carrier := fun u => L.shadow p.1 (p.2 + δ * u) with hγdef
  have hγ : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ γ := (L.contMDiff_shadow p.1).comp
    (show ContDiff ℝ ∞ fun u : ℝ => p.2 + δ * u by fun_prop).contMDiff
  have hγne : ∀ u, (curveVelocity (𝓡 2) γ u : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun u => by
    rw [show (curveVelocity (𝓡 2) γ u : EuclideanSpace ℝ (Fin 2)) =
        δ • L.shadowVelocity p.1 (p.2 + δ * u) from ?_]
    · exact smul_ne_zero hδ0 (hL.immersed _ _)
    · refine (curveVelocity_comp (γ := L.shadow p.1) (h := fun u => p.2 + δ * u)
        ((L.contMDiff_shadow p.1 _).mdifferentiableAt (by simp)) (by fun_prop)).trans ?_
      rw [show deriv (fun u => p.2 + δ * u) u = δ by simp]
      rfl
  set η := min (min r₀ r₁) (ℓ / 2) / 2 with hη
  have hη0 : 0 < η := half_pos (lt_min (lt_min h₀.pos h₁.pos) (half_pos hℓ))
  have hηr₀ : η < r₀ := by
    linarith [min_le_left (min r₀ r₁) (ℓ / 2), min_le_left r₀ r₁, h₀.pos]
  have hηr₁ : η < r₁ := by
    linarith [min_le_left (min r₀ r₁) (ℓ / 2), min_le_right r₀ r₁, h₁.pos]
  have hηℓ : 4 * η ≤ ℓ := by linarith [min_le_right (min r₀ r₁) (ℓ / 2)]
  obtain ⟨W, c, hW, hsegW, hc, hgood, hseg, hQ₀, hQ₁⟩ := exists_signedStrip hγ hγne hη0 hηr₀
    hηr₁ hηℓ (f₀ := fun z => ψ₀ (δ * (z.1 - 0), ε₀ * z.2)) hf₀ hf₀'
    (fun u hu => by
      simp only [hγdef, sub_zero, mul_zero]
      exact h₀.left _ (by rwa [habs hδ]))
    (f₁ := fun z => ψ₁ (δ * (z.1 - ℓ), ε₁ * z.2)) hf₁
    (fun z hz => ⟨(hf₁' z hz).1, (hf₁' z hz).2.trans hσ⟩)
    (fun u hu => by
      simp only [hγdef, mul_zero]
      rw [h₁.left _ (by rwa [habs hδ])]
      congr 1
      ring)
  -- clearance and injectivity
  have hclear : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ u ∈ Icc (η / 2) (ℓ - η / 2),
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, L.shadow j t = c (u, v) →
        v = 0 ∧ SameParam (j, t) (p.1, p.2 + δ * u) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => by
      have huI : u ∈ Ioo 0 ℓ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have huW := hsegW u (Ioo_subset_Icc_self huI)
      exact ((continuous_snd.prodMk continuous_fst).tendsto ((0 : ℝ), u)).eventually
        (eventually_edge_clear hδ hW hc hseg hno huI huW (hgood _ huW).1)
  obtain ⟨r₂, hr₂, hclear'⟩ := Metric.eventually_nhds_iff.1 hclear
  obtain ⟨W', hW', hW'K, hW'inj⟩ : ∃ W' : Set (ℝ × ℝ), IsOpen W' ∧
      (∀ u ∈ Icc (0 : ℝ) ℓ, (u, (0 : ℝ)) ∈ W') ∧
      (L.shadow p.1 p.2 ≠ L.shadow p.1 (p.2 + δ * ℓ) → InjOn c W') := by
    by_cases hne : L.shadow p.1 p.2 = L.shadow p.1 (p.2 + δ * ℓ)
    · exact ⟨univ, isOpen_univ, fun _ _ => mem_univ _, fun h => absurd hne h⟩
    have hinj : InjOn c (Icc (0 : ℝ) ℓ ×ˢ ({0} : Set ℝ)) := by
      rintro ⟨u, _⟩ ⟨hu, rfl⟩ ⟨u', _⟩ ⟨hu', rfl⟩ he
      rw [hseg u hu, hseg u' hu'] at he
      exact Prod.ext (injOn_edge hδ hℓ1 hno hne hu hu' he) rfl
    have hat : ∀ z ∈ Icc (0 : ℝ) ℓ ×ˢ ({0} : Set ℝ),
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ c z ∧
          Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) c z) := by
      rintro ⟨u, _⟩ ⟨hu, rfl⟩
      exact ⟨hc.contMDiffAt (hW.mem_nhds (hsegW u hu)), (hgood _ (hsegW u hu)).1⟩
    obtain ⟨W', hW', hsub, hWinj⟩ := hinj.exists_isOpen_superset
      (isCompact_Icc.prod isCompact_singleton) (fun z hz => (hat z hz).1.continuousAt)
      (fun z hz => exists_injOn_nhds_of_bijective_mfderiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓡 2) (f := c)
        ((hat z hz).1.of_le (by simp)) (hat z hz).2)
    exact ⟨W', hW', fun u hu => hsub ⟨hu, rfl⟩, fun _ => hWinj⟩
  obtain ⟨r₃, hr₃, hrW⟩ := exists_edgeRect_subset hℓ.le (hW.inter hW')
    fun u hu => ⟨hsegW u hu, hW'K u hu⟩
  set r := min (min r₂ r₃) (η / 2)
  have hr : 0 < r := lt_min (lt_min hr₂ hr₃) (half_pos hη0)
  have hrη : r ≤ η / 2 := min_le_right _ _
  have hr2 : r ≤ r₂ := (min_le_left _ _).trans (min_le_left _ _)
  have hrect : edgeRect ℓ r ⊆ W ∩ W' :=
    (edgeRect_mono ((min_le_left _ _).trans (min_le_right _ _))).trans hrW
  have hstart : ∀ z : ℝ × ℝ, |z.1| ≤ η → |z.2| ≤ η → c z = ψ₀ (δ * z.1, ε₀ * z.2) :=
    fun z h1 h2 => by
      rw [hQ₀ z (mem_closedBall_zero_iff.2 (norm_prod_le_iff.2 ⟨h1, h2⟩))]
      simp
  have hfinish : ∀ z : ℝ × ℝ, |z.1 - ℓ| ≤ η → |z.2| ≤ η →
      c z = ψ₁ (δ * (z.1 - ℓ), ε₁ * z.2) := fun z h1 h2 =>
    hQ₁ z (mem_closedBall.2 (by simpa [Prod.dist_eq, Real.dist_eq] using ⟨h1, h2⟩))
  refine ⟨c, r, ε₁, by linarith, by linarith, hε₁, hrule,
    ⟨hr, by linarith, hc.mono fun z hz => (hrect hz).1,
      fun z hz => (hgood z (hrect hz).1).1, fun u hu => ?_, fun z hz => ?_, fun z hz => ?_,
      fun z hz w hw => (hgood z (hrect hz).1).2.trans (hgood w (hrect hw).1).2.symm,
      fun z hz x hx => ?_⟩,
    fun hne => (hW'inj hne).mono fun z hz => (hrect hz).2⟩
  · by_cases hu₀ : |u| ≤ η
    · rw [hstart (u, 0) hu₀ (by simpa using hη0.le)]
      simpa using h₀.left _ (by rw [habs hδ]; linarith)
    by_cases hu₁ : |u - ℓ| ≤ η
    · rw [hfinish (u, 0) hu₁ (by simpa using hη0.le)]
      simp only [mul_zero]
      rw [h₁.left _ (by rw [habs hδ]; linarith)]
      congr 1
      ring
    refine hseg u ⟨?_, ?_⟩
    · by_contra! h
      exact hu₀ (abs_le.2 ⟨by linarith [hu.1], by linarith⟩)
    · by_contra! h
      exact hu₁ (abs_le.2 ⟨by linarith, by linarith [hu.2]⟩)
  · obtain ⟨h1, h2⟩ := mem_ball_zero_prod.1 hz
    exact hstart z (by linarith) (by linarith)
  · obtain ⟨h1, h2⟩ := mem_ball_zero_prod.1 hz
    rw [hfinish (ℓ + z.1, z.2) (by rw [add_sub_cancel_left]; linarith) (by linarith),
      add_sub_cancel_left]
  · obtain ⟨⟨ha, hb⟩, hc2, hd2⟩ := hz
    have hz2 : |z.2| < r := abs_lt.2 ⟨hc2, hd2⟩
    rcases lt_or_ge z.1 (η / 2) with hlo | hlo
    · have hz1 : |z.1| < η := abs_lt.2 ⟨by linarith, by linarith⟩
      rw [hstart z hz1.le (by linarith)] at hx
      rcases h₀.eq_shadow _ (mem_ball_zero_prod.2 (by
          simp only [habs hδ, habs hε₀]
          exact ⟨by linarith, by linarith⟩)) x hx with
        ⟨h1, h2⟩ | ⟨h1, -⟩
      · exact .inl ⟨(mul_eq_zero.1 h1).resolve_left (by rcases hε₀ with rfl | rfl <;> simp), h2⟩
      · exact .inr (.inl ((mul_eq_zero.1 h1).resolve_left (hδ0)))
    rcases lt_or_ge (ℓ - η / 2) z.1 with hhi | hhi
    · have hz1 : |z.1 - ℓ| < η := abs_lt.2 ⟨by linarith, by linarith⟩
      rw [hfinish z hz1.le (by linarith)] at hx
      rcases h₁.eq_shadow _ (mem_ball_zero_prod.2 (by
          simp only [habs hδ, habs hε₁]
          exact ⟨by linarith, by linarith⟩)) x hx with
        ⟨h1, h2⟩ | ⟨h1, -⟩
      · refine .inl ⟨(mul_eq_zero.1 h1).resolve_left (by rcases hε₁ with e | e <;> simp [e]), ?_⟩
        simpa [show p.2 + δ * ℓ + δ * (z.1 - ℓ) = p.2 + δ * z.1 by ring] using h2
      · refine .inr (.inr ?_)
        have := (mul_eq_zero.1 h1).resolve_left (hδ0)
        linarith
    obtain ⟨h1, h2⟩ := hclear' (y := z.2) (by rw [Real.dist_eq, sub_zero]; linarith) z.1
      ⟨hlo, hhi⟩ x.1 (Int.fract x.2) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      ((L.shadow_eq_of_sameParam (L.sameParam_fract x)).trans hx)
    exact .inl ⟨h1, (L.sameParam_fract x).symm.trans h2⟩

end SurfaceLink

end Canon

end
