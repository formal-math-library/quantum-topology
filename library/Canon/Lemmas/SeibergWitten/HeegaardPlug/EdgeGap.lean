/-
The difference of two holomorphic discs near the edges of the strip.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.ShiftProduct
import Canon.Lemmas.FloerAnalysis.NearbyStrips.Basic
import Canon.Lemmas.FloerAnalysis.NearbyStrips.RealEdge
import Canon.Lemmas.FloerAnalysis.NearbyStrips.TupleMotion
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NarrowEdge

/-!
# Differences at the edges

Near an edge of the strip the points of a holomorphic disc are in the collars of the curves. So a
tuple near the disc is given by the coordinates of its points in the collars, and also by a chart
family along the disc. We compare its differences from the disc in these coordinates: they are of
the same size, and near the edge this is true of their imaginary parts, too.

## Main result

* `SeibergWitten.HeegaardPlug.exists_norm_gap_collar_le`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.NearbyStrips
open FloerAnalysis.TorusChart FloerAnalysis.TR HeegaardFloer Metric Set SymmetricProductSpace
open Topology
open HeegaardFloer.CurveFamily (IsCurveFamily)
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Near a compact set a property that depends on a bound holds with one bound. -/
private theorem exists_forall_dist_lt {X : Type*} [PseudoMetricSpace X] {s : Set X}
    (hs : IsCompact s) {p : ℝ → X → Prop} (hp : ∀ K K' x, K ≤ K' → p K x → p K' x)
    (h : ∀ x ∈ s, ∃ K, ∀ᶠ y in 𝓝 x, p K y) :
    ∃ K, ∃ ε > 0, ∀ x ∈ s, ∀ y, dist y x < ε → p K y := by
  obtain ⟨K, hK⟩ : ∃ K, ∀ᶠ y in 𝓝ˢ s, p K y := by
    refine hs.induction_on (p := fun s => ∃ K, ∀ᶠ y in 𝓝ˢ s, p K y) ⟨0, by simp⟩
      (fun s t hst ⟨K, hK⟩ => ⟨K, hK.filter_mono (nhdsSet_mono hst)⟩)
      (fun s t ⟨K, hK⟩ ⟨K', hK'⟩ => ⟨max K K', ?_⟩) fun x hx => ?_
    · rw [nhdsSet_union]
      exact eventually_sup.2 ⟨hK.mono fun y => hp _ _ y (le_max_left _ _),
        hK'.mono fun y => hp _ _ y (le_max_right _ _)⟩
    · obtain ⟨K, hK⟩ := h x hx
      exact ⟨{y | ∀ᶠ z in 𝓝 y, p K z}, nhdsWithin_le_nhds hK.eventually_nhds, K,
        eventually_nhdsSet_iff_forall.2 fun y hy => hy⟩
  obtain ⟨ε, hε, h⟩ := (hasBasis_nhdsSet_thickening hs).mem_iff.1 hK
  exact ⟨K, ε, hε, fun x hx y hy => h (mem_thickening_iff.2 ⟨x, hx, hy⟩)⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {g : ℕ} {Tα Tβ : Set (SymmetricProductSpace S g)} {x y : SymmetricProductSpace S g}
  {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}

/-- Bookkeeping: the tuple `q.1.2` of coordinates moves by `q.2`, at the distance `q.1.1.1` from the
edge and at the time `q.1.1.2`. These are the bounds for the motion in the chart family, with the
constant `K`. -/
private structure IsEdgeBound (Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ)
    (W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)) (σ : ℝ) (P : Fin g → ℂ → S) (C K : ℝ)
    (q : ((ℝ × ℝ) × (Fin g → ℂ)) × (Fin g → ℂ)) : Prop where
  mem (m : Fin g → ℂ) (hm : m = 0 ∨ m = q.2) :
    ((1 / 2 + σ * (1 / 2 - q.1.1.1), q.1.1.2),
      SymmetricProductSpace.mk fun i => P i ((q.1.2 + m) i)) ∈ W
  injective : Function.Injective fun i => P i (q.1.2 i)
  norm_le (hq : ‖coordIm g q.1.2‖ ≤ C * |q.1.1.1|) :
    let v := Ψ ((1 / 2 + σ * (1 / 2 - q.1.1.1), q.1.1.2),
      SymmetricProductSpace.mk fun i => P i ((q.1.2 + q.2) i)) -
        Ψ ((1 / 2 + σ * (1 / 2 - q.1.1.1), q.1.1.2),
          SymmetricProductSpace.mk fun i => P i (q.1.2 i))
    ‖v‖ ≤ K * ‖q.2‖ ∧ ‖q.2‖ ≤ K * ‖v‖ ∧
      ‖coordIm g v‖ ≤ K * (‖coordIm g q.2‖ + |q.1.1.1| * ‖q.2‖)

omit [RiemannSurface S] [Nonempty S] in
/-- The points of a tuple on the curves are different. -/
private theorem injective_of_coordIm_eq_zero {e : Fin g → Circle → S} (he : IsCurveFamily e)
    {w δ : ℝ} {P : Fin g → ℂ → S} (hP : ∀ i, IsCollar (range (e i)) w δ (P i)) {z : Fin g → ℂ}
    (hz : coordIm g z = 0) (hzδ : ∀ i, |(z i).im| < δ) : Function.Injective fun i => P i (z i) :=
  fun i j hij => by
    replace hij : P i (z i) = P j (z j) := hij
    have h1 (i : Fin g) := ((hP i).mem_iff _ (hzδ i)).2 (coordIm_eq_zero_iff.1 hz i)
    by_contra hne
    exact disjoint_left.1 (he.disjoint hne) (h1 i) (hij ▸ h1 j)

/-- The bounds near a point of the edge. -/
private theorem exists_isEdgeBound (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {e : Fin g → Circle → S}
    (he : IsCurveFamily e) {w δ : ℝ} {P : Fin g → ℂ → S}
    (hP : ∀ i, IsCollar (range (e i)) w δ (P i)) {σ : ℝ}
    (hedge : ∀ t, ∀ v ∈ ball (0 : Fin g → ℂ) ρ, Φ ((1 / 2 + σ * (1 / 2), t), v) ∈
      torus (range ∘ e) ↔ v ∈ realVectors g) {t₀ : ℝ} {z₀ v₀ : Fin g → ℂ}
    (hz₀ : coordIm g z₀ = 0) (hz₀δ : ∀ i, |(z₀ i).im| < δ) (hv₀ : v₀ ∈ ball 0 ρ)
    (hv₀V : ((1 / 2 + σ * (1 / 2), t₀), v₀) ∈ V) (h0 : Φ ((1 / 2 + σ * (1 / 2), t₀), v₀) =
      SymmetricProductSpace.mk fun i => P i (z₀ i)) (C : ℝ) :
    ∃ K : ℝ, ∀ᶠ q in 𝓝 (((0, t₀), z₀), 0), IsEdgeBound Ψ W σ P C K q := by
  let pos (p : ℝ × ℝ) : ℝ × ℝ := (1 / 2 + σ * (1 / 2 - p.1), p.2)
  let E (z : Fin g → ℂ) : SymmetricProductSpace S g := SymmetricProductSpace.mk fun i => P i (z i)
  let G (x : (ℝ × ℝ) × (Fin g → ℂ)) : Fin g → ℂ := Ψ (pos x.1, E x.2)
  have hpos : pos (0, t₀) = (1 / 2 + σ * (1 / 2), t₀) := by simp [pos]
  have hW : (pos (0, t₀), E z₀) ∈ W ∧ G ((0, t₀), z₀) = v₀ := by
    have h1 := h.left_inv _ hv₀V
    rw [h0] at h1
    simpa only [G, hpos] using h1
  -- the map is smooth
  have hPs (i : Fin g) {z : ℂ} (hz : |z.im| < δ) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P i) z := by
    refine (hP i).contMDiffOn.contMDiffAt (IsOpen.mem_nhds ?_ hz)
    exact isOpen_lt (by fun_prop) continuous_const
  have hE : ContMDiffAt 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, Fin g → ℂ) ∞ E z₀ :=
    contMDiffAt_mk fun i => (hPs i (hz₀δ i)).comp (f := fun z : Fin g → ℂ => z i) z₀
      (contDiff_apply ℝ ℂ i).contMDiff.contMDiffAt
  have hG : ContDiffAt ℝ ∞ G ((0, t₀), z₀) := by
    have h1 : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (Fin g → ℂ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin g → ℂ)) ∞
        (fun x : (ℝ × ℝ) × (Fin g → ℂ) => (pos x.1, E x.2)) ((0, t₀), z₀) := by
      refine ContMDiffAt.prodMk ?_ ?_
      · exact ContDiff.contMDiff (by fun_prop) |>.contMDiffAt
      · exact hE.comp (f := fun x : (ℝ × ℝ) × (Fin g → ℂ) => x.2) ((0, t₀), z₀)
          contDiff_snd.contMDiff.contMDiffAt
    exact ((h.contMDiffOn_inverse.contMDiffAt (h.isOpen_target.mem_nhds hW.1)).comp
      ((0, t₀), z₀) h1).contDiffAt
  have hWc : ContinuousAt (fun x : (ℝ × ℝ) × (Fin g → ℂ) => (pos x.1, E x.2)) ((0, t₀), z₀) :=
    ContinuousAt.prodMk (by fun_prop)
      (ContinuousAt.comp (g := E) (f := Prod.snd) hE.continuousAt continuousAt_snd)
  have hWe := hWc.eventually_mem (h.isOpen_target.mem_nhds hW.1)
  have hi : Function.Injective fun i => P i (z₀ i) := injective_of_coordIm_eq_zero he hP hz₀ hz₀δ
  have hie : ∀ᶠ z : Fin g → ℂ in 𝓝 z₀, Function.Injective fun i => P i (z i) := by
    have h1 (i : Fin g) : ContinuousAt (fun z : Fin g → ℂ => P i (z i)) z₀ :=
      ContinuousAt.comp (f := fun z : Fin g → ℂ => z i) (hPs i (hz₀δ i)).continuousAt
        (continuous_apply i).continuousAt
    have h2 (i j : Fin g) : ∀ᶠ z : Fin g → ℂ in 𝓝 z₀, i ≠ j → P i (z i) ≠ P j (z j) := by
      by_cases hij : i = j
      · exact .of_forall fun z h => (h hij).elim
      · exact (((h1 i).ne_iff_eventually_ne (h1 j)).1 fun h => hij (hi h)).mono fun z h _ => h
    filter_upwards [eventually_all.2 fun i => eventually_all.2 (h2 i)] with z hz i j hij
    by_contra hne
    exact hz i j hne hij
  have hr : ∀ᶠ x : ℝ × (Fin g → ℂ) in 𝓝 (t₀, z₀), coordIm g x.2 = 0 →
      coordIm g (G ((0, x.1), x.2)) = 0 := by
    have h1 : ContinuousAt (fun x : ℝ × (Fin g → ℂ) => (((0 : ℝ), x.1), x.2)) (t₀, z₀) := by
      fun_prop
    filter_upwards [h1.eventually hWe, h1.eventually (hG.continuousAt.eventually_mem
      (isOpen_ball.mem_nhds (hW.2 ▸ hv₀)))] with x h2 h3 h4
    rw [coordIm_eq_zero_iff] at h4 ⊢
    refine (hedge x.1 _ h3).1 ?_
    have h5 := (h.right_inv _ h2).2
    simp only [pos, sub_zero] at h5
    simp only [G, pos, sub_zero, h5]
    refine ⟨_, fun i => ((hP i).mem_iff _ ?_).2 (h4 i), rfl⟩
    rw [h4 i, abs_zero]
    exact (abs_nonneg _).trans_lt (hz₀δ i)
  obtain ⟨K₁, h1⟩ := exists_norm_coordIm_sub_le hG hz₀ hr C
  obtain ⟨K₂, h2⟩ := exists_norm_sub_le_of_mk_eq h (fun i => hPs i (hz₀δ i))
    (fun i => (hP i).injective_mfderiv _ (hz₀δ i)) hi hv₀V h0
  refine ⟨max K₁ K₂, ?_⟩
  have h3 : Tendsto (fun q : ((ℝ × ℝ) × (Fin g → ℂ)) × (Fin g → ℂ) => (q.1.1, q.1.2 + q.2))
      (𝓝 (((0, t₀), z₀), 0)) (𝓝 ((0, t₀), z₀)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have h4 : Tendsto (fun q : ((ℝ × ℝ) × (Fin g → ℂ)) × (Fin g → ℂ) => q.1)
      (𝓝 (((0, t₀), z₀), 0)) (𝓝 ((0, t₀), z₀)) := continuous_fst.tendsto _
  have h5 : Tendsto (fun x : (ℝ × ℝ) × (Fin g → ℂ) => (pos x.1, G x)) (𝓝 ((0, t₀), z₀))
      (𝓝 ((1 / 2 + σ * (1 / 2), t₀), v₀)) := by
    rw [← hpos, ← hW.2]
    exact ContinuousAt.prodMk (by fun_prop) hG.continuousAt
  have h6 := (((h5.comp h3).prodMk_nhds (h5.comp h4)).prodMk_nhds
    ((continuous_snd.tendsto _).comp h3 |>.prodMk_nhds ((continuous_snd.tendsto _).comp h4)))
  filter_upwards [h1, h6.eventually h2, h3.eventually hWe, h4.eventually hWe,
    ((continuous_snd.tendsto _).comp h4).eventually hie] with q h1 h2 h7 h8 h9
  refine ⟨?_, h9, fun hq => ?_⟩
  · rintro m (rfl | rfl)
    · rw [add_zero]
      exact h8
    · exact h7
  · obtain ⟨e1, e2⟩ := h1 hq
    have e3 := h2 (h.right_inv _ h7).2 (h.right_inv _ h8).2
    have e4 : ‖(pos q.1.1, G (q.1.1, q.1.2 + q.2)) - (pos q.1.1, G q.1)‖ =
        ‖G (q.1.1, q.1.2 + q.2) - G q.1‖ := by simp [Prod.norm_def]
    replace e3 : ‖q.2‖ ≤ K₂ * ‖G (q.1.1, q.1.2 + q.2) - G q.1‖ := by
      rw [← e4]
      simpa using e3
    exact ⟨e1.trans (by gcongr; exact le_max_left _ _),
      e3.trans (by gcongr; exact le_max_right _ _), e2.trans (by gcongr; exact le_max_left _ _)⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A tuple of different points is given by these points. -/
theorem mk_eq_of_mem_points {z : SymmetricProductSpace S g} {p : Fin g → S}
    (hp : Function.Injective p) (h : ∀ i, p i ∈ points z) : SymmetricProductSpace.mk p = z := by
  refine SymmetricProductSpace.ext (Multiset.eq_of_le_of_card_le
    ((Multiset.le_iff_subset (nodup_points_mk.2 hp)).2 fun q hq => ?_) ?_)
  · obtain ⟨i, rfl⟩ := mem_points_mk.1 hq
    exact h i
  · rw [card_points, card_points]

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The bounds with a larger constant. -/
private theorem IsEdgeBound.mono {σ C K K' : ℝ} {P : Fin g → ℂ → S}
    {q : ((ℝ × ℝ) × (Fin g → ℂ)) × (Fin g → ℂ)} (h : IsEdgeBound Ψ W σ P C K q) (hK : K ≤ K') :
    IsEdgeBound Ψ W σ P C K' q where
  mem := h.mem
  injective := h.injective
  norm_le hq := by
    obtain ⟨h1, h2, h3⟩ := h.norm_le hq
    exact ⟨h1.trans (by gcongr), h2.trans (by gcongr), h3.trans (by gcongr)⟩

/-- The distance from the edge. -/
private theorem norm_edge_sub_le {σ κ ℓ : ℝ} {C : ℕ → ℝ} {ν : ℂ × ℝ → ℂ} {f : ℝ × ℝ → ℂ}
    (hf : IsEdge σ κ ℓ C ν f) (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) (s : ℝ) {r : ℝ} (hr : r ∈ Ico 0 ℓ) :
    ‖f (s, r) - f (s, 0)‖ ≤ C 1 * r := by
  have h0 : IsOpen (univ ×ˢ Ioo (-ℓ) ℓ : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have h1 := (convex_univ.prod (convex_Ioo (-ℓ) ℓ)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := f) (C := C 1) (x := (s, 0)) (y := (s, r)) (fun x hx => (hf.contDiffOn.contDiffAt
      (h0.mem_nhds hx)).differentiableAt (by simp)) (fun x hx => ?_) ⟨mem_univ _, by simpa using hℓ⟩
      ⟨mem_univ _, by linarith [hr.1], hr.2⟩
  · simpa [Prod.norm_def, abs_of_nonneg hr.1, hr.1] using h1
  · rw [← norm_iteratedFDeriv_one]
    refine (hf.norm_iteratedFDeriv_le 0 x.1 x.2 hx.2).trans (mul_le_of_le_one_right
      (hf.nonneg hℓ 1) (Real.exp_le_one_iff.2 ?_))
    nlinarith [abs_nonneg x.1]

variable {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ξ : StripSections g p}

/-- Bookkeeping: for large times the chart family does not depend on the time. -/
private theorem exists_static_time (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (s : ℝ) :
    ∃ t ∈ Icc (-(R + 1)) (R + 1), ∀ a : ℝ,
      (∀ v, ((a, s), v) ∈ V → ((a, t), v) ∈ V ∧ Φ ((a, s), v) = Φ ((a, t), v)) ∧
        ∀ U, ((a, t), U) ∈ W → Ψ ((a, s), U) = Ψ ((a, t), U) := by
  have hR := h.time_nonneg
  suffices h1 : ∃ t ∈ Icc (-(R + 1)) (R + 1), ∀ (a : ℝ) (v : Fin g → ℂ),
      (((a, t), v) ∈ V → ((a, s), v) ∈ V ∧ Φ ((a, t), v) = Φ ((a, s), v)) ∧
      (((a, s), v) ∈ V → ((a, t), v) ∈ V ∧ Φ ((a, s), v) = Φ ((a, t), v)) by
    obtain ⟨t, ht, hst⟩ := h1
    refine ⟨t, ht, fun a => ⟨fun v => (hst a v).2, fun U hU => ?_⟩⟩
    have h5 := h.right_inv _ hU
    have h7 := (hst _ _).1 h5.1
    have h8 := (h.left_inv _ h7.1).2
    rw [← h7.2, h5.2] at h8
    exact h8
  obtain h1 | h1 := lt_or_ge (R + 1) s
  · exact ⟨R + 1, ⟨by linarith, le_rfl⟩, fun a v => ⟨fun h2 => h.static_pos ((a, R + 1), v) s h2
      (by simp) (by linarith), fun h2 => h.static_pos ((a, s), v) _ h2 (by linarith) (by simp)⟩⟩
  obtain h2 | h2 := lt_or_ge s (-(R + 1))
  · exact ⟨-(R + 1), ⟨le_rfl, by linarith⟩, fun a v => ⟨fun h2 => h.static_neg
      ((a, -(R + 1)), v) s h2 (by simp) (by linarith), fun h2 => h.static_neg ((a, s), v) _ h2
      (by linarith) (by simp)⟩⟩
  · exact ⟨s, ⟨h2, h1⟩, fun a v => ⟨fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩⟩⟩

/-- Bookkeeping: a difference at a time at which the chart family is the same. -/
private theorem gap_eq_of_static (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) {a s t : ℝ} (ha : a ∈ Icc 0 1)
    (hst : (∀ v, ((a, s), v) ∈ V → ((a, t), v) ∈ V ∧ Φ ((a, s), v) = Φ ((a, t), v)) ∧
        ∀ U, ((a, t), U) ∈ W → Ψ ((a, s), U) = Ψ ((a, t), U)) {U : SymmetricProductSpace S g}
    (hU : ((a, t), U) ∈ W) : gap Ψ (CR.rep ξ) (fun _ => U) ⟨a, s⟩ =
      Ψ ((a, t), U) - Ψ ((a, t), stripForm u (a, s)) := by
  obtain ⟨⟨r₁, hr₁, hξr⟩, hu⟩ := hξ
  have h1 := hst.1 (CR.rep ξ (a, s)) (h.subset_source ⟨⟨ha, mem_univ _⟩,
    mem_ball_zero_iff.2 ((hξr _).trans_lt hr₁)⟩)
  rw [hu _ ⟨ha, mem_univ _⟩, h1.2, (h.left_inv _ h1.1).2, gap, hst.2 U hU]

/-- The differences at one edge of the strip. -/
private theorem exists_norm_gap_le (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) {e : Fin g → Circle → S}
    (he : IsCurveFamily e) {w δ κ ℓ : ℝ} {P : Fin g → ℂ → S}
    (hP : ∀ i, IsCollar (range (e i)) w δ (P i)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hedge : ∀ t, ∀ v ∈ ball (0 : Fin g → ℂ) ρ, Φ ((1 / 2 + σ * (1 / 2), t), v) ∈
      torus (range ∘ e) ↔ v ∈ realVectors g) (hκ : 0 < κ) (hℓ : 0 < ℓ) {C : ℕ → ℝ}
    {ν : Fin g → ℂ × ℝ → ℂ} {f : Fin g → ℝ × ℝ → ℂ}
    (hf : ∀ i, IsEdge σ κ ℓ C (ν i) (f i) ∧ ∀ s, ∀ r ∈ Ioo (-ℓ) ℓ, |(f i (s, r)).im| < δ)
    (hfq : ∀ s, ∀ r ∈ Ico 0 ℓ, ∀ p, p ∈ points (stripForm u (1 / 2 + σ * (1 / 2 - r), s)) ↔
      ∃ i, p = P i (f i (s, r))) :
    ∃ K ε ℓ' : ℝ, 0 < ε ∧ ℓ' ∈ Ioo 0 ℓ ∧ ∀ s, ∀ r ∈ Icc 0 ℓ', ∀ m : Fin g → ℂ, ‖m‖ ≤ ε →
      let v := gap Ψ (CR.rep ξ) (fun _ => SymmetricProductSpace.mk fun i =>
        P i (f i (s, r) + m i)) ⟨1 / 2 + σ * (1 / 2 - r), s⟩
      ‖v‖ ≤ K * ‖m‖ ∧ ‖m‖ ≤ K * ‖v‖ ∧ ‖coordIm g v‖ ≤ K * (‖coordIm g m‖ + (r + ‖m‖) * ‖m‖) := by
  obtain ⟨⟨r₁, hr₁, hξr⟩, hu⟩ := hξ
  have hδ (i : Fin g) : 0 < δ := (abs_nonneg _).trans_lt ((hf i).2 0 0 ⟨by linarith, hℓ⟩)
  have hx₁ : 1 / 2 + σ * (1 / 2) ∈ Icc (0 : ℝ) 1 := by
    obtain rfl | rfl := hσ <;> norm_num
  -- the points on the edge
  let T : Set (ℝ × (Fin g → ℂ) × (Fin g → ℂ)) := Icc (-(R + 1)) (R + 1) ×ˢ
    (closedBall 0 |C 0| ∩ {z | coordIm g z = 0}) ×ˢ closedBall 0 r₁
  have hT : IsCompact T := isCompact_Icc.prod (((isCompact_closedBall _ _).inter_right
    (isClosed_eq (coordIm g).continuous continuous_const)).prod (isCompact_closedBall _ _))
  have hV {t : ℝ} {v : Fin g → ℂ} (hv : v ∈ closedBall 0 r₁) :
      ((1 / 2 + σ * (1 / 2), t), v) ∈ V := h.subset_source ⟨⟨hx₁, mem_univ _⟩,
        closedBall_subset_ball hr₁ hv⟩
  let E (z : Fin g → ℂ) : SymmetricProductSpace S g := SymmetricProductSpace.mk fun i => P i (z i)
  have hE : ContinuousOn E {z | coordIm g z = 0} := by
    refine SymmetricProductSpace.mk.continuous.comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    refine (hP i).contMDiffOn.continuousOn.comp (continuous_apply i).continuousOn fun z hz => ?_
    rw [mem_ofPred_eq, coordIm_eq_zero_iff.1 hz i, abs_zero]
    exact hδ i
  let 𝒦 : Set (((ℝ × ℝ) × (Fin g → ℂ)) × (Fin g → ℂ)) := (fun a => (((0, a.1), a.2.1), 0)) ''
    (T ∩ (fun a => (Φ ((1 / 2 + σ * (1 / 2), a.1), a.2.2), E a.2.1)) ⁻¹' diagonal _)
  have h𝒦 : IsCompact 𝒦 := by
    refine IsCompact.image ?_ (by fun_prop)
    refine hT.of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed ?_ hT.isClosed
      isClosed_diagonal) inter_subset_left
    refine ContinuousOn.prodMk ?_ ?_
    · exact h.contMDiffOn.continuousOn.comp (by fun_prop) fun a ha => hV ha.2.2
    · exact hE.comp (by fun_prop) fun a ha => ha.2.1.2
  obtain ⟨K, ε, hε, hK⟩ := exists_forall_dist_lt h𝒦 (p := IsEdgeBound Ψ W σ P |C 1|)
    (fun K K' q hKK h => h.mono hKK) (by
      rintro _ ⟨⟨t, z, v⟩, ⟨hq, hv⟩, rfl⟩
      exact exists_isEdgeBound h he hP hedge hq.2.1.2 (fun i => by
        rw [coordIm_eq_zero_iff.1 hq.2.1.2 i, abs_zero]
        exact hδ i) (closedBall_subset_ball hr₁ hq.2.2) (hV hq.2.2) hv _)
  have hC1 : 0 < 2 * (|C 1| + 1) := by positivity
  refine ⟨max K 0, ε / 2, min (min (1 / 2) (ℓ / 2)) (ε / (2 * (|C 1| + 1))), half_pos hε,
    ⟨by positivity, (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hℓ))⟩,
    fun s r hr m hm => ?_⟩
  rw [mem_Icc, le_min_iff, le_min_iff] at hr
  obtain ⟨hr0, ⟨hr1, hr2⟩, hr3⟩ := hr
  have hrℓ : r ∈ Ico 0 ℓ := ⟨hr0, by linarith⟩
  -- the time
  obtain ⟨t, ht, hst⟩ := exists_static_time h s
  have hstrip {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 2)) : (1 / 2 + σ * (1 / 2 - r), s) ∈ strip := by
    refine ⟨?_, mem_univ _⟩
    obtain rfl | rfl := hσ <;> constructor <;> linarith [hr.1, hr.2]
  -- the point on the edge
  have hf0 : coordIm g (fun i => f i (s, 0)) = 0 :=
    coordIm_eq_zero_iff.2 fun i => (hf i).1.im_eq_zero s
  have h0 : (((0, t), fun i => f i (s, 0)), 0) ∈ 𝒦 := by
    refine ⟨(t, fun i => f i (s, 0), CR.rep ξ (1 / 2 + σ * (1 / 2), s)),
      ⟨⟨ht, ⟨?_, hf0⟩, ?_⟩, ?_⟩, rfl⟩
    · rw [mem_closedBall_zero_iff]
      exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i =>
        ((hf i).1.norm_le s 0 ⟨by linarith, hℓ⟩).trans (le_abs_self _)
    · exact mem_closedBall_zero_iff.2 (hξr _)
    · refine (((hst _).1 _ (hV (mem_closedBall_zero_iff.2 (hξr _)))).2.symm.trans
        (hu _ ⟨hx₁, mem_univ _⟩).symm).trans (mk_eq_of_mem_points ?_ fun i => ?_).symm
      · exact injective_of_coordIm_eq_zero he hP hf0 fun i => (hf i).2 s 0 ⟨by linarith, hℓ⟩
      · simpa using (hfq s 0 ⟨le_rfl, hℓ⟩ _).2 ⟨i, rfl⟩
  have h1 : ‖(fun i => f i (s, r)) - fun i => f i (s, 0)‖ ≤ |C 1| * r :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      (norm_edge_sub_le (hf i).1 hκ.le hℓ s hrℓ).trans (by gcongr; exact le_abs_self _)
  have h2 := (hK _ h0 (((r, t), fun i => f i (s, r)), m) ?_).mono (le_max_left K 0)
  · have h3 : E (fun i => f i (s, r)) = stripForm u (1 / 2 + σ * (1 / 2 - r), s) :=
      mk_eq_of_mem_points h2.injective fun i => (hfq s r hrℓ _).2 ⟨i, rfl⟩
    have h6 : ‖coordIm g fun i => f i (s, r)‖ ≤ |C 1| * |r| := by
      rw [abs_of_nonneg hr0]
      refine le_trans ?_ ((norm_coordIm_le _).trans h1)
      rw [map_sub, hf0, sub_zero]
    have h7 := gap_eq_of_static h ⟨⟨r₁, hr₁, hξr⟩, hu⟩ (hstrip ⟨hr0, hr1⟩).1 (hst _)
      (h2.mem m (.inr rfl))
    rw [← h3] at h7
    obtain ⟨e1, e2, e3⟩ := h2.norm_le h6
    rw [← h7] at e1 e2 e3
    refine ⟨e1, e2, e3.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _)
      (le_max_right K 0))⟩
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg m)
    exact (abs_of_nonneg hr0).trans_le (le_add_of_nonneg_right (norm_nonneg m))
  · rw [le_div_iff₀ hC1] at hr3
    have h3 : |C 1| * r < ε ∧ r < ε := by
      constructor <;> nlinarith [abs_nonneg (C 1), mul_nonneg (abs_nonneg (C 1)) hr0]
    rw [dist_eq_norm, Prod.norm_def, Prod.norm_def, Prod.norm_def]
    refine max_lt (max_lt (max_lt ?_ ?_) (h1.trans_lt h3.1)) ?_
    · simpa [abs_of_nonneg hr0] using h3.2
    · simpa using hε
    · simpa using hm.trans_lt (half_lt_self hε)

/-- **Differences at the edges** of the strip, in the coordinates of the collars. -/
theorem exists_norm_gap_collar_le {a b : Fin g → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) {w δ κ ℓ : ℝ} {C : ℕ → ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j))
    (hf : ∀ j, IsEdge (zeroSign j) κ ℓ C (ν j) (f j) ∧
      ∀ s, ∀ r ∈ Ioo (-ℓ) ℓ, |(f j (s, r)).im| < δ)
    (hfq : ∀ (j : Fin g ⊕ Fin g) (s : ℝ), ∀ r ∈ Ico 0 ℓ, ∀ p,
      p ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - r), s)) ↔
        ∃ i, zeroSign i = zeroSign j ∧ p = P i (f i (s, r))) :
    ∃ K ε ℓ' : ℝ, 0 < ε ∧ ℓ' ∈ Ioo 0 ℓ ∧ ∀ (σ : ℝ)
      (k : Fin g → Fin g ⊕ Fin g), σ = 1 ∧ k = Sum.inl ∨ σ = -1 ∧ k = Sum.inr →
        ∀ s, ∀ r ∈ Icc 0 ℓ', ∀ m : Fin g → ℂ, ‖m‖ ≤ ε →
          let v := gap Ψ (CR.rep ξ) (fun _ => SymmetricProductSpace.mk fun i =>
            P (k i) (f (k i) (s, r) + m i)) ⟨1 / 2 + σ * (1 / 2 - r), s⟩
          ‖v‖ ≤ K * ‖m‖ ∧ ‖m‖ ≤ K * ‖v‖ ∧ ‖coordIm g v‖ ≤
            K * (‖coordIm g m‖ + (r + ‖m‖) * ‖m‖) := by
  obtain hg | ⟨⟨i₀⟩⟩ := isEmpty_or_nonempty (Fin g)
  · refine ⟨0, 1, ℓ / 2, one_pos, ⟨half_pos hℓ, half_lt_self hℓ⟩, fun σ k _ s r _ m _ => ?_⟩
    simp [Subsingleton.elim _ (0 : Fin g → ℂ), Subsingleton.elim _ (0 : Fin g → ℝ)]
  have h0 : ¬(1 : ℝ) = -1 := by norm_num
  obtain ⟨K₁, ε₁, ℓ₁, hε₁, hℓ₁, h1⟩ := exists_norm_gap_le h hξ ha (fun i => hP (.inl i))
    (σ := 1) (.inl rfl) (fun t v hv => by
      rw [show 1 / 2 + 1 * (1 / 2) = (1 : ℝ) by norm_num]
      exact h.edge_one t v hv) hκ hℓ (fun i => hf (.inl i))
    (fun s r hr p => by simpa [zeroSign, Ne.symm h0] using hfq (.inl i₀) s r hr p)
  obtain ⟨K₂, ε₂, ℓ₂, hε₂, hℓ₂, h2⟩ := exists_norm_gap_le h hξ hb (fun i => hP (.inr i))
    (σ := -1) (.inr rfl) (fun t v hv => by
      rw [show 1 / 2 + -1 * (1 / 2) = (0 : ℝ) by norm_num]
      exact h.edge_zero t v hv) hκ hℓ (fun i => hf (.inr i))
    (fun s r hr p => by simpa [zeroSign, h0] using hfq (.inr i₀) s r hr p)
  refine ⟨max K₁ K₂, min ε₁ ε₂, min ℓ₁ ℓ₂, lt_min hε₁ hε₂, ⟨lt_min hℓ₁.1 hℓ₂.1,
    (min_le_left _ _).trans_lt hℓ₁.2⟩, fun σ k hk s r hr m hm => ?_⟩
  rw [mem_Icc, le_min_iff] at hr
  rw [le_min_iff] at hm
  have h3 {K t : ℝ} (hK : K ≤ max K₁ K₂) (ht : 0 ≤ t) : K * t ≤ max K₁ K₂ * t :=
    mul_le_mul_of_nonneg_right hK ht
  have h4 : 0 ≤ ‖coordIm g m‖ + (r + ‖m‖) * ‖m‖ :=
    add_nonneg (norm_nonneg _) (mul_nonneg (add_nonneg hr.1 (norm_nonneg _)) (norm_nonneg _))
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hk
  · obtain ⟨e1, e2, e3⟩ := h1 s r ⟨hr.1, hr.2.1⟩ m hm.1
    exact ⟨e1.trans (h3 (le_max_left _ _) (norm_nonneg _)), e2.trans (h3 (le_max_left _ _)
      (norm_nonneg _)), e3.trans (h3 (le_max_left _ _) h4)⟩
  · obtain ⟨e1, e2, e3⟩ := h2 s r ⟨hr.1, hr.2.2⟩ m hm.2
    exact ⟨e1.trans (h3 (le_max_right _ _) (norm_nonneg _)), e2.trans (h3 (le_max_right _ _)
      (norm_nonneg _)), e3.trans (h3 (le_max_right _ _) h4)⟩

end SeibergWitten.HeegaardPlug
