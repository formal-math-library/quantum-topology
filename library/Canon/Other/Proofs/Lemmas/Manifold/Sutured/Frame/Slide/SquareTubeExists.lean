import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.SquareQuadrant
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.SquareTube

/-!
# Tubes about the part of a square under its top arc

The square of a ray whose arc at a level reaches the edge has quadrant coordinates in a plane,
and the tube about the plane, restricted to a small neighbourhood of the part under the arc, is a
tube of the square.

Route: every property of the tube holds near each point under the profile, so on a small box, and
what is reached from the finger above the arc is cut off from that part, which is open and closed
in the square less the arc.

## Main results

* `Canon.Sutured.Frame.IsFingerChart.exists_squareTube`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- The boxes under a profile shrink to the closed part of the quadrant under it, which is
compact. -/
private theorem exists_squareBox_family {a : ℝ → ℝ} (ha : Continuous a) {r : ℝ} (hr : 0 ≤ r)
    (har : a r = 0) (hanti : Antitone a) (haneg : ∀ Y, r < Y → a Y < 0) :
    IsCompact (underProfile a) ∧ ∀ p : ℂ × ℝ → Prop,
      (∀ q ∈ underProfile a, ∀ᶠ q' in 𝓝 q, p q') →
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q ∈ squareBox a r δ, p q := by
  set K : Set ((ℝ × ℝ) × ℝ) := (Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (-1) 1
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  set Φ : ℝ → (ℝ × ℝ) × ℝ → ℂ × ℝ := fun δ u =>
    (((u.1.1 * (r + δ) : ℝ) : ℂ) +
      ((-δ + u.1.2 * (max (a (u.1.1 * (r + δ))) 0 + 2 * δ) : ℝ) : ℂ) * Complex.I, δ * u.2)
  have hΦ : Continuous (uncurry Φ) := by
    unfold Φ uncurry
    fun_prop
  have hre : ∀ δ u, (Φ δ u).1.re = u.1.1 * (r + δ) := fun δ u => by simp [Φ]
  have him : ∀ δ u, (Φ δ u).1.im = -δ + u.1.2 * (max (a (u.1.1 * (r + δ))) 0 + 2 * δ) :=
    fun δ u => by simp [Φ]
  have h0 : ∀ u ∈ K, Φ 0 u ∈ underProfile a := fun u hu => by
    have hY : u.1.1 * r ≤ r := mul_le_of_le_one_left hr hu.1.1.2
    have hA : 0 ≤ a (u.1.1 * r) := har ▸ hanti hY
    refine ⟨?_, ?_, ?_, zero_mul _⟩
    · rw [hre, add_zero]
      exact mul_nonneg hu.1.1.1 hr
    · rw [him]
      simp [max_eq_left hA, mul_nonneg hu.1.2.1 hA]
    · rw [him, hre]
      simp [max_eq_left hA, mul_le_of_le_one_left hA hu.1.2.2]
  have hbox : ∀ δ, 0 ≤ δ → squareBox a r δ ⊆ Φ δ '' K := fun δ hδ q ⟨h1, h2, h3⟩ => by
    have hdiv : ∀ {x b : ℝ}, 0 ≤ x → x ≤ b → x / b ∈ Icc (0 : ℝ) 1 ∧ x / b * b = x :=
      fun hx hxb => by
        rcases (hx.trans hxb).eq_or_lt with hb | hb
        · obtain rfl := hb
          simp [le_antisymm hxb hx]
        · exact ⟨⟨div_nonneg hx hb.le, (div_le_one hb).2 hxb⟩, div_mul_cancel₀ _ hb.ne'⟩
    set M := max (a q.1.re) 0 + 2 * δ
    obtain ⟨hu, hu'⟩ := hdiv h1.1 h1.2
    obtain ⟨ht, ht'⟩ := hdiv (x := q.1.im + δ) (b := M) (by linarith [h2.1])
      (by simp only [M]; linarith [h2.2])
    refine ⟨((q.1.re / (r + δ), (q.1.im + δ) / M), q.2 / δ), ⟨⟨hu, ht⟩, ?_⟩,
      Prod.ext (Complex.ext ?_ ?_) ?_⟩
    · rcases hδ.eq_or_lt with hd | hd
      · subst hd
        simp [abs_nonpos_iff.1 h3]
      · rw [mem_Icc, le_div_iff₀ hd, div_le_one hd]
        exact ⟨by linarith [(abs_le.1 h3).1], (abs_le.1 h3).2⟩
    · rw [hre]; exact hu'
    · rw [him]
      simp only [hu']
      linarith [ht']
    · show δ * (q.2 / δ) = q.2
      rcases hδ.eq_or_lt with hd | hd
      · subst hd
        simp [abs_nonpos_iff.1 h3]
      · exact mul_div_cancel₀ _ hd.ne'
  refine ⟨?_, fun p hp => ?_⟩
  · rw [show underProfile a = Φ 0 '' K from Subset.antisymm (fun q ⟨h1, h2, h3, h4⟩ =>
      hbox 0 le_rfl ⟨⟨h1, by
        simp only [add_zero]
        exact not_lt.1 fun h => (h2.trans h3).not_gt (haneg _ h)⟩,
        ⟨by simpa using h2, by simpa using le_max_of_le_left h3⟩, by simp [h4]⟩)
      (image_subset_iff.2 h0)]
    exact hK.image (hΦ.comp (continuous_const.prodMk continuous_id))
  · have : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ u ∈ K, p (Φ δ u) :=
      hK.eventually_forall_of_forall_eventually fun u hu =>
        (hΦ.tendsto (0, u)).eventually (hp _ (h0 u hu))
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with δ hδ hpos q hq
    obtain ⟨u, hu, rfl⟩ := hbox δ (le_of_lt hpos) hq
    exact hδ u hu

/-- Where the derivative in a direction has one sign, a function changes strictly along it. -/
private theorem exists_ball_strictMono {g : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) {z₀ v : ℂ} (hz : z₀ ∈ U) {τ : ℝ}
    (hd : 0 < τ * fderiv ℝ g z₀ v) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (z₀, z₀), ∀ t : ℝ, 0 < t → p.2 = p.1 + t • v →
      τ * g p.1 < τ * g p.2 := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 ((hU.eventually_mem hz).and
    ((continuousAt_const.mul (((hg.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
      (hU.mem_nhds hz)).clm_apply continuousAt_const)).eventually_const_lt hd))
  filter_upwards [prod_mem_nhds (ball_mem_nhds z₀ hε) (ball_mem_nhds z₀ hε)]
  rintro ⟨z, z'⟩ ⟨hzB, hz'B⟩ t ht (rfl : z' = z + t • v)
  have hmem : ∀ x ∈ Icc (0 : ℝ) t, z + x • v ∈ ball z₀ ε := fun x hx => by
    have := (convex_ball z₀ ε).add_smul_sub_mem hzB hz'B
      (t := x / t) ⟨div_nonneg hx.1 ht.le, (div_le_one ht).2 hx.2⟩
    rwa [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht.ne'] at this
  have hder : ∀ x ∈ Icc (0 : ℝ) t, HasDerivAt (fun x => τ * g (z + x • v))
      (τ * fderiv ℝ g (z + x • v) v) x ∧ 0 < τ * fderiv ℝ g (z + x • v) v := fun x hx => by
    obtain ⟨hxU, hpos⟩ := hball (hmem x hx)
    refine ⟨(((hg.contDiffAt (hU.mem_nhds hxU)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt x ?_).const_mul τ, hpos⟩
    simpa using ((hasDerivAt_id x).smul_const v).const_add z
  have hmono : StrictMonoOn (fun x => τ * g (z + x • v)) (Icc 0 t) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx => (hder x hx).1.continuousAt.continuousWithinAt) fun x hx => by
        rw [(hder x (interior_subset hx)).1.deriv]
        exact (hder x (interior_subset hx)).2
  simpa using hmono (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le) ht

/-- Numbers of one sign have it with a factor. -/
private theorem mul_pos_iff_of_signs {x y τ : ℝ} (hp : 0 < x ↔ 0 < y) (hz : x = 0 ↔ y = 0)
    (h : 0 < τ * y) : 0 < τ * x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · exact mul_pos_of_neg_of_neg (by nlinarith [not_lt.1 (mt hp.2 hx.not_gt)]) hx
  · rw [hz.1 hx, mul_zero] at h
    exact absurd h (lt_irrefl _)
  · exact mul_pos (by nlinarith [hp.1 hx]) hx

/-- A function zero on the graph of a decreasing profile whose derivative along the line does not
vanish where the graph ends has the sign of this derivative above the graph near there. -/
private theorem eventually_pos_above_end {g : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) {a : ℝ → ℝ} (ha : Continuous a) (hanti : Antitone a) {r : ℝ}
    (hr : 0 < r) (har : a r = 0) (hapos : ∀ Y < r, 0 < a Y) (hrU : (r : ℂ) ∈ U)
    (hgraph : ∀ Y ∈ Icc (0 : ℝ) r, g (Y + a Y * Complex.I) = 0)
    (hd : fderiv ℝ g r 1 ≠ 0) :
    ∀ᶠ z in 𝓝 (r : ℂ), 0 ≤ z.im → a z.re < z.im → 0 < fderiv ℝ g r 1 * g z := by
  obtain ⟨B₁, hB₁, B₂, hB₂, hmono⟩ := mem_nhds_prod_iff.1 (exists_ball_strictMono hU hg hrU
    (τ := fderiv ℝ g r 1) (v := 1) (mul_self_pos.2 hd))
  have hγ : Continuous fun Y : ℝ => (Y : ℂ) + a Y * Complex.I := by fun_prop
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1 ((hγ.tendsto r).eventually_mem
    (show B₁ ∈ 𝓝 ((r : ℂ) + a r * Complex.I) by simpa [har] using hB₁))
  set d := min (ε / 2) r
  have hd0 : 0 < d := lt_min (half_pos hε) hr
  filter_upwards [hB₂, (Complex.continuous_im.tendsto (r : ℂ)).eventually_lt_const
    (show (r : ℂ).im < a (r - d) by simpa using hapos (r - d) (by linarith))]
    with z hz hzd h0 hlt
  obtain ⟨Y, hY, hYX⟩ := intermediate_value_Icc' (show r - d ≤ r by linarith)
    ha.continuousOn (show z.im ∈ Icc (a r) (a (r - d)) from ⟨har.symm ▸ h0, hzd.le⟩)
  have hYr : Y ∈ Icc 0 r := ⟨by linarith [hY.1, min_le_right (ε / 2) r], hY.2⟩
  have hYB : (Y : ℂ) + a Y * Complex.I ∈ B₁ := hεB (mem_ball_iff_norm.2 (by
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hY.1, hY.2, min_le_left (ε / 2) r]))
  have hlt' : Y < z.re := not_le.1 fun h => (hYX ▸ hlt : a z.re < a Y).not_ge (hanti h)
  have := hmono (show ((Y : ℂ) + a Y * Complex.I, z) ∈ B₁ ×ˢ B₂ from ⟨hYB, hz⟩)
    (z.re - Y) (sub_pos.2 hlt') (Complex.ext (by simp) (by simp [hYX]))
  simpa [hgraph Y hYr] using this

/-- A function zero on the graph of a profile over an interval, with derivative not zero there,
does not vanish just above an inner point of the graph. -/
private theorem eventually_ne_zero_above {g : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) {a : ℝ → ℝ} (ha : Differentiable ℝ a) {r : ℝ}
    (hgraph : ∀ Y ∈ Icc (0 : ℝ) r, g (Y + a Y * Complex.I) = 0) {Y₀ : ℝ}
    (hY₀ : Y₀ ∈ Icc 0 r) (hlt : Y₀ < r) (hs : (Y₀ : ℂ) + a Y₀ * Complex.I ∈ U)
    (hne : fderiv ℝ g ((Y₀ : ℂ) + a Y₀ * Complex.I) ≠ 0) :
    ∀ᶠ z in 𝓝 ((Y₀ : ℂ) + a Y₀ * Complex.I), 0 ≤ z.re → a z.re < z.im → g z ≠ 0 := by
  set z₀ : ℂ := (Y₀ : ℂ) + a Y₀ * Complex.I
  have hdI : fderiv ℝ g z₀ Complex.I ≠ 0 := fun hI => by
    refine hne ?_
    have hγ : HasDerivAt (fun Y : ℝ => (Y : ℂ) + a Y * Complex.I)
        (1 + ((deriv a Y₀ : ℝ) : ℂ) * Complex.I) Y₀ :=
      ((Complex.ofRealCLM.hasDerivAt (x := Y₀)).congr_deriv (by simp)).add
        (((ha Y₀).hasDerivAt.ofReal_comp).mul_const Complex.I)
    have hcomp := ((hg.contDiffAt (hU.mem_nhds hs)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt Y₀ hγ
    have h0 : fderiv ℝ g z₀ (1 + ((deriv a Y₀ : ℝ) : ℂ) * Complex.I) = 0 :=
      UniqueDiffWithinAt.eq_deriv (Icc 0 r)
        (uniqueDiffOn_Icc (hY₀.1.trans_lt hlt) Y₀ hY₀)
        hcomp.hasDerivWithinAt ((hasDerivWithinAt_const Y₀ _ (0 : ℝ)).congr_of_mem
          (fun Y hY => by simp [hgraph Y hY]) hY₀)
    rw [← Complex.real_smul, map_add, map_smul, hI, smul_zero, add_zero] at h0
    refine ContinuousLinearMap.ext fun w => ?_
    rw [← Complex.re_add_im w, ← Complex.real_smul, ← mul_one (w.re : ℂ), ← Complex.real_smul,
      map_add, map_smul, map_smul, h0, hI]
    simp
  have hT : Tendsto (fun z : ℂ => ((z.re : ℂ) + a z.re * Complex.I, z)) (𝓝 z₀)
      (𝓝 (z₀, z₀)) := by
    have := ha.continuous
    have : Continuous fun z : ℂ => ((z.re : ℂ) + a z.re * Complex.I, z) := by fun_prop
    exact this.tendsto' _ _ (by simp [z₀])
  filter_upwards [hT.eventually (exists_ball_strictMono hU hg hs
    (τ := fderiv ℝ g z₀ Complex.I) (v := Complex.I) (mul_self_pos.2 hdI)),
    (Complex.continuous_re.tendsto z₀).eventually_lt_const (show z₀.re < r by simpa [z₀])]
    with z hz hzr h0 hlt' h
  have hlt2 := hz (z.im - a z.re) (sub_pos.2 hlt') (Complex.ext (by simp) (by simp))
  simp [hgraph z.re ⟨h0, hzr.le⟩, h] at hlt2

/-- A closed set that is open in `D` off `A` misses the components of `D \ A` that leave it. -/
private theorem disjoint_connectedComponentIn {X : Type*} [TopologicalSpace X] {U D A : Set X}
    (hU : IsClosed U) (hopen : ∀ z ∈ D \ A, z ∈ U → ∀ᶠ z' in 𝓝 z, z' ∈ D → z' ∈ U) {x y : X}
    (hy : y ∈ connectedComponentIn (D \ A) x) (hyU : y ∉ U) :
    Disjoint (connectedComponentIn (D \ A) x) U := by
  have hcov : connectedComponentIn (D \ A) x ⊆ Uᶜ ∪ interior {z | z ∈ D → z ∈ U} := fun z hz => by
    by_cases hzU : z ∈ U
    · exact .inr (mem_interior_iff_mem_nhds.2 (hopen z (connectedComponentIn_subset _ _ hz) hzU))
    · exact .inl hzU
  refine disjoint_left.2 fun z hz hzU => ?_
  obtain ⟨w, hwY, hw1, hw2⟩ := isPreconnected_connectedComponentIn _ _ hU.isOpen_compl
    isOpen_interior hcov ⟨y, hy, hyU⟩ ⟨z, hz, (hcov hz).resolve_left fun h => h hzU⟩
  exact hw1 (interior_subset hw2 (connectedComponentIn_subset _ _ hwY).1)

/-- Where a function is regular on a plane, and along the line in it, it is so on the planes
nearby. -/
private theorem eventually_slice_regular {G : ℂ × ℝ → ℝ} {U : Set (ℂ × ℝ)} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) {g : ℂ → ℝ} {z₀ : ℂ} (hz : (z₀, (0 : ℝ)) ∈ U)
    (hg : (fun z => G (z, 0)) =ᶠ[𝓝 z₀] g) (hne : fderiv ℝ g z₀ ≠ 0)
    (htr : z₀.im = 0 → fderiv ℝ g z₀ 1 ≠ 0) :
    ∀ᶠ q in 𝓝 (z₀, (0 : ℝ)), fderiv ℝ (fun z => G (z, q.2)) q.1 ≠ 0 ∧
      (q.1.im = 0 → fderiv ℝ (fun z => G (z, q.2)) q.1 1 ≠ 0) := by
  set DG : ℂ × ℝ → ℂ →L[ℝ] ℝ := fun q =>
    (fderiv ℝ G q).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)
  have hslice : ∀ q ∈ U, fderiv ℝ (fun z => G (z, q.2)) q.1 = DG q := fun q hq =>
    (((hG.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt.comp
      (f := fun z => (z, q.2)) q.1
        ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1))).fderiv.trans (by ext; simp [DG])
  have hDG : ContinuousAt DG (z₀, 0) :=
    ((hG.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
      (hU.mem_nhds hz)).clm_comp continuousAt_const
  have h0 : DG (z₀, 0) = fderiv ℝ g z₀ := (hslice _ hz).symm.trans hg.fderiv_eq
  have e2 : ∀ᶠ q in 𝓝 (z₀, (0 : ℝ)), q.1.im = 0 → DG q 1 ≠ 0 := by
    by_cases hX : z₀.im = 0
    · exact ((hDG.clm_apply continuousAt_const).eventually_ne
        (show DG (z₀, 0) 1 ≠ 0 from h0 ▸ htr hX)).mono fun q hq _ => hq
    · exact ((Complex.continuous_im.comp continuous_fst).continuousAt.eventually_ne
        (show (z₀, (0 : ℝ)).1.im ≠ 0 from hX)).mono fun q hq h => absurd h hq
  filter_upwards [hDG.eventually_ne (h0 ▸ hne), e2, hU.mem_nhds hz] with q hq1 hq2 hq
  rw [hslice q hq]
  exact ⟨hq1, hq2⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}
variable [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- What is near a point of the quadrant in the square comes from the quadrant near that point. -/
private theorem Frame.IsSquareLevel.eventually_exists_quadrant {F : Frame O P} {φ : N → ℂ}
    {i : Fin F.card} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {v : ℂ} {c : ℝ} {W D : Set N}
    {k : ℂ → N} {Θ : OpenPartialHomeomorph (ℂ × ℝ) N} {κ : ℝ × ℝ → ℂ}
    {V : Set ((ℝ × ℝ) × ℝ)} (L : F.IsSquareLevel φ i e v c W D k Θ κ V)
    (hDs : D ⊆ discSet P F.core F.disc) {R : OpenPartialHomeomorph ℂ ℂ} {cc : ℂ}
    (hQ4 : {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im} ⊆ R.source)
    (hRim : R '' {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im} = {w | k w ∈ D} \ {cc})
    {z₀ : ℂ} (h1 : 0 ≤ z₀.re) (h2 : 0 ≤ z₀.im) {p : ℂ → Prop} (hp : ∀ᶠ z in 𝓝 z₀, p z) :
    ∀ᶠ x in 𝓝 (k (R z₀)), x ∈ D → ∃ z : ℂ, 0 ≤ z.re ∧ 0 ≤ z.im ∧ p z ∧ k (R z) = x := by
  have hs : z₀ ∈ R.source := hQ4 ⟨h1, h2⟩
  obtain ⟨hzD, hne⟩ : k (R z₀) ∈ D ∧ R z₀ ≠ cc := hRim.subset (mem_image_of_mem R ⟨h1, h2⟩)
  have hΘ := L.mem_source _ hzD
  have ht : k (R z₀) ∈ Θ.target := by
    rw [← L.apply_zero _ hΘ]
    exact Θ.map_source hΘ
  have hw : Tendsto (fun x => (Θ.symm x).1) (𝓝 (k (R z₀))) (𝓝 (R z₀)) := by
    have h := (continuous_fst.tendsto _).comp (Θ.continuousAt_symm ht).tendsto
    rwa [show Θ.symm (k (R z₀)) = (R z₀, (0 : ℝ)) from by
      rw [show k (R z₀) = Θ (R z₀, 0) from (L.apply_zero _ hΘ).symm, Θ.left_inv hΘ]] at h
  have hz : Tendsto R.symm (𝓝 (R z₀)) (𝓝 z₀) := by
    have h := (R.continuousAt_symm (R.map_source hs)).tendsto
    rwa [R.left_inv hs] at h
  filter_upwards [Θ.open_target.mem_nhds ht, hw.eventually_ne hne,
    (hz.comp hw).eventually hp] with x hx hxc hxp hxD
  have h0 : (Θ.symm x).2 = 0 :=
    L.off_discs _ (Θ.map_target hx) (by rw [Θ.right_inv hx]; exact hDs hxD)
  have hk : k (Θ.symm x).1 = x := by
    have h1 : ((Θ.symm x).1, (0 : ℝ)) = Θ.symm x := Prod.ext rfl h0.symm
    rw [← L.apply_zero _ (h1 ▸ Θ.map_target hx), h1, Θ.right_inv hx]
  obtain ⟨z, hz4, hzx⟩ := hRim.symm.subset
    (show (Θ.symm x).1 ∈ {w | k w ∈ D} \ {cc} from
      ⟨show k (Θ.symm x).1 ∈ D by rwa [hk], hxc⟩)
  refine ⟨z, hz4.1, hz4.2, ?_, (congrArg k hzx).trans hk⟩
  have hzeq : R.symm (Θ.symm x).1 = z := by rw [← hzx, R.left_inv (hQ4 hz4)]
  exact hzeq ▸ hxp

/-- A function whose zeros on an interval are isolated has finitely many there. -/
private theorem finite_zeros_Icc {l : ℝ → ℝ} {b : ℝ}
    (hc : ∀ Y ∈ Icc (0 : ℝ) b, ContinuousAt l Y)
    (h : ∀ Y ∈ Icc (0 : ℝ) b, l Y = 0 → ∀ᶠ Y' in 𝓝[≠] Y, l Y' ≠ 0) :
    {Y ∈ Icc (0 : ℝ) b | l Y = 0}.Finite := by
  obtain ⟨t, -, htc⟩ := isCompact_Icc.elim_nhds_subcover
    (fun Y => {Y' : ℝ | l Y' = 0 → Y' = Y}) fun Y (hY : Y ∈ Icc 0 b) => by
      by_cases h0 : l Y = 0
      · exact (eventually_nhdsWithin_iff.1 (h Y hY h0)).mono fun Y' h' h1 =>
          by_contra fun hne => h' hne h1
      · exact ((hc Y hY).eventually_ne h0).mono fun Y' h' h1 => absurd h1 h'
  refine t.finite_toSet.subset fun Y hY => ?_
  obtain ⟨Y₁, hY₁, hYY⟩ := mem_iUnion₂.1 (htc hY.1)
  exact hYY hY.2 ▸ hY₁

/-- The square of a ray on which the arc at a level reaches the edge has a tube about its part
under that arc. The scale lies below the next level. -/
theorem Frame.IsFingerChart.exists_squareTube {F : Frame O P} {φ : N → ℂ} (hφ : P.IsSheet φ)
    (htr : ∀ x ∈ discSet P F.core F.disc, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((φ y).im, (F.disc y).im)) x))
    (htre : ∀ x ∈ discSet P F.core F.disc, P.height x = 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, (φ y).im, (F.disc y).im)) x))
    (hoff : ∀ x ∈ discSet P F.core F.disc, x ∈ P.sutures → φ x ≠ 1)
    {i : Fin F.card} {M : Finset ℂ} {Lv : Finset ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N}
    (he : F.IsFingerChart φ i M Lv e) {T : ℝ} (hT : T ∈ Lv)
    {v : ℂ} (hv : v ∈ M)
    (hedge : (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1})
      (e ((2 : ℂ) * v, T)) ∩ P.edge).Nonempty)
    {W : Set N} (hW : IsOpen W)
    (hDW : connectedComponentIn (discSet P F.core F.disc) (e ((2 : ℂ) * v, T)) ⊆ W)
    {c : ℝ} (hc : T < c) (hc1 : c < 1) (hgap : ∀ x ∈ Lv, x ≤ c → x ≤ T) :
    ∃ (a : ℝ → ℝ) (c₁ η r δ τ : ℝ) (C : Finset ℝ) (f : OpenPartialHomeomorph (ℂ × ℝ) N),
      F.IsSquareTube φ e v T c W
        (connectedComponentIn (discSet P F.core F.disc) (e ((2 : ℂ) * v, T)))
        (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e ((2 : ℂ) * v, T)))
        a c₁ η r δ τ C f := by
  classical
  have hT0 : 0 < T := (he.levels hT).1
  have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨hT0.le, by linarith [(he.levels hT).2]⟩
  have hc0 : 0 < c := hT0.trans hc
  have hv1 := he.norm_ray v hv
  obtain ⟨k, Θ, κ, V, L⟩ := he.exists_squareLevel hφ htr htre hoff hv hTI hW hDW hc0.le hc1
  obtain ⟨R, a, c₁, η₀, r, cc, ⟨hc₁, hη₀, hη₀r⟩, ⟨ha, hanti, haL, har, hapos, haneg⟩,
    ⟨hRd, hRd', hQ4⟩, ⟨hcc, hRim⟩, hRB, hRA, hfinger, harc⟩ :=
    L.exists_quadrant hφ he hv hT hc hc1 rfl hedge
  set D := connectedComponentIn (discSet P F.core F.disc) (e ((2 : ℂ) * v, T))
  set A₀ := connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e ((2 : ℂ) * v, T))
  set η := min η₀ 1 / 2 with hηdef
  have hη : 0 < η := half_pos (lt_min hη₀ one_pos)
  have hηη₀ : η < η₀ := (half_lt_self (lt_min hη₀ one_pos)).trans_le (min_le_left _ _)
  have hη1 : η ≤ 1 := (half_le_self (lt_min hη₀ one_pos).le).trans (min_le_right _ _)
  have hηr : η < r := hηη₀.trans hη₀r
  have hr : 0 < r := hη.trans hηr
  have hDs : D ⊆ discSet P F.core F.disc := connectedComponentIn_subset _ _
  obtain ⟨hUc, hboxev⟩ := exists_squareBox_family ha.continuous hr.le har hanti haneg
  -- the plane
  set y : ℂ → N := fun z => k (R z)
  have hQmem : ∀ {z : ℂ}, 0 ≤ z.re → 0 ≤ z.im → z ∈ R.source ∧ y z ∈ D ∧ R z ≠ cc ∧
      (R z, (0 : ℝ)) ∈ Θ.source := fun {z} h1 h2 => by
    have hm : R z ∈ {w | k w ∈ D} \ {cc} := hRim ▸ mem_image_of_mem R ⟨h1, h2⟩
    exact ⟨hQ4 ⟨h1, h2⟩, hm.1, hm.2, L.mem_source _ hm.1⟩
  have hsrcY : ∀ {Y : ℝ}, 0 ≤ Y → ((Y : ℂ)) ∈ R.source := fun hY =>
    (hQmem (by simpa using hY) (by simp)).1
  set f₀ := (R.prod (OpenPartialHomeomorph.refl ℝ)).trans Θ
  have hf₀ : ∀ q, f₀ q = Θ (R q.1, q.2) := fun q => rfl
  have hf₀s : ∀ q, q ∈ f₀.source ↔ q.1 ∈ R.source ∧ (R q.1, q.2) ∈ Θ.source := fun q =>
    ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, trivial⟩, h.2⟩⟩
  set good : Set (ℂ × ℝ) := {q | (0 < P.height (f₀ q) ↔ 0 < q.1.im) ∧
    (P.height (f₀ q) = 0 ↔ q.1.im = 0)}
  set f := f₀.restrOpen (interior good) isOpen_interior
  have hf : ∀ q, f q = Θ (R q.1, q.2) := fun q => rfl
  have hfs : ∀ q, q ∈ f.source ↔
      (q.1 ∈ R.source ∧ (R q.1, q.2) ∈ Θ.source) ∧ q ∈ interior good := fun q => by
    rw [f₀.restrOpen_source, mem_inter_iff, hf₀s]
  have hpull : ∀ {z : ℂ}, 0 ≤ z.re → 0 ≤ z.im →
      Tendsto (fun q : ℂ × ℝ => (R q.1, q.2)) (𝓝 (z, (0 : ℝ))) (𝓝 (R z, (0 : ℝ))) :=
    fun h1 h2 => ((R.continuousAt (hQmem h1 h2).1).comp_of_eq continuousAt_fst rfl).prodMk
      continuousAt_snd
  have hmemf : ∀ {z : ℂ}, 0 ≤ z.re → 0 ≤ z.im → (z, (0 : ℝ)) ∈ f.source ∧ f (z, 0) = y z :=
    fun {z} h1 h2 => by
      obtain ⟨hs, hzD, -, hΘ⟩ := hQmem h1 h2
      refine ⟨(hfs _).2 ⟨⟨hs, hΘ⟩, mem_interior_iff_mem_nhds.2 ?_⟩, L.apply_zero _ hΘ⟩
      filter_upwards [(hpull h1 h2).eventually (L.height_keep _ hzD),
        (continuous_fst.tendsto (z, (0 : ℝ))).eventually_mem (R.open_source.mem_nhds hs)]
        with q hq hqs
      exact ⟨hq.1.trans (hRB _ hqs).1, hq.2.trans (hRB _ hqs).2⟩
  have hfev : ∀ {z : ℂ}, 0 ≤ z.re → 0 ≤ z.im → ∀ᶠ q in 𝓝 (z, (0 : ℝ)),
      q ∈ f.source ∧ (q.1, (0 : ℝ)) ∈ f.source ∧ f (q.1, 0) = y q.1 := fun {z} h1 h2 => by
    have h0 : Tendsto (fun q : ℂ × ℝ => (q.1, (0 : ℝ))) (𝓝 (z, (0 : ℝ))) (𝓝 (z, (0 : ℝ))) :=
      (continuous_fst.prodMk continuous_const).tendsto' _ _ rfl
    filter_upwards [f.open_source.mem_nhds (hmemf h1 h2).1,
      h0.eventually_mem (f.open_source.mem_nhds (hmemf h1 h2).1)] with q hq hq'
    exact ⟨hq, hq', L.apply_zero _ ((hfs _).1 hq').1.2⟩
  have hfT : ∀ {z : ℂ}, 0 ≤ z.re → 0 ≤ z.im →
      Tendsto f (𝓝 (z, (0 : ℝ))) (𝓝 (y z)) ∧
      Tendsto (fun q : ℂ × ℝ => y q.1) (𝓝 (z, (0 : ℝ))) (𝓝 (y z)) := fun {z} h1 h2 =>
    ⟨(hmemf h1 h2).2 ▸ f.continuousAt (hmemf h1 h2).1,
      ((L.contMDiff_plane.continuous.continuousAt.comp (R.continuousAt (hQmem h1 h2).1)).tendsto
        ).comp (continuous_fst.tendsto _)⟩
  have hnn : ∀ {q}, q ∈ f.source → 0 ≤ q.1.im → 0 ≤ P.height (f q) := fun {q} hq h0 => by
    obtain ⟨h1, h2⟩ := interior_subset ((hfs q).1 hq).2
    rcases h0.lt_or_eq with h | h
    exacts [(h1.2 h).le, (h2.2 h.symm).ge]
  have hfsm : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ f f.source := by
    have h1 : ContDiffOn ℝ ∞ (fun q : ℂ × ℝ => (R q.1, q.2)) f.source :=
      (hRd.comp contDiffOn_fst fun q hq => ((hfs q).1 hq).1.1).prodMk contDiffOn_snd
    exact L.contMDiffOn.comp h1.contMDiffOn fun q hq => ((hfs q).1 hq).1.2
  have hfsm' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ f.symm f.target := by
    have h1 : ContDiffOn ℝ ∞ (fun q : ℂ × ℝ => (R.symm q.1, q.2)) (R.target ×ˢ univ) :=
      (hRd'.comp contDiffOn_fst fun q hq => hq.1).prodMk contDiffOn_snd
    exact h1.contMDiffOn.comp (L.contMDiffOn_symm.mono fun x hx => hx.1.1) fun x hx => hx.1.2
  -- derivatives along the plane
  have hDR : ∀ z ∈ R.source, Surjective (fderiv ℝ R z) := fun z hz => by
    have h1 := (((hRd'.contDiffAt (R.open_target.mem_nhds (R.map_source hz))).differentiableAt
      (by simp)).hasFDerivAt.comp z ((hRd.contDiffAt (R.open_source.mem_nhds hz)).differentiableAt
        (by simp)).hasFDerivAt).congr_of_eventuallyEq (f₁ := id)
          ((R.eventually_left_inverse hz).mono fun x hx => hx.symm)
    have hi : Injective (fderiv ℝ R z) := fun a b hab => by
      have h2 := congrArg (fderiv ℝ R.symm (R z)) hab
      rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
        h1.unique (hasFDerivAt_id z)] at h2
    exact (LinearMap.injective_iff_surjective (f := (fderiv ℝ R z : ℂ →ₗ[ℝ] ℂ))).1 hi
  have hplane : ∀ {G : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G →
      ContDiff ℝ ∞ (G ∘ k) ∧ ∀ z ∈ R.source,
        HasFDerivAt (fun z => G (y z)) ((fderiv ℝ (G ∘ k) (R z)).comp (fderiv ℝ R z)) z := by
    intro G hG
    have h1 : ContDiff ℝ ∞ (G ∘ k) := contMDiff_iff_contDiff.1 (hG.comp L.contMDiff_plane)
    exact ⟨h1, fun z hz => (h1.differentiable (by simp) _).hasFDerivAt.comp z
      ((hRd.contDiffAt (R.open_source.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt⟩
  have hcrossR : ∀ {G : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G → ∀ z ∈ R.source, z.im = 0 →
      Surjective (fderiv ℝ (fun w => (G (k w), P.height (k w))) (R z)) →
      fderiv ℝ (fun z => G (y z)) z 1 ≠ 0 := by
    intro G hG z hz hz0 hs h
    obtain ⟨hG', hGd⟩ := hplane hG
    obtain ⟨hH', hHd⟩ := hplane P.isCompactSide.contMDiff
    rw [(hGd z hz).fderiv] at h
    have hline : HasDerivAt (fun t : ℝ => z + t • (1 : ℂ)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (1 : ℂ)).const_add z
    have h0 : fderiv ℝ (P.height ∘ k) (R z) (fderiv ℝ R z 1) = 0 := by
      refine (((hHd z hz).comp_hasDerivAt_of_eq 0 hline (by simp)).congr_of_eventuallyEq
        (f₁ := fun _ => (0 : ℝ)) ?_).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
      filter_upwards [hline.continuousAt.preimage_mem_nhds
        (R.open_source.mem_nhds (by simpa using hz))] with t ht
      exact ((hRB _ ht).2.2 (by simp [hz0])).symm
    have hi : Injective ((fderiv ℝ (fun w => (G (k w), P.height (k w))) (R z)).comp
        (fderiv ℝ R z) : ℂ →L[ℝ] ℝ × ℝ) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ((fderiv ℝ
        (fun w => (G (k w), P.height (k w))) (R z)).comp (fderiv ℝ R z) : ℂ →ₗ[ℝ] ℝ × ℝ))
          (by simp [Complex.finrank_real_complex])).2 (hs.comp (hDR z hz))
    have hp : fderiv ℝ (fun w => (G (k w), P.height (k w))) (R z) =
        (fderiv ℝ (G ∘ k) (R z)).prod (fderiv ℝ (P.height ∘ k) (R z)) :=
      DifferentiableAt.fderiv_prodMk (hG'.differentiable (by simp) _)
        (hH'.differentiable (by simp) _)
    refine one_ne_zero (hi (a₁ := (1 : ℂ)) (a₂ := 0) ?_)
    rw [map_zero, ContinuousLinearMap.comp_apply, hp, ContinuousLinearMap.prod_apply]
    exact Prod.ext h h0
  set g : ℂ → ℝ := fun z => (φ (y z)).im
  obtain ⟨hφk, hφd⟩ := hplane hφ.contMDiff_im
  have hgU : ContDiffOn ℝ ∞ g R.source := hφk.comp_contDiffOn hRd
  have hgne : ∀ {z : ℂ}, 0 ≤ z.re → 0 ≤ z.im → φ (y z) = 1 → fderiv ℝ g z ≠ 0 :=
    fun {z} h1 h2 h3 h => by
      obtain ⟨hs, hzD, -, -⟩ := hQmem h1 h2
      refine L.regular_sheet _ hzD h3 (ContinuousLinearMap.ext fun x => ?_)
      obtain ⟨x', rfl⟩ := hDR z hs x
      exact DFunLike.congr_fun ((hφd z hs).fderiv.symm.trans h) x'
  have hgtr : ∀ {z : ℂ}, 0 ≤ z.re → z.im = 0 → φ (y z) = 1 → fderiv ℝ g z 1 ≠ 0 :=
    fun {z} h1 h2 h3 => by
      obtain ⟨hs, hzD, -, -⟩ := hQmem h1 h2.ge
      exact hcrossR hφ.contMDiff_im z hs h2
        (L.transverse_sheet _ hzD h3 ((hRB z hs).2.2 h2))
  -- the arc
  have hgraph : (fun Y : ℝ => ((Y : ℂ) + a Y * Complex.I, (0 : ℝ))) '' Icc 0 r =
      {q ∈ underProfile a | q.1.im = a q.1.re} := by
    ext q
    constructor
    · rintro ⟨Y, hY, rfl⟩
      have h0 : 0 ≤ a Y := har ▸ hanti hY.2
      simp [underProfile, hY.1, h0]
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
      exact ⟨q.1.re, ⟨h1, not_lt.1 fun h => (h2.trans h3).not_gt (haneg _ h)⟩,
        Prod.ext (Complex.ext (by simp) (by simp [h5])) h4.symm⟩
  have hA₀ : f '' {q ∈ underProfile a | q.1.im = a q.1.re} = A₀ := by
    rw [← hgraph, ← harc, image_image, image_image, image_image]
    exact image_congr fun Y hY =>
      (hmemf (by simpa using hY.1) (by simpa using har ▸ hanti hY.2)).2
  have hgraph1 : ∀ Y ∈ Icc (0 : ℝ) r, φ (y (Y + a Y * Complex.I)) = 1 := fun Y hY => by
    have hYm : y (Y + a Y * Complex.I) ∈ A₀ :=
      harc ▸ mem_image_of_mem k (mem_image_of_mem R (mem_image_of_mem _ hY))
    exact (connectedComponentIn_subset _ _ hYm).2
  set τ : ℝ := fderiv ℝ g (r : ℂ) 1
  have hyr : φ (y (r : ℂ)) = 1 := by simpa [har] using hgraph1 r ⟨hr.le, le_rfl⟩
  have hτ : τ ≠ 0 := hgtr (by simp [hr.le]) (by simp) hyr
  have hgraph0 : ∀ Y ∈ Icc (0 : ℝ) r, g (Y + a Y * Complex.I) = 0 := fun Y hY => by
    simp [g, hgraph1 Y hY]
  -- above the arc
  have hright : ∀ᶠ z in 𝓝 (r : ℂ), 0 ≤ z.im → a z.re < z.im → 0 < τ * g z :=
    eventually_pos_above_end R.open_source hgU ha.continuous hanti hr har hapos (hsrcY hr.le)
      hgraph0 hτ
  have hstrict : ∀ Y₀ ∈ Icc (0 : ℝ) r, ∀ᶠ z in 𝓝 ((Y₀ : ℂ) + a Y₀ * Complex.I),
      0 ≤ z.re → 0 ≤ z.im → a z.re < z.im → g z ≠ 0 := fun Y₀ hY₀ => by
    rcases hY₀.2.eq_or_lt with rfl | hlt
    · rw [har, Complex.ofReal_zero, zero_mul, add_zero]
      filter_upwards [hright] with z hz _ h0 hlt h
      simpa [h] using hz h0 hlt
    have h1 : 0 ≤ ((Y₀ : ℂ) + a Y₀ * Complex.I).re := by simpa using hY₀.1
    have h2 : 0 ≤ ((Y₀ : ℂ) + a Y₀ * Complex.I).im := by simpa using (hapos Y₀ hlt).le
    exact (eventually_ne_zero_above R.open_source hgU (ha.differentiable (by simp)) hgraph0 hY₀
      hlt (hQmem h1 h2).1 (hgne h1 h2 (hgraph1 Y₀ hY₀))).mono fun z hz h0 _ => hz h0
  -- the sheet near the part under the arc
  have hre0 : ∀ {z : N}, φ z = 1 → ∀ᶠ z' in 𝓝 z, 0 < (φ z').re := fun {z} h =>
    (Complex.continuous_re.comp hφ.contMDiff.continuous).continuousAt.eventually_const_lt
      (by simp [h])
  have hone : ∀ {z : N}, 0 ≤ P.height z → 0 < (φ z).re → ((φ z).im = 0 ↔ φ z = 1) :=
    fun h0 hre => ⟨fun h => hφ.eq_one_of_im_eq_zero h0 h hre.le, fun h => by simp [h]⟩
  have hsheet : ∀ {z : ℂ}, 0 ≤ z.re → 0 ≤ z.im → φ (y z) = 1 →
      ∀ᶠ q in 𝓝 (z, (0 : ℝ)), ((0 < (φ (f q)).im ↔ 0 < g q.1) ∧ ((φ (f q)).im = 0 ↔ g q.1 = 0)) ∧
        (0 ≤ q.1.im → (φ (f q) = 1 ↔ g q.1 = 0) ∧ (φ (f (q.1, 0)) = 1 ↔ g q.1 = 0)) :=
    fun {z} h1 h2 h3 => by
      filter_upwards [(hpull h1 h2).eventually (L.sheet_keep _ (hQmem h1 h2).2.1 h3), hfev h1 h2,
        (hfT h1 h2).1.eventually (hre0 h3), (hfT h1 h2).2.eventually (hre0 h3)]
        with q hq hqf hq1 hq2
      refine ⟨⟨hq.1, hq.2⟩, fun h0 => ⟨(hone (hnn hqf.1 h0) hq1).symm.trans hq.2, ?_⟩⟩
      rw [hqf.2.2]
      exact (hone (hqf.2.2 ▸ hnn (q := (q.1, 0)) hqf.2.1 h0) hq2).symm
  -- the crossings with the sutures
  set ls : ℝ → ℝ := fun Y => P.sign (y (Y : ℂ))
  have hls : ∀ Y : ℝ, 0 ≤ Y → ls Y = 0 → ∀ᶠ Y' in 𝓝[≠] Y, ls Y' ≠ 0 := fun Y hY h0 => by
    obtain ⟨hs, hzD, -, -⟩ := hQmem (z := (Y : ℂ)) (by simpa using hY) (by simp)
    obtain ⟨-, hSd⟩ := hplane P.contMDiff_sign
    refine HasDerivAt.eventually_ne
      ((hSd _ hs).comp_hasDerivAt Y (Complex.ofRealCLM.hasDerivAt (x := Y))) ?_
    have := hcrossR P.contMDiff_sign _ hs (by simp)
      (L.transverse_sutures _ hzD ((hRB _ hs).2.2 (by simp)) h0)
    rw [(hSd _ hs).fderiv] at this
    simpa using this
  have hcfin : {Y ∈ Icc (0 : ℝ) r | ls Y = 0}.Finite :=
    finite_zeros_Icc (fun Y hY => P.contMDiff_sign.continuous.continuousAt.comp
      (L.contMDiff_plane.continuous.continuousAt.comp
        ((R.continuousAt (hsrcY hY.1)).comp Complex.continuous_ofReal.continuousAt)))
      fun Y hY h0 => hls Y hY.1 h0
  set C : Finset ℝ := hcfin.toFinset
  have hCmem : ∀ Y, Y ∈ C ↔ Y ∈ Icc (0 : ℝ) r ∧ ls Y = 0 := fun Y => hcfin.mem_toFinset
  have hCbetween : ∀ Y ∈ C, η < Y ∧ Y < r := fun Y hY => by
    obtain ⟨hYr, h0⟩ := (hCmem Y).1 hY
    obtain ⟨hs, hzD, -, -⟩ := hQmem (z := (Y : ℂ)) (by simpa using hYr.1) (by simp)
    have hh : P.height (y Y) = 0 := (hRB _ hs).2.2 (by simp)
    refine ⟨not_le.1 fun hle => ?_, hYr.2.lt_of_ne fun h => ?_⟩
    · obtain ⟨hVm, -, hR⟩ := hfinger (Y : ℂ)
        (by simpa [abs_of_nonneg hYr.1] using hle.trans hηη₀.le)
        ⟨by simp [hη₀.le], by simp; linarith⟩
      obtain ⟨-, hρ, -, -⟩ := L.finger _ hVm
      have hk : y Y = e (((1 + Y / c₁ : ℝ) : ℂ) * v, 0) := by
        have := (L.plane_reading hVm).2
        rw [← hR] at this
        simpa [y] using this
      have h0' : P.sign (y Y) = 0 := h0
      rw [hk] at h0'
      refine he.off_sutures _ ⟨?_, by simp⟩ rfl h0'
      simp only [Complex.ofReal_re] at hρ
      rw [norm_mul, Complex.norm_real, hv1, mul_one, Real.norm_of_nonneg hρ.1.le]
      exact hρ.2.le
    · subst h
      exact hoff _ (hDs hzD) ⟨hh, h0⟩ hyr
  -- the finger against the square
  set K₂ : Set (ℂ × ℝ) := closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1
  set Ψ : ℝ → ℂ × ℝ → ℂ × ℝ := fun δ u =>
    ((1 + δ) • u.1, c * (-δ + u.2 * (T / c + 2 * δ)))
  have hΨ : Continuous (uncurry Ψ) := by
    unfold Ψ uncurry
    fun_prop
  have hΨ0 : ∀ u ∈ K₂, Ψ 0 u ∈ fingerBox ∧ 0 ≤ F.core i (e (Ψ 0 u)) := fun u hu => by
    have h2 : (Ψ 0 u).2 = u.2 * T := by simp only [Ψ]; field_simp; ring
    have hn : ‖(Ψ 0 u).1‖ ≤ 1 := by simpa [Ψ] using hu.1
    have hb : Ψ 0 u ∈ fingerBox := ⟨hn.trans (by norm_num), by
      rw [h2, abs_le]
      constructor <;> nlinarith [hu.2.1, hu.2.2, hTI.1, hTI.2]⟩
    exact ⟨hb, (he.core_iff _ hb (h2 ▸ mul_nonneg hu.2.1 hTI.1)).1.2 hn⟩
  have hnegk : ∀ q ∈ underProfile a, 0 < q.1.re → F.core i (y q.1) < 0 := fun q hq h =>
    (hRA _ (hQmem hq.1 hq.2.1).1 hq.2.1).1.2 h
  obtain ⟨U₁, U₂, hU₁, hU₂, hS₁, hS₂, hU⟩ := SeparatedNhds.of_isCompact_isCompact
    ((hUc.inter_right (isClosed_le continuous_const
      (Complex.continuous_re.comp continuous_fst) : IsClosed {q : ℂ × ℝ | η / 2 ≤ q.1.re})
      ).image_of_continuousOn
        (f.continuousOn.mono fun q hq => by
          obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := hq
          rw [show q = (q.1, (0 : ℝ)) from Prod.ext rfl h4]
          exact (hmemf h1 h2).1))
    (((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).image_of_continuousOn
      (f := fun u => e (Ψ 0 u)) (e.continuousOn.comp
        (hΨ.comp (continuous_const.prodMk continuous_id)).continuousOn fun u hu =>
          he.box_subset (hΨ0 u hu).1))
    (disjoint_left.2 fun z hz1 hz2 => by
      obtain ⟨q, ⟨hq, hqη⟩, rfl⟩ := hz1
      obtain ⟨u, hu, huq⟩ := hz2
      have h := (hΨ0 u hu).2
      rw [show e (Ψ 0 u) = _ from huq, show q = (q.1, (0 : ℝ)) from Prod.ext rfl hq.2.2.2,
        (hmemf hq.1 hq.2.1).2] at h
      exact h.not_gt (hnegk q hq ((half_pos hη).trans_le hqη)))
  -- near each point under the arc
  have hpoint : ∀ q₀ ∈ underProfile a, ∀ᶠ q in 𝓝 q₀, q ∈ f.source ∧
      (q.1.re ≤ η → f q = e (((1 + q.1.re / c₁ : ℝ) : ℂ) * Complex.exp (q.2 * Complex.I) * v,
        c * q.1.im)) ∧
      (0 ≤ q.1.im → 0 < q.1.re → ∀ j, F.core j (f q) < 0) ∧
      (0 ≤ q.1.im → (φ (f q) = 1 ↔ φ (f (q.1, 0)) = 1)) ∧
      (0 ≤ q.1.re → 0 ≤ q.1.im → a q.1.re ≤ q.1.im → (φ (f q) = 1 ↔ q.1.im = a q.1.re)) ∧
      (0 ≤ q.1.im → φ (f q) = 1 → fderiv ℝ (fun z => (φ (f (z, q.2))).im) q.1 ≠ 0) ∧
      (q.1.im = 0 → φ (f q) = 1 → fderiv ℝ (fun z => (φ (f (z, q.2))).im) q.1 1 ≠ 0) ∧
      (q.1.im = 0 → (P.sign (f q) = 0 ↔ q.1.re ∈ C)) ∧
      (η / 2 ≤ q.1.re → f q ∈ U₁) := by
    rintro ⟨z₀, s₀⟩ ⟨h1, h2, h3, rfl : s₀ = 0⟩
    obtain ⟨hs, hzD, -, -⟩ := hQmem h1 h2
    obtain ⟨hqs, hfz⟩ := hmemf h1 h2
    obtain ⟨hfT1, hfT2⟩ := hfT h1 h2
    have hY0r : z₀.re ∈ Icc 0 r := ⟨h1, not_lt.1 fun h => (h2.trans h3).not_gt (haneg _ h)⟩
    have hre := (Complex.continuous_re.comp continuous_fst).tendsto (z₀, (0 : ℝ))
    have him := (Complex.continuous_im.comp continuous_fst).tendsto (z₀, (0 : ℝ))
    have hX1 : z₀.im ≤ T / c := h3.trans
      ((hanti h1).trans (le_of_eq (haL 0 hη₀.le)))
    have hfr : z₀.re ≤ η → ∀ᶠ q in 𝓝 (z₀, (0 : ℝ)),
        (((1 + q.1.re / c₁ : ℝ), c * q.1.im), q.2) ∈ V ∧
        f q = e (((1 + q.1.re / c₁ : ℝ) : ℂ) * Complex.exp (q.2 * Complex.I) * v,
          c * q.1.im) := fun hle => by
      have habs : |z₀.re| < η₀ := by rw [abs_of_nonneg h1]; linarith
      have hV : (((1 + z₀.re / c₁ : ℝ), c * z₀.im), (0 : ℝ)) ∈ V :=
        (hfinger z₀ habs.le ⟨by linarith, by linarith [(div_lt_one hc0).2 hc]⟩).1
      have hcont : Continuous fun q : ℂ × ℝ =>
          (((1 + q.1.re / c₁ : ℝ), c * q.1.im), q.2) := by fun_prop
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (L.isOpen_domain.mem_nhds hV),
        hre.abs.eventually_lt_const habs, him.eventually_const_lt (show -η₀ < z₀.im by linarith),
        him.eventually_lt_const (show z₀.im < 1 + η₀ by linarith [(div_lt_one hc0).2 hc])]
        with q hqV hq1 hq2 hq3
      refine ⟨hqV, ?_⟩
      rw [hf, (hfinger q.1 hq1.le ⟨hq2.le, hq3.le⟩).2.2]
      exact (L.finger _ hqV).2.2.2.2
    have hF : ∀ᶠ q in 𝓝 (z₀, (0 : ℝ)), q.1.re ≤ η →
        f q = e (((1 + q.1.re / c₁ : ℝ) : ℂ) * Complex.exp (q.2 * Complex.I) * v,
          c * q.1.im) := by
      rcases lt_or_ge η z₀.re with h | h
      · exact (hre.eventually_const_lt h).mono fun q hq hle => absurd hle hq.not_ge
      · exact (hfr h).mono fun q hq _ => hq.2
    have hcore : ∀ᶠ q in 𝓝 (z₀, (0 : ℝ)), 0 ≤ q.1.im → 0 < q.1.re → F.core i (f q) < 0 := by
      rcases h1.eq_or_lt with h | h
      · filter_upwards [hfr (h ▸ hη.le)] with q hq h0 hpos
        obtain ⟨-, hρ, hx, -⟩ := L.finger _ hq.1
        rw [hq.2]
        set p : ℂ × ℝ :=
          (((1 + q.1.re / c₁ : ℝ) : ℂ) * Complex.exp (q.2 * Complex.I) * v, c * q.1.im)
        have hn : ‖p.1‖ = 1 + q.1.re / c₁ := by
          simp only [p, norm_mul, Complex.norm_exp_ofReal_mul_I, hv1, mul_one, Complex.norm_real]
          exact Real.norm_of_nonneg hρ.1.le
        have hb : p ∈ fingerBox := ⟨hn.trans_le hρ.2.le, hx.le⟩
        refine lt_of_not_ge fun hge => ?_
        have := (he.core_iff p hb (mul_nonneg hc0.le h0)).1.1 hge
        linarith [div_pos hpos (zero_lt_one.trans_le hc₁)]
      · exact (((F.continuous_core i).tendsto _).comp hfT1 |>.eventually_lt_const
          (hnegk (z₀, 0) ⟨h1, h2, h3, rfl⟩ h)).mono fun q hq _ _ => hq
    have hder : ∀ᶠ q in 𝓝 (z₀, (0 : ℝ)),
        (0 ≤ q.1.im → φ (f q) = 1 → fderiv ℝ (fun z => (φ (f (z, q.2))).im) q.1 ≠ 0) ∧
        (q.1.im = 0 → φ (f q) = 1 → fderiv ℝ (fun z => (φ (f (z, q.2))).im) q.1 1 ≠ 0) := by
      by_cases hz1 : φ (y z₀) = 1
      swap
      · filter_upwards [((hφ.contMDiff.continuous.tendsto _).comp hfT1).eventually_ne hz1]
          with q hq
        exact ⟨fun _ h => absurd h hq, fun _ h => absurd h hq⟩
      refine (eventually_slice_regular f.open_source
        (contMDiffOn_iff_contDiffOn.1 (hφ.contMDiff_im.comp_contMDiffOn hfsm)) hqs ?_
        (hgne h1 h2 hz1) fun hX => hgtr h1 hX hz1).mono fun q hq =>
          ⟨fun _ _ => hq.1, fun h _ => hq.2 h⟩
      filter_upwards [(Continuous.tendsto (by fun_prop : Continuous fun z : ℂ => (z, (0 : ℝ)))
        z₀).eventually (hfev h1 h2)] with z hz
      simp [g, hz.2.2]
    have hsheets : ∀ᶠ q in 𝓝 (z₀, (0 : ℝ)),
        (0 ≤ q.1.im → (φ (f q) = 1 ↔ φ (f (q.1, 0)) = 1)) ∧
        (0 ≤ q.1.re → 0 ≤ q.1.im → a q.1.re ≤ q.1.im →
          (φ (f q) = 1 ↔ q.1.im = a q.1.re)) := by
      refine Eventually.and ?_ ?_
      · by_cases hz1 : φ (y z₀) = 1
        · exact (hsheet h1 h2 hz1).mono fun q hq h => (hq.2 h).1.trans (hq.2 h).2.symm
        · filter_upwards [((hφ.contMDiff.continuous.tendsto _).comp hfT1).eventually_ne hz1,
            ((hφ.contMDiff.continuous.tendsto _).comp hfT2).eventually_ne hz1, hfev h1 h2]
            with q hq1 hq2 hq3 _
          rw [hq3.2.2]
          exact iff_of_false hq1 hq2
      · rcases h3.lt_or_eq with hlt | heq
        · filter_upwards [him.eventually_lt ((ha.continuous.tendsto _).comp hre) hlt]
            with q hq _ _ h
          exact absurd h (not_le.2 hq)
        have hz : z₀ = (z₀.re : ℂ) + a z₀.re * Complex.I :=
          Complex.ext (by simp) (by simpa using heq)
        have hz1 : φ (y z₀) = 1 := hz ▸ hgraph1 _ hY0r
        filter_upwards [hsheet h1 h2 hz1, (continuous_fst.tendsto (z₀, (0 : ℝ))).eventually
          (show ∀ᶠ z in 𝓝 z₀, _ from hz.symm ▸ hstrict _ hY0r)] with q hq hstr hY hX hle
        rw [(hq.2 hX).1]
        constructor
        · intro h0
          exact by_contra fun hne => hstr hY hX (hle.lt_of_ne' hne) h0
        · intro heq'
          have hYr : q.1.re ∈ Icc 0 r :=
            ⟨hY, not_lt.1 fun h => (heq' ▸ hX : 0 ≤ a q.1.re).not_gt (haneg _ h)⟩
          rw [show q.1 = (q.1.re : ℂ) + a q.1.re * Complex.I from
            Complex.ext (by simp) (by simpa using heq')]
          simp [g, hgraph1 _ hYr]
    have hsut : ∀ᶠ q in 𝓝 (z₀, (0 : ℝ)), q.1.im = 0 → (P.sign (f q) = 0 ↔ q.1.re ∈ C) := by
      by_cases hX : z₀.im = 0
      swap
      · exact (him.eventually_ne hX).mono fun q hq h => absurd h hq
      have hz : z₀ = (z₀.re : ℂ) := Complex.ext (by simp) (by simpa using hX)
      by_cases hS0 : P.sign (y z₀) = 0
      · have hl0 : ls z₀.re = 0 := by simpa [ls, ← hz] using hS0
        filter_upwards [(hpull h1 h2).eventually
            (L.suture_keep _ hzD ((hRB _ hs).2.2 hX) hS0),
          hre.eventually (eventually_nhdsWithin_iff.1 (hls _ h1 hl0)),
          hre.eventually (((C.erase z₀.re).finite_toSet.isClosed.isOpen_compl).eventually_mem
            (by simp))] with q hq hne hCq h0
        have hq' : q.1 = (q.1.re : ℂ) := Complex.ext (by simp) (by simpa using h0)
        refine hq.trans ⟨fun h => ?_, fun h => ?_⟩
        · have : q.1.re = z₀.re := by_contra fun hne' => hne hne' (by simpa [ls, y, ← hq'] using h)
          rw [this, hCmem]
          exact ⟨hY0r, hl0⟩
        · have : q.1.re = z₀.re := by_contra fun hne' =>
            hCq (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne', h⟩))
          show P.sign (k (R q.1)) = 0
          rw [hq', this, ← hz]
          exact hS0
      · filter_upwards [((P.contMDiff_sign.continuous.tendsto _).comp hfT1).eventually_ne hS0,
          hre.eventually ((C.finite_toSet.isClosed.isOpen_compl).eventually_mem
            (fun h => hS0 (by simpa [ls, ← hz] using ((hCmem _).1 (Finset.mem_coe.1 h)).2)))]
          with q hq hCq _
        exact iff_of_false hq hCq
    have hU1 : ∀ᶠ q in 𝓝 (z₀, (0 : ℝ)), η / 2 ≤ q.1.re → f q ∈ U₁ := by
      rcases lt_or_ge z₀.re (η / 2) with h | h
      · exact (hre.eventually_lt_const h).mono fun q hq h' => absurd h' hq.not_ge
      · exact (hfT1.eventually_mem (hU₁.mem_nhds
          (hfz ▸ hS₁ (mem_image_of_mem f ⟨⟨h1, h2, h3, rfl⟩, h⟩)))).mono fun q hq _ => hq
    filter_upwards [f.open_source.mem_nhds hqs, hF, hcore, hder, hsheets, hsut, hU1]
      with q hq hqF hqc hqd hqsh hqst hqU
    refine ⟨hq, hqF, fun h0 hpos j => ?_, hqsh.1, hqsh.2, hqd.1, hqd.2, hqst, hqU⟩
    by_cases hj : j = i
    · exact hj ▸ hqc h0 hpos
    · exact L.core_neg j hj _ ((hfs q).1 hq).1.2
  -- the size of the box
  have hend : ∀ᶠ q in 𝓝 ((r : ℂ), (0 : ℝ)), q.1.im = 0 → r < q.1.re →
      0 < τ * (φ (f q)).im := by
    filter_upwards [hsheet (z := (r : ℂ)) (by simp [hr.le]) (by simp) hyr,
      (continuous_fst.tendsto ((r : ℂ), (0 : ℝ))).eventually hright] with q hq hqr h0 hlt
    exact mul_pos_iff_of_signs hq.1.1 hq.1.2 (hqr h0.ge (h0 ▸ haneg _ hlt))
  obtain ⟨I, hI, J, hJ, hIJ⟩ := mem_nhds_prod_iff.1 hend
  obtain ⟨ε, hε, hεJ⟩ := Metric.mem_nhds_iff.1 hJ
  have hsep : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ u ∈ K₂, Ψ δ u ∈ e.source ∧ e (Ψ δ u) ∈ U₂ :=
    ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun u hu => (hΨ.tendsto (0, u)).eventually ((e.open_source.eventually_mem
        (he.box_subset (hΨ0 u hu).1)).and ((e.continuousAt (he.box_subset (hΨ0 u hu).1)
          ).preimage_mem_nhds (hU₂.mem_nhds (hS₂ (mem_image_of_mem _ hu)))))
  have hsmall : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < ε ∧ δ ≤ η ∧ δ < 1 - T / c :=
    ((eventually_lt_nhds hε).and (eventually_le_nhds hη)).and
      (eventually_lt_nhds (sub_pos.2 ((div_lt_one hc0).2 hc))) |>.mono
        fun δ h => ⟨h.1.1, h.1.2, h.2⟩
  obtain ⟨δ, hbox, ⟨hsepδ, hδε, hδη, hδT⟩, hδ⟩ := ((hboxev _ hpoint).and
    ((eventually_nhdsWithin_of_eventually_nhds (hsep.and hsmall)).and
      self_mem_nhdsWithin)).exists
  replace hδ : 0 < δ := hδ
  have hinjy : ∀ {z z' : ℂ}, z ∈ R.source → z' ∈ R.source → y z = y z' → z = z' :=
    fun hz hz' h => R.injOn hz hz' (L.injective_plane h)
  have hunder : ∀ q ∈ underProfile a, q ∈ f.source ∧ f q = y q.1 := fun q hq => by
    rw [show q = (q.1, (0 : ℝ)) from Prod.ext rfl hq.2.2.2]
    exact hmemf hq.1 hq.2.1
  have hopen : ∀ z ∈ f '' underProfile a, z ∉ A₀ →
      ∀ᶠ z' in 𝓝 z, z' ∈ D → z' ∈ f '' underProfile a := by
    rintro _ ⟨q, hq, rfl⟩ hzA
    have hlt : q.1.im < a q.1.re := hq.2.2.1.lt_of_ne fun h =>
      hzA (hA₀ ▸ mem_image_of_mem f ⟨hq, h⟩)
    rw [(hunder q hq).2]
    filter_upwards [L.eventually_exists_quadrant hDs hQ4 hRim hq.1 hq.2.1
      (p := fun z => z.im < a z.re) ((Complex.continuous_im.tendsto _).eventually_lt
        ((ha.continuous.comp Complex.continuous_re).tendsto _) hlt)] with z' hz' hz'D
    obtain ⟨z'', e1, e2, e3, rfl⟩ := hz' hz'D
    exact ⟨(z'', 0), ⟨e1, e2, e3.le, rfl⟩, (hunder (z'', 0) ⟨e1, e2, e3.le, rfl⟩).2⟩
  refine ⟨a, c₁, η, r, δ, τ, C, f,
    { small := ⟨hδ, hδη, hηr, hη1, by linarith [show δ < 1 - T / c from hδT], hc₁⟩
      contDiff_profile := ha
      antitone_profile := hanti
      profile_left := fun Y hY => haL Y (hY.trans hηη₀.le)
      profile_edge := ⟨har, hapos, haneg⟩
      contMDiffOn := hfsm
      contMDiffOn_symm := hfsm'
      pos_iff := fun q hq => (interior_subset ((hfs q).1 hq).2).1
      eq_zero_iff := fun q hq => (interior_subset ((hfs q).1 hq).2).2
      box_subset := fun q hq => (hbox q hq).1
      target_subset := fun x hx => L.target_subset hx.1.1
      finger := fun q hq => (hbox q hq).2.1
      core_neg := fun q hq => (hbox q hq).2.2.1
      off_discs := fun q hq _ hne h =>
        hne (L.off_discs (R q.1, q.2) ((hfs q).1 (hbox q hq).1).1.2 h)
      sheet_iff := fun q hq => (hbox q hq).2.2.2.1
      top_iff := fun q hq => (hbox q hq).2.2.2.2.1 hq.1.1
      regular := fun q hq => (hbox q hq).2.2.2.2.2.1
      transverse := fun q hq => (hbox q hq).2.2.2.2.2.2.1
      suture_iff := fun q hq => (hbox q hq).2.2.2.2.2.2.2.1
      sutures_between := hCbetween
      apart := fun q hq hqη u hu1 hu2 heq => ?_
      image_arc := hA₀
      image_under := ?_
      under_open := hopen
      above_disjoint := fun ρ hρ x hx => ?_
      side := ⟨hτ, ?_, ?_⟩ }⟩
  · have hd : 0 < T / c + 2 * δ := by linarith [div_pos hT0 hc0]
    have hd1 : (0 : ℝ) < 1 + δ := by linarith
    obtain ⟨-, h2⟩ := hsepδ ((1 + δ)⁻¹ • u.1, (u.2 + δ) / (T / c + 2 * δ))
      ⟨by rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hd1.le,
        inv_mul_le_one₀ hd1]; exact hu1,
        div_nonneg (by linarith [hu2.1]) hd.le, (div_le_one hd).2 (by linarith [hu2.2])⟩
    have hΨu : Ψ δ ((1 + δ)⁻¹ • u.1, (u.2 + δ) / (T / c + 2 * δ)) = (u.1, c * u.2) :=
      Prod.ext (smul_inv_smul₀ hd1.ne' u.1) (by
        show c * (-δ + (u.2 + δ) / (T / c + 2 * δ) * (T / c + 2 * δ)) = c * u.2
        rw [div_mul_cancel₀ _ hd.ne']
        ring)
    rw [hΨu, heq] at h2
    exact disjoint_left.1 hU ((hbox q hq).2.2.2.2.2.2.2.2 hqη) h2
  · rintro _ ⟨q, hq, rfl⟩
    rw [(hunder q hq).2]
    exact (hQmem hq.1 hq.2.1).2.1
  · set U := f '' underProfile a
    set Y := connectedComponentIn (D \ A₀) (e ((ρ : ℂ) * v, x))
    have hUcl : IsClosed U :=
      (hUc.image_of_continuousOn (f.continuousOn.mono fun q hq => (hunder q hq).1)).isClosed
    have hA₀U : A₀ ⊆ U := hA₀ ▸ image_mono fun q hq => hq.1
    have hx0 : 0 ≤ x := hT0.le.trans hx.1.le
    have hx1 : x ≤ 1 := hx.2.trans hc1.le
    have hbox' : ∀ ρ' ∈ Icc (1 : ℝ) 4, ((ρ' : ℂ) * v, x) ∈ fingerBox ∧
        e ((ρ' : ℂ) * v, x) ∈ D \ A₀ := fun ρ' hρ' => by
      have hn : ‖(ρ' : ℂ) * v‖ = ρ' := by
        simp [hv1, (zero_le_one.trans hρ'.1 : (0 : ℝ) ≤ ρ')]
      have hb : ((ρ' : ℂ) * v, x) ∈ fingerBox :=
        ⟨hn.trans_le hρ'.2, abs_le.2 ⟨by linarith, hx1⟩⟩
      refine ⟨hb, he.ray_mem hv hρ' hTI ⟨hx0, hx1⟩, fun h => ?_⟩
      exact hx.1.not_ge
        (hgap x ((he.sheet_iff _ hb hx0).1 (connectedComponentIn_subset _ _ h).2) hx.2)
    have h1 : e (v, x) ∈ Y ∧ e (v, x) ∉ U := by
      refine ⟨?_, ?_⟩
      · refine (isPreconnected_Icc.image (fun ρ' : ℝ => e ((ρ' : ℂ) * v, x))
          (e.continuousOn.comp (by fun_prop) fun ρ' hρ' =>
            he.box_subset (hbox' ρ' ⟨hρ'.1, hρ'.2.trans hρ.2⟩).1)).subset_connectedComponentIn
          ⟨ρ, ⟨hρ.1, le_rfl⟩, rfl⟩ ?_ ⟨1, ⟨le_rfl, hρ.1⟩, by simp⟩
        rintro _ ⟨ρ', hρ', rfl⟩
        exact (hbox' ρ' ⟨hρ'.1, hρ'.2.trans hρ.2⟩).2
      · rintro ⟨q, hq, heq⟩
        rw [(hunder q hq).2] at heq
        have hX : x / c ≤ 1 := (div_le_one hc0).2 hx.2
        have hX0 : 0 ≤ x / c := div_nonneg hx0 hc0.le
        obtain ⟨hVm, hs, hR⟩ := hfinger (((x / c : ℝ) : ℂ) * Complex.I)
          (by simp [hη₀.le]) ⟨by simp; linarith, by simp; linarith⟩
        have hk : y (((x / c : ℝ) : ℂ) * Complex.I) = e (v, x) := by
          have := (L.plane_reading hVm).2
          rw [← hR] at this
          simpa [y, mul_div_cancel₀ _ hc0.ne'] using this
        have hqeq := hinjy (hQmem hq.1 hq.2.1).1 hs (heq.trans hk.symm)
        have := hq.2.2.1.trans (hanti hq.1)
        rw [hqeq, haL 0 hη₀.le] at this
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_one, mul_zero, add_zero] at this
        rw [div_le_div_iff_of_pos_right hc0] at this
        linarith [hx.1]
    exact disjoint_connectedComponentIn hUcl (fun z hzDA hzU =>
      hopen z hzU hzDA.2) h1.1 h1.2
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((Complex.continuous_ofReal.tendsto r).eventually_mem hI)] with Y hY hYI s hs
    have hsJ : s ∈ J := hεJ (mem_ball_zero_iff.2 (by
      rw [Real.norm_eq_abs]
      exact hs.trans_lt hδε))
    exact hIJ (show ((Y : ℂ), s) ∈ I ×ˢ J from ⟨hYI, hsJ⟩) (by simp) (by simpa using hY)
  · rw [(hmemf (z := (r : ℂ)) (by simp [hr.le]) (by simp)).2]
    filter_upwards [L.eventually_exists_quadrant hDs hQ4 hRim (z₀ := (r : ℂ))
      (by simp [hr.le]) (by simp) hright] with x hx hxD hxU
    obtain ⟨z, e1, e2, e3, rfl⟩ := hx hxD
    exact e3 e2 (not_le.1 fun h => hxU ⟨(z, 0), ⟨e1, e2, h, rfl⟩,
      (hunder (z, 0) ⟨e1, e2, h, rfl⟩).2⟩)

end Canon.Sutured

end
