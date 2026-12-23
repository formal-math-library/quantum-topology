/-
The number of zeros of solutions on discs across a surface, for fields that move.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.DiscWinding
import Canon.Lemmas.SeibergWitten.LargeField.WindingQuotient
import Canon.Lemmas.SeibergWitten.MovingPath.AxisChange
import Canon.Lemmas.SeibergWitten.MovingPath.SheetPhase
import Canon.Lemmas.SeibergWitten.MovingPath.SmallPoints

/-!
# The number of zeros on discs across a surface

Let the zeros of solutions tend to a surface. On small discs across the surface the number of zeros
is a winding number. It does not depend on the coordinates, and it is locally constant along the
surface.

## Main results

* `SeibergWitten.MovingPath.eventually_discCount_eq_one`,
  `SeibergWitten.MovingPath.countsOneOver_of_isPreconnected`: the number is one if it is one
  somewhere.
-/

open Complex EmbeddedContact EmbeddedContact.Ends Filter Manifold MeasureTheory Metric Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexPosition
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))

include hdir

/-- The number of zeros on a disc is a winding number. -/
theorem exists_hasWinding_discCount {r D : ℝ} (hr : 0 < r) {W : ℝ → Y → Fin 3 → ℝ} {A : Set Y}
    {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ}
    (hW : ∀ t, ∀ y ∈ A, W t y = (r * l t y) • v t y ∧ IsFieldAt e D l v t y)
    {z : ℝ → MonopoleFloer.Field Y}
    (hz : MonopoleFloer.IsSmoothFamily fun t => ((z t).1, (√r)⁻¹ • (z t).2)) {Ψ : ℂ × ℂ → ℝ × Y}
    (hΨ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Ψ (ball 0 2))
    (hΨA : MapsTo Ψ (ball 0 2) (univ ×ˢ A)) {q : ℂ × ℂ → ℍ[ℝ]} (hq : IsUnitSection he u W Ψ q) :
    let w := fieldCoordinate he u (fieldLength r W) (fun t => ((z t).1, (√r)⁻¹ • (z t).2)) Ψ q
    ContinuousOn w (ball 0 2) ∧ ((∀ x : ℂ, ‖x‖ = 1 → 3 / 4 ≤ ‖w (0, x)‖ ^ 2) →
      ∃ k : ℤ, HasWinding (fun t => w (0, exp (2 * Real.pi * t * I))) 1 k ∧
        discCount he u r W z Ψ q = k) := by
  intro w
  have hA := hW 0 _ (hΨA (mem_ball_self two_pos)).2
  have hw : ContDiffOn ℝ ∞ w (ball 0 2) := by
    refine (contDiffOn_fieldCoordinate (he := he) (u := u) (l := l) hdir hΨ hq.1
      hA.2.smooth_length (fun p hp => (hW _ _ (hΨA hp).2).2.length_bounds.2.1) hz).congr
        fun p hp => ?_
    obtain ⟨h1, h2⟩ := hW (Ψ p).1 _ (hΨA hp).2
    simp only [w, fieldCoordinate]
    rw [fieldLength_eq hr h2.length_bounds.2.1.le h2.eventually_dotProduct_self.self_of_nhds h1]
  exact ⟨hw.continuousOn, fun h => exists_hasWinding_eq_integral isOpen_ball hw
    (contDiffOn_lineConnection hdir isOpen_ball hΨ hq.1 hz.1) (fun x hx => by
      simpa using hx.trans_lt one_lt_two) h⟩

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  [T2Space Y] (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir

variable {N : ℕ} {κ : Y → EuclideanSpace ℝ (Fin N)}
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))
  {ι : Type*} {r : ℕ → ℝ} {W : ℕ → ℝ → Y → Fin 3 → ℝ} {d : ℝ → Y → Fin 3 → ℝ} {S : Set (ℝ × Y)}
  {O : Set Y} {z : ι → ℕ → ℝ → MonopoleFloer.Field Y} (hr : Tendsto r atTop atTop)
  (hz : HaveBoundsOver he u r W d O z)

include hn hκ hr hz

/-- The number of zeros does not depend on the coordinates. -/
theorem HaveBoundsOver.eventually_discCount_eq (hO : IsOpen O) (j : ι)
    (h0 : ∀ A, IsCompact A → A ⊆ O → ∀ η > 0,
      ∀ᶠ n in atTop, IsNearOver κ A η (zeroSet he u (W n) (z j n)) S)
    {A : Set Y} (hA : IsCompact A) (hAO : A ⊆ O) (K : ℝ) : ∀ᶠ n in atTop, ∀ Ψ J q Ψ' J' q' ζ,
      IsAxisChart he d K S Ψ J → MapsTo Ψ (ball 0 2) (univ ×ˢ A) → IsUnitSection he u (W n) Ψ q →
      IsAxisChart he d K S Ψ' J' → MapsTo Ψ' (ball 0 2) (univ ×ˢ A) →
      IsUnitSection he u (W n) Ψ' q' → ‖ζ‖ ≤ 1 / 2 → Ψ' 0 = Ψ (ζ, 0) →
        discCount he u (r n) (W n) (z j n) Ψ' q' = discCount he u (r n) (W n) (z j n) Ψ q := by
  obtain ⟨ε, M, hε, hε1, hM, hdisc⟩ := exists_disc_of_isAxisChart he K
  obtain ⟨δ, hδ, hδε, hδM⟩ : ∃ δ, 0 < δ ∧ δ ≤ ε ∧ 2 * δ * M ≤ ε :=
    ⟨min ε (ε / (2 * M)), by positivity, min_le_left _ _, by
      have h1 := min_le_right ε (ε / (2 * M))
      rw [le_div_iff₀ (by positivity)] at h1
      linarith⟩
  obtain ⟨A₁, C, hA₁, hA₁O, hC, hsmall⟩ := hz.exists_norm_snd_le hdir hn hκ hr hA hO hAO K
  obtain ⟨D, hD⟩ := hz A hA hAO
  obtain ⟨η, hη, hη1, hηδ⟩ : ∃ η, 0 < η ∧ C * η ≤ 1 ∧ 2 * (C * η) ≤ δ :=
    ⟨min (1 / C) (δ / (2 * C)), by positivity, by
      rw [← le_div_iff₀' hC]
      exact min_le_left _ _, by
      have h1 := min_le_right (1 / C) (δ / (2 * C))
      rw [le_div_iff₀ (by positivity)] at h1
      linarith⟩
  filter_upwards [hsmall, hD, h0 A₁ hA₁ hA₁O η hη, hr.eventually_gt_atTop 0,
    (Real.tendsto_sqrt_atTop.comp hr).eventually_gt_atTop (2 * C / δ)]
    with n hsmall hD h0 hr0 hr1 Ψ J q Ψ' J' q' ζ hΨ hΨA hq hΨ' hΨA' hq' hζ h00
  obtain ⟨l, v, hlv, hD⟩ := hD
  have hR : 0 < √(r n) := Real.sqrt_pos.2 hr0
  have hCδ : C * (η + 1 / √(r n)) < δ := by
    rw [Function.comp_apply, div_lt_iff₀ hδ] at hr1
    have h1 : C * (1 / √(r n)) < δ / 2 := by
      rw [mul_one_div, div_lt_iff₀ hR]
      linarith
    linarith
  set z' : ℝ → MonopoleFloer.Field Y := fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2)
  have hv {p : ℝ × Y} (hp : p ∈ univ ×ˢ A) : fieldDirection (W n) p.1 p.2 ⬝ᵥ
      fieldDirection (W n) p.1 p.2 = 1 ∧ 0 < fieldLength (r n) (W n) p.1 p.2 := by
    obtain ⟨h1, h2, -⟩ := hlv p.1 p.2 hp.2
    have h3 := h2.eventually_dotProduct_self.self_of_nhds
    rw [fieldDirection_eq (mul_pos hr0 h2.length_bounds.2.1) h3 h1,
      fieldLength_eq hr0 h2.length_bounds.2.1.le h3 h1]
    exact ⟨h3, h2.length_bounds.2.1⟩
  -- the section is long away from the axis
  have hlong {Ψ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {q : ℂ × ℂ → ℍ[ℝ]}
      (hΨ : IsAxisChart he d K S Ψ J) (hΨA : MapsTo Ψ (ball 0 2) (univ ×ˢ A))
      (hq : IsUnitSection he u (W n) Ψ q) (p : ℂ × ℂ) (hp : p ∈ closedBall (0 : ℂ × ℂ) 1)
      (hpδ : δ ≤ ‖p.2‖) :
      3 / 4 ≤ ‖fieldCoordinate he u (fieldLength (r n) (W n)) z' Ψ q p‖ ^ 2 := by
    by_contra! h1
    have hp2 := closedBall_subset_ball one_lt_two hp
    obtain ⟨h2, h3⟩ := hv (hΨA hp2)
    rw [norm_fieldCoordinate hn h2 (hq.2 p hp2).1 (hq.2 p hp2).2, div_pow, Real.sq_sqrt h3.le,
      div_lt_iff₀ h3] at h1
    exact (hCδ.trans_le hpδ).not_ge (hsmall j η S d Ψ J hη1 h0 hΨ hΨA p hp h1)
  have hsm : MonopoleFloer.IsSmoothFamily z' :=
    ((hD j).1 0 _ (hΨA (mem_ball_self two_pos)).2).smooth
  have hx1 {x : ℂ} (hx : ‖x‖ = 1) : ((0 : ℂ), x) ∈ closedBall (0 : ℂ × ℂ) 1 ∧ δ ≤ ‖x‖ :=
    ⟨by simp [hx], by linarith⟩
  have hb12 : closedBall (0 : ℂ × ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball one_lt_two
  obtain ⟨hwc, hwk⟩ := exists_hasWinding_discCount (D := D) hdir hr0 (fun t y hy =>
    ⟨(hlv t y hy).1, (hlv t y hy).2.1⟩) hsm hΨ.contMDiffOn hΨA hq
  obtain ⟨hwc', hwk'⟩ := exists_hasWinding_discCount (D := D) hdir hr0 (fun t y hy =>
    ⟨(hlv t y hy).1, (hlv t y hy).2.1⟩) hsm hΨ'.contMDiffOn hΨA' hq'
  obtain ⟨k, hk, hkd⟩ := hwk fun x hx => hlong hΨ hΨA hq _ (hx1 hx).1 (hx1 hx).2
  obtain ⟨k', hk', hkd'⟩ := hwk' fun x hx => hlong hΨ' hΨA' hq' _ (hx1 hx).1 (hx1 hx).2
  obtain ⟨g, c, hg, hcM, hcε, hgx⟩ := hdisc d S Ψ J Ψ' J' ζ hΨ hΨ' hζ h00
  have hc : 0 < ‖c‖ := pos_of_mul_pos_right (one_pos.trans_le hcM) hM.le
  have hne {a : ℂ} (ha : 3 / 4 ≤ ‖a‖ ^ 2) : a ≠ 0 := fun h1 => by norm_num [h1] at ha
  have hε2 {x : ℂ} (hx : x ∈ closedBall 0 ε) : ((0 : ℂ), x) ∈ ball (0 : ℂ × ℂ) 2 := by
    simpa using (mem_closedBall_zero_iff.1 hx).trans_lt (hε1.trans_lt one_lt_two)
  rw [hkd, hkd', hk'.unique (hasWinding_of_disc (m := fun x => conj (spinorQuotient
    (direction he u (Ψ' (0, x)).2) (q (g x)) (q' (0, x)))) (δ := δ) (hwc.mono hb12)
      (hwc'.mono hb12) (fun p hp hpδ => ⟨hne (hlong hΨ hΨA hq p hp hpδ),
        hne (hlong hΨ' hΨA' hq' p hp hpδ)⟩) hε hε1 hδε (norm_pos_iff.1 hc) hcε ?_ hg ?_
          (fun x hx => ?_) hk)]
  · calc 2 * δ ≤ 2 * δ * (M * ‖c‖) := le_mul_of_one_le_right (by positivity) hcM
      _ = 2 * δ * M * ‖c‖ := by ring
      _ ≤ ε * ‖c‖ := by gcongr
      _ = ‖c‖ * ε := mul_comm _ _
  · have h1 : ContinuousOn (fun x : ℂ => ((0 : ℂ), x)) (closedBall 0 ε) := by fun_prop
    have h2 := hq.1.continuousOn.comp hg fun x hx => hb12 (hgx x hx).1
    have h3 := hq'.1.continuousOn.comp h1 fun x hx => hε2 hx
    have h4 : ContinuousOn (fun x => imQ (direction he u (Ψ' (0, x)).2)) (closedBall 0 ε) :=
      (imQCLM.continuous.comp hdir.continuous).comp_continuousOn (continuous_snd.comp_continuousOn
        (hΨ'.contMDiffOn.continuousOn.comp h1 fun x hx => hε2 hx))
    exact continuous_conj.comp_continuousOn (equivRealProdCLM.symm.continuous.comp_continuousOn
      ((h2.inner (𝕜 := ℝ) h3).prodMk ((h2.mul h4).inner (𝕜 := ℝ) h3).neg))
  · obtain ⟨h1, h2, h3⟩ := hgx x hx
    have h4 := hq.2 _ (hb12 h1)
    have h5 := hq'.2 _ (hε2 hx)
    rw [h2] at h4
    obtain ⟨h6, -⟩ := hv (hΨA' (hε2 hx))
    refine ⟨h1, h3, ?_, ?_⟩
    · rw [map_ne_zero, ← norm_ne_zero_iff, norm_spinorQuotient (hn _) h4.2 h5.2 h4.1, h5.1]
      exact one_ne_zero
    · rw [fieldCoordinate_eq hn h6 h5.2, fieldCoordinate_eq hn (by rwa [h2]) (h2 ▸ h4.2), h2,
        alphaField, spinorInner_eq_mul (hn _) h4.1 h4.2 (imQ_mul_alphaPart h6 (hn _)) h5.2,
        ← spinorInner_eq_spinorQuotient]
      ring

variable {d' : ℤˣ → Y → Fin 3 → ℝ} {L : ℤˣ → Set Y} (hS : IsSteadySurface he d S O d' L) (j : ι)
  (h0 : ∀ A, IsCompact A → A ⊆ O → ∀ η > 0,
    ∀ᶠ n in atTop, IsNearOver κ A η (zeroSet he u (W n) (z j n)) S)
  {B : Set (ℝ × Y)} {K₀ : ℝ} {A₀ : Set Y} (hA₀ : IsCompact A₀) (hA₀O : A₀ ⊆ O)
  (hB : ∀ᶠ n in atTop, ∀ p ∈ B, ∃ Ψ J q, Ψ 0 = p ∧ IsAxisChart he d K₀ S Ψ J ∧
    MapsTo Ψ (ball 0 2) (univ ×ˢ A₀) ∧ IsUnitSection he u (W n) Ψ q ∧
      discCount he u (r n) (W n) (z j n) Ψ q = 1)

include hS h0 hA₀ hA₀O hB

/-- **The number of zeros** on discs across a surface is one at the points of `C` if they are joined
to points where it is one. -/
theorem eventually_discCount_eq_one {A' : Set Y} (hA' : IsCompact A') (hA'O : A' ⊆ O)
    {C : Set (ℝ × Y)} (hC : ∀ p ∈ C, ∃ T ⊆ S ∩ univ ×ˢ A', IsPreconnected T ∧ p ∈ T ∧
      (T ∩ B).Nonempty) {A : Set Y} (hA : IsCompact A) (hAO : A ⊆ O) (K : ℝ) :
    ∀ᶠ n in atTop, ∀ Ψ J q, Ψ 0 ∈ C → IsAxisChart he d K S Ψ J →
      MapsTo Ψ (ball 0 2) (univ ×ˢ A) → IsUnitSection he u (W n) Ψ q →
        discCount he u (r n) (W n) (z j n) Ψ q = 1 := by
  obtain ⟨K₁, A₁, hA₁, hA₁O, hchart⟩ := hS.exists_isAxisChart A' hA' hA'O
  obtain ⟨D, hD⟩ := hz A₁ hA₁ hA₁O
  obtain ⟨c, hc, hunit⟩ := exists_unit_section_of_le (he := he) hdir hn D
  obtain ⟨s, hs, hs1, hsK⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s * K₁ ≤ c := by
    refine ⟨min 1 (c / (|K₁| + 1)), by positivity, min_le_left _ _, ?_⟩
    have h2 := min_le_right 1 (c / (|K₁| + 1))
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 : 0 < min 1 (c / (|K₁| + 1)) := by positivity
    nlinarith [le_abs_self K₁]
  obtain ⟨K₂, hK, hK₀, hK₁⟩ : ∃ K₂, K ≤ K₂ ∧ K₀ ≤ K₂ ∧ K₁ / s ≤ K₂ :=
    ⟨max (max K K₀) (K₁ / s), by simp, by simp, by simp⟩
  filter_upwards [hB, hD, hr.eventually_gt_atTop 0, hz.eventually_discCount_eq hdir hn hκ hr
    hS.isOpen j h0 ((hA.union hA₀).union hA₁) (union_subset (union_subset hAO hA₀O) hA₁O) K₂]
    with n hB hD hr0 hcomp Ψ J q hΨC hΨ hΨA hq
  obtain ⟨l, v, hlv, -⟩ := hD
  obtain ⟨T, hTS, hTc, hpT, b, hbT, hbB⟩ := hC _ hΨC
  -- coordinates with unit sections
  have h2 (p : ℝ × Y) : ∃ Ψ J q, p ∈ T → Ψ 0 = p ∧ IsAxisChart he d K₂ S Ψ J ∧
      MapsTo Ψ (ball 0 2) (univ ×ˢ (A ∪ A₀ ∪ A₁)) ∧ IsUnitSection he u (W n) Ψ q := by
    by_cases hp : p ∈ T
    · obtain ⟨Ψ₀, J₀, h3, h4, h5⟩ := hchart p (hTS hp).1 (hTS hp).2.2
      obtain ⟨h6, -, h7⟩ := h4.comp_smul_zero hs hs1
      have h8 : MapsTo (fun x => Ψ₀ (s • x)) (ball 0 2) (univ ×ˢ A₁) := fun x hx => h5 (by
        rw [mem_ball_zero_iff] at hx ⊢
        rw [norm_smul, Real.norm_of_nonneg hs.le]
        exact (mul_le_of_le_one_left (norm_nonneg x) hs1).trans_lt hx)
      obtain ⟨q, hq, hq1⟩ := hunit l v _ h6.contMDiffOn fun x hx =>
        ⟨(hlv _ _ (h8 hx).2).2.1, fun y => (h7 x hx y).trans (by gcongr)⟩
      refine ⟨_, _, q, fun _ => ⟨by simpa using h3, h6.of_le hK₁,
        h8.mono_right (prod_mono subset_rfl subset_union_right), hq, fun x hx => ?_⟩⟩
      obtain ⟨h9, h10, -⟩ := hlv (Ψ₀ (s • x)).1 _ (h8 hx).2
      rw [fieldDirection_eq (mul_pos hr0 h10.length_bounds.2.1)
        h10.eventually_dotProduct_self.self_of_nhds h9]
      exact hq1 x hx
    · exact ⟨Ψ, J, q, fun h => (hp h).elim⟩
  choose Ψ₁ J₁ q₁ h2 using h2
  have h3 := hTc.induction₂ (fun x y => discCount he u (r n) (W n) (z j n) (Ψ₁ x) (q₁ x) =
    discCount he u (r n) (W n) (z j n) (Ψ₁ y) (q₁ y)) (fun x hx => ?_) (fun _ _ _ _ _ _ => Eq.trans)
      (fun _ _ _ _ => Eq.symm) hbT hpT
  · obtain ⟨Ψb, Jb, qb, h4, h5, h6, h7, h8⟩ := hB b hbB
    obtain ⟨h9, h10, h11, h12⟩ := h2 b hbT
    obtain ⟨h9', h10', h11', h12'⟩ := h2 _ hpT
    have h13 := hcomp Ψb Jb qb (Ψ₁ b) (J₁ b) (q₁ b) 0 (h5.of_le hK₀) (h6.mono_right (prod_mono
      subset_rfl (subset_union_right.trans subset_union_left))) h7 h10 h11 h12 (by simp)
        (h9.trans h4.symm)
    have h14 := hcomp _ (J₁ (Ψ 0)) _ Ψ J q 0 h10' h11' h12' (hΨ.of_le hK) (hΨA.mono_right (prod_mono
      subset_rfl (subset_union_left.trans subset_union_left))) hq (by simp) h9'.symm
    rw [h14, ← h3, h13, h8]
  · obtain ⟨h3, h4, h5, h6⟩ := h2 x hx
    have h7 : ball (0 : ℂ × ℂ) (1 / 2) ⊆ ball 0 2 := ball_subset_ball (by norm_num)
    have h8 : Ψ₁ x '' ball 0 (1 / 2) ∈ 𝓝 x := (h4.isBox.isOpen_image isOpen_ball isOpen_ball
      h7).mem_nhds ⟨0, mem_ball_self one_half_pos, h3⟩
    filter_upwards [nhdsWithin_le_nhds h8, self_mem_nhdsWithin] with y hy hyT
    obtain ⟨a, ha, hay⟩ := hy
    obtain ⟨h9, h10, h11, h12⟩ := h2 y hyT
    have h13 : a.2 = 0 := (h4.mem_iff a (h7 ha)).1 (hay ▸ (hTS hyT).1)
    refine (hcomp _ (J₁ x) _ _ (J₁ y) _ a.1 h4 h5 h6 h10 h11 h12
      ((norm_fst_le a).trans (mem_ball_zero_iff.1 ha).le) ?_).symm
    rw [h9, ← hay, ← h13]

/-- **The number of zeros** on discs across a surface is one if it is one somewhere. -/
theorem countsOneOver_of_isPreconnected
    (h1 : ∀ A, IsCompact A → A ⊆ O → ∃ A', IsCompact A' ∧ A' ⊆ O ∧ ∀ p ∈ S, p.2 ∈ A →
      ∃ T ⊆ S ∩ univ ×ˢ A', IsPreconnected T ∧ p ∈ T ∧ (T ∩ B).Nonempty) :
    CountsOneOver he u r W d S O (z j) := by
  intro A K hA hAO
  obtain ⟨A', hA', hA'O, hT⟩ := h1 A hA hAO
  filter_upwards [eventually_discCount_eq_one hdir hn hκ hr hz hS j h0 hA₀ hA₀O hB hA' hA'O
    (C := S ∩ {p | p.2 ∈ A}) (fun p hp => hT p hp.1 hp.2) hA hAO K] with n h Ψ J q hΨ hΨA hq
  have hb0 : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := mem_ball_self two_pos
  exact h Ψ J q ⟨(hΨ.mem_iff 0 hb0).2 rfl, (hΨA hb0).2⟩ hΨ hΨA hq

end SeibergWitten.MovingPath
