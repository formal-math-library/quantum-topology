import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Glue
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Profiles
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.SquareTube

/-!
# Coordinates along a finger and a square tube

A finger wrapped round its core by a strip and the tube about the part of a square under its top
arc, entered slowly and squeezed to a thin band, form one chart of a long box.

## Main definitions

* `Canon.Sutured.Frame.IsJoinedChart`

## Main results

* `Canon.Sutured.Frame.IsSquareTube.exists_joinedChart`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}

/-- The coordinates of the square tube as functions of `(y + t i, x)`. -/
def squareCoordinates (κ ψ : ℝ → ℝ) (cap : ℝ → ℝ → ℝ) (m : ℝ → ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  ((κ p.1.re : ℂ) + (cap (m (κ p.1.re)) p.2 : ℂ) * Complex.I, ψ p.1.im)

/-- A chart `f` of the box of length `Λ` that left of `y = 3 / 2` is the finger `e` read by the
strip `p` and right of `y = 1 / 2` the square tube `f'` read by the progress `κ`, the angle `ψ`
and the band cap `cap` at the height `a + δ / 2`. -/
structure Frame.IsJoinedChart (F : Frame O P) (φ : N → ℂ) (v : ℂ) (T c : ℝ) (a : ℝ → ℝ)
    (η r δ : ℝ) (e f' : OpenPartialHomeomorph (ℂ × ℝ) N) (Λ : ℝ) (p : ℂ → ℂ) (κ ψ : ℝ → ℝ)
    (cap : ℝ → ℝ → ℝ) (f : OpenPartialHomeomorph (ℂ × ℝ) N) : Prop where
  isLevelChart : IsLevelChart P.height f
  box_subset : slideBox Λ ⊆ f.source
  source_subset : ∀ q ∈ f.source, |q.1.re| < Λ + 1 ∧ |q.1.im| < 4
  /-- Left of `y = 3 / 2` the finger. -/
  eq_finger : ∀ q : ℂ × ℝ, |q.1.re| < Λ + 1 → |q.1.im| < 4 → q.1.re < 3 / 2 →
    f q = e (p q.1, c * cap (T / c + δ / 2) q.2)
  /-- Right of `y = 1 / 2` the square tube. -/
  eq_square : ∀ q : ℂ × ℝ, |q.1.re| < Λ + 1 → |q.1.im| < 4 → 1 / 2 < q.1.re →
    f q = f' (squareCoordinates κ ψ cap (fun Y => a Y + δ / 2) q)
  finger_mem : ∀ q : ℂ × ℝ, |q.1.re| < Λ + 1 → |q.1.im| < 4 →
    (p q.1, c * cap (T / c + δ / 2) q.2) ∈ fingerBox ∧
      cap (T / c + δ / 2) q.2 ∈ Ioo (-δ) (T / c + δ)
  square_mem : ∀ q : ℂ × ℝ, |q.1.re| < Λ + 1 → |q.1.im| < 4 → 1 / 2 < q.1.re →
    squareCoordinates κ ψ cap (fun Y => a Y + δ / 2) q ∈ squareBox a r δ ∧ 0 < κ q.1.re ∧
      0 < ψ q.1.im ∧ 0 < a (κ q.1.re) + δ / 2
  progress : ContDiff ℝ ∞ κ ∧ (∀ y, 0 < deriv κ y) ∧ StrictMono κ ∧ κ 2 = r ∧
    ∀ y ≤ 3 / 2, κ y ≤ η

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- The coordinates of the square tube are an immersion. -/
private theorem bijective_fderiv_squareCoordinates {κ ψ : ℝ → ℝ} {cap : ℝ → ℝ → ℝ} {m : ℝ → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hψ : ContDiff ℝ ∞ ψ) (hcap : ContDiff ℝ ∞ (uncurry cap))
    (hm : ContDiff ℝ ∞ m) {q : ℂ × ℝ} (hκd : deriv κ q.1.re ≠ 0) (hψd : deriv ψ q.1.im ≠ 0)
    (hcd : deriv (cap (m (κ q.1.re))) q.2 ≠ 0) :
    ContDiff ℝ ∞ (squareCoordinates κ ψ cap m) ∧
      Bijective (fderiv ℝ (squareCoordinates κ ψ cap m) q) := by
  have hre : ContDiff ℝ ∞ fun q : ℂ × ℝ => κ q.1.re :=
    hκ.comp (Complex.reCLM.contDiff.comp contDiff_fst)
  have hΨ : ContDiff ℝ ∞ fun q : ℂ × ℝ => cap (m (κ q.1.re)) q.2 :=
    hcap.comp ((hm.comp hre).prodMk contDiff_snd)
  have hs : ContDiff ℝ ∞ (squareCoordinates κ ψ cap m) :=
    ((Complex.ofRealCLM.contDiff.comp hre).add
      ((Complex.ofRealCLM.contDiff.comp hΨ).mul contDiff_const)).prodMk
      (hψ.comp (Complex.imCLM.contDiff.comp contDiff_fst))
  refine ⟨hs, ?_⟩
  set L := fderiv ℝ (squareCoordinates κ ψ cap m) q
  have hd : HasFDerivAt (squareCoordinates κ ψ cap m) L q :=
    (hs.differentiable (by simp) q).hasFDerivAt
  have h1 : ∀ u, (L u).1.re = deriv κ q.1.re * u.1.re := fun u => by
    have e1 := ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt.comp q hd)
    have e2 := ((hκ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt q
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt)
    have := DFunLike.congr_fun ((e1.congr_of_eventuallyEq
      (Eventually.of_forall fun q => by simp [squareCoordinates])).unique e2) u
    simpa using this
  have h2 : ∀ u, (L u).2 = deriv ψ q.1.im * u.1.im := fun u => by
    have e1 := ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp q hd)
    have e2 := ((hψ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt q
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt)
    have := DFunLike.congr_fun ((e1.congr_of_eventuallyEq
      (Eventually.of_forall fun q => by simp [squareCoordinates])).unique e2) u
    simpa using this
  have h3 : ∀ x : ℝ, (L (0, x)).1.im = x * deriv (cap (m (κ q.1.re))) q.2 := fun x => by
    have hline : HasDerivAt (fun s : ℝ => ((q.1, s) : ℂ × ℝ)) (0, 1) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    have e1 := (((Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt.comp q hd
      ).comp_hasDerivAt q.2 hline).congr_of_eventuallyEq
      (f₁ := cap (m (κ q.1.re))) (Eventually.of_forall fun s => by simp [squareCoordinates])
    rw [e1.deriv, show ((0, x) : ℂ × ℝ) = x • ((0, 1) : ℂ × ℝ) by simp, map_smul]
    simp
  have hinj : Injective L := (injective_iff_map_eq_zero _).2 fun u hu => by
    have a1 := h1 u
    have a2 := h2 u
    rw [hu] at a1 a2
    have hu1 : u.1 = 0 := Complex.ext (by simpa [hκd] using a1.symm) (by simpa [hψd] using a2.symm)
    have hu' : u = (0, u.2) := Prod.ext hu1 rfl
    have a3 := h3 u.2
    rw [← hu', hu] at a3
    rw [hu']
    simpa [hcd] using a3.symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective (K := ℝ)
    (f := (L : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ))).1 hinj⟩

/-- A finger and a square tube join to a chart of each long box, for suitable slow progress. -/
theorem Frame.IsSquareTube.exists_joinedChart {F : Frame O P} {φ : N → ℂ} {i : Fin F.card}
    {M : Finset ℂ} {Lv : Finset ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N}
    (he : F.IsFingerChart φ i M Lv e) {v : ℂ} (hv : ‖v‖ = 1) {T c : ℝ} (hT : 0 < T) (hc : 0 < c)
    (hc1 : c ≤ 1)
    {W D A₀ : Set N} {a : ℝ → ℝ} {c₁ η r δ τ : ℝ} {C : Finset ℝ}
    {f' : OpenPartialHomeomorph (ℂ × ℝ) N}
    (hsq : F.IsSquareTube φ e v T c W D A₀ a c₁ η r δ τ C f') {Λ : ℝ} (hΛ : 4 ≤ Λ)
    {r₀ : ℝ} {ψ : ℝ → ℝ} (hr₀ : 0 < r₀ ∧ r₀ < 1 / 4) (hψ : ContDiff ℝ ∞ ψ)
    (hψI : ∀ t, ψ t ∈ Ioo 0 δ) (hψd : ∀ t, 0 < deriv ψ t) :
    ∃ (k : ℝ) (cap : ℝ → ℝ → ℝ), k ∈ Ioc (0 : ℝ) 1 ∧ ContDiff ℝ ∞ (uncurry cap) ∧
      (∀ m, 0 < m → (∀ x, 0 < deriv (cap m) x) ∧
        (∀ x, (0 < cap m x ↔ 0 < x) ∧ (cap m x = 0 ↔ x = 0)) ∧
        (∀ x ∈ Icc 0 m, cap m x = x) ∧ ∀ x, m < x → m < cap m x) ∧
      ∀ p : ℂ → ℂ, ContDiffOn ℝ ∞ p {z | |z.im| < 4} → InjOn p {z | |z.im| < 4} →
        (∀ z, |z.im| < 4 → Bijective (fderiv ℝ p z)) →
        (∀ z, |z.im| < 4 → ‖p z‖ ≤ 1 + k * (5 * ‖z‖ + 1)) →
        (∀ z, |z.im| < 4 → 1 / 2 ≤ z.re →
          p z = (1 + k * (z.re - r₀) : ℝ) * Complex.exp (ψ z.im * Complex.I) * v) →
        ∃ (κ : ℝ → ℝ) (f : OpenPartialHomeomorph (ℂ × ℝ) N),
          F.IsJoinedChart φ v T c a η r δ e f' Λ p κ ψ cap f := by
  obtain ⟨hδ, hδη, hηr, hη1, hTδ, hc₁⟩ := hsq.small
  have hTc : 0 < T / c := div_pos hT hc
  have hη : 0 < η := hδ.trans_le hδη
  -- beyond the edge the profile is still above `-δ / 4` for a while
  obtain ⟨σ, hσ, hσδ, hσa⟩ : ∃ σ > 0, σ < δ ∧ ∀ Y ≤ r + σ, -(δ / 4) < a Y := by
    obtain ⟨h0, -, -⟩ := hsq.profile_edge
    have hev : ∀ᶠ Y in 𝓝 r, -(δ / 4) < a Y :=
      hsq.contDiff_profile.continuous.continuousAt.eventually_const_lt (by rw [h0]; linarith)
    obtain ⟨ρ, hρ, hρa⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min (ρ / 2) (δ / 2), lt_min (half_pos hρ) (half_pos hδ),
      (min_le_right _ _).trans_lt (half_lt_self hδ), fun Y hY => ?_⟩
    refine lt_of_lt_of_le (hρa (y := r + min (ρ / 2) (δ / 2)) ?_) (hsq.antitone_profile hY)
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (lt_min (half_pos hρ) (half_pos hδ))]
    linarith [min_le_left (ρ / 2) (δ / 2)]
  -- the slope
  set ε := min (min (η / 4) (σ / (Λ + 1))) (min 1 (c₁ * δ / (5 * (Λ + 6) + 1)))
  have hε : 0 < ε := lt_min (lt_min (by linarith) (div_pos hσ (by linarith)))
    (lt_min one_pos (div_pos (mul_pos (by linarith) hδ) (by linarith)))
  have hεη : ε ≤ η / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hεσ : ε * (Λ + 1) ≤ σ :=
    (le_div_iff₀ (by linarith)).1 ((min_le_left _ _).trans (min_le_right _ _))
  have hεδ : ε * (5 * (Λ + 6) + 1) ≤ c₁ * δ :=
    (le_div_iff₀ (by linarith)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  set k := ε / c₁ with hkdef
  have hk : k ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos hε (by linarith), (div_le_one (by linarith)).2 (hε1.trans hc₁)⟩
  have hkδ : k * (5 * (Λ + 6) + 1) ≤ δ := by
    rw [hkdef, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨cap, hcapc, hcap⟩ := exists_bandCap (show (0 : ℝ) < δ / 4 by linarith)
  refine ⟨k, cap, hk, hcapc, fun m hm => ⟨(hcap m hm).1, (hcap m hm).2.1, (hcap m hm).2.2.2.1,
    (hcap m hm).2.2.2.2⟩, fun p hps hpi hpd hpn hpr => ?_⟩
  obtain ⟨κ, hκc, hκd, hκm, hκlin, hκr⟩ := exists_slideProgress (r := r) (r₀ := r₀) hε (by
    nlinarith [hr₀.1])
  have hκ2 : κ 2 = r := by rw [hκr 2 le_rfl]; ring
  have hκ32 : ∀ y ≤ 3 / 2, κ y ≤ η := fun y hy => by
    rw [hκlin y hy]; nlinarith [hr₀.1]
  set m : ℝ → ℝ := fun Y => a Y + δ / 2
  set U : Set (ℂ × ℝ) := {q | |q.1.re| < Λ + 1 ∧ |q.1.im| < 4}
  have hU : IsOpen U :=
    (isOpen_lt (continuous_abs.comp (Complex.continuous_re.comp continuous_fst))
      continuous_const).inter
      (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)) continuous_const)
  -- the finger part
  set m₀ := T / c + δ / 2
  have hm₀ : 0 < m₀ := add_pos hTc (half_pos hδ)
  obtain ⟨hcapd, hcaps, hcapI, -, -⟩ := hcap m₀ hm₀
  set G₁ : ℂ × ℝ → ℂ × ℝ := fun q => (p q.1, c * cap m₀ q.2)
  have hG₁box : ∀ q ∈ U, G₁ q ∈ fingerBox ∧ cap m₀ q.2 ∈ Ioo (-δ) (T / c + δ) := fun q hq => by
    have h1 := hpn q.1 hq.2
    have h2 := (Complex.norm_le_abs_re_add_abs_im q.1)
    have hI := hcapI q.2
    have hm₀' : m₀ = T / c + δ / 2 := rfl
    have hI' : cap m₀ q.2 ∈ Ioo (-δ) (T / c + δ) :=
      ⟨by linarith [hI.1], by linarith [hI.2]⟩
    refine ⟨⟨?_, ?_⟩, hI'⟩
    · have : k * (5 * ‖q.1‖ + 1) ≤ δ := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ hk.1.le) hkδ
        linarith [hq.1, hq.2]
      show ‖p q.1‖ ≤ 4
      linarith
    · show |c * cap m₀ q.2| ≤ 1
      rw [abs_mul, abs_of_pos hc]
      refine le_trans (mul_le_of_le_one_left (abs_nonneg _) hc1) ?_
      exact abs_le.2 ⟨by linarith [hI'.1], by linarith [hI'.2]⟩
  have hcap₀ : ContDiff ℝ ∞ (cap m₀) := hcapc.comp (contDiff_const.prodMk contDiff_id)
  have hG₁ : ContDiffOn ℝ ∞ G₁ U :=
    (hps.comp contDiffOn_fst fun q hq => hq.2).prodMk
      (contDiff_const.mul (hcap₀.comp contDiff_snd)).contDiffOn
  have hG₁i : InjOn G₁ U := fun q hq q' hq' h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext (hpi hq.2 hq'.2 h1)
      ((strictMono_of_deriv_pos hcapd).injective (mul_left_cancel₀ hc.ne' h2))
  have hG₁d : ∀ q ∈ U, Bijective (fderiv ℝ G₁ q) := fun q hq => by
    have hp' : HasFDerivAt p (fderiv ℝ p q.1) q.1 :=
      ((hps.contDiffAt ((isOpen_lt (continuous_abs.comp Complex.continuous_im)
        continuous_const).mem_nhds hq.2)).differentiableAt (by simp)).hasFDerivAt
    have hc' : HasFDerivAt (fun x => c * cap m₀ x) _ q.2 :=
      (((hcap₀.differentiable (by simp) q.2).hasDerivAt).const_mul c).hasFDerivAt
    have h : HasFDerivAt G₁ _ q :=
      (hp'.comp q hasFDerivAt_fst).prodMk (hc'.comp q hasFDerivAt_snd)
    rw [h.fderiv]
    have hne : c * deriv (cap m₀) q.2 ≠ 0 := (mul_pos hc (hcapd _)).ne'
    refine ⟨fun u u' huu => ?_, fun w => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 huu
      refine Prod.ext ((hpd q.1 hq.2).1 h1) ?_
      simpa [hne, hc.ne', (hcapd q.2).ne'] using h2
    · obtain ⟨u, hu⟩ := (hpd q.1 hq.2).2 w.1
      exact ⟨(u, w.2 / (c * deriv (cap m₀) q.2)), Prod.ext hu (by simp [div_mul_cancel₀ _ hne])⟩
  -- the square part
  set G₂ := squareCoordinates κ ψ cap m
  have hm : ∀ y, y < Λ + 1 → δ / 4 < m (κ y) := fun y hy => by
    have h1 : κ y ≤ r + σ := by
      rcases le_or_gt y 2 with h | h
      · linarith [hκm.monotone h]
      · rw [hκr y h.le]; nlinarith
    have := hσa _ h1
    simp only [m]; linarith
  have hmc : ContDiff ℝ ∞ m := hsq.contDiff_profile.add contDiff_const
  have hG₂box : ∀ q ∈ U ∩ {q | 1 / 2 < q.1.re}, G₂ q ∈ squareBox a r δ ∧ 0 < κ q.1.re := by
    rintro q ⟨hq, hq' : 1 / 2 < q.1.re⟩
    have hy : q.1.re < Λ + 1 := (le_abs_self _).trans_lt hq.1
    have hκ0 : 0 < κ q.1.re := by
      refine lt_of_lt_of_le ?_ (hκm.monotone hq'.le)
      rw [hκlin (1 / 2) (by norm_num)]
      exact mul_pos hε (by linarith [hr₀.2])
    have hκle : κ q.1.re ≤ r + δ := by
      rcases le_or_gt q.1.re 2 with h | h
      · linarith [hκm.monotone h]
      · rw [hκr _ h.le]; nlinarith
    have hI := (hcap (m (κ q.1.re)) (by linarith [hm _ hy])).2.2.1 q.2
    have e1 : (G₂ q).1.re = κ q.1.re := by simp [G₂, squareCoordinates]
    have e2 : (G₂ q).1.im = cap (m (κ q.1.re)) q.2 := by simp [G₂, squareCoordinates]
    have hmdef : m (κ q.1.re) = a (κ q.1.re) + δ / 2 := rfl
    refine ⟨⟨?_, ?_, ?_⟩, hκ0⟩
    · rw [e1]; exact ⟨hκ0.le, hκle⟩
    · rw [e1, e2]
      exact ⟨by linarith [hI.1], by linarith [hI.2, le_max_left (a (κ q.1.re)) 0]⟩
    · show |ψ q.1.im| ≤ δ
      rw [abs_of_pos (hψI _).1]; exact (hψI _).2.le
  have hG₂d : ∀ q ∈ U ∩ {q | 1 / 2 < q.1.re}, Bijective (fderiv ℝ G₂ q) := fun q hq =>
    (bijective_fderiv_squareCoordinates hκc hψ hcapc hmc (hκd _).ne' (hψd _).ne'
      ((hcap _ (by linarith [hm _ ((le_abs_self _).trans_lt hq.1.1)])).1 _).ne').2
  have hG₂ : ContDiffOn ℝ ∞ G₂ (U ∩ {q | 1 / 2 < q.1.re}) :=
    ((Complex.ofRealCLM.contDiff.comp (hκc.comp (Complex.reCLM.contDiff.comp contDiff_fst))).add
      ((Complex.ofRealCLM.contDiff.comp (hcapc.comp
        ((hmc.comp (hκc.comp (Complex.reCLM.contDiff.comp contDiff_fst))).prodMk
          contDiff_snd))).mul contDiff_const)).prodMk
      (hψ.comp (Complex.imCLM.contDiff.comp contDiff_fst)) |>.contDiffOn
  have hG₂i : InjOn G₂ (U ∩ {q | 1 / 2 < q.1.re}) := fun q hq q' hq' h => by
    simp only [G₂, squareCoordinates, Prod.ext_iff, Complex.ext_iff] at h
    simp at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hre := hκm.injective h1
    rw [hre] at h2
    exact Prod.ext (Complex.ext hre ((strictMono_of_deriv_pos hψd).injective h3))
      ((strictMono_of_deriv_pos (hcap _
        (by linarith [hm _ ((le_abs_self _).trans_lt hq'.1.1)])).1).injective h2)
  -- a point of the square near the finger is a point of the finger
  have hfing : ∀ q ∈ U ∩ {q | 1 / 2 < q.1.re}, κ q.1.re ≤ η → f' (G₂ q) =
      e ((((1 + κ q.1.re / c₁ : ℝ) : ℂ) * Complex.exp (ψ q.1.im * Complex.I) * v,
        c * cap m₀ q.2)) := fun q hq hle => by
    have e1 : (G₂ q).1.re = κ q.1.re := by simp [G₂, squareCoordinates]
    have e2 : (G₂ q).1.im = cap m₀ q.2 := by
      simp [G₂, squareCoordinates, m, m₀, hsq.profile_left _ hle]
    rw [hsq.finger _ (hG₂box q hq).1 (by rw [e1]; exact hle), e1, e2]
    rfl
  have hagree : ∀ q ∈ U, 1 / 2 < q.1.re → q.1.re < 3 / 2 → e (G₁ q) = f' (G₂ q) := by
    intro q hq h1 h2
    rw [hfing q ⟨hq, h1⟩ (hκ32 _ h2.le), hκlin _ h2.le]
    simp only [G₁]
    rw [hpr q.1 hq.2 h1.le]
    congr 5
    rw [hkdef]; ring
  have hbox := isCompact_slideBox Λ
  have hboxU : slideBox Λ ⊆ U := fun q hq => ⟨by linarith [hq.1], by linarith [hq.2.1]⟩
  have hinj' : InjOn p {z | |z.im| < 4} := hpi
  obtain ⟨f, hKf, hfU, hfs, hfs', hf₁, hf₂⟩ := exists_gluedChart (a := 3 / 2) (b := 1 / 2)
    (by norm_num) hU hbox hboxU he.isLevelChart.contMDiffOn he.isLevelChart.contMDiffOn_symm
    hsq.contMDiffOn hsq.contMDiffOn_symm
    (hG₁.mono inter_subset_left) (hG₁i.mono inter_subset_left) (fun q hq => hG₁d q hq.1)
    (fun q hq => he.box_subset (hG₁box q hq.1).1) hG₂ hG₂i hG₂d
    (fun q hq => hsq.box_subset (hG₂box q hq).1) hagree fun q hq q' hq' hle hge heq => by
      have hq'₂ : q' ∈ U ∩ {q | 1 / 2 < q.1.re} :=
        ⟨hboxU hq', show 1 / 2 < q'.1.re by linarith⟩
      have hqU := hboxU hq
      rcases le_or_gt (κ q'.1.re) η with h | h
      · -- both read in the finger: the strip is injective
        rw [hfing q' hq'₂ h] at heq
        set y := r₀ + κ q'.1.re / ε
        have hy : 3 / 2 ≤ y := by
          have h32 : ε * (3 / 2 - r₀) ≤ κ q'.1.re := by
            rw [← hκlin _ le_rfl]; exact hκm.monotone hge
          have : 3 / 2 - r₀ ≤ κ q'.1.re / ε := by rw [le_div_iff₀ hε]; linarith
          linarith
        have hz : |((y : ℂ) + (q'.1.im : ℂ) * Complex.I).im| < 4 := by simpa using hq'₂.1.2
        have hp2 := hpr _ hz (by simp; linarith)
        have e5 : k * (y - r₀) = κ q'.1.re / c₁ := by
          simp only [y, hkdef, add_sub_cancel_left]; field_simp
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
          Complex.mul_im, zero_add, e5] at hp2
        rw [← hp2] at heq
        have hsrc₁ := he.box_subset (hG₁box q hqU).1
        have hmem : (p ((y : ℂ) + (q'.1.im : ℂ) * Complex.I), c * cap m₀ q'.2) ∈ fingerBox := by
          refine ⟨?_, (hG₁box q' hq'₂.1).1.2⟩
          show ‖p _‖ ≤ 4
          rw [hp2]
          rw [norm_mul, norm_mul, hv, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one,
            Complex.norm_real, Real.norm_of_nonneg (by
              have := div_nonneg (hG₂box q' hq'₂).2.le (show (0 : ℝ) ≤ c₁ by linarith)
              linarith)]
          have : κ q'.1.re / c₁ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
          linarith
        have hz1 := congrArg Prod.fst (e.injOn hsrc₁ (he.box_subset hmem) heq)
        have := congrArg Complex.re (hpi hqU.2 hz hz1)
        simp at this
        linarith
      · -- the finger does not reach so far
        refine hsq.apart _ (hG₂box q' hq'₂).1 ?_ (p q.1, cap m₀ q.2) ?_ ?_ heq
        · rw [show (G₂ q').1.re = κ q'.1.re by simp [G₂, squareCoordinates]]; linarith
        · show ‖p q.1‖ ≤ 1 + δ
          refine (hpn q.1 hqU.2).trans ?_
          have := Complex.norm_le_abs_re_add_abs_im q.1
          have : k * (5 * ‖q.1‖ + 1) ≤ δ := by
            refine le_trans (mul_le_mul_of_nonneg_left ?_ hk.1.le) hkδ
            linarith [hqU.1, hqU.2]
          linarith
        · exact Ioo_subset_Icc_self (hG₁box q hqU).2
  refine ⟨κ, f, ⟨⟨hfs, hfs', fun q hq => ?_, fun q hq => ?_⟩, hKf, fun q hq => hfU hq,
    fun q h1 h2 h3 => hf₁ q ⟨h1, h2⟩ h3, fun q h1 h2 h3 => hf₂ q ⟨h1, h2⟩ h3,
    fun q h1 h2 => hG₁box q ⟨h1, h2⟩, fun q h1 h2 h3 => ⟨(hG₂box q ⟨⟨h1, h2⟩, h3⟩).1,
      (hG₂box q ⟨⟨h1, h2⟩, h3⟩).2, (hψI _).1, ?_⟩, hκc, hκd, hκm, hκ2, hκ32⟩⟩
  · rcases lt_or_ge q.1.re (3 / 2) with h | h
    · rw [hf₁ q (hfU hq) h, he.isLevelChart.pos_iff _ (he.box_subset (hG₁box q (hfU hq)).1)]
      simp only [G₁]
      rw [mul_pos_iff_of_pos_left hc, (hcaps q.2).1]
    · have hq₂ : q ∈ U ∩ {q | 1 / 2 < q.1.re} := ⟨hfU hq, show 1 / 2 < q.1.re by linarith⟩
      rw [hf₂ q hq₂.1 hq₂.2, hsq.pos_iff _ (hsq.box_subset (hG₂box q hq₂).1)]
      rw [show (G₂ q).1.im = cap (m (κ q.1.re)) q.2 by simp [G₂, squareCoordinates]]
      exact ((hcap _ ((by linarith : (0 : ℝ) < δ / 4).trans
        (hm _ ((le_abs_self _).trans_lt (hfU hq).1)))).2.1 q.2).1
  · rcases lt_or_ge q.1.re (3 / 2) with h | h
    · rw [hf₁ q (hfU hq) h, he.isLevelChart.eq_zero_iff _ (he.box_subset (hG₁box q (hfU hq)).1)]
      simp only [G₁]
      rw [mul_eq_zero, or_iff_right hc.ne', (hcaps q.2).2]
    · have hq₂ : q ∈ U ∩ {q | 1 / 2 < q.1.re} := ⟨hfU hq, show 1 / 2 < q.1.re by linarith⟩
      rw [hf₂ q hq₂.1 hq₂.2, hsq.eq_zero_iff _ (hsq.box_subset (hG₂box q hq₂).1)]
      rw [show (G₂ q).1.im = cap (m (κ q.1.re)) q.2 by simp [G₂, squareCoordinates]]
      exact ((hcap _ ((by linarith : (0 : ℝ) < δ / 4).trans
        (hm _ ((le_abs_self _).trans_lt (hfU hq).1)))).2.1 q.2).2
  · have := hm _ ((le_abs_self _).trans_lt h1)
    simp only [m] at this
    linarith

end Canon.Sutured

end
