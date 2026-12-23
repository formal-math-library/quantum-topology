import Canon.Other.Proofs.Lemmas.Analysis.FibreDiffeomorph
import Canon.Other.Proofs.Lemmas.Analysis.LevelStraightening
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.RayStraightening
import Canon.Other.Proofs.Lemmas.Manifold.Radial.Scale
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.Local
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.BandCoordinates
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.BandSqueeze
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Turn
import Canon.Other.Proofs.Lemmas.Topology.DisjointNeighbourhoods

/-!
# Finger charts of sectioned cores

A frame whose bands of heights the sheet meets in levels, transversally to the height, is crossed
after a move within the bands: the bands are squeezed until the discs are transversal to the levels
there and a small turn puts the discs in general position to the sheet. A core of a crossed frame
has a finger chart: the coordinates of the band are changed so that the squares are rays, the sheet
is a set of levels, and a thin collar of the mouth fills the annulus of the finger.

## Main results

* `Canon.Sutured.exists_collarSqueeze`: a radial squeeze onto a thin collar of the unit disc.
* `Canon.Sutured.Frame.exists_fingerChart`: the chart at one core.
* `Canon.Sutured.Frame.exists_isCrossed`: the moved frame is crossed.
* `Canon.Sutured.Frame.IsCrossed.exists_fingerCharts`: disjoint charts at all cores.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- A smooth increasing change of the height takes `[-1, 1]` into `[-a, η]`, fixing `0`, and puts
given heights below `η` before `1 / 2`. -/
private theorem exists_heightProfile {a η m : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (hmη : m < η) :
    ∃ σ : ℝ ≃ₘ[ℝ] ℝ, σ 0 = 0 ∧ StrictMono σ ∧ (∀ x, 0 < deriv σ x) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, σ x ∈ Icc (-a) η) ∧ m < σ (1 / 2) := by
  set b := min a (η - m)
  have hb : 0 < b := lt_min ha (by linarith)
  let f : ℝ → ℝ := fun x => b * x + m * Real.smoothTransition (4 * x)
  have hf : ContDiff ℝ ∞ f := (contDiff_const.mul contDiff_id).add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)))
  have hd : ∀ x, HasDerivAt f
      (b * 1 + m * (deriv Real.smoothTransition (4 * x) * (4 * 1))) x := fun x =>
    ((hasDerivAt_id' x).const_mul b).add
      ((((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)
        (4 * x)).hasDerivAt.comp x ((hasDerivAt_id' x).const_mul 4)).const_mul m)
  have hpos : ∀ x, 0 < deriv f x := fun x => by
    rw [(hd x).deriv]
    nlinarith [mul_nonneg hm (Real.smoothTransition.monotone.deriv_nonneg (x := 4 * x))]
  have hmono : StrictMono f := strictMono_of_deriv_pos hpos
  have hbd : ∀ x, b * x ≤ f x ∧ f x ≤ b * x + m := fun x =>
    ⟨le_add_of_nonneg_right (mul_nonneg hm (Real.smoothTransition.nonneg _)),
      add_le_add le_rfl (mul_le_of_le_one_right hm (Real.smoothTransition.le_one _))⟩
  have hsurj : Surjective f := fun y => by
    refine mem_range_of_exists_le_of_exists_ge hf.continuous ⟨(y - m) / b, ?_⟩ ⟨y / b, ?_⟩
    · exact (hbd _).2.trans_eq (by field_simp; ring)
    · exact (show y = b * (y / b) by field_simp).trans_le (hbd _).1
  obtain ⟨σ, hσ⟩ := exists_diffeomorph_of_bijective hf ⟨hmono.injective, hsurj⟩ fun x => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [(hd x).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hv
    exact (mul_eq_zero.1 hv).resolve_right ((hd x).deriv ▸ (hpos x).ne')
  refine ⟨σ, ?_⟩
  rw [hσ]
  refine ⟨by simp [f], hmono, hpos, fun x hx => ⟨?_, ?_⟩, ?_⟩
  · nlinarith [(hbd x).1, hx.1, min_le_left a (η - m)]
  · nlinarith [(hbd x).2, hx.2, min_le_right a (η - m)]
  · change m < b * (1 / 2) + m * Real.smoothTransition (4 * (1 / 2))
    rw [Real.smoothTransition.one_of_one_le (by norm_num)]
    linarith

/-- A radial squeeze fixes the unit disc and takes the disc of radius four near it. -/
theorem exists_collarSqueeze {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℂ ≃ₘ[ℝ] ℂ, (∀ z, ‖z‖ ≤ 1 → S z = z) ∧ (∀ z, ‖z‖ ≤ 4 → ‖S z‖ ≤ 1 + ε) ∧
      ∀ z, S z / (‖S z‖ : ℂ) = z / (‖z‖ : ℂ) ∧ (‖S z‖ ≤ 1 ↔ ‖z‖ ≤ 1) ∧
        (‖S z‖ = 1 ↔ ‖z‖ = 1) := by
  set d : ℝ := (1 + ε) ^ 2 - 1
  have hd : 0 < d := by nlinarith
  let f : ℝ → ℝ := fun u => 1 + 4 * Real.smoothTransition ((u - 1) / d)
  have hf : ContDiff ℝ ∞ f := contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const d)))
  have hf1 : ∀ u, 1 ≤ f u := fun u =>
    le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _))
  have hpos : ∀ u, 0 < f u := fun u => zero_lt_one.trans_le (hf1 u)
  have hmono : Monotone f := fun u v huv => add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hd.le))
    (by norm_num))
  have hfix : ∀ v : ℂ, ‖v‖ ≤ 1 → f (‖v‖ ^ 2) = 1 := fun v hv => by
    simp [f, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg
        (show ‖v‖ ^ 2 - 1 ≤ 0 by nlinarith [norm_nonneg v]) hd.le)]
  obtain ⟨T, hT⟩ := exists_diffeomorph_of_bijective (contDiff_radialScaleAbout (c := (0 : ℂ)) hf)
    (radialScaleAbout_bijective hf.continuous hpos hmono) fun v => by
      have h := (det_fderiv_radialScaleAbout_pos (c := (0 : ℂ)) hf hpos hmono v).ne'
      exact (LinearMap.equivOfDetNeZero _ h).injective
  have hval : ∀ v, T v = (f (‖v‖ ^ 2) : ℂ) * v := fun v => by
    rw [hT]; simp [radialScaleAbout]
  have hnorm : ∀ v, ‖T v‖ = f (‖v‖ ^ 2) * ‖v‖ := fun v => by
    rw [hval, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos _).le]
  have hge : ∀ v, ‖v‖ ≤ ‖T v‖ := fun v => by
    rw [hnorm]; exact le_mul_of_one_le_left (norm_nonneg _) (hf1 _)
  have hsmall : ∀ v, ‖v‖ ≤ 1 → T v = v := fun v hv => by simp [hval, hfix v hv]
  refine ⟨T.symm, fun z hz => ?_, fun z hz => ?_, fun z => ?_⟩
  · conv_lhs => rw [← hsmall z hz, T.symm_apply_apply]
  · obtain ⟨v, rfl⟩ := EquivLike.surjective T z
    rw [T.symm_apply_apply]
    by_contra! h
    have h2 : f (‖v‖ ^ 2) = 5 := by
      simp only [f, Real.smoothTransition.one_of_one_le (show 1 ≤ (‖v‖ ^ 2 - 1) / d by
        rw [one_le_div hd]; nlinarith)]
      norm_num
    rw [hnorm, h2] at hz
    linarith
  · obtain ⟨v, rfl⟩ := EquivLike.surjective T z
    rw [T.symm_apply_apply]
    refine ⟨?_, ⟨fun h => by rwa [hsmall v h], fun h => (hge v).trans h⟩,
      ⟨fun h => by rwa [hsmall v h.le], fun h => ?_⟩⟩
    · rw [hnorm, hval, Complex.ofReal_mul,
        mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 (hpos _).ne')]
    · rw [hsmall v ((hge v).trans h.le)] at h
      exact h

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A smooth chart composed with a smooth chart of space is smooth both ways. -/
private theorem contMDiffOn_trans {e : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ)}
    {E : OpenPartialHomeomorph (ℂ × ℝ) N}
    (he : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target)
    (hE : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ E E.source)
    (hE' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ E.symm E.target) :
    ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (e.trans E) (e.trans E).source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ (e.trans E).symm (e.trans E).target :=
  ⟨(hE.comp (he.mono inter_subset_left) fun _ hp => hp.2),
    (he'.comp (hE'.mono inter_subset_left) fun _ hp => hp.2)⟩

namespace Frame

variable {O : Set N} {P : Piece N}

/-- **The finger chart at a core**, within a given neighbourhood of the band. -/
theorem exists_fingerChart (F : Frame O P) {φ : N → ℂ} (hφ : P.IsSheet φ) (i : Fin F.card)
    {η : ℝ} (hη : 0 < η)
    (hhk : ∀ x, P.height x ∈ Icc 0 η → F.core i x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, F.core i y)) x))
    (hdh : ∀ x, P.height x ∈ Icc 0 η → 0 ≤ F.core i x →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x ≠ 0)
    (htr : ∀ x ∈ discSet P F.core F.disc, P.height x ∈ Icc 0 η → F.core i x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, F.core i y, (F.disc y).im)) x))
    {L : Finset ℝ} (hL : (L : Set ℝ) ⊆ Ioo 0 η)
    (hsheet : ∀ x, 0 ≤ P.height x → 0 ≤ F.core i x → (φ x = 1 ↔ P.height x ∈ L))
    (hclimb : ∀ x, 0 ≤ P.height x → 0 ≤ F.core i x → φ x = 1 → ∃ a : ℝ, a ≠ 0 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x = a • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x)
    {U : Set N} (hU : IsOpen U) (hband : {x | P.height x ∈ Icc 0 η ∧ 0 ≤ F.core i x} ⊆ U) :
    ∃ (M : Finset ℂ) (Lv : Finset ℝ) (e : OpenPartialHomeomorph (ℂ × ℝ) N),
      F.IsFingerChart φ i M Lv e ∧ e '' fingerBox ⊆ U := by
  classical
  have hh := P.isCompactSide.contMDiff
  have hk := (F.isStage i).isCompactSide.contMDiff
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  set h := P.height
  set k := F.core i
  have hone : ∀ x, 0 ≤ k x → ∀ j, j ≠ i → F.core j x < 0 := fun x hx j hj =>
    not_le.1 fun h' => (F.disjoint hj).le_bot ⟨h', hx⟩
  -- the rim points of the discs in the band
  set Z : Set N := {x | h x ∈ Icc 0 η ∧ k x = 0 ∧ F.disc x = 1}
  have hZdisc : ∀ x ∈ Z, x ∈ discSet P F.core F.disc := fun x hx => ⟨⟨hx.1.1, fun j =>
    (em (j = i)).elim (fun e => e ▸ hx.2.1.le) fun e => (hone x hx.2.1.ge j e).le⟩, hx.2.2⟩
  have hC : IsCompact {x | h x ∈ Icc 0 η ∧ 0 ≤ k x} := P.isCompact_side.of_isClosed_subset
    ((isClosed_Icc.preimage hh.continuous).inter (isClosed_le continuous_const hk.continuous))
    fun x hx => hx.1.1
  obtain ⟨m⟩ := F.mouth i
  obtain ⟨E, hKE, hEs, hEs', hEnear, hEsurj, hErim⟩ := exists_bandCoordinates hh hk hψ hη hC
    (Z := Z) ((isClosed_Icc.preimage hh.continuous).inter ((isClosed_eq hk.continuous
      continuous_const).inter (isClosed_eq F.contMDiff.continuous continuous_const)))
    P.isCompactSide.regular (F.core_transverse i) hdh hhk
    (fun x hx => ⟨hx.2.1, by simp [hx.2.2]⟩) (fun x hx hxI => htr x (hZdisc x hx) hxI hx.2.1)
    (fun x hx _ => (F.eventually_mem_discSet_iff (hZdisc x hx)).mono fun y hy hyI hyk hyψ =>
      ⟨hyI, hyk, (hy.2 ⟨hyI.1, fun j hj => (em (j = i)).elim (fun e => e ▸ hyk.le)
        fun e => absurd hj (hone x hx.2.1.ge j e).ne, hyψ⟩).2⟩) m
  have hEc := hEs.continuous
  set K := closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) η
  have hK : ∀ {z : ℂ} {t : ℝ}, ‖z‖ ≤ 1 → t ∈ Icc 0 η → (z, t) ∈ K := fun hz ht =>
    ⟨mem_closedBall_zero_iff.2 hz, ht⟩
  have hEK : ∀ p ∈ K, h (E p) = p.2 ∧ 0 ≤ k (E p) ∧ (k (E p) = 0 ↔ ‖p.1‖ = 1) := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := (hEnear p hp).self_of_nhds
    exact ⟨h1, h2.2 (mem_closedBall_zero_iff.1 hp.1), h3⟩
  -- the rays
  set M : Set ℂ := {u | ‖u‖ = 1 ∧ E (u, 0) ∈ Z}
  have hMmem : ∀ u : ℂ, ‖u‖ = 1 → (u ∈ M ↔ F.disc (E (u, 0)) = 1) := fun u hu => by
    obtain ⟨h1, -, h3⟩ := hEK (u, 0) (hK hu.le ⟨le_rfl, hη.le⟩)
    exact ⟨fun h' => h'.2.2.2, fun h' => ⟨hu, ⟨by rw [h1]; exact ⟨le_rfl, hη.le⟩, h3.2 hu, h'⟩⟩⟩
  have hMc : IsCompact M := by
    have : M = sphere 0 1 ∩ {u | F.disc (E (u, 0)) = 1} := Set.ext fun u =>
      ⟨fun h' => ⟨mem_sphere_zero_iff_norm.2 h'.1, (hMmem u h'.1).1 h'⟩,
        fun h' => (hMmem u (mem_sphere_zero_iff_norm.1 h'.1)).2 h'.2⟩
    rw [this]
    exact (isCompact_sphere _ _).inter_right
      (isClosed_eq (F.contMDiff.continuous.comp (by fun_prop)) continuous_const)
  set q₀ : ℂ → ℝ := fun z => (F.disc (E (z, 0))).im
  have hq₀ : ContDiff ℝ ∞ q₀ := contMDiff_iff_contDiff.1
    (hψ.comp (hEs.comp (contDiff_id.prodMk contDiff_const).contMDiff))
  have hreg : ∀ u ∈ M, fderiv ℝ q₀ u (u * Complex.I) ≠ 0 := fun u hu =>
    ((hErim u hu.1 0 ⟨le_rfl, hη.le⟩).2 hu.2).2
  have hzero : ∀ u ∈ M, q₀ u = 0 := fun u hu => by simp [q₀, hu.2.2.2]
  have hdir : ∀ u ∈ M, ∀ᶠ z in 𝓝 u, q₀ (z / (‖z‖ : ℂ)) = 0 ↔ z / (‖z‖ : ℂ) = u := fun u hu =>
    PlaneCurves.eventually_direction_eq_iff hu.1 (hq₀.differentiable (by simp) u) (hzero u hu)
      (hreg u hu)
  have hMfin : M.Finite := by
    refine hMc.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun u hu => ?_)
    obtain ⟨U, hU, hUo, huU⟩ := _root_.eventually_nhds_iff.1 (hdir u hu)
    refine ⟨U, hUo, ext fun z => ⟨fun hz => ?_, ?_⟩⟩
    · have h1 : z / (‖z‖ : ℂ) = z := by rw [hz.2.1, Complex.ofReal_one, div_one]
      have h2 := (hU z hz.1).1 (by rw [h1]; exact hzero z hz.2)
      rwa [h1] at h2
    · rintro rfl
      exact ⟨huU, hu⟩
  obtain ⟨Ψ, hΨn, hΨ1, hΨq⟩ :=
    PlaneCurves.exists_rayStraightening hq₀ hMc (fun u hu => hu.1) hreg
  -- the levels
  set f : ℂ × ℝ → ℝ := fun p => (φ (E p)).im
  have hf : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.1 (hφ.contMDiff_im.comp hEs)
  have hL0 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ ℓ ∈ L, φ (E (z, ℓ)) = 1 := fun z hz ℓ hℓ => by
    obtain ⟨h1, h2, -⟩ := hEK (z, ℓ) ⟨hz, Ioo_subset_Icc_self (hL hℓ)⟩
    exact (hsheet _ (h1.symm ▸ (hL hℓ).1.le) h2).2 (h1.symm ▸ hℓ)
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ ℓ ∈ L, fderiv ℝ f (z, ℓ) (0, 1) ≠ 0 := by
    intro z hz ℓ hℓ
    have hp : (z, ℓ) ∈ K := ⟨hz, Ioo_subset_Icc_self (hL hℓ)⟩
    obtain ⟨h1, h2, -⟩ := hEK _ hp
    obtain ⟨a, ha, hda⟩ := hclimb _ (h1.symm ▸ (hL hℓ).1.le) h2 (hL0 z hz ℓ hℓ)
    have hEd := hEs.mdifferentiableAt (x := (z, ℓ)) (n := ∞) (by simp)
    have hc : ∀ {g : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g →
        fderiv ℝ (g ∘ E) (z, ℓ) (0, 1) = (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (E (z, ℓ))
          (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) E (z, ℓ) (0, 1))) := fun {g} hg => by
      rw [← mfderiv_eq_fderiv, mfderiv_comp (z, ℓ) (hg.mdifferentiableAt (by simp)) hEd]
      rfl
    have hh1 : fderiv ℝ (h ∘ E) (z, ℓ) (0, 1) = 1 := by
      have heq : h ∘ E =ᶠ[𝓝 (z, ℓ)] Prod.snd := (hEnear _ hp).mono fun r hr => hr.1
      rw [Filter.EventuallyEq.fderiv_eq heq, fderiv_snd]
      rfl
    have : fderiv ℝ f (z, ℓ) (0, 1) = a := by
      rw [show f = (fun y => (φ y).im) ∘ E from rfl, hc hφ.contMDiff_im, hda]
      change a * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (E (z, ℓ))
        (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) E (z, ℓ) (0, 1))) = a
      rw [← hc hh, hh1, mul_one]
    rwa [this]
  -- at each level the sign is that at the centre
  set s : ℝ → ℝ := fun ℓ => fderiv ℝ f (0, ℓ) (0, 1)
  have hslope : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ ℓ ∈ L, 0 < s ℓ * fderiv ℝ f (z, ℓ) (0, 1) := by
    intro z hz ℓ hℓ
    by_contra! hle
    obtain ⟨w, hw, hw0⟩ := (convex_closedBall (0 : ℂ) 1).isPreconnected.intermediate_value hz
      (mem_closedBall_self zero_le_one) (f := fun w => s ℓ * fderiv ℝ f (w, ℓ) (0, 1))
      (continuous_const.mul (((hf.continuous_fderiv (by simp)).comp
        (continuous_id.prodMk continuous_const)).clm_apply continuous_const)).continuousOn
      ⟨hle, mul_self_nonneg _⟩
    exact hne w hw ℓ hℓ ((mul_eq_zero.1 hw0).resolve_left
      (hne 0 (mem_closedBall_self zero_le_one) ℓ hℓ))
  obtain ⟨H, c, hc, hKH, hHs, hHs', hH1, hHy, hHfix, hH0, hHℓ⟩ := exists_levelStraightening_prod hf
    (isCompact_closedBall (0 : ℂ) 1) hη hL
    (fun z hz ℓ hℓ => by simp [f, hL0 z hz ℓ hℓ]) hslope
  let Ψ' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
    { toFun := fun p => (Ψ p.1, p.2)
      invFun := fun p => (Ψ.symm p.1, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      contMDiff_toFun := ((Ψ.contMDiff.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff
      contMDiff_invFun :=
        ((Ψ.symm.contMDiff.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff }
  set W₁ := Ψ'.toHomeomorph.toOpenPartialHomeomorph.trans H.symm
  set W := W₁.trans E
  have hW₁ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ W₁ W₁.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ W₁.symm W₁.target :=
    ⟨hHs'.comp Ψ'.contMDiff.contMDiffOn fun p hp => hp.2,
      Ψ'.symm.contMDiff.contMDiffOn.comp (hHs.mono inter_subset_left) fun p hp => hp.2⟩
  have hWapp : ∀ v, W v = E (H.symm (Ψ v.1, v.2)) := fun v => rfl
  have hΨball : ∀ {w : ℂ}, ‖w‖ ≤ 1 → Ψ w ∈ closedBall (0 : ℂ) 1 := fun hw =>
    mem_closedBall_zero_iff.2 ((hΨn _).trans_le hw)
  -- the height of the levels below each point
  have hpt : ∀ v ∈ K, ∃ t ∈ Icc 0 η, H.symm (Ψ v.1, v.2) = (Ψ v.1, t) ∧ (v.2 ∈ L ↔ t ∈ L) ∧
      (v.2 = 0 ∨ v.2 ∈ L → t = v.2) ∧ v ∈ W.source := fun v hv => by
    have hz := hΨball (mem_closedBall_zero_iff.1 hv.1)
    obtain ⟨t, ht, hHt, hiff⟩ := hHy _ hz _ hv.2
    have hsrc : (Ψ v.1, t) ∈ H.source := hKH ⟨hz, ht⟩
    have hsymm : H.symm (Ψ v.1, v.2) = (Ψ v.1, t) := by rw [← hHt, H.left_inv hsrc]
    refine ⟨t, ht, hsymm, hiff, fun h' => ?_, ?_⟩
    · have := H.left_inv (hKH (show (Ψ v.1, v.2) ∈ closedBall (0 : ℂ) 1 ×ˢ Icc 0 η from ⟨hz, hv.2⟩))
      rw [hHfix _ hz _ hv.2 h', hsymm] at this
      exact congrArg Prod.snd this
    · refine ⟨⟨trivial, ?_⟩, ?_⟩
      · change (Ψ v.1, v.2) ∈ H.target
        rw [← hHt]
        exact H.map_source hsrc
      · change H.symm (Ψ v.1, v.2) ∈ E.source
        rw [hsymm]
        exact hKE ⟨hz, ht⟩
  -- what holds near the band
  set good : Set (ℂ × ℝ) := {v | ((0 < h (W v) ↔ 0 < v.2) ∧ (h (W v) = 0 ↔ v.2 = 0)) ∧
    (0 ≤ v.2 → (0 ≤ k (W v) ↔ ‖v.1‖ ≤ 1) ∧ (k (W v) = 0 ↔ ‖v.1‖ = 1) ∧
      (∀ j ≠ i, F.core j (W v) < 0) ∧ (φ (W v) = 1 ↔ v.2 ∈ L) ∧
      (W v ∈ discSet P F.core F.disc ↔ 1 ≤ ‖v.1‖ ∧ v.1 / (‖v.1‖ : ℂ) ∈ M)) ∧
    (v.2 = 0 → P.sign (W v) ≠ 0) ∧
    (v.2 ∈ L → ∀ᶠ r in 𝓝 v, s v.2 * (φ (W r)).im = c * (r.2 - v.2)) ∧ W v ∈ U}
  have hgood : ∀ v ∈ K, good ∈ 𝓝 v := fun v hv => by
    obtain ⟨t, ht, hsymm, hiff, hfix, hsrc⟩ := hpt v hv
    obtain ⟨w, y⟩ := v
    have hw : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hv.1
    have hz := hΨball hw
    have hzt : (Ψ w, t) ∈ K := ⟨hz, ht⟩
    obtain ⟨hht, hkt, hkt0⟩ := hEK _ hzt
    simp only at hsymm hiff hfix hht hkt0 hkt
    have hWv : W (w, y) = E (Ψ w, t) := by rw [hWapp, hsymm]
    -- the coordinates of nearby points
    have hcont : Tendsto (fun r : ℂ × ℝ => H.symm (Ψ r.1, r.2)) (𝓝 (w, y)) (𝓝 (Ψ w, t)) := by
      rw [← hsymm]
      exact ((H.continuousAt_symm hsrc.1.2).tendsto.comp ((Ψ'.continuous).tendsto (w, y)) :)
    have hWc : Tendsto W (𝓝 (w, y)) (𝓝 (E (Ψ w, t))) :=
      ((hEc.tendsto _).comp hcont :)
    have hback : ∀ᶠ r in 𝓝 (w, y),
        (H.symm (Ψ r.1, r.2)).1 = Ψ r.1 ∧ (H (H.symm (Ψ r.1, r.2))).2 = r.2 := by
      filter_upwards [(Ψ'.continuous.tendsto (w, y)).eventually
        (H.open_target.eventually_mem hsrc.1.2)] with r hr
      have h1 := H.right_inv hr
      exact ⟨by rw [← hH1 (H.symm (Ψ r.1, r.2))]; exact congrArg Prod.fst h1,
        (congrArg Prod.snd h1 :)⟩
    -- signs of the height
    have hsign : ∀ᶠ r in 𝓝 (w, y), (0 < h (W r) ↔ 0 < r.2) ∧ (h (W r) = 0 ↔ r.2 = 0) := by
      rcases hv.2.1.eq_or_lt with h0 | h0
      · obtain rfl : y = 0 := h0.symm
        obtain rfl : t = 0 := hfix (.inl rfl)
        filter_upwards [hback, hcont.eventually (hH0 _ hz), hcont.eventually (hEnear _ hzt)]
          with r hr1 hr2 hr3
        rw [hWapp, hr3.1, ← hr2, hr1.2]
        exact ⟨Iff.rfl, Iff.rfl⟩
      · have ht0 : 0 < t := ht.1.lt_of_ne fun h' => by
          have h1 : H (Ψ w, t) = (Ψ w, y) := by rw [← hsymm]; exact H.right_inv hsrc.1.2
          rw [← h', hHfix _ hz 0 ⟨le_rfl, hη.le⟩ (.inl rfl)] at h1
          exact h0.ne (congrArg Prod.snd h1)
        filter_upwards [(continuous_snd.tendsto (w, y)).eventually_const_lt h0,
          ((hh.continuous.tendsto _).comp hWc).eventually_const_lt
            (show 0 < h (E (Ψ w, t)) by rw [hht]; exact ht0)] with r hr1 hr2
        exact ⟨iff_of_true hr2 hr1, iff_of_false hr2.ne' hr1.ne'⟩
    have hkiff : ∀ᶠ r in 𝓝 (w, y),
        (0 ≤ k (W r) ↔ ‖r.1‖ ≤ 1) ∧ (k (W r) = 0 ↔ ‖r.1‖ = 1) := by
      filter_upwards [hback, hcont.eventually (hEnear _ hzt)] with r hr1 hr2
      rw [hWapp, hr2.2.1, hr2.2.2, hr1.1, hΨn]
      exact ⟨Iff.rfl, Iff.rfl⟩
    have hcores : ∀ᶠ r in 𝓝 (w, y), ∀ j ≠ i, F.core j (W r) < 0 :=
      eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj =>
        (((F.continuous_core j).tendsto _).comp hWc).eventually_lt_const (hone _ hkt j hj)
    -- the height is non-negative above
    have hside : ∀ᶠ r in 𝓝 (w, y), 0 ≤ r.2 → 0 ≤ h (W r) := hsign.mono fun r hr h0 =>
      h0.lt_or_eq.elim (fun h' => (hr.1.2 h').le) fun h' => (hr.2.2 h'.symm).ge
    have hlevel : y ∈ L → ∀ᶠ r in 𝓝 (w, y), s y * (φ (W r)).im = c * (r.2 - y) := fun hy => by
      obtain rfl : t = y := hfix (.inr hy)
      filter_upwards [hback, hcont.eventually (hHℓ _ hz _ hy)] with r hr1 hr2
      rw [hWapp]
      exact hr2.trans (by rw [hr1.2])
    have hφiff : ∀ᶠ r in 𝓝 (w, y), 0 ≤ r.2 → (φ (W r) = 1 ↔ r.2 ∈ L) := by
      by_cases hy : y ∈ L
      · obtain rfl : t = y := hfix (.inr hy)
        have hs : s t ≠ 0 := fun h0 => by
          have := hslope _ hz _ hy
          simp [h0] at this
        have hre : ∀ᶠ r in 𝓝 (w, t), 0 < (φ (W r)).re :=
          ((Complex.continuous_re.tendsto _).comp ((hφ.contMDiff.continuous.tendsto _).comp
            hWc)).eventually_const_lt (by simp [hL0 _ hz _ hy])
        have hiso : ∀ᶠ r : ℂ × ℝ in 𝓝 (w, t), r.2 ∈ L → r.2 = t := by
          filter_upwards [(continuous_snd.tendsto (w, t)).eventually (((L.erase t).finite_toSet
            ).isClosed.isOpen_compl.eventually_mem (by simp))] with r hr hr'
          by_contra hne
          exact hr (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hr'⟩))
        filter_upwards [hlevel hy, hre, hiso, hside] with r hr1 hr2 hr3 hr4 hr0
        refine ⟨fun h1 => ?_, fun h1 => ?_⟩
        · rw [h1, Complex.one_im, mul_zero, zero_eq_mul] at hr1
          rwa [sub_eq_zero.1 (hr1.resolve_left hc.ne')]
        · rw [hr3 h1, sub_self, mul_zero, mul_eq_zero] at hr1
          exact hφ.eq_one_of_im_eq_zero (hr4 hr0) (hr1.resolve_left hs) hr2.le
      · have hne : φ (E (Ψ w, t)) ≠ 1 := fun h1 =>
          hy (hiff.2 (hht ▸ (hsheet _ (hht.symm ▸ ht.1) hkt).1 h1))
        filter_upwards [((hφ.contMDiff.continuous.tendsto _).comp hWc).eventually_ne hne,
          (continuous_snd.tendsto (w, y)).eventually
            (L.finite_toSet.isClosed.isOpen_compl.eventually_mem hy)] with r hr1 hr2 hr0
        exact iff_of_false hr1 hr2
    have hdisc : ∀ᶠ r in 𝓝 (w, y), 0 ≤ r.2 →
        (W r ∈ discSet P F.core F.disc ↔ 1 ≤ ‖r.1‖ ∧ r.1 / (‖r.1‖ : ℂ) ∈ M) := by
      rcases hw.lt_or_eq with hw1 | hw1
      · filter_upwards [((continuous_norm.comp continuous_fst).tendsto (w, y)).eventually_lt_const
          hw1, hkiff] with r hr hrk _
        refine iff_of_false (fun hd => ?_) fun h' => h'.1.not_gt hr
        exact (hd.1.2 i).not_gt ((hrk.1.2 hr.le).lt_of_ne' fun h0 => hr.ne (hrk.2.1 h0))
      have hΨw : Ψ w = w := hΨ1 w hw1
      rw [hΨw] at hWc hcont hht hkt hkt0 hWv
      have hd : ContinuousAt (fun r : ℂ × ℝ => r.1 / (‖r.1‖ : ℂ)) (w, y) :=
        continuousAt_fst.div (Complex.continuous_ofReal.comp
          (continuous_norm.comp continuous_fst)).continuousAt (by simp [hw1])
      have hd0 : w / (‖w‖ : ℂ) = w := by simp [hw1]
      obtain ⟨hZiff, hZq⟩ := hErim w hw1 t ht
      by_cases hwM : w ∈ M
      · have hEZ : E (w, t) ∈ Z := hZiff.2 hwM.2
        have hiso : ∀ᶠ r : ℂ × ℝ in 𝓝 (w, y),
            r.1 / (‖r.1‖ : ℂ) ∈ M → r.1 / (‖r.1‖ : ℂ) = w := by
          filter_upwards [hd.tendsto.eventually ((hMfin.subset sdiff_subset).isClosed.isOpen_compl
            |>.eventually_mem (show w / (‖w‖ : ℂ) ∈ (M \ {w})ᶜ by simp [hd0]))] with r hr hr'
          by_contra hne
          exact hr ⟨hr', hne⟩
        filter_upwards [hback, hkiff, hcores, hside, hiso,
          hWc.eventually (F.eventually_mem_discSet_iff (hZdisc _ hEZ)),
          hcont.eventually (hZq hwM.2).1,
          (continuous_fst.tendsto (w, y)).eventually (hΨq w hwM),
          (continuous_fst.tendsto (w, y)).eventually (hdir w hwM)]
          with r hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr0
        have him : (F.disc (W r)).im = q₀ (r.1 / (‖r.1‖ : ℂ)) := by
          rw [hWapp, hr7, hr1.1]
          exact hr8
        refine ⟨fun hd' => ?_, fun ⟨hr, hrM⟩ => ?_⟩
        · refine ⟨not_lt.1 fun hlt => ?_, ?_⟩
          · exact (hd'.1.2 i).not_gt ((hr2.1.2 hlt.le).lt_of_ne' fun h0 => hlt.ne (hr2.2.1 h0))
          · rw [hr9.1 (him ▸ (hr6.1 hd').2.2)]
            exact hwM
        · refine hr6.2 ⟨hr4 hr0, fun j hj => ?_, ?_⟩
          · by_cases hji : j = i
            · subst hji
              exact le_of_not_gt fun hlt => by
                rcases (hr2.1.1 hlt.le).lt_or_eq with h' | h'
                exacts [hr.not_gt h', hlt.ne' (hr2.2.2 h')]
            · exact (hr3 j hji).le
          · rw [him, hr9.2 (hr5 hrM)]
      · have hnot : F.disc (E (w, t)) ≠ 1 := fun h1 =>
          hwM ⟨hw1, hZiff.1 ⟨hht.symm ▸ ht, hkt0.2 hw1, h1⟩⟩
        filter_upwards [((F.contMDiff.continuous.tendsto _).comp hWc).eventually_ne hnot,
          hd.tendsto.eventually (hMfin.isClosed.isOpen_compl.eventually_mem
            (show w / (‖w‖ : ℂ) ∈ Mᶜ by rwa [hd0]))] with r hr1 hr2 _
        exact iff_of_false (fun h' => hr1 h'.2) fun h' => hr2 h'.2
    have hsut : ∀ᶠ r in 𝓝 (w, y), r.2 = 0 → P.sign (W r) ≠ 0 := by
      rcases hv.2.1.eq_or_lt with h0 | h0
      · obtain rfl : y = 0 := h0.symm
        obtain rfl : t = 0 := hfix (.inl rfl)
        exact (((P.continuous_sign.tendsto _).comp hWc).eventually_ne
          (F.mouth_off_sutures i _ hht hkt)).mono fun r hr _ => hr
      · exact ((continuous_snd.tendsto (w, y)).eventually_ne h0.ne').mono fun r hr h' =>
          absurd h' hr
    have hlev : ∀ᶠ r in 𝓝 (w, y),
        r.2 ∈ L → ∀ᶠ r' in 𝓝 r, s r.2 * (φ (W r')).im = c * (r'.2 - r.2) := by
      filter_upwards [(continuous_snd.tendsto (w, y)).eventually (((L.erase y).finite_toSet
        ).isClosed.isOpen_compl.eventually_mem (by simp)),
        eventually_eventually_nhds.2 (eventually_imp_distrib_left.2 hlevel)] with r hr hr' hrL
      obtain heq : r.2 = y := by_contra fun hne =>
        hr (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hrL⟩))
      rw [heq]
      exact hr'.mono fun r' hr'' => hr'' (heq ▸ hrL)
    filter_upwards [hsign, hkiff, hcores, hφiff, hdisc, hsut, hlev,
      hWc.eventually (hU.eventually_mem (hband ⟨show h _ ∈ Icc 0 η by rw [hht]; exact ht, hkt⟩))]
      with r h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, fun h0 => ⟨h2.1, h2.2, h3, h4 h0, h5 h0⟩, h6, h7, h8⟩
  -- a thin neighbourhood of the band
  obtain ⟨δ, hδ, hδK⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := η))).exists_cthickening_subset_open
      (isOpen_interior.inter W.open_source) fun v hv =>
        ⟨mem_interior_iff_mem_nhds.2 (hgood v hv), (hpt v hv).choose_spec.2.2.2.2⟩
  have hnear : ∀ {v : ℂ × ℝ}, ‖v.1‖ ≤ 1 + δ → v.2 ∈ Icc (-δ) η →
      v ∈ interior good ∩ W.source := fun {v} hv1 hv2 => by
    refine hδK (mem_cthickening_of_dist_le v ((max 1 ‖v.1‖)⁻¹ • v.1, max 0 v.2) δ _ ⟨?_, ?_⟩ ?_)
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
        inv_mul_le_one₀ (by positivity)]
      exact le_max_right _ _
    · exact ⟨le_max_left _ _, max_le hη.le hv2.2⟩
    · rw [Prod.dist_eq, max_le_iff, dist_eq_norm, Real.dist_eq]
      refine ⟨?_, ?_⟩
      · set b := max 1 ‖v.1‖
        have hb : 1 ≤ b := le_max_left _ _
        have : v.1 - b⁻¹ • v.1 = (1 - b⁻¹) • v.1 := by rw [sub_smul, one_smul]
        rw [this, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ hb))]
        rcases le_total ‖v.1‖ 1 with h' | h'
        · simp only [b, max_eq_left h', inv_one, sub_self, zero_mul]
          exact hδ.le
        · simp only [b, max_eq_right h']
          rw [sub_mul, one_mul, inv_mul_cancel₀ (zero_lt_one.trans_le h').ne']
          linarith
      · rcases le_total 0 v.2 with h' | h'
        · rw [max_eq_right h', sub_self, abs_zero]
          exact hδ.le
        · rw [max_eq_left h', sub_zero, abs_of_nonpos h']
          linarith [hv2.1]
  -- stretch the collar and the heights
  have hmax : ∃ m', 0 ≤ m' ∧ m' < η ∧ ∀ ℓ ∈ L, ℓ ≤ m' := by
    refine ⟨(insert 0 L).max' (Finset.insert_nonempty _ _),
      Finset.le_max' _ _ (Finset.mem_insert_self _ _), ?_,
      fun ℓ hℓ => Finset.le_max' _ _ (Finset.mem_insert_of_mem hℓ)⟩
    rw [Finset.max'_lt_iff]
    simp only [Finset.mem_insert, forall_eq_or_imp]
    exact ⟨hη, fun ℓ hℓ => (hL hℓ).2⟩
  obtain ⟨m', hm0, hmη, hmL⟩ := hmax
  obtain ⟨σ, hσ0, hσmono, hσd, hσmem, hσhalf⟩ := exists_heightProfile hδ hm0 hmη
  obtain ⟨S, hS1, hS4, hSdir⟩ := exists_collarSqueeze hδ
  let Q : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
    { toFun := fun p => (S p.1, σ p.2)
      invFun := fun p => (S.symm p.1, σ.symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      contMDiff_toFun := ((S.contMDiff.contDiff.comp contDiff_fst).prodMk
        (σ.contMDiff.contDiff.comp contDiff_snd)).contMDiff
      contMDiff_invFun := ((S.symm.contMDiff.contDiff.comp contDiff_fst).prodMk
        (σ.symm.contMDiff.contDiff.comp contDiff_snd)).contMDiff }
  set W₂ := W.restrOpen (interior good) isOpen_interior
  have hW₂s : W₂.source = W.source ∩ interior good := W.restrOpen_source _ _
  have hWs := contMDiffOn_trans hW₁.1 hW₁.2 hEs.contMDiffOn hEs'
  have hW₂ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ W₂ W₂.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ W₂.symm W₂.target :=
    ⟨hWs.1.mono (hW₂s ▸ inter_subset_left), hWs.2.mono inter_subset_left⟩
  set e := Q.toHomeomorph.toOpenPartialHomeomorph.trans W₂
  have he : ∀ p, e p = W (S p.1, σ p.2) := fun p => rfl
  have hsrc : ∀ p, p ∈ e.source ↔ (S p.1, σ p.2) ∈ W₂.source := fun p =>
    ⟨fun hp => hp.2, fun hp => ⟨trivial, hp⟩⟩
  have hbox : ∀ p ∈ fingerBox, (S p.1, σ p.2) ∈ interior good ∩ W.source := fun p hp =>
    hnear (hS4 _ hp.1) (hσmem _ (abs_le.1 hp.2))
  have hat : ∀ p ∈ fingerBox, (S p.1, σ p.2) ∈ good := fun p hp => interior_subset (hbox p hp).1
  have hσnn : ∀ {x : ℝ}, 0 ≤ σ x ↔ 0 ≤ x := fun {x} => by
    conv_lhs => rw [← hσ0, hσmono.le_iff_le]
  set Lv : Finset ℝ := L.map σ.symm.toEquiv.toEmbedding
  have hLv : ∀ {x : ℝ}, x ∈ Lv ↔ σ x ∈ L := fun {x} => by
    simp only [Lv, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨ℓ, hℓ, hx⟩ => by rw [← hx]; simpa using hℓ, fun hx => ⟨σ x, hx, by simp⟩⟩
  have hLvI : ∀ {x : ℝ}, σ x ∈ L → x ∈ Ioo 0 (1 / 2) := fun {x} hx =>
    ⟨hσmono.lt_iff_lt.1 (hσ0.symm ▸ (hL hx).1),
      hσmono.lt_iff_lt.1 ((hmL _ hx).trans_lt hσhalf)⟩
  -- a point of the band in the chart
  have hband : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ y ∈ Icc 0 η, (y = 0 ∨ y ∈ L) →
      E (z, y) ∈ e '' fingerBox := fun z hz y hy h' => by
    have hw : ‖Ψ.symm z‖ ≤ 1 := by
      rw [← hΨn, Ψ.apply_symm_apply]
      exact mem_closedBall_zero_iff.1 hz
    refine ⟨(Ψ.symm z, σ.symm y), ⟨show ‖Ψ.symm z‖ ≤ 4 by linarith, ?_⟩, ?_⟩
    · rcases h' with rfl | h'
      · change |σ.symm 0| ≤ 1
        rw [σ.injective (show σ (σ.symm 0) = σ 0 by rw [σ.apply_symm_apply, hσ0]), abs_zero]
        exact zero_le_one
      · obtain ⟨h1, h2⟩ := hLvI (x := σ.symm y) (by rwa [σ.apply_symm_apply])
        exact abs_le.2 ⟨by linarith, by linarith⟩
    · obtain ⟨t, -, hsymm, -, hfix, -⟩ := hpt (Ψ.symm z, y) (hK hw hy)
      rw [he]
      simp only [hS1 _ hw, σ.apply_symm_apply, hWapp, Ψ.apply_symm_apply]
      simp only [Ψ.apply_symm_apply] at hsymm
      rw [hsymm, hfix h']
  refine ⟨hMfin.toFinset, Lv, e, ⟨⟨?_, ?_, fun p hp => ?_, fun p hp => ?_⟩, fun p hp => ?_,
    fun u hu => (hMfin.mem_toFinset.1 hu).1, fun x hx => hLvI (hLv.1 hx), fun p hp hp0 => ?_,
    fun j hj p hp hp0 => ?_, fun x hx hxk => ?_, fun x hx hxk hxφ => ?_, fun p hp hp0 => ?_,
    fun p hp q hq hp1 hq1 hpL hqL hpq => ?_, ⟨fun x => s (σ x), fun p hp hpL => ?_⟩,
    fun p hp hp0 => ?_, fun p hp hp0 => ?_⟩,
    image_subset_iff.2 fun p hp => (hat p hp).2.2.2.2⟩
  · exact hW₂.1.comp Q.contMDiff.contMDiffOn fun p hp => hp.2
  · exact Q.symm.contMDiff.contMDiffOn.comp (hW₂.2.mono inter_subset_left) fun p hp => hp.2
  · have := (interior_subset (hW₂s.le ((hsrc p).1 hp)).2).1.1
    rw [he]
    exact this.trans (by conv_lhs => rw [← hσ0, hσmono.lt_iff_lt])
  · have := (interior_subset (hW₂s.le ((hsrc p).1 hp)).2).1.2
    rw [he]
    exact this.trans ((EquivLike.injective σ).eq_iff' hσ0)
  · exact (hsrc p).2 (hW₂s.ge ⟨(hbox p hp).2, (hbox p hp).1⟩)
  · obtain ⟨h1, h2, -⟩ := (hat p hp).2.1 (hσnn.2 hp0)
    rw [he]
    exact ⟨h1.trans (hSdir p.1).2.1, h2.trans (hSdir p.1).2.2⟩
  · rw [he]
    exact ((hat p hp).2.1 (hσnn.2 hp0)).2.2.1 j hj
  · obtain ⟨z, hz, hzx⟩ := hEsurj x (by rw [show h x = 0 from hx]; exact ⟨le_rfl, hη.le⟩) hxk
    rw [← hzx, show h x = 0 from hx]
    exact hband z hz 0 ⟨le_rfl, hη.le⟩ (.inl rfl)
  · have hxL := (hsheet x hx hxk).1 hxφ
    obtain ⟨z, hz, hzx⟩ := hEsurj x (Ioo_subset_Icc_self (hL hxL)) hxk
    rw [← hzx]
    exact hband z hz _ (Ioo_subset_Icc_self (hL hxL)) (.inr hxL)
  · rw [he, ((hat p hp).2.1 (hσnn.2 hp0)).2.2.2.1, hLv]
  · have hlev : ∀ r : ℂ × ℝ, ‖r.1‖ ≤ 1 → r.2 ∈ Lv → h (e r) = σ r.2 := fun r hr hrL => by
      have hy := hLv.1 hrL
      obtain ⟨t, ht, hsymm, -, hfix, -⟩ := hpt (r.1, σ r.2) (hK hr (Ioo_subset_Icc_self (hL hy)))
      simp only at hsymm hfix
      rw [he, hS1 _ hr, hWapp, hsymm, ← hfix (.inr hy)]
      exact (hEK _ (hK ((hΨn _).trans_le hr) ht)).1
    change h (e p) = h (e q) at hpq
    rw [hlev p hp1 hpL, hlev q hq1 hqL] at hpq
    exact σ.injective hpq
  · have hy := hLv.1 hpL
    have hev := (hat p hp).2.2.2.1 hy
    have hcont : Continuous fun x => (S p.1, σ x) := continuous_const.prodMk σ.continuous
    have heq : (fun x => s (σ p.2) * (φ (e (p.1, x))).im) =ᶠ[𝓝 p.2] fun x => c * (σ x - σ p.2) := by
      filter_upwards [(hcont.tendsto p.2).eventually hev] with x hx
      exact hx
    rw [← deriv_const_mul_field, heq.deriv_eq,
      deriv_const_mul_field, deriv_sub_const]
    exact mul_pos hc (hσd p.2)
  · rw [he, ((hat p hp).2.1 (hσnn.2 hp0)).2.2.2.2, (hSdir p.1).1, hMfin.mem_toFinset]
    refine and_congr_left' ?_
    rw [← not_lt, ← not_lt, lt_iff_le_and_ne, lt_iff_le_and_ne, (hSdir p.1).2.1, Ne, Ne,
      (hSdir p.1).2.2]
  · rw [he]
    exact (hat p hp).2.2.1 (by rw [hp0, hσ0])

/-- **Crossed frames.** After moving the frame in the fingers, keeping the measure, the labels and
the cores in the piece, a sectioned frame is crossed, in the same cross-sections. -/
theorem exists_isCrossed {F : Frame O P} {φ : N → ℂ} (hφ : P.IsSheet φ)
    (hsec : ∀ i, F.IsSectioned φ i) :
    ∃ F₁ : Frame O P, F₁.measure = F.measure ∧
      (∃ σ : Fin F₁.card ≃ Fin F.card, ∀ i,
        {x | 0 ≤ P.height x ∧ 0 ≤ F₁.core i x} = {x | 0 ≤ P.height x ∧ 0 ≤ F.core (σ i) x} ∧
        F₁.label i = F.label (σ i)) ∧
      F₁.IsCrossed φ ∧ F₁.sectionCount φ = F.sectionCount φ := by
  choose η hη hhk hdh L hL hsheet hclimb using hsec
  obtain ⟨d, hd, hdcore, hdtr⟩ := exists_bandSqueeze F η hdh hhk
  obtain ⟨G, hGc, hGk, hGl, hGd, hGm⟩ := F.exists_moved hd
  have hside : ∀ i x, (0 ≤ G.core i x ↔ 0 ≤ F.core (Fin.cast hGc i) x) ∧
      (G.core i x = 0 ↔ F.core (Fin.cast hGc i) x = 0) := fun i x => by
    rw [hGk]; exact hdcore _ x
  have hcores : ∀ i x, 0 ≤ P.height x → G.core i x = 0 → φ x = 1 → Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, G.core i y)) x) := fun i x h0 hi h1 p => by
    set j := Fin.cast hGc i
    have hj := (hside i x).2.1 hi
    have hxI : P.height x ∈ Icc 0 (η j) :=
      Ioo_subset_Icc_self (hL j ((hsheet j x h0 hj.ge).1 h1))
    obtain ⟨a, ha, hda⟩ := hclimb j x h0 hj.ge h1
    have hkd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (G.core i) x :=
      (G.isStage i).isCompactSide.contMDiff.mdifferentiableAt (by simp)
    obtain ⟨u, v⟩ := (show ℝ × ℝ from p)
    have hs := (hdtr j x hxI hj).1
    rw [← show (fun y => (P.height y, G.core i y)) = fun y => (P.height y, F.core j (d y)) from
      funext fun y => by rw [hGk]; rfl] at hs
    obtain ⟨w, hw1, hw2⟩ := exists_mfderiv_pair
      (P.isCompactSide.contMDiff.mdifferentiableAt (by simp)) hkd hs (u / a) v
    refine ⟨w, (mfderiv_pair_apply (hφ.contMDiff_im.mdifferentiableAt (by simp)) hkd w).trans
      (Prod.ext ?_ hw2)⟩
    rw [hda]
    exact (congrArg (a * ·) hw1).trans (mul_div_cancel₀ _ ha)
  obtain ⟨F₁, hm, ⟨σ, hσ, hσtr⟩, h1, h2, -, h3⟩ := G.exists_generalPosition_of_transverse hφ
    (K := fun i => {x | P.height x ∈ Icc 0 (η (Fin.cast hGc i)) ∧ G.core i x = 0})
    (fun i => P.isCompact_side.of_isClosed_subset
      ((isClosed_Icc.preimage P.continuous_height).inter
        (isClosed_eq (G.continuous_core i) continuous_const)) fun x hx => hx.1.1)
    (fun i x hx hx1 => by
      rw [show (fun y => (P.height y, G.core i y, (G.disc y).im)) =
        fun y => (P.height y, F.core (Fin.cast hGc i) (d y), (F.disc (d y)).im) from
          funext fun y => by rw [hGk, hGd]; rfl]
      rw [hGd] at hx1
      exact (hdtr _ x hx.1 ((hside i x).2.1 hx.2)).2 hx1) hcores
  have hmem : ∀ i x, (0 ≤ F₁.core i x ↔ 0 ≤ F.core (Fin.cast hGc (σ i)) x) ∧
      (F₁.core i x = 0 ↔ F.core (Fin.cast hGc (σ i)) x = 0) :=
    fun i x => by rw [(hσ i).1]; exact hside (σ i) x
  refine ⟨F₁, hm.trans hGm, ⟨σ.trans (finCongr hGc),
      fun i => ⟨Set.ext fun x => and_congr_right fun _ => (hmem i x).1, ?_⟩⟩,
    ⟨fun i => ?_, fun i => ?_, h1, h2, h3⟩, ?_⟩
  · rw [(hσ i).2, hGl]
    rfl
  · set j := Fin.cast hGc (σ i)
    refine ⟨η j, hη j, fun x hx hx0 => ?_, fun x hx hx0 => hdh j x hx ((hmem i x).1.1 hx0),
      L j, hL j, fun x hx hxk => hsheet j x hx ((hmem i x).1.1 hxk),
      fun x hx hxk => hclimb j x hx ((hmem i x).1.1 hxk)⟩
    have := (hdtr j x hx ((hmem i x).2.1 hx0)).1
    rw [← show (fun y => (P.height y, F₁.core i y)) = fun y => (P.height y, F.core j (d y)) from
      funext fun y => by rw [(hσ i).1, hGk]; rfl] at this
    exact this
  · exact ⟨_, hη (Fin.cast hGc (σ i)),
      fun x hx hxI hx0 => hσtr i x ⟨hxI, by rw [← (hσ i).1]; exact hx0⟩ hx,
      fun x h0 hi hx => (hL _ ((hsheet _ x h0 ((hmem i x).1.1 hi)).1 hx)).2⟩
  · refine Fintype.sum_equiv (σ.trans (finCongr hGc)) _ _ fun i => ?_
    congr 2
    exact Set.ext fun x => and_congr_right fun _ => and_congr_left' (hmem i x).1

/-- **Finger charts.** A crossed frame has finger charts at the cores, with disjoint boxes. -/
theorem IsCrossed.exists_fingerCharts {F : Frame O P} {φ : N → ℂ} (h : F.IsCrossed φ)
    (hφ : P.IsSheet φ) :
    ∃ (M : Fin F.card → Finset ℂ) (Lv : Fin F.card → Finset ℝ)
      (e : Fin F.card → OpenPartialHomeomorph (ℂ × ℝ) N),
      (∀ i, F.IsFingerChart φ i (M i) (Lv i) (e i)) ∧
      Pairwise fun i j => Disjoint (e i '' fingerBox) (e j '' fingerBox) := by
  classical
  choose η hη hhk hdh L hL hsheet hclimb using h.sectioned
  choose η' hη' htr hlt using h.upright
  obtain ⟨B, hB, hBd⟩ := exists_pairwise_disjoint_open
    (K := fun i => {x | P.height x ∈ Icc 0 (min (η i) (η' i)) ∧ 0 ≤ F.core i x})
    (fun i => P.isCompact_side.of_isClosed_subset
      ((isClosed_Icc.preimage P.continuous_height).inter
        (isClosed_le continuous_const (F.continuous_core i))) fun x hx => hx.1.1)
    fun i i' hi => disjoint_left.2 fun x hx hx' => (F.disjoint hi).le_bot ⟨hx.2, hx'.2⟩
  suffices H : ∀ i, ∃ M Lv e, F.IsFingerChart φ i M Lv e ∧ e '' fingerBox ⊆ B i by
    choose M Lv e he heB using H
    exact ⟨M, Lv, e, he, fun i i' hi => (hBd hi).mono (heB i) (heB i')⟩
  exact fun i => exists_fingerChart F hφ i (lt_min (hη i) (hη' i))
    (fun x hx => hhk i x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩)
    (fun x hx => hdh i x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩)
    (fun x hx hxI => htr i x hx ⟨hxI.1, hxI.2.trans (min_le_right _ _)⟩)
    (L := (L i).filter (· < η' i))
    (fun t ht => by
      obtain ⟨ht, ht'⟩ := Finset.mem_filter.1 ht
      exact ⟨(hL i ht).1, lt_min (hL i ht).2 ht'⟩)
    (fun x h0 hi => ⟨fun h1 => Finset.mem_filter.2 ⟨(hsheet i x h0 hi).1 h1, hlt i x h0 hi h1⟩,
      fun hx => (hsheet i x h0 hi).2 (Finset.mem_filter.1 hx).1⟩)
    (hclimb i) (hB i).1 (hB i).2

end Frame

end Canon.Sutured

end
