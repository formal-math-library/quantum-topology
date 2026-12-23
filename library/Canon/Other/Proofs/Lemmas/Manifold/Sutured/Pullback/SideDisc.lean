import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelSides
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.CutCopies
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.LevelDisc
import Canon.Other.Proofs.Lemmas.Topology.DiscKernel
import Canon.Other.Proofs.Lemmas.Topology.TwoSidedKernel

/-!
# Discs beside a sheet

If the open sheet is not injective on fundamental groups into the open piece, some essential
embedded loop of it, pushed along its band to one side, is the rim of a disc of the open piece off
the sheet. For small heights and widths this gives a disc in the rounded cut whose rim runs in one
copy of the sheet, over the loop.

Route: the theorem on two-sided kernels gives a side, the loop theorem at a level beside the sheet
an embedded rim, and where the disc dips under the cut it is put back on the cut along the band.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_sideDisc`
* `Canon.Sutured.CutCollar.Bounds.exists_disc_cut`
-/

noncomputable section

open Set Metric Function Filter Topology Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ}

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Points of the circle on the side `ε` that are not nearer to `1` than `a = 2k / (k² + 1)` lie
on one side of the line through `1` and the point over `a`, and only that point is on it. -/
private theorem line_side {z : ℂ} (hz : ‖z‖ = 1) {k ε : ℝ} (hk : 1 ≤ k) (hε : ε * ε = 1) :
    (ε * z.im < 0 ∨ z.re ≤ 0 ∨ 2 * k / (k ^ 2 + 1) ≤ |z.im| → ε * z.im ≤ k * (1 - z.re)) ∧
      (z.re < 1 → k * (1 - z.re) = ε * z.im →
        z.im = ε * (2 * k / (k ^ 2 + 1)) ∧ z.re = (k ^ 2 - 1) / (k ^ 2 + 1)) := by
  have hc : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  have hre : z.re ≤ 1 := by nlinarith [sq_nonneg z.im, sq_nonneg (z.re - 1)]
  have hk2 : 0 < k ^ 2 + 1 := by positivity
  have hu : ε * z.im * (ε * z.im) = z.im * z.im := by
    rw [mul_mul_mul_comm, hε, one_mul]
  refine ⟨fun h => ?_, fun h1 he => ?_⟩
  · rcases lt_or_ge (ε * z.im) 0 with h0 | h0
    · nlinarith
    rcases h with h | h | h
    · linarith
    · have : ε * z.im ≤ 1 := by nlinarith [sq_nonneg z.re, sq_nonneg (ε * z.im - 1)]
      nlinarith
    set a := 2 * k / (k ^ 2 + 1)
    set ρ := (k ^ 2 - 1) / (k ^ 2 + 1)
    have hρ : 0 ≤ ρ := div_nonneg (by nlinarith) hk2.le
    have haρ : a * a + ρ * ρ = 1 := by
      simp only [a, ρ]
      field_simp
      ring
    have ha : 0 ≤ a := by positivity
    have him : a * a ≤ z.im * z.im := by
      rw [← abs_mul_abs_self z.im]
      exact mul_self_le_mul_self ha h
    have hle : z.re ≤ ρ := by
      by_contra! hlt
      nlinarith [mul_self_lt_mul_self hρ hlt]
    have hk' : 1 + z.re ≤ k ^ 2 * (1 - z.re) := by
      have : z.re * (k ^ 2 + 1) ≤ k ^ 2 - 1 := (le_div_iff₀ hk2).1 hle
      linarith
    refine (mul_self_le_mul_self_iff h0 (mul_nonneg (zero_le_one.trans hk) (sub_nonneg.2 hre))).2 ?_
    nlinarith [mul_le_mul_of_nonneg_left hk' (sub_nonneg.2 hre)]
  · have hq : (1 - z.re) * (1 + z.re - k ^ 2 * (1 - z.re)) = 0 := by
      linear_combination -hc - hu - (k * (1 - z.re) + ε * z.im) * he
    have hr : z.re * (k ^ 2 + 1) = k ^ 2 - 1 := by
      have := (mul_eq_zero.1 hq).resolve_left (sub_ne_zero.2 h1.ne')
      linarith
    have hre' : z.re = (k ^ 2 - 1) / (k ^ 2 + 1) := by rw [eq_div_iff hk2.ne', hr]
    refine ⟨?_, hre'⟩
    have : z.im = ε * (k * (1 - z.re)) := by rw [he, ← mul_assoc, hε, one_mul]
    rw [this, hre']
    field_simp
    ring

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

omit [T2Space N] in
/-- Near the sheet the imaginary part of the sheet map is regular. -/
private theorem exists_regular_band (hφ : P.IsSheet φ) :
    ∃ η > (0 : ℝ), ∀ x, 0 ≤ P.height x → 0 ≤ (φ x).re → |(φ x).im| < η →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x ≠ 0 := by
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contMDiff.comp hφ.contMDiff
  set U := interior {y | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) y ≠ 0}
  set K := (P.side ∩ {y | 0 ≤ (φ y).re}) \ U
  have hK : IsCompact K := (P.isCompact_side.inter_right (isClosed_le continuous_const
    (Complex.continuous_re.comp hφ.contMDiff.continuous))).diff isOpen_interior
  have hpos : ∀ y ∈ K, 0 < |(φ y).im| := fun y hy => abs_pos.2 fun h0 => hy.2 <| by
    have h1 := hφ.eq_one_of_im_eq_zero hy.1.1 h0 hy.1.2
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [eventually_surjective_mfderiv hu
      (surjective_mfderiv_of_ne_zero (hφ.regular y hy.1.1 h1))] with z hz h0
    obtain ⟨v, hv⟩ := hz (1 : ℝ)
    rw [h0] at hv
    exact zero_ne_one (α := ℝ) hv
  obtain ⟨η, hη, hmin⟩ := hK.exists_forall_le' hu.continuous.abs.continuousOn hpos
  exact ⟨η, hη, fun x hx hre him => by_contra fun h0 =>
    him.not_ge (hmin x ⟨⟨hx, hre⟩, fun hU => interior_subset hU (not_not.1 h0)⟩)⟩

/-- If the open sheet is not injective into the open piece, an essential embedded loop of it,
pushed along the band to one side, is the rim of a disc of the open piece off the sheet. -/
theorem Piece.IsSheet.exists_sideDisc (hφ : P.IsSheet φ) (C : CutCollar P φ)
    {a : {y | 0 < P.height y ∧ φ y = 1}}
    (ha : ¬ Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a)) :
    ∃ (t : Ioo (-1 : ℝ) 1) (E : ℂ → N) (l : C(Circle, {l // l ∈ P.sheet φ ∧ 0 < P.height l})),
      t.1 ≠ 0 ∧ ContinuousOn E (closedBall 0 1) ∧
        MapsTo E (closedBall 0 1) {x | 0 < P.height x ∧ φ x ≠ 1} ∧ Injective l ∧
          ¬ l.Nullhomotopic ∧ ∀ w : Circle, E w = C.sheetBand (l w, t) := by
  classical
  have hφc := hφ.contMDiff.continuous
  set X : Set N := {y | 0 < P.height y}
  set T : Set N := {y | 0 < P.height y ∧ φ y = 1}
  have hX : IsOpen X := isOpen_lt continuous_const P.continuous_height
  let eT : T ≃ₜ {l // l ∈ P.sheet φ ∧ 0 < P.height l} :=
    Homeomorph.setCongr (Set.ext fun y => ⟨fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩)
  have hpos : ∀ p, 0 < P.height (C.sheetBand p) := fun ⟨l, s⟩ => by
    rcases lt_or_ge (P.height l.1) C.depth with h | h
    · rw [C.height_sheetBand_eq l s h]; exact l.2.2
    · exact (half_pos C.depth_pos).trans_le (C.depth_le_height_sheetBand l s h)
  let c : T × Ioo (-1 : ℝ) 1 → X := fun p => ⟨C.sheetBand (eT p.1, p.2), hpos _⟩
  have hc : IsOpenEmbedding c := hX.isOpenEmbedding_subtypeVal.of_comp _
    (C.isOpenEmbedding_sheetBand.comp (eT.prodCongr (Homeomorph.refl _)).isOpenEmbedding)
  have hcim : ∀ p, (φ (c p)).im = C.width * p.2.1 := fun p => C.im_sheetBand _ _
  have hrange : ∀ x : X, |(φ x).im| < C.width → 0 < (φ x).re → ∃ p, c p = x := fun x hi hr => by
    obtain ⟨⟨l, s⟩, hp⟩ := C.mem_range_sheetBand x x.2 hi hr
    exact ⟨(eT.symm l, s), Subtype.ext (by simpa [c] using hp)⟩
  have hcl : IsClosed (c '' {p | |(p.2 : ℝ)| ≤ 1 / 2}) := by
    have : c '' {p | |(p.2 : ℝ)| ≤ 1 / 2} =
        {x : X | |(φ x).im| ≤ C.width / 2 ∧ 0 ≤ (φ x).re} := by
      refine Subset.antisymm ?_ fun x ⟨hi, hr⟩ => ?_
      · rintro _ ⟨p, hp, rfl⟩
        refine ⟨?_, (C.re_sheetBand_pos _ _).le⟩
        rw [hcim, abs_mul, abs_of_pos C.width_pos]
        linarith [mul_le_mul_of_nonneg_left (show |(p.2 : ℝ)| ≤ 1 / 2 from hp) C.width_pos.le]
      · have hr' : 0 < (φ x).re := hr.lt_of_ne fun h0 => by
          have h1 : (φ x).re * (φ x).re + (φ x).im * (φ x).im = 1 := by
            rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
              hφ.norm_eq_one x (le_of_lt x.2), one_pow]
          nlinarith [abs_mul_abs_self (φ x).im, C.width_lt_one, abs_nonneg (φ x).im, C.width_pos]
        obtain ⟨p, rfl⟩ := hrange x (hi.trans_lt (half_lt_self C.width_pos)) hr'
        refine ⟨p, ?_, rfl⟩
        rw [hcim, abs_mul, abs_of_pos C.width_pos] at hi
        exact le_of_mul_le_mul_left (by linarith) C.width_pos
    rw [this]
    exact (isClosed_le ((Complex.continuous_im.comp hφc).comp continuous_subtype_val).abs
      continuous_const).inter (isClosed_le continuous_const
        ((Complex.continuous_re.comp hφc).comp continuous_subtype_val))
  obtain ⟨y, ε, hε, hside⟩ := exists_side_not_injective hc hcl
    (fun x O hO => exists_simplyConnected_subtype hX
      (fun z _ O' hO' => exists_simplyConnected_nhds z O' hO') x O hO)
    (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ : C(T, X))
    (fun z => Subtype.ext (C.sheetBand_zero (eT z)).symm) ha
  have hεε : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  -- a level close to the sheet, on that side
  obtain ⟨η, hη, hreg⟩ := exists_regular_band hφ
  have hw := C.width_pos
  set k : ℝ := max 2 (max (4 / C.width) (4 / η))
  have hk2 : 2 ≤ k := le_max_left _ _
  have hk : 1 ≤ k := by linarith
  set u : ℝ := 2 * k / (k ^ 2 + 1)
  have hu0 : 0 < u := by positivity
  have huk : u * k ≤ 2 := by
    simp only [u]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have huw : u ≤ C.width / 2 := by
    have h1 : 4 / C.width ≤ k := (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hw] at h1
    nlinarith
  have huη : u < η := by
    have h1 : 4 / η ≤ k := (le_max_right _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hη] at h1
    nlinarith
  have hut : |ε * u / C.width| ≤ 1 / 2 := by
    rw [abs_div, abs_mul, hε, one_mul, abs_of_pos hu0, abs_of_pos hw, div_le_iff₀ hw]
    linarith
  let t : Ioo (-1 : ℝ) 1 := ⟨ε * u / C.width, abs_lt.1 (hut.trans_lt (by norm_num))⟩
  have htε : ε * t.1 = u / C.width := by
    show ε * (ε * u / C.width) = _
    rw [← mul_div_assoc, ← mul_assoc, hεε, one_mul]
  have htabs : |t.1| = u / C.width := by
    show |ε * u / C.width| = _
    rw [abs_div, abs_mul, hε, one_mul, abs_of_pos hu0, abs_of_pos hw]
  have hPmem : ∀ z : T, c (z, t) ∈ (c '' {p | |(p.2 : ℝ)| < |t.1|})ᶜ := fun z ⟨p, hp, e⟩ => by
    rw [hc.injective e] at hp
    exact lt_irrefl _ (show |t.1| < |t.1| from hp)
  let Pm : C(T, ↥(c '' {p | |(p.2 : ℝ)| < |t.1|})ᶜ) :=
    ⟨fun z => ⟨c (z, t), hPmem z⟩, (hc.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hPe : IsEmbedding Pm := IsEmbedding.of_comp Pm.continuous continuous_subtype_val
    (hc.isEmbedding.comp (isEmbedding_prodMkLeft t))
  obtain ⟨F, R, hFR, hR⟩ := exists_disc_of_not_injective hPe (hside t
    (htε ▸ div_pos hu0 hw) (by rw [htε, div_le_iff₀ hw]; linarith) Pm fun z => rfl)
  -- the level as a regular zero set
  set W : Set N := X ∩ {x | (φ x).re < 1}
  let H : N → ℝ := fun x => k * (1 - (φ x).re) - ε * (φ x).im
  have hW : IsOpen W := hX.inter (isOpen_lt (Complex.continuous_re.comp hφc) continuous_const)
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H :=
    (contMDiff_const.mul (contMDiff_const.sub (Complex.reCLM.contMDiff.comp hφ.contMDiff))).sub
      (contMDiff_const.mul (Complex.imCLM.contMDiff.comp hφ.contMDiff))
  have hne1 : ∀ x ∈ X, x ∈ W ↔ φ x ≠ 1 := fun x hx => by
    refine ⟨fun h e => ?_, fun h => ⟨hx, (lt_of_le_of_ne ?_ fun e => h ?_ : (φ x).re < 1)⟩⟩
    · have : (φ x).re < 1 := h.2
      simp [e] at this
    all_goals have hn := hφ.norm_eq_one x (le_of_lt hx)
    · exact hn ▸ Complex.re_le_norm _
    · refine hφ.eq_one_of_im_eq_zero (le_of_lt hx) ?_ (e.symm ▸ zero_le_one)
      have h1 : (φ x).re * (φ x).re + (φ x).im * (φ x).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
      rw [e] at h1
      nlinarith
  have hzero : ∀ x ∈ W, H x = 0 →
      (φ x).im = ε * u ∧ (φ x).re = (k ^ 2 - 1) / (k ^ 2 + 1) := fun x hx h0 =>
    (line_side (hφ.norm_eq_one x (le_of_lt hx.1)) hk hεε).2 hx.2 (sub_eq_zero.1 h0)
  have hρ : 0 < (k ^ 2 - 1) / (k ^ 2 + 1) := div_pos (by nlinarith) (by positivity)
  have hregH : ∀ x ∈ W, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0 := fun x hx h0 hd => by
    obtain ⟨him, hre⟩ := hzero x hx h0
    refine hreg x (le_of_lt hx.1) (hre ▸ hρ.le)
      (by rw [him, abs_mul, hε, one_mul, abs_of_pos hu0]; exact huη) ?_
    obtain ⟨A, hA⟩ : ∃ A : E3 →L[ℝ] ℂ, HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) φ x A :=
      ⟨_, ((hφ.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt⟩
    obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℝ, (∀ v, L v = k * -v.re - ε * v.im) ∧
        HasFDerivAt (fun z : ℂ => k * (1 - z.re) - ε * z.im) L (φ x) :=
      ⟨k • -Complex.reCLM - ε • Complex.imCLM, fun v => rfl,
        ((Complex.reCLM.hasFDerivAt.const_sub 1).const_mul k).sub
          (Complex.imCLM.hasFDerivAt.const_mul ε)⟩
    obtain ⟨Q, hQ⟩ : ∃ Q : ℂ →L[ℝ] ℝ, (∀ v, Q v = 2 * ((φ x).re * v.re + (φ x).im * v.im)) ∧
        HasFDerivAt (fun z : ℂ => z.re * z.re + z.im * z.im) Q (φ x) :=
      ⟨_, fun v => by
        show (φ x).re * v.re + (φ x).re * v.re + ((φ x).im * v.im + (φ x).im * v.im) = _
        ring, (Complex.reCLM.hasFDerivAt.mul Complex.reCLM.hasFDerivAt).add
          (Complex.imCLM.hasFDerivAt.mul Complex.imCLM.hasFDerivAt)⟩
    have hHd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x = L.comp A :=
      (hL.2.hasMFDerivAt.comp x hA).mfderiv
    have hev : (fun y => (φ y).re * (φ y).re + (φ y).im * (φ y).im) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [hX.mem_nhds hx.1] with y hy
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hφ.norm_eq_one y (le_of_lt hy),
        one_pow]
    have hQd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).re * (φ y).re + (φ y).im * (φ y).im) x =
        Q.comp A := (hQ.2.hasMFDerivAt.comp x hA).mfderiv
    have hId : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x = Complex.imCLM.comp A :=
      (Complex.imCLM.hasFDerivAt.hasMFDerivAt.comp x hA).mfderiv
    rw [hId]
    refine ContinuousLinearMap.ext fun v => ?_
    have e1 : L (A v) = 0 := DFunLike.congr_fun (hHd.symm.trans hd) v
    have e2 : Q (A v) = 0 := DFunLike.congr_fun
      (hQd.symm.trans (hev.mfderiv_eq.trans mfderiv_const)) v
    rw [hL.1] at e1
    rw [hQ.1] at e2
    have hdet : ε * (k * (φ x).im - ε * (φ x).re) = 1 := by
      rw [him, hre, mul_sub, ← mul_assoc, ← mul_assoc ε ε, hεε, one_mul]
      simp only [u]
      rw [show ε * k * (ε * (2 * k / (k ^ 2 + 1))) = ε * ε * (k * (2 * k / (k ^ 2 + 1))) by ring,
        hεε]
      field_simp
      ring
    show (A v).im = 0
    linear_combination (-(A v).im) * hdet + ε * (φ x).re * e1 + ε * k / 2 * e2
  have hzrange : ∀ x : {x // x ∈ W ∧ H x = 0},
      ∃ p, c p = ⟨x.1, x.2.1.1⟩ ∧ p.2 = t := fun x => by
    obtain ⟨him, hre⟩ := hzero x.1 x.2.1 x.2.2
    obtain ⟨p, hp⟩ := hrange ⟨x.1, x.2.1.1⟩
      (by show |(φ x.1).im| < _; rw [him, abs_mul, hε, one_mul, abs_of_pos hu0]; linarith)
      (by show 0 < (φ x.1).re; rw [hre]; exact hρ)
    refine ⟨p, hp, Subtype.ext ?_⟩
    have h := hcim p
    rw [hp] at h
    show p.2.1 = ε * u / C.width
    rw [eq_div_iff hw.ne', ← him]
    linarith [show (φ x.1).im = C.width * p.2.1 from h]
  choose p hp hpt using hzrange
  let q : C({x // x ∈ W ∧ H x = 0}, T) := ⟨fun x => (p x).1, continuous_fst.comp
    (hc.isEmbedding.continuous_iff.2 ((continuous_subtype_val.subtype_mk
      fun x : {x // x ∈ W ∧ H x = 0} => (x.2.1.1 : x.1 ∈ X)).congr fun x => (hp x).symm))⟩
  have hqc : ∀ x, (c (q x, t) : N) = x.1 := fun x => by
    have h := congrArg Subtype.val (hp x)
    rwa [show p x = (q x, t) from Prod.ext rfl (hpt x)] at h
  -- the disc above that level
  let F' : E2 → N := fun z => if h : z ∈ closedBall 0 1 then (F ⟨z, h⟩).1.1 else (c (y, t)).1
  have hF' : ∀ z (h : z ∈ closedBall (0 : E2) 1), F' z = (F ⟨z, h⟩).1.1 := fun z h => dif_pos h
  have hFc : ContinuousOn F' (closedBall 0 1) := continuousOn_iff_continuous_domRestrict.2
    ((continuous_subtype_val.comp (continuous_subtype_val.comp F.continuous)).congr
      fun z => (hF' z.1 z.2).symm)
  have hFW : MapsTo F' (closedBall 0 1) {x | x ∈ W ∧ 0 ≤ H x} := fun z hz => by
    rw [hF' z hz]
    set x := (F ⟨z, hz⟩).1
    have hout : ∀ p, c p = x → |t.1| ≤ |p.2.1| := fun p hp => not_lt.1 fun hlt =>
      (F ⟨z, hz⟩).2 ⟨p, hlt, hp⟩
    have hxW : x.1 ∈ W := (hne1 x.1 x.2).2 fun h1 => by
      have := hout (⟨x.1, x.2, h1⟩, ⟨0, by norm_num⟩) (Subtype.ext (C.sheetBand_zero _))
      rw [htabs, abs_zero] at this
      exact (div_pos hu0 hw).not_ge this
    refine ⟨hxW, sub_nonneg.2 ((line_side (hφ.norm_eq_one x.1 (le_of_lt x.2)) hk hεε).1 ?_)⟩
    by_contra! hno
    obtain ⟨-, h2, h3⟩ := hno
    obtain ⟨p, hp⟩ := hrange x (h3.trans_le (show u ≤ C.width by linarith)) h2
    have h := hout p hp
    rw [← hp, hcim, abs_mul, abs_of_pos hw] at h3
    rw [htabs, div_le_iff₀ hw] at h
    linarith
  have hPzero : ∀ z : T, (c (z, t) : N) ∈ W ∧ H (c (z, t)) = 0 := fun z => by
    have him : (φ (c (z, t))).im = ε * u := by
      rw [hcim]; show C.width * (ε * u / C.width) = _; field_simp
    have hre0 : 0 < (φ (c (z, t))).re := C.re_sheetBand_pos _ _
    have h1 : (φ (c (z, t))).re * (φ (c (z, t))).re +
        (φ (c (z, t))).im * (φ (c (z, t))).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
        hφ.norm_eq_one _ (hpos _).le, one_pow]
    have hre : (φ (c (z, t))).re = (k ^ 2 - 1) / (k ^ 2 + 1) := by
      rw [← pow_left_inj₀ hre0.le hρ.le two_ne_zero]
      rw [him, mul_mul_mul_comm, hεε, one_mul] at h1
      have : u * u + ((k ^ 2 - 1) / (k ^ 2 + 1)) ^ 2 = 1 := by
        simp only [u]; field_simp; ring
      linarith [sq (φ (c (z, t))).re]
    refine ⟨⟨hpos _, ?_⟩, ?_⟩
    · show (φ (c (z, t))).re < 1
      rw [hre, div_lt_one (by positivity)]
      linarith
    · show k * (1 - (φ (c (z, t))).re) - ε * (φ (c (z, t))).im = 0
      rw [him, hre, ← mul_assoc, hεε, one_mul]
      simp only [u]
      field_simp
      ring
  let back : C(T, {x // x ∈ W ∧ H x = 0}) := ⟨fun z => ⟨(c (z, t)).1, hPzero z⟩,
    (continuous_subtype_val.comp (hc.continuous.comp (by fun_prop))).subtype_mk _⟩
  have hqb : ∀ z, q (back z) = z := fun z => congrArg Prod.fst
    (hc.injective (show c (q (back z), t) = c (z, t) from Subtype.ext (hqc (back z))) :)
  obtain ⟨O, G, Φ, δ, -, hOW, -, hΦ, hΦi, hΦr, -, -, -, hδ, hδn⟩ :=
    exists_smooth_levelDisc hW hH.contMDiffOn hregH hFc hFW (back.comp R) (fun z => by
      rw [hF' z.1 (sphere_subset_closedBall z.2), hFR z]
      rfl) fun hn => hR (by
      rw [show R = q.comp (back.comp R) from ContinuousMap.ext fun z => (hqb (R z)).symm]
      exact hn.comp_right q)
  set L := Complex.orthonormalBasisOneI.repr
  let ι : C(Circle, sphere (0 : E2) 1) := ⟨fun w => ⟨L w, mem_sphere_zero_iff_norm.2
    ((L.norm_map _).trans (Circle.norm_coe w))⟩,
    (L.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let ι' : C(sphere (0 : E2) 1, Circle) := ⟨fun z => ⟨L.symm z, mem_sphere_zero_iff_norm.2
    ((L.symm.norm_map _).trans (mem_sphere_zero_iff_norm.1 z.2))⟩,
    (L.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hmem : ∀ z : ℂ, L (Chartwise.discRetraction z) ∈ closedBall (0 : E2) 1 := fun z => by
    rw [mem_closedBall_zero_iff, L.norm_map]
    exact mem_closedBall_zero_iff.1 (Chartwise.discRetraction_mem z)
  let eTc : C(T, {l // l ∈ P.sheet φ ∧ 0 < P.height l}) := eT
  let eTc' : C({l // l ∈ P.sheet φ ∧ 0 < P.height l}, T) := eT.symm
  refine ⟨t, fun z => Φ ⟨_, hmem z⟩, eTc.comp (q.comp (δ.comp ι)), fun h0 => ?_,
    (hΦ.comp ((L.continuous.comp Chartwise.continuous_discRetraction).subtype_mk _)).continuousOn,
    fun z _ => ?_, fun w w' hww => ?_, fun hn => hδn ?_, fun w => ?_⟩
  · rw [h0, mul_zero] at htε
    exact (div_pos hu0 hw).ne htε
  · obtain ⟨hO, -, hH0⟩ := hΦr.le (mem_range_self ⟨_, hmem z⟩)
    exact ⟨(hOW hO).1, (hne1 _ (hOW hO).1).1 (hOW hO)⟩
  · have h := eT.injective hww
    have h2 : (δ (ι w) : N) = δ (ι w') := by
      rw [← hqc (δ (ι w)), ← hqc (δ (ι w')), show q (δ (ι w)) = q (δ (ι w')) from h]
    rw [hδ, hδ] at h2
    exact Subtype.ext (L.injective (congrArg (fun z : closedBall (0 : E2) 1 => z.1) (hΦi h2)))
  · have hb := ((hn.comp_right eTc').comp_left ι').comp_right back
    convert hb using 1
    refine ContinuousMap.ext fun z => Subtype.ext ?_
    show (δ z : N) = c (eT.symm (eT (q (δ (ι (ι' z))))), t)
    rw [eT.symm_apply_apply, hqc]
    exact congrArg (fun z => (δ z : N)) (Subtype.ext (L.apply_symm_apply _).symm)
  · show Φ ⟨_, hmem w⟩ = C.sheetBand (eT (q (δ (ι w))), t)
    refine Eq.trans ?_ ((hδ (ι w)).symm.trans (hqc (δ (ι w))).symm)
    exact congrArg Φ (Subtype.ext (congrArg L (Chartwise.discRetraction_of_mem
      (mem_closedBall_zero_iff.2 (Circle.norm_coe w).le))))

namespace CutCollar.Bounds

variable {C : CutCollar P φ} (B : C.Bounds)

/-- A disc off the sheet with rim beside a loop of the sheet gives, at small heights and widths, a
disc in the cut above the height whose rim is the copy of the loop on that side. -/
theorem exists_disc_cut (hφ : P.IsSheet φ) {t : Ioo (-1 : ℝ) 1} (ht : t.1 ≠ 0) {E : ℂ → N}
    (hE : ContinuousOn E (closedBall 0 1))
    (hEm : MapsTo E (closedBall 0 1) {x | 0 < P.height x ∧ φ x ≠ 1})
    {l : C(Circle, {l // l ∈ P.sheet φ ∧ 0 < P.height l})} (hl : Injective l)
    (hEl : ∀ w : Circle, E w = C.sheetBand (l w, t)) :
    ∃ (c ε : ℝ) (f : ℂ → N), B.IsFine c ε ∧ ContinuousOn f (closedBall 0 1) ∧
      MapsTo f (closedBall 0 1) {x | 0 ≤ P.cutHeight φ ε x ∧ c < P.height x} ∧
      InjOn f (sphere 0 1) ∧ ∀ w : Circle, ∃ s : Ioo (-1 : ℝ) 1, 0 < t.1 * s.1 ∧
        C.sheetBand (l w, s) = f w ∧ P.cutHeight φ ε (f w) = 0 := by
  classical
  have hd := C.depth_pos
  have hE' := (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hE
  obtain ⟨m₀, hm₀, hmE⟩ := hE'.exists_forall_le' P.continuous_height.continuousOn
    (a := 0) (by rintro _ ⟨z, hz, rfl⟩; exact (hEm hz).1)
  obtain ⟨g₀, hg₀, hgE⟩ := hE'.exists_forall_le'
    (contMDiff_cutGauge hφ.contMDiff).continuous.continuousOn
    (a := 0) (by rintro _ ⟨z, hz, rfl⟩; exact Complex.normSq_pos.2 (sub_ne_zero.2 (hEm hz).2))
  set m := min (C.depth / 2) m₀
  have hm : 0 < m := lt_min (half_pos hd) hm₀
  obtain ⟨c₀, hc₀, hfine⟩ := B.exists_isFine hφ
  set c := min c₀ (m / 2)
  have hc : 0 < c := lt_min hc₀ (half_pos hm)
  have hcm : c < m := (min_le_right _ _).trans_lt (half_lt_self hm)
  obtain ⟨ε₀, hε₀, hfine⟩ := hfine c ⟨hc, min_le_left _ _⟩
  set ε := min ε₀ (g₀ * m / 2)
  have hε : 0 < ε := lt_min hε₀ (by positivity)
  have hB := hfine ε ⟨hε, min_le_left _ _⟩
  have hin : ∀ z ∈ closedBall (0 : ℂ) 1, m ≤ P.height (E z) ∧ 0 < P.cutHeight φ ε (E z) :=
    fun z hz => by
    have h1 := hmE _ (mem_image_of_mem E hz)
    have h2 := hgE _ (mem_image_of_mem E hz)
    refine ⟨(min_le_right _ _).trans h1, sub_pos.2 ?_⟩
    calc ε ≤ g₀ * m / 2 := min_le_right _ _
      _ < g₀ * m := half_lt_self (by positivity)
      _ ≤ cutGauge φ (E z) * P.height (E z) :=
          mul_le_mul h2 ((min_le_right _ _).trans h1) hm.le (hg₀.le.trans h2)
  have h2m : 2 * m ≤ C.depth := by linarith [min_le_left (C.depth / 2) m₀]
  have hlm : ∀ w, m ≤ P.height (l w).1 := fun w => by
    refine (IsThin.le_height_sheetBand_iff (C := C) h2m (l w) t).1.1 ?_
    rw [← hEl]
    exact (hin _ (mem_closedBall_zero_iff.2 (Circle.norm_coe w).le)).1
  have hband : ∀ w s, m ≤ P.height (C.sheetBand (l w, s)) := fun w s =>
    (IsThin.le_height_sheetBand_iff (C := C) h2m (l w) s).1.2 (hlm w)
  -- the copy on the side of `t`
  set e : Bool := decide (0 < t.1)
  set σ : ℝ := bif e then 1 else -1
  have hσt : 0 < σ * t.1 := by
    rcases lt_or_gt_of_ne ht with h | h
    · simp [σ, e, h.not_gt, h]
    · simp [σ, e, h]
  have hσσ : σ * σ = 1 := by cases he : e <;> simp [σ, he]
  obtain ⟨Eg, hEg⟩ := hB.toIsThin.exists_sheetGraph hφ e (a := m) (by linarith) h2m
  let Z : Circle → N := fun w => (Eg.symm ⟨(l w).1, (l w).2.1, hlm w⟩).1
  have hZc : Continuous Z := continuous_subtype_val.comp (Eg.symm.continuous.comp
    ((continuous_subtype_val.comp l.continuous).subtype_mk _))
  have hZ : ∀ w, P.cutHeight φ ε (Z w) = 0 ∧ m ≤ P.height (Z w) ∧
      ∃ s : Ioo (-1 : ℝ) 1, 0 < σ * s.1 ∧ C.sheetBand (l w, s) = Z w := fun w => by
    set z := Eg.symm ⟨(l w).1, (l w).2.1, hlm w⟩
    obtain ⟨⟨l', s⟩, hp, hp1⟩ := hEg z
    rw [Eg.apply_symm_apply] at hp1
    obtain rfl : l' = l w := Subtype.ext hp1
    refine ⟨z.2.1, z.2.2.1, s, ?_, hp⟩
    have hne := (hB.toIsThin.near_sheet hφ z.2.1 (by linarith [z.2.2.1])).2.2.2.2
    have hnn : 0 ≤ σ * (φ z.1).im := z.2.2.2
    rw [← hp, C.im_sheetBand] at hne hnn
    refine lt_of_le_of_ne (nonneg_of_mul_nonneg_right (mul_left_comm σ _ _ ▸ hnn) C.width_pos)
      fun h0 => hne ?_
    rw [(mul_eq_zero.1 h0.symm).resolve_left (left_ne_zero_of_mul_eq_one hσσ), mul_zero]
  -- the disc, and the band from its rim down to the sheet
  let dir : ℂ → Circle := fun p => if h : p = 0 then 1 else ⟨p / ‖p‖, mem_sphere_zero_iff_norm.2
    (by simp [h])⟩
  have hlev : ∀ p : ℂ, max 0 (min 1 (2 * (1 - ‖p‖))) * t.1 ∈ Ioo (-1 : ℝ) 1 := fun p => by
    refine abs_lt.1 ((abs_mul _ _).trans_lt ?_)
    have h1 : |max 0 (min 1 (2 * (1 - ‖p‖)))| ≤ 1 := abs_le.2
      ⟨by linarith [le_max_left (0 : ℝ) (min 1 (2 * (1 - ‖p‖)))],
        max_le zero_le_one (min_le_left _ _)⟩
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) h1) (abs_lt.2 t.2)
  let Gb : ℂ → N := fun p => C.sheetBand (l (dir p), ⟨_, hlev p⟩)
  have hdir : ContinuousOn dir {p | p ≠ 0} := by
    refine IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.congr
      (continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
        fun p hp => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp)) fun p hp => ?_)
    show ((dir p : Circle) : ℂ) = p / (‖p‖ : ℂ)
    simp [dir, show p ≠ 0 from hp]
  have hdir1 : ∀ w : Circle, dir w = w := fun w => Subtype.ext (by
    simp [dir, Circle.norm_coe w, Circle.coe_ne_zero w])
  let G : ℂ → N := fun p =>
    if 2 * ‖Chartwise.discRetraction p‖ ≤ 1 then E (2 * Chartwise.discRetraction p)
    else Gb (Chartwise.discRetraction p)
  have hrc := Chartwise.continuous_discRetraction
  have hhalf : ∀ p, 2 * ‖Chartwise.discRetraction p‖ ≤ 1 →
      2 * Chartwise.discRetraction p ∈ closedBall (0 : ℂ) 1 := fun p hp => by
    simpa [mem_closedBall_zero_iff] using hp
  have houter : ∀ p, 1 ≤ 2 * ‖Chartwise.discRetraction p‖ → Chartwise.discRetraction p ≠ 0 :=
    fun p hp h0 => by rw [h0] at hp; norm_num at hp
  have hG : Continuous G := by
    refine continuous_if (fun p hp => ?_) ?_ ?_
    · have h1 := frontier_le_subset_eq (continuous_const.mul hrc.norm) continuous_const hp
      set q := Chartwise.discRetraction p
      have hq : q ≠ 0 := houter p h1.ge
      have hn : ‖q‖ = 1 / 2 := by linarith [show 2 * ‖q‖ = 1 from h1]
      have h2 : (2 : ℂ) * q = dir q := by
        simp [dir, hq, hn]
        ring
      rw [h2, hEl]
      refine congrArg (fun s => C.sheetBand (l (dir q), s)) (Subtype.ext ?_)
      show t.1 = max 0 (min 1 (2 * (1 - ‖q‖))) * t.1
      rw [hn]
      norm_num
    · refine hE.comp (continuous_const.mul hrc).continuousOn fun p hp => hhalf p ?_
      exact closure_minimal subset_rfl (isClosed_le (continuous_const.mul hrc.norm)
        continuous_const) hp
    · refine ContinuousOn.mono ?_ (closure_minimal
        (fun p hp => show (1 : ℝ) ≤ 2 * ‖Chartwise.discRetraction p‖ from (not_le.1 hp).le)
        (isClosed_le continuous_const (continuous_const.mul hrc.norm)))
      refine C.isOpenEmbedding_sheetBand.continuous.comp_continuousOn
        ((l.continuous.comp_continuousOn
          (hdir.comp hrc.continuousOn houter)).prodMk ?_)
      exact (Continuous.subtype_mk (by fun_prop) _).continuousOn
  have hGm : ∀ p, m ≤ P.height (G p) := fun p => by
    by_cases hp : 2 * ‖Chartwise.discRetraction p‖ ≤ 1
    · simp only [G, if_pos hp]; exact (hin _ (hhalf p hp)).1
    · simp only [G, if_neg hp]; exact hband _ _
  have hlow : ∀ p, P.cutHeight φ ε (G p) ≤ 0 → ¬ 2 * ‖Chartwise.discRetraction p‖ ≤ 1 :=
    fun p hp h => by
    simp only [G, if_pos h] at hp
    exact hp.not_gt (hin _ (hhalf p h)).2
  let f : ℂ → N := fun p =>
    if P.cutHeight φ ε (G p) ≤ 0 then Z (dir (Chartwise.discRetraction p)) else G p
  have hf : Continuous f := by
    have hcont := (P.continuous_cutHeight hφ.contMDiff.continuous ε).comp hG
    refine continuous_if (fun p hp => ?_) ?_ hG.continuousOn
    · have h0 : P.cutHeight φ ε (G p) = 0 := frontier_le_subset_eq hcont continuous_const hp
      have hout := hlow p h0.le
      set w := dir (Chartwise.discRetraction p)
      set s : ℝ := max 0 (min 1 (2 * (1 - ‖Chartwise.discRetraction p‖))) * t.1
      have hGp : G p = C.sheetBand (l w, ⟨s, hlev _⟩) := if_neg hout
      have hs : 0 ≤ σ * s := by
        show 0 ≤ σ * (_ * t.1)
        rw [mul_left_comm]
        exact mul_nonneg (le_max_left _ _) hσt.le
      have hmem : P.cutHeight φ ε (G p) = 0 ∧ m ≤ P.height (G p) ∧ 0 ≤ σ * (φ (G p)).im := by
        refine ⟨h0, hGm p, ?_⟩
        rw [hGp, C.im_sheetBand, mul_left_comm]
        exact mul_nonneg C.width_pos.le hs
      obtain ⟨⟨l', s'⟩, hp', hl'⟩ := hEg ⟨G p, hmem⟩
      have heq : l' = l w :=
        congrArg Prod.fst (C.isOpenEmbedding_sheetBand.injective (hp'.trans hGp))
      have : Eg ⟨G p, hmem⟩ = ⟨(l w).1, (l w).2.1, hlm w⟩ :=
        Subtype.ext (hl'.symm.trans (congrArg Subtype.val heq))
      show Z w = G p
      simp only [Z, ← this, Eg.symm_apply_apply]
    · refine ContinuousOn.mono (s := {p | 1 ≤ 2 * ‖Chartwise.discRetraction p‖}) ?_ ?_
      · exact hZc.comp_continuousOn (hdir.comp hrc.continuousOn houter)
      · refine fun p hp => (not_le.1 (hlow p ?_)).le
        exact closure_minimal subset_rfl (isClosed_le hcont continuous_const) hp
  have hfs : ∀ w : Circle, f w = Z w := fun w => by
    have hw : Chartwise.discRetraction (w : ℂ) = w :=
      Chartwise.discRetraction_of_mem (mem_closedBall_zero_iff.2 (Circle.norm_coe w).le)
    have h0 : (⟨_, hlev w⟩ : Ioo (-1 : ℝ) 1) = ⟨0, by norm_num⟩ :=
      Subtype.ext (by simp [Circle.norm_coe])
    have hG0 : G w = (l w).1 := by
      simp only [G, hw]
      rw [if_neg (by rw [Circle.norm_coe]; norm_num)]
      simp only [Gb]
      rw [hdir1, h0, C.sheetBand_zero]
    have hneg : P.cutHeight φ ε (G w) ≤ 0 := by
      simp [hG0, cutHeight, cutGauge, (l w).2.1.2, hε.le]
    simp only [f, if_pos hneg, hw, hdir1]
  refine ⟨c, ε, f, hB, hf.continuousOn, fun p _ => ?_, fun v hv v' hv' h => ?_, fun w => ?_⟩
  · by_cases hp : P.cutHeight φ ε (G p) ≤ 0
    · simp only [f, if_pos hp]
      exact ⟨(hZ _).1.ge, hcm.trans_le (hZ _).2.1⟩
    · simp only [f, if_neg hp]
      exact ⟨(not_le.1 hp).le, hcm.trans_le (hGm p)⟩
  · let w : Circle := ⟨v, hv⟩
    let w' : Circle := ⟨v', hv'⟩
    have h2 : Z w = Z w' := by rw [← hfs, ← hfs]; exact h
    have h3 := Eg.symm.injective (Subtype.ext h2)
    exact congrArg Subtype.val (hl (Subtype.ext (congrArg Subtype.val h3 :)) : w = w')
  · obtain ⟨h0, -, s, hs, hb⟩ := hZ w
    refine ⟨s, ?_, hb.trans (hfs w).symm, by rw [hfs]; exact h0⟩
    nlinarith [mul_pos hσt hs]

end CutCollar.Bounds

end Canon.Sutured

end
