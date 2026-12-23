import Canon.Other.Proofs.Lemmas.Analysis.MonotoneExtension
import Canon.Other.Proofs.Lemmas.Analysis.SquareIsotopy.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Straightening the boundary of a change of parameter of the square

Following a change of parameter backwards along the sides, by shears that interpolate the inverse
parameters of opposite sides, makes it the identity on the boundary.

## Main results

* `Canon.IsSquareDiffeo.exists_fixing_boundary`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Canon

variable {P : Set (ℝ × ℝ)} {ρ σ : ℝ × ℝ → ℝ × ℝ}

/-- Changes of parameter compose. -/
theorem IsSquareDiffeo.comp (h : IsSquareDiffeo P ρ) (h' : IsSquareDiffeo P σ) :
    IsSquareDiffeo P (ρ ∘ σ) where
  smooth := h.smooth.comp h'.smooth
  bijOn := h.bijOn.comp h'.bijOn
  injective_fderiv p hp := by
    rw [fderiv_comp p (h.smooth.differentiable (by simp) _) (h'.smooth.differentiable (by simp) _)]
    exact (h.injective_fderiv _ (h'.bijOn.mapsTo hp)).comp (h'.injective_fderiv p hp)
  fixed p hp := by
    show ρ (σ p) = p
    rw [h'.fixed hp]
    exact h.fixed hp
  mem_side := h.mem_side
  axis p hp := by
    obtain ⟨d, hd, e⟩ := h.axis p hp
    obtain ⟨d', hd', e'⟩ := h'.axis p hp
    refine ⟨d' * d, mul_pos hd' hd, ?_⟩
    rw [fderiv_comp p (h.smooth.differentiable (by simp) _) (h'.smooth.differentiable (by simp) _)]
    show fderiv ℝ ρ (σ p) (fderiv ℝ σ p (0, 1)) = _
    rw [h'.fixed (.inr hp), id, e', show ((0 : ℝ), d') = d' • ((0 : ℝ),
      (1 : ℝ)) by simp, map_smul, e]
    simp

/-- The profile of the interpolation between opposite sides: `0` near `0` and `1` near `1`. -/
def sideProfile (y : ℝ) : ℝ := Real.smoothTransition (3 * y - 1)

theorem sideProfile_eventuallyEq {c : ℝ} (hc : c = 0 ∨ c = 1) : sideProfile =ᶠ[𝓝 c] fun _ => c := by
  rcases hc with rfl | rfl
  · filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)] with y (hy : y < 1 / 3) using
      Real.smoothTransition.zero_of_nonpos (by linarith)
  · filter_upwards [Ioi_mem_nhds (by norm_num : (2 : ℝ) / 3 < 1)] with y (hy : 2 / 3 < y) using
      Real.smoothTransition.one_of_one_le (by linarith)

/-- Interpolation of the parameters `f` and `g` of opposite sides, at the height `y`. -/
def sideMix (f g : ℝ → ℝ) (x y : ℝ) : ℝ := (1 - sideProfile y) * f x + sideProfile y * g x

/-- An increasing parameter of the interval. -/
structure IsSideParam (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  deriv_pos : ∀ x, 0 < deriv f x
  map_zero : f 0 = 0
  map_one : f 1 = 1

section Mix

variable {f g : ℝ → ℝ} (hf : IsSideParam f) (hg : IsSideParam g)

include hf hg

theorem contDiff_sideMix : ContDiff ℝ ∞ fun q : ℝ × ℝ => sideMix f g q.1 q.2 := by
  have hs : ContDiff ℝ ∞ sideProfile :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact ((contDiff_const.sub (hs.comp contDiff_snd)).mul (hf.smooth.comp contDiff_fst)).add
    ((hs.comp contDiff_snd).mul (hg.smooth.comp contDiff_fst))

theorem hasDerivAt_sideMix (x y : ℝ) :
    HasDerivAt (fun u => sideMix f g u y) (sideMix (deriv f) (deriv g) x y) x :=
  ((hf.smooth.differentiable (by simp) x).hasDerivAt.const_mul _).add
    ((hg.smooth.differentiable (by simp) x).hasDerivAt.const_mul _)

theorem sideMix_deriv_pos (x y : ℝ) : 0 < sideMix (deriv f) (deriv g) x y := by
  have h0 : 0 ≤ sideProfile y := Real.smoothTransition.nonneg _
  have h1 : sideProfile y ≤ 1 := Real.smoothTransition.le_one _
  rcases h1.eq_or_lt with h | h
  · simp [sideMix, h, hg.deriv_pos x]
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) (hf.deriv_pos x))
      (mul_nonneg h0 (hg.deriv_pos x).le)

theorem sideMix_bijOn (y : ℝ) :
    BijOn (fun x => sideMix f g x y) (Icc 0 1) (Icc 0 1) := by
  have hm : StrictMono fun x => sideMix f g x y :=
    strictMono_of_hasDerivAt_pos (fun x => hasDerivAt_sideMix hf hg x y)
      (fun x => sideMix_deriv_pos hf hg x y)
  have e0 : sideMix f g 0 y = 0 := by simp [sideMix, hf.map_zero, hg.map_zero]
  have e1 : sideMix f g 1 y = 1 := by simp [sideMix, hf.map_one, hg.map_one]
  refine ⟨fun x hx => ⟨e0 ▸ hm.monotone hx.1, e1 ▸ hm.monotone hx.2⟩, hm.injective.injOn, ?_⟩
  intro z hz
  exact intermediate_value_Icc zero_le_one
    (continuous_iff_continuousAt.2 fun x =>
      (hasDerivAt_sideMix hf hg x y).continuousAt).continuousOn
    (by rwa [e0, e1])

theorem sideMix_zero_one {x y : ℝ} (hx : x = 0 ∨ x = 1) : sideMix f g x y = x := by
  rcases hx with rfl | rfl <;>
    simp [sideMix, hf.map_zero, hg.map_zero, hf.map_one, hg.map_one]

/-- The shear along the horizontal sides. -/
theorem isSquareDiffeo_horizontal (hP : ∀ p ∈ P, p.1 ∈ Ioo (0 : ℝ) 1 ∧ (p.2 = 0 ∨ p.2 = 1))
    (hf0 : ∀ p ∈ P, p.2 = 0 → f p.1 = p.1) (hg1 : ∀ p ∈ P, p.2 = 1 → g p.1 = p.1) :
    IsSquareDiffeo P fun q => (sideMix f g q.1 q.2, q.2) := by
  have hG := contDiff_sideMix hf hg
  have hd : ∀ q : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ => (sideMix f g q.1 q.2, q.2))
      ((fderiv ℝ (fun q : ℝ × ℝ => sideMix f g q.1 q.2) q).prod (.snd ℝ ℝ ℝ)) q := fun q =>
    ((hG.differentiable (by simp) q).hasFDerivAt).prodMk hasFDerivAt_snd
  have hx : ∀ x y : ℝ, fderiv ℝ (fun q : ℝ × ℝ => sideMix f g q.1 q.2) (x, y) (1, 0) =
      sideMix (deriv f) (deriv g) x y := fun x y =>
    (HasFDerivAt.comp_hasDerivAt (l := fun q : ℝ × ℝ => sideMix f g q.1 q.2) x
      ((hG.differentiable (by simp) (x, y)).hasFDerivAt)
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).unique (hasDerivAt_sideMix hf hg x y)
  refine ⟨hG.prodMk contDiff_snd, ⟨?_, ?_, ?_⟩, fun p _ => ?_, ?_, hP, fun p hp => ⟨1, one_pos, ?_⟩⟩
  · rintro ⟨x, y⟩ h
    obtain ⟨h1, h2⟩ := mem_paramSquare.1 h
    exact mem_paramSquare.2 ⟨(sideMix_bijOn hf hg y).mapsTo h1, h2⟩
  · rintro ⟨x, y⟩ h ⟨x', y'⟩ h' e
    obtain ⟨e1, rfl : y = y'⟩ := Prod.mk.inj e
    exact Prod.ext ((sideMix_bijOn hf hg y).injOn (mem_paramSquare.1 h).1
      (mem_paramSquare.1 h').1 e1)
      rfl
  · rintro ⟨z, y⟩ h
    obtain ⟨x, hx, rfl⟩ := (sideMix_bijOn hf hg y).surjOn (mem_paramSquare.1 h).1
    exact ⟨(x, y), mem_paramSquare.2 ⟨hx, (mem_paramSquare.1 h).2⟩, rfl⟩
  · rw [(hd p).fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨hv1, hv2⟩ :=
      Prod.mk.inj (show (fderiv ℝ (fun q : ℝ × ℝ => sideMix f g q.1 q.2) p v, v.2)
      = ((0 : ℝ), (0 : ℝ)) from hv)
    rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) by ext <;> simp [hv2], map_smul, hx p.1 p.2,
      smul_eq_mul, mul_eq_zero, or_iff_left (sideMix_deriv_pos hf hg _ _).ne'] at hv1
    exact Prod.ext hv1 hv2
  · rintro q (hq | hq)
    · refine Prod.ext (sideMix_zero_one hf hg ?_) rfl
      rcases hq with rfl | rfl | rfl | rfl <;> simp
    · obtain ⟨-, h2⟩ := hP q hq
      refine Prod.ext ?_ rfl
      show sideMix f g q.1 q.2 = q.1
      rw [sideMix, (sideProfile_eventuallyEq h2).eq_of_nhds]
      rcases h2 with h2 | h2 <;> simp [h2, hf0 q hq, hg1 q hq]
  · have he : (fun y => sideMix f g p.1 y) =ᶠ[𝓝 p.2] fun _ => (1 - p.2) * f p.1 + p.2 * g p.1 := by
      filter_upwards [sideProfile_eventuallyEq (hP p hp).2] with y hy
      rw [sideMix, hy]
    rw [(hd p).fderiv]
    refine Prod.ext ?_ rfl
    exact (((hG.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).congr_of_eventuallyEq he.symm).unique
        (hasDerivAt_const _ _)

/-- The shear along the vertical sides. -/
theorem isSquareDiffeo_vertical (hP : ∀ p ∈ P, p.1 ∈ Ioo (0 : ℝ) 1 ∧ (p.2 = 0 ∨ p.2 = 1)) :
    IsSquareDiffeo P fun q => (q.1, sideMix f g q.2 q.1) := by
  have hG : ContDiff ℝ ∞ fun q : ℝ × ℝ => sideMix f g q.2 q.1 :=
    (contDiff_sideMix hf hg).comp (contDiff_snd.prodMk contDiff_fst)
  have hd : ∀ q : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ => (q.1, sideMix f g q.2 q.1))
      (ContinuousLinearMap.prod (.fst ℝ ℝ ℝ)
        (fderiv ℝ (fun q : ℝ × ℝ => sideMix f g q.2 q.1) q)) q := fun q =>
    hasFDerivAt_fst.prodMk ((hG.differentiable (by simp) q).hasFDerivAt)
  have hy : ∀ x y : ℝ, fderiv ℝ (fun q : ℝ × ℝ => sideMix f g q.2 q.1) (x, y) (0, 1) =
      sideMix (deriv f) (deriv g) y x := fun x y =>
    (HasFDerivAt.comp_hasDerivAt (l := fun q : ℝ × ℝ => sideMix f g q.2 q.1) y
      ((hG.differentiable (by simp) (x, y)).hasFDerivAt)
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).unique (hasDerivAt_sideMix hf hg y x)
  refine ⟨contDiff_fst.prodMk hG, ⟨?_, ?_, ?_⟩, fun p _ => ?_, ?_, hP,
    fun p _ => ⟨_, sideMix_deriv_pos hf hg p.2 p.1, ?_⟩⟩
  · rintro ⟨x, y⟩ h
    obtain ⟨h1, h2⟩ := mem_paramSquare.1 h
    exact mem_paramSquare.2 ⟨h1, (sideMix_bijOn hf hg x).mapsTo h2⟩
  · rintro ⟨x, y⟩ h ⟨x', y'⟩ h' e
    obtain ⟨rfl : x = x', e2⟩ := Prod.mk.inj e
    exact Prod.ext rfl
      ((sideMix_bijOn hf hg x).injOn (mem_paramSquare.1 h).2 (mem_paramSquare.1 h').2 e2)
  · rintro ⟨x, z⟩ h
    obtain ⟨y, hy, rfl⟩ := (sideMix_bijOn hf hg x).surjOn (mem_paramSquare.1 h).2
    exact ⟨(x, y), mem_paramSquare.2 ⟨(mem_paramSquare.1 h).1, hy⟩, rfl⟩
  · rw [(hd p).fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨hv1, hv2⟩ :=
      Prod.mk.inj (show (v.1, fderiv ℝ (fun q : ℝ × ℝ => sideMix f g q.2 q.1) p v)
      = ((0 : ℝ), (0 : ℝ)) from hv)
    rw [show v = v.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp [hv1], map_smul, hy p.1 p.2,
      smul_eq_mul, mul_eq_zero, or_iff_left (sideMix_deriv_pos hf hg _ _).ne'] at hv2
    exact Prod.ext hv1 hv2
  · rintro q (hq | hq)
    · refine Prod.ext rfl (sideMix_zero_one hf hg ?_)
      rcases hq with rfl | rfl | rfl | rfl <;> simp
    · exact Prod.ext rfl (sideMix_zero_one hf hg (hP q hq).2)
  · rw [(hd p).fderiv]
    exact Prod.ext rfl (hy p.1 p.2)

end Mix

/-- The parameter of a side has an increasing inverse on the line. -/
theorem exists_side_inverse {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv v t) (h0 : v 0 = 0) (h1 : v 1 = 1) :
    ∃ k, IsSideParam k ∧ (∀ t ∈ Icc (0 : ℝ) 1, v (k t) = t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, v t = t → k t = t := by
  obtain ⟨H, hH, hH', hs, heq⟩ := exists_extension_deriv_pos isOpen_univ zero_le_one
    (subset_univ _) hv.contDiffOn hpos
  have hm : StrictMono H := strictMono_of_deriv_pos hH'
  let e : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective H hm hs).toHomeomorph
  have hk : ContDiff ℝ ∞ e.symm := e.contDiff_symm_deriv (f' := deriv H) (fun x => (hH' x).ne')
    (fun x => (hH.differentiable (by simp) x).hasDerivAt) hH
  have heH : ∀ x, H (e.symm x) = x := fun x => e.apply_symm_apply x
  have hsm : ∀ {t}, t ∈ Icc (0 : ℝ) 1 → v t = t → e.symm t = t := fun {t} ht hvt => by
    apply e.injective
    rw [e.apply_symm_apply]
    exact ((heq ht).trans hvt).symm
  have hmono : StrictMono e.symm := fun a b hab => hm.lt_iff_lt.1 (by rwa [heH, heH])
  have e0 := hsm (left_mem_Icc.2 zero_le_one) h0
  have e1 := hsm (right_mem_Icc.2 zero_le_one) h1
  refine ⟨e.symm, ⟨hk, fun x => ?_, e0, e1⟩, fun t ht => ?_, fun t => hsm⟩
  · have hd := (hH.differentiable (by simp) (e.symm x)).hasDerivAt.comp x
      (hk.differentiable (by simp) x).hasDerivAt
    rw [show H ∘ e.symm = id from funext heH] at hd
    nlinarith [hd.unique (hasDerivAt_id x), hH' (e.symm x)]
  · have hkt : e.symm t ∈ Icc (0 : ℝ) 1 :=
      ⟨e0 ▸ hmono.monotone ht.1, e1 ▸ hmono.monotone ht.2⟩
    rw [← heq hkt, heH]

/-- A change of parameter is isotopic to one that fixes the boundary pointwise. -/
theorem IsSquareDiffeo.exists_fixing_boundary (h : IsSquareDiffeo P ρ) :
    ∃ σ, IsSquareIsotopic P ρ σ ∧ IsSquareDiffeo P σ ∧
      EqOn σ id (paramSquare \ interior paramSquare) := by
  have hs : ∀ c : ℝ, c = 0 ∨ c = 1 →
      (∃ k, IsSideParam k ∧ (∀ t ∈ Icc (0 : ℝ) 1, (ρ (k t, c)).1 = t) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, (ρ (t, c)).1 = t → k t = t) ∧
      ∃ k, IsSideParam k ∧ ∀ t ∈ Icc (0 : ℝ) 1, (ρ (c, k t)).2 = t := by
    intro c hc
    have hfix : ∀ q ∈ paramSquareCorners, ρ q = q := fun q hq => h.fixed (.inl hq)
    refine ⟨exists_side_inverse (h.smooth.fst.comp (contDiff_id.prodMk contDiff_const))
      (fun t ht => (h.deriv_side_pos hc ht).1) ?_ ?_, ?_⟩
    · rcases hc with rfl | rfl <;> simp [hfix]
    · rcases hc with rfl | rfl <;> simp [hfix]
    · obtain ⟨k, hk, hk', -⟩ := exists_side_inverse
        (h.smooth.snd.comp (contDiff_const.prodMk contDiff_id))
        (fun t ht => (h.deriv_side_pos hc ht).2.1)
        (by rcases hc with rfl | rfl <;> simp [hfix]) (by rcases hc with rfl | rfl <;> simp [hfix])
      exact ⟨k, hk, hk'⟩
  obtain ⟨⟨b, hb, hb', hbf⟩, l, hl, hl'⟩ := hs 0 (.inl rfl)
  obtain ⟨⟨t, ht, ht', htf⟩, r, hr, hr'⟩ := hs 1 (.inr rfl)
  let u : (ℝ → ℝ) → ℝ → ℝ → ℝ := fun k s x => x + Real.smoothTransition s * (k x - x)
  have hu : ∀ {k}, IsSideParam k → ∀ s, IsSideParam (u k s) := fun {k} hk s => by
    have hσ : ∀ x, HasDerivAt (u k s) (1 + Real.smoothTransition s * (deriv k x - 1)) x := fun x =>
      (hasDerivAt_id x).add (((hk.smooth.differentiable (by simp) x).hasDerivAt.sub
        (hasDerivAt_id x)).const_mul _)
    refine ⟨contDiff_id.add (contDiff_const.mul (hk.smooth.sub contDiff_id)), fun x => ?_,
      by simp [u, hk.map_zero], by simp [u, hk.map_one]⟩
    rw [(hσ x).deriv]
    rcases (Real.smoothTransition.le_one s).eq_or_lt with e | e
    · rw [e]
      linarith [hk.deriv_pos x]
    · nlinarith [mul_nonneg (Real.smoothTransition.nonneg s) (hk.deriv_pos x).le]
  have huc : ∀ {k}, IsSideParam k → ContDiff ℝ ∞ fun q : ℝ × ℝ => u k q.1 q.2 := fun {k} hk =>
    contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hk.smooth.comp contDiff_snd).sub contDiff_snd))
  let A : ℝ → ℝ × ℝ → ℝ × ℝ := fun s q => (sideMix (u b s) (u t s) q.1 q.2, q.2)
  let B : ℝ → ℝ × ℝ → ℝ × ℝ := fun s q => (q.1, sideMix (u l s) (u r s) q.2 q.1)
  have hA : ∀ s, IsSquareDiffeo P (A s) := fun s =>
    isSquareDiffeo_horizontal (hu hb s) (hu ht s) h.mem_side
      (fun p hp h2 => by
        show p.1 + _ * (b p.1 - p.1) = p.1
        rw [hbf p.1 (Ioo_subset_Icc_self (h.mem_side p hp).1)
          (by rw [show ((p.1 : ℝ), (0 : ℝ)) = p from Prod.ext rfl h2.symm, h.fixed (.inr hp)]; rfl)]
        ring)
      (fun p hp h2 => by
        show p.1 + _ * (t p.1 - p.1) = p.1
        rw [htf p.1 (Ioo_subset_Icc_self (h.mem_side p hp).1)
          (by rw [show ((p.1 : ℝ), (1 : ℝ)) = p from Prod.ext rfl h2.symm, h.fixed (.inr hp)]; rfl)]
        ring)
  have hB : ∀ s, IsSquareDiffeo P (B s) := fun s =>
    isSquareDiffeo_vertical (hu hl s) (hu hr s) h.mem_side
  let f : ℝ → ℝ × ℝ → ℝ × ℝ := fun s => ρ ∘ B s ∘ A s
  have hwc : ContDiff ℝ ∞ sideProfile :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hmix : ∀ {k k'}, IsSideParam k → IsSideParam k' →
      ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => sideMix (u k z.1) (u k' z.1) z.2.1 z.2.2 :=
    fun {k k'} hk hk' =>
      ((contDiff_const.sub (hwc.comp (contDiff_snd.comp contDiff_snd))).mul
        ((huc hk).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))).add
      ((hwc.comp (contDiff_snd.comp contDiff_snd)).mul
        ((huc hk').comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))))
  have hAc : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => A z.1 z.2 :=
    (hmix hb ht).prodMk (contDiff_snd.comp contDiff_snd)
  have hBc : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => B z.1 z.2 :=
    (contDiff_fst.comp contDiff_snd).prodMk ((hmix hl hr).comp (contDiff_fst.prodMk
      ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_fst.comp contDiff_snd))))
  have hfc : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => f z.1 z.2 :=
    h.smooth.comp (hBc.comp (contDiff_fst.prodMk hAc))
  have hfd : ∀ s, IsSquareDiffeo P (f s) := fun s => h.comp ((hB s).comp (hA s))
  have hf0 : f 0 = ρ := by
    funext q
    simp [f, A, B, u, sideMix, Real.smoothTransition.zero]
    congr 1
    exact Prod.ext (by ring) (by ring)
  refine ⟨f 1, hf0 ▸ IsSquareIsotopic.of_family hfc hfd, hfd 1, fun q hq => ?_⟩
  obtain ⟨hq1, hq2⟩ := hq
  obtain ⟨⟨x, y⟩, rfl⟩ : ∃ p : ℝ × ℝ, p = q := ⟨q, rfl⟩
  obtain ⟨hx, hy⟩ := mem_paramSquare.1 hq1
  have e1 : u b 1 = b ∧ u t 1 = t ∧ u l 1 = l ∧ u r 1 = r := by
    simp [u, Real.smoothTransition.one]
  show ρ (B 1 (A 1 (x, y))) = (x, y)
  simp only [A, B, e1]
  have hmem : ∀ {k : ℝ → ℝ}, IsSideParam k → ∀ z ∈ Icc (0 : ℝ) 1, k z ∈ Icc (0 : ℝ) 1 :=
    fun {k} hk z hz =>
      have hm := strictMono_of_deriv_pos hk.deriv_pos
      ⟨hk.map_zero ▸ hm.monotone hz.1, hk.map_one ▸ hm.monotone hz.2⟩
  have hw : ∀ {c : ℝ}, c = 0 ∨ c = 1 → sideProfile c = c := fun hc =>
    (sideProfile_eventuallyEq hc).eq_of_nhds
  rcases IsSquareDiffeo.boundary_cases hq1 hq2 with e | e | e | e <;> simp only at e <;> subst e
  · rw [sideMix_zero_one hb ht (.inl rfl)]
    refine Prod.ext (h.side_vertical (.inl rfl) ?_) ?_
    · simpa [sideMix, hw (.inl rfl)] using hmem hl y hy
    · simpa [sideMix, hw (.inl rfl)] using hl' y hy
  · rw [sideMix_zero_one hb ht (.inr rfl)]
    refine Prod.ext (h.side_vertical (.inr rfl) ?_) ?_
    · simpa [sideMix, hw (.inr rfl)] using hmem hr y hy
    · simpa [sideMix, hw (.inr rfl)] using hr' y hy
  · rw [sideMix_zero_one hl hr (.inl rfl)]
    refine Prod.ext ?_ (h.side_horizontal (.inl rfl) ?_)
    · simpa [sideMix, hw (.inl rfl)] using hb' x hx
    · simpa [sideMix, hw (.inl rfl)] using hmem hb x hx
  · rw [sideMix_zero_one hl hr (.inr rfl)]
    refine Prod.ext ?_ (h.side_horizontal (.inr rfl) ?_)
    · simpa [sideMix, hw (.inr rfl)] using ht' x hx
    · simpa [sideMix, hw (.inr rfl)] using hmem ht x hx

end Canon

end
