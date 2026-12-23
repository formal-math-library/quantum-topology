import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ProductNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.SideLoop
import Canon.Other.Proofs.Lemmas.Topology.PolarDisc
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A singular disc on one side of a surface that is not π₁-injective

If a smooth two-sided surface in a compact 3-manifold is not π₁-injective, then the interior of the
manifold has an open set in which the interior part of the surface is a regular level of a smooth
function, and a map of the disc into the part where the function is not negative whose rim lies in
the surface and is not null-homotopic there. The interior may be read as a manifold without
boundary.

## Main results

* `Canon.IsSmoothTwoSidedSurface.exists_sideDisc`: the disc in the manifold.
* `Canon.IsSmoothTwoSidedSurface.exists_sideDisc_boundaryless`: the disc in the interior as a
  manifold without boundary.
-/

open Set Filter Metric Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Canon

universe u

/-- A smooth function of the level that is the level near zero, positive at positive levels and
one far from zero. -/
theorem exists_levelProfile :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ u, u ∈ Icc (-1 / 8 : ℝ) (1 / 16) → g u = u) ∧
      (∀ u, 1 / 4 ≤ |u| → g u = 1) ∧ ∀ u, 1 / 16 ≤ u → 1 / 16 ≤ g u := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  refine ⟨fun u => φ u * u + (1 - φ u),
    (φ.contDiff.mul contDiff_id).add (contDiff_const.sub φ.contDiff), fun u hu => ?_,
    fun u hu => ?_, fun u hu => ?_⟩
  · have h : φ u = 1 := φ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
      constructor <;> (simp only [φ]; linarith [hu.1, hu.2]))
    simp [h]
  · have h : φ u = 0 := φ.zero_of_le_dist (by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact hu)
    simp [h]
  · show 1 / 16 ≤ φ u * u + (1 - φ u)
    nlinarith [φ.nonneg (x := u), φ.le_one (x := u)]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M}

/-- A surface that is not π₁-injective bounds a singular disc on one side: an open set `W` of the
interior, a function `H` cutting out the interior part `S₀` of the surface in it, and a disc `F`
where `H` is not negative, with essential rim in `S₀`. -/
theorem IsSmoothTwoSidedSurface.exists_sideDisc (hS : IsSmoothTwoSidedSurface S)
    (hinj : ¬ IsPi1Injective S) :
    ∃ (W : Set M) (H : M → ℝ) (F : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, M)),
      IsOpen W ∧ W ⊆ (𝓡∂ 3).interior M ∧ ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ H W ∧
      {x ∈ W | H x = 0} = S ∩ (𝓡∂ 3).interior M ∧
      (∀ x ∈ S ∩ (𝓡∂ 3).interior M, ∃ v : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) H x v ≠ (0 : ℝ)) ∧
      (∀ z, F z ∈ W ∧ 0 ≤ H (F z)) ∧
      ∃ R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ↥(S ∩ (𝓡∂ 3).interior M)),
        (∀ z, (R z : M) = F ⟨z, sphere_subset_closedBall z.2⟩) ∧ ¬ R.Nullhomotopic := by
  classical
  obtain ⟨hScl, U, f, hU, hf, hSf, hreg⟩ := id hS
  obtain ⟨ε₀, r, c, hε₀, hc, hcU, -, -, hrc, hmid, hbd⟩ :=
    IsSmoothTwoSidedSurface.exists_productNeighbourhood hScl hU hf hSf hreg
  obtain ⟨y, ε, hε, hpush⟩ := hS.exists_side_not_injective hinj hc hmid hbd
  have hεε : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  have hε0 : ε ≠ 0 := fun h => by simp [h] at hεε
  obtain ⟨g, hg, hgid, hgone, hgpos⟩ := exists_levelProfile
  let T := ↥(S ∩ (𝓡∂ 3).interior M)
  let ι : T → S := Set.inclusion inter_subset_left
  have hI : IsOpen ((𝓡∂ 3).interior M) := (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
  have hiff : ∀ (s : S) t, c (s, t) ∈ (𝓡∂ 3).interior M ↔ (s : M) ∈ (𝓡∂ 3).interior M :=
    fun s t => by simp only [← ModelWithCorners.compl_boundary, mem_compl_iff, hbd]
  have : CompactSpace S := isCompact_iff_compactSpace.1 hScl.isCompact
  have hband : ∀ a b : ℝ, Icc a b ⊆ Ioo (-1) 1 →
      IsClosed (c '' {p | ε * (p.2 : ℝ) ∈ Icc a b}) := fun a b hab => by
    have hK : IsCompact ((fun u : Ioo (-1 : ℝ) 1 => ε * (u : ℝ)) ⁻¹' Icc a b) := by
      refine Subtype.isCompact_iff.2 ?_
      have : (Subtype.val '' ((fun u : Ioo (-1 : ℝ) 1 => ε * (u : ℝ)) ⁻¹' Icc a b)) =
          (fun u => ε * u) '' Icc a b := by
        ext u
        refine ⟨?_, fun ⟨v, hv, e⟩ => ?_⟩
        · rintro ⟨v, hv, rfl⟩
          exact ⟨_, hv, show ε * (ε * (v : ℝ)) = v by rw [← mul_assoc, hεε, one_mul]⟩
        · subst e
          have hu : ε * v ∈ Ioo (-1 : ℝ) 1 := by
            rw [mem_Ioo, ← abs_lt, abs_mul, hε, one_mul, abs_lt]
            exact hab hv
          exact ⟨⟨_, hu⟩, by
            show ε * (ε * v) ∈ Icc a b
            rwa [← mul_assoc, hεε, one_mul], rfl⟩
      rw [this]
      exact isCompact_Icc.image (continuous_const.mul continuous_id)
    rw [show {p : S × Ioo (-1 : ℝ) 1 | ε * (p.2 : ℝ) ∈ Icc a b} =
      univ ×ˢ ((fun u : Ioo (-1 : ℝ) 1 => ε * (u : ℝ)) ⁻¹' Icc a b) by ext p; simp]
    exact ((isCompact_univ.prod hK).image hc.continuous).isClosed
  let H : M → ℝ := fun x => if x ∈ range c then g (ε * (f x / ε₀)) else 1
  have hHc : ∀ s t, H (c (s, t)) = g (ε * t) := fun s t => by
    show (if c (s, t) ∈ range c then g (ε * (f (c (s, t)) / ε₀)) else 1) = _
    rw [if_pos (mem_range_self _), (hrc s t).2, mul_div_cancel_left₀ _ hε₀.ne']
  have hout : ∀ x ∉ c '' {p | ε * (p.2 : ℝ) ∈ Icc (-1 / 4) (1 / 4)}, H x = 1 := fun x hx => by
    by_cases h : x ∈ range c
    · obtain ⟨⟨s, t⟩, rfl⟩ := h
      rw [hHc, hgone _ (not_lt.1 fun h => hx ⟨(s, t), ⟨?_, ?_⟩, rfl⟩)]
      · linarith [(abs_lt.1 h).1]
      · exact (abs_lt.1 h).2.le
    · exact if_neg h
  set W : Set M := (𝓡∂ 3).interior M \ c '' {p | ε * (p.2 : ℝ) ∈ Icc (-1 / 4) (-1 / 8)}
  have hW : IsOpen W := hI.sdiff (hband _ _ fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hmemW : ∀ (s : S) t, c (s, t) ∈ W ↔
      (s : M) ∈ (𝓡∂ 3).interior M ∧ ε * (t : ℝ) ∉ Icc (-1 / 4) (-1 / 8) := fun s t => by
    rw [Set.mem_sdiff, hiff]
    refine and_congr_right fun _ => not_congr ⟨fun ⟨p, hp, e⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
    rwa [hc.injective e] at hp
  have hHsmooth : ∀ x, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ H x := fun x => by
    by_cases h : x ∈ range c
    · have hgf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun z => g (ε * (f z / ε₀))) x :=
        ((hg.comp (contDiff_const.mul (contDiff_id.div_const ε₀))).contDiffAt
          (x := f x)).comp_contMDiffAt
          ((hf x (hcU h)).contMDiffAt (hU.mem_nhds (hcU h)))
      exact hgf.congr_of_eventuallyEq
        (eventuallyEq_of_mem (hc.isOpen_range.mem_nhds h) fun z hz => if_pos hz)
    · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
        (eventuallyEq_of_mem ((hband _ _ fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
          ).isOpen_compl.mem_nhds fun hx => h (image_subset_range _ _ hx)) hout)
  -- levels and signs
  have hlevel : ∀ x ∈ W, |H x| < 1 / 16 → ∃ (s : T) (t : Ioo (-1 : ℝ) 1),
      |(t : ℝ)| < 1 / 16 ∧ c (ι s, t) = x := fun x hx hHx => by
    obtain ⟨⟨s, t⟩, ht, rfl⟩ : x ∈ c '' {p | ε * (p.2 : ℝ) ∈ Icc (-1 / 4) (1 / 4)} :=
      by_contra fun h => by rw [hout x h] at hHx; norm_num at hHx
    obtain ⟨hs, hn⟩ := (hmemW s t).1 hx
    refine ⟨⟨s, s.2, hs⟩, t, ?_, rfl⟩
    rw [hHc] at hHx
    have h1 : ε * (t : ℝ) < 1 / 16 := by
      by_contra h
      linarith [hgpos _ (not_lt.1 h), (abs_lt.1 hHx).2]
    have h2 : -1 / 8 < ε * (t : ℝ) := by
      by_contra h
      exact hn ⟨ht.1, not_lt.1 h⟩
    rw [hgid _ ⟨h2.le, h1.le⟩, abs_mul, hε, one_mul] at hHx
    exact hHx
  have hnear : ∀ (s : T) (t : Ioo (-1 : ℝ) 1), |(t : ℝ)| < 1 / 16 →
      c (ι s, t) ∈ W ∧ H (c (ι s, t)) = ε * t := fun s t ht => by
    have : |ε * (t : ℝ)| < 1 / 16 := by rwa [abs_mul, hε, one_mul]
    rw [abs_lt] at this
    exact ⟨(hmemW _ _).2 ⟨s.2.2, fun h => by linarith [h.2, this.1]⟩,
      by rw [hHc, hgid _ ⟨by linarith, by linarith⟩]⟩
  -- the singular disc
  obtain ⟨t₀, ht₀⟩ : ∃ t : Ioo (-1 : ℝ) 1, (t : ℝ) = ε / 2 := by
    refine ⟨⟨ε / 2, ?_⟩, rfl⟩
    rcases (abs_eq zero_le_one).1 hε with h | h <;> rw [h] <;> norm_num
  have ht₀ε : ε * (t₀ : ℝ) = 1 / 2 := by rw [ht₀, ← mul_div_assoc, hεε]
  have ht₀a : |(t₀ : ℝ)| = 1 / 2 := by rw [ht₀, abs_div, hε, abs_two]
  let Y : Set M := (𝓡∂ 3).interior M \ c '' {p | |(p.2 : ℝ)| < |(t₀ : ℝ)|}
  have hPY : ∀ s : T, c (ι s, t₀) ∈ Y := fun s => ⟨(hiff _ _).2 s.2.2, fun ⟨p, hp, e⟩ => by
    rw [hc.injective e] at hp
    exact lt_irrefl _ hp.out⟩
  let P : C(T, Y) := ⟨fun s => ⟨c (ι s, t₀), hPY s⟩,
    (hc.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hnot := hpush t₀ (by rw [ht₀ε]; norm_num) ht₀ε.le P fun _ => rfl
  rw [fundamentalGroup_map_injective_iff] at hnot
  obtain ⟨q, hq, hq1⟩ : ∃ q : Path.Homotopic.Quotient y y,
      q.map P = .refl (P y) ∧ q ≠ .refl y := by
    by_contra! h
    exact hnot h
  induction q using Path.Homotopic.Quotient.ind with | mk γ =>
  obtain ⟨K⟩ := Path.Homotopic.Quotient.exact hq
  let lev : I → Ioo (-1 : ℝ) 1 := fun ρ => ⟨ε * min (1 / 2) (1 - (ρ : ℝ)), by
    have h1 : |ε * min (1 / 2) (1 - (ρ : ℝ))| < 1 := by
      rw [abs_mul, hε, one_mul, abs_lt]
      exact ⟨lt_min (by norm_num) (by linarith [ρ.2.2]), (min_le_left _ _).trans_lt (by norm_num)⟩
    exact abs_lt.1 h1⟩
  have hlev : Continuous lev := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hlevK : ∀ ρ : I, (ρ : ℝ) = 1 / 2 → lev ρ = t₀ := fun ρ h => Subtype.ext <| by
    show ε * min (1 / 2) (1 - (ρ : ℝ)) = t₀
    rw [h, ht₀]
    norm_num
    ring
  let Gd : C(I × I, M) :=
    ⟨fun q => if (q.1 : ℝ) ≤ 1 / 2 then (K (projIcc 0 1 zero_le_one (1 - 2 * (q.1 : ℝ)), q.2) : Y)
      else c (ι (γ q.2), lev q.1), by
      refine Continuous.if_le (by fun_prop) (hc.continuous.comp ?_) (by fun_prop) continuous_const
        fun q hq => ?_
      · exact ((continuous_inclusion inter_subset_left).comp
          (γ.continuous.comp continuous_snd)).prodMk (hlev.comp continuous_fst)
      · rw [show projIcc 0 1 zero_le_one (1 - 2 * (q.1 : ℝ)) = 0 from Subtype.ext (by simp [hq]),
          K.apply_zero, hlevK _ hq]
        rfl⟩
  have hGd0 : ∀ θ, Gd (0, θ) = Gd (0, 0) := fun θ => by
    simp [Gd]
  have hGd1 : ∀ ρ, Gd (ρ, 1) = Gd (ρ, 0) := fun ρ => by
    simp [Gd]
  obtain ⟨F, hF⟩ := exists_disc_lift Gd hGd0 hGd1
  have hFW : ∀ z, F z ∈ W ∧ 0 ≤ H (F z) := fun z => by
    obtain ⟨⟨ρ, θ⟩, rfl⟩ := surjective_discPolar z
    rw [hF]
    by_cases hρ : (ρ : ℝ) ≤ 1 / 2
    · rw [show Gd (ρ, θ) = (K (projIcc 0 1 zero_le_one (1 - 2 * (ρ : ℝ)), θ) : Y).1 from if_pos hρ]
      set x := K (projIcc 0 1 zero_le_one (1 - 2 * (ρ : ℝ)), θ)
      have hfar : ∀ a b : ℝ, -(1 / 2) < a → b < 1 / 2 →
          (x : M) ∉ c '' {p | ε * (p.2 : ℝ) ∈ Icc a b} := fun a b ha hb ⟨p, hp, e⟩ => by
        refine x.2.2 ⟨p, ?_, e⟩
        show |(p.2 : ℝ)| < |(t₀ : ℝ)|
        have h : |ε * (p.2 : ℝ)| = |(p.2 : ℝ)| := by rw [abs_mul, hε, one_mul]
        rw [ht₀a, ← h, abs_lt]
        exact ⟨ha.trans_le hp.1, hp.2.trans_lt hb⟩
      refine ⟨⟨x.2.1, hfar _ _ (by norm_num) (by norm_num)⟩, ?_⟩
      rw [hout _ (hfar _ _ (by norm_num) (by norm_num))]
      exact zero_le_one
    · rw [show Gd (ρ, θ) = c (ι (γ θ), lev ρ) from if_neg hρ]
      have hm : ε * (lev ρ : ℝ) = 1 - ρ := by
        show ε * (ε * min (1 / 2) (1 - (ρ : ℝ))) = 1 - ρ
        rw [← mul_assoc, hεε, one_mul, min_eq_right (by linarith [not_le.1 hρ])]
      refine ⟨(hmemW _ _).2 ⟨(γ θ).2.2, fun h => by linarith [h.2, ρ.2.2, hm]⟩, ?_⟩
      rw [hHc, hm]
      rcases le_total (1 - (ρ : ℝ)) (1 / 16) with h | h
      · rw [hgid _ ⟨by linarith [ρ.2.2], h⟩]
        linarith [ρ.2.2]
      · linarith [hgpos _ h]
  have hrim : ∀ θ, F (discPolar (1, θ)) = γ θ := fun θ => by
    rw [hF]
    show (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else c (ι (γ θ), lev 1)) = _
    rw [if_neg (by norm_num), show lev 1 = ⟨0, by norm_num⟩ from Subtype.ext (by simp [lev])]
    exact hmid _
  have hrimS : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      F ⟨z, sphere_subset_closedBall z.2⟩ ∈ S ∩ (𝓡∂ 3).interior M := fun z => by
    obtain ⟨⟨ρ, θ⟩, hρ⟩ := surjective_discPolar ⟨z, sphere_subset_closedBall z.2⟩
    have h1 : (ρ : ℝ) = 1 := by
      have := congrArg (fun w : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 => ‖w.1‖) hρ
      simpa [coe_discPolar, norm_turnPolar, abs_of_nonneg ρ.2.1] using this
    obtain rfl : ρ = 1 := Subtype.ext h1
    rw [← hρ, hrim]
    exact (γ θ).2
  let R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, T) :=
    ⟨fun z => ⟨F ⟨z, sphere_subset_closedBall z.2⟩, hrimS z⟩, by fun_prop⟩
  refine ⟨W, H, F, hW, sdiff_subset, fun x _ => (hHsmooth x).contMDiffWithinAt, ?_, fun x hx => ?_,
    hFW, R, fun _ => rfl, fun hR => hq1 ?_⟩
  · ext x
    refine ⟨fun ⟨hxW, hx0⟩ => ?_, fun hx => ?_⟩
    · obtain ⟨s, t, ht, rfl⟩ := hlevel x hxW (by simp [hx0])
      rw [(hnear s t ht).2, mul_eq_zero, or_iff_right hε0] at hx0
      rw [show t = ⟨0, by norm_num⟩ from Subtype.ext hx0, hmid]
      exact s.2
    · have h := hnear ⟨x, hx⟩ ⟨0, by norm_num⟩ (by norm_num)
      rw [hmid] at h
      exact ⟨h.1, by simpa using h.2⟩
  · obtain ⟨v, -, hv⟩ := hreg x hx.1
    refine ⟨v, ?_⟩
    have hev : H =ᶠ[𝓝 x] (ε / ε₀) • f := by
      have ho : c '' {p | |(p.2 : ℝ)| < 1 / 16} ∈ 𝓝 x := (hc.isOpenMap _
        (isOpen_lt (by fun_prop) continuous_const)).mem_nhds
        ⟨(⟨x, hx.1⟩, ⟨0, by norm_num⟩), by simp, hmid _⟩
      filter_upwards [ho] with z hz
      obtain ⟨⟨s, t⟩, ht, rfl⟩ := hz
      have : |ε * (t : ℝ)| < 1 / 16 := by rw [abs_mul, hε, one_mul]; exact ht
      rw [abs_lt] at this
      rw [hHc, hgid _ ⟨by linarith, by linarith⟩, Pi.smul_apply, (hrc s t).2, smul_eq_mul]
      field_simp
    have hxU : x ∈ U := by rw [hSf] at hx; exact hx.1.1
    rw [hev.mfderiv_eq, const_smul_mfderiv
      (((hf x hxU).contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp))]
    exact smul_ne_zero (div_ne_zero hε0 hε₀.ne') hv
  · refine Path.Homotopic.Quotient.eq.2 (homotopic_refl_of_rim_nullhomotopic hR fun θ => ?_)
    exact Subtype.ext (hrim θ)

/-- The singular disc on one side, in the interior read as a manifold without boundary `N`: `ι`
carries the zero set of `H` onto the interior part of the surface. -/
theorem IsSmoothTwoSidedSurface.exists_sideDisc_boundaryless (hS : IsSmoothTwoSidedSurface S)
    (hinj : ¬ IsPi1Injective S) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T2Space N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (ι : N → M) (W : Set N) (H : N → ℝ) (F : EuclideanSpace ℝ (Fin 2) → N),
      IsLocalDiffeomorph (𝓡 3) (𝓡∂ 3) ∞ ι ∧ IsOpenEmbedding ι ∧
      range ι = (𝓡∂ 3).interior M ∧
      IsOpen W ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H W ∧ {y | y ∈ W ∧ H y = 0} = ι ⁻¹' S ∧
      (∀ y ∈ W, H y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y ≠ 0) ∧
      ContinuousOn F (closedBall 0 1) ∧
      MapsTo F (closedBall 0 1) {y | y ∈ W ∧ 0 ≤ H y} ∧
      ∃ γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {y // y ∈ W ∧ H y = 0}),
        (∀ p, (γ p : N) = F p) ∧ ¬ γ.Nullhomotopic := by
  classical
  obtain ⟨W, H, F, hW, hWI, hH, hzero, hreg, hF, R, hR, hRn⟩ := hS.exists_sideDisc hinj
  obtain ⟨N, _, _, _, _, ι, hι, he, hrange⟩ := exists_interiorManifold (𝓡∂ 3) M
  have hFι : ∀ z, F z ∈ range ι := fun z => hrange ▸ hWI (hF z).1
  choose F' hF' using hFι
  have hF'c : Continuous F' := by
    rw [he.isInducing.continuous_iff, show ι ∘ F' = F from funext hF']
    exact F.continuous
  have hzero' : ∀ y, (y ∈ ι ⁻¹' W ∧ H (ι y) = 0) ↔ ι y ∈ S := fun y => by
    rw [mem_preimage, ← Set.mem_ofPred_eq (p := fun x => x ∈ W ∧ H x = 0), hzero]
    exact and_iff_left (hrange ▸ mem_range_self y)
  have : Nonempty N := ⟨F' ⟨0, by simp⟩⟩
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, ι, ι ⁻¹' W, H ∘ ι,
    fun p => if h : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then F' ⟨p, h⟩
      else Classical.arbitrary N, hι, he, hrange, hW.preimage he.continuous, ?_,
    Set.ext hzero', fun y hy hy0 hd => ?_, ?_, fun p hp => ?_, ?_⟩
  · intro y hy
    exact (((hH _ hy).contMDiffAt (hW.mem_nhds hy)).comp y (hι y).contMDiffAt).contMDiffWithinAt
  · obtain ⟨v, hv⟩ := hreg (ι y) (hzero ▸ ⟨hy, hy0⟩)
    let e := hι.mfderivToContinuousLinearEquiv (by simp) y
    refine hv ?_
    have h := hι.mfderiv_comp_eq (((hH _ hy).contMDiffAt (hW.mem_nhds hy)).mdifferentiableAt
      (by simp)) (e.symm v)
    rw [hd] at h
    exact (congrArg (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) H (ι y)) (e.apply_symm_apply v)).symm.trans h.symm
  · rw [continuousOn_iff_continuous_domRestrict]
    refine hF'c.congr fun p => ?_
    rw [domRestrict_apply, dif_pos p.2]
  · simp only [hp, dif_pos, mem_ofPred_eq, mem_preimage, Function.comp_apply, hF']
    exact hF _
  · have hγmem : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        F' ⟨p, sphere_subset_closedBall p.2⟩ ∈ ι ⁻¹' W ∧
          H (ι (F' ⟨p, sphere_subset_closedBall p.2⟩)) = 0 := fun p => by
      rw [hzero', hF', ← hR]
      exact (R p).2.1
    let γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        {y // y ∈ ι ⁻¹' W ∧ (H ∘ ι) y = 0}) :=
      ⟨fun p => ⟨_, hγmem p⟩, (hF'c.comp (by fun_prop)).subtype_mk _⟩
    refine ⟨γ, fun p => by simp [γ, sphere_subset_closedBall p.2], fun hn => hRn ?_⟩
    let j : C({y // y ∈ ι ⁻¹' W ∧ (H ∘ ι) y = 0}, ↥(S ∩ (𝓡∂ 3).interior M)) :=
      ⟨fun y => ⟨ι y.1, (hzero' y.1).1 y.2, hrange ▸ mem_range_self _⟩,
        (he.continuous.comp continuous_subtype_val).subtype_mk _⟩
    rw [show R = j.comp γ from ContinuousMap.ext fun p => Subtype.ext ((hR p).trans (hF' _).symm)]
    exact hn.comp_right j

end Canon
