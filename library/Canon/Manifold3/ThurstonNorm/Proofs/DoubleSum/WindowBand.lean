/-
A band about a sheet adapted to a window of a crossing sheet.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Band
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Collapse
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.ReducedWeight

/-!
# A band about a sheet adapted to a window of a crossing sheet

For a small width the collapse of a sheet lives in a band about it. In the band the collapse of a
crossing sheet is constant along the orbits: near the crossings its turn is, elsewhere it is one.

## Main definitions

* `Manifold3.DoubleSum.WindowBand`

## Main results

* `Manifold3.DoubleSum.IsCrossing.exists_windowBand`
* `Manifold3.DoubleSum.WindowBand.collapsed_foot`
* `Manifold3.DoubleSum.WindowBand.exists_angle`
-/

noncomputable section

open Set Filter Topology Function Real
open scoped Manifold ContDiff

namespace Manifold3.DoubleSum

open Canon Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A band about the sheet of `φ` in which the window of width `w` of `ψ` is kept by the orbits. -/
structure WindowBand (h : N → ℝ) (φ ψ : N → ℂ) (w : ℝ) where
  /-- The set on which the turn of `ψ` is kept. -/
  core : Set N
  /-- The band. -/
  band : SideBand (sheet h φ) h (fun y => nearTurn (φ y)) (fun y => nearTurn (ψ y)) core
  isWindow : IsWindow w
  lt_radius : w < band.radius
  mem : ∀ z, 0 ≤ h z → 7 / 8 < (φ z).re → |nearTurn (φ z)| < w → z ∈ band.band
  re_left : ∀ z ∈ band.band, 0 ≤ h z → |nearTurn (φ z)| ≤ w → 3 / 4 < (φ z).re
  dichotomy : ∀ z ∈ band.band, 0 ≤ h z → |nearTurn (φ z)| ≤ w →
    (band.foot z ∈ interior core ∧ 1 / 4 < (ψ z).re ∧ 1 / 4 < (ψ (band.foot z)).re) ∨
      ((ψ z).re < cos (2 * π * w) ∧ (ψ (band.foot z)).re < cos (2 * π * w))
  transverse : ∀ p ∈ sheet h φ, p ∈ core →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (nearTurn (φ y), nearTurn (ψ y))) p) ∧
      (h p = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ)
        (fun y => ((nearTurn (φ y), nearTurn (ψ y)), h y)) p))

variable [T2Space N] [SigmaCompactSpace N] {h : N → ℝ} {φ ψ : N → ℂ}

/-- For small widths there is such a band. -/
theorem IsCrossing.exists_windowBand (hc : IsCrossing h φ ψ) :
    ∃ ε > (0 : ℝ), ∀ w ∈ Ioo 0 ε, Nonempty (WindowBand h φ ψ w) := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hF := hc.left.contMDiff_nearTurn
  have hΘ := hc.right.contMDiff_nearTurn
  have hh := hc.left.isCompactSide.contMDiff
  have hreφ : Continuous fun x => (φ x).re :=
    Complex.continuous_re.comp hc.left.contMDiff.continuous
  have hreψ : Continuous fun x => (ψ x).re :=
    Complex.continuous_re.comp hc.right.contMDiff.continuous
  set S := sheet h φ
  have hSc : IsCompact S := hc.left.isCompact_sheet
  set C := S ∩ sheet h ψ
  have hCc : IsCompact C := hSc.inter_right hc.right.isClosed_sheet
  set Ω₂ := interior {x | Surjective
    (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (nearTurn (φ y), nearTurn (ψ y))) x)}
  set Ω₃ := interior {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ)
    (fun y => ((nearTurn (φ y), nearTurn (ψ y)), h y)) x)}
  set Ω : Set N := Ω₂ ∩ ({x | h x ≠ 0} ∪ Ω₃) ∩ {x | 3 / 4 < (ψ x).re}
  have hΩ : IsOpen Ω := (isOpen_interior.inter ((isOpen_ne_fun hh.continuous
    continuous_const).union isOpen_interior)).inter (isOpen_lt continuous_const hreψ)
  have hCΩ : C ⊆ Ω := fun x hx => by
    refine ⟨⟨mem_interior_iff_mem_nhds.2
      (eventually_surjective_mfderiv (hF.prodMk_space hΘ) (hc.pair x hx)), ?_⟩, ?_⟩
    · by_cases h0 : h x = 0
      · exact Or.inr (mem_interior_iff_mem_nhds.2 (eventually_surjective_mfderiv
          ((hF.prodMk_space hΘ).prodMk_space hh) (hc.triple x hx h0)))
      · exact Or.inl h0
    · simp only [mem_ofPred_eq, hx.2.2, Complex.one_re]; norm_num
  have hΩ₂' : ∀ x ∈ Ω, Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (nearTurn (φ y), nearTurn (ψ y))) x) := fun x hx =>
    interior_subset (s := {x | Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (nearTurn (φ y), nearTurn (ψ y))) x)}) hx.1.1
  have hΩ₃' : ∀ x ∈ Ω, h x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ)
      (fun y => ((nearTurn (φ y), nearTurn (ψ y)), h y)) x) := fun x hx h0 =>
    interior_subset (s := {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ)
      (fun y => ((nearTurn (φ y), nearTurn (ψ y)), h y)) x)})
      (hx.1.2.resolve_left fun hn => hn h0)
  obtain ⟨A, hAc, hCA, hAΩ⟩ := exists_compact_between hCc hΩ hCΩ
  obtain ⟨A₀, hA₀c, hCA₀, hA₀A⟩ := exists_compact_between hCc isOpen_interior hCA
  obtain ⟨b⟩ := nonempty_sideBand hc.left.isLevelPart hΘ hAc.isClosed hA₀c.isClosed hA₀A
    (fun x _ hx => hΩ₂' x (hAΩ hx)) fun x _ hx h0 => hΩ₃' x (hAΩ hx) h0
  -- away from the crossings the second map stays away from one
  set K₀ := S \ interior A₀
  have hK₀ : IsCompact K₀ := hSc.diff isOpen_interior
  obtain ⟨m, hm, hmK⟩ : ∃ m > (0 : ℝ), ∀ p ∈ K₀, (ψ p).re ≤ 1 - 2 * m := by
    rcases K₀.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun p hp => (he.subset hp).elim⟩
    obtain ⟨y, hy, hmax⟩ := hK₀.exists_isMaxOn hne hreψ.continuousOn
    have hy1 : (ψ y).re < 1 := re_lt_one (hc.right.norm_eq_one y)
      fun e => hy.2 (hCA₀ ⟨hy.1, hy.1.1, e⟩)
    exact ⟨(1 - (ψ y).re) / 2, by linarith, fun p hp => by
      linarith [show (ψ p).re ≤ (ψ y).re from isMaxOn_iff.1 hmax p hp]⟩
  obtain ⟨ε₁, hε₁, hshort⟩ := exists_pos_forall_abs_le
    (((eventually_forall_abs_sub_lt b.isFlowOf hK₀ hreψ hm).and
      (eventually_forall_mem_flow b.isFlowOf hSc (isOpen_lt continuous_const hreφ)
        (fun x hx => show (3 / 4 : ℝ) < (φ x).re by rw [hx.2, Complex.one_re]; norm_num))).and
      (eventually_forall_mem_flow b.isFlowOf (hA₀c.inter_right hSc.isClosed)
        (isOpen_lt continuous_const hreψ) (fun x hx => show (1 / 4 : ℝ) < (ψ x).re by
          linarith [show 3 / 4 < (ψ x).re from (hAΩ (interior_subset (hA₀A hx.1))).2])))
  -- the window is inside the band
  obtain ⟨ε₂, hε₂, hband⟩ : ∃ ε > (0 : ℝ), ∀ z, 0 ≤ h z → 7 / 8 ≤ (φ z).re →
      |nearTurn (φ z)| < ε → z ∈ b.band := by
    set K : Set N := ({z | 0 ≤ h z} ∩ {z | 7 / 8 ≤ (φ z).re}) \ b.band
    have hKc : IsCompact K := (hc.left.isCompactSide.isCompact.inter_right
      (isClosed_le continuous_const hreφ)).diff b.isOpen_band
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun z h1 h2 _ => by_contra fun hn => he.subset ⟨⟨h1, h2⟩, hn⟩⟩
    obtain ⟨y, hy, hmin⟩ := hKc.exists_isMinOn hne hF.continuous.abs.continuousOn
    refine ⟨|nearTurn (φ y)|, abs_pos.2 fun h0 => hy.2 (b.subset_band ⟨hy.1.1,
      (eq_one_iff_nearTurn (hc.left.norm_eq_one y)
        (by linarith [show 7 / 8 ≤ (φ y).re from hy.1.2])).2 h0⟩), fun z h1 h2 h3 => ?_⟩
    by_contra hn
    exact absurd (isMinOn_iff.1 hmin z ⟨⟨h1, h2⟩, hn⟩) (not_le.2 h3)
  refine ⟨min (min ε₁ ε₂) (min b.radius (min (1 / 40) (m / 30))),
    lt_min (lt_min hε₁ hε₂) (lt_min b.radius_pos (lt_min (by norm_num) (by linarith))),
    fun w hw => ?_⟩
  obtain ⟨hw₁₂, hw'⟩ := lt_min_iff.1 hw.2
  obtain ⟨hwr, hw''⟩ := lt_min_iff.1 hw'
  obtain ⟨hw₁, hw₂⟩ := lt_min_iff.1 hw₁₂
  obtain ⟨hw40, hwm⟩ := lt_min_iff.1 hw''
  refine ⟨⟨A₀, b, ⟨hw.1, hw40.le⟩, hwr, fun z h1 h2 h3 => hband z h1 h2.le (h3.trans hw₂),
    fun z hz hzh hzw => ?_, fun z hz hzh hzw => ?_,
    fun p _ hp => ⟨hΩ₂' p (hAΩ (interior_subset (hA₀A hp))),
      hΩ₃' p (hAΩ (interior_subset (hA₀A hp)))⟩⟩⟩
  · obtain ⟨hp, -, he⟩ := b.foot_flow_eq hz hzh
    have := (hshort _ (hzw.trans hw₁.le)).1.2 _ hp
    rwa [he] at this
  · obtain ⟨hp, -, he⟩ := b.foot_flow_eq hz hzh
    by_cases hA : b.foot z ∈ interior A₀
    · refine Or.inl ⟨hA, ?_, ?_⟩
      · have := (hshort _ (hzw.trans hw₁.le)).2 _ ⟨interior_subset hA, hp⟩
        rwa [he] at this
      · linarith [show 3 / 4 < (ψ (b.foot z)).re from
          (hAΩ (interior_subset (hA₀A (interior_subset hA)))).2]
    · have h1 := (hshort _ (hzw.trans hw₁.le)).1.1 _ ⟨hp, hA⟩
      rw [he] at h1
      have h2 := hmK _ ⟨hp, hA⟩
      have hcos : 1 - m < cos (2 * π * w) := by
        have h3 := one_sub_sq_div_two_le_cos (x := 2 * π * w)
        have hb : 2 * π * w ≤ 1 := by
          nlinarith [mul_le_mul pi_lt_four.le hw40.le hw.1.le (by norm_num : (0 : ℝ) ≤ 4)]
        nlinarith [mul_le_mul_of_nonneg_left hb (mul_pos two_pi_pos hw.1).le, pi_lt_four, pi_pos]
      exact Or.inr ⟨by linarith [(abs_lt.1 h1).2], by linarith⟩

namespace WindowBand

variable {w : ℝ} (B : WindowBand h φ ψ w)
include B

omit [T2Space N] [SigmaCompactSpace N] in
/-- Where the real part is below the cosine of the window the collapse is one. -/
theorem collapsed_eq_one_of_lt (hn : ∀ x, ‖ψ x‖ = 1) {x : N} (hx : (ψ x).re < cos (2 * π * w)) :
    collapsed w ψ x = 1 := by
  refine collapsed_eq_one B.isWindow (hn x) fun ⟨h1, h2⟩ => hx.not_ge ?_
  exact (cos_le_re_iff (hn x) (by linarith) B.isWindow.1.le (by linarith [B.isWindow.2])).2 h2.le

omit [T2Space N] [SigmaCompactSpace N] in
/-- The collapse of the second map is constant along the orbits. -/
theorem collapsed_foot (hn : ∀ x, ‖ψ x‖ = 1) {z : N} (hz : z ∈ B.band.band) (hzh : 0 ≤ h z)
    (hzw : |nearTurn (φ z)| ≤ w) : collapsed w ψ z = collapsed w ψ (B.band.foot z) := by
  rcases B.dichotomy z hz hzh hzw with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · rw [collapsed_eq_exp B.isWindow (hn z) h2.le, collapsed_eq_exp B.isWindow (hn _) h3.le,
      show nearTurn (ψ z) = nearTurn (ψ (B.band.foot z)) from
        B.band.eq_on z hz (interior_subset h1)]
  · rw [B.collapsed_eq_one_of_lt hn h1, B.collapsed_eq_one_of_lt hn h2]

omit [T2Space N] [SigmaCompactSpace N] in
/-- Near a point of the band the collapse of the second map has an angle that is constant along
the orbits. -/
theorem exists_angle (hc : IsCrossing h φ ψ) {z : N} (hz : z ∈ B.band.band) (hzh : 0 ≤ h z)
    (hzw : |nearTurn (φ z)| ≤ w) :
    ∃ θ : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ ∧
      (∀ᶠ y in 𝓝 z, collapsed w ψ y = (Circle.exp (2 * π * θ y) : ℂ)) ∧
      mvfderiv (𝓡 3) θ z (B.band.field z) = 0 ∧
      (collapsed w ψ z ≠ 1 → B.band.foot z ∈ interior B.core ∧ 1 / 4 < (ψ z).re ∧
        θ = fun y => windowStep w (nearTurn (ψ y))) := by
  have hn := hc.right.norm_eq_one
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hre : Continuous fun x => (ψ x).re :=
    Complex.continuous_re.comp hc.right.contMDiff.continuous
  rcases B.dichotomy z hz hzh hzw with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · refine ⟨fun y => windowStep w (nearTurn (ψ y)),
      (contDiff_windowStep w).contMDiff.comp hc.right.contMDiff_nearTurn,
      (hre.continuousAt.eventually_const_lt h2).mono fun y hy =>
        collapsed_eq_exp B.isWindow (hn y) hy.le, ?_, fun _ => ⟨h1, h2, rfl⟩⟩
    have hev : (fun y => nearTurn (ψ y)) =ᶠ[𝓝 z] fun y => nearTurn (ψ (B.band.foot y)) := by
      filter_upwards [B.band.isOpen_band.mem_nhds hz,
        (B.band.contMDiff_foot hc.left.contMDiff_nearTurn).continuous.continuousAt.preimage_mem_nhds
          (isOpen_interior.mem_nhds h1)] with y hy hyA
      exact B.band.eq_on y hy (interior_subset hyA)
    have e1 : mvfderiv (𝓡 3) (fun y => nearTurn (ψ y)) z (B.band.field z) = 0 :=
      (DFunLike.congr_fun (hev.mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ))) (B.band.field z) :).trans
        (B.band.mvfderiv_comp_foot_field (g := fun y => nearTurn (ψ y))
          hc.left.contMDiff_nearTurn hz ((hc.right.contMDiff_nearTurn _).mdifferentiableAt hd))
    refine (mvfderiv_comp_real (a := windowStep w) (hasDerivAt_windowStep w _)
      ((hc.right.contMDiff_nearTurn z).mdifferentiableAt hd) _).trans ?_
    exact (congrArg (_ * ·) e1).trans (mul_zero _)
  · refine ⟨fun _ => 0, contMDiff_const, (hre.continuousAt.eventually_lt_const h1).mono
      fun y hy => ?_, ?_, fun h' => absurd (B.collapsed_eq_one_of_lt hn h1) h'⟩
    · rw [B.collapsed_eq_one_of_lt hn hy, mul_zero, Circle.exp_zero, Circle.coe_one]
    · exact DFunLike.congr_fun (mfderiv_const (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (c := (0 : ℝ)) (x := z))
        (B.band.field z)

end WindowBand

end Manifold3.DoubleSum

end
