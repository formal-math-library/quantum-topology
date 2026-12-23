import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.Band
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CutSystems
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Moves.BranchPoint
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Moves.BranchTwist
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BranchAvoidance
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandSide
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Discs at the branches of a saddle of index two

Each upper curve has an annular band in any neighbourhood of it and two discs at the two
ascending branches of its saddle, whose feet off the centres are the two sides of the band in
polar coordinates, the radius being the second coordinate of the band.

## Main results

* `HeegaardFlow.MiddleSurface.exists_branchDiscs`.
-/

noncomputable section

open Set Filter Function Real Metric
open scoped Manifold ContDiff Topology

namespace Canon

open MorseDynamics

/-- Polar coordinates in sines and cosines. -/
theorem turnPolar_eq_cos_sin (q : ℝ × ℝ) :
    turnPolar q = !₂[q.2 * cos (2 * π * q.1), q.2 * sin (2 * π * q.1)] := by
  ext l
  fin_cases l <;>
    simp [turnPolar, Complex.exp_re, Complex.exp_im]

/-- A scale from the line into the segment `(-1, 1)`, with the inverse `y / √(1 - y²)`. -/
def openScale (s : ℝ) : ℝ := s / √(1 + s ^ 2)

/-- The scale takes values in `(-1, 1)`. -/
theorem abs_openScale_lt (s : ℝ) : |openScale s| < 1 := by
  have h : 0 < √(1 + s ^ 2) := by positivity
  rw [openScale, abs_div, abs_of_pos h, div_lt_one h]
  exact lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)

/-- The scale is smooth. -/
theorem contDiff_openScale : ContDiff ℝ ∞ openScale :=
  contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun _ => by positivity)
    fun _ => by positivity

/-- The inverse of the scale. -/
theorem openScale_div_sqrt (s : ℝ) :
    openScale s / √(1 - openScale s ^ 2) = s := by
  have h : (0 : ℝ) < 1 + s ^ 2 := by positivity
  have e : 1 - openScale s ^ 2 = 1 / (1 + s ^ 2) := by
    rw [openScale, div_pow, sq_sqrt h.le]
    field_simp
    ring
  rw [e, openScale, one_div, sqrt_inv, div_inv_eq_mul, div_mul_cancel₀ _ (by positivity)]

/-- An annular band squeezed into heights less than `tan δ` by the scale. -/
theorem IsAnnularBand.comp_tan_openScale {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {e : ℝ × ℝ → M}
    (he : IsAnnularBand (𝓡 2) e) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π / 2) :
    IsAnnularBand (𝓡 2) fun p => e (p.1, tan (δ * openScale p.2)) := by
  have hmem : ∀ s, δ * openScale s ∈ Ioo (-(π / 2)) (π / 2) := fun s => by
    have h := abs_lt.1 (abs_openScale_lt s)
    constructor <;> nlinarith
  have hv : ∀ s, ContDiffAt ℝ ∞ (fun s => tan (δ * openScale s)) s := fun s =>
    ContDiffAt.comp (g := Real.tan) (f := fun s => δ * openScale s) s
      (Real.contDiffAt_tan.2 (cos_pos_of_mem_Ioo (hmem s)).ne')
      (contDiff_const.mul contDiff_openScale).contDiffAt
  let g : ℝ → ℝ := fun y => (arctan y / δ) / √(1 - (arctan y / δ) ^ 2)
  have hgv : ∀ s, g (tan (δ * openScale s)) = s := fun s => by
    simp only [g]
    rw [arctan_tan (hmem s).1 (hmem s).2, mul_div_cancel_left₀ _ hδ.ne', openScale_div_sqrt]
  have hgd : ∀ s, DifferentiableAt ℝ g (tan (δ * openScale s)) := fun s => by
    have h1 : DifferentiableAt ℝ (fun y => arctan y / δ) (tan (δ * openScale s)) :=
      (differentiable_arctan _).div_const δ
    have hpos : 0 < 1 - (arctan (tan (δ * openScale s)) / δ) ^ 2 := by
      rw [arctan_tan (hmem s).1 (hmem s).2, mul_div_cancel_left₀ _ hδ.ne', sub_pos,
        sq_lt_one_iff_abs_lt_one]
      exact abs_openScale_lt s
    exact h1.div (((differentiableAt_const 1).sub (h1.pow 2)).sqrt hpos.ne') (by positivity)
  refine he.comp_height (contDiff_iff_contDiffAt.2 hv)
    (LeftInverse.injective (g := g) hgv) fun s h0 => ?_
  have h := ((hgd s).hasDerivAt.comp s ((hv s).differentiableAt (by simp)).hasDerivAt)
  rw [show g ∘ (fun s => tan (δ * openScale s)) = id from funext hgv, h0, mul_zero] at h
  exact one_ne_zero ((hasDerivAt_id s).unique h)

namespace HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

/-- The reversed middle surface has the same feet. -/
theorem reverse_foot {x : M.carrier} (hx : x ∈ range m.collar) :
    m.reverse.foot x = m.foot x := by
  obtain ⟨⟨p, t⟩, rfl⟩ := hx
  have h : m.collar (p, t) = m.reverse.collar (p, -t) := by rw [reverse_collar, neg_neg]
  conv_lhs => rw [h]
  simp [MiddleSurface.foot]
  rfl

/-- The branches into which the upper graph splits meet a small disc across a branch only
finitely often. -/
theorem finite_highGraph_inter {φ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}
    {a : ℝ} {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hinj : InjOn (H.branchCollar φ a) (D ×ˢ univ)) :
    {v ∈ D | φ.symm (branchPoint a v) ∈ H.highGraph}.Finite := by
  classical
  choose ψ hψ r hr hsub using fun b : H.zeros 2 => H.toLinearZeroFlow.exists_chart_box b.2
  set A : Set M.carrier := range fun c : H.zeros 2 × Bool =>
    (ψ c.1).symm ((bif c.2 then r c.1 else -r c.1) • EuclideanSpace.single (2 : Fin 3) 1)
  refine ((finite_range _ : A.Finite).biUnion fun c _ => (?_ :
    {v ∈ D | ∃ t, H.flow t (φ.symm (branchPoint a v)) = c}.Subsingleton).finite).subset ?_
  · rintro v ⟨hv, t, rfl⟩ v' ⟨hv', t', e⟩
    exact (Prod.ext_iff.1 (hinj (⟨hv', mem_univ t'⟩ : (v', t') ∈ D ×ˢ univ)
      (⟨hv, mem_univ t⟩ : (v, t) ∈ D ×ˢ univ) e)).1.symm
  rintro v ⟨hv, hh⟩
  have hne : ∀ {b i}, b ∈ H.zeros i → φ.symm (branchPoint a v) ≠ b := fun {b i} hb e => by
    have h : H.branchCollar φ a (v, 1) = H.branchCollar φ a (v, 0) := by
      simp only [branchCollar, e, H.toLinearZeroFlow.flow_zero_eq hb]
    simpa using hinj ⟨hv, mem_univ _⟩ ⟨hv, mem_univ _⟩ h
  rcases hh with hh | ⟨b, hb, hlim⟩
  · exact absurd rfl (hne hh)
  obtain ⟨t, σ, hσ, ht⟩ := (hψ ⟨b, hb⟩).exists_flow_eq_axis H.isFlow H.contMDiff_field
    (d := -1) (.inr rfl) (hr _) (hsub _) (l₀ := 2)
    (fun l hl => morseSign_eq_neg_one_iff.2 (by omega)) (hne hb)
    (by simpa [comp_def] using hlim.comp tendsto_neg_atTop_atBot)
  refine mem_iUnion₂.2 ⟨_, ⟨(⟨b, hb⟩, decide (σ = 1)), rfl⟩, hv, t, ?_⟩
  rw [ht]
  rcases hσ with rfl | rfl <;> norm_num

/-- An upper curve has a band in a given neighbourhood and discs at the two branches of its
saddle whose feet are the two sides of the band. -/
theorem exists_branchDiscs {q : M.carrier} (hq : q ∈ H.zeros 2) {N : Set m.surface.carrier}
    (hN : IsOpen N) (hcN : m.reverse.comingFrom q ⊆ N) :
    ∃ β : ℝ × ℝ → m.surface.carrier, IsAnnularBand (𝓡 2) β ∧
      range (fun x => β (x, 0)) = m.reverse.comingFrom q ∧ range β ⊆ N ∧
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ D : m.BranchDisc q,
        (∀ x s, 0 < s → D.foot (turnPolar (x, s)) = β (x, σ * s)) ∧
        D.side = β '' {p | 0 < σ * p.2} := by
  obtain ⟨B⟩ := m.reverse.nonempty_saddleBands
  have hqm : q ∈ H.reverse.zeros 1 :=
    (LinearZeroFlow.reverse_zeros (H := H.toLinearZeroFlow) (by omega : 1 ≤ 3)).symm ▸ hq
  set c : H.reverse.zeros 1 := ⟨q, hqm⟩
  set φ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3)) := B.chart c
  have hc : IsLinearChart (fun x => -H.field x) q 1 φ := B.isLinearChart c
  set r := B.radius c
  have hr0 : 0 < r := B.radius_pos c
  have hrt : coordBox r ⊆ φ.target := B.box_subset c
  set η := B.thickness
  have hη0 : 0 < η := B.thickness_pos
  set ρ := r / 2 with hρ
  have hρ0 : 0 < ρ := half_pos hr0
  have ha : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → σ * ρ ≠ 0 ∧ |σ * ρ| ≤ r / 2 := by
    rintro σ (rfl | rfl) <;> exact ⟨by simp [hρ0.ne'], by simp [abs_of_pos hρ0, ← hρ]⟩
  choose R₀ hR₀ hR₀r hinj b hb hlim using fun σ hσ =>
    exists_branchCollar_injOn hc hrt (ha σ hσ).1 (ha σ hσ).2 hq
  have hev : ∀ σ (hσ : σ = 1 ∨ σ = -1), ∀ᶠ R in 𝓝[>] (0 : ℝ), R < R₀ σ hσ ∧
      (∀ v, ‖v‖ ≤ R → v ≠ 0 → φ.symm (branchPoint (σ * ρ) v) ∉ H.highGraph) ∧
      ∀ v, ‖v‖ ≤ R → ∀ u ∈ Icc (0 : ℝ) 1, H.branchCollar φ (σ * ρ) (v, u) ∈ m.upperHalf := by
    intro σ hσ
    have hfin := (finite_highGraph_inter (hinj σ hσ)).sdiff (t := {0})
    have h1 : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), v ≠ 0 → ‖v‖ ≤ R₀ σ hσ →
        φ.symm (branchPoint (σ * ρ) v) ∉ H.highGraph := by
      filter_upwards [hfin.isClosed.isOpen_compl.mem_nhds (by simp)] with v hv hv0 hvR hh
      exact hv ⟨⟨mem_closedBall_zero_iff.2 hvR, hh⟩, hv0⟩
    have h2 : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ∀ u ∈ Icc (0 : ℝ) 1,
        H.branchCollar φ (σ * ρ) (v, u) ∈ m.upperHalf := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun u _ => ?_
      refine (isLocalDiffeomorphAt_branchCollar hc hrt (ha σ hσ).1 (ha σ hσ).2
        (z := (0, u)) (by simp [hρ0, ← hρ])).contMDiffAt.continuousAt.preimage_mem_nhds
        (m.isTame.isOpen_upperHalf.mem_nhds (.inl (.inr ⟨q, hq, ?_⟩)))
      simpa [branchCollar, comp_def, ← H.isFlow.map_add] using
        (exists_sink hc hrt (ha σ hσ).1 (ha σ hσ).2
        hq).1.comp (tendsto_atBot_add_const_right atBot u tendsto_id)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (h1.and h2)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hε (hR₀ σ hσ)))] with R
      (hR : R < min ε (R₀ σ hσ))
    refine ⟨hR.trans_le (min_le_right _ _), fun v hv h0 => ?_, fun v hv => ?_⟩
    · exact (hball (mem_ball_zero_iff.2 (hv.trans_lt (hR.trans_le (min_le_left _ _))))).1 h0
        (hv.trans (hR.trans_le (min_le_right _ _)).le)
    · exact (hball (mem_ball_zero_iff.2 (hv.trans_lt (hR.trans_le (min_le_left _ _))))).2
  have hband : ∀ᶠ R in 𝓝[>] (0 : ℝ), R / η < π / 2 ∧
      ∀ x, ∀ y, |y| ≤ R / η → B.band c (x, tan y) ∈ N := by
    have hcore : range (fun x => B.band c (x, 0)) = m.reverse.comingFrom q := B.range_core c
    have h1 : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1, B.band c (x, tan y) ∈ N := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun x _ => ?_
      have hct : ContinuousAt (fun z : ℝ × ℝ => B.band c (z.2, tan z.1)) (0, x) :=
        (B.isAnnularBand c).contMDiff.continuous.continuousAt.comp
          (continuousAt_snd.prodMk ((Real.continuousAt_tan.2 (by simp)).comp continuousAt_fst))
      refine hct.preimage_mem_nhds (hN.mem_nhds (hcN ?_))
      rw [← hcore, tan_zero]
      exact ⟨x, rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h1
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds
      (mul_pos hη0 (lt_min hε (div_pos pi_pos two_pos))))] with R (hR : R < η * min ε (π / 2))
    have hR' : R / η < min ε (π / 2) := (div_lt_iff₀ hη0).2 (by linarith)
    refine ⟨hR'.trans_le (min_le_right _ _), fun x y hy => ?_⟩
    have hyb : y ∈ ball (0 : ℝ) ε := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      exact hy.trans_lt (hR'.trans_le (min_le_left _ _))
    have h := (hball hyb : ∀ x ∈ Icc (0 : ℝ) 1, B.band c (x, tan y) ∈ N) (Int.fract x)
      ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    have hp : Periodic (fun z => B.band c (z, tan y)) 1 := fun z =>
      (B.isAnnularBand c).periodic z _
    rw [show B.band c (x, tan y) = B.band c (Int.fract x, tan y) from ?_]
    · exact h
    rw [← Int.self_sub_floor, ← mul_one (⌊x⌋ : ℝ)]
    exact (hp.sub_int_mul_eq ⌊x⌋).symm
  obtain ⟨R, hR₁, hR₂, hRb, hR⟩ :=
    ((hev 1 (.inl rfl)).and ((hev (-1) (.inr rfl)).and (hband.and self_mem_nhdsWithin))).exists
  have hRr : R < ρ := hR₁.1.trans (hR₀r 1 (.inl rfl))
  set β : ℝ × ℝ → m.surface.carrier := fun p => B.band c (p.1, tan (R / η * openScale p.2))
  have hsmall : ∀ s, |R / η * openScale s| ≤ R / η := fun s => by
    rw [abs_mul, abs_of_pos (div_pos hR hη0)]
    exact mul_le_of_le_one_right (div_pos hR hη0).le (abs_openScale_lt s).le
  have hβN : range β ⊆ N := range_subset_iff.2 fun p => hRb.2 p.1 _ (hsmall p.2)
  refine ⟨β, (B.isAnnularBand c).comp_tan_openScale (div_pos hR hη0) hRb.1, ?_, hβN, fun σ hσ => ?_⟩
  · rw [← B.range_core c]
    refine congrArg range (funext fun x => ?_)
    simp [β, openScale]
    rfl
  obtain ⟨hRσ, hout, hup⟩ : R < R₀ σ hσ ∧
      (∀ v, ‖v‖ ≤ R → v ≠ 0 → φ.symm (branchPoint (σ * ρ) v) ∉ H.highGraph) ∧
      ∀ v, ‖v‖ ≤ R → ∀ u ∈ Icc (0 : ℝ) 1, H.branchCollar φ (σ * ρ) (v, u) ∈ m.upperHalf := by
    rcases hσ with rfl | rfl
    exacts [hR₁, hR₂]
  -- the plane squashed into the disc of radius `R`
  set ι : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w => R • OpenPartialHomeomorph.univUnitBall w
  have hι : ∀ w, ‖ι w‖ < R := fun w => by
    have h := mem_ball_zero_iff.1 ((OpenPartialHomeomorph.univUnitBall
      (E := EuclideanSpace ℝ (Fin 2))).map_source (x := w) (mem_univ _))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    exact mul_lt_of_lt_one_right hR h
  have hιinj : Injective ι := fun w w' h =>
    OpenPartialHomeomorph.univUnitBall.injOn (mem_univ w) (mem_univ w')
      (smul_right_injective _ hR.ne' h)
  let T : PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) ∞ :=
    { toFun := ι
      invFun := fun v => OpenPartialHomeomorph.univUnitBall.symm (R⁻¹ • v)
      source := univ
      target := ball 0 R
      map_source' := fun w _ => mem_ball_zero_iff.2 (hι w)
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun w _ => by
        simp only [ι]
        rw [inv_smul_smul₀ hR.ne']
        exact OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ w)
      right_inv' := fun v hv => by
        simp only [ι]
        rw [OpenPartialHomeomorph.univUnitBall.right_inv ?_, smul_inv_smul₀ hR.ne']
        rw [mem_ball_zero_iff] at hv
        show R⁻¹ • v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1
        rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR,
          inv_mul_lt_one₀ hR]
        exact hv
      open_source := isOpen_univ
      open_target := isOpen_ball
      contMDiffOn_toFun :=
        ((contDiff_const_smul R).comp
          OpenPartialHomeomorph.contDiff_univUnitBall).contMDiff.contMDiffOn
      contMDiffOn_invFun := by
        refine (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.comp
          (contDiff_const_smul R⁻¹).contDiffOn fun v hv => ?_).contMDiffOn
        rw [mem_ball_zero_iff] at hv ⊢
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR, inv_mul_lt_one₀ hR]
        exact hv }
  have hball : ∀ w, ι w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R₀ σ hσ) := fun w =>
    mem_closedBall_zero_iff.2 ((hι w).trans hRσ).le
  have hι0 : ι 0 = 0 := by simp [ι]
  set C : EuclideanSpace ℝ (Fin 2) × ℝ → M.carrier :=
    fun z => H.branchCollar φ (σ * ρ) (ι z.1, z.2)
  have hCflow : ∀ w s t, H.flow t (C (w, s)) = C (w, t + s) := fun w s t =>
    (H.isFlow.map_add t s _).symm
  have hrange : ∀ w, w ≠ 0 → ∀ t, C (w, t) ∈ range m.collar := fun w hw t => by
    set x := φ.symm (branchPoint (σ * ρ) (ι w))
    have hlimx : Tendsto (fun t => H.flow t x) atTop (𝓝 (b σ hσ)) := hlim σ hσ _ (hball w)
    refine m.flow_mem_range (m.mem_range_iff.2 ⟨?_, ?_⟩) t
    · rintro (h | ⟨a, ha', h⟩)
      · refine LinearZeroFlow.notMem_zeros_of_le_one zero_le_one (show 2 ≤ 3 by omega) h ?_
        have e := tendsto_nhds_unique hlimx (LinearZeroFlow.tendsto_atTop_self h)
        exact (congrArg (· ∈ H.zeros 3) e).mp (hb σ hσ)
      · exact LinearZeroFlow.notMem_zeros_of_le_one le_rfl (show 2 ≤ 3 by omega) ha'
          (tendsto_nhds_unique hlimx h ▸ hb σ hσ)
    · exact hout _ (hι w).le fun h => hw (hιinj (h.trans hι0.symm))
  let D : m.BranchDisc q :=
    { param := C
      isLocalDiffeomorph := fun z =>
        (IsLocalDiffeomorphAt.prodMap (f := ι) (x := z.1) ⟨T, mem_univ z.1, fun _ _ => rfl⟩
          ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph z.2)).comp (K := 𝓡 3)
          (P := M.carrier) (isLocalDiffeomorphAt_branchCollar hc hrt (ha σ hσ).1 (ha σ hσ).2
            (z := (ι z.1, z.2)) ((hι z.1).trans hRr))
      injective := fun z z' h => by
        have h' := hinj σ hσ (⟨hball z.1, mem_univ z.2⟩ :
            (ι z.1, z.2) ∈ closedBall 0 (R₀ σ hσ) ×ˢ univ)
          (⟨hball z'.1, mem_univ z'.2⟩ : (ι z'.1, z'.2) ∈ closedBall 0 (R₀ σ hσ) ×ˢ univ) h
        exact Prod.ext (hιinj (Prod.ext_iff.1 h').1) (Prod.ext_iff.1 h').2
      flow_param := hCflow
      mem_zeros := hq
      tendsto_centre := by
        simpa only [C, hι0] using (exists_sink hc hrt (ha σ hσ).1 (ha σ hσ).2 hq).1
      mem_range := hrange
      mem_upperHalf := fun w u hu => hup _ (hι w).le u hu }
  have hfoot : ∀ x s, 0 < s → D.foot (turnPolar (x, s)) = β (x, σ * s) := fun x s hs => by
    set y₀ := R * openScale s
    have hy₀ : 0 < y₀ := mul_pos hR (div_pos hs (by positivity))
    have hy₀R : y₀ ≤ ρ := ((mul_le_of_le_one_right hR.le
      ((le_abs_self _).trans (abs_openScale_lt s).le))).trans hRr.le
    have hιw : ι (turnPolar (x, s)) = turnPolar (x, y₀) := by
      simp only [ι, y₀, OpenPartialHomeomorph.univUnitBall_apply, norm_turnPolar, sq_abs]
      ext l
      fin_cases l <;>
      · simp [turnPolar_eq_cos_sin, openScale]
        ring
    have hσs : openScale (σ * s) = σ * openScale s := by
      rcases hσ with rfl | rfl <;> simp [openScale, neg_div]
    set Y := saddleTube r η (x, tan (R / η * openScale (σ * s))) with hY
    have hY0 : Y 0 = σ * y₀ := by
      have h := abs_le.1 (hsmall (σ * s))
      simp only [Y, saddleTube, Matrix.cons_val_zero]
      rw [arctan_tan (by linarith [hRb.1]) (by linarith [hRb.1]), hσs]
      field_simp [y₀]
      simp [y₀]
      ring
    set t := log (y₀ / ρ)
    have het : exp t = y₀ / ρ := exp_log (div_pos hy₀ hρ0)
    have hYQ : linFlow 1 t Y = branchPoint (σ * ρ) (turnPolar (x, y₀)) := by
      ext l
      fin_cases l
      · simp [branchPoint, morseSign, hY0, exp_neg, het]
        field_simp
      all_goals
        simp [branchPoint, morseSign, Y, saddleTube, het, turnPolar_eq_cos_sin, ← hρ]
        field_simp
    have hmemY : Y ∈ coordBox r :=
      saddleTube_mem_coordBox hη0.le (B.two_mul_thickness_le c) _
    have hmemQ : linFlow 1 t Y ∈ coordBox r := hYQ ▸
      branchPoint_mem_coordBox (ha σ hσ).2 (by
        rw [norm_turnPolar, abs_of_pos hy₀]
        exact hy₀R)
    have hfl : H.flow (-t) (φ.symm Y) = φ.symm (branchPoint (σ * ρ) (turnPolar (x, y₀))) :=
      hYQ ▸ hc.flow_symm H.isFlow.reverse H.contMDiff_field.neg_section hrt hmemY hmemQ
    have hYr : φ.symm Y ∈ range m.collar := by
      have h : φ.symm Y ∈ range m.reverse.collar := (B.tube_mem c (x, _)).2
      rw [m.reverse.range_eq, show H.reverse.lowGraph = _ from H.toLinearZeroFlow.lowGraph_reverse,
        show H.reverse.highGraph = _ from H.toLinearZeroFlow.highGraph_reverse,
        union_comm, ← m.range_eq] at h
      exact h
    have e : D.param (turnPolar (x, s), 0) = H.flow (-t) (φ.symm Y) := by
      show H.flow 0 (φ.symm (branchPoint (σ * ρ) (ι (turnPolar (x, s))))) = _
      rw [H.isFlow.map_zero, hιw, hfl]
    rw [BranchDisc.foot, e, m.foot_flow hYr, ← m.reverse_foot hYr]
    rfl
  refine ⟨D, hfoot, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    set x := (Complex.orthonormalBasisOneI.repr.symm w).arg / (2 * π)
    have hs : 0 < ‖w‖ := norm_pos_iff.2 hw
    refine ⟨(x, σ * ‖w‖), ?_, by rw [← hfoot x _ hs, turnPolar_arg]⟩
    change 0 < σ * (σ * ‖w‖)
    rcases hσ with rfl | rfl <;> simpa
  · rintro _ ⟨⟨x, s⟩, hs, rfl⟩
    refine ⟨turnPolar (x, σ * s), fun h => ?_, ?_⟩
    · have h' := norm_turnPolar (x, σ * s)
      rw [h, norm_zero, eq_comm, abs_eq_zero] at h'
      exact (ne_of_gt (show 0 < σ * s from hs)) h'
    · rw [hfoot x _ hs, ← mul_assoc]
      rcases hσ with rfl | rfl <;> simp

end HeegaardFlow.MiddleSurface

end Canon
