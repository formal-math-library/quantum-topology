/-
Plumbed curves along a path with motions given by two lifts of the sewing parameter.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.FieldLift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.PathBounds
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.Speeds
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommField
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Family

/-!
# Motions of plumbed curves from lifts

Along a path of adapted curves with fixed points two lifts describe the plumbed curves: one of
the zero field, starting at a motion of the path, and one of `t d/dt`, starting at a field with
`ξ d/dξ` at the first branch.  Where `s = σ r` and `t = τ r`, the sums of the two with the
factors `σ'` and `τ' / τ` are a motion of the plumbed curves.

## Main results

* `FarTopology.ConformalBlocks.exists_plumbedMotions`.
-/

noncomputable section

open BordismB CFT Metric Set Filter
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

variable {S S' : MarkedSurface} {m : ℕ} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

namespace PointedCurve

/-- A smooth family of functions is differentiable in time. -/
theorem differentiableAt_time {z : ℝ → S.surface.carrier → ℂ} {s : ℝ} {y : S.surface.carrier}
    {U : Set (ℝ × S.surface.carrier)} (hU : U ∈ 𝓝 (s, y))
    (hz : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × S.surface.carrier => z q.1 q.2) U) :
    DifferentiableAt ℝ (fun τ => z τ y) s := by
  have h := (hz.contMDiffAt hU).comp s (f := fun τ : ℝ => (τ, y))
    (contMDiffAt_id.prodMk contMDiffAt_const)
  exact (contMDiffAt_iff_contDiffAt.1 h).differentiableAt (by simp)

/-- A coordinate family along a changed time. -/
theorem IsCoordinateFamilyAt.comp_time {c : ℝ → PointedCurve S m}
    {z : ℝ → S.surface.carrier → ℂ} {σ : ℝ → ℝ} {r : ℝ} {x : S.surface.carrier}
    (h : IsCoordinateFamilyAt c z (σ r) x) (hσ : ContDiff ℝ ∞ σ) :
    IsCoordinateFamilyAt (fun u => c (σ u)) (fun u => z (σ u)) r x := by
  obtain ⟨U, hU, hs, hh, hb⟩ := h
  exact ⟨_, ((hσ.continuous.comp continuous_fst).prodMk
    continuous_snd).continuousAt.preimage_mem_nhds hU,
    hs.comp (((hσ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn)
      fun _ ha => ha, fun u y hy => hh (σ u) y hy, hb⟩

/-- The speed along a changed time and a combination of fields. -/
theorem flowSpeed_comp_time_add {z : ℝ → S.surface.carrier → ℂ} {σ : ℝ → ℝ} {r b : ℝ}
    {y : S.surface.carrier} (hσ : DifferentiableAt ℝ σ r)
    (hz : DifferentiableAt ℝ (fun τ => z τ y) (σ r))
    (V W : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y) :
    flowSpeed (fun u => z (σ u)) r (fun y => deriv σ r • V y + b • W y) y =
      ((deriv σ r : ℝ) : ℂ) * flowSpeed z (σ r) V y +
        (b : ℂ) * coordinateDifferential (z (σ r)) y (W y) := by
  show deriv (fun u => z (σ u) y) r +
      coordinateDifferential (z (σ r)) y (deriv σ r • V y + b • W y) =
    ((deriv σ r : ℝ) : ℂ) *
      (deriv (fun τ => z τ y) (σ r) + coordinateDifferential (z (σ r)) y (V y)) + _
  rw [show (fun u => z (σ u) y) = (fun τ => z τ y) ∘ σ from rfl, deriv.scomp r hz hσ, map_add,
    map_smul, map_smul, Complex.real_smul, Complex.real_smul, Complex.real_smul]
  ring

end PointedCurve

/-- **Plumbed curves and their motions from two lifts.** -/
theorem exists_plumbedMotions (G : S.Glueing p q g S') {c : ℝ → PointedCurve S m}
    (hc : PointedCurve.IsSmoothPath c) (ha : ∀ s, (c s).IsAdapted g)
    (hp : ∀ s x, ∃ k, (c s).point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x)
    (s₀ : ℝ) {ρ : ℝ} {n : ℕ} {M R : ℝ} (hM : 0 ≤ M) (hR : 1 ≤ R) (hρ1 : R⁻¹ ≤ ρ) (hρ2 : ρ ≤ R)
    (hdata : ∀ᶠ s in 𝓝 s₀, IsDiscRadius (c s).insertion ρ ∧
      ∃ (v : PointIndex S m → LaurentSeries ℂ) (Vv V₀ : ∀ y, TangentSpace (𝓡 2) y)
        (ℓ₀ : PointIndex S m → LaurentSeries ℂ) (E : Bool → ℕ → markedFunctions (c s).insertion),
        PointedCurve.IsMotion (fun _ => c s) 0 Vv v ∧
        (∀ e ∈ (c s).insertion.expansions, ∀ t, ∃ V,
          PointedCurve.IsMotion (fun _ => c s) t V (e * v)) ∧
        IsFieldKernels (c s) p q v ρ n M R E ∧
        PointedCurve.IsMotion c s V₀ ℓ₀ ∧
        (∀ b, ∀ j < (1 : ℤ), (ℓ₀ (Sum.inl (cond b q p))).coeff j = 0) ∧
        (∀ i, i ≠ Sum.inl p → i ≠ Sum.inl q → ∀ j < -(n : ℤ), (ℓ₀ i).coeff j = 0) ∧
        ∀ i (j : ℤ), ‖(ℓ₀ i).coeff j‖ ≤ M * R ^ j.natAbs) :
    ∃ (n' : ℕ) (M' R' : ℝ), 0 ≤ M' ∧ 1 ≤ R' ∧ ∀ δ₁ > (0 : ℝ),
      ∃ (δ ε t₀ : ℝ) (c' : ℝ → ℝ → PointedCurve S' m)
        (L : ℝ → Bool → ℕ → PointIndex S m → LaurentSeries ℂ),
        δ ∈ Ioc 0 δ₁ ∧ 0 < ε ∧ 0 < t₀ ∧ t₀ < δ ^ 2 ∧ t₀ * R' < 1 ∧
        (∀ s ∈ Ioo (s₀ - ε) (s₀ + ε),
          (∀ b, IsSewingLift p q (cond b 1 0) (L s b) n' M' R') ∧
          (∃ V, PointedCurve.IsMotion c s V (L s false 0)) ∧
          (∀ b k, (b = true ∨ 1 ≤ k) → ∃ t V,
            PointedCurve.IsMotion (fun _ => c s) t V (L s b k)) ∧
          ∀ t ∈ Ioo 0 t₀, PointedCurve.IsPlumbed G (c s) t (c' s t) ∧
            ∃ w, IsBandCurve G (c s) t δ w (c' s t)) ∧
        ∀ σ τ : ℝ → ℝ, ContDiff ℝ ∞ σ → ContDiff ℝ ∞ τ →
          (∀ r, σ r ∈ Ioo (s₀ - ε) (s₀ + ε) ∧ τ r ∈ Ioo 0 t₀) →
          PointedCurve.IsSmoothPath (fun r => c' (σ r) (τ r)) ∧
          ∀ r, ∃ V, PointedCurve.IsMotion (fun u => c' (σ u) (τ u)) r V fun i =>
            ((deriv σ r : ℝ) : ℂ) • liftSum (L (σ r) false) n' (τ r : ℂ) (glueingPointIndex G i) +
              ((deriv τ r / τ r : ℝ) : ℂ) •
                liftSum (L (σ r) true) n' (τ r : ℂ) (glueingPointIndex G i) := by
  classical
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  set M₁ := M + 2 * (M * R) * M
  have hMM : M ≤ M₁ := le_add_of_nonneg_right (by positivity)
  have hM₁ : 0 ≤ M₁ := hM.trans hMM
  obtain ⟨R₁, hR₁, hlifts⟩ := exists_fieldLift n hM₁ hR
  set R₂ := max R R₁
  have hR₂ : 1 ≤ R₂ := hR.trans (le_max_left _ _)
  obtain ⟨R₃, hR₃, hspeeds⟩ := exists_speeds_of_lift n hM₁ hR₂
  refine ⟨n, M₁, R₂, hM₁, hR₂, fun δ₁ hδ₁ => ?_⟩
  -- the two lifts at the times with data
  let Data : ℝ → (Bool → ℕ → PointIndex S m → LaurentSeries ℂ) → Prop := fun s L =>
    IsDiscRadius (c s).insertion ρ ∧ (∀ b, IsSewingLift p q (cond b 1 0) (L b) n M₁ R₂) ∧
      ∃ (Vv Vs Vt : ∀ y, TangentSpace (𝓡 2) y) (v : PointIndex S m → LaurentSeries ℂ)
        (f : Bool → ℕ → markedFunctions (c s).insertion),
        PointedCurve.IsMotion (fun _ => c s) 0 Vv v ∧
        PointedCurve.IsMotion c s Vs (L false 0) ∧
        PointedCurve.IsMotion (fun _ => c s) s Vt (L true 0) ∧
        (∀ b k, 1 ≤ k → L b k = expansionHom (c s).insertion (f b k) * v ∧
          ∀ y ∈ discExterior (c s).insertion ρ, ‖(f b k).1 y‖ ≤ M₁ * R₂ ^ k) ∧
        ∀ b k, (b = true ∨ 1 ≤ k) → ∃ t V, PointedCurve.IsMotion (fun _ => c s) t V (L b k)
  have hgood : ∀ᶠ s in 𝓝 s₀, ∃ L, Data s L := by
    filter_upwards [hdata] with s ⟨hρs, v, Vv, V₀, ℓ₀, E, hVv, hmul, hE, hV₀, hℓ, hpole, hgrow⟩
    let e₁ := expansionHom (c s).insertion (E false 0) * v
    have hmem : ∀ F : markedFunctions (c s).insertion,
        expansionHom (c s).insertion F ∈ (c s).insertion.expansions := fun F =>
      (mem_expansions_iff_expansionHom _).2 ⟨F, rfl⟩
    have hex : ∀ b, ∀ j ≤ (1 : ℤ), (e₁ (Sum.inl (cond b q p))).coeff j =
        if b = false ∧ j = 1 - ((0 : ℕ) : ℤ) then 1 else 0 := fun b j hj =>
      hE.exact_part b false 0 j hj
    set α := (ℓ₀ (Sum.inl p)).coeff 1 + (ℓ₀ (Sum.inl q)).coeff 1
    let start : Bool → PointIndex S m → LaurentSeries ℂ := fun b =>
      cond b e₁ (ℓ₀ + expansionHom (c s).insertion ((-α) • E false 0) * v)
    have hco : ∀ i (j : ℤ), (start false i).coeff j = (ℓ₀ i).coeff j - α * (e₁ i).coeff j :=
      fun i j => by
        simp [start, e₁, map_smul, Connection.series_smul_mul]
        ring
    have hstart1 : ∀ b' b, ∀ j < (1 : ℤ), (start b (Sum.inl (cond b' q p))).coeff j = 0 := by
      intro b' b j hj
      have h0 : (e₁ (Sum.inl (cond b' q p))).coeff j = 0 := by
        rw [hex b' j hj.le, if_neg fun h => hj.ne (by simpa using h.2)]
      cases b
      · rw [hco, hℓ b' j hj, h0]
        ring
      · exact h0
    have he₁ : ∀ i (j : ℤ), ‖(e₁ i).coeff j‖ ≤ M * R ^ j.natAbs := fun i j =>
      (hE.growth false 0 i j).trans_eq (by rw [zero_add])
    have hα : ‖α‖ ≤ 2 * (M * R) := by
      refine (norm_add_le _ _).trans ?_
      have h1 := hgrow (Sum.inl p) 1
      have h2 := hgrow (Sum.inl q) 1
      simp only [Int.natAbs_one, pow_one] at h1 h2
      linarith
    have hgrow' : ∀ b i (j : ℤ), ‖(start b i).coeff j‖ ≤ M₁ * R ^ j.natAbs := by
      intro b i j
      cases b
      · rw [hco]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, show M₁ * R ^ j.natAbs =
          M * R ^ j.natAbs + 2 * (M * R) * (M * R ^ j.natAbs) by simp only [M₁]; ring]
        exact add_le_add (hgrow i j)
          (mul_le_mul hα (he₁ i j) (norm_nonneg _) (by positivity))
      · exact (he₁ i j).trans (mul_le_mul_of_nonneg_right hMM (by positivity))
    have hpole' : ∀ b i, i ≠ Sum.inl p → i ≠ Sum.inl q → ∀ j < -(n : ℤ),
        (start b i).coeff j = 0 := by
      intro b i hip hiq j hj
      cases b
      · rw [hco, hpole i hip hiq j hj, hE.poles false 0 i hip hiq j hj]
        ring
      · exact hE.poles false 0 i hip hiq j hj
    have hE₁ := hE.mono le_rfl hMM hM₁ hR0 le_rfl
    choose f hlift hbound using fun b => hlifts (c s) (start b) hE₁ (fun b' => hstart1 b' b)
      (hpole' b) (hgrow' b)
    obtain ⟨W, hW⟩ := hmul _ (hmem ((-α) • E false 0)) 0
    obtain ⟨Vt, hVt⟩ := hmul _ (hmem (E false 0)) s
    refine ⟨fun b k => if k = 0 then start b else expansionHom (c s).insertion (f b k) * v, hρs,
      fun b => ?_, Vv, fun y => V₀ y + W y, Vt, v, f, hVv, ?_, ?_, fun b k hk => ?_,
      fun b k hbk => ?_⟩
    · have h := (hlift b).mono le_rfl (le_max_right R R₁)
      have hr : (start b (Sum.inl p)).coeff 1 + (start b (Sum.inl q)).coeff 1 = cond b 1 0 := by
        have hp1 : (e₁ (Sum.inl p)).coeff 1 = 1 := (hex false 1 le_rfl).trans (by simp)
        have hq1 : (e₁ (Sum.inl q)).coeff 1 = 0 := (hex true 1 le_rfl).trans (by simp)
        cases b
        · simp only [hco, hp1, hq1, cond_false, α]
          ring
        · simp [start, hp1, hq1]
      rwa [hr] at h
    · exact hV₀.add_const hW
    · exact hVt
    · exact ⟨if_neg (by omega), fun y hy => ((hbound b).1 k y hy).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans hR₁) (le_max_right _ _) _) hM₁)⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · obtain rfl : b = true := hbk.resolve_right (by omega)
        exact ⟨s, Vt, hVt⟩
      · obtain ⟨V, hV⟩ := hmul _ (hmem (f b k)) 0
        exact ⟨0, V, by simpa only [if_neg hk.ne'] using hV⟩
  -- the radius and the box
  obtain ⟨d, hd, hrad⟩ := hc.exists_coordinate_radius s₀
  obtain ⟨δ₀, hδ₀, hplumb⟩ := PointedCurve.exists_plumbedPath G hc ha hp s₀
  have hρ0 : 0 < ρ := (inv_pos.2 (zero_lt_one.trans_le hR)).trans_le hρ1
  set δ := min (min δ₀ δ₁) (min ρ d)
  have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ₁) (lt_min hρ0 hd)
  obtain ⟨ε₁, t₁, c', hε₁, ht₁, hcur, hpath⟩ :=
    hplumb δ ⟨hδ, (min_le_left _ _).trans (min_le_left _ _)⟩
  obtain ⟨ε₂, hε₂, hnear⟩ := Metric.eventually_nhds_iff.1 (hgood.and hrad)
  set ε := min ε₁ ε₂
  have hR₃0 : 0 < R₃ := (zero_lt_one.trans_le hR₂).trans_le hR₃
  set t₀ := min (min t₁ (δ ^ 2 / R₃)) (min (δ ^ 2 / 2) (1 / (2 * R₂)))
  have ht₀ : 0 < t₀ := lt_min (lt_min ht₁ (by positivity)) (lt_min (by positivity)
    (by positivity))
  have hbox : ∀ s ∈ Ioo (s₀ - ε) (s₀ + ε), (∃ L, Data s L) ∧ ∀ i, ∀ w ∈ ball (0 : ℂ) δ,
      PointedCurve.IsCoordinateFamilyAt c (fun u => (c u).coord i) s ((c s).coordInv i w) := by
    intro s hs
    have hs' : dist s s₀ < ε₂ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2, min_le_right ε₁ ε₂]
    exact ⟨(hnear hs').1, fun i w hw =>
      (hnear hs').2 i w (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hw)⟩
  choose! L hL using fun s hs => (hbox s hs).1
  refine ⟨δ, ε, t₀, c', L, ⟨hδ, (min_le_left _ _).trans (min_le_right _ _)⟩, lt_min hε₁ hε₂, ht₀,
    ?_, ?_, fun s hs => ?_, fun σ τ hσ hτ hr => ?_⟩
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self (by positivity))
  · have h : t₀ * R₂ ≤ 1 / (2 * R₂) * R₂ := mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) (zero_le_one.trans hR₂)
    refine h.trans_lt ?_
    rw [one_div, mul_inv, mul_assoc, inv_mul_cancel₀ (zero_lt_one.trans_le hR₂).ne']
    norm_num
  · obtain ⟨-, hl, Vv, Vs, Vt, v, f, -, hVs, -, -, hmot⟩ := hL s hs
    exact ⟨hl, ⟨Vs, hVs⟩, hmot, fun t ht => hcur s
      ⟨by linarith [hs.1, min_le_left ε₁ ε₂], by linarith [hs.2, min_le_left ε₁ ε₂]⟩ t
      ⟨ht.1, ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩⟩
  have hr₁ : ∀ u, σ u ∈ Ioo (s₀ - ε₁) (s₀ + ε₁) ∧ τ u ∈ Ioo 0 t₁ := fun u =>
    ⟨⟨by linarith [(hr u).1.1, min_le_left ε₁ ε₂], by linarith [(hr u).1.2, min_le_left ε₁ ε₂]⟩,
      (hr u).2.1, (hr u).2.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  obtain ⟨hsmooth, hmotion⟩ := hpath σ τ hσ hτ hr₁
  refine ⟨hsmooth, fun r => ?_⟩
  obtain ⟨hfam, ht⟩ := hr r
  have hfams := (hbox _ hfam).2
  obtain ⟨hρs, hl, Vv, Vs, Vt, v, f, hVv, hVs, hVt, hf, -⟩ := hL _ hfam
  set s := σ r
  set t := τ r
  have ht0 : 0 < t := ht.1
  have hδρ : δ ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have htR : t * R₃ < δ ^ 2 := (lt_div_iff₀ hR₃0).1
    (ht.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hρR : R₂⁻¹ ≤ ρ := (inv_anti₀ (zero_lt_one.trans_le hR) (le_max_left _ _)).trans hρ1
  have hcoord : ∀ i, (c s).complexStructure.IsHolomorphicOn ((c s).coord i)
      ((c s).coordDomain i) := fun i y hy =>
    ((contMDiffOn_of_mem_maximalAtlas ((c s).insertion.2 i).1).mdifferentiableOn (by simp) _
      hy).mdifferentiableAt (((c s).insertion.coord i).open_source.mem_nhds hy)
  obtain ⟨VF, φF, hoffF, hexpF, hdF, hpF, hqF⟩ := hspeeds c s hρs hρR
    (hρ2.trans (le_max_left _ _)) (hl false) hVs hVv (hf false) δ t ht0 hδ hδρ htR
    fun b w hw => hfams _ w hw
  obtain ⟨VT, φT, hoffT, hexpT, hdT, hpT, hqT⟩ := hspeeds (fun _ => c s) s hρs hρR
    (hρ2.trans (le_max_left _ _)) (hl true) hVt hVv (hf true) δ t ht0 hδ hδρ htR fun b w hw =>
      PointedCurve.isCoordinateFamilyAt_const (c s)
        ((c s).insertion.coord (Sum.inl (cond b q p))).open_source
        ((c s).contMDiffOn_coord _) (hcoord _)
        (((c s).insertion.coord _).map_target (hρs.subset_target _
          (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hw))))
        (bijective_coordinateDifferential_of_preservesAt ((c s).preservesAt_coord
          (((c s).insertion.coord _).map_target (hρs.subset_target _
            (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hw)))))) s
  set a := deriv σ r
  set b := deriv τ r / t
  have hσd : DifferentiableAt ℝ σ r := (hσ.differentiable (by simp)).differentiableAt
  have hbranch : ∀ i, ∀ w ∈ ball (0 : ℂ) δ,
      PointedCurve.flowSpeed (fun u => (c (σ u)).coord i) r (fun y => a • VF y + b • VT y)
          ((c s).coordInv i w) =
        (a : ℂ) * PointedCurve.flowSpeed (fun u => (c u).coord i) s VF ((c s).coordInv i w) +
          (b : ℂ) * PointedCurve.flowSpeed (fun _ => (c s).coord i) s VT
            ((c s).coordInv i w) := by
    intro i w hw
    obtain ⟨U, hU, hzs, -, -⟩ := hfams i w hw
    rw [PointedCurve.flowSpeed_fun_const]
    exact PointedCurve.flowSpeed_comp_time_add (z := fun u => (c u).coord i) hσd
      (PointedCurve.differentiableAt_time hU hzs) VF VT
  refine hmotion r (fun y => a • VF y + b • VT y)
    (fun i => (a : ℂ) • liftSum (L s false) n (t : ℂ) i +
      (b : ℂ) • liftSum (L s true) n (t : ℂ) i)
    (fun w => (a : ℂ) * φF w + (b : ℂ) * φT w) (fun x hx => ?_) (fun i hip hiq => ?_)
    ((hdF.const_mul _).add (hdT.const_mul _)) (fun w hw => ?_) fun w hw => ?_
  · obtain ⟨z, hz, W, hW, hhol⟩ := hoffF x hx
    obtain ⟨U, hU, hzs, hzh, -⟩ := id hz
    obtain ⟨U', hUU, hU', hxU⟩ := _root_.mem_nhds_iff.1 hU
    have hO : IsOpen {y : S.surface.carrier | (s, y) ∈ U'} :=
      hU'.preimage (Continuous.prodMk_right s)
    have hT := PointedCurve.eventually_mdifferentiableAt_coordinateDifferential (hoffT x hx) hO
      (hzs.comp (contMDiffOn_const.prodMk contMDiffOn_id) fun y hy => hUU hy)
      (fun y hy => hzh s y (hUU hy)) hxU
    obtain ⟨N, hN, hNo, hxN⟩ := _root_.mem_nhds_iff.1
      (inter_mem (inter_mem hW hT) (hO.mem_nhds hxU))
    refine ⟨fun u => z (σ u), hz.comp_time hσ, N, hNo.mem_nhds hxN, fun y hy => ?_⟩
    refine (((hhol y (hN hy).1.1).const_smul (a : ℂ)).add
      ((hN hy).1.2.const_smul (b : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hNo.mem_nhds hy] with y' hy'
    exact PointedCurve.flowSpeed_comp_time_add hσd
      (PointedCurve.differentiableAt_time (mem_of_superset (hU'.mem_nhds (hN hy').2) hUU) hzs)
      VF VT
  · refine (((hexpF i hip hiq).smul_series (a : ℂ)).add_series
      ((hexpT i hip hiq).smul_series (b : ℂ))).of_eventuallyEq ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hδ)] with w hw
    exact (hbranch i w hw).symm
  · rw [hbranch _ w hw.1, hpF w hw, hpT w hw]
  · rw [hbranch _ w hw.1]
    show (a : ℂ) * φF _ + (b : ℂ) * φT _ = _
    rw [hqF w hw, hqT w hw]
    simp only [cond_false, cond_true]
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
    have hbt : ((deriv τ r : ℝ) : ℂ) = (b : ℂ) * (t : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ ht0.ne']
    rw [hbt]
    ring

end FarTopology.ConformalBlocks

end
