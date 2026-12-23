/-
The positive resolution of a singular knot by horizontal push-offs.
-/
import Canon.Lemmas.Analysis.PlaneConeDirection
import Canon.Lemmas.Vassiliev.PositivePushoff

/-!
# The positive resolution of a singular knot by horizontal push-offs

A singular knot in `ℝ³` has a positive resolution that is isotopic, corner by corner, to the
push-offs of one singular curve in a horizontal direction: the curve is a rotated copy of the
knot, the first branch of every double point is pushed to one side or the other by a bump
function times a fixed horizontal unit vector, and so all corners have the same height function.
The rotation is chosen so that this height function is a Morse function and the bumps live at
pairwise different heights that are not critical values.

This is the position in which the Kontsevich integrals of the corners are compared: the corners
differ only in thin horizontal slabs, one for each double point.

## Main results

* `Vassiliev.exists_horizontal_pushoff`: the positive resolution by horizontal push-offs.
-/

open scoped Manifold ContDiff

namespace Vassiliev

open Knot

variable {k : ℕ}

/-- A horizontal vector `(c, s, 0)` with `c² + s² = 1` has norm one. -/
theorem norm_horizontal {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ‖(!₂[c, s, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [h]

/-- The third coordinate of the image of a vector under a linear isometry that carries the
horizontal vector `(c, s, 0)` to the vertical unit vector. -/
theorem coord_two_of_isometry (B : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {c s : ℝ} (hB : B !₂[c, s, 0] = EuclideanSpace.single 2 1) (v : EuclideanSpace ℝ (Fin 3)) :
    (B v) 2 = c * v 0 + s * v 1 := by
  have h1 : (B v) 2 = inner ℝ (B v) (EuclideanSpace.single 2 (1 : ℝ)) := by
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [h1, ← hB, LinearIsometryEquiv.inner_map_map, PiLp.inner_apply, Fin.sum_univ_three]
  simp

/-- The derivative of a coordinate of a differentiable curve in `ℝ³` is the coordinate of the
velocity. -/
theorem deriv_coord {κ : ℝ → EuclideanSpace ℝ (Fin 3)} (hκ : Differentiable ℝ κ) (i : Fin 3)
    (t : ℝ) : deriv (fun s => κ s i) t = (deriv κ t) i := by
  have h := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    (x := κ t)).comp_hasDerivAt t (hκ t).hasDerivAt
  exact h.deriv

/-- For a regular vertical direction, a point of the singular curve with the same first two
coordinates as a double point is one of the two parameters of that double point. -/
theorem IsRegularDir.samePt_of_coords_eq {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
    (hκ : IsSingCurve κ a b) (hab : IsChordParams a b)
    (hreg : IsRegularDir κ a b (EuclideanSpace.single 2 1)) {s : ℝ} {l : Fin k}
    (h0 : κ s 0 = κ (a l) 0) (h1 : κ s 1 = κ (a l) 1) : SamePt s (a l) ∨ SamePt s (b l) := by
  have hdiff : κ s - κ (a l) = (κ s 2 - κ (a l) 2) • EuclideanSpace.single 2 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [h0, h1]
  by_cases hr : κ s 2 - κ (a l) 2 = 0
  · rw [hr, zero_smul] at hdiff
    rcases (hκ.2.2.1 s (a l)).1 (sub_eq_zero.1 hdiff) with h | ⟨j, ⟨-, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl h
    · exact absurd h2 (hab.2.2 l j)
    · obtain rfl := hab.1 l j h2
      exact Or.inr h1
  · exact absurd hdiff (hreg.2.2.2.1 s l _ hr)

/-- **The positive resolution by horizontal push-offs.**  For every singular knot `K` in `ℝ³`
with `k` double points there are a singular curve `κ`, the image of `K` under a rotation, a
horizontal unit vector `e` and signs `up l` such that the height `t ↦ κ t 2` is a Morse function,
the direction `e` is regular for `κ`, `up l` says whether the velocities of the two branches
through the `l`-th double point and `e` form a positive basis, and, for every `δ > 0`, there
are a positive complete resolution `T` of `K` and periodic bump functions `ζ l` with values in
`[0, 1]`, equal to `1` at the first parameter of the `l`-th double point and vanishing outside
the window of half-width `δ` around it, such that

* no point of the curve where `ζ l` does not vanish is at the height of a critical point of the
  height;
* points where `ζ l` and `ζ l'` do not vanish, for `l ≠ l'`, are at different heights;
* the knot `T ε` is isotopic to a knot with the curve `κ + (∑ l, ± ζ l) • e`, the sign being `+`
  exactly when `ε l = up l`.

So all these knots have the height function of `κ`, and they differ from one another only in
`k` horizontal slabs with pairwise disjoint ranges of heights that contain no critical value. -/
theorem exists_horizontal_pushoff
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k) :
    ∃ (κ : ℝ → EuclideanSpace ℝ (Fin 3)) (e : EuclideanSpace ℝ (Fin 3)) (up : Fin k → Bool),
      IsSingCurve κ (fun l => (K.branch l true).2) (fun l => (K.branch l false).2) ∧
      (∀ t, κ (t + 2 * Real.pi) = κ t) ∧ ‖e‖ = 1 ∧ e 2 = 0 ∧
      (∀ t, deriv (fun s => κ s 2) t = 0 → deriv (deriv fun s => κ s 2) t ≠ 0) ∧
      IsRegularDir κ (fun l => (K.branch l true).2) (fun l => (K.branch l false).2) e ∧
      (∀ l, up l = true ↔ 0 < tripleProduct (deriv κ (K.branch l true).2)
        (deriv κ (K.branch l false).2) e) ∧
      ∀ δ : ℝ, 0 < δ →
        ∃ (T : (Fin k → Bool) →
            Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
          (ζ : Fin k → ℝ → ℝ),
          K.IsPositiveResolution T ∧ (∀ l, ContDiff ℝ ∞ (ζ l)) ∧
          (∀ l t, ζ l (t + 2 * Real.pi) = ζ l t) ∧ (∀ l, ζ l (K.branch l true).2 = 1) ∧
          (∀ l t, ζ l t ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ l t, ζ l t ≠ 0 → ∃ m : ℤ, |t - (K.branch l true).2 - m * (2 * Real.pi)| < δ) ∧
          (∀ l t s, ζ l t ≠ 0 → deriv (fun r => κ r 2) s = 0 → κ s 2 ≠ κ t 2) ∧
          (∀ l l' t t', l ≠ l' → ζ l t ≠ 0 → ζ l' t' ≠ 0 → κ t 2 ≠ κ t' 2) ∧
          ∀ ε, ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
            (T ε).IsotopicB L ∧ ∀ t, L 0 t = κ t +
              (∑ l, (if ε l = up l then (1 : ℝ) else -1) * ζ l t) • e := by
  classical
  obtain ⟨A, up, hsing, hreg, hup, hδ⟩ := exists_isPositiveResolution_pushoff K
  have hab := isChordParams_branch K
  set a : Fin k → ℝ := fun l => (K.branch l true).2 with ha
  set b : Fin k → ℝ := fun l => (K.branch l false).2 with hb
  set κ₀ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => A (K 0 t) with hκ₀
  have hsm : ContDiff ℝ ∞ κ₀ := hsing.1
  have hd : Differentiable ℝ κ₀ := hsm.differentiable (by simp)
  -- periodicity
  have hperm : ∀ (t : ℝ) (m : ℤ), κ₀ (t + m * (2 * Real.pi)) = κ₀ t := fun t m =>
    (hsing.2.2.1 _ _).2 (Or.inl ⟨m, by ring⟩)
  -- the planar coordinates
  set X : ℝ → ℝ := fun t => κ₀ t 0 with hX
  set Y : ℝ → ℝ := fun t => κ₀ t 1 with hY
  have hXs : ContDiff ℝ ∞ X :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hsm
  have hYs : ContDiff ℝ ∞ Y :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hsm
  have hX's : ContDiff ℝ ∞ (deriv X) := (contDiff_infty_iff_deriv.1 hXs).2
  have hY's : ContDiff ℝ ∞ (deriv Y) := (contDiff_infty_iff_deriv.1 hYs).2
  have hXd : Differentiable ℝ X := hXs.differentiable (by simp)
  have hYd : Differentiable ℝ Y := hYs.differentiable (by simp)
  have hX'd : Differentiable ℝ (deriv X) := hX's.differentiable (by simp)
  have hY'd : Differentiable ℝ (deriv Y) := hY's.differentiable (by simp)
  have hdX : ∀ t, deriv X t = deriv κ₀ t 0 := fun t => deriv_coord hd 0 t
  have hdY : ∀ t, deriv Y t = deriv κ₀ t 1 := fun t => deriv_coord hd 1 t
  have hXper : ∀ (t : ℝ) (m : ℤ), X (t + m * (2 * Real.pi)) = X t := fun t m => by
    simp only [hX, hperm t m]
  have hYper : ∀ (t : ℝ) (m : ℤ), Y (t + m * (2 * Real.pi)) = Y t := fun t m => by
    simp only [hY, hperm t m]
  have hX'per : ∀ (t : ℝ) (m : ℤ), deriv X (t + m * (2 * Real.pi)) = deriv X t := fun t m => by
    rw [← deriv_comp_add_const]
    congr 1
    exact funext fun x => hXper x m
  have hY'per : ∀ (t : ℝ) (m : ℤ), deriv Y (t + m * (2 * Real.pi)) = deriv Y t := fun t m => by
    rw [← deriv_comp_add_const]
    congr 1
    exact funext fun x => hYper x m
  -- the velocity is never vertical
  have hvel : ∀ t, (deriv X t, deriv Y t) ≠ (0, 0) := by
    intro t h
    obtain ⟨h0, h1⟩ := Prod.mk.inj h
    rw [hdX] at h0
    rw [hdY] at h1
    have h2 := LinearIndependent.pair_iff.1 (hreg.1 t) 1 (-(deriv κ₀ t 2)) (by
      ext i
      fin_cases i <;> simp [h0, h1])
    exact one_ne_zero h2.1
  have hkey : ∀ (s : ℝ) (l : Fin k), X s = X (a l) → Y s = Y (a l) →
      SamePt s (a l) ∨ SamePt s (b l) := fun s l h0 h1 =>
    IsRegularDir.samePt_of_coords_eq hsing hab hreg h0 h1
  -- the curves and vectors to be avoided
  set γ : Option (Fin k) → ℝ → ℝ × ℝ := fun o t =>
    match o with
    | none => (deriv X t, deriv Y t)
    | some l => (X t - X (a l), Y t - Y (a l)) with hγdef
  have hγ : ∀ o, ContDiff ℝ 1 (γ o) := by
    intro o
    cases o with
    | none => exact (hX's.prodMk hY's).of_le (by simp)
    | some l =>
      exact ((hXs.sub contDiff_const).prodMk (hYs.sub contDiff_const)).of_le (by simp)
  have hγn : ∀ t, deriv (γ none) t = (deriv (deriv X) t, deriv (deriv Y) t) := fun t =>
    ((hX'd t).hasDerivAt.prodMk (hY'd t).hasDerivAt).deriv
  have hγs : ∀ l t, deriv (γ (some l)) t = (deriv X t, deriv Y t) := fun l t =>
    (((hXd t).hasDerivAt.sub_const _).prodMk ((hYd t).hasDerivAt.sub_const _)).deriv
  set F : Finset (ℝ × ℝ) :=
    (Finset.univ.image fun l => (deriv X (a l), deriv Y (a l))) ∪
      (Finset.univ.image fun l => (deriv X (b l), deriv Y (b l))) ∪
      ((Finset.univ.filter fun p : Fin k × Fin k => p.1 ≠ p.2).image fun p =>
        (X (a p.1) - X (a p.2), Y (a p.1) - Y (a p.2))) with hFdef
  have hF : ∀ v ∈ F, v ≠ 0 := by
    intro v hv
    simp only [hFdef, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hv
    rcases hv with (⟨l, rfl⟩ | ⟨l, rfl⟩) | ⟨p, hp, rfl⟩
    · exact hvel _
    · exact hvel _
    · intro h0
      obtain ⟨h1, h2⟩ := Prod.mk.inj h0
      rcases hkey (a p.1) p.2 (sub_eq_zero.1 h1) (sub_eq_zero.1 h2) with h | h
      · exact hp (hab.1 _ _ h)
      · exact hab.2.2 _ _ h
  obtain ⟨c, s, hcs, hgen, hFne⟩ := Analysis.exists_direction_off_cones γ hγ F hF
  obtain ⟨B, hB, hBpos, hBiso⟩ := exists_isometry_apply_eq_vertical_pos _ (norm_horizontal hcs)
  -- the height
  set hgt : ℝ → ℝ := fun t => c * X t + s * Y t with hhgt
  set hgt' : ℝ → ℝ := fun t => c * deriv X t + s * deriv Y t with hhgt'
  have hfun : (fun r => B (κ₀ r) 2) = hgt := funext fun t => coord_two_of_isometry B hB _
  have hd1 : deriv hgt = hgt' := funext fun t =>
    (((hXd t).hasDerivAt.const_mul c).add ((hYd t).hasDerivAt.const_mul s)).deriv
  have hd2 : ∀ t, deriv hgt' t = c * deriv (deriv X) t + s * deriv (deriv Y) t := fun t =>
    (((hX'd t).hasDerivAt.const_mul c).add ((hY'd t).hasDerivAt.const_mul s)).deriv
  have hcont : Continuous hgt :=
    (continuous_const.mul hXs.continuous).add (continuous_const.mul hYs.continuous)
  have hcont' : Continuous hgt' :=
    (continuous_const.mul hX's.continuous).add (continuous_const.mul hY's.continuous)
  have hgper : ∀ (t : ℝ) (m : ℤ), hgt (t + m * (2 * Real.pi)) = hgt t := fun t m => by
    simp only [hhgt, hXper, hYper]
  have hg'per : ∀ (t : ℝ) (m : ℤ), hgt' (t + m * (2 * Real.pi)) = hgt' t := fun t m => by
    simp only [hhgt', hX'per, hY'per]
  have hg'a : ∀ l, hgt' (a l) ≠ 0 := fun l => hFne _ (by
    simp only [hFdef, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl ⟨l, rfl⟩))
  have hg'b : ∀ l, hgt' (b l) ≠ 0 := fun l => hFne _ (by
    simp only [hFdef, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inr ⟨l, rfl⟩))
  have hgab : ∀ l l', l ≠ l' → hgt (a l) ≠ hgt (a l') := by
    intro l l' hne h
    refine hFne (X (a l) - X (a l'), Y (a l) - Y (a l')) ?_ ?_
    · simp only [hFdef, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_filter]
      exact Or.inr ⟨(l, l'), hne, rfl⟩
    · simp only [hhgt] at h
      linarith
  -- the critical values
  set CV : Set ℝ := hgt '' (Set.Icc 0 (2 * Real.pi) ∩ {r | hgt' r = 0}) with hCV
  have hCVc : IsClosed CV :=
    ((isCompact_Icc.inter_right (isClosed_eq hcont' continuous_const)).image hcont).isClosed
  have hCVmem : ∀ r, hgt' r = 0 → hgt r ∈ CV := by
    intro r hr
    have hmod := toIcoMod_mem_Ico Real.two_pi_pos 0 r
    have heq : toIcoMod Real.two_pi_pos 0 r = r + (-toIcoDiv Real.two_pi_pos 0 r : ℤ) *
        (2 * Real.pi) := by
      rw [← self_sub_toIcoDiv_zsmul]
      simp only [zsmul_eq_mul, Int.cast_neg]
      ring
    refine ⟨toIcoMod Real.two_pi_pos 0 r, ⟨⟨hmod.1, ?_⟩, ?_⟩, ?_⟩
    · have := hmod.2
      rw [zero_add] at this
      exact this.le
    · show hgt' _ = 0
      rw [heq, hg'per, hr]
    · rw [heq, hgper]
  have hnotCV : ∀ l, hgt (a l) ∉ CV := by
    rintro l ⟨r, ⟨-, hr''⟩, hr⟩
    have hr' : hgt' r = 0 := hr''
    have h1 := hgen (some l) r (by
      show c * (X r - X (a l)) + s * (Y r - Y (a l)) = 0
      simp only [hhgt] at hr
      linarith) (by
      rw [hγs]
      exact hr')
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    rcases hkey r l (sub_eq_zero.1 h2) (sub_eq_zero.1 h3) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have : r = a l + m * (2 * Real.pi) := by linarith
      rw [this, hg'per] at hr'
      exact hg'a l hr'
    · have : r = b l + m * (2 * Real.pi) := by linarith
      rw [this, hg'per] at hr'
      exact hg'b l hr'
  have C1 : ∀ l, ∃ η > 0, ∀ t, |t - a l| < η → hgt t ∉ CV := by
    intro l
    have hopen : IsOpen (hgt ⁻¹' CVᶜ) := hCVc.isOpen_compl.preimage hcont
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hopen (a l) (hnotCV l)
    exact ⟨η, hη, fun t ht => hball (by rwa [Metric.mem_ball, Real.dist_eq])⟩
  have C2 : ∀ p : Fin k × Fin k, ∃ η > 0, p.1 ≠ p.2 → ∀ t t', |t - a p.1| < η →
      |t' - a p.2| < η → hgt t ≠ hgt t' := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, fun h => absurd hp h⟩
    · have hopen : IsOpen {q : ℝ × ℝ | hgt q.1 ≠ hgt q.2} :=
        isOpen_ne_fun (hcont.comp continuous_fst) (hcont.comp continuous_snd)
      obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hopen (a p.1, a p.2) (hgab _ _ hp)
      refine ⟨η, hη, fun _ t t' ht ht' => ?_⟩
      have hmem : (t, t') ∈ Metric.ball (a p.1, a p.2) η := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        exact ⟨ht, ht'⟩
      exact hball hmem
  choose η1 hη1pos hη1 using C1
  choose η2 hη2pos hη2 using C2
  obtain ⟨θ1, hθ1, hθ1le⟩ := exists_pos_forall_le Finset.univ η1 fun l _ => hη1pos l
  obtain ⟨θ2, hθ2, hθ2le⟩ := exists_pos_forall_le Finset.univ η2 fun p _ => hη2pos p
  refine ⟨fun t => B (κ₀ t), B (EuclideanSpace.single 2 1), up, hsing.map_isometry B,
    fun t => ?_, ?_, ?_, fun t h1 => ?_, hreg.map_isometry hd B, fun l => ?_,
    fun δ hδpos => ?_⟩
  · show B (κ₀ (t + 2 * Real.pi)) = B (κ₀ t)
    have := hperm t 1
    rw [Int.cast_one, one_mul] at this
    rw [this]
  · rw [LinearIsometryEquiv.norm_map]
    simp
  · rw [coord_two_of_isometry B hB]
    simp
  · rw [hfun, hd1] at h1 ⊢
    rw [hd2]
    intro h2
    exact hvel t (hgen none t h1 (by rw [hγn]; exact h2))
  · rw [deriv_isometry_comp B hd, deriv_isometry_comp B hd, hup l]
    have h3 := tripleProduct_map B.toLinearEquiv.toLinearMap (deriv κ₀ (K.branch l true).2)
      (deriv κ₀ (K.branch l false).2) (EuclideanSpace.single 2 1)
    simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv] at h3
    rw [h3]
    exact (mul_pos_iff_of_pos_left hBpos).symm
  · obtain ⟨T, ζ, hT, z1, z2, z3, z4, z5, z6⟩ := hδ (min δ (min θ1 θ2))
      (lt_min hδpos (lt_min hθ1 hθ2))
    refine ⟨T, ζ, hT, z1, z2, z3, z4, fun l t h => ?_, fun l t r hz hr => ?_,
      fun l l' t t' hne hz hz' => ?_, fun ε => ?_⟩
    · obtain ⟨m, hm⟩ := z5 l t h
      exact ⟨m, hm.trans_le (min_le_left _ _)⟩
    · rw [hfun, hd1] at hr
      show (fun r => B (κ₀ r) 2) r ≠ (fun r => B (κ₀ r) 2) t
      rw [hfun]
      obtain ⟨m, hm⟩ := z5 l t hz
      have h1 : hgt (t - m * (2 * Real.pi)) ∉ CV := hη1 l _ (by
        have := (hm.trans_le ((min_le_right _ _).trans (min_le_left _ _))).trans_le
          (hθ1le l (Finset.mem_univ l))
        rwa [show t - (K.branch l true).2 - m * (2 * Real.pi) =
          t - m * (2 * Real.pi) - a l by rw [ha]; ring] at this)
      have h2 : hgt (t - m * (2 * Real.pi)) = hgt t := by
        have := hgper t (-m)
        rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at this
        exact this
      rw [h2] at h1
      intro h3
      exact h1 (h3 ▸ hCVmem r hr)
    · show (fun r => B (κ₀ r) 2) t ≠ (fun r => B (κ₀ r) 2) t'
      rw [hfun]
      obtain ⟨m, hm⟩ := z5 l t hz
      obtain ⟨m', hm'⟩ := z5 l' t' hz'
      have hlt : min δ (min θ1 θ2) ≤ η2 (l, l') :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans (hθ2le (l, l') (Finset.mem_univ _))
      have h1 := hη2 (l, l') hne (t - m * (2 * Real.pi)) (t' - m' * (2 * Real.pi)) (by
        have := hm.trans_le hlt
        rwa [show t - (K.branch l true).2 - m * (2 * Real.pi) =
          t - m * (2 * Real.pi) - a l by rw [ha]; ring] at this) (by
        have := hm'.trans_le hlt
        rwa [show t' - (K.branch l' true).2 - m' * (2 * Real.pi) =
          t' - m' * (2 * Real.pi) - a l' by rw [ha]; ring] at this)
      have h2 : ∀ (t : ℝ) (m : ℤ), hgt (t - m * (2 * Real.pi)) = hgt t := fun t m => by
        have := hgper t (-m)
        rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at this
        exact this
      rwa [h2, h2] at h1
    · obtain ⟨L, hiso, hL⟩ := z6 ε
      refine ⟨L.mapEquiv B.toContinuousLinearEquiv, hiso.trans (hBiso L), fun t => ?_⟩
      rw [Link.mapEquiv_apply, hL t]
      show B (A (K 0 t) + _ • EuclideanSpace.single 2 1) = _
      rw [map_add, map_smul]

end Vassiliev
