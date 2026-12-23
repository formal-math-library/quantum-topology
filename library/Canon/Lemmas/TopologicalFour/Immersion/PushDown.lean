/-
Pushing a fibre of the Whitney model down across an arc.
-/
import Canon.Lemmas.TopologicalFour.Immersion.WhitneyModel
import Canon.Lemmas.Manifold.SupportedFamilyConj

/-!
# Pushing down across an arc of the Whitney model

The fibre over an interior point `(x₀, r₀)` of the bigon is the plane of the `(u, v)`.  A family
supported near the vertical segment from this point to either arc pushes the fibre past that arc:
it then misses the other surface and the bigon's plane between the arcs, and meets this arc's
surface in exactly two points, transversally and with opposite signs.

## Main results

* `TopologicalFour.exists_humpPush`: the push of a zero section past height one.
* `TopologicalFour.Whitney.exists_pushDown_sheet`, `TopologicalFour.Whitney.exists_pushDown_bowl`:
  the two push downs.
* `TopologicalFour.Whitney.exists_straightenToFibre`: straightening.
-/

open Set Function Filter Manifold
open scoped ContDiff Topology

noncomputable section

namespace TopologicalFour

/-- **The hump.**  A family supported near the segment over the origin of `ℝ × V` pushes the zero
section to the graph of a nonnegative function which exceeds `1` at the origin and takes the
value `1` on the line at exactly two points, increasing at the first and decreasing at the
second. -/
theorem exists_humpPush {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {O : Set ((ℝ × V) × ℝ)} (hO : IsOpen O)
    (hseg : ∀ r ∈ Icc (0 : ℝ) 1, ((0 : ℝ × V), r) ∈ O) :
    ∃ (Θ : ℝ → (ℝ × V) × ℝ → (ℝ × V) × ℝ) (g : ℝ × V → ℝ) (ξ : ℝ), IsSupportedFamily O Θ ∧
      ContDiff ℝ ∞ g ∧ 0 < ξ ∧ (∀ p, ∀ᶠ z in 𝓝 (p, (0 : ℝ)), Θ 1 z = (z.1, z.2 + g z.1)) ∧
      (∀ p, 0 ≤ g p) ∧ 1 < g 0 ∧ (∀ y, g (y, 0) = 1 ↔ y = ξ ∨ y = -ξ) ∧
      fderiv ℝ g (ξ, 0) (1, 0) < 0 ∧ 0 < fderiv ℝ g (-ξ, 0) (1, 0) := by
  have hcont : Continuous fun p : ℝ × ℝ => (((p.1, (0 : V)), p.2) : (ℝ × V) × ℝ) :=
    (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  obtain ⟨S, T, hSo, hTo, hS, hT, hST⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (hO.preimage hcont) (by
      rintro ⟨x, r⟩ ⟨rfl, hr⟩
      exact hseg r hr)
  obtain ⟨ρ, hρ, hρS⟩ := Metric.mem_nhds_iff.1 (hSo.mem_nhds (hS rfl))
  obtain ⟨ρ', hρ', hρT⟩ := Metric.mem_nhds_iff.1 (hTo.mem_nhds (hT (right_mem_Icc.2 zero_le_one)))
  let δ : ℝ := min (ρ' / 2) (1 / 8)
  have hδ : 0 < δ := lt_min (half_pos hρ') (by norm_num)
  have hδ8 : δ ≤ 1 / 8 := min_le_right _ _
  let r₀ : ℝ := ρ / 4
  have hr₀ : 0 < r₀ := by positivity
  let k : ℝ := δ / r₀ ^ 2
  have hk : 0 < k := by positivity
  have hkr : k * r₀ ^ 2 = δ := div_mul_cancel₀ δ (by positivity)
  let χ : ContDiffBump (0 : ℝ) := ⟨r₀, 2 * r₀, hr₀, by linarith⟩
  let h : ℝ → ℝ := fun x => χ x * (1 + δ - k * x ^ 2)
  have hsupp : ∀ x ∈ tsupport h, |x| ≤ 2 * r₀ := fun x hx => by
    have hx' : x ∈ Metric.closedBall (0 : ℝ) (2 * r₀) :=
      χ.tsupport_eq ▸ tsupport_mul_subset_left hx
    rwa [mem_closedBall_zero_iff, Real.norm_eq_abs] at hx'
  have hsq : ∀ x : ℝ, |x| ≤ 2 * r₀ → k * x ^ 2 ≤ 4 * δ := fun x hx => by
    have : x ^ 2 ≤ (2 * r₀) ^ 2 := sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
    nlinarith [mul_le_mul_of_nonneg_left this hk.le]
  have hnn : ∀ x, 0 ≤ h x := fun x => by
    by_cases hx : x ∈ tsupport h
    · exact mul_nonneg χ.nonneg (by linarith [hsq x (hsupp x hx)])
    · exact (image_eq_zero_of_notMem_tsupport hx).ge
  have hnear : ∀ x, |x| ≤ r₀ → h x = 1 + δ - k * x ^ 2 := fun x hx => by
    simp [h, χ.one_of_mem_closedBall (show x ∈ Metric.closedBall (0 : ℝ) χ.rIn by simpa [χ] using hx)]
  obtain ⟨Θ, g, hΘ, hg, hgh, hgs, hΘg⟩ := exists_supportedFamily_linePush hO
    (χ.contDiff.mul (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))) : ContDiff ℝ ∞ h)
    (χ.hasCompactSupport.mul_right (f' := fun x => 1 + δ - k * x ^ 2)) (fun x hx s hs => by
      have hb := hsq x (hsupp x hx)
      have hle : s * h x ≤ 1 + δ := by
        have h1 : s * χ x ≤ 1 := mul_le_one₀ hs.2 χ.nonneg χ.le_one
        calc s * h x = s * χ x * (1 + δ - k * x ^ 2) := (mul_assoc _ _ _).symm
          _ ≤ 1 * (1 + δ - k * x ^ 2) := mul_le_mul_of_nonneg_right h1 (by linarith)
          _ ≤ 1 + δ := by nlinarith [mul_nonneg hk.le (sq_nonneg x)]
      refine hST (a := (x, s * h x)) ⟨hρS ?_, ?_⟩
      · rw [mem_ball_zero_iff, Real.norm_eq_abs]
        have := hsupp x hx
        simp only [r₀] at this
        linarith
      · rcases le_or_gt (s * h x) 1 with h1 | h1
        · exact hT ⟨mul_nonneg hs.1 (hnn x), h1⟩
        · refine hρT ?_
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
          linarith [min_le_left (ρ' / 2) (1 / 8 : ℝ)])
  let ξ : ℝ := r₀
  have hh : ∀ y, h y = 1 ↔ y = ξ ∨ y = -ξ := fun y => by
    constructor
    · intro hy
      have hle : |y| ≤ r₀ := by
        by_contra hne
        have h2 : r₀ ^ 2 < y ^ 2 := by
          rw [← sq_abs y]
          exact pow_lt_pow_left₀ (not_le.1 hne) hr₀.le two_ne_zero
        simp only [h] at hy
        have hlt : 1 + δ - k * y ^ 2 < 1 := by linarith [mul_lt_mul_of_pos_left h2 hk]
        rcases le_or_gt 0 (1 + δ - k * y ^ 2) with h3 | h3
        · linarith [mul_le_mul_of_nonneg_right (χ.le_one (x := y)) h3]
        · linarith [mul_nonpos_of_nonneg_of_nonpos (χ.nonneg' y) h3.le]
      rw [hnear y hle] at hy
      exact sq_eq_sq_iff_eq_or_eq_neg.1 (mul_left_cancel₀ hk.ne' (show k * y ^ 2 = k * r₀ ^ 2 by linarith))
    · rintro (rfl | rfl)
      · rw [hnear ξ (abs_of_pos hr₀).le]
        linarith
      · rw [hnear (-ξ) (by rw [abs_neg]; exact (abs_of_pos hr₀).le), neg_sq]
        linarith
  -- the slopes at the two points
  have hslope : ∀ y, h y = 1 → fderiv ℝ g (y, 0) (1, 0) = -(2 * k * y) := fun y hy => by
    have h1 : HasDerivAt (fun x : ℝ => g (x, 0)) (fderiv ℝ g (y, 0) (1, 0)) y :=
      (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_id y).prodMk (hasDerivAt_const y (0 : V)))
    -- the bump is maximal at `y`, so only the parabola contributes
    have hχ1 : χ y = 1 := χ.one_of_mem_closedBall (by
      rcases (hh y).1 hy with rfl | rfl <;> simp [χ, ξ, abs_of_pos hr₀])
    have hmax : IsLocalMax χ y := Eventually.of_forall fun x => hχ1 ▸ χ.le_one
    have hχd : HasDerivAt χ 0 y := by
      have hd := ((χ.contDiff (n := 1)).differentiable one_ne_zero y).hasDerivAt
      rwa [hmax.deriv_eq_zero] at hd
    have h2 : HasDerivAt h (-(2 * k * y)) y := by
      have := hχd.mul (((hasDerivAt_pow 2 y).const_mul k).const_sub (1 + δ))
      refine this.congr_deriv ?_
      rw [hχ1]
      push_cast
      ring
    rw [show (fun x : ℝ => g (x, 0)) = h from funext hgh] at h1
    exact h1.unique h2
  refine ⟨Θ, g, ξ, hΘ, hg, hr₀, hΘg, fun p => ?_, ?_, fun y => by rw [hgh, hh], ?_, ?_⟩
  · obtain ⟨s, hs, hgp⟩ := hgs p
    rw [hgp]
    exact mul_nonneg hs.1 (hnn p.1)
  · rw [show (0 : ℝ × V) = (0, 0) from rfl, hgh]
    show 1 < h 0
    rw [hnear 0 (by simpa using hr₀.le)]
    linarith
  · rw [hslope ξ ((hh ξ).2 (Or.inl rfl))]
    nlinarith [mul_pos hk hr₀]
  · rw [hslope (-ξ) ((hh (-ξ)).2 (Or.inr rfl))]
    nlinarith [mul_pos hk hr₀]

namespace Whitney

/-- The fibre over the point `(x₀, r₀)` of the plane of the bigon, parametrised by `(u, v)`. -/
def fibre (x₀ r₀ : ℝ) (w : ℝ × ℝ) : Space := ((x₀, w.1, w.2), r₀)

/-- The fibre moved vertically by `h`. -/
def movedFibre (x₀ r₀ : ℝ) (h : ℝ × ℝ → ℝ) (w : ℝ × ℝ) : Space := ((x₀, w.1, w.2), r₀ + h w)

/-- The differential of a moved fibre. -/
theorem fderiv_movedFibre_apply {x₀ r₀ : ℝ} {h : ℝ × ℝ → ℝ} {w : ℝ × ℝ}
    (hh : DifferentiableAt ℝ h w) (v : ℝ × ℝ) :
    fderiv ℝ (movedFibre x₀ r₀ h) w v = ((0, v.1, v.2), fderiv ℝ h w v) := by
  have h1 : HasFDerivAt (movedFibre x₀ r₀ h) (((0 : ℝ × ℝ →L[ℝ] ℝ).prod
      (ContinuousLinearMap.id ℝ (ℝ × ℝ))).prod (fderiv ℝ h w)) w :=
    ((hasFDerivAt_const x₀ w).prodMk (hasFDerivAt_id w)).prodMk (hh.hasFDerivAt.const_add r₀)
  rw [h1.fderiv]
  rfl

/-- A linear endomorphism of the four-space which is the identity on `(x, u, v)` up to the
last coordinate: its determinant. -/
theorem det_of_apply {L : Space →ₗ[ℝ] Space} {a b c d : ℝ} {α β : ℝ}
    (h : ∀ w, L w = ((w.1.1, w.1.2.1 + α * w.2, w.1.2.2 + β * w.2),
      a * w.1.1 + b * w.1.2.1 + c * w.1.2.2 + d * w.2)) :
    LinearMap.det L = d - α * b - β * c := by
  let e : Module.Basis (Fin 4) ℝ Space := Module.Basis.ofEquivFun
    { toFun := fun w => ![w.1.1, w.1.2.1, w.1.2.2, w.2]
      invFun := fun p => ((p 0, p 1, p 2), p 3)
      left_inv := fun w => rfl
      right_inv := fun p => by funext i; fin_cases i <;> rfl
      map_add' := fun w w' => by funext i; fin_cases i <;> rfl
      map_smul' := fun k w => by funext i; fin_cases i <;> rfl }
  have he : ∀ w i, e.repr w i = ![w.1.1, w.1.2.1, w.1.2.2, w.2] i := fun w i => rfl
  have he' : e 0 = ((1, 0, 0), 0) ∧ e 1 = ((0, 1, 0), 0) ∧ e 2 = ((0, 0, 1), 0) ∧
      e 3 = ((0, 0, 0), 1) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine e.repr.injective (Finsupp.ext fun i => ?_) <;>
      rw [e.repr_self, he, Finsupp.single_apply] <;> fin_cases i <;> simp
  rw [← LinearMap.det_toMatrix e]
  have hM : LinearMap.toMatrix e e L = !![1, 0, 0, 0; 0, 1, 0, α; 0, 0, 1, β; a, b, c, d] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, he, he'.1, he'.2.1, he'.2.2.1, he'.2.2.2, h]
  rw [hM]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- Two meetings of a moved fibre and a surface read through one identification have opposite
signs as soon as, read through a particular one, the two determinants do. -/
theorem det_mul_neg_of_apply {L L' : (ℝ × ℝ) × (ℝ × ℝ) →ₗ[ℝ] Space}
    {e₀ : Space ≃ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ)}
    (h : LinearMap.det (L ∘ₗ e₀.toLinearMap) * LinearMap.det (L' ∘ₗ e₀.toLinearMap) < 0)
    (e : Space ≃ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ)) :
    LinearMap.det (L ∘ₗ e.toLinearMap) * LinearMap.det (L' ∘ₗ e.toLinearMap) < 0 := by
  have key : ∀ N : (ℝ × ℝ) × (ℝ × ℝ) →ₗ[ℝ] Space, N ∘ₗ e.toLinearMap =
      (N ∘ₗ e₀.toLinearMap) ∘ₗ (e.trans e₀.symm).toLinearMap := fun N =>
    LinearMap.ext fun w => congrArg N (e₀.apply_symm_apply (e w)).symm
  rw [key L, key L', LinearMap.det_comp, LinearMap.det_comp, mul_mul_mul_comm]
  exact mul_neg_of_neg_of_pos h (mul_self_pos.2 (e.trans e₀.symm).isUnit_det'.ne_zero)

/-- **Push down past the sheet.**  A family supported near the vertical segment from an interior
point of the bigon up to the sheet moves the fibre over it off the closed bigon and off the bowl,
to meet the sheet in exactly two points, transversally and with opposite signs. -/
theorem exists_pushDown_sheet {O : Set Space} (hO : IsOpen O) {x₀ r₀ : ℝ} (hr : r₀ < 0)
    (hb : x₀ ^ 2 - 1 < r₀) (hseg : ∀ r ∈ Icc r₀ 0, (((x₀, 0, 0), r) : Space) ∈ O) :
    ∃ (Θ : ℝ → Space → Space) (h : ℝ × ℝ → ℝ) (ξ : ℝ), IsSupportedFamily O Θ ∧
      ContDiff ℝ ∞ h ∧ 0 < ξ ∧
      (∀ w, ∀ᶠ w' in 𝓝 w, Θ 1 (fibre x₀ r₀ w') = movedFibre x₀ r₀ h w') ∧
      (∀ w, movedFibre x₀ r₀ h w ∉ bigon) ∧ (∀ w b, movedFibre x₀ r₀ h w ≠ bowl (-1) b) ∧
      (∀ w s, movedFibre x₀ r₀ h w = sheet s ↔
        (w = (ξ, 0) ∧ s = (x₀, ξ)) ∨ (w = (-ξ, 0) ∧ s = (x₀, -ξ))) ∧
      (∀ w s, movedFibre x₀ r₀ h w = sheet s →
        Surjective ((fderiv ℝ (movedFibre x₀ r₀ h) w).coprod (fderiv ℝ sheet s))) ∧
      ∀ e : Space ≃ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ),
        LinearMap.det (((fderiv ℝ (movedFibre x₀ r₀ h) (ξ, 0)).coprod
            (fderiv ℝ sheet (x₀, ξ))).toLinearMap ∘ₗ e.toLinearMap) *
          LinearMap.det (((fderiv ℝ (movedFibre x₀ r₀ h) (-ξ, 0)).coprod
            (fderiv ℝ sheet (x₀, -ξ))).toLinearMap ∘ₗ e.toLinearMap) < 0 := by
  have hT : 0 < -r₀ := neg_pos.2 hr
  let φ : Space → Space := fun w => ((x₀ + w.1.2.1, w.1.1, w.1.2.2), r₀ + -r₀ * w.2)
  let ψ : Space → Space := fun z => ((z.1.2.1, z.1.1 - x₀, z.1.2.2), (z.2 - r₀) / -r₀)
  have hφψ : LeftInverse ψ φ := fun w => by
    simp only [φ, ψ]
    ext <;> simp
    field_simp [hr.ne]
  have hφ : ContDiff ℝ ∞ φ := by fun_prop
  have hψ : ContDiff ℝ ∞ ψ := by fun_prop
  obtain ⟨R₀, g, ξ, hR₀, hg, hξ, hgerm, hnn, hg0, hone, hd1, hd2⟩ :=
    exists_humpPush (hO.preimage hφ.continuous) fun s hs => by
      have := hseg (r₀ + -r₀ * s) ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      simpa [φ] using this
  obtain ⟨Θ, hΘ, hconj⟩ := hR₀.exists_conj (φ := φ) (hO.preimage hφ.continuous) hφ.contDiffOn
    hφψ.injective.injOn fun z _ => by
      have d1 := hφ.differentiable (by simp) z
      have d2 := hψ.differentiable (by simp) (φ z)
      have e : (fderiv ℝ ψ (φ z)).comp (fderiv ℝ φ z) = ContinuousLinearMap.id ℝ Space := by
        rw [← fderiv_comp z d2 d1, show ψ ∘ φ = id from funext hφψ, fderiv_id]
      have hi : Injective (fderiv ℝ φ z : Space →ₗ[ℝ] Space) :=
        LeftInverse.injective (g := fderiv ℝ ψ (φ z)) fun v => congr($e v)
      exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  have hΘO : IsSupportedFamily O Θ := hΘ.mono (image_preimage_subset φ O)
  have hone' : ∀ y, g (y, 0, 0) = 1 ↔ y = ξ ∨ y = -ξ := hone
  let h : ℝ × ℝ → ℝ := fun w => -r₀ * g (w.1, 0, w.2)
  have hh : ContDiff ℝ ∞ h := contDiff_const.mul (hg.comp (by fun_prop))
  have hmove : ∀ w, ∀ᶠ w' in 𝓝 w, Θ 1 (fibre x₀ r₀ w') = movedFibre x₀ r₀ h w' := fun w => by
    have hc : ContinuousAt (fun w' : ℝ × ℝ => (((w'.1, 0, w'.2) : ℝ × ℝ × ℝ), (0 : ℝ))) w := by
      fun_prop
    filter_upwards [hc.tendsto.eventually (hgerm (w.1, 0, w.2))] with w' hw'
    have hφ0 : φ ((w'.1, 0, w'.2), 0) = fibre x₀ r₀ w' := by simp [φ, fibre]
    have hφ1 : φ ((w'.1, 0, w'.2), g (w'.1, 0, w'.2)) = movedFibre x₀ r₀ h w' := by
      simp [φ, movedFibre, h]
    by_cases hin : φ ((w'.1, 0, w'.2), 0) ∈ O
    · have := hconj 1 _ (show ((w'.1, 0, w'.2), (0 : ℝ)) ∈ φ ⁻¹' O from hin)
      rwa [hw', zero_add, hφ0, hφ1] at this
    · have hfix := hR₀.eq_of_notMem 1 (show ((w'.1, 0, w'.2), (0 : ℝ)) ∉ φ ⁻¹' O from hin)
      rw [hw', zero_add] at hfix
      rw [← hφ1, hfix, hφ0]
      exact hΘO.eq_of_notMem 1 (by rwa [hφ0] at hin)
  have hiff : ∀ w s, movedFibre x₀ r₀ h w = sheet s ↔
      (w = (ξ, 0) ∧ s = (x₀, ξ)) ∨ (w = (-ξ, 0) ∧ s = (x₀, -ξ)) := by
    intro w s
    constructor
    · intro hws
      have h1 : x₀ = s.1 := congrArg (fun z : Space => z.1.1) hws
      have h2 : w.1 = s.2 := congrArg (fun z : Space => z.1.2.1) hws
      have h3 : w.2 = 0 := congrArg (fun z : Space => z.1.2.2) hws
      have h4 : r₀ + h w = 0 := congrArg Prod.snd hws
      have hg1 : g (w.1, 0, 0) = 1 := by
        simp only [h, h3] at h4
        exact mul_left_cancel₀ hT.ne' (by linarith)
      rcases (hone' w.1).1 hg1 with h5 | h5
      · exact Or.inl ⟨Prod.ext h5 h3, Prod.ext h1.symm (h2.symm.trans h5)⟩
      · exact Or.inr ⟨Prod.ext h5 h3, Prod.ext h1.symm (h2.symm.trans h5)⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp [movedFibre, sheet, h, (hone' ξ).2 (Or.inl rfl)]
      · simp [movedFibre, sheet, h, (hone' (-ξ)).2 (Or.inr rfl)]
  -- the sum of the differentials at the meetings
  let e₀ : Space ≃ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
    { toFun := fun w => ((w.2, w.1.2.2), (w.1.1, w.1.2.1))
      invFun := fun p => ((p.2.1, p.2.2, p.1.2), p.1.1)
      left_inv := fun w => rfl
      right_inv := fun p => rfl
      map_add' := fun w w' => rfl
      map_smul' := fun k w => rfl }
  have hdet : ∀ w s, LinearMap.det (((fderiv ℝ (movedFibre x₀ r₀ h) w).coprod
      (fderiv ℝ sheet s)).toLinearMap ∘ₗ e₀.toLinearMap) =
        -r₀ * fderiv ℝ g (w.1, 0, w.2) (1, 0, 0) := by
    intro w s
    set D := fderiv ℝ g (w.1, 0, w.2) with hD
    have hhd : ∀ v : ℝ × ℝ, fderiv ℝ h w v = -r₀ * D (v.1, 0, v.2) := fun v => by
      have hj : HasFDerivAt (fun w : ℝ × ℝ => ((w.1, 0, w.2) : ℝ × ℝ × ℝ))
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) w :=
        hasFDerivAt_fst.prodMk ((hasFDerivAt_const (0 : ℝ) w).prodMk hasFDerivAt_snd)
      have hd : HasFDerivAt h (-r₀ • D.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)))) w :=
        ((hg.differentiable (by simp) _).hasFDerivAt.comp w hj).const_mul (-r₀)
      rw [hd.fderiv]
      rfl
    rw [det_of_apply (L := ((fderiv ℝ (movedFibre x₀ r₀ h) w).coprod
      (fderiv ℝ sheet s)).toLinearMap ∘ₗ e₀.toLinearMap) (a := 0) (b := 0)
      (c := -r₀ * D (0, 0, 1)) (d := -r₀ * D (1, 0, 0)) (α := 1) (β := 0) fun u => ?_]
    · ring
    · have hsd : fderiv ℝ sheet s (u.1.1, u.1.2.1) = ((u.1.1, u.1.2.1, 0), 0) := by
        rw [← movedSheet_zero, fderiv_movedSheet_apply contDiff_const]
        simp
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        ContinuousLinearMap.coe_coe, ContinuousLinearMap.coprod_apply]
      rw [show e₀ u = ((u.2, u.1.2.2), (u.1.1, u.1.2.1)) from rfl,
        fderiv_movedFibre_apply (hh.differentiable (by simp) w), hhd, hsd,
        show ((u.2, (0 : ℝ), u.1.2.2) : ℝ × ℝ × ℝ) =
          u.2 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + u.1.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp,
        map_add, map_smul, map_smul]
      ext <;> simp <;> ring
  have hne : ∀ w, (w = (ξ, 0) ∨ w = (-ξ, 0)) → fderiv ℝ g (w.1, 0, w.2) (1, 0, 0) ≠ 0 := by
    rintro w (rfl | rfl)
    · exact hd1.ne
    · exact hd2.ne'
  refine ⟨Θ, h, ξ, hΘO, hh, hξ, hmove, fun w hw => ?_, fun w b hwb => ?_, hiff,
    fun w s hws => ?_, fun e => det_mul_neg_of_apply (e₀ := e₀) ?_ e⟩
  · obtain ⟨hw1, -, hw3⟩ := hw
    have h1 : w.1 = 0 := congrArg Prod.fst hw1
    have h2 : w.2 = 0 := congrArg Prod.snd hw1
    have : r₀ + h w ≤ 0 := hw3
    simp only [h, h1, h2, Prod.mk_zero_zero] at this
    nlinarith
  · have h1 : x₀ = b.1 := congrArg (fun z : Space => z.1.1) hwb
    have h2 : w.1 = 0 := congrArg (fun z : Space => z.1.2.1) hwb
    have h4 : r₀ + h w = b.1 ^ 2 + -1 := congrArg Prod.snd hwb
    simp only [h, ← h1] at h4
    nlinarith [mul_nonneg hT.le (hnn (w.1, 0, w.2))]
  · have hw : w = (ξ, 0) ∨ w = (-ξ, 0) := ((hiff w s).1 hws).imp And.left And.left
    have hdet0 : LinearMap.det (((fderiv ℝ (movedFibre x₀ r₀ h) w).coprod
        (fderiv ℝ sheet s)).toLinearMap ∘ₗ e₀.toLinearMap) ≠ 0 := by
      rw [hdet]
      exact mul_ne_zero hT.ne' (hne w hw)
    intro y
    obtain ⟨u, hu⟩ := (LinearMap.equivOfDetNeZero _ hdet0).surjective y
    exact ⟨e₀ u, hu⟩
  · rw [hdet, hdet]
    calc -r₀ * fderiv ℝ g (ξ, 0) (1, 0) * (-r₀ * fderiv ℝ g (-ξ, 0) (1, 0))
        = (-r₀) ^ 2 * (fderiv ℝ g (ξ, 0) (1, 0) * fderiv ℝ g (-ξ, 0) (1, 0)) := by ring
      _ < 0 := mul_neg_of_pos_of_neg (pow_pos hT 2) (mul_neg_of_neg_of_pos hd1 hd2)

/-- **Push down past the bowl.**  A family supported near the vertical segment from an interior
point of the bigon down to the bowl at level `-1` moves the fibre over it off the closed bigon and
off the sheet, to meet the bowl in exactly two points, transversally and with opposite signs. -/
theorem exists_pushDown_bowl {O : Set Space} (hO : IsOpen O) {x₀ r₀ : ℝ} (hr : r₀ < 0)
    (hb : x₀ ^ 2 - 1 < r₀)
    (hseg : ∀ r ∈ Icc (x₀ ^ 2 - 1) r₀, (((x₀, 0, 0), r) : Space) ∈ O) :
    ∃ (Θ : ℝ → Space → Space) (h : ℝ × ℝ → ℝ) (ξ : ℝ), IsSupportedFamily O Θ ∧
      ContDiff ℝ ∞ h ∧ 0 < ξ ∧
      (∀ w, ∀ᶠ w' in 𝓝 w, Θ 1 (fibre x₀ r₀ w') = movedFibre x₀ r₀ h w') ∧
      (∀ w, movedFibre x₀ r₀ h w ∉ bigon) ∧ (∀ w s, movedFibre x₀ r₀ h w ≠ sheet s) ∧
      (∀ w b, movedFibre x₀ r₀ h w = bowl (-1) b ↔
        (w = (0, ξ) ∧ b = (x₀, ξ)) ∨ (w = (0, -ξ) ∧ b = (x₀, -ξ))) ∧
      (∀ w b, movedFibre x₀ r₀ h w = bowl (-1) b →
        Surjective ((fderiv ℝ (movedFibre x₀ r₀ h) w).coprod (fderiv ℝ (bowl (-1)) b))) ∧
      ∀ e : Space ≃ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ),
        LinearMap.det (((fderiv ℝ (movedFibre x₀ r₀ h) (0, ξ)).coprod
            (fderiv ℝ (bowl (-1)) (x₀, ξ))).toLinearMap ∘ₗ e.toLinearMap) *
          LinearMap.det (((fderiv ℝ (movedFibre x₀ r₀ h) (0, -ξ)).coprod
            (fderiv ℝ (bowl (-1)) (x₀, -ξ))).toLinearMap ∘ₗ e.toLinearMap) < 0 := by
  set T : ℝ := x₀ ^ 2 - 1 - r₀ with hT0
  have hT : T < 0 := by simp only [T]; linarith
  let φ : Space → Space := fun w => ((x₀ + w.1.2.1, w.1.2.2, w.1.1), r₀ + T * w.2)
  let ψ : Space → Space := fun z => ((z.1.2.2, z.1.1 - x₀, z.1.2.1), (z.2 - r₀) / T)
  have hφψ : LeftInverse ψ φ := fun w => by
    simp only [φ, ψ]
    ext <;> simp
    field_simp [hT.ne]
  have hφ : ContDiff ℝ ∞ φ := by fun_prop
  have hψ : ContDiff ℝ ∞ ψ := by fun_prop
  obtain ⟨R₀, g, ξ, hR₀, hg, hξ, hgerm, hnn, hg0, hone, hd1, hd2⟩ :=
    exists_humpPush (hO.preimage hφ.continuous) fun s hs => by
      have := hseg (r₀ + T * s) ⟨by nlinarith [hs.2, hT, hT0], by nlinarith [hs.1]⟩
      simpa [φ] using this
  obtain ⟨Θ, hΘ, hconj⟩ := hR₀.exists_conj (φ := φ) (hO.preimage hφ.continuous) hφ.contDiffOn
    hφψ.injective.injOn fun z _ => by
      have d1 := hφ.differentiable (by simp) z
      have d2 := hψ.differentiable (by simp) (φ z)
      have e : (fderiv ℝ ψ (φ z)).comp (fderiv ℝ φ z) = ContinuousLinearMap.id ℝ Space := by
        rw [← fderiv_comp z d2 d1, show ψ ∘ φ = id from funext hφψ, fderiv_id]
      have hi : Injective (fderiv ℝ φ z : Space →ₗ[ℝ] Space) :=
        LeftInverse.injective (g := fderiv ℝ ψ (φ z)) fun v => congr($e v)
      exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  have hΘO : IsSupportedFamily O Θ := hΘ.mono (image_preimage_subset φ O)
  have hone' : ∀ y, g (y, 0, 0) = 1 ↔ y = ξ ∨ y = -ξ := hone
  let h : ℝ × ℝ → ℝ := fun w => T * g (w.2, 0, w.1)
  have hh : ContDiff ℝ ∞ h := contDiff_const.mul (hg.comp (by fun_prop))
  have hmove : ∀ w, ∀ᶠ w' in 𝓝 w, Θ 1 (fibre x₀ r₀ w') = movedFibre x₀ r₀ h w' := fun w => by
    have hc : ContinuousAt (fun w' : ℝ × ℝ => (((w'.2, 0, w'.1) : ℝ × ℝ × ℝ), (0 : ℝ))) w := by
      fun_prop
    filter_upwards [hc.tendsto.eventually (hgerm (w.2, 0, w.1))] with w' hw'
    have hφ0 : φ ((w'.2, 0, w'.1), 0) = fibre x₀ r₀ w' := by simp [φ, fibre]
    have hφ1 : φ ((w'.2, 0, w'.1), g (w'.2, 0, w'.1)) = movedFibre x₀ r₀ h w' := by
      simp [φ, movedFibre, h]
    by_cases hin : φ ((w'.2, 0, w'.1), 0) ∈ O
    · have := hconj 1 _ (show ((w'.2, 0, w'.1), (0 : ℝ)) ∈ φ ⁻¹' O from hin)
      rwa [hw', zero_add, hφ0, hφ1] at this
    · have hfix := hR₀.eq_of_notMem 1 (show ((w'.2, 0, w'.1), (0 : ℝ)) ∉ φ ⁻¹' O from hin)
      rw [hw', zero_add] at hfix
      rw [← hφ1, hfix, hφ0]
      exact hΘO.eq_of_notMem 1 (by rwa [hφ0] at hin)
  have hiff : ∀ w b, movedFibre x₀ r₀ h w = bowl (-1) b ↔
      (w = (0, ξ) ∧ b = (x₀, ξ)) ∨ (w = (0, -ξ) ∧ b = (x₀, -ξ)) := by
    intro w b
    constructor
    · intro hwb
      have h1 : x₀ = b.1 := congrArg (fun z : Space => z.1.1) hwb
      have h2 : w.1 = 0 := congrArg (fun z : Space => z.1.2.1) hwb
      have h3 : w.2 = b.2 := congrArg (fun z : Space => z.1.2.2) hwb
      have h4 : r₀ + h w = b.1 ^ 2 + -1 := congrArg Prod.snd hwb
      have hg1 : g (w.2, 0, 0) = 1 := by
        simp only [h, h2, ← h1] at h4
        exact mul_left_cancel₀ hT.ne (show T * g (w.2, 0, 0) = T * 1 by linarith [hT0])
      rcases (hone' w.2).1 hg1 with h5 | h5
      · exact Or.inl ⟨Prod.ext h2 h5, Prod.ext h1.symm (h3.symm.trans h5)⟩
      · exact Or.inr ⟨Prod.ext h2 h5, Prod.ext h1.symm (h3.symm.trans h5)⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp [movedFibre, bowl, h, (hone' ξ).2 (Or.inl rfl)]
        linarith [hT0]
      · simp [movedFibre, bowl, h, (hone' (-ξ)).2 (Or.inr rfl)]
        linarith [hT0]
  let e₀ : Space ≃ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
    { toFun := fun w => ((w.1.2.1, w.2), (w.1.1, w.1.2.2))
      invFun := fun p => ((p.2.1, p.1.1, p.2.2), p.1.2)
      left_inv := fun w => rfl
      right_inv := fun p => rfl
      map_add' := fun w w' => rfl
      map_smul' := fun k w => rfl }
  have hdet : ∀ w b, LinearMap.det (((fderiv ℝ (movedFibre x₀ r₀ h) w).coprod
      (fderiv ℝ (bowl (-1)) b)).toLinearMap ∘ₗ e₀.toLinearMap) =
        T * fderiv ℝ g (w.2, 0, w.1) (1, 0, 0) := by
    intro w b
    set D := fderiv ℝ g (w.2, 0, w.1) with hD
    have hhd : ∀ v : ℝ × ℝ, fderiv ℝ h w v = T * D (v.2, 0, v.1) := fun v => by
      have hj : HasFDerivAt (fun w : ℝ × ℝ => ((w.2, 0, w.1) : ℝ × ℝ × ℝ))
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
            ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))) w :=
        hasFDerivAt_snd.prodMk ((hasFDerivAt_const (0 : ℝ) w).prodMk hasFDerivAt_fst)
      have hd : HasFDerivAt h (T • D.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)))) w :=
        ((hg.differentiable (by simp) _).hasFDerivAt.comp w hj).const_mul T
      rw [hd.fderiv]
      rfl
    rw [det_of_apply (L := ((fderiv ℝ (movedFibre x₀ r₀ h) w).coprod
      (fderiv ℝ (bowl (-1)) b)).toLinearMap ∘ₗ e₀.toLinearMap) (a := 2 * b.1)
      (b := T * D (0, 0, 1)) (c := 0) (d := T * D (1, 0, 0)) (α := 0) (β := 1) fun u => ?_]
    · ring
    · simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        ContinuousLinearMap.coe_coe, ContinuousLinearMap.coprod_apply]
      rw [show e₀ u = ((u.1.2.1, u.2), (u.1.1, u.1.2.2)) from rfl,
        fderiv_movedFibre_apply (hh.differentiable (by simp) w), hhd, fderiv_bowl_apply,
        show ((u.2, (0 : ℝ), u.1.2.1) : ℝ × ℝ × ℝ) =
          u.2 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + u.1.2.1 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp,
        map_add, map_smul, map_smul]
      ext <;> simp <;> ring
  have hne : ∀ w, (w = (0, ξ) ∨ w = (0, -ξ)) → fderiv ℝ g (w.2, 0, w.1) (1, 0, 0) ≠ 0 := by
    rintro w (rfl | rfl)
    · exact hd1.ne
    · exact hd2.ne'
  refine ⟨Θ, h, ξ, hΘO, hh, hξ, hmove, fun w hw => ?_, fun w s hws => ?_, hiff,
    fun w b hwb => ?_, fun e => det_mul_neg_of_apply (e₀ := e₀) ?_ e⟩
  · obtain ⟨hw1, hw2, -⟩ := hw
    have h1 : w.1 = 0 := congrArg Prod.fst hw1
    have h2 : w.2 = 0 := congrArg Prod.snd hw1
    have : x₀ ^ 2 - 1 ≤ r₀ + h w := hw2
    simp only [h, h1, h2, Prod.mk_zero_zero] at this
    nlinarith [hT0]
  · have h4 : r₀ + h w = 0 := congrArg Prod.snd hws
    simp only [h] at h4
    nlinarith [mul_nonneg (neg_nonneg.2 hT.le) (hnn (w.2, 0, w.1))]
  · have hw : w = (0, ξ) ∨ w = (0, -ξ) := ((hiff w b).1 hwb).imp And.left And.left
    have hdet0 : LinearMap.det (((fderiv ℝ (movedFibre x₀ r₀ h) w).coprod
        (fderiv ℝ (bowl (-1)) b)).toLinearMap ∘ₗ e₀.toLinearMap) ≠ 0 := by
      rw [hdet]
      exact mul_ne_zero hT.ne (hne w hw)
    intro y
    obtain ⟨u, hu⟩ := (LinearMap.equivOfDetNeZero _ hdet0).surjective y
    exact ⟨e₀ u, hu⟩
  · rw [hdet, hdet]
    calc T * fderiv ℝ g (ξ, 0) (1, 0) * (T * fderiv ℝ g (-ξ, 0) (1, 0))
        = T ^ 2 * (fderiv ℝ g (ξ, 0) (1, 0) * fderiv ℝ g (-ξ, 0) (1, 0)) := by ring
      _ < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hT.ne) (mul_neg_of_neg_of_pos hd1 hd2)

end Whitney

end TopologicalFour
