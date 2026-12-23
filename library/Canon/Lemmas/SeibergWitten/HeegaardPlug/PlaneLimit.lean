/-
The multiplicity of a page outside a plug in the limit of solutions.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PagePolynomials
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageTuple
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaneCoordinates

/-!
# The multiplicity of a page

If solutions for larger and larger multiples of the field of a plug pass one page outside the plug,
their zeros tend to this page with multiplicity one. For they are simple near the short orbit, and
the multiplicity does not change along the page.

## Main results

* `SeibergWitten.HeegaardPlug.HasPolynomials.tendstoAt_planeMap`: the multiplicity is one.
* `SeibergWitten.HeegaardPlug.HasFieldLimit.exists_plane`: limits with a page, for one field.
-/

open Complex EmbeddedContact Filter FloerAnalysis HeegaardFloer Manifold Metric Set
open SymmetricProductSpace Topology
open Manifold3 (circleSet)
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- If a function of two variables is zero along a graph that is not horizontal, and has simple
zeros in the vertical direction there, then it has simple zeros in the horizontal direction. -/
private theorem analyticOrderAt_eq_one {f : ℂ × ℂ → ℂ} {G : ℂ → ℂ} {ζ v : ℂ}
    (hf : AnalyticAt ℂ f (ζ, G ζ)) (h0 : ∀ᶠ z in 𝓝 ζ, f (z, G z) = 0)
    (h1 : analyticOrderAt (fun w => f (ζ, w)) (G ζ) = 1) (hG : HasDerivAt G v ζ) (hv : v ≠ 0) :
    analyticOrderAt (fun z => f (z, G ζ)) ζ = 1 := by
  have h2 := hf.differentiableAt.hasFDerivAt
  set A := fderiv ℂ f (ζ, G ζ)
  have h3 : HasDerivAt (fun w => f (ζ, w)) (A (0, 1)) (G ζ) :=
    h2.comp_hasDerivAt _ ((hasDerivAt_const _ ζ).prodMk (hasDerivAt_id _))
  have h4 : HasDerivAt (fun z => f (z, G ζ)) (A (1, 0)) ζ :=
    h2.comp_hasDerivAt (f := fun z => (z, G ζ)) ζ ((hasDerivAt_id ζ).prodMk (hasDerivAt_const ζ _))
  have h5 : A (1, v) = 0 := (h2.comp_hasDerivAt ζ ((hasDerivAt_id ζ).prodMk hG)).unique
    ((hasDerivAt_const ζ 0).congr_of_eventuallyEq h0)
  have h6 : A (0, 1) ≠ 0 := by
    have h6 : AnalyticAt ℂ (fun w => f (ζ, w)) (G ζ) :=
      hf.comp₂ analyticAt_const analyticAt_id
    have h7 := h6.analyticOrderAt_deriv_add_one
    simp only [h0.self_of_nhds, sub_zero, h1] at h7
    have h8 : analyticOrderAt (deriv fun w => f (ζ, w)) (G ζ) = 0 := by
      simpa using h7
    rw [← h3.deriv]
    exact h6.deriv.analyticOrderAt_eq_zero.1 h8
  refine AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (hf.comp₂ analyticAt_id analyticAt_const) h0.self_of_nhds ?_
  rw [h4.deriv]
  intro h7
  have h8 : ((1, v) : ℂ × ℂ) = (1, 0) + v • (0, 1) := by simp
  rw [h8, map_add, map_smul, h7, zero_add, smul_eq_zero] at h5
  exact h5.elim hv h6

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}
  {P : PathSequence o} {R : ℝ}

/-- The limit of a moved sequence is a limit in moved coordinates. -/
theorem PathSequence.TendstoAt.of_shift [IsManifold 𝓘(ℂ) ω S] {Φ : ℂ × S → ℝ × M} {N : ℂ → S → ℕ∞}
    {q : ℂ × S} (h : (P.shift fun _ => R).TendstoAt Φ N q) :
    P.TendstoAt (fun x => raise R (Φ x)) N q := by
  obtain ⟨κ, hκ, hq, W, f, hW, hqW, hWκ, hf, hN⟩ := h
  refine ⟨κ, hκ, hq, W, f, hW, hqW, hWκ, ?_, hN⟩
  simp only [boxForm_raise]
  exact hf

/-- Moved points are on moved planes. -/
theorem PlugField.raise_mem_plane_iff {σ : ℂ} {p : ℝ × M} :
    raise R p ∈ F.plane σ ↔ p ∈ F.plane (σ - R) := by
  change exp (2 * π / T * (p.1 + R : ℝ)) * _ = _ ↔ exp (2 * π / T * p.1) * _ = exp _
  rw [ofReal_add, mul_add, exp_add, mul_sub, exp_sub, eq_div_iff (exp_ne_zero _), mul_right_comm]
  rfl

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {D ε : ℝ}
  {B E : ℂ → ℂ → ℕ∞} {x y : SymmetricProductSpace S g} {k : ℕ}

section Polynomials

variable {δ : ℝ} {η : ℂ → ℂ} {k₀ σ₀ w₀ : ℂ} {f : ℂ → Polynomial ℂ}
  (hf : HasPolynomials F B E (k + 1) δ η k₀ f) (hD : IsPlugDiagram a b c T) (hε : F.IsFine ε)
  (hx : ∀ p ∈ points x, p ∈ circleSet a ∩ circleSet b)
  (hB : ∀ q : ℂ × ℂ, (q.2, 2 - q.1.re) ∈ F.back.source → P.IsSteadyAt D (F.backMap q).2 ∧
    P.IsBoxAt F.backMap q ∧ P.TendstoAt F.backMap B q)
  (hE : ∀ q : ℂ × ℂ, ‖q.2‖ < F.short.radius → P.IsSteadyAt D (F.tubeMap q).2 ∧
    P.IsBoxAt F.tubeMap q ∧ P.TendstoAt F.tubeMap E q)
  (hn : ∀ s₁, ∀ᶠ n in atTop, ∀ s ∈ Ioo 0 s₁, IsNearLabel P F ε x (k + 1) n s)
  (hR : ∀ s < R, ∀ᶠ n in atTop, IsNearLabel P F ε y k n s)
  (hσ₀ : σ₀.im ∈ Ioo (5 / 2) (T + 1 / 2)) (h0 : B (2 + I * σ₀) w₀ ≠ 0)
include hf hD hε hx hB hE hn hR hσ₀ h0

/-- Near the short orbit the page has multiplicity one. -/
private theorem exists_tendstoAt_planeMap : ∃ (w : ℂ) (N : ℂ → ℂ → ℕ∞),
    P.TendstoAt (F.planeMap σ₀) N (w, 0) ∧ N w 0 = 1 := by
  have hπ : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hT : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith [hD.lt])
  obtain ⟨η', k', δ', hk', hδ', -, hη', hη0, hη1, -, hF⟩ :=
    F.exists_backMap_eq_tubeMap hD.closedBall_subset hD.lt hD.irrational
  -- a point of the page near the short orbit
  obtain ⟨q, hq0, hqδ, hq1, hq2, hqX⟩ : ∃ q, q ≠ 0 ∧ ‖q‖ < δ' ∧ η' q ≠ 0 ∧ deriv η' q ≠ 0 ∧
      ‖exp (-(2 * π * σ₀)) * η' q‖ < 1 := by
    have h1 := hη' 0 (mem_ball_self hδ')
    have h2 : ContinuousAt (fun q => ‖exp (-(2 * π * σ₀)) * η' q‖) 0 :=
      (h1.continuousAt.const_mul _).norm
    have h3 : ∀ᶠ q in 𝓝 0, ‖q‖ < δ' ∧ deriv η' q ≠ 0 ∧ ‖exp (-(2 * π * σ₀)) * η' q‖ < 1 :=
      (continuous_norm.continuousAt.eventually_lt_const (by simpa using hδ')).and
        ((h1.deriv.continuousAt.eventually_ne hη1).and (h2.eventually_lt_const (by simp [hη0])))
    obtain ⟨q, ⟨h4, h5⟩, h6, h7, h8⟩ := ((eventually_mem_nhdsWithin.and
      (h1.differentiableAt.hasDerivAt.eventually_ne (c := 0) hη1)).and
        (h3.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨q, h4, h6, h5, h7, h8⟩
  obtain ⟨L, hL, hL1, hLη⟩ := exists_analyticAt_exp_eq (hη' q (mem_ball_zero_iff.2 hqδ)) hq1 hq2
  -- the coordinates of the tube
  let Θ (x : ℂ × ℂ) : ℂ × ℂ := (I * (σ₀ + x.2 + L x.1⁻¹), k' * exp (-(2 * π / T) * L x.1⁻¹))
  have hLi : AnalyticAt ℂ (fun x : ℂ × ℂ => L x.1⁻¹) (q⁻¹, 0) :=
    hL.fun_comp_of_eq (analyticAt_fst.inv (inv_ne_zero hq0)) (inv_inv q)
  have hΘ : AnalyticAt ℂ Θ (q⁻¹, 0) :=
    (analyticAt_const.mul ((analyticAt_const.add analyticAt_snd).add hLi)).prod
      (analyticAt_const.mul (analyticAt_const.mul hLi).cexp)
  have hi : Function.Injective (fderiv ℂ Θ (q⁻¹, 0)) := by
    have h1 : HasDerivAt (fun w => L w⁻¹) (deriv L q * -((q⁻¹) ^ 2)⁻¹) q⁻¹ :=
      HasDerivAt.comp_of_eq (h₂ := L) q⁻¹ hL.differentiableAt.hasDerivAt
        (hasDerivAt_inv (inv_ne_zero hq0)) (inv_inv q).symm
    have h2 : deriv L q * -((q⁻¹) ^ 2)⁻¹ ≠ 0 := by simp [hL1, hq0]
    set m := deriv L q * -((q⁻¹) ^ 2)⁻¹
    have h3 : HasFDerivAt (fun x : ℂ × ℂ => L x.1⁻¹) (m • .fst ℂ ℂ ℂ) (q⁻¹, 0) :=
      HasDerivAt.comp_hasFDerivAt (h₂ := fun w => L w⁻¹) _ h1 hasFDerivAt_fst
    have h4 : HasFDerivAt Θ _ (q⁻¹, 0) :=
      (((hasFDerivAt_snd.const_add σ₀).add h3).const_mul I).prodMk
        ((h3.const_mul (-(2 * π / T) : ℂ)).cexp.const_mul k')
    rw [h4.fderiv, injective_iff_map_eq_zero]
    rintro ⟨v, v'⟩ hv
    obtain ⟨h5, h6⟩ : I * v' + I * (m * v) = 0 ∧ (k' = 0 ∨ (T : ℂ) = 0 ∨ m = 0 ∨ v = 0) := by
      simpa using hv
    obtain rfl : v = 0 := by tauto
    simpa using h5
  have hσ : σ₀.im ∈ Ioo (1 / 2) (T + 1 / 2) := ⟨by linarith [hσ₀.1], hσ₀.2⟩
  have he : F.planeMap σ₀ =ᶠ[𝓝 (q⁻¹, 0)] F.tubeMap ∘ Θ := by
    have h1 : Tendsto (fun x : ℂ × ℂ => x.1⁻¹) (𝓝 (q⁻¹, 0)) (𝓝 q) :=
      ((continuousAt_fst (p := (q⁻¹, (0 : ℂ)))).inv₀ (inv_ne_zero hq0)).trans_eq
        (congrArg 𝓝 (inv_inv q))
    have h2 : ContinuousAt (fun x : ℂ × ℂ => (σ₀ + x.2).im) (q⁻¹, 0) := by fun_prop
    filter_upwards [h1.eventually (hLη.and ((continuous_norm.continuousAt.eventually_lt_const
      hqδ).and (eventually_ne_nhds hq0))), h2.eventually_mem (isOpen_Ioo.mem_nhds
        (by rwa [add_zero] : (σ₀ + 0).im ∈ Ioo (1 / 2) (T + 1 / 2)))] with x hx hx'
    have h3 := (hF (σ₀ + x.2) (σ₀ + x.2 + L x.1⁻¹) x.1⁻¹ hx' hx.2.2 hx.2.1 (by
      rw [← hx.1, ← exp_add]
      ring_nf)).2
    rwa [inv_inv, show 2 * π * (σ₀ + x.2 - (σ₀ + x.2 + L x.1⁻¹)) / T = -(2 * π / T) * L x.1⁻¹ by
      ring] at h3
  set Z := σ₀ + L q with hZ
  have hZη : exp (-(2 * π * Z)) = exp (-(2 * π * σ₀)) * η' q := by
    rw [← hLη.self_of_nhds, ← exp_add, hZ]
    ring_nf
  obtain ⟨hW, hp⟩ := hF σ₀ Z q hσ hq0 hqδ hZη
  rw [show 2 * π * (σ₀ - Z) / T = -(2 * π / T) * L q by ring] at hW hp
  set W := k' * exp (-(2 * π / T) * L q)
  have hr := half_lt_self F.short.radius_pos
  have hΘp : Θ (q⁻¹, 0) = (I * Z, W) := by simp [Θ, Z, W]
  have hZ0 : 0 < Z.re := by
    rw [← hZη, norm_exp, Real.exp_lt_one_iff, neg_re, neg_lt_zero, ← ofReal_ofNat, ← ofReal_mul,
      re_ofReal_mul] at hqX
    exact pos_of_mul_pos_right hqX Real.two_pi_pos.le
  -- the page is a graph near this point
  let G (ζ : ℂ) : ℂ := k₀ * exp (2 * π * (σ₀ + I * ζ) / T)
  have hG (ζ : ℂ) : HasDerivAt G (G ζ * (2 * π * I / T)) ζ := by
    have h1 : HasDerivAt (fun ζ => 2 * π * (σ₀ + I * ζ) / T) (2 * π * (I * 1) / T) ζ :=
      ((((hasDerivAt_id ζ).const_mul I).const_add σ₀).const_mul (2 * π : ℂ)).div_const _
    refine (h1.cexp.const_mul k₀).congr_deriv ?_
    simp only [G]
    ring
  have hWG : W = G (I * Z) := by
    have h1 : F.tubeMap (I * Z, W) ∈ F.plane σ₀ := by
      rw [← hp, F.plane_eq_range hD.lt hσ₀]
      exact ⟨_, rfl⟩
    have h2 := (hf.tubeMap_mem_plane_iff (hW.trans hr)).1 h1
    have h3 : 2 * π * (σ₀ + I * (I * Z)) / T = 2 * π * σ₀ / T - 2 * π * Z / T := by
      linear_combination 2 * π * Z / T * I_mul_I
    simp only [G]
    rw [h3, exp_sub, ← h2]
    field_simp [hf.ne_zero, exp_ne_zero]
  have hE1 : ∀ᶠ ζ in 𝓝 (I * Z), E ζ (G ζ) = 1 := by
    have hI (ζ : ℂ) : I * (-I * ζ) = ζ := by linear_combination -ζ * I_mul_I
    have hI' : -I * (I * Z) = Z := by linear_combination -Z * I_mul_I
    filter_upwards [(by fun_prop : ContinuousAt (fun ζ => (-I * ζ).re) (I * Z)).eventually_const_lt
      (hI'.symm ▸ hZ0), (hG (I * Z)).continuousAt.norm.eventually_lt_const (hWG ▸ hW)] with ζ h1 h2
    have h3 := hf.short_eq_page hD.lt hε hx hB hE hn hR hσ₀ h0 h1 h2
    rwa [hI, if_neg (mul_ne_zero hf.ne_zero (exp_ne_zero _)), if_pos] at h3
    have h4 := (hf.tubeMap_mem_plane_iff (σ := σ₀) (Z := -I * ζ) (h2.trans hr)).2 (by
      rw [mul_left_comm, mul_div_cancel_left₀ _ hf.ne_zero, ← exp_add]
      ring_nf)
    rwa [hI] at h4
  obtain ⟨φ, hφ, -, hφE, hN⟩ := (hE (Θ (q⁻¹, 0)) (by
    rw [hΘp]
    exact hW.trans hr)).2.2.exists_comp hΘ hi he
  rw [hΘp, hWG] at hφ hφE
  refine ⟨q⁻¹, _, hN, ?_⟩
  have h0 : ∀ᶠ ζ in 𝓝 (I * Z), φ (ζ, G ζ) = 0 := by
    have h1 : Tendsto (fun ζ => (ζ, G ζ)) (𝓝 (I * Z)) (𝓝 (I * Z, G (I * Z))) :=
      continuousAt_id.prodMk (hG _).continuousAt
    filter_upwards [h1.eventually hφE, hE1] with ζ h2 h3
    by_contra h4
    exact one_ne_zero (h3.symm.trans (h2.trans (analyticOrderAt_eq_zero.2 (.inr h4))))
  have h1 := analyticOrderAt_eq_one hφ h0 (hφE.self_of_nhds.symm.trans hE1.self_of_nhds) (hG _)
    (by simp [G, hf.ne_zero, Real.pi_ne_zero, hT])
  rw [← hWG] at h1
  refine Eq.trans ?_ ((analyticOrderAt_comp_of_deriv_ne_zero (f := fun z => φ (z, W))
    (g := fun w => I * (σ₀ + w + L q)) (z₀ := 0) (by fun_prop) ?_).trans ?_)
  · simp [Θ, W, Function.comp_def]
  · have h2 : HasDerivAt (fun w => I * (σ₀ + w + L q)) (I * 1) 0 :=
      (((hasDerivAt_id 0).const_add σ₀).add_const (L q)).const_mul I
    simp [h2.deriv]
  · simpa [Z] using h1

/-- **The page has multiplicity one**: in coordinates across the planes the zeros of the solutions
tend to one plane, once. -/
theorem HasPolynomials.tendstoAt_planeMap {q : ℂ × ℂ}
    (hq : (σ₀ + q.2).im ∈ Ioo (5 / 2) (T + 1 / 2)) :
    P.TendstoAt (F.planeMap σ₀) (fun _ z => if z = 0 then 1 else 0) q := by
  let Θ (x : ℂ × ℂ) : ℂ × ℂ := (2 + I * (σ₀ + x.2), x.1)
  have hΘ (x : ℂ × ℂ) :
      HasFDerivAt Θ ((I • ContinuousLinearMap.snd ℂ ℂ ℂ).prod (.fst ℂ ℂ ℂ)) x :=
    (((hasFDerivAt_snd.const_add σ₀).const_mul I).const_add 2).prodMk hasFDerivAt_fst
  have hΘa (x : ℂ × ℂ) : AnalyticAt ℂ Θ x :=
    (analyticAt_const.add (analyticAt_const.mul (analyticAt_const.add analyticAt_snd))).prod
      analyticAt_fst
  -- at each point there is a limit, which is zero off the page
  have h1 (x : ℂ × ℂ) (hx' : (σ₀ + x.2).im ∈ Ioo (5 / 2) (T + 1 / 2)) : ∃ N,
      P.TendstoAt (F.planeMap σ₀) N x ∧ ∀ᶠ y in 𝓝 x, y.2 ≠ 0 → N y.1 y.2 = 0 := by
    obtain ⟨φ, hφ, -, hφB, hN⟩ := (hB (Θ x) (by
      simpa [Θ] using (F.mem_back_source_of_mem hx' hD.lt x.1).1)).2.2.exists_comp
        (Φ := F.planeMap σ₀) (hΘa x) (by
          rw [(hΘ x).fderiv, injective_iff_map_eq_zero]
          rintro ⟨v, v'⟩ hv
          simpa [and_comm] using hv) .rfl
    refine ⟨_, hN, ?_⟩
    have h1 : ContinuousAt (fun x : ℂ × ℂ => (σ₀ + x.2).im) x := by fun_prop
    filter_upwards [(hΘa x).continuousAt.eventually hφB, (hΘa x).continuousAt.eventually
      hφ.eventually_analyticAt, h1.eventually_mem (isOpen_Ioo.mem_nhds hx')] with y h2 h3 h4 h5
    have h6 := hf.back_eq_top_or_zero hD.lt hε hx hB hE hn hR hσ₀ h0 h4 y.1
    rw [if_neg (by simpa using h5)] at h6
    have h7 := ((h3.comp₂ analyticAt_const analyticAt_id).analyticOrderAt_eq_zero.1
      (h2.symm.trans h6) : φ (Θ y) ≠ 0)
    exact analyticOrderAt_eq_zero.2 (.inr h7)
  -- along the page the multiplicity is constant
  let A : Set ℂ := {w | ∃ N, P.TendstoAt (F.planeMap σ₀) N (w, 0) ∧ N w 0 = 1}
  have hA {w N} (hN : P.TendstoAt (F.planeMap σ₀) N (w, 0)) : w ∈ A ↔ N w 0 = 1 :=
    ⟨fun ⟨_, hN', h⟩ => (hN.eventually_eq hN').self_of_nhds.trans h, fun h => ⟨N, hN, h⟩⟩
  have h2 (w : ℂ) : w ∈ A := by
    obtain ⟨w', hw'⟩ := exists_tendstoAt_planeMap hf hD hε hx hB hE hn hR hσ₀ h0
    refine (IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun w => w ∈ A)
      ((IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_) w' w).mp hw'
    obtain ⟨N, hN, hN0⟩ := h1 (w, 0) (by simpa using hσ₀)
    filter_upwards [hN.isSheetCurveAt.eventually_eq hN0,
      (Continuous.prodMk_left (0 : ℂ)).continuousAt.eventually hN.eventually] with w' h2 h3
    exact propext ((hA h3).trans (h2 ▸ (hA hN).symm))
  obtain ⟨w, z⟩ := q
  obtain ⟨N, hN, hN0⟩ := h1 (w, z) hq
  refine hN.congr ?_
  obtain rfl | hz := eq_or_ne z 0
  · filter_upwards [hN0, continuousAt_fst.eventually (hN.isSheetCurveAt.eventually_eq hN0)]
      with x h3 h4
    split_ifs with h5
    · rw [h5, h4, (hA hN).1 (h2 w)]
    · exact h3 h5
  · filter_upwards [hN0, continuousAt_snd.eventually_ne hz] with x h3 h4
    rw [if_neg h4, h3 h4]

end Polynomials

variable [RiemannSurface S] {A : Set M} {N : ℂ → S → ℕ∞}

open Classical in
/-- **One page outside the plug**: let solutions for one field be near a generator at early and at
late times, with one point more of the short orbit at late times, and let their spinors be small at
bounded times at some points outside the plug. Then outside the plug their zeros tend to one page,
with multiplicity one. Close to the short orbit there are only `k` times this orbit and the page. -/
theorem HasFieldLimit.exists_plane (hD : IsPlugDiagram a b c T) (h : IsFieldSequence F A ε D P)
    (hL : HasFieldLimit P F ε N B E) {ε₁ : ℝ} (hF : F.IsFine ε₁)
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) (hk : (k + 1 : ℕ) < T)
    (hn : ∀ s, ∀ᶠ n in atTop, ∀ t ∈ Ioo R s, IsNearLabel P F ε₁ x (k + 1) n t)
    (hn' : ∀ s < -R, ∀ᶠ n in atTop, IsNearLabel P F ε₁ y k n s)
    (ht : ∃ᶠ n in atTop, ∃ t ∈ Icc (-R) R, ∃ z ∈ F.slab (11 / 4) (13 / 4), ε₁ ≤ ‖F.winding z‖ ∧
      (t, z) ∈ P.smallSet n) :
    ∃ σ₀ : ℂ, σ₀.im ∈ Icc (11 / 4) (13 / 4) ∧
      (∀ σ : ℂ, σ.im ∈ Ioo (5 / 2) (T + 1 / 2) →
        ∀ w, B (2 + I * σ) w = if σ = σ₀ then ⊤ else 0) ∧
      (∀ q : ℂ × ℂ, (σ₀ + q.2).im ∈ Ioo (5 / 2) (T + 1 / 2) →
        P.TendstoAt (F.planeMap σ₀) (fun _ z => if z = 0 then 1 else 0) q) ∧
      ∃ r > 0, ∃ S₁ : ℝ, ∀ Z w : ℂ, ‖w‖ < F.short.radius / 2 → ‖w‖ < r ∨ S₁ < |Z.re| →
        E (I * Z) w = if w = 0 then (k : ℕ∞) else
          if F.tubeMap (I * Z, w) ∈ F.plane σ₀ then 1 else 0 := by
  have hT := hD.lt
  -- there is a point of the limit outside the plug
  obtain ⟨σ₀, w₀, hσ, h0⟩ : ∃ σ₀ w₀ : ℂ, σ₀.im ∈ Icc (11 / 4) (13 / 4) ∧ B (2 + I * σ₀) w₀ ≠ 0 := by
    by_contra! h1
    refine ht ((PathSequence.eventually_forall_notMem (isCompact_Icc.prod
      ((F.isCompact_slab (11 / 4) (13 / 4)).inter_right (isClosed_le continuous_const
        F.contMDiff_winding.continuous.norm))) ?_).mono
          fun n hn ⟨t, ht, z, hz, hz0, hzt⟩ => hn (t, z) ⟨ht, hz, hz0⟩ hzt)
    rintro ⟨t, z⟩ ⟨-, hz, hz0⟩
    obtain ⟨⟨w, t'⟩, hq, ht', rfl⟩ := F.exists_back_eq hT (by norm_num) (by linarith) hz
      (norm_pos_iff.1 (hF.pos.trans_le hz0))
    set σ : ℂ := (t + F.backHeight w : ℝ) + t' * I with hσ
    have h2 : σ.re = t + F.backHeight w ∧ σ.im = t' := by simp [hσ]
    have h3 : F.backMap (2 + I * σ, w) = (t, F.back (w, t')) := by
      rw [F.backMap_eq, h2.1, h2.2, add_sub_cancel_right]
    have h4 : (w, 2 - (2 + I * σ).re) ∈ F.back.source := by simpa [h2.2] using hq
    rw [← h3]
    exact ((hL.back (2 + I * σ, w) h4).eq_zero_iff (h.isSteadyAt (h.backMap_notMem h4))
      (h.isBoxAt_backMap h4).map_nhds).1 (h1 σ w (h2.2 ▸ ht'))
  refine ⟨σ₀, hσ, ?_⟩
  have hσ₀ : (σ₀ - R).im ∈ Ioo (5 / 2) (T + 1 / 2) := by
    rw [sub_im, ofReal_im, sub_zero]
    constructor <;> linarith [hσ.1, hσ.2]
  -- the times are moved such that the solutions are near the last generator at positive times
  have hS := hL.shift R
  have hnS (s₁ : ℝ) : ∀ᶠ n in atTop, ∀ s ∈ Ioo 0 s₁,
      IsNearLabel (P.shift fun _ => R) F ε₁ x (k + 1) n s :=
    (hn (s₁ + R)).mono fun n hn s hs => isNearLabel_shift_iff.2
      (hn _ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hBS (q : ℂ × ℂ) (hq : (q.2, 2 - q.1.re) ∈ F.back.source) :=
    And.intro ((h.isSteadyAt (h.backMap_notMem hq)).shift R)
      (And.intro (h.isBoxAt_backMap hq) (hS.back q hq))
  have hES (q : ℂ × ℂ) (hq : ‖q.2‖ < F.short.radius) :=
    And.intro ((h.isSteadyAt (h.tubeMap_notMem hq)).shift R)
      (And.intro (h.isBoxAt_tubeMap hq) (hS.short q hq))
  have hnS' (s : ℝ) (hs : s < -R - R) :
      ∀ᶠ n in atTop, IsNearLabel (P.shift fun _ => R) F ε₁ y k n s :=
    (hn' (s + R) (by linarith)).mono fun n hn => isNearLabel_shift_iff.2 hn
  obtain ⟨δ, η, k₀, f, hf⟩ := exists_hasPolynomials hD hF hx hk hBS hES hnS
  have hσR (σ : ℂ) : 2 + I * (σ - R) + R * I = 2 + I * σ := by ring
  have hx' (p) (hp : p ∈ points x) := mem_circleSet_of_mem_points hx hp
  have h0' : B (2 + I * (σ₀ - R) + R * I) w₀ ≠ 0 := by rwa [hσR]
  refine ⟨fun σ hσ w => ?_, fun q hq => ?_, ?_⟩
  · have h1 := hf.back_eq_top_or_zero hT hF hx' hBS hES hnS hnS' hσ₀ h0' (σ := σ - R)
      (by simpa using hσ) w
    simpa only [hσR, sub_left_inj] using h1
  · have h1 := (hf.tendstoAt_planeMap hD hF hx' hBS hES hnS hnS' hσ₀ h0' (q := q)
      (by simpa using hq)).of_shift
    have h2 : (fun x => raise R (F.planeMap (σ₀ - R) x)) = F.planeMap σ₀ := funext fun x => by
      rw [F.planeMap_eq, F.planeMap_eq]
      simp [raise]
      ring
    rwa [h2] at h1
  · obtain ⟨r, hr, S₁, h1⟩ := hf.exists_forall_short_eq_page hT hF hx' hBS hES hnS hnS' hσ₀ h0'
    refine ⟨r, hr, S₁ + |R|, fun Z w hw hw' => ?_⟩
    have h2 := h1 (Z - R) w hw (hw'.imp_right fun h => by
      rw [sub_re, ofReal_re]
      linarith [abs_sub_abs_le_abs_sub Z.re R])
    have h3 : I * (Z - R) + R * I = I * Z := by ring
    have h4 : raise R (F.tubeMap (I * (Z - R), w)) = F.tubeMap (I * Z, w) := by
      simp [PlugField.tubeMap, raise]
    rwa [h3, ← F.raise_mem_plane_iff, h4] at h2

end SeibergWitten.HeegaardPlug
