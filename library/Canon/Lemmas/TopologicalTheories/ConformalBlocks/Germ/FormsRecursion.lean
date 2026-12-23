/-
Series of forms across a node from the forms with one pole.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Field
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.FormsSeries
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.Recursion

/-!
# The series of a form across a node

From forms with one pole at the marked points, without periods and with geometrically bounded
coefficients, the recursion across a node gives for each of them a series of forms: the order zero
is the form, the further orders have poles only at the branches, growing linearly in the order, and
their coefficients at the two branches cancel as those of a form on the band do.

## Main definitions

* `FarTopology.ConformalBlocks.IsPoleBasis`: the forms with one pole and their bounds.
* `FarTopology.ConformalBlocks.seriesRate`: the rate of the series.

## Main results

* `FarTopology.ConformalBlocks.IsPoleBasis.exists_formSeries`: the series.
-/

noncomputable section

open BordismB CFT Filter Metric Set AlgebraicTopology
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {κ : Type*}

/-- Smaller radii are disc radii. -/
theorem IsDiscRadius.of_le {P : InsertionData X κ} {r ρ : ℝ}
    (h : IsDiscRadius P r) (hρ : 0 < ρ) (hρr : ρ ≤ r) : IsDiscRadius P ρ :=
  have hsub : closedBall (0 : ℂ) (2 * ρ) ⊆ closedBall 0 (2 * r) :=
    closedBall_subset_closedBall (by linarith)
  ⟨hρ, fun j => hsub.trans (h.subset_target j),
    fun i j hij => (h.disjoint i j hij).mono (image_mono hsub) (image_mono hsub)⟩

/-- The rate of the series of forms across a node. -/
def seriesRate (r M R : ℝ) : ℝ :=
  4 * R ^ 2 * (1 + 2 * M) * (1 + r) + r⁻¹

variable {S : BordismB.ClosedOrientedManifold 2} [ChartedSpace ℂ S.carrier]
  [RiemannSurface S.carrier] {κ : Type*} [Fintype κ]

open Classical in
/-- Forms `η i n` without periods, holomorphic off the points, with the expansions `a i n`, whose
one polar term is that of degree `-(n + 2)` at the point `i`, with bounds geometric in `n`. -/
structure IsPoleBasis (L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1))
    (P : InsertionData S.carrier κ) (r M R : ℝ) (η : κ → ℕ → CovectorField S.carrier)
    (a : κ → ℕ → κ → LaurentSeries ℂ) : Prop where
  /-- The radius is a disc radius. -/
  disc : IsDiscRadius P r
  /-- The bound is not negative. -/
  nonneg : 0 ≤ M
  /-- The rate is at least one. -/
  one_le : 1 ≤ R
  /-- The forms are holomorphic off the points. -/
  holomorphic : ∀ i n, IsHolomorphicFormOn (η i n) (range P.point)ᶜ
  /-- They have no periods. -/
  periods : ∀ i n, HasZeroPeriods S (η i n) (range P.point)ᶜ L
  /-- They have the expansions. -/
  expansion : ∀ i n j, IsFormExpansion (η i n) (P.coord j) (a i n j)
  /-- The one polar term. -/
  polar : ∀ i n j (k : ℤ), k < 0 →
    (a i n j).coeff k = if j = i ∧ k = -((n : ℤ) + 2) then 1 else 0
  /-- The growth of the coefficients. -/
  growth : ∀ i n j (k : ℤ), ‖(a i n j).coeff k‖ ≤ M * R ^ (n + k.natAbs)
  /-- The bounds off the discs. -/
  bound : ∀ y ∈ discExterior P r, ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.carrier, ∃ U ∈ 𝓝 y,
    U ⊆ e.source ∧ ∃ A : ℝ, ∀ i n, ∀ z ∈ U, ∀ v : TangentSpace (𝓡 2) z,
      ‖η i n z v‖ ≤ A * R ^ n * ‖coordinateDifferential e z v‖

namespace IsPoleBasis

variable {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)} {P : InsertionData S.carrier κ}
  {r M R : ℝ} {η : κ → ℕ → CovectorField S.carrier} {a : κ → ℕ → κ → LaurentSeries ℂ}
  (h : IsPoleBasis L P r M R η a) (hC : HasRegularCharts S.carrier)

include h hC

/-- **On the circle of a disc the coefficients are geometrically bounded.** -/
theorem exists_sphere_bound (j : κ) :
    ∃ C : ℝ, ∀ i n, ∀ w ∈ sphere (0 : ℂ) r, ‖discCoefficient (a i n j) w‖ ≤ C * R ^ n := by
  set φ := P.coord j
  have hr := h.disc.pos
  have hR : 0 ≤ R := zero_le_one.trans h.one_le
  have hsub : sphere (0 : ℂ) r ⊆ ball (0 : ℂ) (2 * r) := fun w hw => mem_ball_zero_iff.2
    (by rw [mem_sphere_zero_iff_norm.1 hw]; linarith)
  refine (isCompact_sphere (0 : ℂ) r).induction_on
    (p := fun A => ∃ C : ℝ, ∀ i n, ∀ w ∈ A, ‖discCoefficient (a i n j) w‖ ≤ C * R ^ n)
    ⟨0, fun i n w hw => hw.elim⟩
    (fun A B hAB ⟨C, hC⟩ => ⟨C, fun i n w hw => hC i n w (hAB hw)⟩)
    (fun A B ⟨C, h1⟩ ⟨C', h2⟩ => ⟨max C C', fun i n w hw => ?_⟩) fun w hw => ?_
  · rcases hw with hw | hw
    · exact (h1 i n w hw).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hR n))
    · exact (h2 i n w hw).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hR n))
  have hwt : w ∈ φ.target := h.disc.subset_target j (ball_subset_closedBall (hsub hw))
  have hy : φ.symm w ∈ discExterior P r := by
    intro hm
    obtain ⟨i, v, hv, hvw⟩ := mem_iUnion.1 hm
    have hv2 : v ∈ closedBall (0 : ℂ) (2 * r) :=
      ball_subset_closedBall (ball_subset_ball (by linarith) hv)
    rcases eq_or_ne i j with rfl | hij
    · rw [φ.symm.injOn (h.disc.subset_target i hv2) hwt hvw] at hv
      linarith [mem_ball_zero_iff.1 hv, mem_sphere_zero_iff_norm.1 hw]
    · exact (h.disc.disjoint i j hij).le_bot
        ⟨⟨v, hv2, hvw⟩, ⟨w, ball_subset_closedBall (hsub hw), rfl⟩⟩
  obtain ⟨e, he, U, hU, hUs, A, hA⟩ := h.bound _ hy
  have hyφ : φ.symm w ∈ φ.source := φ.map_target hwt
  -- the differential of one coordinate against the other
  obtain ⟨g, hg, hge⟩ :=
    (isHolomorphicFormOn_coordinateDifferential hC e.open_source fun x hx =>
      ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hx)
        ).mdifferentiableAt (by simp)).exists_analyticAt e.open_source (P.2 j).1
      ⟨hyφ, hUs (mem_of_mem_nhds hU)⟩
  rw [φ.right_inv hwt] at hg
  have hev : ∀ᶠ x in 𝓝 w, x ∈ ball (0 : ℂ) (2 * r) ∧ φ.symm x ∈ U ∧
      (∀ v, coordinateDifferential e (φ.symm x) v =
        g (φ (φ.symm x)) * coordinateDifferential φ (φ.symm x) v) ∧ ‖g x‖ < ‖g w‖ + 1 := by
    have hc := φ.continuousAt_symm hwt
    exact (isOpen_ball.eventually_mem (hsub hw)).and ((hc.eventually hU).and
      ((hc.eventually hge).and (hg.continuousAt.norm.eventually_lt_const (lt_add_one _))))
  refine ⟨_, mem_nhdsWithin_of_mem_nhds hev, |A| * (‖g w‖ + 1) + M,
    fun i n x ⟨hx, hxU, hxe, hxg⟩ => ?_⟩
  by_cases hx0 : x = 0
  · -- the value of the series at the centre
    subst hx0
    rw [discCoefficient, tsum_eq_single 0 fun k hk => by rw [zero_zpow k hk, mul_zero], zpow_zero,
      mul_one]
    refine (h.growth i n j 0).trans ?_
    rw [Int.natAbs_zero, add_zero]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (pow_nonneg hR n)
  have hxt : x ∈ φ.target := h.disc.subset_target j (ball_subset_closedBall hx)
  have hxφ : φ.symm x ∈ φ.source := φ.map_target hxt
  obtain ⟨v, hv⟩ := hC.exists_eq_one (P.2 j).1 hxφ
  have h1 := hA i n _ hxU v
  rw [(disc_spec_of_isFormExpansion hC h.disc (h.holomorphic i n) (h.expansion i n j) hx hx0).2.2 v,
    hxe v, φ.right_inv hxt, hv, mul_one, mul_one] at h1
  refine h1.trans ?_
  calc A * R ^ n * ‖g x‖ ≤ |A| * R ^ n * (‖g w‖ + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self A) (pow_nonneg hR n)) hxg.le
          (norm_nonneg _) (by positivity)
    _ ≤ _ := by nlinarith [pow_nonneg hR n, h.nonneg]

/-- **The bounds off smaller discs.** -/
theorem exists_bound {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r) {y : S.carrier}
    (hy : y ∈ discExterior P ρ) :
    ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.carrier, ∃ U ∈ 𝓝 y, U ⊆ e.source ∧ ∃ A : ℝ, 0 ≤ A ∧
      ∀ i n, ∀ z ∈ U, ∀ v : TangentSpace (𝓡 2) z,
        ‖η i n z v‖ ≤ A * (R * (2 * r / ρ)) ^ n * ‖coordinateDifferential e z v‖ := by
  have hr := h.disc.pos
  have hR : 0 ≤ R := zero_le_one.trans h.one_le
  have hq : (1 : ℝ) ≤ 2 * r / ρ := (one_le_div hρ).2 (by linarith)
  by_cases hd : y ∈ discExterior P r
  · obtain ⟨e, he, U, hU, hUs, A, hA⟩ := h.bound y hd
    refine ⟨e, he, U, hU, hUs, |A|, abs_nonneg A, fun i n z hz v => (hA i n z hz v).trans ?_⟩
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact mul_le_mul (le_abs_self A) (pow_le_pow_left₀ hR (le_mul_of_one_le_right hR hq) n)
      (pow_nonneg hR n) (abs_nonneg A)
  obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 (not_not.1 hd)
  obtain ⟨C, hC'⟩ := h.exists_sphere_bound hC j
  set φ := P.coord j
  have hwρ : ρ ≤ ‖w‖ := le_of_not_gt fun hlt =>
    hy (mem_iUnion.2 ⟨j, w, mem_ball_zero_iff.2 hlt, rfl⟩)
  obtain ⟨q, hwq, hqr⟩ := exists_between (mem_ball_zero_iff.1 hw)
  set V : Set ℂ := {v | ρ / 2 < ‖v‖} ∩ ball 0 q
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter isOpen_ball
  have hV2 : V ⊆ ball (0 : ℂ) (2 * r) := fun v hv => ball_subset_ball (by linarith) hv.2
  have hVt : V ⊆ φ.target :=
    hV2.trans (ball_subset_closedBall.trans (h.disc.subset_target j))
  refine ⟨φ, (P.2 j).1, φ.symm '' V, (φ.symm.isOpen_image_of_subset_source hV hVt).mem_nhds
    (mem_image_of_mem _ ⟨show ρ / 2 < ‖w‖ by linarith, mem_ball_zero_iff.2 hwq⟩), ?_,
    |C| / (1 - q / r) * (2 * r / ρ) ^ 2, ?_, fun i n z hz v => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact φ.map_target (hVt hx)
  · exact mul_nonneg (div_nonneg (abs_nonneg C)
      (sub_nonneg.2 ((div_le_one hr).2 hqr.le))) (sq_nonneg _)
  · obtain ⟨x, hx, rfl⟩ := hz
    have hx0 : x ≠ 0 := fun h0 => by
      have h1 : ρ / 2 < ‖x‖ := hx.1
      rw [h0, norm_zero] at h1
      linarith
    have hspec := fun (u : ℂ) (hu : u ∈ ball (0 : ℂ) (2 * r)) (hu0 : u ≠ 0) =>
      disc_spec_of_isFormExpansion hC h.disc (h.holomorphic i n) (h.expansion i n j) hu hu0
    have hexp : (a i n j).IsExpansionAtZero (discCoefficient (a i n j)) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) (mul_pos two_pos hr)),
        self_mem_nhdsWithin] with u hu (hu0 : u ≠ 0)
      exact (hspec u hu hu0).1.hasSum
    have hcoef : ∀ k : ℤ, ‖(a i n j).coeff k‖ ≤ |C| * R ^ n * r ^ (-k) :=
      hexp.norm_coeff_le hr
        (fun u hu hu0 => (hspec u (closedBall_subset_ball (by linarith) hu) hu0).2.1)
        fun u hu => (hC' i n u hu).trans
          (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hR n))
    have hlow : ∀ k < -((n + 2 : ℕ) : ℤ), (a i n j).coeff k = 0 := fun k hk => by
      rw [h.polar i n j k (by omega), if_neg (by omega)]
    have hF := norm_le_of_hasSum hr hlow hcoef (hspec x (hV2 hx) hx0).1.hasSum
      (l := ρ / (2 * r)) (u := q / r) (by positivity)
      (by rw [div_le_div_iff₀ (by positivity) hr]; nlinarith [show ρ / 2 < ‖x‖ from hx.1])
      (div_le_div_of_nonneg_right (mem_ball_zero_iff.1 hx.2).le hr.le) ((div_lt_one hr).2 hqr)
    rw [(hspec x (hV2 hx) hx0).2.2 v, norm_mul]
    refine mul_le_mul_of_nonneg_right ((hF.trans_eq ?_)) (norm_nonneg _)
    rw [inv_div, mul_pow]
    ring

omit [Fintype κ] hC in
/-- The rate exceeds twice the square of the rate of the forms, and the inverse radius. -/
theorem seriesRate_spec :
    1 ≤ seriesRate r M R ∧ r⁻¹ ≤ seriesRate r M R ∧
      R * R * (1 + 2 * M) ≤ seriesRate r M R ∧
      R * (R * (4 * r * seriesRate r M R ^ 2)) * (1 + 2 * M) ≤ seriesRate r M R ^ 4 := by
  set T := seriesRate r M R with hT
  have hr := h.disc.pos
  have hR := h.one_le
  have h2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have h3 : (1 : ℝ) ≤ 1 + 2 * M := by linarith [h.nonneg]
  have hri : 0 ≤ r⁻¹ := inv_nonneg.2 hr.le
  have h4 : R ^ 2 * (1 + 2 * M) * (4 * r) ≤ T ∧ R ^ 2 * (1 + 2 * M) * 1 ≤ T := by
    rw [hT, seriesRate]
    have h0 : 0 ≤ R ^ 2 * (1 + 2 * M) := by positivity
    constructor <;> nlinarith [mul_nonneg h0 hr.le]
  have hT1 : 1 ≤ T := le_trans (by nlinarith) h4.2
  have hM := h.nonneg
  have h5 : (0 : ℝ) ≤ 4 * R ^ 2 * (1 + 2 * M) * (1 + r) := by positivity
  refine ⟨hT1, by rw [hT, seriesRate]; linarith, le_trans (by nlinarith) h4.2, ?_⟩
  calc R * (R * (4 * r * T ^ 2)) * (1 + 2 * M) = R ^ 2 * (1 + 2 * M) * (4 * r) * T ^ 2 := by ring
    _ ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right h4.1 (sq_nonneg T)
    _ ≤ T ^ 4 := by nlinarith [pow_nonneg (zero_le_one.trans hT1) 3]

omit [Fintype κ] hC in
/-- The radius on which the series converge is a disc radius. -/
theorem isDiscRadius_small : IsDiscRadius P (2 * seriesRate r M R ^ 2)⁻¹ ∧
    (2 * seriesRate r M R ^ 2)⁻¹ ≤ r := by
  obtain ⟨h1, h2, -⟩ := h.seriesRate_spec
  have hT : 0 < seriesRate r M R := one_pos.trans_le h1
  have hle : (2 * seriesRate r M R ^ 2)⁻¹ ≤ r := by
    rw [inv_le_comm₀ (by positivity) h.disc.pos]
    nlinarith
  exact ⟨h.disc.of_le (by positivity) hle, hle⟩

/-- **The series of a form across a node.**  For the form of order `n + 2` at a point `i` off the
branches `b` the recursion gives a series with order zero that form, with the other orders polar
only at the branches, and with coefficients there which cancel; no order has periods. -/
theorem exists_formSeries (hs : ∀ φ ∈ atlas ℂ S.carrier,
      ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ φ φ.source)
    {b : Bool → κ} (hb : b false ≠ b true) {e s : κ → ℕ} (he₁ : ∀ x, e (b x) = 1)
    {i : κ} (hi : ∀ x, i ≠ b x) (n : ℕ)
    (he₀ : ∀ j, (∀ x, j ≠ b x) → e j = 0 ∧ s j = n + 1) :
    ∃ (u : ℕ → CovectorField S.carrier) (d : ℕ → κ → LaurentSeries ℂ),
      IsFormSeries P (2 * seriesRate r M R ^ 2)⁻¹ e s (M * R ^ n) (seriesRate r M R) u d ∧
        u 0 = η i n ∧ d 0 = a i n ∧
        (∀ k, HasZeroPeriods S (u k) (range P.point)ᶜ L) ∧
        (∀ i' j' : ℕ, branchCoeff (fun k => d k (b false)) i' j' +
          branchCoeff (fun k => d k (b true)) j' i' = 0) ∧
        ∀ k, 1 ≤ k → ∀ j, (∀ x, j ≠ b x) → ∀ l : ℤ, l < 0 → (d k j).coeff l = 0 := by
  classical
  obtain ⟨hT1, hTr, hT2, hT4⟩ := h.seriesRate_spec
  set T := seriesRate r M R
  obtain ⟨hdisc, hρr⟩ := h.isDiscRadius_small
  have hR : 0 < R := one_pos.trans_le h.one_le
  have hM := h.nonneg
  have hbne : ∀ {x y : Bool}, b x = b y → x = y := fun {x y} hxy => by
    cases x <;> cases y <;> first | rfl | exact absurd hxy hb | exact absurd hxy.symm hb
  let W := CovectorField S.carrier × (κ → LaurentSeries ℂ)
  let cf : κ → ℤ → W →ₗ[ℂ] ℂ := fun j l =>
    { toFun := fun x => (x.2 j).coeff l
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ev : (z : S.carrier) → TangentSpace (𝓡 2) z → W →ₗ[ℂ] ℂ := fun z v =>
    { toFun := fun x => x.1 z v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let c : Bool → ℤ → W →ₗ[ℂ] ℂ := fun x l => cf (b x) (l - 1)
  let E : Bool → ℕ → W := fun x N => (η (b x) (N - 1), a (b x) (N - 1))
  set σ : ℂ := ((R : ℂ) ^ n)⁻¹
  have hσ : ‖σ‖ = (R ^ n)⁻¹ := by
    simp only [σ, norm_inv, norm_pow, Complex.norm_of_nonneg hR.le]
  let u₀ : W := (σ • η i n, σ • a i n)
  obtain ⟨v, hv0, hmatch, -, hspan, hgrow⟩ := exists_oneNodeSeries c E u₀
    (fun x' x N hN l hl => by
      show (a (b x) (N - 1) (b x')).coeff (l - 1) = _
      rw [h.polar _ _ _ _ (by omega)]
      refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨hbne h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1 ▸ rfl, by omega⟩⟩
        rfl rfl)
    (fun x l hl => by
      show (σ • a i n (b x)).coeff (-(l : ℤ) - 1) = 0
      rw [HahnSeries.coeff_smul, h.polar _ _ _ _ (by omega), if_neg fun hh => hi x hh.1.symm,
        smul_zero])
  have hG := hgrow (M := M) (ρ := R) (R := R) hM hR hR
  have hco : ∀ (j : κ) (l : ℤ) x (N : ℕ), 1 ≤ N →
      ‖cf j l (E x N)‖ ≤ M * R ^ l.natAbs * R ^ N := fun j l x N hN => by
    show ‖(a (b x) (N - 1) j).coeff l‖ ≤ _
    refine (h.growth _ _ j l).trans ?_
    rw [mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one_le (by omega)) hM
  have hco0 : ∀ (j : κ) (l : ℤ), ‖cf j l u₀‖ ≤ M * R ^ l.natAbs := fun j l => by
    show ‖(σ • a i n j).coeff l‖ ≤ _
    rw [HahnSeries.coeff_smul, smul_eq_mul, norm_mul, hσ, inv_mul_le_iff₀ (pow_pos hR n)]
    refine (h.growth i n j l).trans_eq ?_
    ring
  have hG' := hG
    (fun x l hl => (hco0 _ _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one_le (by omega)) hM))
    (fun x l x' N hl hN => (hco _ _ _ _ hN).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one_le (by omega)) hM) (by positivity)))
  set U : ℕ → W := fun k => ((R : ℂ) ^ n) • v k with hU
  have hU0 : U 0 = (η i n, a i n) := by
    have hne : (R : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hR.ne')
    show (R : ℂ) ^ n • v 0 = _
    rw [hv0]
    refine Prod.ext ?_ ?_
    · show (R : ℂ) ^ n • σ • η i n = η i n
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
    · show (R : ℂ) ^ n • σ • a i n = a i n
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  -- what is true of the forms with one pole and is linear
  let Good : ℕ → W → Prop := fun k x => IsHolomorphicFormOn x.1 (range P.point)ᶜ ∧
    HasZeroPeriods S x.1 (range P.point)ᶜ L ∧ (∀ j, IsFormExpansion x.1 (P.coord j) (x.2 j)) ∧
    (∀ j, ∀ l : ℤ, l < -((e j * k + s j + 1 : ℕ) : ℤ) → (x.2 j).coeff l = 0) ∧
    (∀ j, (x.2 j).coeff (-1) = 0) ∧
    (1 ≤ k → ∀ j, (∀ y, j ≠ b y) → ∀ l : ℤ, l < 0 → (x.2 j).coeff l = 0)
  have hgood : ∀ k, Good k (U k) := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hU0]
      refine ⟨h.holomorphic i n, h.periods i n, h.expansion i n, fun j l hl => ?_, fun j => ?_,
        fun h0 => absurd h0 (by omega)⟩
      · rw [h.polar i n j l (by omega), if_neg ?_]
        rintro ⟨hji, hl'⟩
        subst hji
        rw [(he₀ j hi).1, (he₀ j hi).2] at hl
        omega
      · rw [h.polar i n j (-1) (by omega), if_neg fun hh => by omega]
    refine Submodule.span_induction (p := fun x _ => Good k x) ?_ ?_ ?_ ?_
      (Submodule.smul_mem _ _ (hspan k hk))
    · intro x hx
      obtain ⟨y, N, hN, rfl⟩ : ∃ y, ∃ N ∈ Finset.Icc 1 k, E y N = x := by
        rcases hx with ⟨N, hN, hh⟩ | ⟨N, hN, hh⟩
        exacts [⟨_, N, Finset.mem_coe.1 hN, hh⟩, ⟨_, N, Finset.mem_coe.1 hN, hh⟩]
      rw [Finset.mem_Icc] at hN
      refine ⟨h.holomorphic _ _, h.periods _ _, h.expansion _ _, fun j l hl => ?_, fun j => ?_,
        fun _ j hj l hl => ?_⟩
      · show (a (b y) (N - 1) j).coeff l = 0
        rw [h.polar _ _ _ _ (by omega), if_neg ?_]
        rintro ⟨rfl, hl'⟩
        rw [he₁] at hl
        have := hN.1
        have := hN.2
        omega
      · show (a (b y) (N - 1) j).coeff (-1) = 0
        rw [h.polar _ _ _ _ (by omega), if_neg fun hh => by omega]
      · show (a (b y) (N - 1) j).coeff l = 0
        rw [h.polar _ _ _ _ hl, if_neg fun hh => hj y hh.1]
    · exact ⟨isHolomorphicFormOn_zero _, fun _ _ _ _ _ => intervalIntegral.integral_zero,
        fun j => IsFormExpansion.zero _, fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ _ _ => rfl⟩
    · intro x y _ _ ⟨x1, x2, x3, x4, x5, x6⟩ ⟨y1, y2, y3, y4, y5, y6⟩
      refine ⟨x1.add y1, fun q hq γ hγ hr => ?_, fun j => (x3 j).add (y3 j), fun j l hl => ?_,
        fun j => ?_, fun hk' j hj l hl => ?_⟩
      · have hO : IsOpen (range P.point)ᶜ := (finite_range P.point).isClosed.isOpen_compl
        show pathIntegral (x.1 + y.1) γ = 0
        rw [pathIntegral_add (x1.continuous_velocity hC hs hO hγ.1 hr)
          (y1.continuous_velocity hC hs hO hγ.1 hr), x2 q hq γ hγ hr, y2 q hq γ hγ hr, add_zero]
      · show (x.2 j + y.2 j).coeff l = 0
        rw [HahnSeries.coeff_add, x4 j l hl, y4 j l hl, add_zero]
      · show (x.2 j + y.2 j).coeff (-1) = 0
        rw [HahnSeries.coeff_add, x5 j, y5 j, add_zero]
      · show (x.2 j + y.2 j).coeff l = 0
        rw [HahnSeries.coeff_add, x6 hk' j hj l hl, y6 hk' j hj l hl, add_zero]
    · intro q x _ ⟨x1, x2, x3, x4, x5, x6⟩
      refine ⟨x1.const_smul q, x2.const_smul q, fun j => (x3 j).smul q, fun j l hl => ?_,
        fun j => ?_, fun hk' j hj l hl => ?_⟩
      · show (q • x.2 j).coeff l = 0
        rw [HahnSeries.coeff_smul, x4 j l hl, smul_zero]
      · show (q • x.2 j).coeff (-1) = 0
        rw [HahnSeries.coeff_smul, x5 j, smul_zero]
      · show (q • x.2 j).coeff l = 0
        rw [HahnSeries.coeff_smul, x6 hk' j hj l hl, smul_zero]
  have hnorm : ∀ (F : W →ₗ[ℂ] ℂ) k, ‖F (U k)‖ = R ^ n * ‖F (v k)‖ := fun F k => by
    simp only [hU, map_smul, smul_eq_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hR.le]
  refine ⟨fun k => (U k).1, fun k => (U k).2, ⟨hdisc, hT1, ?_, fun k => (hgood k).1,
    fun k => (hgood k).2.2.1, fun k => (hgood k).2.2.2.2.1, fun j => ?_,
    fun k => (hgood k).2.2.2.1, fun k j l => ?_, fun y hy => ?_⟩, congrArg Prod.fst hU0,
    congrArg Prod.snd hU0, fun k => (hgood k).2.1, fun i' j' => ?_,
    fun k hk => (hgood k).2.2.2.2.2 hk⟩
  · show 2 * (2 * T ^ 2)⁻¹ * T ^ 2 ≤ 1
    have : T ≠ 0 := (one_pos.trans_le hT1).ne'
    field_simp
    rfl
  · by_cases hj : ∀ x, j ≠ b x
    · rw [(he₀ j hj).1]; exact zero_le_one
    · obtain ⟨x, hx⟩ := not_forall_not.1 hj
      rw [hx, he₁]
  · refine (hnorm (cf j l) k).trans_le ?_
    refine (mul_le_mul_of_nonneg_left (hG' (cf j l) (M * R ^ l.natAbs) (hco0 j l)
      (fun x N hN => hco j l x N hN) k) (by positivity)).trans ?_
    rw [pow_add, show M * R ^ n * (T ^ k * T ^ l.natAbs) =
      R ^ n * (M * T ^ l.natAbs * T ^ k) by ring]
    have hRT : R ≤ T := le_trans (by nlinarith [h.one_le]) hT2
    gcongr
  · obtain ⟨φ, hφ, O, hO, hOs, A, hA, hb'⟩ := h.exists_bound hC hdisc.pos hρr hy
    set K := R * (2 * r / (2 * T ^ 2)⁻¹) with hK
    have hK' : K = R * (4 * r * T ^ 2) := by rw [hK, div_inv_eq_mul]; ring
    have hRK : R ≤ K := le_mul_of_one_le_right hR.le
      ((one_le_div hdisc.pos).2 (by linarith [hdisc.pos]))
    have hK1 : 1 ≤ K := h.one_le.trans hRK
    refine ⟨φ, hφ, O, hO, hOs, A * K ^ n, fun k z hz w => ?_⟩
    refine (hnorm (ev z w) k).trans_le ?_
    set D := ‖coordinateDifferential φ z w‖
    have hA0 : ‖ev z w u₀‖ ≤ A * (K / R) ^ n * D := by
      show ‖σ * η i n z w‖ ≤ _
      rw [norm_mul, hσ, inv_mul_le_iff₀ (pow_pos hR n)]
      refine (hb' i n z hz w).trans_eq ?_
      rw [div_pow]
      field_simp
      rfl
    have hAe : ∀ x N, 1 ≤ N → ‖ev z w (E x N)‖ ≤ A * (K / R) ^ n * D * K ^ N := fun x N hN => by
      refine (hb' _ _ z hz w).trans ?_
      calc A * K ^ (N - 1) * D ≤ A * K ^ N * D := by
            gcongr
            exact Nat.sub_le N 1
        _ ≤ A * K ^ N * D * (K / R) ^ n :=
            le_mul_of_one_le_right (by positivity) (one_le_pow₀ ((one_le_div hR).2 hRK))
        _ = _ := by ring
    have hG2 := hgrow (M := M) (ρ := R) (R := K) hM hR (one_pos.trans_le hK1)
      (fun x l hl => (hco0 _ _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one_le (by omega)) hM))
      (fun x l x' N hl hN => (hco _ _ _ _ hN).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one_le (by omega)) hM)
        (pow_le_pow_left₀ hR.le hRK N) (by positivity) (by positivity)))
      (ev z w) _ hA0 hAe k
    refine (mul_le_mul_of_nonneg_left hG2 (by positivity)).trans ?_
    rw [show R ^ n * (A * (K / R) ^ n * D * (R * K * (1 + 2 * M)) ^ k) =
      A * K ^ n * (R * K * (1 + 2 * M)) ^ k * D by rw [div_pow]; field_simp]
    gcongr
    rw [hK']
    exact hT4
  · have h0 : c false 0 u₀ + c true 0 u₀ = 0 := by
      show (σ • a i n (b false)).coeff (0 - 1) + (σ • a i n (b true)).coeff (0 - 1) = 0
      simp only [HahnSeries.coeff_smul, h.polar i n _ _ (show (0 : ℤ) - 1 < 0 by omega),
        if_neg fun hh : b false = i ∧ _ => hi false hh.1.symm,
        if_neg fun hh : b true = i ∧ _ => hi true hh.1.symm, smul_zero, add_zero]
    have h1 := hmatch i' j'
    rw [h0, ite_self] at h1
    show cf (b false) ((i' : ℤ) - j' - 1) (U j') + cf (b true) ((j' : ℤ) - i' - 1) (U i') = 0
    simp only [hU, map_smul, smul_eq_mul, ← mul_add]
    exact mul_eq_zero_of_right _ h1

end IsPoleBasis

end FarTopology.ConformalBlocks

end
