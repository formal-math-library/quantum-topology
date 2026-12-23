/-
The functions on smoothed curves given by series across a node.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.NodalSeries

/-!
# The sums of series across a node

At a small parameter `z` a series across a node sums to a function on the normalisation without the
points and without two small discs at the branches, whose values at `ξ = w` and at `η = z / w`
agree.  Its expansions at the other points have the sums of the coefficients as coefficients, which
are analytic in `z`.

## Main definitions

* `FarTopology.ConformalBlocks.seriesFunction`, with `expansionSum`.

## Main results

* `FarTopology.ConformalBlocks.IsNodalSeries.mdifferentiableAt_seriesFunction`.
* `FarTopology.ConformalBlocks.IsNodalSeries.seriesFunction_coord_symm`.
* `FarTopology.ConformalBlocks.IsNodalSeries.isExpansionAtZero_expansionSum`.
* `FarTopology.ConformalBlocks.IsNodalSeries.analyticOnNhd_coeff`.
-/

open Set Filter Metric CFT
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {κ : Type*}
  (P : InsertionData X κ)

/-- The sum of a series of functions at a value of the parameter. -/
def seriesFunction (u : ℕ → markedFunctions P) (z : ℂ) (y : X) : ℂ :=
  ∑' k, z ^ k * (u k).1 y

open Classical in
/-- The series of the sums of the coefficients of the expansions at a point. -/
def expansionSum (u : ℕ → markedFunctions P) (z : ℂ) (i : κ) : LaurentSeries ℂ :=
  if h : BddBelow (Function.support fun j : ℤ => ∑' k, z ^ k * (expansionHom P (u k) i).coeff j)
  then HahnSeries.ofSuppBddBelow _ h else 0

/-- The coefficient of `w ^ i (z / w) ^ k` in the series on the annulus at the branch `a`. -/
def annulusCoeff (u : ℕ → markedFunctions P) (a : κ) (i k : ℕ) : ℂ :=
  (expansionHom P (u k) a).coeff ((i : ℤ) - k)

variable {P} [Finite κ] {a b : κ} {r S : ℝ} {u : ℕ → markedFunctions P}

omit [Finite κ] in
/-- Holomorphic in a disc, holomorphic at the point. -/
theorem mdifferentiableAt_of_comp (hr : IsDiscRadius P r) (i : κ) {f : X → ℂ} {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) (2 * r)) (hf : DifferentiableAt ℂ (f ∘ (P.coord i).symm) w) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f ((P.coord i).symm w) := by
  have hwt := hr.subset_target i hw
  have hsrc := (P.coord i).map_target hwt
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (P.coord i) ((P.coord i).symm w) :=
    ((contMDiffOn_of_mem_maximalAtlas (P.2 i).1).mdifferentiableOn (by simp) _
      hsrc).mdifferentiableAt ((P.coord i).open_source.mem_nhds hsrc)
  refine ((mdifferentiableAt_iff_differentiableAt.2
    (show DifferentiableAt ℂ (f ∘ (P.coord i).symm) (P.coord i ((P.coord i).symm w)) by
      rwa [(P.coord i).right_inv hwt])).comp _ h1).congr_of_eventuallyEq ?_
  filter_upwards [(P.coord i).open_source.mem_nhds hsrc] with y hy
  exact (congrArg f ((P.coord i).left_inv hy)).symm

/-- Bounded by a geometric series near a point, the sum is holomorphic there. -/
theorem mdifferentiableAt_of_bound {z : ℂ} (hS : 0 ≤ S) (hz : ‖z‖ * S < 1) {y : X}
    (hy : y ∉ range P.point) {V : Set X} (hV : V ∈ 𝓝 y) {B : ℝ}
    (hB : ∀ y' ∈ V, ∀ k, ‖(u k).1 y'‖ ≤ B * S ^ k) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (seriesFunction P u z) y := by
  set φ := chartAt ℂ y
  have hys : y ∈ φ.source := mem_chart_source ℂ y
  obtain ⟨U, hU, hUo, hyU⟩ := mem_nhds_iff.1 (inter_mem hV
    (((finite_range P.point).isClosed.isOpen_compl).mem_nhds hy))
  set T := φ.target ∩ φ.symm ⁻¹' U
  have hT : IsOpen T := φ.isOpen_inter_preimage_symm hUo
  have hyT : φ y ∈ T := ⟨φ.map_source hys, by simpa [φ.left_inv hys] using hyU⟩
  have hd : DifferentiableOn ℂ (seriesFunction P u z ∘ φ.symm) T := by
    refine Complex.differentiableOn_tsum_of_summable_norm (u := fun k => B * (‖z‖ * S) ^ k)
      ((summable_geometric_of_lt_one (by positivity) hz).mul_left B) (fun k => ?_) hT
      fun k w hw => ?_
    · intro w hw
      refine (DifferentiableAt.const_mul (mdifferentiableAt_iff_differentiableAt.1
        (((u k).2.1 _ (hU hw.2).2).comp w ?_)) _).differentiableWithinAt
      exact ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := ω)
        y)).mdifferentiableOn (by simp) w hw.1).mdifferentiableAt (φ.open_target.mem_nhds hw.1)
    · rw [norm_mul, norm_pow, mul_pow, ← mul_assoc, mul_comm B, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hB _ (hU hw.2).1 k) (by positivity)
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y :=
    ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := ω) y)
      ).mdifferentiableOn (by simp) _ hys).mdifferentiableAt (φ.open_source.mem_nhds hys)
  refine ((mdifferentiableAt_iff_differentiableAt.2
    (hd.differentiableAt (hT.mem_nhds hyT))).comp y h1).congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hys] with y' hy'
  exact (congrArg (seriesFunction P u z) (φ.left_inv hy')).symm

namespace IsNodalSeries

variable (h : IsNodalSeries P a b r S u)
include h

omit [Finite κ] in
/-- The coefficients of the sum. -/
theorem coeff_expansionSum (z : ℂ) {i : κ} (hia : i ≠ a) (hib : i ≠ b) (j : ℤ) :
    (expansionSum P u z i).coeff j = ∑' k, z ^ k * (expansionHom P (u k) i).coeff j := by
  obtain ⟨n, hn⟩ := h.poles
  rw [expansionSum, dif_pos ⟨-(n : ℤ), fun j hj => le_of_not_gt fun hlt => hj (by
    simp [hn _ i hia hib j hlt])⟩]
  rfl

variable (hr : IsDiscRadius P r)
include hr

omit [Finite κ] in
/-- The coefficients grow at most geometrically. -/
theorem exists_norm_coeff_le : ∃ A, ∀ k i (j : ℤ),
    ‖(expansionHom P (u k) i).coeff j‖ ≤ A * S ^ k * (2 * r) ^ (-j) := by
  obtain ⟨A, hA⟩ := h.growth
  exact ⟨A, fun k i j => norm_coeff_expansionHom_le hr (hA k) (by linarith [hr.pos]) le_rfl i j⟩

omit [Finite κ] in
/-- The coefficients of the sum are analytic functions of the parameter. -/
theorem analyticOnNhd_coeff (hS : 0 ≤ S) {r₀ : ℝ} (hr₀ : r₀ * S < 1) {i : κ} (hia : i ≠ a)
    (hib : i ≠ b) (j : ℤ) :
    AnalyticOnNhd ℂ (fun z => (expansionSum P u z i).coeff j) (ball 0 r₀) ∧
      (0 < r₀ → TopologicalRecursion.taylorSeries (fun z => (expansionSum P u z i).coeff j) =
        PowerSeries.mk fun k => (expansionHom P (u k) i).coeff j) := by
  obtain ⟨A, hA⟩ := h.exists_norm_coeff_le hr
  obtain ⟨h1, -, h3⟩ := analyticOnNhd_tsum_pow (a := fun k => (expansionHom P (u k) i).coeff j)
    (A := A * (2 * r) ^ (-j)) hS (fun k => (hA k i j).trans_eq (by ring)) hr₀
  have he : (fun z => (expansionSum P u z i).coeff j) =
      fun z => ∑' k, (expansionHom P (u k) i).coeff j * z ^ k :=
    funext fun z => by
      rw [h.coeff_expansionSum z hia hib]
      exact tsum_congr fun k => mul_comm _ _
  exact ⟨he ▸ h1, fun hr0 => he ▸ h3 hr0⟩

omit [Finite κ] in
/-- At a point other than the branches the sum is expanded by the sums of the coefficients. -/
theorem isExpansionAtZero_expansionSum (hS : 0 ≤ S) {z : ℂ} (hz : ‖z‖ * S < 1) {i : κ}
    (hia : i ≠ a) (hib : i ≠ b) :
    (expansionSum P u z i).IsExpansionAtZero (seriesFunction P u z ∘ (P.coord i).symm) := by
  obtain ⟨n, hn⟩ := h.poles
  obtain ⟨A, hA⟩ := h.exists_norm_coeff_le hr
  have h2r : (0 : ℝ) < 2 * r := by linarith [hr.pos]
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) h2r), self_mem_nhdsWithin]
    with w hw hw0
  refine (hasSum_tsum_expansion (N := -(n : ℤ)) (cs := fun k => expansionHom P (u k) i)
    (Fs := fun k w => (u k).1 ((P.coord i).symm w)) h2r hS (fun k => hn k i hia hib)
    (fun k j => hA k i j) (fun k w hw hw0 => hasSum_expansionHom hr (u k) i hw hw0) hz hw
    hw0).2.congr_fun fun j => ?_
  rw [h.coeff_expansionSum z hia hib]

omit [Finite κ] in
/-- The series on the annulus is holomorphic, and sums on both sides to the series of functions. -/
theorem annulus (hS : 0 ≤ S) {z : ℂ} (hz : ‖z‖ * S < 1) :
    DifferentiableOn ℂ (annulusSeries (annulusCoeff P u a) z)
        {w | w ≠ 0 ∧ ‖w‖ < 2 * r ∧ ‖z / w‖ < 2 * r} ∧
      ∀ w : ℂ, w ≠ 0 → ‖w‖ < 2 * r → ‖z / w‖ < 2 * r →
        seriesFunction P u z ((P.coord a).symm w) = annulusSeries (annulusCoeff P u a) z w ∧
          (z ≠ 0 → seriesFunction P u z ((P.coord b).symm (z / w)) =
            annulusSeries (annulusCoeff P u a) z w) := by
  obtain ⟨A, hA⟩ := h.exists_norm_coeff_le hr
  have h2r : (0 : ℝ) < 2 * r := by linarith [hr.pos]
  set c := annulusCoeff P u a
  have hpow : ∀ {i k : ℕ}, k ≤ i → (2 * r) ^ (-((i : ℤ) - k)) = (2 * r)⁻¹ ^ (i - k) :=
    fun {i k} hki => by rw [inv_pow, ← zpow_natCast, ← zpow_neg, Nat.cast_sub hki]
  obtain ⟨hdiff, hsum⟩ := differentiableOn_annulusSeries (a := c) (B := A) (ρ := (2 * r)⁻¹)
    (S := S) (fun i k hki => (hA k a _).trans_eq (by rw [hpow hki]; ring))
    (fun i k hik => by
      refine (le_of_eq (congrArg norm (h.matching i k))).trans ((hA i b _).trans_eq ?_)
      rw [hpow hik]
      ring) (by positivity) hS (z := z) (by rwa [mul_comm])
  have hset : ∀ x : ℝ, ((2 * r)⁻¹ * x < 1 ↔ x < 2 * r) := fun x => by
    rw [inv_mul_lt_iff₀ h2r, mul_one]
  refine ⟨hdiff.mono fun w hw => ⟨hw.1, (hset _).2 hw.2.1, (hset _).2 hw.2.2⟩,
    fun w hw hw1 hw2 => ?_⟩
  have htot := hsum w hw ((hset _).2 hw1) ((hset _).2 hw2)
  refine ⟨?_, fun hz0 => ?_⟩
  · have hswap : HasSum ((fun p : ℕ × ℕ => c p.1 p.2 * w ^ p.1 * (z / w) ^ p.2) ∘ Prod.swap)
        (annulusSeries c z w) := (Equiv.prodComm ℕ ℕ).hasSum_iff.2 htot
    refine (hswap.prod_fiberwise fun k => ?_).tsum_eq
    have hinj : Function.Injective fun i : ℕ => (i : ℤ) - k := fun i j hij => by simpa using hij
    have h1 : HasSum (fun i : ℕ => (expansionHom P (u k) a).coeff ((i : ℤ) - k) *
        w ^ ((i : ℤ) - k)) ((u k).1 ((P.coord a).symm w)) :=
      (hinj.hasSum_iff (f := fun j : ℤ => (expansionHom P (u k) a).coeff j * w ^ j) fun j hj => by
        rw [show (expansionHom P (u k) a).coeff j = 0 from h.below false k j
          (lt_of_not_ge fun hle => hj ⟨(j + k).toNat, by simp only; omega⟩), zero_mul]).2
        (hasSum_expansionHom hr (u k) a (mem_ball_zero_iff.2 hw1) hw)
    refine (h1.mul_left (z ^ k)).congr_fun fun i => ?_
    simp only [Function.comp_apply, Prod.swap_prod_mk, c, annulusCoeff]
    rw [zpow_sub₀ hw, zpow_natCast, zpow_natCast, div_pow]
    field_simp
  · refine (htot.prod_fiberwise fun i => ?_).tsum_eq
    have hv : z / w ≠ 0 := div_ne_zero hz0 hw
    have hinj : Function.Injective fun k : ℕ => (k : ℤ) - i := fun k l hkl => by simpa using hkl
    have h1 : HasSum (fun k : ℕ => (expansionHom P (u i) b).coeff ((k : ℤ) - i) *
        (z / w) ^ ((k : ℤ) - i)) ((u i).1 ((P.coord b).symm (z / w))) :=
      (hinj.hasSum_iff (f := fun j : ℤ => (expansionHom P (u i) b).coeff j * (z / w) ^ j)
        fun j hj => by
        rw [show (expansionHom P (u i) b).coeff j = 0 from h.below true i j
          (lt_of_not_ge fun hle => hj ⟨(j + i).toNat, by simp only; omega⟩), zero_mul]).2
        (hasSum_expansionHom hr (u i) b (mem_ball_zero_iff.2 hw2) hv)
    refine (h1.mul_left (z ^ i)).congr_fun fun k => ?_
    simp only [c, annulusCoeff]
    rw [h.matching i k, zpow_sub₀ hv, zpow_natCast, zpow_natCast]
    conv_rhs => rw [show z ^ i = (z / w) ^ i * w ^ i by rw [← mul_pow, div_mul_cancel₀ _ hw]]
    field_simp

omit [Finite κ] in
/-- The two sides agree on the annulus. -/
theorem seriesFunction_coord_symm (hS : 0 ≤ S) {z : ℂ} (hz : ‖z‖ * S < 1) (hz0 : z ≠ 0) {w : ℂ}
    (hw : w ≠ 0) (hw1 : ‖w‖ < 2 * r) (hw2 : ‖z / w‖ < 2 * r) :
    seriesFunction P u z ((P.coord a).symm w) =
      seriesFunction P u z ((P.coord b).symm (z / w)) := by
  obtain ⟨h1, h2⟩ := (h.annulus hr hS hz).2 w hw hw1 hw2
  exact h1.trans (h2 hz0).symm

/-- **The sum is holomorphic off the points and two small discs at the branches.** -/
theorem mdifferentiableAt_seriesFunction (hS : 0 ≤ S) {z : ℂ} (hz : ‖z‖ * S < 1) {y : X}
    (hy : y ∉ range P.point) (hya : y ∉ (P.coord a).symm '' closedBall 0 (‖z‖ / (2 * r)))
    (hyb : y ∉ (P.coord b).symm '' closedBall 0 (‖z‖ / (2 * r))) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (seriesFunction P u z) y := by
  have h2r : (0 : ℝ) < 2 * r := by linarith [hr.pos]
  obtain ⟨A, hA⟩ := h.exists_norm_coeff_le hr
  obtain ⟨hdiff, hval⟩ := h.annulus hr hS hz
  by_cases hd : ∃ i, y ∈ (P.coord i).symm '' ball 0 (2 * r)
  · obtain ⟨i, w, hw, rfl⟩ := hd
    have hw' : w ∈ closedBall (0 : ℂ) (2 * r) := ball_subset_closedBall hw
    have hw0 : w ≠ 0 := fun e => hy ⟨i, by rw [e, coord_symm_zero]⟩
    have hwn : ‖w‖ < 2 * r := mem_ball_zero_iff.1 hw
    have hout : (i = a ∨ i = b) → ‖z / w‖ < 2 * r := fun hi => by
      have hlt : ‖z‖ / (2 * r) < ‖w‖ := lt_of_not_ge fun hle => by
        rcases hi with rfl | rfl
        exacts [hya ⟨w, mem_closedBall_zero_iff.2 hle, rfl⟩,
          hyb ⟨w, mem_closedBall_zero_iff.2 hle, rfl⟩]
      rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hw0)]
      rwa [div_lt_iff₀ h2r, mul_comm] at hlt
    have hopen : IsOpen {v : ℂ | v ≠ 0 ∧ ‖v‖ < 2 * r ∧ ‖z / v‖ < 2 * r} := by
      have he : {v : ℂ | v ≠ 0 ∧ ‖v‖ < 2 * r ∧ ‖z / v‖ < 2 * r} =
          ({v : ℂ | v ≠ 0} ∩ {v | ‖v‖ < 2 * r}) ∩ {v | ‖z‖ < 2 * r * ‖v‖} := by
        ext v
        simp only [mem_ofPred_eq, mem_inter_iff, norm_div, and_assoc]
        refine and_congr_right fun hv => and_congr_right fun _ => ?_
        rw [div_lt_iff₀ (norm_pos_iff.2 hv)]
      rw [he]
      exact (isOpen_ne.inter (isOpen_lt (by fun_prop) (by fun_prop))).inter
        (isOpen_lt (by fun_prop) (by fun_prop))
    refine mdifferentiableAt_of_comp hr i hw' ?_
    rcases eq_or_ne i a with rfl | hia
    · refine (hdiff.differentiableAt (hopen.mem_nhds ⟨hw0, hwn, hout (Or.inl rfl)⟩)
        ).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds ⟨hw0, hwn, hout (Or.inl rfl)⟩] with v hv
      exact (hval v hv.1 hv.2.1 hv.2.2).1
    rcases eq_or_ne i b with rfl | hib
    · rcases eq_or_ne z 0 with rfl | hz0
      · have he : ∀ v, seriesFunction P u 0 v = (u 0).1 v := fun v => by
          rw [seriesFunction, tsum_eq_single 0 fun k hk => by simp [hk]]
          simp
        simp only [funext he]
        exact differentiableAt_comp_coord_symm hr (u 0).2.1 i hw' hw0
      · have hzw : z / (z / w) = w := by field_simp
        have hmem : z / w ∈ {v : ℂ | v ≠ 0 ∧ ‖v‖ < 2 * r ∧ ‖z / v‖ < 2 * r} :=
          ⟨div_ne_zero hz0 hw0, hout (Or.inr rfl), by rwa [hzw]⟩
        have hcont : ContinuousAt (fun v => z / v) w := continuousAt_const.div continuousAt_id hw0
        refine ((hdiff.differentiableAt (hopen.mem_nhds hmem)).comp w
          ((differentiableAt_const z).div differentiableAt_id hw0)).congr_of_eventuallyEq ?_
        filter_upwards [hcont.preimage_mem_nhds (hopen.mem_nhds hmem)] with v hv
        obtain ⟨hv1, hv2, hv3⟩ := hv
        have hval' := (hval (z / v) hv1 hv2 hv3).2 hz0
        rwa [show z / (z / v) = v by field_simp] at hval'
    obtain ⟨n, hn⟩ := h.poles
    obtain ⟨U, hU, B, hB⟩ := exists_norm_le_of_expansion (N := -(n : ℤ))
      (cs := fun k => expansionHom P (u k) i) (Fs := fun k v => (u k).1 ((P.coord i).symm v))
      h2r (fun k => hn k i hia hib) (fun k j => hA k i j)
      (fun k v hv hv0 => hasSum_expansionHom hr (u k) i hv hv0) hw hw0
    have hmd := mdifferentiableAt_of_bound hS hz hy
      (V := (P.coord i).symm '' (U ∩ ball 0 (2 * r)))
      ((P.coord i).symm.image_mem_nhds (hr.subset_target i hw')
        (inter_mem hU (isOpen_ball.mem_nhds hw))) (B := B) (by
        rintro _ ⟨v, hv, rfl⟩ k
        exact hB v hv.1 k)
    exact mdifferentiableAt_iff_differentiableAt.1 (hmd.comp w
      (((contMDiffOn_symm_of_mem_maximalAtlas (P.2 i).1).mdifferentiableOn (by simp) w
        (hr.subset_target i hw')).mdifferentiableAt
          ((P.coord i).open_target.mem_nhds (hr.subset_target i hw'))))
  · obtain ⟨A', hA'⟩ := h.growth
    refine mdifferentiableAt_of_bound hS hz hy
      (V := (⋃ i, (P.coord i).symm '' closedBall 0 r)ᶜ) ?_ (B := A')
      fun y' hy' k => hA' k y' fun hmem => hy' ?_
    · refine ((isClosed_iUnion_of_finite fun i => ((isCompact_closedBall _ _).image_of_continuousOn
        ((P.coord i).continuousOn_symm.mono ?_)).isClosed).isOpen_compl).mem_nhds fun hmem => ?_
      · exact (closedBall_subset_closedBall (by linarith [hr.pos])).trans (hr.subset_target i)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
        exact hd ⟨i, image_mono (closedBall_subset_ball (by linarith [hr.pos])) hi⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
      exact mem_iUnion.2 ⟨i, image_mono ball_subset_closedBall hi⟩

end IsNodalSeries

end FarTopology.ConformalBlocks

end
