import Canon.Other.Proofs.Lemmas.Analysis.PlaneWedge
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.EquivariantAverage
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# An equivariant function with regular zeros

For a periodic map of a surface some equivariant function is a power of the coordinate near the
centres of given rotation discs, which take in all orbits with fewer points than the order,
and has only regular zeros elsewhere. It is obtained from a cut
off power by small equivariant changes on finitely many free discs, using Sard's theorem.

## Main results

* `Canon.exists_regular_equivariantFunction`
-/

noncomputable section

open Set Filter Topology Function Metric MeasureTheory
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

/-- A unit complex number comes out of a winding power with its exponent. -/
theorem windingPower_mul {u : ℂ} (hu : ‖u‖ = 1) (w : ℤ) (z : ℂ) :
    windingPower w (u * z) = u ^ w * windingPower w z := by
  unfold windingPower
  split_ifs with hw
  · rw [mul_pow, ← zpow_natCast u, Int.natAbs_of_nonneg hw]
  · rw [map_mul, mul_pow, ← Complex.inv_eq_conj hu, inv_pow, ← zpow_natCast u,
      Int.ofNat_natAbs_of_nonpos (not_le.1 hw).le, zpow_neg, inv_inv]

theorem windingPower_eq_zero_iff {w : ℤ} (hw : w ≠ 0) {z : ℂ} : windingPower w z = 0 ↔ z = 0 := by
  rw [← norm_eq_zero, norm_windingPower, pow_eq_zero_iff (Int.natAbs_ne_zero.2 hw), norm_eq_zero]

/-- A cut-off of the plane: one on the unit disc, zero off the disc of radius `√2`. -/
def planeCutoff (z : ℂ) : ℂ := (Real.smoothTransition (2 - Complex.normSq z) : ℂ)

theorem contDiff_planeCutoff : ContDiff ℝ ∞ planeCutoff :=
  Complex.ofRealCLM.contDiff.comp
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_normSq))

theorem planeCutoff_eq_one {z : ℂ} (hz : ‖z‖ ≤ 1) : planeCutoff z = 1 := by
  rw [planeCutoff, Real.smoothTransition.one_of_one_le, Complex.ofReal_one]
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg z]

theorem hasCompactSupport_planeCutoff : HasCompactSupport planeCutoff :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2) fun z hz => by
    rw [mem_closedBall, dist_zero_right, not_le] at hz
    rw [planeCutoff, Real.smoothTransition.zero_of_nonpos, Complex.ofReal_zero]
    rw [Complex.normSq_eq_norm_sq]
    nlinarith

variable {S : ClosedOrientedManifold 2} {f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier}

/-- Along two discs with disjoint orbits the average of a function of one vanishes on the other. -/
theorem equivariantAverage_extend_eq_zero {φ : ℂ → S.carrier} {g : ℂ → ℂ} {x : S.carrier}
    (h : ∀ j : ℕ, ((f.toEquiv : Equiv.Perm S.carrier) ^ j) x ∉ range φ) :
    equivariantAverage f (Function.extend φ g 0) x = 0 :=
  equivariantAverage_eq_zero fun j => Function.extend_apply' _ _ _ fun ⟨z, hz⟩ => h j ⟨z, hz⟩

/-- The rotation and the root of unity cancel in a power with winding number `w`. -/
theorem IsRotationDisc.orderRoot_pow_mul_zpow {φ : ℂ → S.carrier} {p k : ℕ} {r w : ℤ}
    (h : IsRotationDisc f φ p k r) (hdvd : (p : ℤ) ∣ 1 + r * w) :
    orderRoot f ^ k * Complex.exp (2 * Real.pi * Complex.I * r / p) ^ w = 1 := by
  obtain ⟨a, ha⟩ := hdvd
  rw [orderRoot, ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_add, ← h.mul_eq,
    Complex.exp_eq_one_iff]
  refine ⟨a, ?_⟩
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.p_pos.ne'
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.k_pos.ne'
  have ha' : (1 : ℂ) + r * w = p * a := by exact_mod_cast congrArg (Int.cast (R := ℂ)) ha
  push_cast
  field_simp
  linear_combination ha'

/-- An equivariant function which is a power near the centres of the discs, is not zero on rings
about them and has regular zeros on given sets, and another one, both read in a disc. -/
private theorem exists_regular_step {G g : S.carrier → ℂ} {c : ℂ → S.carrier}
    (hG : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ G) (hc : IsPositiveDiscChart S c)
    (hg : ∀ z ∈ ball (0 : ℂ) 2, g (c z) = 1) :
    ∀ O ∈ 𝓝 (0 : ℂ), ∃ a ∈ O, ∀ z ∈ closedBall (0 : ℂ) 1, G (c z) + a * g (c z) = 0 →
      (fderiv ℝ (fun y => G (c y) + a * g (c y)) z).det ≠ 0 := by
  intro O hO
  set Φ : ℂ → ℂ := fun z => -(G (c z))
  have hΦ : ContDiff ℝ ∞ Φ := ((hG.comp hc.contMDiff).contDiff).neg
  have h0 : volume (Φ '' {z | (fderiv ℝ Φ z).det = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun z _ => (hΦ.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt) fun z hz => hz
  obtain ⟨a, ha, han⟩ := not_subset.1 fun hsub : O ⊆ Φ '' {z | (fderiv ℝ Φ z).det = 0} =>
    (Measure.measure_pos_of_mem_nhds volume hO).ne' (measure_mono_null hsub h0)
  refine ⟨a, ha, fun z hz hzero hdet => han ⟨z, ?_, ?_⟩⟩
  · have he : (fun y => G (c y) + a * g (c y)) =ᶠ[𝓝 z] fun y => -Φ y + a := by
      filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball one_lt_two hz)] with y hy
      simp [Φ, hg y hy]
    rw [he.fderiv_eq, fderiv_add_const, fderiv_fun_neg] at hdet
    show (fderiv ℝ Φ z).det = 0
    rw [ContinuousLinearMap.det] at hdet ⊢
    have hneg : ((-fderiv ℝ Φ z : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
        (-1 : ℝ) • (fderiv ℝ Φ z : ℂ →ₗ[ℝ] ℂ) := by ext v; simp
    rw [hneg, LinearMap.det_smul, Complex.finrank_real_complex] at hdet
    simpa using hdet
  · have := hg z (closedBall_subset_ball one_lt_two hz)
    rw [this, mul_one] at hzero
    show -(G (c z)) = a
    linear_combination -hzero

variable {ι : Type*} {φ : ι → ℂ → S.carrier}

/-- The translates of a set read in the discs. -/
private def core (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier) (φ : ι → ℂ → S.carrier) (s : Set ℂ) :
    Set S.carrier :=
  ⋃ (i) (j : Fin (orderOf (f.toEquiv : Equiv.Perm S.carrier))),
    ⇑((f.toEquiv : Equiv.Perm S.carrier) ^ (j : ℕ)) '' (φ i '' s)

private theorem mem_core (hm : 0 < orderOf (f.toEquiv : Equiv.Perm S.carrier)) (j : ℕ) {i}
    {s : Set ℂ} {z : ℂ} (hz : z ∈ s) :
    ((f.toEquiv : Equiv.Perm S.carrier) ^ j) (φ i z) ∈ core f φ s :=
  mem_iUnion₂.2 ⟨i, ⟨j % orderOf (f.toEquiv : Equiv.Perm S.carrier), Nat.mod_lt _ hm⟩,
    φ i z, mem_image_of_mem _ hz, by rw [pow_mod_orderOf]⟩

/-- An equivariant function may be changed a little on finitely many free discs so that its zeros
on their unit discs are regular, not changing it on the halves of the given discs. -/
private theorem exists_regular_on {κ : Type*} [DecidableEq κ] [Fintype ι]
    (hm : 0 < orderOf (f.toEquiv : Equiv.Perm S.carrier)) {p k : ι → ℕ} {r w : ι → ℤ}
    (hrd : ∀ i, IsRotationDisc f (φ i) (p i) (k i) (r i)) {c : κ → ℂ → S.carrier}
    (hc : ∀ y, IsRotationDisc f (c y) 1 (orderOf (f.toEquiv : Equiv.Perm S.carrier)) 0)
    (hcV : ∀ y, range (c y) ⊆ (core f φ (closedBall 0 (1 / 2)))ᶜ) {G₀ : S.carrier → ℂ}
    (hG₀ : IsEquivariantFunction f G₀)
    (hbase : ∀ i, ∀ z ∈ closedBall (0 : ℂ) (1 / 2), G₀ (φ i z) = windingPower (w i) z)
    (hring : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, 1 / 2 ≤ ‖z‖ → G₀ (φ i z) ≠ 0) (s : Finset κ) :
    ∃ G, IsEquivariantFunction f G ∧
      (∀ i, ∀ z ∈ closedBall (0 : ℂ) (1 / 2), G (φ i z) = windingPower (w i) z) ∧
      (∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, 1 / 2 ≤ ‖z‖ → G (φ i z) ≠ 0) ∧
      ∀ y ∈ s, ∀ z ∈ closedBall (0 : ℂ) 1, G (c y z) = 0 →
        (fderiv ℝ (G ∘ c y) z).det ≠ 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨G₀, hG₀, hbase, hring, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨G, hG, hG1, hG2, hG3⟩ := ih
    let b : ℂ → ℂ := fun z => planeCutoff (z / 2)
    have hbs : ContDiff ℝ ∞ b := contDiff_planeCutoff.comp (contDiff_id.div_const 2)
    have hbc : HasCompactSupport b :=
      hasCompactSupport_planeCutoff.comp_homeomorph (Homeomorph.mulRight₀ (2⁻¹ : ℂ) (by norm_num))
    set u := equivariantAverage f (Function.extend (c a) b 0)
    have hu : IsEquivariantFunction f u := isEquivariantFunction_equivariantAverage
      ((hc a).isPositiveDiscChart.contMDiff_extend hbs hbc)
    have hu1 : ∀ z ∈ ball (0 : ℂ) 2, u (c a z) = 1 := fun z hz => by
      have h := (hc a).equivariantAverage_extend (g := b) (fun z => by
        simp [orderRoot_pow_order]) z
      rw [Nat.cast_one, one_mul] at h
      refine h.trans (planeCutoff_eq_one ?_)
      rw [norm_div, Complex.norm_two, div_le_one two_pos]
      exact (mem_ball_zero_iff.1 hz).le
    have hu0 : ∀ i, ∀ z ∈ closedBall (0 : ℂ) (1 / 2), u (φ i z) = 0 := fun i z hz =>
      equivariantAverage_extend_eq_zero fun j hj => hcV a hj (mem_core hm j hz)
    -- smallness keeps what is known
    have hcont : ∀ d : ℂ → S.carrier, ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ d →
        Continuous (fun p : ℂ × ℂ => G (d p.2) + p.1 * u (d p.2)) ∧
        ∀ a' z, fderiv ℝ (fun y => G (d y) + a' * u (d y)) z =
          fderiv ℝ (G ∘ d) z + a' • fderiv ℝ (u ∘ d) z := fun d hd => by
      have h1 := (hG.contMDiff.comp hd).contDiff
      have h2 := (hu.contMDiff.comp hd).contDiff
      refine ⟨(h1.continuous.comp continuous_snd).add
        (continuous_fst.mul (h2.continuous.comp continuous_snd)), fun a' z => ?_⟩
      rw [← fderiv_const_mul (h2.differentiable (by simp) z) a', ← fderiv_fun_add
        (h1.differentiable (by simp) z) ((h2.differentiable (by simp) z).const_mul a')]
      rfl
    have hev2 : ∀ᶠ a' in 𝓝 (0 : ℂ), ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, 1 / 2 ≤ ‖z‖ →
        G (φ i z) + a' * u (φ i z) ≠ 0 := eventually_all.2 fun i => by
      refine (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually fun z hz => ?_
      rcases lt_or_ge ‖z‖ (1 / 2) with hlt | hge
      · filter_upwards [((continuous_norm.comp continuous_snd).continuousAt
          (x := ((0 : ℂ), z))).eventually (eventually_lt_nhds hlt)] with q hq h'
        exact absurd h' (not_le.2 hq)
      · have h0 : G (φ i z) + 0 * u (φ i z) ≠ 0 := by simpa using hG2 i z hz hge
        exact (((hcont _ (hrd i).isPositiveDiscChart.contMDiff).1.continuousAt (x := ((0 : ℂ), z))
          ).eventually_ne h0).mono fun q hq _ => hq
    have hev3 : ∀ᶠ a' in 𝓝 (0 : ℂ), ∀ y ∈ s, ∀ z ∈ closedBall (0 : ℂ) 1,
        G (c y z) + a' * u (c y z) = 0 →
          (fderiv ℝ (fun v => G (c y v) + a' * u (c y v)) z).det ≠ 0 :=
      (eventually_all_finset s).2 fun y hy => by
      obtain ⟨hq, hd⟩ := hcont _ (hc y).isPositiveDiscChart.contMDiff
      refine (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually fun z hz => ?_
      by_cases h0 : G (c y z) = 0
      · have h1 := ((hG.contMDiff.comp (hc y).isPositiveDiscChart.contMDiff).contDiff
          ).continuous_fderiv (by simp)
        have h2 := ((hu.contMDiff.comp (hc y).isPositiveDiscChart.contMDiff).contDiff
          ).continuous_fderiv (by simp)
        have hD : Continuous fun q : ℂ × ℂ =>
            (fderiv ℝ (G ∘ c y) q.2 + q.1 • fderiv ℝ (u ∘ c y) q.2).det :=
          ContinuousLinearMap.continuous_det.comp
            ((h1.comp continuous_snd).add (continuous_fst.smul (h2.comp continuous_snd)))
        refine ((hD.continuousAt (x := ((0 : ℂ), z))).eventually_ne (by
          simpa using hG3 y hy z hz h0)).mono fun q hq' _ => ?_
        rwa [hd]
      · exact ((hq.continuousAt (x := ((0 : ℂ), z))).eventually_ne (by simpa using h0)).mono
          fun q hq' h => absurd h hq'
    obtain ⟨a', ⟨ha2, ha3⟩, hnew⟩ :=
      exists_regular_step hG.contMDiff (hc a).isPositiveDiscChart hu1 _ (hev2.and hev3)
    refine ⟨fun x => G x + a' * u x, hG.add_smul hu a', fun i z hz => by
      simp [hG1 i z hz, hu0 i z hz], fun i z hz hz2 => ha2 i z hz hz2, fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    exacts [hnew, ha3 y hy]

/-- Rotation discs with disjoint orbits that take in every orbit with fewer points than the order
of `f` carry an equivariant function that is a power of the coordinate on their halves and has
regular zeros elsewhere. -/
theorem exists_regular_equivariantFunction [Fintype ι] {p k : ι → ℕ} {r w : ι → ℤ}
    (hm : 0 < orderOf (f.toEquiv : Equiv.Perm S.carrier))
    (hrd : ∀ i, IsRotationDisc f (φ i) (p i) (k i) (r i))
    (hdisj : Pairwise fun i l => ∀ j : ℕ,
      Disjoint (((f.toEquiv : Equiv.Perm S.carrier) ^ j) '' range (φ i)) (range (φ l)))
    (hfix : ∀ x j, 0 < j → j < orderOf (f.toEquiv : Equiv.Perm S.carrier) →
      ((f.toEquiv : Equiv.Perm S.carrier) ^ j) x = x →
        ∃ i, ∃ l : ℕ, ((f.toEquiv : Equiv.Perm S.carrier) ^ l) (φ i 0) = x)
    (hdvd : ∀ i, (p i : ℤ) ∣ 1 + r i * w i) (hw : ∀ i, w i ≠ 0) :
    ∃ G, IsEquivariantFunction f G ∧
      (∀ i, ∀ z ∈ closedBall (0 : ℂ) (1 / 2), G (φ i z) = windingPower (w i) z) ∧
      ∀ x, G x = 0 → (∀ i, ∀ j : ℕ, ((f.toEquiv : Equiv.Perm S.carrier) ^ j) (φ i 0) ≠ x) →
        IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ G x := by
  classical
  set F : Equiv.Perm S.carrier := f.toEquiv
  -- the cut off power
  let g : ι → ℂ → ℂ := fun i z => ((p i : ℂ))⁻¹ * planeCutoff z * windingPower (w i) z
  have hgs : ∀ i, ContDiff ℝ ∞ (g i) := fun i =>
    (contDiff_const.mul contDiff_planeCutoff).mul (contDiff_windingPower _)
  have hgc : ∀ i, HasCompactSupport (g i) := fun i =>
    hasCompactSupport_planeCutoff.mul_left.mul_right
  have hgρ : ∀ i z, orderRoot f ^ k i *
      g i (Complex.exp (2 * Real.pi * Complex.I * r i / p i) * z) = g i z := fun i z => by
    have hu : ‖Complex.exp (2 * Real.pi * Complex.I * r i / p i)‖ = 1 := by
      simp [Complex.norm_exp, Complex.div_natCast_re]
    simp only [g, windingPower_mul hu, planeCutoff, Complex.normSq_eq_norm_sq, norm_mul, hu,
      one_mul]
    linear_combination (((p i : ℂ))⁻¹ * (Real.smoothTransition (2 - ‖z‖ ^ 2) : ℂ) *
      windingPower (w i) z) * (hrd i).orderRoot_pow_mul_zpow (hdvd i)
  let G₀ : S.carrier → ℂ := fun x =>
    ∑ i, equivariantAverage f (Function.extend (φ i) (g i) 0) x
  have hG₀ : IsEquivariantFunction f G₀ := by
    have h : ∀ i, IsEquivariantFunction f (equivariantAverage f (Function.extend (φ i) (g i) 0)) :=
      fun i => isEquivariantFunction_equivariantAverage
        ((hrd i).isPositiveDiscChart.contMDiff_extend (hgs i) (hgc i))
    exact ⟨ContMDiff.sum fun i _ => (h i).contMDiff,
      fun x => by simp [G₀, (h _).apply_eq, Finset.mul_sum]⟩
  have hG₀disc : ∀ i z, G₀ (φ i z) = planeCutoff z * windingPower (w i) z := fun i z => by
    refine (Finset.sum_eq_single i (fun l _ hl => equivariantAverage_extend_eq_zero fun j hj =>
      disjoint_left.1 (hdisj (Ne.symm hl) j) (mem_image_of_mem _ (mem_range_self z)) hj)
      (by simp)).trans ?_
    rw [(hrd i).equivariantAverage_extend (hgρ i)]
    have : (p i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hrd i).p_pos.ne'
    simp only [g]
    field_simp
  -- free discs covering the points off the cores
  set K : Set S.carrier := (core f φ (ball 0 1))ᶜ
  set V : Set S.carrier := (core f φ (closedBall 0 (1 / 2)))ᶜ
  have hV : IsOpen V := (isClosed_iUnion_of_finite fun i : ι => isClosed_iUnion_of_finite
    fun j : Fin (orderOf F) =>
    (((isCompact_closedBall (0 : ℂ) (1 / 2)).image (hrd i).isPositiveDiscChart.contMDiff.continuous
      ).image (contMDiff_toEquiv_pow (f := f) (j : ℕ)).continuous).isClosed).isOpen_compl
  have hKc : IsCompact K := (isOpen_iUnion fun i : ι => isOpen_iUnion fun j : Fin (orderOf F) =>
    ((isLocalDiffeomorph_toEquiv_pow (f := f) (j : ℕ)).isOpenMap _
      ((hrd i).isPositiveDiscChart.isOpenEmbedding.isOpenMap _ isOpen_ball)))
      |>.isClosed_compl.isCompact
  have hcov : ∀ y : K, ∃ c, IsRotationDisc f c 1 (orderOf F) 0 ∧ c 0 = y ∧ range c ⊆ V :=
      fun y => by
    refine exists_isRotationDisc_of_free hm (fun j hj hjm he => y.2 ?_)
      (hV.mem_nhds fun h => y.2 ?_)
    · obtain ⟨i, l, hl⟩ := hfix y j hj hjm he
      exact hl ▸ mem_core hm l (mem_ball_self one_pos)
    · refine iUnion₂_mono (fun i j => image_mono (image_mono ?_)) h
      exact closedBall_subset_ball (by norm_num)
  choose c hc hc0 hcV using hcov
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun y : K => c y '' ball 0 1)
    (fun y => (hc y).isPositiveDiscChart.isOpenEmbedding.isOpenMap _ isOpen_ball)
    fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, 0, mem_ball_self one_pos, hc0 _⟩
  obtain ⟨G, hG, hG1, hG2, hG3⟩ := exists_regular_on hm hrd hc hcV hG₀ (w := w)
    (fun i z hz => by
      rw [hG₀disc, planeCutoff_eq_one ((mem_closedBall_zero_iff.1 hz).trans (by norm_num)),
        one_mul])
    (fun i z hz hz2 => by
      rw [hG₀disc, planeCutoff_eq_one (mem_closedBall_zero_iff.1 hz), one_mul, Ne,
        windingPower_eq_zero_iff (hw i)]
      rintro rfl
      norm_num at hz2) t
  refine ⟨G, hG, hG1, fun x hx hxc => ?_⟩
  have hxK : x ∈ K := fun hmem => by
    obtain ⟨i, j, _, ⟨z, hz, rfl⟩, rfl⟩ := mem_iUnion₂.1 hmem
    rw [hG.pow_apply, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero orderRoot_ne_zero))]
      at hx
    rcases le_or_gt ‖z‖ (1 / 2) with h | h
    · rw [hG1 i z (mem_closedBall_zero_iff.2 h), windingPower_eq_zero_iff (hw i)] at hx
      exact hxc i j (by rw [hx])
    · exact hG2 i z (ball_subset_closedBall hz) h.le hx
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_iUnion₂.1 (ht hxK)
  refine (hc y).isPositiveDiscChart.isLocalDiffeomorph z |>.of_comp_right ?_
  refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
    (hG.contMDiff.comp (hc y).isPositiveDiscChart.contMDiff).contMDiffOn (mem_univ z) ?_
  rw [mfderiv_eq_fderiv]
  exact (LinearMap.equivOfDetNeZero (fderiv ℝ (G ∘ c y) z).toLinearMap
    (hG3 y hy z (ball_subset_closedBall hz) hx)).bijective

end Canon

end
