/-
The gain of entropy where the geometry is bounded at the scale of the scalar curvature.
-/
import Canon.Lemmas.Riemannian.Surgery.Entropy.Pieces
import Canon.Lemmas.Riemannian.Surgery.Entropy.ScaleChart

/-!
# The gain of entropy in regions of bounded geometry at the scale of the curvature

Let every point where `v` is not zero have a scale chart with constant `Λ`. Then the entropy of
`v` at every scale `τ` gains half of `τ K` when `R ≥ K` on the support, up to a constant of `Λ`
and the dimension. No lower bound for volumes of larger balls enters.

* `Riemannian.Surgery.exists_scaleChart_cover`: a cover by scale charts of bounded multiplicity.
* `Riemannian.Surgery.exists_partition_sq`: squares adding to one, with a gradient bound.
* `Riemannian.Surgery.exists_gain_of_scaleChart`: the bound.

Route: small balls about finitely many centres, well apart at the scale of the curvature, cover
the support; at most boundedly many of their doubles meet at a point by packing in one chart, so
a partition of unity has gradient bounded by the curvature, and each piece has the logarithmic
Sobolev inequality of a fixed round sphere.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Set Metric MeasureTheory Filter

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Riemannian.Surgery

open Coord (Space)

variable {n : ℕ}

/-- **A cover by scale charts of bounded multiplicity.** -/
theorem exists_scaleChart_cover (n : ℕ) {Λ a : ℝ} (hΛ : 1 ≤ Λ) (ha : 0 < a)
    (haL : √Λ ^ 3 * a ≤ 1 / 4) :
    ∃ P : ℕ, ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Space n) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M]
      (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
      (S : Set M), IsCompact S → (∀ x ∈ S, ∃ φ, IsScaleChart g Λ x φ) →
      ∃ (T : Finset M) (φ : M → Space n → M), ↑T ⊆ S ∧ (∀ i ∈ T, IsScaleChart g Λ i (φ i)) ∧
        (∀ x ∈ S, ∃ i ∈ T, ∃ w ∈ Metric.closedBall (0 : Space n) (a / 2), φ i w = x) ∧
        ∀ x ∈ S, ∀ T' ⊆ T, (∀ i ∈ T', x ∈ φ i '' Metric.closedBall 0 a) → T'.card ≤ P := by
  classical
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  set L := √Λ with hL_def
  have hL1 : 1 ≤ L := Real.one_le_sqrt.2 hΛ
  have hL : 0 < L := one_pos.trans_le hL1
  have haL1 : a ≤ L ^ 3 * a := le_mul_of_one_le_left ha.le (one_le_pow₀ hL1)
  have ha1 : a < 1 := by linarith
  set θ := a / (4 * L ^ 2) with hθ_def
  have hθ : 0 < θ := by positivity
  set η := a / (4 * L ^ 3) with hη_def
  have hη : 0 < η := by positivity
  have hη1 : η < 1 := by
    refine lt_of_le_of_lt (div_le_self ha.le ?_) ha1
    linarith [one_le_pow₀ hL1 (n := 3)]
  have hθ1 : θ * L * L < 1 / 2 := by
    have e2 : θ * L * L = a / 4 := by rw [hθ_def]; field_simp
    linarith
  obtain ⟨cov, -, hcovf, hcov⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : Space n) (1 / 2)) (e := θ / (2 * L ^ 2)) (by positivity)
  refine ⟨hcovf.toFinset.card, fun M _ _ _ _ g S hS hchart => ?_⟩
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  set φ : M → Space n → M := fun x =>
    if h : ∃ φ, IsScaleChart g Λ x φ then h.choose else fun _ => x with hφ_def
  have hφ : ∀ x ∈ S, IsScaleChart g Λ x (φ x) := fun x hx => by
    simp only [hφ_def, dif_pos (hchart x hx)]
    exact (hchart x hx).choose_spec
  set k : M → ℝ := fun x => √(Global.scal g x)
  have hk : ∀ x ∈ S, 0 < k x := fun x hx => Real.sqrt_pos.2 (hφ x hx).scal_pos
  have hkz : ∀ x ∈ S, ∀ z ∈ Metric.ball (0 : Space n) 1,
      k x ≤ L * k (φ x z) ∧ k (φ x z) ≤ L * k x := fun x hx z hz =>
    ⟨(Real.sqrt_le_sqrt ((hφ x hx).le_scal z hz)).trans_eq (Real.sqrt_mul hΛ0.le _),
      (Real.sqrt_le_sqrt ((hφ x hx).scal_le z hz)).trans_eq (Real.sqrt_mul hΛ0.le _)⟩
  -- a finite cover by small images and a subfamily of centres that are apart
  choose e hes heφ _ _ using fun x hx => (hφ x hx).exists_openPartialHomeomorph
  obtain ⟨F, hF⟩ := hS.elim_finite_subcover (fun x : S => φ x '' Metric.ball 0 η)
    (fun x => by
      rw [← heφ x x.2]
      exact (e x x.2).isOpen_image_of_subset_source Metric.isOpen_ball
        (hes x x.2 ▸ Metric.ball_subset_ball hη1.le))
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, 0, Metric.mem_ball_self hη, (hφ x hx).map_zero⟩
  set F' : Finset M := F.map (Function.Embedding.subtype _)
  have hF'S : ∀ j ∈ F', j ∈ S := fun j hj => by
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hj
    exact y.2
  set apart : Finset M → Prop := fun T =>
    ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ENNReal.ofReal (θ / k i) ≤ Manifold.riemannianEDist (𝓡 n) i j
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image (F'.powerset.filter apart)
    Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset F', fun i hi => by simp at hi⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  obtain ⟨hTF, hTapart⟩ := hT
  have hTS : ∀ i ∈ T, i ∈ S := fun i hi => hF'S i (hTF hi)
  have hmem : ∀ i ∈ S, ∀ j, Manifold.riemannianEDist (𝓡 n) i j <
      ENNReal.ofReal (1 / 2 / (L * k i)) →
      ∃ w ∈ Metric.closedBall (0 : Space n) (1 / 2), φ i w = j ∧ k i ≤ L * k j ∧ k j ≤ L * k i := by
    intro i hi j hij
    obtain ⟨w, hw, hwq⟩ := (hφ i hi).exists_eq_of_lt hΛ0 (r := 1 / 2) (by norm_num) (by norm_num)
      (show j ∈ Riemannian.ball g i (1 / 2 / (L * k i)) from hij)
    have := hkz i hi w (Metric.closedBall_subset_ball (by norm_num) hw)
    rw [hwq] at this
    exact ⟨w, hw, hwq, this⟩
  have hnear : ∀ j ∈ F', ∃ i ∈ T,
      Manifold.riemannianEDist (𝓡 n) i j < ENNReal.ofReal (θ * L / k i) := by
    intro j hj
    have hθk : ∀ p ∈ S, θ / k p ≤ θ * L / k p := fun p hp =>
      div_le_div_of_nonneg_right (le_mul_of_one_le_right hθ.le hL1) (hk p hp).le
    by_contra hcon
    push Not at hcon
    have hjT : j ∉ T := fun hjT => (hcon j hjT).not_gt (by
      rw [Manifold.riemannianEDist_self]
      exact ENNReal.ofReal_pos.2 (div_pos (mul_pos hθ hL) (hk j (hF'S j hj))))
    have hsym : ∀ i ∈ T, ENNReal.ofReal (θ / k j) ≤ Manifold.riemannianEDist (𝓡 n) j i := by
      intro i hi
      by_contra hlt
      rw [not_le] at hlt
      have hkj := hk j (hF'S j hj)
      obtain ⟨w, -, -, -, hk'⟩ := hmem j (hF'S j hj) i (hlt.trans_le (ENNReal.ofReal_le_ofReal (by
        rw [← div_div]
        refine div_le_div_of_nonneg_right ((le_div_iff₀ hL).2 ?_) hkj.le
        linarith [mul_le_mul_of_nonneg_left hL1 (mul_pos hθ hL).le])))
      refine (hcon i hi).not_gt ?_
      rw [Manifold.riemannianEDist_comm]
      refine hlt.trans_le (ENNReal.ofReal_le_ofReal ?_)
      rw [div_le_div_iff₀ hkj (hk i (hTS i hi)), mul_assoc]
      exact mul_le_mul_of_nonneg_left hk' hθ.le
    have h := hmax (insert j T) (Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 (Finset.insert_subset hj hTF), fun p hp q hq hne => ?_⟩)
    · rw [Finset.card_insert_of_notMem hjT] at h
      omega
    rcases Finset.mem_insert.1 hp with h1 | h1 <;> rcases Finset.mem_insert.1 hq with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1]; exact hsym q h2
    · rw [h2]
      exact (ENNReal.ofReal_le_ofReal (hθk p (hTS p h1))).trans (hcon p h1)
    · exact hTapart p h1 q h2 hne
  refine ⟨T, φ, hTS, fun i hi => hφ i (hTS i hi), fun x hx => ?_, fun x hx T' hT' hin => ?_⟩
  · obtain ⟨y, hy, z, hz, rfl⟩ := mem_iUnion₂.1 (hF hx)
    have hj : (y : M) ∈ F' := Finset.mem_map.2 ⟨y, hy, rfl⟩
    obtain ⟨i, hi, hij⟩ := hnear _ hj
    have hki := hk i (hTS i hi)
    obtain ⟨-, -, -, hkij, -⟩ := hmem i (hTS i hi) y (hij.trans_le (ENNReal.ofReal_le_ofReal (by
      rw [← div_div]
      exact div_le_div_of_nonneg_right ((le_div_iff₀ hL).2 hθ1.le) hki.le)))
    have hd := (hφ y y.2).riemannianEDist_le (Metric.mem_ball_self one_pos)
      (Metric.ball_subset_ball hη1.le hz)
    rw [(hφ y y.2).map_zero, sub_zero] at hd
    have h0 : 0 ≤ L * ‖z‖ / k y := div_nonneg (mul_nonneg hL.le (norm_nonneg _)) (hk y y.2).le
    have h1 : L * ‖z‖ / k y ≤ L ^ 2 * η / k i := by
      rw [div_le_div_iff₀ (hk y y.2) hki]
      calc L * ‖z‖ * k i ≤ L * η * (L * k y) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hz).le hL.le) hkij
              hki.le (by positivity)
        _ = _ := by ring
    have e3 : θ * L / k i + L ^ 2 * η / k i = a / 2 / (L * k i) := by
      rw [hθ_def, hη_def]
      field_simp
      ring
    obtain ⟨w, hw, hwq⟩ := (hφ i (hTS i hi)).exists_eq_of_lt hΛ0 (r := a / 2) (half_pos ha)
      (by linarith)
      (show φ y z ∈ Riemannian.ball g i (a / 2 / (L * k i)) from
        lt_of_le_of_lt Manifold.riemannianEDist_triangle
          ((ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd) hij
            hd).trans_le (by
              rw [← ENNReal.ofReal_add (by positivity) h0]
              exact ENNReal.ofReal_le_ofReal ((add_le_add le_rfl h1).trans e3.le))))
    exact ⟨i, hi, w, hw, hwq⟩
  · have hkx := hk x hx
    have hw' : ∀ i ∈ T', ∃ w ∈ Metric.closedBall (0 : Space n) (1 / 2),
        φ x w = i ∧ k i ≤ L * k x := by
      intro i hi
      have hiS := hTS i (hT' hi)
      obtain ⟨z, hz, hzq⟩ := hin i hi
      have hz1 : z ∈ Metric.ball (0 : Space n) 1 := Metric.closedBall_subset_ball ha1 hz
      obtain ⟨hk1, hk2⟩ := hkz i hiS z hz1
      rw [hzq] at hk1 hk2
      have hd := (hφ i hiS).riemannianEDist_le hz1 (Metric.mem_ball_self one_pos)
      rw [hzq, (hφ i hiS).map_zero, zero_sub, norm_neg] at hd
      obtain ⟨w, hw, hwq, -, -⟩ := hmem x hx i (hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
        (div_pos (by norm_num) (mul_pos hL hkx))).2 (by
          show L * ‖z‖ / k i < 1 / 2 / (L * k x)
          rw [div_div, div_lt_div_iff₀ (hk i hiS) (mul_pos two_pos (mul_pos hL hkx))]
          calc L * ‖z‖ * (2 * (L * k x)) ≤ L * a * (2 * (L * (L * k i))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) hL.le)
                  (by linarith [mul_le_mul_of_nonneg_left hk2 hL.le])
                  (by positivity) (by positivity)
            _ = 2 * (L ^ 3 * a) * k i := by ring
            _ ≤ 2 * (1 / 4) * k i :=
                mul_le_mul_of_nonneg_right (by linarith) (hk i hiS).le
            _ < _ := by linarith [hk i hiS])))
      exact ⟨w, hw, hwq, hk1⟩
    choose! w hw hwq hkw using hw'
    have hc : ∀ i ∈ T', ∃ p ∈ hcovf.toFinset, w i ∈ Metric.ball p (θ / (2 * L ^ 2)) := fun i hi => by
      obtain ⟨p, hp, hp'⟩ := mem_iUnion₂.1 (hcov (hw i hi))
      exact ⟨p, hcovf.mem_toFinset.2 hp, hp'⟩
    choose! p hp hpw using hc
    refine Finset.card_le_card_of_injOn p hp fun i hi j hj he => by_contra fun hne => ?_
    have hd := (hTapart i (hT' hi) j (hT' hj) hne).trans_eq
      (show Manifold.riemannianEDist (𝓡 n) i j =
        Manifold.riemannianEDist (𝓡 n) (φ x (w i)) (φ x (w j)) by rw [hwq i hi, hwq j hj])
    have hlt : ‖w j - w i‖ < θ / L ^ 2 := by
      have h1 := mem_ball_iff_norm.1 (hpw i hi)
      have h2 := mem_ball_iff_norm.1 (hpw j hj)
      rw [he, norm_sub_rev] at h1
      have h3 := norm_sub_le_norm_sub_add_norm_sub (w j) (p j) (w i)
      have e2 : θ / L ^ 2 = 2 * (θ / (2 * L ^ 2)) := by field_simp
      linarith
    have hd' := hd.trans ((hφ x hx).riemannianEDist_le
      (Metric.closedBall_subset_ball (by norm_num) (hw i hi))
      (Metric.closedBall_subset_ball (by norm_num) (hw j hj)))
    rw [ENNReal.ofReal_le_ofReal_iff (div_nonneg (mul_nonneg hL.le (norm_nonneg _))
      (Real.sqrt_nonneg _))] at hd'
    change θ / k i ≤ L * ‖w j - w i‖ / k x at hd'
    rw [div_le_div_iff₀ (hk i (hTS i (hT' hi))) hkx] at hd'
    have h4 : θ * k x < θ * k x := calc
      θ * k x ≤ L * ‖w j - w i‖ * k i := hd'
      _ ≤ L * ‖w j - w i‖ * (L * k x) :=
          mul_le_mul_of_nonneg_left (hkw i hi) (mul_nonneg hL.le (norm_nonneg _))
      _ = L ^ 2 * ‖w j - w i‖ * k x := by ring
      _ < θ * k x := mul_lt_mul_of_pos_right ((lt_div_iff₀' (by positivity)).1 hlt) hkx
    exact lt_irrefl _ h4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))

/-- **Squares adding to one**, from finitely many cutoffs one of which is one at each point of
`S`, at most `P` of their supports meeting there, with the bound of the gradients. -/
theorem exists_partition_sq {ι : Type*} [Fintype ι] {ψ : ι → M → ℝ}
    (hψ : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (ψ i)) (hψI : ∀ i x, ψ i x ∈ Icc 0 1) {S : Set M}
    (hcover : ∀ x ∈ S, ∃ i, ψ i x = 1) {P : ℕ}
    (hP : ∀ x ∈ S, ∀ T : Finset ι, (∀ i ∈ T, x ∈ tsupport (ψ i)) → T.card ≤ P) :
    ∃ χ : ι → M → ℝ, (∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (χ i)) ∧
      (∀ i, tsupport (χ i) ⊆ tsupport (ψ i)) ∧
      (∀ x ∈ S, (fun z => ∑ i, χ i z ^ 2) =ᶠ[𝓝 x] fun _ => 1) ∧
      ∀ x ∈ S, ∀ E : ℝ, 0 ≤ E → (∀ i, x ∈ tsupport (ψ i) → ∀ v : TangentSpace (𝓡 n) x,
          |mvfderiv (𝓡 n) (ψ i) x v| ≤ E * √(g.inner x v v)) →
        ∑ i, Global.gradInner g (χ i) (χ i) x ≤ P * (E * (1 + P)) ^ 2 := by
  classical
  set Q : M → ℝ := fun x => ∑ i, ψ i x ^ 2
  set F₀ : ℝ → ℝ := fun t => (√(t + (1 - Real.smoothTransition (4 * t - 2))))⁻¹ with hF₀
  have hFpos : ∀ t, 0 ≤ t → 0 < t + (1 - Real.smoothTransition (4 * t - 2)) := fun t ht => by
    rcases le_or_gt (4 * t - 2) 0 with h | h
    · rw [Real.smoothTransition.zero_of_nonpos h]; linarith
    · linarith [Real.smoothTransition.le_one (4 * t - 2)]
  have hFsm : ∀ t, 0 ≤ t → ContDiffAt ℝ ∞ F₀ t := fun t ht =>
    ((((contDiff_id.add (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)))).contDiffAt).sqrt
        (hFpos t ht).ne').inv (Real.sqrt_ne_zero'.2 (hFpos t ht)))
  have hFeq : ∀ t, 3 / 4 < t → F₀ t = (√t)⁻¹ := fun t ht => by
    rw [hF₀]
    simp [Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * t - 2 by linarith)]
  have hQsm : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ Q := contMDiff_finsetSum fun i _ => (hψ i).pow 2
  have hQnn : ∀ x, 0 ≤ Q x := fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  set χ : ι → M → ℝ := fun i x => ψ i x * F₀ (Q x)
  have hFQ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => F₀ (Q x) := fun x =>
    (hFsm (Q x) (hQnn x)).contMDiffAt.comp x (hQsm x)
  have hχ : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (χ i) := fun i => (hψ i).mul hFQ
  have hQ1 : ∀ x ∈ S, 1 ≤ Q x := fun x hx => by
    obtain ⟨i, hi⟩ := hcover x hx
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => sq_nonneg (ψ j x)) (Finset.mem_univ i))
    rw [hi, one_pow]
  refine ⟨χ, hχ, fun i => tsupport_mul_subset_left, fun x hx => ?_, fun x hx E hE hd => ?_⟩
  · have hev : ∀ᶠ z in 𝓝 x, 3 / 4 < Q z :=
      hQsm.continuous.continuousAt.eventually (Ioi_mem_nhds (by linarith [hQ1 x hx]))
    filter_upwards [hev] with z hz
    simp only [χ, mul_pow, ← Finset.sum_mul, hFeq _ hz, inv_pow, Real.sq_sqrt (hQnn z)]
    exact mul_inv_cancel₀ (by linarith)
  have h0 : ∀ i, x ∉ tsupport (ψ i) → ψ i =ᶠ[𝓝 x] fun _ => 0 := fun i h =>
    notMem_tsupport_iff_eventuallyEq.1 h
  have hPx := hP x hx (Finset.univ.filter fun i => x ∈ tsupport (ψ i))
    fun i hi => (Finset.mem_filter.1 hi).2
  have hψle : ∀ i, |ψ i x| ≤ 1 := fun i =>
    abs_le.2 ⟨by linarith [(hψI i x).1], (hψI i x).2⟩
  have hd' : ∀ i (v : TangentSpace (𝓡 n) x), |mvfderiv (𝓡 n) (ψ i) x v| ≤
      (if x ∈ tsupport (ψ i) then E else 0) * √(g.inner x v v) := by
    intro i v
    split_ifs with h
    · exact hd i h v
    · have : mvfderiv (𝓡 n) (ψ i) x v = 0 := by
        show mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (ψ i) x v = 0
        rw [(h0 i h).mfderiv_eq, mfderiv_const]
        rfl
      simp [this]
  have hdQ : ∀ v : TangentSpace (𝓡 n) x,
      |mvfderiv (𝓡 n) Q x v| ≤ 2 * (P * E) * √(g.inner x v v) := by
    intro v
    have key : ∀ s : Finset ι, |mvfderiv (𝓡 n) (fun z => ∑ i ∈ s, ψ i z ^ 2) x v| ≤
        ∑ i ∈ s, 2 * ((if x ∈ tsupport (ψ i) then E else 0) * √(g.inner x v v)) := by
      intro s
      induction s using Finset.induction with
      | empty => simp [mvfderiv_const]
      | insert b s hb ih =>
        have e : (fun z => ∑ i ∈ insert b s, ψ i z ^ 2) =
            fun z => ψ b z * ψ b z + ∑ i ∈ s, ψ i z ^ 2 :=
          funext fun z => by rw [Finset.sum_insert hb, pow_two]
        have hb' := (hψ b x).mdifferentiableAt (by simp)
        have hs' : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun z => ∑ i ∈ s, ψ i z ^ 2) x :=
          ((contMDiff_finsetSum fun i _ => (hψ i).pow 2) x).mdifferentiableAt (by simp)
        rw [e, mvfderiv_fun_add (show MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun z => ψ b z * ψ b z) x
          from hb'.mul hb') hs', mvfderiv_fun_mul hb' hb',
          Finset.sum_insert hb]
        simp only [add_apply, smul_apply, smul_eq_mul]
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ih)
        rw [abs_mul, two_mul]
        exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (hψle b)).trans (hd' b v))
          ((mul_le_of_le_one_left (abs_nonneg _) (hψle b)).trans (hd' b v))
    refine (key Finset.univ).trans ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_assoc 2]
    gcongr
  have hχd : ∀ i, Global.gradInner g (χ i) (χ i) x ≤
      if x ∈ tsupport (ψ i) then (E * (1 + P)) ^ 2 else 0 := by
    intro i
    split_ifs with h
    · refine Global.gradInner_le_of_abs_mfderiv_le g ((hχ i x).mdifferentiableAt (by simp))
        fun v => ?_
      have hQx := hQ1 x hx
      have hQs : 1 ≤ √(Q x) := Real.one_le_sqrt.2 hQx
      set d := -(1 / (2 * √(Q x))) / √(Q x) ^ 2 with hd_def
      have hdle : |d| ≤ 1 / 2 := by
        rw [hd_def, abs_div, abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 1 / (2 * √(Q x)) by positivity),
          abs_of_nonneg (show (0 : ℝ) ≤ √(Q x) ^ 2 by positivity)]
        exact (div_le_self (by positivity) (one_le_pow₀ hQs)).trans
          (one_div_le_one_div_of_le two_pos (by linarith))
      have hF' : HasDerivAt F₀ d (Q x) :=
        ((Real.hasDerivAt_sqrt (by linarith)).inv (by linarith)).congr_of_eventuallyEq
          (eventually_of_mem (Ioi_mem_nhds (by linarith : (3 : ℝ) / 4 < Q x)) hFeq)
      have hQd := ((hQsm x).mdifferentiableAt (by simp)).hasMFDerivAt
      have eF : mvfderiv (𝓡 n) (fun z => F₀ (Q z)) x v = mvfderiv (𝓡 n) Q x v * d :=
        congrArg (fun A : TangentSpace (𝓡 n) x →L[ℝ] ℝ => A v)
          (hF'.hasFDerivAt.hasMFDerivAt.comp x hQd).mfderiv
      have e : mvfderiv (𝓡 n) (χ i) x v =
          ψ i x * d * mvfderiv (𝓡 n) Q x v + (√(Q x))⁻¹ * mvfderiv (𝓡 n) (ψ i) x v := by
        rw [mvfderiv_fun_mul ((hψ i x).mdifferentiableAt (by simp))
          ((hFQ x).mdifferentiableAt (by simp))]
        simp only [add_apply, smul_apply, smul_eq_mul, eF,
          hFeq _ (by linarith : (3 : ℝ) / 4 < Q x)]
        ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (√(Q x))⁻¹ by positivity)]
      calc _ ≤ 1 * (1 / 2) * (2 * (P * E) * √(g.inner x v v)) + 1 * (E * √(g.inner x v v)) :=
            add_le_add (mul_le_mul (mul_le_mul (hψle i) hdle (abs_nonneg _) zero_le_one) (hdQ v)
              (abs_nonneg _) (by norm_num))
              (mul_le_mul (inv_le_one_of_one_le₀ hQs) (hd i h v) (abs_nonneg _) zero_le_one)
        _ = _ := by ring
    · rw [gradInner_eq_zero_of_eventuallyEq g ((h0 i h).mono fun z hz => by simp [χ, hz])]
  refine (Finset.sum_le_sum fun i _ => hχd i).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hPx) (sq_nonneg _)

/-- **The gain of entropy where the geometry is bounded at the scale of the curvature.** -/
theorem exists_gain_of_scaleChart (n : ℕ) (hn : 1 ≤ n) (Λ₀ : ℝ) (hΛ₀ : 1 ≤ Λ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Space n) M]
      [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
      (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
      (τ K : ℝ) (v : M → ℝ), 0 < τ → ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v →
      (∀ x, v x ≠ 0 → ∃ φ, IsScaleChart g Λ₀ x φ) →
      (∀ x, v x ≠ 0 → K ≤ Global.scal g x) →
        (τ * K / 2 - C) * (∫ y, v y ^ 2 ∂(Riemannian.volumeMeasure g)) +
          Real.negMulLog (∫ y, v y ^ 2 ∂(Riemannian.volumeMeasure g)) ≤
            Global.entropySq g τ v := by
  classical
  set Λ := 4 * Λ₀ ^ 2
  have hΛ : 1 ≤ Λ := by linarith [one_le_pow₀ hΛ₀ (n := 2)]
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  set L := √Λ with hL_def
  have hL1 : 1 ≤ L := Real.one_le_sqrt.2 hΛ
  have hL : 0 < L := one_pos.trans_le hL1
  set a := 1 / (4 * L ^ 3) with ha_def
  have ha : 0 < a := by positivity
  have haL : L ^ 3 * a = 1 / 4 := by rw [ha_def]; field_simp
  have ha1 : a < 1 := by linarith [le_mul_of_one_le_left ha.le (one_le_pow₀ hL1 (n := 3))]
  let β : ContDiffBump (0 : Space n) := ⟨a / 2, a, half_pos ha, half_lt_self ha⟩
  obtain ⟨B, hB⟩ := (β.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (β.contDiff.continuous_fderiv (n := ∞) (by simp))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨P, hP⟩ := exists_scaleChart_cover.{u} n hΛ ha haL.le
  obtain ⟨C, hC⟩ := exists_le_entropySq_of_scaleChart.{u} n hn Λ hΛ0
  set D := (B * (L * L)) * (1 + (P : ℝ))
  set A := max 1 (16 * ((P : ℝ) * D ^ 2))
  refine ⟨max 0 (C + Λ + (n : ℝ) / 2 * |1 + Real.log (1 / Λ / (2 * (n + 1)))| + P +
    (n : ℝ) / 2 * Real.log A), le_max_left _ _, fun M _ _ _ _ _ _ _ g τ K v hτ hv hv0 hK => ?_⟩
  have hchart : ∀ x ∈ tsupport v, ∃ φ, IsScaleChart g Λ x φ := fun x hx =>
    exists_isScaleChart_of_mem_closure hΛ₀ (S := Function.support v) hv0 hx
  obtain ⟨T, φ, -, hφ, hcov, hmult⟩ :=
    hP M g (tsupport v) (isClosed_tsupport v).isCompact hchart
  choose ψ hψ hψI hψ1 hψs hψd using fun i : T =>
    (hφ i i.2).exists_cutoff hΛ0 β (show β.rOut < 1 from ha1) hB
  have hcard : ∀ x ∈ tsupport v, ∀ T' : Finset T,
      (∀ i ∈ T', x ∈ tsupport (ψ i)) → T'.card ≤ P := by
    intro x hx T' hT'
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    refine hmult x hx _ (fun i hi => ?_) fun i hi => ?_
    · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
      exact j.2
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
      exact hψs j (hT' j hj)
  obtain ⟨χ, hχ, hχs, h1, hgrad⟩ := exists_partition_sq g hψ hψI (S := tsupport v) (fun x hx => by
    obtain ⟨i, hi, w, hw, rfl⟩ := hcov x hx
    exact ⟨⟨i, hi⟩, hψ1 ⟨i, hi⟩ w hw⟩) hcard
  have hA1 : 1 ≤ A := le_max_left _ _
  have hτA : 0 < τ / A := div_pos hτ (one_pos.trans_le hA1)
  have hsuppi : ∀ i : T, tsupport (fun x => χ i x * v x) ⊆ φ i '' Metric.ball 0 1 := fun i =>
    (tsupport_mul_subset_left (f := χ i) (g := v)).trans
      ((hχs i).trans ((hψs i).trans (image_mono (Metric.closedBall_subset_ball ha1))))
  have key := le_entropySq_of_pieces g (K := K) (A := A) (P := P) (b := 1 / Λ) (B := Λ) (C := C)
    (χ := χ) (σ := fun i : T => (Global.scal g i)⁻¹) (by positivity) hτ hA1 hv hχ h1
    (fun x hx => hcard x hx _ fun i hi =>
      hχs i (subset_tsupport _ (Finset.mem_filter.1 hi).2))
    (fun x hx => by
      obtain ⟨φx, hφx⟩ := hchart x hx
      set k := √(Global.scal g x)
      have hk : 0 ≤ k := Real.sqrt_nonneg _
      refine (mul_le_mul_of_nonneg_left (hgrad x hx (B * (L * L) * k) (by positivity)
        fun i hi w => ?_) (by norm_num)).trans ?_
      · refine (hψd i x w).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
        obtain ⟨z, hz, rfl⟩ := hψs i hi
        have hle : √(Global.scal g i) ≤ L * k :=
          (Real.sqrt_le_sqrt ((hφ i i.2).le_scal z (Metric.closedBall_subset_ball ha1 hz))).trans_eq
            (Real.sqrt_mul hΛ0.le _)
        have := mul_le_mul_of_nonneg_left hle (mul_nonneg hB0 hL.le)
        show B * (L * √(Global.scal g i)) ≤ _
        linarith
      calc 16 * ((P : ℝ) * (B * (L * L) * k * (1 + P)) ^ 2) =
            16 * ((P : ℝ) * D ^ 2) * k ^ 2 := by ring
        _ ≤ A * Global.scal g x := by
          rw [Real.sq_sqrt hφx.scal_pos.le]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) hφx.scal_pos.le)
    (fun i => inv_pos.2 (hφ i i.2).scal_pos)
    (fun i x hx => by
      obtain ⟨z, hz, rfl⟩ := hsuppi i (subset_tsupport _ hx)
      have hR := (hφ i i.2).scal_pos
      refine ⟨?_, ?_⟩
      · rw [inv_mul_eq_div, div_le_div_iff₀ hΛ0 hR, one_mul, mul_comm _ Λ]
        exact (hφ i i.2).le_scal z hz
      · rw [inv_mul_le_iff₀ hR, mul_comm _ Λ]
        exact (hφ i i.2).scal_le z hz)
    (fun i => hC M g _ _ (hφ i i.2) _
      ⟨lt_min (inv_pos.2 (hφ i i.2).scal_pos) hτA, min_le_left _ _⟩ _ ((hχ i).mul hv) (hsuppi i))
    hK
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_right (sub_le_sub_left (le_max_right _ _) _)
    (integral_nonneg fun x => sq_nonneg _)) le_rfl) key

end Riemannian.Surgery
