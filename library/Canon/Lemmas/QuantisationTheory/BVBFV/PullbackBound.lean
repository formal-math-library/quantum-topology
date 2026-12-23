/-
A bound for forms with logarithmic corners of top degree in placed coordinates.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterVelocity

/-!
# Bounds of top forms with logarithmic corners

In coordinates placed in a Euclidean space a form of top degree which is a combination of
products of logarithms of scales with pull-backs of continuous forms along the blow-up map is
bounded by a function which is integrable on bounded sets.

## Main results

* `QuantisationTheory.BVBFV.exists_placing_chart`: an immersion places a small ball.
* `QuantisationTheory.BVBFV.exists_abs_logarithmicMonomial_le`: powers of logarithms of scales grow
  slower than any negative power.
* `QuantisationTheory.BVBFV.exists_pullbackBound`: the bound.
-/

open MeasureTheory Module Set Function Filter
open FieldTheoryResults.BVBFV
open scoped ContDiff Topology NNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m D : ℕ}

/-- A smooth immersion near a point places a small ball around it. -/
theorem exists_placing_chart {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin D)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U)
    {a₀ : EuclideanSpace ℝ (Fin n)} (ha₀ : a₀ ∈ U) (hinj : Injective (fderiv ℝ h a₀))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ η M : ℝ, 0 < η ∧ 1 ≤ M ∧ Metric.closedBall a₀ η ⊆ U ∧
      ∀ a ∈ Metric.closedBall a₀ η, ‖h a - h a₀‖ ≤ τ ∧ ‖fderiv ℝ h a‖ ≤ M ∧
        ∀ b ∈ Metric.closedBall a₀ η, ‖fderiv ℝ h a - fderiv ℝ h b‖ ≤ M * ‖a - b‖ ∧
          ‖h a - h b - fderiv ℝ h b (a - b)‖ ≤ M * ‖a - b‖ ^ 2 ∧ ‖a - b‖ ≤ M * ‖h a - h b‖ := by
  obtain ⟨η₁, hη₁, hη₁U⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds ha₀)
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ h) U := hh.fderiv_of_isOpen hU le_rfl
  have hderiv : ∀ a ∈ U, HasFDerivAt h (fderiv ℝ h a) a := fun a ha =>
    ((hh.differentiableOn (by simp)).differentiableAt (hU.mem_nhds ha)).hasFDerivAt
  obtain ⟨K, hK⟩ := ((hd.mono hη₁U).of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)
    ).exists_lipschitzOnWith one_ne_zero (convex_closedBall a₀ η₁) (isCompact_closedBall a₀ η₁)
  obtain ⟨L, hL0, hL⟩ := LinearMap.exists_antilipschitzWith (fderiv ℝ h a₀).toLinearMap
    (LinearMap.ker_eq_bot.2 hinj)
  have hev : ∀ᶠ a in 𝓝 a₀, ‖h a - h a₀‖ ≤ τ := by
    filter_upwards [((hh.continuousOn.continuousAt (hU.mem_nhds ha₀)).eventually
      (Metric.ball_mem_nhds _ hτ))] with a ha
    exact (mem_ball_iff_norm.1 ha).le
  obtain ⟨η₂, hη₂, hη₂ev⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
  obtain ⟨B, hB⟩ := (isCompact_closedBall a₀ η₁).exists_bound_of_continuousOn
    (hd.continuousOn.mono hη₁U)
  let η := min η₁ (min η₂ (1 / (2 * ((L : ℝ) * ((K : ℝ) + 1)))))
  have hL0' : (0 : ℝ) < L := hL0
  have hη : 0 < η := lt_min hη₁ (lt_min hη₂ (by positivity))
  have hsub : Metric.closedBall a₀ η ⊆ Metric.closedBall a₀ η₁ :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  let M := max 1 (max B (max K (2 * (L : ℝ))))
  have hKM : (K : ℝ) ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨η, M, hη, le_max_left _ _, hsub.trans hη₁U, fun a ha => ⟨hη₂ev
    (Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _)) ha),
    (hB a (hsub ha)).trans ((le_max_left _ _).trans (le_max_right _ _)), fun b hb => ⟨?_, ?_, ?_⟩⟩⟩
  · exact (hK.norm_sub_le (hsub ha) (hsub hb)).trans (by gcongr)
  · have hs : Convex ℝ (Metric.closedBall a₀ η₁ ∩ Metric.closedBall b ‖a - b‖) :=
      (convex_closedBall _ _).inter (convex_closedBall _ _)
    refine ((hs.norm_image_sub_le_of_norm_hasFDerivWithin_le' (C := (K : ℝ) * ‖a - b‖)
      (fun x hx => (hderiv x (hη₁U hx.1)).hasFDerivWithinAt) (fun x hx => ?_)
      ⟨hsub hb, Metric.mem_closedBall_self (norm_nonneg _)⟩
      ⟨hsub ha, by rw [mem_closedBall_iff_norm]⟩)).trans ?_
    · exact (hK.norm_sub_le hx.1 (hsub hb)).trans (mul_le_mul_of_nonneg_left
        (mem_closedBall_iff_norm.1 hx.2) K.2)
    · rw [sq, ← mul_assoc]
      gcongr
  · have happrox : ‖h a - h b - fderiv ℝ h a₀ (a - b)‖ ≤ (K : ℝ) * η * ‖a - b‖ := by
      refine (convex_closedBall a₀ η).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun x hx => (hderiv x (hη₁U (hsub hx))).hasFDerivWithinAt) (fun x hx => ?_) hb ha
      exact (hK.norm_sub_le (hsub hx) (Metric.mem_closedBall_self hη₁.le)).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hx) K.2)
    have hlow : ‖a - b‖ ≤ L * ‖fderiv ℝ h a₀ (a - b)‖ := by
      simpa [dist_eq_norm] using hL.le_mul_dist (a - b) 0
    have hsmall : (L : ℝ) * ((K : ℝ) * η) ≤ 1 / 2 := by
      have h1 : η ≤ 1 / (2 * ((L : ℝ) * ((K : ℝ) + 1))) := (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith [mul_pos hL0' hη]
    have htri : ‖fderiv ℝ h a₀ (a - b)‖ ≤ ‖h a - h b‖ + K * η * ‖a - b‖ :=
      (norm_le_norm_add_norm_sub' _ (h a - h b)).trans
        (add_le_add le_rfl ((norm_sub_rev _ _).trans_le happrox))
    have h2 := mul_le_mul_of_nonneg_left htri hL0'.le
    have h3 := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (a - b))
    have h4 : 2 * (L : ℝ) * ‖h a - h b‖ ≤ M * ‖h a - h b‖ := mul_le_mul_of_nonneg_right
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (norm_nonneg _)
    nlinarith

/-- A product of powers of logarithms of bounded scales is at most a multiple of any bound of a
negative power of all of them. -/
theorem exists_abs_logarithmicMonomial_le (p : Finset (Fin m) → ℕ) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (x : Fin m → EuclideanSpace ℝ (Fin D)) (Z : ℝ), 1 ≤ Z →
      (∀ S : Finset (Fin m), 2 ≤ S.card →
        0 < clusterScale x S ∧ clusterScale x S ≤ R ∧ clusterScale x S ^ (-δ) ≤ Z) →
      |logarithmicMonomial x p| ≤ A * Z := by
  classical
  let P := Finset.univ.filter fun S : Finset (Fin m) => 2 ≤ S.card
  let K : ℝ := ((∑ S ∈ P, p S : ℕ) : ℝ) + 1
  have hK : 0 < K := by positivity
  let a : ℝ := K / δ + |Real.log R|
  have ha : 0 ≤ a := by positivity
  refine ⟨a ^ (∑ S ∈ P, p S), by positivity, fun x Z hZ h => ?_⟩
  have hlog : ∀ S ∈ P, |Real.log (clusterScale x S)| ≤ a * Z ^ (1 / K) := by
    intro S hS
    obtain ⟨hr, hrR, hrZ⟩ := h S (Finset.mem_filter.1 hS).2
    set r := clusterScale x S
    have h1 : (1 : ℝ) ≤ Z ^ (1 / K) := Real.one_le_rpow hZ (by positivity)
    have hup : Real.log r ≤ a * Z ^ (1 / K) :=
      (((Real.log_le_log hr hrR).trans (le_abs_self _)).trans
        (le_add_of_nonneg_left (by positivity))).trans (le_mul_of_one_le_right ha h1)
    have hdown : -Real.log r ≤ a * Z ^ (1 / K) := by
      have h2 := Real.log_le_rpow_div (inv_nonneg.2 hr.le) (div_pos hδ hK)
      rw [Real.log_inv, ← Real.rpow_neg_one, ← Real.rpow_mul hr.le,
        show (-1 : ℝ) * (δ / K) = -δ * (1 / K) by ring, Real.rpow_mul hr.le] at h2
      refine h2.trans ?_
      rw [div_eq_mul_inv, inv_div, mul_comm]
      exact mul_le_mul (le_add_of_nonneg_right (abs_nonneg _))
        (Real.rpow_le_rpow (Real.rpow_nonneg hr.le _) hrZ (by positivity))
        (Real.rpow_nonneg (Real.rpow_nonneg hr.le _) _) ha
    exact abs_le.2 ⟨by linarith, hup⟩
  rw [logarithmicMonomial, Finset.abs_prod]
  refine (Finset.prod_le_prod (fun S _ => abs_nonneg _) fun S hS =>
    (abs_pow _ _).trans_le (pow_le_pow_left₀ (abs_nonneg _) (hlog S hS) (p S))).trans ?_
  rw [Finset.prod_pow_eq_pow_sum, mul_pow, ← Real.rpow_natCast (Z ^ (1 / K)),
    ← Real.rpow_mul (zero_le_one.trans hZ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Real.rpow_le_rpow_of_exponent_le hZ ?_).trans_eq (Real.rpow_one Z)
  rw [one_div_mul_eq_div, div_le_one hK]
  simp [K]

/-- **The bound** of a form of top degree with logarithmic corners in placed coordinates. -/
theorem exists_pullbackBound {γ : Type*} {cl : Fin m → γ}
    {B : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin D)}
    {g' : Fin m → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin D)} {M R : ℝ}
    (h : IsPlacing cl B g g' M) (hR : ∀ r, ∀ a ∈ B r, ‖g r a‖ ≤ R) {q J : ℕ}
    (p : Fin J → Finset (Fin m) → ℕ)
    (Θ : Fin J → BlowupSpace D m → BlowupSpace D m [⋀^Fin q]→L[ℝ] ℝ)
    (hΘ : ∀ j, Continuous (Θ j)) (e : Basis (Fin q) ℝ (Fin m → EuclideanSpace ℝ (Fin n))) :
    ∃ G : (Fin m → EuclideanSpace ℝ (Fin n)) → ℝ,
      (∀ S, Bornology.IsBounded S → IntegrableOn G S) ∧
      ∀ z, (∀ r, z r ∈ B r) → (∀ a b, cl a = cl b → a ≠ b → z a ≠ z b) →
        |∑ j, logarithmicMonomial (fun r => g r (z r)) (p j) *
          Θ j (blowupMap fun r => g r (z r)) fun i =>
            fderiv ℝ blowupMap (fun r => g r (z r)) fun r => g' r (z r) (e i r)| ≤ G z := by
  classical
  obtain ⟨C, δ, f, hC, hδ, hfm, hfint, hf⟩ := exists_nearDilationBound cl e
  obtain ⟨C', hC'⟩ := exists_velocityBound h hC
  have hM : 0 < M := zero_lt_one.trans_le h.one_le
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ j, ∀ b ∈ Metric.closedBall (0 : BlowupSpace D m) (max |R| 1),
      ‖Θ j b‖ ≤ T := by
    choose T hT using fun j => (isCompact_closedBall (0 : BlowupSpace D m) (max |R| 1)
      ).exists_bound_of_continuousOn (hΘ j).continuousOn
    exact ⟨∑ j, |T j|, fun j b hb => (hT j b hb).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg (T i)) (Finset.mem_univ j)))⟩
  have hS : ∀ S : Finset (Fin m), Continuous fun x : Fin m → EuclideanSpace ℝ (Fin D) =>
      clusterScale x S := fun S => by
    simp only [clusterScale_eq_norm]
    fun_prop
  choose Rs hRs using fun S : Finset (Fin m) => (isCompact_closedBall
    (0 : Fin m → EuclideanSpace ℝ (Fin D)) |R|).exists_bound_of_continuousOn (hS S).continuousOn
  choose A hA0 hA using fun j =>
    exists_abs_logarithmicMonomial_le (D := D) (p j) (∑ S, |Rs S|) hδ
  let P := Finset.univ.filter fun s : (Fin m × Fin m) × Fin n => s.1.1 ≠ s.1.2
  let Z : (Fin m → EuclideanSpace ℝ (Fin n)) → ℝ := fun z =>
    (2 * M) ^ δ * (1 + ∑ s ∈ P, |z s.1.1 s.2 - z s.1.2 s.2| ^ (-δ))
  let c : ℝ := (∑ j, A j) * (|T| * |C'| ^ q)
  refine ⟨fun z => c * (Z z * f z), fun S hS => ?_, fun z hz hne => ?_⟩
  · have hsum : IntegrableOn (fun z => f z + ∑ s ∈ P, f z * |z s.1.1 s.2 - z s.1.2 s.2| ^ (-δ)) S :=
      Integrable.add (hfint S hS).1 (integrable_finsetSum _ fun s hs =>
        (hfint S hS).2 s.1.1 s.1.2 (Finset.mem_filter.1 hs).2 s.2)
    refine (Integrable.const_mul hsum (c * (2 * M) ^ δ)).congr (Eventually.of_forall fun z => ?_)
    simp only [Z, ← Finset.mul_sum]
    ring
  set x := fun r => g r (z r) with hxdef
  have hxinj : Injective x := h.injective hz hne
  have hxR : ‖x‖ ≤ |R| := (pi_norm_le_iff_of_nonneg (abs_nonneg R)).2 fun r =>
    (hR r _ (hz r)).trans (le_abs_self R)
  obtain ⟨hf0, hfb⟩ := hf z hne
  have hsum : ∀ t : (Fin m → EuclideanSpace ℝ (Fin n)),
      0 ≤ ∑ s ∈ P, |t s.1.1 s.2 - t s.1.2 s.2| ^ (-δ) := fun t =>
    Finset.sum_nonneg fun s _ => Real.rpow_nonneg (abs_nonneg _) _
  have h2M : 1 ≤ (2 * M) ^ δ := Real.one_le_rpow (by linarith [h.one_le]) hδ.le
  have hZ : 1 ≤ Z z := one_le_mul_of_one_le_of_one_le h2M (le_add_of_nonneg_right (hsum z))
  have hscale : ∀ S : Finset (Fin m), 2 ≤ S.card → 0 < clusterScale x S ∧
      clusterScale x S ≤ ∑ S, |Rs S| ∧ clusterScale x S ^ (-δ) ≤ Z z := by
    intro S hcard
    have hpos := clusterScale_pos hcard hxinj
    refine ⟨hpos, ((le_abs_self _).trans (hRs S x (mem_closedBall_zero_iff.2 hxR))).trans
      ((le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (Rs i))
        (Finset.mem_univ S))), ?_⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hcard
    have hd := norm_sub_le_two_mul_clusterScale x ha hb
    have hkey : ∀ t : ℝ, 0 < t → t ≤ 2 * M * clusterScale x S →
        clusterScale x S ^ (-δ) ≤ (2 * M) ^ δ * t ^ (-δ) := by
      intro t ht hle
      have := Real.rpow_le_rpow_of_nonpos ht hle (neg_nonpos.2 hδ.le)
      rw [Real.mul_rpow (by positivity) hpos.le, Real.rpow_neg (by positivity : 0 ≤ 2 * M),
        inv_mul_le_iff₀ (Real.rpow_pos_of_pos (by positivity) δ)] at this
      exact this
    by_cases hcl : cl a = cl b
    · obtain ⟨hB, hg, -⟩ := h.congr a b hcl
      have hlow : ‖z a - z b‖ ≤ 2 * M * clusterScale x S := by
        have h1 := h.lower a _ (hz a) _ (hB ▸ hz b)
        rw [congrFun hg (z b)] at h1
        exact (h1.trans (mul_le_mul_of_nonneg_left hd hM.le)).trans_eq (by ring)
      obtain ⟨i, hi⟩ := exists_abs_apply_eq_supNorm (sub_ne_zero.2 (hne a b hcl hab))
      have hi0 : 0 < |z a i - z b i| :=
        ((supNorm_pos (sub_ne_zero.2 (hne a b hcl hab))).trans_eq hi).trans_eq (by simp)
      have hile : |z a i - z b i| ≤ 2 * M * clusterScale x S :=
        (le_of_eq (by simp)).trans ((PiLp.norm_apply_le (z a - z b) i).trans hlow)
      refine (hkey _ hi0 hile).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact (Finset.single_le_sum (f := fun s : (Fin m × Fin m) × Fin n =>
        |z s.1.1 s.2 - z s.1.2 s.2| ^ (-δ)) (fun s _ => Real.rpow_nonneg (abs_nonneg _) _)
        (a := ((a, b), i)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩)).trans
          (le_add_of_nonneg_left zero_le_one)
    · have h1 : (1 : ℝ) ≤ 2 * M * clusterScale x S :=
        ((h.apart a b hcl _ (hz a) _ (hz b)).trans
          (mul_le_mul_of_nonneg_left hd hM.le)).trans_eq (by ring)
      refine (hkey 1 one_pos h1).trans ?_
      rw [Real.one_rpow]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hsum z)) (by positivity)
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)).trans_eq
    (b := ∑ j, A j * Z z * (|T| * |C'| ^ q * f z)) (by simp only [c, Finset.sum_mul]; congr! 1; ring)
  rw [abs_mul]
  refine mul_le_mul (hA j x (Z z) hZ hscale) ?_ (abs_nonneg _)
    (mul_nonneg (hA0 j) (zero_le_one.trans hZ))
  let G : (Fin m → EuclideanSpace ℝ (Fin n)) →L[ℝ] BlowupSpace D m :=
    (fderiv ℝ blowupMap x).comp (ContinuousLinearMap.pi fun r =>
      (g' r (z r)).comp (ContinuousLinearMap.proj r))
  refine hfb ((Θ j (blowupMap x)).compContinuousLinearMap G).toAlternatingMap _ fun v hv => ?_
  have hbd : ∀ i, ‖G (v i)‖ ≤ |C'| := fun i => (hC' z hz hne (v i) (hv i)).trans (le_abs_self _)
  show ‖(Θ j (blowupMap x)) fun i => G (v i)‖ ≤ _
  refine ((Θ j (blowupMap x)).le_opNorm _).trans (mul_le_mul ?_ ?_ (by positivity) (abs_nonneg T))
  · refine (hT j _ (mem_closedBall_zero_iff.2 ((norm_blowupMap_le x).trans ?_))).trans
      (le_abs_self T)
    exact max_le_max hxR le_rfl
  · exact (Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => hbd i).trans_eq (by simp)

end QuantisationTheory.BVBFV

end
