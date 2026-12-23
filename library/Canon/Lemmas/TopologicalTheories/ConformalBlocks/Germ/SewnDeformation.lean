/-
The defect of the connection scalars of a lift, and sums of sewn series along a path.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.Factor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.SewnSeries
import Canon.Lemmas.FurtherNotions.Ghost.Horizontal

/-!
# Sewn series along a path

The connection of a plumbed curve differs from that of the normalised curve: along a lift the
scalar of the first less the series of the scalars of the second is holomorphic and vanishes at
zero.  Along a path a lift of zero differentiates the sums of the series of horizontal vacua: the
derivative is the value at the operator of the sums plus the series of the scalars.

## Main results

* `FarTopology.ConformalBlocks.exists_scalarDefect`: the defect, with uniform radius and bound.
* `FarTopology.ConformalBlocks.hasDerivAt_sewnSum`: the derivative of the sums along the path.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Topology
open BordismB CFT ModularFunctor Metric Set Filter

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ}

/-- A normalised connection has no poles. -/
theorem IsNormalisedConnectionAt.coeff_eq_zero {c : PointedCurve S m}
    {σ : PointIndex S m → LaurentSeries ℂ} (h : IsNormalisedConnectionAt c σ)
    (i : PointIndex S m) {j : ℤ} (hj : j < 0) : (σ i).coeff j = 0 := by
  let := c.complexStructure.chartedSpace
  obtain ⟨-, η, a, -, h0, -⟩ := h i
  exact h0 j hj

/-- The scalar of the connection is linear in the series of the motion. -/
theorem connectionScalar_smul_add (N K : ℕ) (a b : ℂ)
    (ℓ ℓ' σ : PointIndex S m → LaurentSeries ℂ) :
    connectionScalar N K (fun i => a • ℓ i + b • ℓ' i) σ =
      a * connectionScalar N K ℓ σ + b * connectionScalar N K ℓ' σ := by
  have h : ∀ (x : ℂ) (y z : LaurentSeries ℂ), (y * x • z).coeff (-1) = x * (y * z).coeff (-1) :=
    fun x y z => by
      rw [← HahnSeries.C_mul_eq_smul, mul_left_comm, HahnSeries.C_mul_eq_smul,
        HahnSeries.coeff_smul, smul_eq_mul]
  simp only [connectionScalar, mul_add, HahnSeries.coeff_add, h, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

/-- The operator of the connection is linear in the series of the motion. -/
theorem apply_connectionOperator_smul_add {l : S.points → Weight N K}
    (Φ : Module.Dual ℂ (StateSpace hN l m)) (a b : ℂ)
    (ℓ ℓ' σ : PointIndex S m → LaurentSeries ℂ) (u : StateSpace hN l m) :
    Φ (connectionOperator hN l (fun i => a • ℓ i + b • ℓ' i) σ u) =
      a * (Φ (motionOperator hN l ℓ u) + connectionScalar N K ℓ σ * Φ u) +
        b * (Φ (motionOperator hN l ℓ' u) + connectionScalar N K ℓ' σ * Φ u) := by
  rw [connectionOperator_apply, motionOperator_smul_add, connectionScalar_smul_add]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

/-- **The defect of the scalars along a lift.**  The scalar of the sums of a lift against those of
a series of connections of the plumbed curves, less the series of the scalars of the connection
of the normalised curve, is holomorphic and zero at zero.  Radius and bound depend only on the
constants of growth. -/
theorem exists_scalarDefect (G : S.Glueing p q g S') (N K m n : ℕ) {M R : ℝ} (hR : 1 ≤ R) :
    ∃ r B : ℝ, 0 < r ∧ 0 ≤ B ∧ ∀ (a : ℂ) (ℓ : ℕ → PointIndex S m → LaurentSeries ℂ)
      (σ : PointIndex S m → LaurentSeries ℂ) (σs : ℕ → PointIndex S' m → LaurentSeries ℂ),
      IsSewingLift p q a ℓ n M R → (∀ i, ∀ j < (0 : ℤ), (σ i).coeff j = 0) →
      (∀ i (j : ℤ), ‖(σ i).coeff j‖ ≤ M * R ^ j.natAbs) →
      (∀ i, σs 0 i = σ (glueingPointIndex G i)) →
      (∀ k i, ∀ j < (0 : ℤ), (σs k i).coeff j = 0) →
      (∀ k i (j : ℤ), ‖(σs k i).coeff j‖ ≤ M * R ^ (k + j.natAbs)) →
      ∀ d : ℂ → ℂ, (∀ z, d z = connectionScalar N K
          (fun i => liftSum ℓ n z (glueingPointIndex G i)) (liftSum σs 0 z) -
            ∑' k, connectionScalar N K (ℓ k) σ * z ^ k) →
      DifferentiableOn ℂ d (ball 0 r) ∧ d 0 = 0 ∧ (∀ z ∈ ball (0 : ℂ) r, ‖d z‖ ≤ B) ∧
        ∀ k, ‖connectionScalar N K (ℓ k) σ‖ ≤ B * r⁻¹ ^ k := by
  obtain ⟨r, B, hr, hB, hlift⟩ :=
    exists_connectionScalar_liftSum_bound N K S' m n (M := M) hR
  obtain ⟨A, T, hA, hT, hord⟩ := exists_connectionScalar_order_bound N K S m n (M := M) hR
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  refine ⟨min r (2 * T)⁻¹, B + 2 * A, lt_min hr (by positivity), by linarith,
    fun a ℓ σ σs hℓ hσ hσb h0 hσs hσsb d hd => ?_⟩
  set r' := min r (2 * T)⁻¹
  have hr'0 : 0 < r' := lt_min hr (by positivity)
  have hne := fun i => PointedCurve.glueingPointIndex_ne (m := m) G i
  have hpoles : ∀ k i, ∀ j < -(n : ℤ), (ℓ k (glueingPointIndex G i)).coeff j = 0 :=
    fun k i j hj => hℓ.poles k _ (hne i).1 (hne i).2 j hj
  have hsc : ∀ k, ‖connectionScalar N K (ℓ k) σ‖ ≤ A * T ^ k := hord p q a ℓ σ hℓ hσ hσb
  have hrT : r' * T ≤ 1 / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hT0.le).trans_eq
    (by field_simp)
  obtain ⟨hdiff, hbd, hval⟩ := hlift (fun k i => ℓ k (glueingPointIndex G i)) σs hpoles hσs
    (fun k i j => hℓ.growth k _ j) hσsb
  obtain ⟨han, -, -⟩ := analyticOnNhd_tsum_pow hT0.le hsc (hrT.trans_lt (by norm_num))
  have e : d = fun z => connectionScalar N K
      (liftSum (fun k i => ℓ k (glueingPointIndex G i)) n z) (liftSum σs 0 z) -
        ∑' k, connectionScalar N K (ℓ k) σ * z ^ k := funext hd
  refine ⟨e ▸ (hdiff.mono (ball_subset_ball (min_le_left _ _))).sub han.differentiableOn,
    ?_, fun z hz => ?_, fun k => (hsc k).trans ?_⟩
  · have hz : ∑' k, connectionScalar N K (ℓ k) σ * (0 : ℂ) ^ k = connectionScalar N K (ℓ 0) σ := by
      rw [tsum_eq_single 0 fun k hk => by rw [zero_pow hk, mul_zero], pow_zero, mul_one]
    have hreg : ∀ b, ∀ j < (0 : ℤ), (ℓ 0 (Sum.inl (cond b q p))).coeff j = 0 := fun b j hj => by
      cases b
      exacts [hℓ.left_below 0 j (by omega), hℓ.right_below 0 j (by omega)]
    have hg := connectionScalar_eq_glueing G N K hreg fun b => hσ _
    rw [e]
    simp only [hval, hz, hg, funext h0, sub_self]
  · have hzT : ‖z‖ * T ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 hz).le hT0.le).trans hrT
    rw [e]
    refine (norm_sub_le _ _).trans
      (add_le_add (hbd z (ball_subset_ball (min_le_left _ _) hz)) ?_)
    refine tsum_of_norm_bounded (g := fun k => A * (1 / 2) ^ k)
      ((hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left A) (fun k => ?_)
      |>.trans_eq (by norm_num; ring)
    rw [norm_mul, norm_pow]
    calc ‖connectionScalar N K (ℓ k) σ‖ * ‖z‖ ^ k ≤ A * T ^ k * ‖z‖ ^ k :=
          mul_le_mul_of_nonneg_right (hsc k) (by positivity)
      _ = A * (‖z‖ * T) ^ k := by rw [mul_pow]; ring
      _ ≤ A * (1 / 2) ^ k := by gcongr
  · have hTr : T ≤ r'⁻¹ := by
      rw [← inv_inv T]
      refine inv_anti₀ hr'0 ((min_le_right _ _).trans (inv_anti₀ hT0 (by linarith)))
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ hT0.le hTr k) (by positivity) (by linarith)

/-- **The sums of the sewn series along a path.**  A lift of zero whose order zero is a motion of
the path and whose higher orders are motions of the curves differentiates the sums of the series
of horizontal vacua, when these grow geometrically uniformly along the path. -/
theorem hasDerivAt_sewnSum {G : S.Glueing p q g S'} {γ : SewingFamily hN K}
    (hγ : ∀ a, IsSewingElements hN a.weight (LabelSet.dual a).weight (γ a))
    {c : ℝ → PointedCurve S m} {l : S'.points → LevelLabel hN K} {μ : LevelLabel hN K}
    {J : Set ℝ} (hJ : IsOpen J) (hJc : IsPreconnected J) {n : ℕ} {M R : ℝ}
    {L : ℝ → ℕ → PointIndex S m → LaurentSeries ℂ} {σ : ℝ → PointIndex S m → LaurentSeries ℂ}
    (hR : 1 ≤ R) (hL : ∀ s ∈ J, IsSewingLift p q 0 (L s) n M R)
    (hV₀ : ∀ s ∈ J, ∃ V, PointedCurve.IsMotion c s V (L s 0))
    (hV : ∀ s ∈ J, ∀ k, 1 ≤ k → ∃ t V, PointedCurve.IsMotion (fun _ => c s) t V (L s k))
    (hσ : ∀ s ∈ J, IsNormalisedConnectionAt (c s) (σ s))
    (hsc : ∀ s ∈ J, ∀ k, ‖connectionScalar N K (L s k) (σ s)‖ ≤ M * R ^ k)
    {Ψ : ℝ → Module.Dual ℂ
      (StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) m)}
    (hΨ : ∀ s ∈ J, Ψ s ∈ vacua hN (c s) (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))))
    (hc : PointedCurve.IsSmoothPath c)
    (hhor : IsHorizontal hN c (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) Ψ)
    (hb : ∀ w, ∃ C, ∀ s ∈ J, ∀ D : ℕ, ‖sewnCoeff G γ l μ D (Ψ s) w‖ ≤ C * R ^ D)
    {z : ℂ} (hz : ‖z‖ * (2 * R) < 1)
    {Φ : ℝ → Module.Dual ℂ (StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S' l)) m)}
    (hΦ : ∀ s ∈ J, ∀ w, HasSum (fun D : ℕ => sewnCoeff G γ l μ D (Ψ s) w * z ^ D) (Φ s w))
    {s : ℝ} (hs : s ∈ J)
    (w : StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S' l)) m) :
    HasDerivAt (fun u => Φ u w)
      (Φ s (motionOperator hN (labelWeight (MarkedSurface.Labeled.mk S' l))
          (fun i => liftSum (L s) n z (glueingPointIndex G i)) w +
        (∑' k, connectionScalar N K (L s k) (σ s) * z ^ k) • w)) s := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hne := fun i => PointedCurve.glueingPointIndex_ne (m := m) G i
  have hpoles : ∀ x : J, ∀ k i, ∀ j < -(n : ℤ),
      (L x k (glueingPointIndex G i)).coeff j = 0 := fun x k i j hj =>
    (hL _ x.2).poles k _ (hne i).1 (hne i).2 j hj
  have hbJ : ∀ v, ∃ C, ∀ (x : J) (D : ℕ), ‖sewnCoeff G γ l μ D (Ψ x) v‖ ≤ C * R ^ D := fun v =>
    (hb v).imp fun C h x => h x x.2
  obtain ⟨C, hC⟩ := hb w
  obtain ⟨C', hC'⟩ := exists_norm_connectionSeries_le
    (L := fun (x : J) k i => L x k (glueingPointIndex G i))
    (s := fun (x : J) k => connectionScalar N K (L x k) (σ x)) hR0 hpoles
    (fun x k i => (hL _ x.2).growth k _) (fun x => hsc _ x.2)
    (F := fun (x : J) (D : ℕ) => sewnCoeff G γ l μ D (Ψ x)) hbJ w
  -- the terms
  let f' : ℕ → ℝ → ℂ := fun D u => ∑ k ∈ Finset.range (D + 1),
    (sewnCoeff G γ l μ ((D - k : ℕ) : ℤ) (Ψ u)
        (motionOperator hN (labelWeight (MarkedSurface.Labeled.mk S' l))
          (fun i => L u k (glueingPointIndex G i)) w) +
      connectionScalar N K (L u k) (σ u) * sewnCoeff G γ l μ ((D - k : ℕ) : ℤ) (Ψ u) w)
  have hterm : ∀ D : ℕ, ∀ u ∈ J,
      HasDerivAt (fun u => sewnCoeff G γ l μ D (Ψ u) w) (f' D u) u := fun D u hu => by
    obtain ⟨v, hv⟩ := exists_sewnCoeff_eq_apply G γ l μ (D : ℤ) w
    obtain ⟨V, hV'⟩ := hV₀ u hu
    simp only [hv]
    refine ((isHorizontal_iff hc S.isIntegralLagrangian).1 hhor u V _ _ hV' (hσ u hu)
      v).congr_deriv ?_
    have h := sum_sewnCoeff_connection hγ (hL u hu) (hσ u hu) (hV u hu) (hΨ u hu)
      (ψ₀ := (Ψ u).comp (connectionOperator hN _ (L u 0) (σ u))) (fun _ => rfl) w D
    rw [zero_mul, zero_mul, zero_add, hv] at h
    refine h.trans (Finset.sum_congr rfl fun k hk => ?_)
    rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
  have hbound : ∀ D : ℕ, ∀ u ∈ J, ‖sewnCoeff G γ l μ D (Ψ u) w‖ ≤ C * (2 * R) ^ D :=
    fun D u hu => (hC u hu D).trans <| mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hR0 (by linarith) D)
      (by simpa using (norm_nonneg _).trans (hC u hu 0))
  have hd := hasDerivAt_tsum_parameter hJ hJc hterm hbound
    (fun D u hu => hC' ⟨u, hu⟩ D) (by linarith) hz hs
  have hzR : ‖z‖ * R < 1 :=
    (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg z)).trans_lt hz
  have hsum := hasSum_connectionSeries (L := fun k i => L s k (glueingPointIndex G i))
    (F := fun D : ℕ => sewnCoeff G γ l μ D (Ψ s)) (hpoles ⟨s, hs⟩)
    (fun i j => ((hL s hs).summable_coeff hzR _ j).of_norm)
    (analyticOnNhd_tsum_pow hR0 (hsc s hs) (r := (2 * R)⁻¹) (by
      field_simp; norm_num) |>.2.1 z (mem_ball_zero_iff.2 <| by
      rwa [← one_div, lt_div_iff₀ (by linarith)])) (hΦ s hs) w
  refine (hd.congr_deriv hsum.tsum_eq).congr_of_eventuallyEq ?_
  filter_upwards [hJ.mem_nhds hs] with u hu
  exact (hΦ u hu w).tsum_eq.symm

end FarTopology.ConformalBlocks

end
