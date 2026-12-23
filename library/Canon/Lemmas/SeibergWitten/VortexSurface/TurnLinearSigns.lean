/-
Signs of equations on punctured surfaces that are complex linear for other complex structures.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.Signs
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnLinear

/-!
# Signs of complex linear equations

Coherent signs of the linear equations on a punctured surface are one for complex linear equations.
We show this also for equations that are complex linear for other complex structures, which are
standard at the punctures. A path of linear changes of the values connects such an equation with one
that is complex linear for the standard structure, and the signs do not change along it.

## Main result

* `FarFloer.Taubes.AreSurfaceSigns.eq_one_of_isTurnLinear`: the signs are one.
-/

universe u

open Complex EmbeddedContact MeasureTheory Set
open FurtherProofs.InstantonKnot
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {Y : v.Domain → ℂ} {B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} {j : v.Domain → ℂ →L[ℝ] ℂ}

section Straight

variable (h : IsTurnLinear Y j B) (hB : IsBoundedTerm v B)
  (h1 : ∀ z ∈ v.interior, ∀ P, ‖B z (0, P)‖ ≤ 1 / 4 * ‖P‖) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
include h h1

/-- The complex structures are near the standard one. -/
private theorem norm_add_turn_le {z : v.Domain} (hz : z ∈ v.interior) (w : ℂ) :
    ‖w + j z (I * w)‖ ≤ 1 / 4 * ‖w‖ := by
  obtain ⟨x, y, hxy⟩ := h.exists_eq hz
  exact norm_turn_add_le (h.apply_apply hz) hxy (h1 z hz) w

include hr in
private theorem norm_straightTerm_le' {z : v.Domain} (hz : z ∈ v.interior) (P : ℂ × ℂ) :
    ‖straightTerm r (j z) (B z) (0, P)‖ ≤ 1 / 4 * ‖P‖ := by
  obtain ⟨x, y, hxy⟩ := h.exists_eq hz
  exact norm_straightTerm_le hr (h.apply_apply hz) hxy (h1 z hz) P

include hr in
/-- The maps of the values change the norms by bounded factors. -/
private theorem norm_le_straightMap {z : v.Domain} (hz : z ∈ v.interior) (w : ℂ) :
    ‖w‖ ≤ 2 * ‖straightMap r (j z) w‖ ∧ ‖straightMap r (j z) w‖ ≤ 2 * ‖w‖ := by
  have k1 := norm_add_turn_le h h1 hz w
  have k2 : ‖r / 2 * (w + j z (I * w))‖ ≤ 1 / 2 * ‖w‖ := by
    have k3 : (r / 2 : ℂ) = (r / 2 : ℝ) := by push_cast; rfl
    rw [norm_mul, k3, norm_real, Real.norm_of_nonneg (by linarith [hr.1])]
    have := hr.2
    nlinarith [norm_nonneg (w + j z (I * w)), norm_nonneg w]
  rw [straightMap_apply]
  have k3 := norm_sub_norm_le w (r / 2 * (w + j z (I * w)))
  have k4 := norm_sub_le w (r / 2 * (w + j z (I * w)))
  constructor <;> linarith [norm_nonneg w]

omit h1 in
private theorem continuousOn_turn : ContinuousOn j v.interior := h.contMDiffOn.continuousOn

include hr in
private theorem norm_straightMap_le {z : v.Domain} (hz : z ∈ v.interior) :
    ‖straightMap r (j z)‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun w => (norm_le_straightMap h h1 hr hz w).2

include hB in
/-- The equations are continuous and bounded. -/
private theorem exists_isBoundedTerm_straightTerm : ∃ C, 0 ≤ C ∧
    (∀ z ∈ v.interior, ∀ q : ℂ × ℂ × ℂ, ‖q.2.1 + I * q.2.2 - B z q‖ ≤ C * ‖q‖) ∧
    ∀ r ∈ Icc (0 : ℝ) 1, IsBoundedTerm v (fun z => straightTerm r (j z) (B z)) ∧
      ∀ z ∈ v.interior, ‖straightTerm r (j z) (B z)‖ ≤ 3 * C := by
  obtain ⟨C, hC⟩ := hB.exists_norm_le
  have h2 (z : v.Domain) (hz : z ∈ v.interior) (q : ℂ × ℂ × ℂ) :
      ‖q.2.1 + I * q.2.2 - B z q‖ ≤ (max C 0 + 2) * ‖q‖ := by
    have k1 := (B z).le_of_opNorm_le ((hC z hz).trans (le_max_left C 0)) q
    have k2 : ‖q.2.1‖ ≤ ‖q‖ := (norm_fst_le q.2).trans (norm_snd_le q)
    have k3 : ‖I * q.2.2‖ ≤ ‖q‖ := by
      rw [norm_mul, norm_I, one_mul]
      exact (norm_snd_le q.2).trans (norm_snd_le q)
    exact (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) k1).trans (by linarith))
  refine ⟨max C 0 + 2, by positivity, h2, fun r hr => ?_⟩
  have h3 (z : v.Domain) (hz : z ∈ v.interior) :
      ‖straightTerm r (j z) (B z)‖ ≤ 3 * (max C 0 + 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
    have k1 := norm_straightTerm_sub_straightTerm_le hr (h2 z hz) ⟨le_rfl, zero_le_one⟩
      (norm_add_turn_le h h1 hz) q
    have k2 := (B z).le_of_opNorm_le ((hC z hz).trans (le_max_left C 0)) q
    rw [straightTerm_zero, sub_zero, abs_of_nonneg hr.1] at k1
    have k3 := norm_le_norm_add_norm_sub' (straightTerm r (j z) (B z) q) (B z q)
    have k4 : 2 * (max C 0 + 2) * r * ‖q‖ ≤ 2 * (max C 0 + 2) * 1 * ‖q‖ := by
      have := hr.2
      gcongr
    linarith [norm_nonneg q]
  have h4 := (continuous_straightTerm r).comp_continuousOn'
    ((continuousOn_turn h).prodMk hB.continuousOn)
  exact ⟨⟨h4, _, h3⟩, h3⟩

variable [T2Space v.Domain]

omit h1 in
/-- The maps of the values are continuous. -/
private theorem continuous_straightMap_turn :
    Continuous fun z : surface v => straightMap r (j z) := (continuous_straightMap r).comp
  ((continuousOn_turn h).comp_continuous continuous_subtype_val fun z => z.2)

include hB hr in
/-- The limits of the equations. -/
private theorem hasEndLoops_straightTerm {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
    (hA : ∀ p ∈ v.punctures, ∀ t z, A p t (I * z) = I * A p t z) (hBA : HasEndLoops σ l A B) :
    HasEndLoops σ l A fun z => straightTerm r (j z) (B z) := by
  obtain ⟨κ, hκ, h2, -⟩ := exists_isBoundedTerm_straightTerm h hB h1
  intro p hp ε hε
  obtain ⟨η, hη0, hη1, hη⟩ : ∃ η > 0, η ≤ 1 ∧ 2 * η * κ ≤ ε / 4 := by
    refine ⟨min 1 (ε / (8 * (κ + 1))), by positivity, min_le_left _ _, ?_⟩
    have k1 : min 1 (ε / (8 * (κ + 1))) * (8 * (κ + 1)) ≤ ε :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [lt_min one_pos (by positivity : 0 < ε / (8 * (κ + 1)))]
  filter_upwards [hBA p hp (ε / 4) (by positivity), eventually_mem_interior p,
    (tendsto_iff_norm_sub_tendsto_zero.1 (h.tendsto hp)).eventually_lt_const hη0] with z k1 k2 k3 q
  have k4 (w : ℂ) : ‖w + j z (I * w)‖ ≤ η * ‖w‖ := by
    have k4 := ContinuousLinearMap.le_of_opNorm_le _ k3.le (I * w)
    rw [norm_mul, norm_I, one_mul] at k4
    refine (congrArg norm ?_).trans_le k4
    change _ = j z (I * w) - I * (I * w)
    linear_combination w * I_mul_I
  have k5 := norm_straightTerm_sub_le hr (h2 z k2) hη1 k4 q
  set u := endTurn v p (σ p) (l p) z
  set a := A p (endCoordinate v p (σ p) z).im
  have hu : ‖u‖ = 1 := norm_endTurn _ _
  have k6 : ‖B z q + I * B z (I • q)‖ ≤ ε / 2 * ‖q‖ := by
    have e1 : u * (B z q + I * B z (I • q)) = u * B z q + a q.1 +
        I * (u * B z (I • q) + a (I • q).1) := by
      rw [Prod.smul_fst, smul_eq_mul, hA p hp]
      linear_combination -(a q.1) * I_mul_I
    have e2 := norm_mul u (B z q + I * B z (I • q))
    rw [hu, one_mul, e1] at e2
    rw [← e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul]
    have e3 := k1 (I • q)
    rw [norm_smul, norm_I, one_mul] at e3
    linarith [k1 q]
  have k7 : u * straightTerm r (j z) (B z) q + a q.1 = u * B z q + a q.1 +
      u * (straightTerm r (j z) (B z) q - B z q) := by ring
  rw [k7]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hu, one_mul]
  nlinarith [k1 q, norm_nonneg q]

end Straight

variable [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {hY : IsSurfaceField v σ l Y}

/-- The multiplication by `i` of functions of class `L²_1`. -/
private theorem ae_weakJet_jetsI (K : SobolevField hY) : ∀ᵐ z ∂(surfaceMetric hY).volume,
    weakJet hY (jetsI (surfaceMetric hY) K) z = I • weakJet hY K z := by
  filter_upwards [MetricBundle.coeFn_jetValue_mapJets (isParallel_mulI (surfaceMetric hY)) K,
    MetricBundle.coeFn_jetGradient_mapJets (isParallel_mulI (surfaceMetric hY)) K] with z h1 h2
  have h3 (i : Fin 2) := congrArg (fun q : PiLp 2 fun _ : Fin 2 => ℂ => q i) h2
  exact Prod.ext h1 (Prod.ext (h3 0) (h3 1))

/-- The equations after the change of the complex structure are those before it on other
functions. -/
private theorem exists_straightened [CompactSpace v.Domain] (h : IsTurnLinear Y j B)
    (hB : IsBoundedTerm v B) (h1 : ∀ z ∈ v.interior, ∀ P, ‖B z (0, P)‖ ≤ 1 / 4 * ‖P‖) (r : ℝ) :
    ∃ V : SobolevField hY →L[ℝ] SobolevField hY, ∀ K,
      (∀ᵐ z ∂(surfaceMetric hY).volume,
        (weakJet hY (V K) z).1 = straightMap r (j z) (weakJet hY K z).1) ∧
      ∀ hB' : IsBoundedTerm v fun z => straightTerm r (j z) (B z),
        ∀ᵐ z ∂(surfaceMetric hY).volume,
          termOperator hY hB' K z = straightMap r (j z) (termOperator hY hB (V K) z) := by
  obtain ⟨J, J', hJ, hJ'⟩ := h.exists_turn (hY := hY) hB h1
  set D := jetsI (surfaceMetric hY)
  set T := termOperator hY hB
  refine ⟨.id ℝ _ - (r / 2) • (.id ℝ _ + J ∘L D), fun K => ⟨?_, fun hB' => ?_⟩⟩
  · filter_upwards [weakJet_sub_ae K ((r / 2) • (K + J (D K))),
      weakJet_smul_ae (r / 2) (K + J (D K)), weakJet_add_ae K (J (D K)), (hJ (D K)).2.2,
      ae_weakJet_jetsI K] with z k1 k2 k3 k4 k5
    have k6 : weakJet hY ((.id ℝ _ - (r / 2) • (.id ℝ _ + J ∘L D) :
      SobolevField hY →L[ℝ] SobolevField hY) K) z = _ := k1
    rw [k6, Prod.fst_sub, k2, Prod.smul_fst, k3, Prod.fst_add, k4, k5, straightMap_apply, real_smul]
    push_cast
    rfl
  · filter_upwards [(termOperator_eq_iff hB').1 (rfl : termOperator hY hB' K = _),
      (termOperator_eq_iff hB).1 (rfl : T K = _), (termOperator_eq_iff hB).1 (rfl : T (D K) = _),
      ae_weakJet_jetsI K, (hJ' (T (D K))).2, Lp.coeFn_sub (T K) ((r / 2) • (T K + T (J (D K)))),
      Lp.coeFn_smul (r / 2) (T K + T (J (D K))), Lp.coeFn_add (T K) (T (J (D K)))]
      with z k1 k2 k3 k4 k5 k6 k7 k8
    have k9 : T ((.id ℝ _ - (r / 2) • (.id ℝ _ + J ∘L D) :
        SobolevField hY →L[ℝ] SobolevField hY) K) = T K - (r / 2) • (T K + T (J (D K))) := by
      simp
    rw [k4] at k3
    rw [k9, k6, Pi.sub_apply, k7, Pi.smul_apply, k8, Pi.add_apply, (hJ (D K)).2.1, k5]
    rw [straightTerm_apply] at k1
    beta_reduce at k1
    rw [sub_eq_of_eq_add' k2, sub_eq_of_eq_add' k3] at k1
    have k10 : T K z - (r / 2) • (T K z + -I * j z (I * T (D K) z)) =
        T K z - r / 2 * (T K z - I * j z (I * T (D K) z)) := by
      rw [real_smul]
      push_cast
      ring
    rw [k10]
    linear_combination -k1

/-- A square integrable function with known values. -/
private theorem squareVector_eq {f : v.Domain → ℂ} {x : SquareField hY}
    (h : x =ᵐ[(surfaceMetric hY).volume] fun z => f z) : squareVector hY f = x := by
  have h1 := (memLp_congr_ae h).1 (Lp.memLp _)
  rw [squareVector, dif_pos h1]
  exact Lp.ext (h1.coeFn_toLp.trans h.symm)

private theorem coeFn_squareVector {f : v.Domain → ℂ}
    (hf : MemLp (fun z : surface v => f z) 2 (surfaceMetric hY).volume) :
    squareVector hY f =ᵐ[(surfaceMetric hY).volume] fun z => f z := by
  rw [squareVector, dif_pos hf]
  exact hf.coeFn_toLp

/-- Bounded fields of linear maps act on the square integrable functions. -/
private theorem squareVector_clm {P : v.Domain → ℂ →L[ℝ] ℂ}
    (hP : Continuous fun z : surface v => P z) {C : ℝ} (hC : ∀ z ∈ v.interior, ‖P z‖ ≤ C)
    {f : v.Domain → ℂ} (hf : MemLp (fun z : surface v => f z) 2 (surfaceMetric hY).volume) :
    (squareVector hY fun z => P z (f z)) =ᵐ[(surfaceMetric hY).volume] (fun z => P z (f z)) ∧
      ‖squareVector hY fun z => P z (f z)‖ ≤ C * ‖squareVector hY f‖ := by
  have k2 : MemLp (fun z : surface v => P z) ∞ (surfaceMetric hY).volume :=
    memLp_top_of_bound hP.aestronglyMeasurable C (ae_of_all _ fun z => hC z z.2)
  have k3 : fieldMulL _ _ k2 (squareVector hY f) =ᵐ[(surfaceMetric hY).volume]
      fun z => P z (f z) := by
    filter_upwards [coeFn_fieldMulL k2 (squareVector hY f), coeFn_squareVector hf] with z e1 e2
    rw [e1, e2]
  have k4 := squareVector_eq (f := fun z => P z (f z)) k3
  rw [k4]
  refine ⟨k3, Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
  filter_upwards [coeFn_fieldMulL k2 (squareVector hY f)] with z e1
  rw [e1]
  exact (P z).le_of_opNorm_le (hC z z.2) _

/-- Near fields of linear maps give near functions. -/
private theorem norm_squareVector_sub_le {P Q : v.Domain → ℂ →L[ℝ] ℂ}
    (hP : Continuous fun z : surface v => P z) (hQ : Continuous fun z : surface v => Q z) {C η : ℝ}
    (hPC : ∀ z ∈ v.interior, ‖P z‖ ≤ C) (hQC : ∀ z ∈ v.interior, ‖Q z‖ ≤ C)
    (hη : ∀ z ∈ v.interior, ‖P z - Q z‖ ≤ η) {f : v.Domain → ℂ}
    (hf : MemLp (fun z : surface v => f z) 2 (surfaceMetric hY).volume) :
    ‖(squareVector hY fun z => P z (f z)) - squareVector hY fun z => Q z (f z)‖ ≤
      η * ‖squareVector hY f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (squareVector hY fun z => P z (f z))
    (squareVector hY fun z => Q z (f z)), (squareVector_clm hP hPC hf).1,
    (squareVector_clm hQ hQC hf).1, coeFn_squareVector hf] with z e1 e2 e3 e4
  rw [e1, Pi.sub_apply, e2, e3, e4, ← sub_apply]
  exact ContinuousLinearMap.le_of_opNorm_le _ (hη z z.2) _

/-- The system after the change of the complex structure. -/
private def straightSystem (S : SurfaceSystem v) (j : v.Domain → ℂ →L[ℝ] ℂ) (r : ℝ) :
    SurfaceSystem v :=
  ⟨fun z => straightTerm r (j z) (S.term z), S.limit, S.border.m, S.border.n,
    fun i z => straightMap r (j z) (S.border.unknown i z),
    fun i z => (straightMap r (j z)).adjoint (S.border.equation i z)⟩

section System

variable {S : SurfaceSystem v} {κ : ℝ} (h : IsTurnLinear Y j S.term) (hS : S.IsRegular hY κ)
  (hf : ∀ i, MemLp (fun z : surface v => S.border.unknown i z) 2 (surfaceMetric hY).volume)
  (hg : ∀ i, MemLp (fun z : surface v => S.border.equation i z) 2 (surfaceMetric hY).volume)
include h hS hf hg

/-- The operators after the change are those before it on other functions. -/
private theorem exists_operator_eq [CompactSpace v.Domain] {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hB : IsBoundedTerm v (straightSystem S j r).term)
    (x : SobolevField hY × (Fin S.border.m → ℝ)) : ∃ K : SobolevField hY,
      ‖S.operator hY hS.isBoundedTerm (K, x.2)‖ ≤ 2 * ‖(straightSystem S j r).operator hY hB x‖ ∧
      ‖(MetricBundle.trivial (surfaceMetric hY) ℂ).jetValue x.1‖ ≤ 2 * ‖K‖ := by
  have h1 (z) (hz : z ∈ v.interior) (P) := hS.norm_le z P hz
  obtain ⟨V, hV⟩ := exists_straightened (hY := hY) h hS.isBoundedTerm h1 r
  set F := MetricBundle.trivial (surfaceMetric hY) ℂ
  set T := termOperator hY hS.isBoundedTerm
  have hc := continuous_straightMap_turn h (r := r)
  have hn (z) (hz : z ∈ v.interior) := norm_straightMap_le h h1 hr hz
  have hca : Continuous fun z : surface v => (straightMap r (j z)).adjoint :=
    (LinearIsometryEquiv.continuous _).comp hc
  have hna (z) (hz : z ∈ v.interior) : ‖(straightMap r (j z)).adjoint‖ ≤ 2 :=
    (LinearIsometryEquiv.norm_map _ _).trans_le (hn z hz)
  have k2 : MemLp (fun z : surface v => straightMap r (j z)) ∞ (surfaceMetric hY).volume :=
    memLp_top_of_bound hc.aestronglyMeasurable 2 (ae_of_all _ fun z => hn z z.2)
  set W := fieldMulL _ _ k2
  have hW (f : SquareField hY) : W f =ᵐ[(surfaceMetric hY).volume]
      fun z => straightMap r (j z) (f z) := coeFn_fieldMulL k2 f
  refine ⟨V x.1, norm_prod_le_iff.2 ⟨?_, ?_⟩, ?_⟩
  · have e1 : ((straightSystem S j r).operator hY hB x).1 =
        W (S.operator hY hS.isBoundedTerm (V x.1, x.2)).1 := by
      have e2 : termOperator hY hB x.1 = W (T (V x.1)) := by
        refine Lp.ext ?_
        filter_upwards [(hV x.1).2 hB, hW (T (V x.1))] with z e1 e2
        exact e1.trans e2.symm
      have e3 (i : Fin S.border.m) :
          (squareVector hY fun z => straightMap r (j z) (S.border.unknown i z)) =
            W (squareVector hY (S.border.unknown i)) := by
        refine squareVector_eq ?_
        filter_upwards [hW (squareVector hY (S.border.unknown i)), coeFn_squareVector (hf i)]
          with z e1 e2
        rw [e1, e2]
      change termOperator hY hB x.1 + ∑ i : Fin S.border.m, x.2 i • (squareVector hY fun z =>
        straightMap r (j z) (S.border.unknown i z)) =
          W (T (V x.1) + ∑ i, x.2 i • squareVector hY (S.border.unknown i))
      rw [e2, map_add, map_sum]
      simp only [e3, map_smul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_fst_le _) zero_le_two)
    rw [e1]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hW (S.operator hY hS.isBoundedTerm (V x.1, x.2)).1] with z hz
    rw [hz]
    exact (norm_le_straightMap h h1 hr z.2 _).1
  · have e1 : (S.operator hY hS.isBoundedTerm (V x.1, x.2)).2 =
        ((straightSystem S j r).operator hY hB x).2 := by
      have e0 (i : Fin S.border.n) : squareForm hY (S.border.equation i) (V x.1) =
          squareForm hY (fun z => (straightMap r (j z)).adjoint
            (S.border.equation i z)) x.1 := by
        refine (L2.inner_def _ _).trans (Eq.trans (integral_congr_ae ?_) (L2.inner_def _ _).symm)
        filter_upwards [(hV x.1).1, coeFn_squareVector (hg i), (squareVector_clm hca hna (hg i)).1]
          with z e1 e2 e3
        rw [e2, e3, ContinuousLinearMap.adjoint_inner_left]
        exact congrArg (inner ℝ _) e1
      exact congrArg (· + Matrix.mulVec (0 : Matrix (Fin S.border.n) (Fin S.border.m) ℝ) x.2)
        (funext e0)
    rw [e1]
    exact (norm_snd_le _).trans (le_mul_of_one_le_left (norm_nonneg _) one_le_two)
  · refine le_trans (Lp.norm_le_mul_norm_of_ae_le_mul (g := F.jetValue (V x.1)) ?_)
      (mul_le_mul_of_nonneg_left (norm_jetPart_le hY 0 _) zero_le_two)
    filter_upwards [(hV x.1).1] with z hz
    have e1 := (norm_le_straightMap h h1 hr z.2 (F.jetValue x.1 z)).1
    exact e1.trans_eq (congrArg (fun w => 2 * ‖w‖) hz.symm)

/-- A bound for the inverses that does not depend on the change. -/
private theorem exists_mul_norm_le [CompactSpace v.Domain] : ∃ κ' ∈ Ioc 0 κ, ∀ r ∈ Icc (0 : ℝ) 1,
    ∀ (hB : IsBoundedTerm v (straightSystem S j r).term) (x),
      κ' * ‖x‖ ≤ ‖(straightSystem S j r).operator hY hB x‖ := by
  have h1 (z) (hz : z ∈ v.interior) (P) := hS.norm_le z P hz
  obtain ⟨C, hC, -, h3⟩ := exists_isBoundedTerm_straightTerm h hS.isBoundedTerm h1
  have hκ := hS.pos
  obtain ⟨c, hc⟩ : ∃ c, c = ∑ i, ‖squareVector hY (S.border.unknown i)‖ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 / κ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ Finset.sum_nonneg fun i _ => norm_nonneg _
  have ha0 : 0 < a := ha ▸ by positivity
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * (1 + 2 * c * a) + (2 * (3 * C) + 1) * (2 * a) := ⟨_, rfl⟩
  have hm0 : 0 < m := hm ▸ by positivity
  refine ⟨min κ m⁻¹, ⟨by positivity, min_le_left _ _⟩, fun r hr hB x => ?_⟩
  obtain ⟨K, k1, k2⟩ := exists_operator_eq h hS hf hg hr hB x
  obtain ⟨y, hy⟩ : ∃ y, y = ‖(straightSystem S j r).operator hY hB x‖ := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := hy ▸ norm_nonneg _
  rw [← hy] at k1 ⊢
  have k3 : ‖(K, x.2)‖ ≤ a * y := by
    have := (hS.le_norm (K, x.2)).trans k1
    rw [ha, div_mul_eq_mul_div, le_div_iff₀ hκ]
    exact (mul_comm _ _).trans_le this
  have k4 : ‖termOperator hY hB x.1‖ ≤ y + 2 * c * (a * y) := by
    have e1 : termOperator hY hB x.1 = ((straightSystem S j r).operator hY hB x).1 -
        ∑ i : Fin S.border.m, x.2 i • (squareVector hY fun z =>
          straightMap r (j z) (S.border.unknown i z)) := (add_sub_cancel_right _ _).symm
    rw [e1]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_fst_le _).trans_eq hy.symm)
      ((norm_sum_le _ _).trans ?_))
    rw [hc, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, mul_comm]
    exact mul_le_mul (squareVector_clm (continuous_straightMap_turn h)
      (fun z hz => norm_straightMap_le h h1 hr hz) (hf i)).2
        ((norm_le_pi_norm x.2 i).trans ((norm_snd_le (K, x.2)).trans k3)) (norm_nonneg _)
        (by positivity)
  have k5 := norm_le_termOperator hY hB (by positivity) (h3 r hr).2
    (fun z hz P => norm_straightTerm_le' h h1 hr hz P) x.1
  have k6 : ‖x‖ ≤ m * y := by
    refine norm_prod_le_iff.2 ⟨k5.trans ?_, (norm_snd_le (K, x.2)).trans (k3.trans ?_)⟩
    · have e1 := k2.trans (mul_le_mul_of_nonneg_left ((norm_fst_le (K, x.2)).trans k3) zero_le_two)
      have e2 : 0 ≤ 2 * (3 * C) + 1 := by positivity
      rw [hm]
      nlinarith [mul_le_mul_of_nonneg_left e1 e2]
    · refine mul_le_mul_of_nonneg_right ?_ hy0
      rw [hm]
      nlinarith [mul_nonneg hc0 ha0.le, mul_nonneg hC ha0.le]
  calc min κ m⁻¹ * ‖x‖ ≤ m⁻¹ * (m * y) := mul_le_mul (min_le_right _ _) k6 (norm_nonneg _)
        (by positivity)
    _ = y := inv_mul_cancel_left₀ hm0.ne' y

/-- The change of the complex structure does not change the signs. -/
private theorem exists_isRegular_straightSystem [CompactSpace v.Domain]
    {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
    {d : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} {R : Type*} [LinearOrder R] {ρ : v.Domain → R}
    {ν : SurfaceSystem v → ℤ} (hν : AreSurfaceSigns σ₀ d hY ρ ν)
    (hA : ∀ p ∈ v.punctures, ∀ t z, S.limit p t (I * z) = I * S.limit p t z) :
    ∃ κ', (straightSystem S j 1).IsRegular hY κ' ∧ ν (straightSystem S j 1) = ν S := by
  obtain ⟨κ', ⟨hκ', hκ⟩, hx⟩ := exists_mul_norm_le h hS hf hg
  obtain ⟨ε, hε, hεx⟩ := hν.eq_of_norm_sub_le S.border.m S.border.n hκ'
  have h1 (z) (hz : z ∈ v.interior) (P) := hS.norm_le z P hz
  obtain ⟨C, hC, h2, h3⟩ := exists_isBoundedTerm_straightTerm h hS.isBoundedTerm h1
  obtain ⟨L, hL0, hL1, hL2, hL3⟩ : ∃ L, 0 ≤ L ∧ 2 * C ≤ L ∧
      (∀ i, ‖squareVector hY (S.border.unknown i)‖ ≤ L) ∧
        ∀ i, ‖squareVector hY (S.border.equation i)‖ ≤ L := by
    have e1 {n : ℕ} (x : Fin n → SquareField hY) : 0 ≤ ∑ i, ‖x i‖ ∧ ∀ i, ‖x i‖ ≤ ∑ i, ‖x i‖ :=
      ⟨Finset.sum_nonneg fun i _ => norm_nonneg _, fun i =>
        Finset.single_le_sum (f := fun i => ‖x i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)⟩
    have e2 := e1 fun i => squareVector hY (S.border.unknown i)
    have e3 := e1 fun i => squareVector hY (S.border.equation i)
    exact ⟨2 * C + ∑ i, ‖squareVector hY (S.border.unknown i)‖ +
      ∑ i, ‖squareVector hY (S.border.equation i)‖, by linarith [e2.1, e3.1],
      by linarith [e2.1, e3.1], fun i => by linarith [e2.2 i, e3.1],
      fun i => by linarith [e3.2 i, e2.1]⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (L / ε)
  have hN0 : 0 < (N : ℝ) := (by positivity : 0 ≤ L / ε).trans_lt hN
  have h4 (k : ℕ) (hk : k ≤ N) : (straightSystem S j (k / N)).IsRegular hY κ' ∧
      ν (straightSystem S j (k / N)) = ν S := by
    induction k with
    | zero =>
      have e1 (z : v.Domain) : straightMap 0 (j z) = .id ℝ ℂ :=
        ContinuousLinearMap.ext fun w => straightMap_zero _ _
      have e2 : straightSystem S j 0 = S := by
        simp only [straightSystem, straightTerm_zero, e1, ContinuousLinearMap.adjoint_id]
        rfl
      rw [Nat.cast_zero, zero_div, e2]
      exact ⟨{ hS with pos := hκ', le_norm := fun x =>
        (mul_le_mul_of_nonneg_right hκ (norm_nonneg x)).trans (hS.le_norm x) }, rfl⟩
    | succ k ih =>
      obtain ⟨e1, e2⟩ := ih (by lia)
      have hr : (k / N : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN0).2 (by exact_mod_cast (Nat.le_succ k).trans hk)⟩
      have hr' : ((k + 1 : ℕ) / N : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN0).2 (by exact_mod_cast hk)⟩
      have e3 : L * |((k + 1 : ℕ) / N : ℝ) - k / N| ≤ ε := by
        have k1 : ((k + 1 : ℕ) / N : ℝ) - k / N = 1 / N := by
          push_cast
          ring
        rw [k1, abs_of_pos (by positivity), mul_one_div, div_le_iff₀ hN0]
        exact ((div_lt_iff₀' hε).1 hN).le
      generalize (k / N : ℝ) = r at *
      generalize ((k + 1 : ℕ) / N : ℝ) = r' at *
      have e5 (z) (hz : z ∈ v.interior) :
          ‖straightTerm r' (j z) (S.term z) - straightTerm r (j z) (S.term z)‖ ≤ ε :=
        ContinuousLinearMap.opNorm_le_bound _ hε.le fun q =>
          (norm_straightTerm_sub_straightTerm_le hr' (h2 z hz) hr (norm_add_turn_le h h1 hz)
            q).trans (mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_right hL1 (abs_nonneg _)).trans e3) (norm_nonneg q))
      have e6 (z) (hz : z ∈ v.interior) : ‖straightMap r' (j z) - straightMap r (j z)‖ ≤ |r' - r| :=
        ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun w =>
          norm_straightMap_sub_le (norm_add_turn_le h h1 hz) w
      have e7 (x : SquareField hY) (hx : ‖x‖ ≤ L) : |r' - r| * ‖x‖ ≤ ε :=
        (mul_comm _ _).trans_le ((mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans e3)
      have e8 (r : ℝ) : Continuous fun z : surface v => (straightMap r (j z)).adjoint :=
        (LinearIsometryEquiv.continuous _).comp (continuous_straightMap_turn h)
      have e9 {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (z) (hz : z ∈ v.interior) :
          ‖(straightMap r (j z)).adjoint‖ ≤ 2 :=
        (LinearIsometryEquiv.norm_map _ _).trans_le (norm_straightMap_le h h1 hr hz)
      have e4 := hεx S.limit _ (fun z => straightTerm r' (j z) (S.term z)) _
        (fun i z => straightMap r' (j z) (S.border.unknown i z)) _
        (fun i z => (straightMap r' (j z)).adjoint (S.border.equation i z)) e1
        (h3 r' hr').1 (fun z hz P => norm_straightTerm_le' h h1 hr' hz P)
        (hasEndLoops_straightTerm h hS.isBoundedTerm h1 hr' hA hS.hasEndLoops) e5 (fun i =>
          (norm_squareVector_sub_le (continuous_straightMap_turn h) (continuous_straightMap_turn h)
            (fun z hz => norm_straightMap_le h h1 hr' hz)
            (fun z hz => norm_straightMap_le h h1 hr hz) e6 (hf i)).trans (e7 _ (hL2 i)))
        (fun i => (norm_squareVector_sub_le (e8 r') (e8 r) (e9 hr') (e9 hr) (fun z hz => by
          rw [← map_sub, LinearIsometryEquiv.norm_map]
          exact e6 z hz) (hg i)).trans (e7 _ (hL3 i)))
      exact ⟨{ e4.1 with pos := hκ', le_norm := hx r' hr' _ }, e4.2.trans e2⟩
  exact ⟨κ', by simpa [hN0.ne'] using h4 N le_rfl⟩

end System

open Classical in
private theorem squareVector_congr {f f' : v.Domain → ℂ} (h : ∀ z ∈ v.interior, f z = f' z) :
    squareVector hY f = squareVector hY f' :=
  congrArg (fun F => if h : MemLp F 2 (surfaceMetric hY).volume then h.toLp F else 0)
    (funext fun z => h z z.2)

/-- **Complex linear systems** have the sign one, for complex structures that are standard at the
punctures. -/
theorem AreSurfaceSigns.eq_one_of_isTurnLinear [CompactSpace v.Domain]
    {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
    {d : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} {R : Type*} [LinearOrder R] {ρ : v.Domain → R}
    {ν : SurfaceSystem v → ℤ} (hν : AreSurfaceSigns σ₀ d hY ρ ν) (h : IsTurnLinear Y j B)
    {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} (hA : ∀ p ∈ v.punctures, ∀ t z, A p t (I * z) = I * A p t z)
    {b : ValueBorder v.Domain} {f : Fin (b.m * 2) → v.Domain → ℂ}
    {g : Fin (b.n * 2) → v.Domain → ℂ} {κ : ℝ}
    (hS : SurfaceSystem.IsRegular ⟨B, A, b.m * 2, b.n * 2, f, g⟩ hY κ)
    (hf : ∀ i, MemLp (fun z : surface v => f i z) 2 (surfaceMetric hY).volume)
    (hg : ∀ i, MemLp (fun z : surface v => g i z) 2 (surfaceMetric hY).volume)
    (hfb : ∀ i, ∀ z ∈ v.interior, f i z =
      if i.modNat = 0 then b.unknown i.divNat z else -I * j z (I * b.unknown i.divNat z))
    (hgb : ∀ i, ∀ z ∈ v.interior, ∀ w, ⟪g i z, w⟫ = if i.modNat = 0 then
      ⟪b.equation i.divNat z, w⟫ else -⟪b.equation i.divNat z, j z w⟫) :
    ν ⟨B, A, b.m * 2, b.n * 2, f, g⟩ = 1 := by
  obtain ⟨κ', h1, h2⟩ := exists_isRegular_straightSystem h hS hf hg hν hA
  let V (z : v.Domain) := straightMap 1 (j z)
  let b' : ValueBorder v.Domain := ⟨b.m, b.n, fun i z => V z (b.unknown i z),
    fun i z => (V z).adjoint (b.equation i z)⟩
  obtain ⟨ε, hε, h3⟩ := hν.eq_of_norm_sub_le (b.m * 2) (b.n * 2) h1.pos
  have h4 (i : Fin (b.m * 2)) : squareVector hY (b'.double.unknown i) =
      squareVector hY fun z => V z (f i z) := by
    refine squareVector_congr fun z hz => ?_
    change I ^ (i.modNat : ℕ) * V z (b.unknown i.divNat z) = _
    rw [hfb i z hz]
    split_ifs with hi
    · rw [hi]
      simp
    · rw [Fin.eq_one_of_ne_zero _ hi, straightMap_one_mul (h.apply_apply hz)]
      simp [V]
  have h5 (i : Fin (b.n * 2)) : squareVector hY (b'.double.equation i) =
      squareVector hY fun z => (V z).adjoint (g i z) := by
    refine squareVector_congr fun z hz => ext_inner_right ℝ fun w => ?_
    change ⟪I ^ (i.modNat : ℕ) * (V z).adjoint (b.equation i.divNat z), w⟫ = _
    rw [ContinuousLinearMap.adjoint_inner_left, hgb i z hz]
    split_ifs with hi
    · rw [hi, ← ContinuousLinearMap.adjoint_inner_left]
      simp
    · rw [Fin.eq_one_of_ne_zero _ hi, turn_straightMap_one (h.apply_apply hz),
        ← ContinuousLinearMap.adjoint_inner_left]
      simp [V]
      ring
  have h6 := h3 A _ _ _ b'.double.unknown _ b'.double.equation h1 h1.isBoundedTerm
    (fun z hz P => h1.norm_le z P hz) h1.hasEndLoops
    (fun z _ => (norm_eq_zero.2 (sub_self _)).trans_le hε.le)
    (fun i => (norm_eq_zero.2 (sub_eq_zero.2 (h4 i))).trans_le hε.le)
    (fun i => (norm_eq_zero.2 (sub_eq_zero.2 (h5 i))).trans_le hε.le)
  rw [← h2]
  refine h6.2.symm.trans (hν.eq_one (b := b') h6.1 (fun z hz q => ?_) rfl)
  exact straightTerm_one_smul (h.apply_apply hz) (B z) q

end FarFloer.Taubes
