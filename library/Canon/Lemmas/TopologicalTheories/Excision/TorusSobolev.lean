/-
Sobolev spaces of forms on the four-torus in terms of functions on space.
-/
import Canon.Lemmas.TopologicalTheories.Excision.FourTorus
import Canon.Lemmas.TopologicalTheories.Excision.SobolevDivCurl
import Canon.Lemmas.TopologicalTheories.Excision.SobolevLimits
import Canon.Lemmas.TopologicalTheories.Excision.WeightedSections

/-!
# Sobolev spaces on the four-torus

Sections of a bundle on the four-torus are functions on space, and the limits of smooth sections in
a Sobolev space are those of the functions.

## Main results

* `FarTopology.Excision.FourTorus.tendsToIn_fieldOf`,
  `FarTopology.Excision.FourTorus.exists_isSobolevLimit`: limits of sections and of functions.
-/

noncomputable section

namespace FarTopology.Excision

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory InstantonWeb

/-- The norm over a compact set tends to zero if it does so locally. -/
theorem tendsto_normSq_of_locally {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {v : ι → Coord 4 → F} {ε : ℝ} {k : ℕ} {C : Set (Coord 4)} (hC : IsCompact C)
    (h : ∀ z ∈ C, ∃ U ∈ 𝓝 z, Tendsto (fun n => normSq ε k U (v n)) l (𝓝 0)) :
    Tendsto (fun n => normSq ε k C (v n)) l (𝓝 0) := by
  refine hC.induction_on (p := fun s => Tendsto (fun n => normSq ε k s (v n)) l (𝓝 0)) ?_
    (fun s t hst ht => ?_) (fun s t hs ht => ?_) fun z hz => ?_
  · simpa [normSq] using tendsto_const_nhds
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
      fun n => Finset.sum_le_sum fun j _ => lintegral_mono_set hst
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hs.add ht)
      (fun _ => zero_le) fun n => ?_
    simp only [normSq, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => lintegral_union_le _ _ _
  · obtain ⟨U, hU, h⟩ := h z hz
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, h⟩

end FarTopology.Excision

namespace EllipticTorus

open scoped ContDiff Topology
open Set Filter InstantonWeb FarTopology.Excision

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S : Set (Fin 4 → (Fin 4 → ℝ) → V)} (hS : ∀ F ∈ S, ∀ μ, ContDiff ℝ ∞ (F μ)) {k : ℕ}
  {F G : Fin 4 → (Fin 4 → ℝ) → V}
include hS

/-- Sums of limits of smooth quadruples. -/
theorem IsSobolevLimit.add (ha : ∀ F ∈ S, ∀ G ∈ S, F + G ∈ S) (hF : IsSobolevLimit k S F)
    (hG : IsSobolevLimit k S G) : IsSobolevLimit k S (F + G) := by
  obtain ⟨φ, hφ, h, hc⟩ := hF
  obtain ⟨ψ, hψ, h', hc'⟩ := hG
  have hs : ∀ {φ : ℕ → Fin 4 → (Fin 4 → ℝ) → V}, (∀ n, φ n ∈ S) → ∀ n m,
      ContDiffOn ℝ ∞ (fun (z : Coord 4) μ => φ n μ z.ofLp - φ m μ z.ofLp) univ := fun hφ n m =>
    (contDiff_pi.2 fun μ => ((hS _ (hφ n) μ).sub (hS _ (hφ m) μ)).comp
      (EuclideanSpace.equiv (Fin 4) ℝ).contDiff).contDiffOn
  refine ⟨φ + ψ, fun n => ha _ (hφ n) _ (hψ n), fun μ x => (h μ x).add (h' μ x), fun C hC => ?_⟩
  have h4 : Tendsto (fun n : ℕ × ℕ =>
      4 * (normSq 0 k C (fun z μ => φ n.1 μ z.ofLp - φ n.2 μ z.ofLp) +
        normSq 0 k C fun z μ => ψ n.1 μ z.ofLp - ψ n.2 μ z.ofLp)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ((hc C hC).add (hc' C hC))
      (.inr (by finiteness : (4 : ENNReal) ≠ ⊤))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le)
    fun n => ?_
  have e : (fun (z : Coord 4) μ => (φ + ψ) n.1 μ z.ofLp - (φ + ψ) n.2 μ z.ofLp) =
      (fun (z : Coord 4) μ => φ n.1 μ z.ofLp - φ n.2 μ z.ofLp) +
        fun z μ => ψ n.1 μ z.ofLp - ψ n.2 μ z.ofLp :=
    funext fun z => funext fun μ => add_sub_add_comm _ _ _ _
  dsimp only
  rw [e]
  exact normSq_add_le isOpen_univ (subset_univ C) hC.measurableSet 0 k (hs hφ _ _) (hs hψ _ _)

/-- Images of limits of smooth quadruples under a linear map of the values. -/
theorem IsSobolevLimit.map {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    (T : (Fin 4 → V) →L[ℝ] (Fin 4 → V')) {S' : Set (Fin 4 → (Fin 4 → ℝ) → V')}
    (hT : ∀ F ∈ S, (fun μ x => T (fun ν => F ν x) μ) ∈ S') (hF : IsSobolevLimit k S F) :
    IsSobolevLimit k S' fun μ x => T (fun ν => F ν x) μ := by
  obtain ⟨φ, hφ, h, hc⟩ := hF
  refine ⟨fun n μ x => T (fun ν => φ n ν x) μ, fun n => hT _ (hφ n), fun μ x =>
    tendsto_pi_nhds.1 ((T.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun ν => h ν x)) μ,
    fun C hC => ?_⟩
  obtain ⟨c, hb⟩ := exists_normSq_apply_le isOpen_univ (subset_univ C) hC.measurableSet 0 k
    (a := fun _ => T) contDiffOn_const fun j _ =>
      exists_bound_of_isCompact isOpen_univ (subset_univ C) hC contDiffOn_const j
  have h4 : Tendsto (fun n : ℕ × ℕ => c * normSq 0 k C
      fun z μ => φ n.1 μ z.ofLp - φ n.2 μ z.ofLp) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (hc C hC) (.inr (by finiteness : (c : ENNReal) ≠ ⊤))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le)
    fun n => ?_
  have e : (fun (z : Coord 4) μ => T (fun ν => φ n.1 ν z.ofLp) μ - T (fun ν => φ n.2 ν z.ofLp) μ) =
      fun z => T fun μ => φ n.1 μ z.ofLp - φ n.2 μ z.ofLp := funext fun z => funext fun μ =>
    (congrFun (T.map_sub (fun ν => φ n.1 ν z.ofLp) fun ν => φ n.2 ν z.ofLp) μ).symm
  dsimp only
  rw [e]
  exact hb _ (contDiff_pi.2 fun μ => ((hS _ (hφ _) μ).sub (hS _ (hφ _) μ)).comp
    (EuclideanSpace.equiv (Fin 4) ℝ).contDiff).contDiffOn

omit hS in
/-- Members are limits. -/
theorem IsSobolevLimit.of_mem (hF : F ∈ S) : IsSobolevLimit k S F := by
  refine ⟨fun _ => F, fun _ => hF, fun _ _ => tendsto_const_nhds, fun C _ => ?_⟩
  have e : (fun (z : Coord 4) μ => F μ z.ofLp - F μ z.ofLp) = 0 :=
    funext fun _ => funext fun _ => sub_self _
  simp only [e, normSq_of_zero, tendsto_const_nhds]

omit hS

variable (V) in
/-- The derivative along the coordinate `i` of the component `j`. -/
private def entry (i j : Fin 4) : (Coord 4 →L[ℝ] (Fin 4 → V)) →L[ℝ] V :=
  (ContinuousLinearMap.proj j).comp
    (ContinuousLinearMap.apply ℝ (Fin 4 → V) (EuclideanSpace.single i (1 : ℝ)))

variable (V) in
/-- The divergence with the self-dual curl as a function of the derivative. -/
private def symbolMap : (Coord 4 →L[ℝ] (Fin 4 → V)) →L[ℝ] (Fin 4 → V) :=
  ContinuousLinearMap.pi ![entry V 0 0 + entry V 1 1 + entry V 2 2 + entry V 3 3,
    entry V 0 1 - entry V 1 0 + entry V 2 3 - entry V 3 2,
    entry V 0 2 - entry V 2 0 + entry V 3 1 - entry V 1 3,
    entry V 0 3 - entry V 3 0 + entry V 1 2 - entry V 2 1]

private theorem divCurl_eq_symbolMap (hF : ∀ μ, Differentiable ℝ (F μ)) (z : Coord 4) :
    (fun μ => divCurl F μ z.ofLp) =
      symbolMap V (fderiv ℝ (fun (y : Coord 4) μ => F μ y.ofLp) z) := by
  have hp : ∀ i j, partialAlong i (F j) z.ofLp =
      entry V i j (fderiv ℝ (fun (y : Coord 4) μ => F μ y.ofLp) z) := fun i j => by
    have h1 : ∀ μ, HasFDerivAt (fun y : Coord 4 => F μ y.ofLp) _ z := fun μ =>
      (hF μ z.ofLp).hasFDerivAt.comp z (EuclideanSpace.equiv (Fin 4) ℝ).hasFDerivAt
    erw [(hasFDerivAt_pi.2 h1).fderiv]
    rfl
  funext μ
  fin_cases μ <;> simp [divCurl, symbolMap, hp]

include hS in
/-- The divergence with the self-dual curl loses one derivative. -/
theorem IsSobolevLimit.divCurl [CompleteSpace V] {S' : Set (Fin 4 → (Fin 4 → ℝ) → V)}
    (hD : ∀ F ∈ S, divCurl F ∈ S') (hd : ∀ μ, Differentiable ℝ (F μ))
    (hF : IsSobolevLimit 5 S F) : IsSobolevLimit 4 S' (divCurl F) := by
  obtain ⟨φ, hφ, h, hc⟩ := hF
  let G : ℕ → Coord 4 → Fin 4 → V := fun n z μ => φ n μ z.ofLp
  have hG : ∀ n, ContDiff ℝ ∞ (G n) := fun n =>
    contDiff_pi.2 fun μ => (hS _ (hφ n) μ).comp (EuclideanSpace.equiv (Fin 4) ℝ).contDiff
  have he : ∀ n (z : Coord 4), (fun μ => EllipticTorus.divCurl (φ n) μ z.ofLp) =
      symbolMap V (fderiv ℝ (G n) z) := fun n => divCurl_eq_symbolMap fun μ => (hS _ (hφ n) μ).differentiable (by simp)
  refine ⟨fun n => EllipticTorus.divCurl (φ n), fun n => hD _ (hφ n), fun μ x => ?_,
    fun C hC => ?_⟩
  · have h1 := (SobolevLimits.tendstoUniformlyOn isOpen_univ (fun n => (hG n).contDiffOn)
      (u := fun z μ => F μ z.ofLp) (fun z _ => tendsto_pi_nhds.2 fun μ => h μ z.ofLp)
      (fun C _ hC => hc C hC) (subset_univ {WithLp.toLp 2 x}) isCompact_singleton).2.tendsto_at rfl
    have h2 := tendsto_pi_nhds.1 (((symbolMap V).continuous.tendsto _).comp h1) μ
    rw [← divCurl_eq_symbolMap hd] at h2
    exact h2.congr fun n => (congrFun (he n (WithLp.toLp 2 x)) μ).symm
  · obtain ⟨c, hb⟩ := exists_normSq_apply_le isOpen_univ (subset_univ C) hC.measurableSet 0 4
      (a := fun _ => symbolMap V) contDiffOn_const fun j _ =>
        exists_bound_of_isCompact isOpen_univ (subset_univ C) hC contDiffOn_const j
    have h4 : Tendsto (fun n : ℕ × ℕ => c * normSq 0 5 C
        fun z μ => φ n.1 μ z.ofLp - φ n.2 μ z.ofLp) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (hc C hC) (.inr (by finiteness : (c : ENNReal) ≠ ⊤))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le)
      fun n => ?_
    have e : (fun (z : Coord 4) μ => EllipticTorus.divCurl (φ n.1) μ z.ofLp -
        EllipticTorus.divCurl (φ n.2) μ z.ofLp) =
          fun z => symbolMap V (fderiv ℝ (fun y => G n.1 y - G n.2 y) z) := funext fun z => by
      rw [fderiv_fun_sub ((hG _).differentiable (by simp) z) ((hG _).differentiable (by simp) z),
        map_sub, ← he, ← he]
      rfl
    dsimp only
    rw [e]
    refine (hb _ (((hG _).sub (hG _)).fderiv_right (m := ∞) (by simp)).contDiffOn).trans ?_
    gcongr
    exact SobolevLimits.normSq_fderiv_le 4 C _

end EllipticTorus

namespace FarTopology.Excision.FourTorus

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory InstantonWeb

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {M M' : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {S : Set M} {S' : Set M'}
  {A₃ : BifoldAtlas 3 (𝓡 3) M S} {A₃' : BifoldAtlas 3 (𝓡 3) M' S'} {g₃ : BifoldMetric A₃}
  {g₃' : BifoldMetric A₃'} {collar : ℝ × M → Torus} {collar' : ℝ × M' → Torus}
  [IsEmpty A₃.Index] [IsEmpty A₃'.Index] {e : CylindricalEnd torusMetric g₃ collar (Iio (-1))}
  {e' : CylindricalEnd torusMetric g₃' collar' (Ioi 1)} {ε : ℝ} {k : ℕ}

open Classical in
/-- The section with the values `L (G z)`. -/
def fieldOf (L : (Fin 4 → V) →L[ℝ] F) (G : Fin 4 → (Fin 4 → ℝ) → V) (i : torusAtlas.Index)
    (z : Coord 4) : F :=
  if z ∈ torusAtlas.domain i then L (fun μ => G μ z.ofLp) else 0

/-- On a chart the section is a smooth function. -/
theorem contDiffOn_fieldOf (L : (Fin 4 → V) →L[ℝ] F) {G : Fin 4 → (Fin 4 → ℝ) → V}
    (hG : ∀ μ, ContDiff ℝ ∞ (G μ)) (i : torusAtlas.Index) :
    ContDiffOn ℝ ∞ (fieldOf L G i) (torusAtlas.domain i) :=
  (L.contDiff.comp (contDiff_pi.2 fun μ => (hG μ).comp
    (EuclideanSpace.equiv (Fin 4) ℝ).contDiff)).contDiffOn.congr fun _ hz => if_pos hz

/-- Limits of functions give limits of sections. -/
theorem tendsToIn_fieldOf (L : (Fin 4 → V) →L[ℝ] F) {φ : ℕ → Fin 4 → (Fin 4 → ℝ) → V}
    {G : Fin 4 → (Fin 4 → ℝ) → V} (hφ : ∀ n μ, ContDiff ℝ ∞ (φ n μ))
    (h : ∀ μ x, Tendsto (fun n => φ n μ x) atTop (𝓝 (G μ x)))
    (hc : ∀ C : Set (Coord 4), IsCompact C → Tendsto (fun n : ℕ × ℕ =>
      normSq 0 k C fun z μ => φ n.1 μ z.ofLp - φ n.2 μ z.ofLp) atTop (𝓝 0)) :
    TendsToIn e e' ε k (fun n => fieldOf L (φ n)) (fieldOf L G) := by
  refine ⟨fun i z => ?_, fun i C hC hc' => ?_, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  · by_cases hz : z ∈ torusAtlas.domain i
    · simp only [fieldOf, if_pos hz]
      exact (L.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun μ => h μ _)
    · simp only [fieldOf, if_neg hz, tendsto_const_nhds]
  · obtain ⟨c, hb⟩ := exists_normSq_apply_le isOpen_univ (subset_univ C) hc'.measurableSet 0 k
      (a := fun _ => L) contDiffOn_const fun j _ =>
        exists_bound_of_isCompact isOpen_univ (subset_univ C) hc' contDiffOn_const j
    have h4 : Tendsto (fun n : ℕ × ℕ => c * normSq 0 k C
        fun z μ => φ n.1 μ z.ofLp - φ n.2 μ z.ofLp) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (hc C hc') (.inr (by finiteness : (c : ENNReal) ≠ ⊤))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le)
      fun n => ?_
    dsimp only
    rw [SobolevLimits.normSq_congr (torusAtlas.isOpen_domain i) hc'.measurableSet hC
      (w := fun z => L fun μ => φ n.1 μ z.ofLp - φ n.2 μ z.ofLp) fun z hz => ?_]
    · exact hb _ (contDiff_pi.2 fun μ => ((hφ _ μ).sub (hφ _ μ)).comp
        (EuclideanSpace.equiv (Fin 4) ℝ).contDiff).contDiffOn
    · simp only [Pi.sub_apply, fieldOf, if_pos hz, ← map_sub]
      rfl

omit [IsEmpty A₃.Index] [IsEmpty A₃'.Index] in
/-- Limits of sections give limits of functions. -/
theorem exists_isSobolevLimit {L : (Fin 4 → V) →L[ℝ] F} {R : F →L[ℝ] (Fin 4 → V)}
    (hR : ∀ a, R (L a) = a) {φ : ℕ → Fin 4 → (Fin 4 → ℝ) → V}
    (hφ : ∀ n μ, ContDiff ℝ ∞ (φ n μ)) {u : torusAtlas.Index → Coord 4 → F}
    (h : TendsToIn e e' ε k (fun n => fieldOf L (φ n)) u) :
    ∃ G : Fin 4 → (Fin 4 → ℝ) → V, u = fieldOf L G ∧
      (∀ μ x, Tendsto (fun n => φ n μ x) atTop (𝓝 (G μ x))) ∧
      ∀ C : Set (Coord 4), IsCompact C → Tendsto (fun n : ℕ × ℕ =>
        normSq 0 k C fun z μ => φ n.1 μ z.ofLp - φ n.2 μ z.ofLp) atTop (𝓝 0) := by
  have hself : ∀ z : Coord 4, z ∈ torusAtlas.domain z := fun z =>
    Metric.mem_ball_self (by norm_num)
  let G : Fin 4 → (Fin 4 → ℝ) → V := fun μ x => R (u (WithLp.toLp 2 x) (WithLp.toLp 2 x)) μ
  have hG : ∀ μ x, Tendsto (fun n => φ n μ x) atTop (𝓝 (G μ x)) := fun μ x => by
    have h1 := tendsto_pi_nhds.1 ((R.continuous.tendsto _).comp
      (h.1 (WithLp.toLp 2 x) (WithLp.toLp 2 x))) μ
    refine h1.congr fun n => ?_
    simp [fieldOf, hself, hR]
  refine ⟨G, funext fun i => funext fun z => ?_, hG, fun C hC =>
    tendsto_normSq_of_locally hC fun z _ => ?_⟩
  · refine tendsto_nhds_unique (h.1 i z) ?_
    by_cases hz : z ∈ torusAtlas.domain i
    · simp only [fieldOf, if_pos hz]
      exact (L.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun μ => hG μ _)
    · simp only [fieldOf, if_neg hz, tendsto_const_nhds]
  · set K : Set (Coord 4) := Metric.closedBall z (1 / 8) with hK
    have hKD : K ⊆ torusAtlas.domain z := Metric.closedBall_subset_ball (by norm_num)
    have hKc : IsCompact K := isCompact_closedBall z _
    refine ⟨K, Metric.closedBall_mem_nhds z (by norm_num), ?_⟩
    obtain ⟨c, hb⟩ := exists_normSq_apply_le (torusAtlas.isOpen_domain z) hKD hKc.measurableSet 0 k
      (a := fun _ => R) contDiffOn_const fun j _ =>
        exists_bound_of_isCompact (torusAtlas.isOpen_domain z) hKD hKc contDiffOn_const j
    have h4 : Tendsto (fun n : ℕ × ℕ => c * normSq 0 k K
        (fieldOf L (φ n.1) z - fieldOf L (φ n.2) z)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (h.2.1 z K hKD hKc)
        (.inr (by finiteness : (c : ENNReal) ≠ ⊤))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le)
      fun n => ?_
    dsimp only
    rw [SobolevLimits.normSq_congr (torusAtlas.isOpen_domain z) hKc.measurableSet hKD
      (w := fun y => R ((fieldOf L (φ n.1) z - fieldOf L (φ n.2) z) y)) fun y hy => ?_]
    · exact hb _ ((contDiffOn_fieldOf L (hφ _) z).sub (contDiffOn_fieldOf L (hφ _) z))
    · simp only [Pi.sub_apply, fieldOf, if_pos hy, map_sub, hR]
      rfl

end FarTopology.Excision.FourTorus

end
