import Canon.Lemmas.Topology.Conical.Maps

/-!
# Shears along the cone-locus

A map of a basic that moves the points along the cone-locus by a multiple of their radius is
conically smooth, though its derivative in the direction of the radius is not zero.

## Main results

* `Topology.Conical.smoothOn_shear`
* `Topology.Conical.comp_shear_mem_charts`
-/

open Set Filter Topology
open scoped NNReal

noncomputable section

namespace Topology.Conical

open ConicalLevel

/-- The shear which moves a point along the cone-locus by its radius times `u`. -/
def shear {E X : Type} [AddCommGroup E] [Module ℝ E] (u : E) (z : E × OpenCone X) :
    E × OpenCone X :=
  (z.1 + (OpenCone.radius z.2 : ℝ) • u, z.2)

/-- The opposite shear inverts a shear. -/
theorem shear_neg_shear {E X : Type} [AddCommGroup E] [Module ℝ E] (u : E) (z : E × OpenCone X) :
    shear (-u) (shear u z) = z :=
  Prod.ext (by simp [shear]) rfl

/-- A shear is continuous. -/
theorem continuous_shear {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    (u : E) : Continuous (shear u : E × OpenCone X → E × OpenCone X) :=
  (continuous_fst.add ((NNReal.continuous_coe.comp
    (OpenCone.continuous_radius.comp continuous_snd)).smul continuous_const)).prodMk continuous_snd

/-- A shear is `C^k` along the cone-locus for every `k`: its derivative is a shear. -/
theorem along_shear {X : Type} [TopologicalSpace X] {k : ℕ} : ∀ {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set (E × OpenCone X)} (u : E),
    ConicallyContDiffAlong k E E U (shear u) := by
  induction k with
  | zero => exact fun u => (continuous_shear u).continuousOn
  | succ k ih =>
    intro E _ _ U u
    refine ⟨(continuous_shear u).continuousOn, fun _ _ => rfl, shear (0, u), ih _, fun x _ => ?_⟩
    refine ⟨by simp [shear], Tendsto.congr' (f₁ := fun q : ℝ≥0 × ((E × E) × OpenCone X) =>
      (q.2.1.2 + (OpenCone.radius q.2.2 : ℝ) • u, q.2.2)) ?_ ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with q hq
      have h0 : (q.1 : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hq.1.ne'
      refine Prod.ext ?_ ?_
      · simp only [coneQuotient, coneRay, shear, OpenCone.radius_scale, OpenCone.radius_apex,
          NNReal.coe_mul, NNReal.coe_zero, zero_smul, add_zero, mul_smul]
        rw [add_assoc, add_sub_cancel_left, ← smul_add, inv_smul_smul₀ h0]
      · simp only [coneQuotient, coneRay, shear, OpenCone.scale_scale]
        rw [inv_mul_cancel₀ hq.1.ne', OpenCone.scale_one]
    · have hc : Continuous fun q : ℝ≥0 × ((E × E) × OpenCone X) =>
          (q.2.1.2 + (OpenCone.radius q.2.2 : ℝ) • u, q.2.2) := by
        have := OpenCone.continuous_radius (X := X)
        fun_prop
      exact (hc.tendsto' _ _ (by simp [shear])).mono_left nhdsWithin_le_nhds

/-- A shear is conically smooth. -/
theorem smoothOn_shear {X : StratifiedSpace.{0}} (a : ConicallySmoothStructure X) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (E × OpenCone X.carrier)} (u : E) :
    conicallySmoothLevel.SmoothOn a a E E U (shear u) := by
  let v : ∀ n, E × ℝ × EuclideanSpace ℝ (Fin n) → E × ℝ × EuclideanSpace ℝ (Fin n) := fun n p =>
    (p.1 + Real.exp p.2.1 • u, p.2.1, p.2.2)
  have hv : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n) := fun n =>
    (contDiff_fst.add ((Real.contDiff_exp.comp contDiff_snd.fst).smul contDiff_const)).prodMk
      (contDiff_snd.fst.prodMk contDiff_snd.snd)
  have hkey : ∀ (ψ : BasicChart ConicallySmoothStructure X) y,
      ψ.coneChart E (v ψ.dim y.1, y.2) = shear u (ψ.coneChart E y) := fun ψ y =>
    Prod.ext (by simp [BasicChart.coneChart, v, shear, (Real.exp_pos _).le]) rfl
  have hlift : ∀ ψ ∈ a.charts, ∀ W, conicallySmoothLevel.SmoothOn ψ.str ψ.str
      (E × ℝ × EuclideanSpace ℝ (Fin ψ.dim)) (E × ℝ × EuclideanSpace ℝ (Fin ψ.dim)) W
      fun y => (v ψ.dim y.1, y.2) := fun ψ hψ W => by
    have := (a.isConicallySmoothAtlas_charts.2.1.1 ψ hψ).1
    exact smoothOn_base ψ.str isOpen_univ (hv _).contDiffOn (mapsTo_univ _ _)
  rw [ConicalLevel.SmoothOn.eq_1]
  refine ⟨(continuous_shear u).continuousOn, fun p _ _ => ⟨univ, isOpen_univ, mem_univ _, fun k =>
    along_shear u⟩, fun ψ hψ => ?_, fun χ hχ h hh => ?_⟩
  · exact ((smoothOn_coneChart a hψ E univ).comp (hlift ψ hψ _) (mapsTo_univ _ _)).congr
      fun y _ => (hkey ψ y).symm
  · have hemb := isOpenEmbedding_coneChart χ (a.isOpenEmbedding_map hχ) E
    refine ConicalLevel.SmoothOn.of_source (hemb.toIsEmbedding.continuousOn_iff.2
      ((continuous_shear u).continuousOn.congr hh)) (fun p hp => ?_) fun ψ hψ => ?_
    · exact χ.apex_notMem_range_coneChart _ hp.2
    · have hr : ∀ y ∈ ψ.coneChart E ⁻¹' (U ∩ shear u ⁻¹' range (χ.coneChart E)),
          ψ.coneChart E (v ψ.dim y.1, y.2) ∈ range (χ.coneChart E) := fun y hy =>
        (hkey ψ y).symm ▸ hy.2
      refine ((smoothOn_coneCoordinates a hψ hχ E (coneCoordinates χ (ψ.coneChart E))
        {w | ψ.coneChart E w ∈ range (χ.coneChart E)}
        fun w hw => eqOn_coneCoordinates χ _ hw).comp (hlift ψ hψ _) hr).congr
        fun y hy => hemb.injective ?_
      exact (hh hy).trans ((hkey ψ y).symm.trans
        (eqOn_coneCoordinates χ (ψ.coneChart E) (hr y hy)).symm)

/-- A shear is an open embedding. -/
theorem isOpenEmbedding_shear {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] (u : E) : IsOpenEmbedding (shear u : E × OpenCone X → E × OpenCone X) :=
  Homeomorph.isOpenEmbedding
    { toFun := shear u
      invFun := shear (-u)
      left_inv := shear_neg_shear u
      right_inv := fun z => by simpa using shear_neg_shear (-u) z
      continuous_toFun := continuous_shear u
      continuous_invFun := continuous_shear (-u) }

/-- A chart followed after a shear is a chart. -/
theorem comp_shear_mem_charts {X : StratifiedSpace.{0}} (a : ConicallySmoothStructure X) {n : ℕ}
    {L : StratifiedSpace.{0}} {b : ConicallySmoothStructure L}
    {f : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → X.carrier}
    (h : (⟨n, L, b, f⟩ : BasicChart ConicallySmoothStructure X) ∈ a.charts)
    (u : EuclideanSpace ℝ (Fin n)) :
    (⟨n, L, b, f ∘ shear u⟩ : BasicChart ConicallySmoothStructure X) ∈ a.charts := by
  have he := isOpenEmbedding_shear (X := L.carrier) u
  refine a.comp_mem_charts h n b (a.compactSpace_link h) (a.rank_lt_of_mem h) (shear u)
    ((a.isStratifiedOpenEmbedding_map h).comp ⟨he, ⟨⟨_, he.continuous⟩, ContinuousMap.id _,
      fun _ => rfl⟩, rfl, fun _ _ _ _ h => h⟩) ⟨he, smoothOn_shear b u, fun k hk => ?_⟩
  refine (smoothOn_shear b (-u)).congr ?_
  rintro _ ⟨z, rfl⟩
  exact (hk z).trans (shear_neg_shear u z).symm

end Topology.Conical
