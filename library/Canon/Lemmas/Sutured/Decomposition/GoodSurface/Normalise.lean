/-
A field and a normal made standard next to the boundary in a window.
-/
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Normal
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Shear
import Canon.Lemmas.Sutured.Spinc.Equivalence

/-!
# A standard pair next to the boundary

For a surface that is a graph near the boundary in a window, a field and a positive normal which
are nowhere opposite are changed, keeping the class of the field and this property, so that in a
thin box at the boundary the normal is the normal of the graph and the field is the model field,
whose angle is carried down to zero as the depth grows.  The changes are straight segments, which
are allowed on the boundary itself, hence by compactness in a thin enough collar.

## Main results

* `Sutured.GoodSurface.Window.exists_standard`: the standard pair.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Filter

noncomputable section

namespace Sutured.GoodSurface

/-- One on `[-a, a]`, zero outside `(-b, b)` and linear between. -/
def ramp (a b x : ℝ) : ℝ :=
  max 0 (min 1 ((b - |x|) / (b - a)))

theorem ramp_mem (a b x : ℝ) : ramp a b x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem ramp_eq_one {a b x : ℝ} (hab : a < b) (h : |x| ≤ a) : ramp a b x = 1 := by
  rw [ramp, min_eq_left, max_eq_right zero_le_one]
  rw [le_div_iff₀ (sub_pos.2 hab)]
  linarith

theorem ramp_eq_zero {a b x : ℝ} (hab : a < b) (h : b ≤ |x|) : ramp a b x = 0 :=
  max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))

theorem continuous_ramp (a b : ℝ) : Continuous (ramp a b) := by
  unfold ramp
  fun_prop

/-- The weight of the box of depth `r` and radius `a`. -/
def weight (a r : ℝ) (x : EuclideanHalfSpace 3) : ℝ :=
  ramp (r / 2) r (x.1 0) * (ramp a (a + 1) (x.1 1) * ramp a (a + 1) (x.1 2))

theorem continuous_weight (a r : ℝ) : Continuous (weight a r) := by
  have h : ∀ j : Fin 3, Continuous fun x : EuclideanHalfSpace 3 => x.1 j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      continuous_subtype_val
  exact ((continuous_ramp _ _).comp (h 0)).mul
    (((continuous_ramp _ _).comp (h 1)).mul ((continuous_ramp _ _).comp (h 2)))

theorem weight_mem (a r : ℝ) (x : EuclideanHalfSpace 3) : weight a r x ∈ Icc (0 : ℝ) 1 :=
  unitInterval.mul_mem (ramp_mem _ _ _) (unitInterval.mul_mem (ramp_mem _ _ _) (ramp_mem _ _ _))

theorem weight_eq_one {a r : ℝ} {x : EuclideanHalfSpace 3} (hr : 0 < r) (h0 : x.1 0 ≤ r / 2)
    (h1 : |x.1 1| ≤ a) (h2 : |x.1 2| ≤ a) : weight a r x = 1 := by
  rw [weight, ramp_eq_one (by linarith) (by rwa [abs_of_nonneg x.2]),
    ramp_eq_one (by linarith) h1, ramp_eq_one (by linarith) h2, one_mul, one_mul]

/-- The box of depth at most one and radius `a`. -/
def box (a : ℝ) : Set (EuclideanHalfSpace 3) :=
  {x | x.1 0 ≤ 1 ∧ |x.1 1| ≤ a ∧ |x.1 2| ≤ a}

theorem isCompact_box (a : ℝ) : IsCompact (box a) := by
  have hc : Topology.IsClosedEmbedding
      (Subtype.val : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3)) :=
    (isClosed_Ici.preimage (EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous).isClosedEmbedding_subtypeVal
  refine (hc.isCompact_preimage (isCompact_coords_le (max a 1))).of_isClosed_subset ?_
    fun x hx i => ?_
  · have h : ∀ j : Fin 3, Continuous fun x : EuclideanHalfSpace 3 => x.1 j := fun j =>
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
        continuous_subtype_val
    exact (isClosed_le (h 0) continuous_const).inter
      ((isClosed_le (h 1).abs continuous_const).inter (isClosed_le (h 2).abs continuous_const))
  · fin_cases i
    exacts [(abs_of_nonneg x.2).trans_le (hx.1.trans (le_max_right _ _)),
      hx.2.1.trans (le_max_left _ _), hx.2.2.trans (le_max_left _ _)]

theorem weight_pos_mem {a r : ℝ} {x : EuclideanHalfSpace 3} (hr : 0 < r) (hr1 : r ≤ 1)
    (h : weight a r x ≠ 0) : x.1 0 < r ∧ x ∈ box (a + 1) := by
  simp only [weight, ne_eq, mul_eq_zero, not_or] at h
  obtain ⟨h0, h1, h2⟩ := h
  have h0' : |x.1 0| < r := not_le.1 fun hle => h0 (ramp_eq_zero (by linarith) hle)
  refine ⟨(le_abs_self _).trans_lt h0', ((le_abs_self _).trans h0'.le).trans hr1,
    le_of_not_ge fun hle => h1 (ramp_eq_zero (by linarith) hle),
    le_of_not_ge fun hle => h2 (ramp_eq_zero (by linarith) hle)⟩

/-- A closed set of a compact space which misses the zeros of a function keeps away from them. -/
theorem exists_pos_of_ne_zero {X : Type*} [TopologicalSpace X] {K bad : Set X} (hK : IsCompact K)
    (hbad : IsClosed (K ∩ bad)) {f : X → ℝ} (hf : ContinuousOn f K) (h0 : ∀ x ∈ K, 0 ≤ f x)
    (h : ∀ x ∈ K ∩ bad, f x ≠ 0) : ∃ ε > 0, ∀ x ∈ K ∩ bad, ε ≤ f x := by
  rcases (K ∩ bad).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun x hx => absurd hx (he ▸ notMem_empty x)⟩
  · obtain ⟨x, hx, hmin⟩ := (hK.of_isClosed_subset hbad inter_subset_left).exists_isMinOn hne
      (hf.mono inter_subset_left)
    exact ⟨f x, lt_of_le_of_ne (h0 x hx.1) (Ne.symm (h x hx)), fun y hy => hmin hy⟩

/-- The model normal at continuously moving places is continuous. -/
theorem continuousOn_graphNormal {X : Type*} [TopologicalSpace X] {G : ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) {u v : X → ℝ} {s : Set X} (hu : ContinuousOn u s)
    (hv : ContinuousOn v s) :
    ContinuousOn (fun p => graphNormal G (u p) (v p)) s :=
  (continuous_graphNormal hG).comp_continuousOn (f := fun p => (u p, v p)) (hu.prodMk hv)

/-- The model field at continuously moving places is continuous. -/
theorem continuous_modelField_comp {X : Type*} [TopologicalSpace X] {φ v : X → ℝ}
    (hφ : Continuous φ) (hv : Continuous v) : Continuous fun p => modelField (φ p) (v p) :=
  continuous_modelField.comp (f := fun p => (φ p, v p)) (hφ.prodMk hv)

/-- The radius of the box of a standard pair. -/
def radius : ℝ :=
  2 * reach + 2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ}

namespace Window

variable (W : Window S)

/-- Opposite directions in coordinates are opposite directions. -/
theorem isPositiveMultiple_write_iff {p : M} {a b : EuclideanSpace ℝ (Fin 3)} :
    SuturedManifold.IsPositiveMultiple (W.write p a) (-W.write p b) ↔
      SuturedManifold.IsPositiveMultiple a (-b) := by
  refine exists_congr fun c => and_congr_right fun _ => ?_
  show W.frame _ a = c • -W.frame _ b ↔ _
  rw [← map_neg, ← ContinuousLinearEquiv.map_smul]
  exact (W.frame _).injective.eq_iff

theorem isPositiveMultiple_iff_nonOpposite {p : M} {a b : TangentSpace (𝓡∂ 3) p} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    ¬ SuturedManifold.IsPositiveMultiple a (-b) ↔ NonOpposite (W.read p a) (W.read p b) := by
  rw [nonOpposite_iff (fun h => ha ?_) (fun h => hb ?_), ← W.isPositiveMultiple_write_iff,
    W.write_read, W.write_read]
  · rw [← W.write_read p a, h]
    exact map_zero (W.frame _)
  · rw [← W.write_read p b, h]
    exact map_zero (W.frame _)

variable {S₁ : DecomposingSurface γ} {G : ℝ → ℝ} {θ : ℝ → ℝ → ℝ}

/-- A positive normal has no zero. -/
theorem normal_ne_zero {ν : ∀ p : S₁.Surface, TangentSpace (𝓡∂ 3) (S₁.tube (p, 0))}
    (hν : S₁.IsPositiveNormal ν) (p : S₁.Surface) : ν p ≠ 0 := fun h0 => by
  obtain ⟨a, ha, he⟩ := hν.2.1 p
  rw [h0] at he
  have : (show EuclideanSpace ℝ (Fin 2) × ℝ from a) = 0 := by
    refine (S₁.isDecomposingTube.2.2.1 (p, 0)).1 ?_
    rw [he]
    exact (map_zero _).symm
  have ha' : (0 : ℝ) < (show EuclideanSpace ℝ (Fin 2) × ℝ from a).2 := ha
  simp [this] at ha'

/-- In a thin box the normal may be moved along the segment to the normal of the graph without
becoming opposite to the field. -/
theorem exists_depth_nonOpposite (hθ : W.IsAngle θ) (hΓ : W.Graph S₁ G)
    {v : ∀ p : M, TangentSpace (𝓡∂ 3) p} (hv : γ.IsBoundaryCompatible v)
    {ν : ∀ p : S₁.Surface, TangentSpace (𝓡∂ 3) (S₁.tube (p, 0))} (hν : S₁.IsPositiveNormal ν)
    (hop : ∀ p, ¬ SuturedManifold.IsPositiveMultiple (v (S₁.tube (p, 0))) (-ν p)) :
    ∃ ε > 0, ∀ p x, W.chart x = S₁.tube (p, 0) → x ∈ box (radius + 3) → x.1 0 < ε →
      ∀ t ∈ Icc (0 : ℝ) 1, NonOpposite (W.read (S₁.tube (p, 0)) (v (S₁.tube (p, 0))))
        ((1 - t) • W.read (S₁.tube (p, 0)) (ν p) + t • graphNormal G (x.1 1) (x.1 2)) := by
  set q : S₁.Surface → M := fun p => S₁.tube (p, 0) with hqdef
  have hq : Continuous q :=
    S₁.isDecomposingTube.1.continuous.comp (continuous_id.prodMk continuous_const)
  set P : Set S₁.Surface := q ⁻¹' (W.chart '' box (radius + 3)) with hP
  have hPc : IsCompact P :=
    (((isCompact_box _).image W.isOpenEmbedding.continuous).isClosed.preimage hq).isCompact
  have hPm : MapsTo q P (range W.chart) := fun p hp => image_subset_range _ _ hp
  set co : S₁.Surface → EuclideanHalfSpace 3 := fun p => W.coords (q p) with hco
  have hcoc : ContinuousOn co P := W.continuousOn_coords.comp hq.continuousOn hPm
  have hj : ∀ j : Fin 3, ContinuousOn (fun p => (co p).1 j) P := fun j =>
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      continuous_subtype_val).comp_continuousOn hcoc
  set a : S₁.Surface → EuclideanSpace ℝ (Fin 3) := fun p => W.read (q p) (v (q p)) with ha
  set b : S₁.Surface → EuclideanSpace ℝ (Fin 3) := fun p => W.read (q p) (ν p) with hb
  set N : S₁.Surface → EuclideanSpace ℝ (Fin 3) :=
    fun p => graphNormal G ((co p).1 1) ((co p).1 2) with hN
  set seg : S₁.Surface × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun w => (1 - w.2) • b w.1 + w.2 • N w.1 with hseg
  set K : Set (S₁.Surface × ℝ) := P ×ˢ Icc (0 : ℝ) 1 with hK
  set bad : Set (S₁.Surface × ℝ) :=
    {w | ‖a w.1‖ • seg w + ‖seg w‖ • a w.1 = 0} with hbad
  have hac : ContinuousOn a P :=
    W.continuousOn_read (σ := fun p => v (q p)) (hv.1.comp hq).continuousOn hPm
  have hbc : ContinuousOn b P := W.continuousOn_read hν.1.continuousOn hPm
  have hNc : ContinuousOn N P :=
    continuousOn_graphNormal hΓ.contDiff (hj 1) (hj 2)
  have hsc : ContinuousOn seg K :=
    ((continuous_const.sub continuous_snd).continuousOn.smul
      (hbc.comp continuous_fst.continuousOn fun w hw => hw.1)).add
      (continuous_snd.continuousOn.smul (hNc.comp continuous_fst.continuousOn fun w hw => hw.1))
  have hKc : IsCompact K := hPc.prod isCompact_Icc
  have hbadc : IsClosed (K ∩ bad) := by
    have hc : ContinuousOn (fun w => ‖a w.1‖ • seg w + ‖seg w‖ • a w.1) K := by
      have h1 : ContinuousOn (fun w : S₁.Surface × ℝ => a w.1) K :=
        hac.comp continuous_fst.continuousOn fun w hw => hw.1
      exact (h1.norm.smul hsc).add (hsc.norm.smul h1)
    exact hc.preimage_isClosed_of_isClosed ((((isCompact_box _).image
      W.isOpenEmbedding.continuous).isClosed.preimage hq).prod isClosed_Icc) isClosed_singleton
  obtain ⟨ε, hε, hgap⟩ := exists_pos_of_ne_zero hKc hbadc
    (f := fun w => (co w.1).1 0) ((hj 0).comp continuous_fst.continuousOn fun w hw => hw.1)
    (fun w _ => (co w.1).2) fun w hw h0 => by
      obtain ⟨⟨hp, ht⟩, hw0⟩ := hw
      have hx : W.chart (co w.1) = q w.1 := W.chart_coords (hPm hp)
      have hm := W.isModelNormal_read hΓ hν hx h0
      have hbdv : IsModelBoundary (θ ((co w.1).1 1) ((co w.1).1 2)) ((co w.1).1 2) (a w.1) := by
        refine (W.isBoundaryVector_write_iff hθ (a w.1)).1 ?_ h0
        rw [hx, ha]
        exact (W.write_read _ _).symm ▸ hv.2.2.1 _
      exact nonOpposite_of_boundary hbdv
        (fun h => by simpa using hθ.cos_pos W _ h.ge (η := 1) ⟨zero_le_one, le_rfl⟩) hm
        (hΓ.edge_deriv_ne_zero W (by simp [h0]) (hx ▸ ⟨(w.1, 0), rfl, rfl⟩))
        ((W.isPositiveMultiple_iff_nonOpposite (hv.2.1 _) (normal_ne_zero hν _)).1 (hop _)) ht hw0
  refine ⟨ε, hε, fun p x hx hbox hlt t ht hzero => ?_⟩
  have hxc : co p = x := (congrArg W.coords hx).symm.trans (W.coords_chart x)
  have hmem : (p, t) ∈ K ∩ bad := by
    refine ⟨⟨⟨x, hbox, hx⟩, ht⟩, ?_⟩
    simp only [hbad, mem_ofPred_eq, hseg, ha, hb, hN, hxc]
    exact hzero
  have := hgap _ hmem
  simp only [hxc] at this
  linarith

/-- **First step:** the normal is made the normal of the graph in a thin box. -/
theorem exists_standard_normal (hT : γ.tori = ∅) (hθ : W.IsAngle θ) (hΓ : W.Graph S₁ G)
    {v : ∀ p : M, TangentSpace (𝓡∂ 3) p} (hv : γ.IsBoundaryCompatible v)
    {ν : ∀ p : S₁.Surface, TangentSpace (𝓡∂ 3) (S₁.tube (p, 0))} (hν : S₁.IsPositiveNormal ν)
    (hop : ∀ p, ¬ SuturedManifold.IsPositiveMultiple (v (S₁.tube (p, 0))) (-ν p)) :
    ∃ (r₁ : ℝ) (ν' : ∀ p : S₁.Surface, TangentSpace (𝓡∂ 3) (S₁.tube (p, 0))),
      0 < r₁ ∧ 3 * r₁ ≤ 1 ∧ S₁.IsPositiveNormal ν' ∧
      (∀ p, ¬ SuturedManifold.IsPositiveMultiple (v (S₁.tube (p, 0))) (-ν' p)) ∧
      ∀ p x, W.chart x = S₁.tube (p, 0) → x.1 0 ≤ r₁ → x ∈ box (radius + 2) →
        W.read (S₁.tube (p, 0)) (ν' p) = graphNormal G (x.1 1) (x.1 2) := by
  set q : S₁.Surface → M := fun p => S₁.tube (p, 0) with hqdef
  have hq : Continuous q :=
    S₁.isDecomposingTube.1.continuous.comp (continuous_id.prodMk continuous_const)
  set P : Set S₁.Surface := q ⁻¹' (W.chart '' box (radius + 3)) with hP
  set co : S₁.Surface → EuclideanHalfSpace 3 := fun p => W.coords (q p) with hco
  set a : S₁.Surface → EuclideanSpace ℝ (Fin 3) := fun p => W.read (q p) (v (q p)) with ha
  set b : S₁.Surface → EuclideanSpace ℝ (Fin 3) := fun p => W.read (q p) (ν p) with hb
  set N : S₁.Surface → EuclideanSpace ℝ (Fin 3) :=
    fun p => graphNormal G ((co p).1 1) ((co p).1 2) with hN
  set seg : S₁.Surface × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun w => (1 - w.2) • b w.1 + w.2 • N w.1 with hseg
  obtain ⟨ε, hε, hgap⟩ := W.exists_depth_nonOpposite hθ hΓ hv hν hop
  set r₁ : ℝ := min (ε / 2) (1 / 6) with hr₁
  have hr₁0 : 0 < r₁ := lt_min (by linarith) (by norm_num)
  set ρ : EuclideanHalfSpace 3 → ℝ := weight (radius + 2) (2 * r₁) with hρ
  set f : S₁.Surface → EuclideanSpace ℝ (Fin 3) := fun p => seg (p, ρ (co p)) with hf
  have hsmall : ∀ p, ρ (co p) ≠ 0 → q p ∈ range W.chart →
      (co p).1 0 < ε ∧ |3 * (co p).1 0| ≤ 1 ∧ p ∈ P := fun p hne hp => by
    have h := weight_pos_mem (by linarith) (by linarith [min_le_right (ε / 2) (1 / 6)]) hne
    have h1 : r₁ ≤ ε / 2 := min_le_left _ _
    have h2 : r₁ ≤ 1 / 6 := min_le_right _ _
    exact ⟨by linarith [h.1], abs_le.2 ⟨by linarith [(co p).2], by linarith [h.1]⟩,
      ⟨co p, by simpa [add_assoc, show (2 : ℝ) + 1 = 3 by norm_num] using h.2, W.chart_coords hp⟩⟩
  have hfc : ContinuousOn f (q ⁻¹' range W.chart) := by
    have h1 : ContinuousOn co (q ⁻¹' range W.chart) :=
      W.continuousOn_coords.comp hq.continuousOn fun _ h => h
    have h2 : ∀ j : Fin 3, ContinuousOn (fun p => (co p).1 j) (q ⁻¹' range W.chart) := fun j =>
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
        continuous_subtype_val).comp_continuousOn h1
    have h3 : ContinuousOn (fun p => ρ (co p)) (q ⁻¹' range W.chart) :=
      (continuous_weight _ _).comp_continuousOn h1
    exact ((continuousOn_const.sub h3).smul
      (W.continuousOn_read hν.1.continuousOn fun _ h => h)).add
      (h3.smul (continuousOn_graphNormal hΓ.contDiff (h2 1) (h2 2)))
  have hout : ∀ p x, W.chart x = q p → x ∉ box (radius + 3) → f p = b p := fun p x hx hnot => by
    have hxc : co p = x := (congrArg W.coords hx).symm.trans (W.coords_chart x)
    have h0 : ρ (co p) = 0 := by
      by_contra hne
      refine hnot ?_
      have h := (weight_pos_mem (by linarith)
        (by linarith [min_le_right (ε / 2) (1 / 6)]) hne).2
      rw [hxc] at h
      simpa [add_assoc, show (2 : ℝ) + 1 = 3 by norm_num] using h
    simp [hf, hseg, h0]
  have hN' : ∀ p, q p ∈ range W.chart → |3 * (co p).1 0| ≤ 1 →
      IsModelNormal G ((co p).1 1) ((co p).1 2) (N p) := fun p hp h3 =>
    isModelNormal_graphNormal (hΓ.edge_deriv_ne_zero W h3
      (by rw [W.chart_coords hp]; exact ⟨(p, 0), rfl, rfl⟩))
  refine ⟨r₁, W.change q ν f, hr₁0, by linarith [min_le_right (ε / 2) (1 / 6)], ?_, fun p => ?_,
    fun p x hx h0 hbox => ?_⟩
  · refine W.isPositiveNormal_change (G := G) hT hν hfc (isCompact_box (radius + 3)) hout
      (fun p x hx => ?_) fun p x hx h0 => ?_
    all_goals
      have hp : q p ∈ range W.chart := ⟨x, hx⟩
      have hxc : co p = x := (congrArg W.coords hx).symm.trans (W.coords_chart x)
    · by_cases hne : ρ (co p) = 0
      · obtain ⟨c, hc, he⟩ := hν.2.1 p
        refine ⟨c, hc, he.trans ?_⟩
        rw [hx, show f p = b p by simp [hf, hseg, hne]]
        exact (W.write_read _ _).symm
      · obtain ⟨-, h3, -⟩ := hsmall p hne hp
        rw [hxc] at h3
        refine (hΓ.positive_iff p x h3 hx _).2 ?_
        obtain ⟨c, hc, he⟩ := hν.2.1 p
        have h1 := (hΓ.positive_iff p x h3 hx (b p)).1 ⟨c, hc, he.trans (by
          rw [hx]
          exact (W.write_read _ _).symm)⟩
        have h2 := (hN' p hp (hxc ▸ h3)).1
        rw [hxc] at h2
        obtain ⟨ht0, ht1⟩ := weight_mem (radius + 2) (2 * r₁) (co p)
        have := convex_Ioi (0 : ℝ) h1 h2 (sub_nonneg.2 ht1) ht0 (sub_add_cancel 1 _)
        simp only [mem_Ioi, smul_eq_mul] at this
        simp only [hf, hseg, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hρ]
        linarith
    · have hm := W.isModelNormal_read hΓ hν hx h0
      have h2 := hN' p hp (by simp [hxc, h0])
      rw [hxc] at h2
      exact hm.segment h2 (weight_mem _ _ _)
  · by_cases hp : q p ∈ range W.chart
    swap
    · rw [W.change_of_read (p := q) fun h => absurd h hp]
      exact hop p
    rw [W.change_of_mem (p := q) hp]
    by_cases hne : ρ (co p) = 0
    · rw [show f p = b p by simp [hf, hseg, hne], hb]
      simp only [W.write_read]
      exact hop p
    obtain ⟨hlt, h3, x, hbox, hx⟩ := hsmall p hne hp
    have hxc : co p = x := (congrArg W.coords hx).symm.trans (W.coords_chart x)
    have hgood : NonOpposite (a p) (f p) := by
      simp only [ha, hf, hseg, hb, hN, hxc]
      exact hgap p x hx hbox (hxc ▸ hlt) _ (weight_mem _ _ _)
    rw [show v (q p) = W.write (q p) (a p) from (W.write_read _ _).symm,
      W.isPositiveMultiple_write_iff]
    refine (nonOpposite_iff (fun h => hv.2.1 (q p) ?_) fun h => hgood ?_).1 hgood
    · rw [← W.write_read (q p) (v (q p)), show W.read (q p) (v (q p)) = 0 from h]
      exact map_zero (W.frame _)
    · simp [h]
  · have hp : q p ∈ range W.chart := ⟨x, hx⟩
    have hxc : co p = x := (congrArg W.coords hx).symm.trans (W.coords_chart x)
    rw [W.change_of_mem (p := q) hp, W.read_write]
    have h1 : ρ (co p) = 1 := by
      rw [hxc]
      exact weight_eq_one (by linarith) (by linarith) hbox.2.1 hbox.2.2
    simp only [hf, hseg]
    rw [h1]
    simp [hN, hxc]

/-- **Second step:** the field is made the model field in a thin box. -/
theorem exists_model_field (hθ : W.IsAngle θ) (hΓ : W.Graph S₁ G)
    {v : ∀ p : M, TangentSpace (𝓡∂ 3) p} (hv : γ.IsBoundaryCompatible v)
    {ν : ∀ p : S₁.Surface, TangentSpace (𝓡∂ 3) (S₁.tube (p, 0))} (hν : S₁.IsPositiveNormal ν)
    (hop : ∀ p, ¬ SuturedManifold.IsPositiveMultiple (v (S₁.tube (p, 0))) (-ν p))
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hr₁' : 3 * r₁ ≤ 1)
    (hN : ∀ p x, W.chart x = S₁.tube (p, 0) → x.1 0 ≤ r₁ → x ∈ box (radius + 2) →
      W.read (S₁.tube (p, 0)) (ν p) = graphNormal G (x.1 1) (x.1 2)) :
    ∃ (r₂ : ℝ) (v' : ∀ p : M, TangentSpace (𝓡∂ 3) p), 0 < r₂ ∧ r₂ ≤ r₁ ∧
      γ.IsBoundaryCompatible v' ∧ γ.AreHomologousFields v v' ∧
      (∀ p, ¬ SuturedManifold.IsPositiveMultiple (v' (S₁.tube (p, 0))) (-ν p)) ∧
      ∀ x, x.1 0 ≤ r₂ → x ∈ box (radius + 1) →
        W.read (W.chart x) (v' (W.chart x)) = modelField (θ (x.1 1) (x.1 2)) (x.1 2) := by
  set a : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3) :=
    fun x => W.read (W.chart x) (v (W.chart x)) with ha
  have hac : Continuous a := continuousOn_univ.1 (W.continuousOn_read (σ := fun x => v (W.chart x))
    (hv.1.comp W.isOpenEmbedding.continuous).continuousOn fun x _ => mem_range_self x)
  have hcx : ∀ j : Fin 3, Continuous fun x : EuclideanHalfSpace 3 => x.1 j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      continuous_subtype_val
  set T : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3) :=
    fun x => modelField (θ (x.1 1) (x.1 2)) (x.1 2) with hTdef
  have hTc : Continuous T :=
    continuous_modelField_comp (hθ.continuous.comp (f := fun x : EuclideanHalfSpace 3 =>
      (x.1 1, x.1 2)) ((hcx 1).prodMk (hcx 2))) (hcx 2)
  set seg : EuclideanHalfSpace 3 × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun w => (1 - w.2) • a w.1 + w.2 • T w.1 with hseg
  have hsc : Continuous seg :=
    ((continuous_const.sub continuous_snd).smul (hac.comp continuous_fst)).add
      (continuous_snd.smul (hTc.comp continuous_fst))
  have hNc : Continuous fun x : EuclideanHalfSpace 3 => graphNormal G (x.1 1) (x.1 2) :=
    continuousOn_univ.1
      (continuousOn_graphNormal hΓ.contDiff (hcx 1).continuousOn (hcx 2).continuousOn)
  have hcar : IsCompact S₁.carrier := by
    have h : S₁.carrier = S₁.tube '' (univ ×ˢ {(0 : ℝ)}) :=
      congrArg (image S₁.tube) (by ext w; simp)
    rw [h]
    exact (isCompact_univ.prod isCompact_singleton).image S₁.isDecomposingTube.1.continuous
  have hSc : IsClosed (W.chart ⁻¹' S₁.carrier) :=
    hcar.isClosed.preimage W.isOpenEmbedding.continuous
  set K : Set (EuclideanHalfSpace 3 × ℝ) := box (radius + 2) ×ˢ Icc (0 : ℝ) 1 with hK
  set bad : Set (EuclideanHalfSpace 3 × ℝ) := {w | seg w = 0} ∪
    ((Prod.fst ⁻¹' (W.chart ⁻¹' S₁.carrier)) ∩
      {w | ‖seg w‖ • graphNormal G (w.1.1 1) (w.1.1 2) +
        ‖graphNormal G (w.1.1 1) (w.1.1 2)‖ • seg w = 0}) with hbad
  have hKc : IsCompact K := (isCompact_box _).prod isCompact_Icc
  have hbadc : IsClosed (K ∩ bad) := hKc.isClosed.inter ((isClosed_eq hsc continuous_const).union
    ((hSc.preimage continuous_fst).inter (isClosed_eq ((hsc.norm.smul (hNc.comp continuous_fst)).add
      ((hNc.comp continuous_fst).norm.smul hsc)) continuous_const)))
  obtain ⟨ε, hε, hgap⟩ := exists_pos_of_ne_zero hKc hbadc (f := fun w => w.1.1 0)
    ((hcx 0).comp continuous_fst).continuousOn (fun w _ => w.1.2) fun w hw h0 => by
      obtain ⟨⟨-, ht⟩, hw0⟩ := hw
      have hav : IsModelBoundary (θ (w.1.1 1) (w.1.1 2)) (w.1.1 2) (a w.1) := by
        refine (W.isBoundaryVector_write_iff hθ (a w.1)).1 ?_ h0
        rw [ha]
        exact (W.write_read _ _).symm ▸ hv.2.2.1 _
      have hm := hav.segment (isModelBoundary_modelField _ _) ht
      rcases hw0 with h | ⟨hS, h⟩
      · exact hm.ne_zero h
      · have hG := hΓ.edge_deriv_ne_zero W (by simp [h0]) hS
        have hcos : |w.1.1 2| = 1 → 0 < Real.cos (θ (w.1.1 1) (w.1.1 2)) := fun h' => by
          simpa using hθ.cos_pos W _ h'.ge (η := 1) ⟨zero_le_one, le_rfl⟩
        exact nonOpposite_graphNormal hm hcos hG h
  set r₂ : ℝ := min (ε / 2) (r₁ / 2) with hr₂
  have hr₂0 : 0 < r₂ := lt_min (by linarith) (by linarith)
  set ρ : EuclideanHalfSpace 3 → ℝ := weight (radius + 1) (2 * r₂) with hρ
  set f : ℝ → EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3) :=
    fun s x => seg (x, max 0 (min 1 s) * ρ x) with hf
  have hsmall : ∀ x, ρ x ≠ 0 → x.1 0 < ε ∧ x.1 0 ≤ r₁ ∧ x ∈ box (radius + 2) := fun x hne => by
    have h1 : r₂ ≤ ε / 2 := min_le_left _ _
    have h2 : r₂ ≤ r₁ / 2 := min_le_right _ _
    have h := weight_pos_mem (by linarith) (by linarith) hne
    exact ⟨by linarith [h.1], by linarith [h.1],
      by simpa [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] using h.2⟩
  have ht : ∀ s x, max 0 (min 1 s) * ρ x ∈ Icc (0 : ℝ) 1 := fun s x =>
    unitInterval.mul_mem ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ (weight_mem _ _ _)
  have hgood : ∀ s x, f s x ≠ 0 ∧
      ∀ p, W.chart x = S₁.tube (p, 0) →
        NonOpposite (f s x) (W.read (S₁.tube (p, 0)) (ν p)) := fun s x => by
    by_cases hne : ρ x = 0
    · have hfa : f s x = a x := by simp [hf, hseg, hne]
      rw [hfa]
      have ha0 : a x ≠ 0 := fun h => hv.2.1 (W.chart x) (by
        rw [← W.write_read (W.chart x) (v (W.chart x))]
        exact (congrArg _ h).trans (map_zero (W.frame _)))
      refine ⟨ha0, fun p hp => ?_⟩
      have := (W.isPositiveMultiple_iff_nonOpposite (hv.2.1 _) (normal_ne_zero hν p)).1 (hop p)
      rwa [show W.read (S₁.tube (p, 0)) (v (S₁.tube (p, 0))) = a x from
        (congrArg (fun q => W.read q (v q)) hp).symm] at this
    obtain ⟨hlt, hle, hbox⟩ := hsmall x hne
    have key : (x, max 0 (min 1 s) * ρ x) ∉ bad := fun hb =>
      absurd (hgap _ ⟨⟨hbox, ht s x⟩, hb⟩) (not_le.2 hlt)
    refine ⟨fun h => key (Or.inl h), fun p hp => ?_⟩
    rw [hN p x hp hle hbox]
    exact fun h => key (Or.inr ⟨show W.chart x ∈ S₁.carrier from hp ▸ ⟨(p, 0), rfl, rfl⟩, h⟩)
  obtain ⟨v', hv', hhom, hread, hout⟩ := W.exists_modify hv f
    (hsc.comp (continuous_snd.prodMk
      ((continuous_const.max (continuous_const.min continuous_fst)).mul
      ((continuous_weight _ _).comp continuous_snd))))
    (fun x => by simp [hf, hseg, ha]) (isCompact_box (radius + 2))
    (fun s x hx => by
      have : ρ x = 0 := by_contra fun hne => hx (hsmall x hne).2.2
      simp [hf, hseg, this, ha])
    (fun s _ x => (hgood s x).1) fun s _ x => by
      refine (W.isBoundaryVector_write_iff hθ _).2 fun h0 => ?_
      refine IsModelBoundary.segment ?_ (isModelBoundary_modelField _ _) (ht s x)
      refine (W.isBoundaryVector_write_iff hθ (a x)).1 ?_ h0
      rw [ha]
      exact (W.write_read _ _).symm ▸ hv.2.2.1 _
  refine ⟨r₂, v', hr₂0, (min_le_right _ _).trans (by linarith), hv', hhom, fun p => ?_,
    fun x hx hbox => ?_⟩
  · by_cases hp : S₁.tube (p, 0) ∈ range W.chart
    · obtain ⟨x, hx⟩ := hp
      refine (W.isPositiveMultiple_iff_nonOpposite (hv'.2.1 _) (normal_ne_zero hν p)).2 ?_
      rw [show W.read (S₁.tube (p, 0)) (v' (S₁.tube (p, 0))) = f 1 x from
        (congrArg (fun q => W.read q (v' q)) hx).symm.trans (hread x)]
      exact (hgood 1 x).2 p hx
    · rw [hout _ fun h => hp (image_subset_range _ _ h)]
      exact hop p
  · rw [hread]
    have : ρ x = 1 := weight_eq_one (by linarith) (by linarith) hbox.2.1 hbox.2.2
    simp [hf, hseg, this, hTdef]

/-- **The standard pair.** -/
theorem exists_standard (hT : γ.tori = ∅) (hθ : W.IsAngle θ) (hΓ : W.Graph S₁ G) {s : γ.Spinc}
    (hs : S₁.IsOuter s) :
    ∃ (v : ∀ p : M, TangentSpace (𝓡∂ 3) p) (hv : γ.IsBoundaryCompatible v)
      (ν : ∀ p : S₁.Surface, TangentSpace (𝓡∂ 3) (S₁.tube (p, 0))) (r₀ : ℝ),
      SuturedManifold.Spinc.mk γ v hv = s ∧ S₁.IsPositiveNormal ν ∧
      (∀ p, ¬ SuturedManifold.IsPositiveMultiple (v (S₁.tube (p, 0))) (-ν p)) ∧
      0 < r₀ ∧ 3 * r₀ ≤ 1 ∧
      (∀ x, x.1 0 ≤ r₀ → x ∈ box radius → W.read (W.chart x) (v (W.chart x)) =
        modelField (ramp (r₀ / 4) (r₀ / 2) (x.1 0) * θ (x.1 1) (x.1 2)) (x.1 2)) ∧
      ∀ p x, W.chart x = S₁.tube (p, 0) → x.1 0 ≤ r₀ → x ∈ box radius →
        W.read (S₁.tube (p, 0)) (ν p) = graphNormal G (x.1 1) (x.1 2) := by
  obtain ⟨v₀, hv₀, hmk, ν₀, hν₀, hop₀⟩ := hs
  obtain ⟨r₁, ν, hr₁, hr₁', hν, hop₁, hN⟩ := W.exists_standard_normal hT hθ hΓ hv₀ hν₀ hop₀
  obtain ⟨r₂, v₁, hr₂, hr₂', hv₁, hhom, hop₂, hT'⟩ :=
    W.exists_model_field hθ hΓ hv₀ hν hop₁ hr₁ hr₁' hN
  have hcx : ∀ j : Fin 3, Continuous fun x : EuclideanHalfSpace 3 => x.1 j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      continuous_subtype_val
  set r₀ : ℝ := r₂ / 2 with hr₀
  set a : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3) :=
    fun x => W.read (W.chart x) (v₁ (W.chart x)) with ha
  have hac : Continuous a := continuousOn_univ.1 (W.continuousOn_read (σ := fun x => v₁ (W.chart x))
    (hv₁.1.comp W.isOpenEmbedding.continuous).continuousOn fun x _ => mem_range_self x)
  set φ : ℝ → EuclideanHalfSpace 3 → ℝ := fun t x =>
    1 - max 0 (min 1 t) * weight radius r₂ x * (1 - ramp (r₀ / 4) (r₀ / 2) (x.1 0)) with hφ
  have hφI : ∀ t x, φ t x ∈ Icc (0 : ℝ) 1 := fun t x => by
    have h := unitInterval.mul_mem (unitInterval.mul_mem
      ⟨le_max_left 0 (min 1 t), max_le zero_le_one (min_le_left _ _)⟩ (weight_mem radius r₂ x))
      (⟨sub_nonneg.2 (ramp_mem (r₀ / 4) (r₀ / 2) (x.1 0)).2,
        sub_le_self _ (ramp_mem _ _ _).1⟩ : 1 - ramp (r₀ / 4) (r₀ / 2) (x.1 0) ∈ Icc (0 : ℝ) 1)
    exact ⟨sub_nonneg.2 h.2, sub_le_self _ h.1⟩
  set T : ℝ → EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3) :=
    fun η x => modelField (η * θ (x.1 1) (x.1 2)) (x.1 2) with hTdef
  set f : ℝ → EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3) :=
    fun t x => a x + (T (φ t x) x - T 1 x) with hf
  have hzone : ∀ x, weight radius r₂ x ≠ 0 → x.1 0 ≤ r₂ ∧ x ∈ box (radius + 1) := fun x hne =>
    let h := weight_pos_mem hr₂ (by linarith) hne
    ⟨h.1.le, h.2⟩
  have hfT : ∀ t x, weight radius r₂ x ≠ 0 → f t x = T (φ t x) x := fun t x hne => by
    have h : a x = T 1 x := by
      rw [ha, hTdef]
      simp only [one_mul]
      exact hT' x (hzone x hne).1 (hzone x hne).2
    simp [hf, h]
  have hfa : ∀ t x, weight radius r₂ x = 0 → f t x = a x := fun t x h => by simp [hf, hφ, h]
  have hgood : ∀ t x, f t x ≠ 0 ∧
      (x.1 0 = 0 → f t x = a x) ∧ ∀ p, W.chart x = S₁.tube (p, 0) →
        NonOpposite (f t x) (W.read (S₁.tube (p, 0)) (ν p)) := fun t x => by
    have h00 : x.1 0 = 0 → f t x = a x := fun h0 => by
      have : ramp (r₀ / 4) (r₀ / 2) (x.1 0) = 1 :=
        ramp_eq_one (by linarith) (by rw [h0, abs_zero]; linarith)
      simp [hf, hφ, this]
    by_cases hne : weight radius r₂ x = 0
    · rw [hfa t x hne]
      have ha0 : a x ≠ 0 := fun h => hv₁.2.1 (W.chart x) (by
        rw [← W.write_read (W.chart x) (v₁ (W.chart x))]
        exact (congrArg _ h).trans (map_zero (W.frame _)))
      refine ⟨ha0, fun _ => rfl, fun p hp => ?_⟩
      have := (W.isPositiveMultiple_iff_nonOpposite (hv₁.2.1 _) (normal_ne_zero hν p)).1 (hop₂ p)
      rwa [show W.read (S₁.tube (p, 0)) (v₁ (S₁.tube (p, 0))) = a x from
        (congrArg (fun q => W.read q (v₁ q)) hp).symm] at this
    refine ⟨hfT t x hne ▸ modelField_ne_zero _ _, h00, fun p hp => ?_⟩
    obtain ⟨h1, h2⟩ := hzone x hne
    have h3 : |3 * x.1 0| ≤ 1 := abs_le.2 ⟨by linarith [x.2], by linarith⟩
    rw [hfT t x hne, hN p x hp (h1.trans hr₂') ⟨h2.1, h2.2.1.trans (by linarith),
      h2.2.2.trans (by linarith)⟩]
    exact nonOpposite_modelField (fun hv => hθ.cos_pos W _ hv.ge (hφI t x))
      (hΓ.edge_deriv_ne_zero W h3 (hp ▸ ⟨(p, 0), rfl, rfl⟩))
  have hθc : Continuous fun w : ℝ × EuclideanHalfSpace 3 => θ (w.2.1 1) (w.2.1 2) :=
    hθ.continuous.comp (f := fun w : ℝ × EuclideanHalfSpace 3 => (w.2.1 1, w.2.1 2))
      (((hcx 1).comp continuous_snd).prodMk ((hcx 2).comp continuous_snd))
  have hφc : Continuous fun w : ℝ × EuclideanHalfSpace 3 => φ w.1 w.2 :=
    continuous_const.sub (((continuous_const.max (continuous_const.min continuous_fst)).mul
      ((continuous_weight _ _).comp continuous_snd)).mul
        (continuous_const.sub ((continuous_ramp _ _).comp ((hcx 0).comp continuous_snd))))
  obtain ⟨v, hv, hhom', hread, hout⟩ := W.exists_modify hv₁ f
    ((hac.comp continuous_snd).add
      ((continuous_modelField_comp (hφc.mul hθc) ((hcx 2).comp continuous_snd)).sub
        (continuous_modelField_comp (continuous_const.mul hθc) ((hcx 2).comp continuous_snd))))
    (fun x => by simp [hf, hφ, ha]) (isCompact_box (radius + 1))
    (fun t x hx => by
      rw [hfa t x (by_contra fun hne => hx (hzone x hne).2)])
    (fun t _ x => (hgood t x).1) fun t _ x => by
      refine (W.isBoundaryVector_write_iff hθ _).2 fun h0 => ?_
      rw [(hgood t x).2.1 h0]
      refine (W.isBoundaryVector_write_iff hθ (a x)).1 ?_ h0
      rw [ha]
      exact (W.write_read _ _).symm ▸ hv₁.2.2.1 _
  refine ⟨v, hv, ν, r₀, ?_, hν, fun p => ?_, by linarith, by linarith, fun x hx hbox => ?_,
    fun p x hp hx hbox => hN p x hp (by linarith)
      ⟨hbox.1, hbox.2.1.trans (by linarith), hbox.2.2.trans (by linarith)⟩⟩
  · rw [← hmk, SuturedManifold.Spinc.mk_eq_mk_iff hv hv₀]
    exact (hhom.trans hhom').symm
  · by_cases hp : S₁.tube (p, 0) ∈ range W.chart
    · obtain ⟨x, hx⟩ := hp
      refine (W.isPositiveMultiple_iff_nonOpposite (hv.2.1 _) (normal_ne_zero hν p)).2 ?_
      rw [show W.read (S₁.tube (p, 0)) (v (S₁.tube (p, 0))) = f 1 x from
        (congrArg (fun q => W.read q (v q)) hx).symm.trans (hread x)]
      exact (hgood 1 x).2.2 p hx
    · rw [hout _ fun h => hp (image_subset_range _ _ h)]
      exact hop₂ p
  · have hw : weight radius r₂ x = 1 := weight_eq_one hr₂ (by linarith) hbox.2.1 hbox.2.2
    rw [hread, hfT 1 x (by rw [hw]; exact one_ne_zero)]
    simp [hTdef, hφ, hw]

end Window

end Sutured.GoodSurface
